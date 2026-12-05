module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuel Buttaci, Giuseppe Carlo Calafiore,
   "Aiding Global Convergence in Federated Learning via Local Perturbation and Mutual Similarity
   Information", arXiv:2410.05545 (v1), https://arxiv.org/abs/2410.05545. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2410_05545.FedProxIterates

/-!
# FedProx Nonconvex Convergence Analysis and Appendix A Line 346 Counterexample

Nonconvex convergence guarantees for baseline FedProx (Lemma A.4 and Theorem 2) and a
genuine-carrier counterexample to the unnumbered displayed intermediate inequality at line 346
of `appendices/analysis_fedprox.tex` in `arXiv:2410.05545v1` (which has no compiled equation
number since `main.tex` uses `\mathtoolsset{showonlyrefs}`; the `eq346` suffix in the
declaration name refers to source line 346), together with a repaired proof of Lemma A.4 and
Theorem 2.

## Main declarations
- `lemma_fedprox_nonconvex_single_round_global_progress`: Lemma A.4 (single-round nonconvex
  progress via repaired proof).
- `theorem_convergence_fedprox_nonconvex`: Theorem 2 (nonconvex convergence under
  `uniformPairMeasure`).
- `counterexample_fedprox_nonconvex_eq346`: concrete FedProx trajectory refuting the unnumbered
  displayed intermediate inequality at line 346 of `appendices/analysis_fedprox.tex`.
-/

public section

namespace Papers.arxiv_2410_05545

open scoped BigOperators RealInnerProductSpace
open MeasureTheory ProbabilityTheory Finset PaperLib.Optimization.FirstOrder

/-! ### 1. Nonconvex Convergence Analysis (Lemma A.4 and Theorem 2) -/

section FedProxNonConvex

variable {D C : ℕ} {Ω Ξ : Type*}

private theorem fedProx_nonconvex_quadratic_identity {s : ℝ} (hs : s ≤ 1)
    (x v : EuclideanSpace ℝ (Fin D)) :
    ⟪x, v - x⟫ + (s / 2) * ‖v - x‖ ^ 2 ≤ (-1 / 4) * ‖x‖ ^ 2 + (1 / 2) * ‖v‖ ^ 2 := by
  have hid : (-1 / 4) * ‖x‖ ^ 2 + (1 / 2) * ‖v‖ ^ 2 - (⟪x, v - x⟫ + (s / 2) * ‖v - x‖ ^ 2) =
      ((1 - s) / 2) * ‖v - x‖ ^ 2 + (1 / 4) * ‖x‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm v x]
    ring
  have : 0 ≤ 1 - s := sub_nonneg.mpr hs
  linarith [show 0 ≤ ((1 - s) / 2) * ‖v - x‖ ^ 2 + (1 / 4) * ‖x‖ ^ 2 by positivity]

private theorem fedProx_nonconvex_step_le [MeasurableSpace Ω] [MeasurableSpace Ξ] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {α L G σ : ℝ} {γ : ℕ → ℝ} {E t k : ℕ} (hα : 0 < α) (hL : 0 < L)
    (hγ0 : 0 < γ t) (hγL : γ t ≤ 1 / L) (hγα : γ t ≤ 1 / (2 * α)) (hk : k < E) {p : Fin C → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : Fin C, p i = 1) {f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradient (f i)))
    (w0 : EuclideanSpace ℝ (Fin D))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' i, Measurable (ξ t' k' i))
    (hξ_indep : iIndepFun (fun idx : ℕ × ℕ × Fin C ↦ ξ idx.1 idx.2.1 idx.2.2) ℙ)
    (h_unbiased : ∀ i w, ∫ ω, g i w (ξ t k i ω) ∂ℙ = gradient (f i) w)
    (h_int_g : ∀ i w, Integrable (fun ω ↦ g i w (ξ t k i ω)) ℙ)
    (h_var : ∀ i w, ∫ ω, ‖g i w (ξ t k i ω) - gradient (f i) w‖ ^ 2 ∂ℙ ≤ σ ^ 2)
    (hg_L2 : ∀ t' k' i, (t' < t ∧ k' < E) ∨ (t' = t ∧ k' < E) → Integrable (fun ω ↦
      ‖g i (fedProxLocal p α γ E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2) ℙ)
    (hG : ∀ m < E, ∀ i, ∫ ω,
      ‖g i (fedProxLocal p α γ E w0 g ξ t m i ω) (ξ t m i ω)‖ ^ 2 ∂ℙ ≤ G ^ 2) :
    (γ t / 4) * ∫ ω, ‖gradient (globalObj p f) (fedProxAvg p α γ E w0 g ξ t k ω)‖ ^ 2 ∂ℙ ≤
      (∫ ω, globalObj p f (fedProxAvg p α γ E w0 g ξ t k ω) ∂ℙ -
        ∫ ω, globalObj p f (fedProxAvg p α γ E w0 g ξ t (k + 1) ω) ∂ℙ) +
      ((γ t) ^ 2 * L / 2) * σ ^ 2 * weightSqSum p +
      γ t * (α ^ 2 * (γ t) ^ 2 * (k : ℝ) ^ 2 * G ^ 2 +
        4 * L ^ 2 * (γ t) ^ 2 * (k : ℝ) ^ 2 * G ^ 2) := by
  let wbar := fedProxAvg p α γ E w0 g ξ t
  let wloc := fedProxLocal p α γ E w0 g ξ t k
  have hf_glob := hasLipschitzGrad_globalObj hp hsum hf_sm
  obtain ⟨hwbar_k_L2, hwbar_0_L2, hwbar_succ_L2, hw_L2⟩ := fedProx_step_L2 hk hg_meas hξ_meas hg_L2
  let x := fun ω ↦ gradient (globalObj p f) (wbar k ω)
  let y := fun ω ↦ α • (wbar 0 ω - wbar k ω)
  let z := fun ω ↦ ∑ i : Fin C, p i • (gradient (f i) (wloc i ω) - gradient (f i) (wbar k ω))
  let v := fun ω ↦ y ω - z ω
  let e_noise := fun ω ↦
    ∑ i : Fin C, p i • (g i (wloc i ω) (ξ t k i ω) - gradient (f i) (wloc i ω))
  let U := fun ω ↦ γ t • x ω + ((γ t) ^ 2 * L) • (v ω - x ω)
  have hstep_eq : ∀ ω, wbar (k + 1) ω - wbar k ω = γ t • (v ω - x ω - e_noise ω) := fun ω ↦ by
    have hz_s : z ω = (∑ i : Fin C, p i • gradient (f i) (wloc i ω)) - x ω := by
      rw [show x ω = ∑ i : Fin C, p i • gradient (f i) (wbar k ω) from
        gradient_globalObj (fun i ↦ differentiable_of_hasLipschitzGrad (hf_sm i)) _]
      simp only [z, smul_sub, Finset.sum_sub_distrib]
    have he_s : e_noise ω = (∑ i : Fin C, p i • g i (wloc i ω) (ξ t k i ω)) -
        (∑ i : Fin C, p i • gradient (f i) (wloc i ω)) := by
      simp only [e_noise, smul_sub, Finset.sum_sub_distrib]
    dsimp only [wbar, wloc, v, y]
    rw [fedProxAvg_succ, hz_s, he_s, mul_comm α (γ t)]
    module
  have hs : γ t * L ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hγL hL.le
    rwa [one_div_mul_cancel hL.ne'] at this
  have hpt_comb : ∀ ω, globalObj p f (wbar (k + 1) ω) - globalObj p f (wbar k ω) ≤
      γ t * (-(1 / 4 : ℝ) * ‖x ω‖ ^ 2 + ‖y ω‖ ^ 2 + ‖z ω‖ ^ 2) -
        ⟪U ω, e_noise ω⟫ + ((γ t) ^ 2 * L / 2) * ‖e_noise ω‖ ^ 2 := fun ω ↦ by
    have hdesc := hf_glob.apply_le_add_inner_add_div_norm_sq (wbar k ω) (wbar (k + 1) ω)
    rw [hstep_eq ω] at hdesc
    have h1 : ⟪x ω, γ t • (v ω - x ω - e_noise ω)⟫ =
        γ t * ⟪x ω, v ω - x ω⟫ - γ t * ⟪x ω, e_noise ω⟫ := by
      rw [inner_smul_right, inner_sub_right]
      ring
    have h2 : (L / 2) * ‖γ t • (v ω - x ω - e_noise ω)‖ ^ 2 =
        ((γ t) ^ 2 * L / 2) * ‖v ω - x ω‖ ^ 2 - ((γ t) ^ 2 * L) * ⟪v ω - x ω, e_noise ω⟫ +
          ((γ t) ^ 2 * L / 2) * ‖e_noise ω‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_sq_real]
      ring
    have h3 : ⟪U ω, e_noise ω⟫ =
        γ t * ⟪x ω, e_noise ω⟫ + ((γ t) ^ 2 * L) * ⟪v ω - x ω, e_noise ω⟫ := by
      simp only [U, inner_add_left, inner_smul_left, conj_trivial]
    have hquad : ⟪x ω, v ω - x ω⟫ + (γ t * L / 2) * ‖v ω - x ω‖ ^ 2 ≤
        -(1 / 4 : ℝ) * ‖x ω‖ ^ 2 + ‖y ω‖ ^ 2 + ‖z ω‖ ^ 2 := by
      linarith [fedProx_nonconvex_quadratic_identity hs (x ω) (v ω),
        show ‖v ω‖ ^ 2 ≤ 2 * ‖y ω‖ ^ 2 + 2 * ‖z ω‖ ^ 2 from norm_sub_sq_le_two_mul_add (y ω) (z ω)]
    have hmul := mul_le_mul_of_nonneg_left hquad hγ0.le
    change globalObj p f (wbar (k + 1) ω) ≤
      globalObj p f (wbar k ω) + ⟪x ω, γ t • (v ω - x ω - e_noise ω)⟫ +
        L / 2 * ‖γ t • (v ω - x ω - e_noise ω)‖ ^ 2 at hdesc
    linarith
  have hx_dep := (dependsOnlyOn_fedProxAvg p α γ E w0 hg_meas ξ t k).comp
    hf_glob.continuous_grad.measurable
  have hy_dep := (((dependsOnlyOn_fedProxAvg p α γ E w0 hg_meas ξ t 0).mono
    (pastIndices_mono_round C E t t k le_rfl)).sub
    (dependsOnlyOn_fedProxAvg p α γ E w0 hg_meas ξ t k)).const_smul α
  have hz_dep := DependsOnlyOn.finsetSum Finset.univ fun i _ ↦
    (((dependsOnlyOn_fedProxLocal p α γ E w0 hg_meas ξ t k i).comp
      (hf_sm i).continuous_grad.measurable).sub
      ((dependsOnlyOn_fedProxAvg p α γ E w0 hg_meas ξ t k).comp
        (hf_sm i).continuous_grad.measurable)).const_smul (p i)
  have hU_dep := (hx_dep.const_smul (γ t)).add
    (((hy_dep.sub hz_dep).sub hx_dep).const_smul ((γ t) ^ 2 * L))
  have hx_L2 := memLp_gradient_comp_of_hasLipschitzGrad hf_glob hwbar_k_L2
  have hy_L2 := (hwbar_0_L2.sub hwbar_k_L2).const_smul α
  have hz_L2 := memLp_two_finsetSum Finset.univ fun i _ ↦
    ((memLp_gradient_comp_of_hasLipschitzGrad (hf_sm i) (hw_L2 i)).sub
      (memLp_gradient_comp_of_hasLipschitzGrad (hf_sm i) hwbar_k_L2)).const_smul (p i)
  have hU_L2 := (hx_L2.const_smul (γ t)).add
    (((hy_L2.sub hz_L2).sub hx_L2).const_smul ((γ t) ^ 2 * L))
  obtain ⟨he_L2, hcross, hvar⟩ := fedProx_step_noise_ortho_and_var hf_sm hg_meas hξ_meas
    hξ_indep h_unbiased h_int_g h_var (fun i ↦ hg_L2 t k i (.inr ⟨rfl, hk⟩)) hw_L2 hU_dep hU_L2
  have hγ1_α : γ t ≤ 1 / α := hγα.trans (one_div_le_one_div_of_le hα (by linarith))
  obtain ⟨hdiv_int, hdev_int, hdiv_k, hdev_k⟩ := fedProx_weighted_div_dev_step_le hp hsum hk hα
    hγ0.le hγ1_α w0 hg_meas hξ_meas hg_L2 hG hwbar_k_L2 hwbar_0_L2 hw_L2
  have hy_bound : ∫ ω, ‖y ω‖ ^ 2 ∂ℙ ≤ α ^ 2 * (γ t) ^ 2 * (k : ℝ) ^ 2 * G ^ 2 := by
    have hy_pt : ∀ ω, ‖y ω‖ ^ 2 ≤ α ^ 2 * ∑ i : Fin C, p i * ‖wloc i ω - wbar 0 ω‖ ^ 2 :=
      fun ω ↦ by
      have hdiff : wbar 0 ω - wbar k ω = ∑ i : Fin C, p i • (wbar 0 ω - wloc i ω) := by
        symm
        calc
          ∑ i : Fin C, p i • (wbar 0 ω - wloc i ω)
              = (∑ i : Fin C, p i • wbar 0 ω) - ∑ i : Fin C, p i • wloc i ω := by
                simp_rw [smul_sub, Finset.sum_sub_distrib]
          _ = wbar 0 ω - wbar k ω := by
                rw [← Finset.sum_smul, hsum, one_smul, ← fedProxAvg_def]
      dsimp only [y]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα, mul_pow, hdiff]
      have hj := norm_sq_convex_sum_le Finset.univ p (fun i ↦ wbar 0 ω - wloc i ω)
        (fun i _ ↦ hp i) hsum
      simp_rw [norm_sub_rev (wbar 0 ω)] at hj
      exact mul_le_mul_of_nonneg_left hj (sq_nonneg α)
    have hm := integral_mono (integrable_norm_sq_of_memLp_two hy_L2)
      (hdev_int.const_mul (α ^ 2)) hy_pt
    rw [integral_const_mul] at hm
    exact (hm.trans (mul_le_mul_of_nonneg_left hdev_k (sq_nonneg α))).trans_eq (by ring)
  have hz_bound : ∫ ω, ‖z ω‖ ^ 2 ∂ℙ ≤ 4 * L ^ 2 * (γ t) ^ 2 * (k : ℝ) ^ 2 * G ^ 2 := by
    have hz_pt : ∀ ω, ‖z ω‖ ^ 2 ≤ L ^ 2 * ∑ i : Fin C, p i * ‖wbar k ω - wloc i ω‖ ^ 2 :=
      fun ω ↦ by
      refine (norm_sq_convex_sum_le Finset.univ p _ (fun i _ ↦ hp i) hsum).trans
        ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (by rw [← Finset.mul_sum]))
      have h1 := (hf_sm i).lipschitz (wloc i ω) (wbar k ω)
      rw [norm_sub_rev (wloc i ω) _] at h1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow] at h2
      nlinarith [hp i]
    have hm := integral_mono (integrable_norm_sq_of_memLp_two hz_L2)
      (hdiv_int.const_mul (L ^ 2)) hz_pt
    rw [integral_const_mul] at hm
    exact (hm.trans (mul_le_mul_of_nonneg_left hdiv_k (sq_nonneg L))).trans_eq (by ring)
  have hfk_int : Integrable (fun ω ↦ globalObj p f (wbar k ω)) ℙ :=
    integrable_comp_of_hasLipschitzGrad hf_glob hwbar_k_L2
  have hfsucc_int : Integrable (fun ω ↦ globalObj p f (wbar (k + 1) ω)) ℙ :=
    integrable_comp_of_hasLipschitzGrad hf_glob hwbar_succ_L2
  have hx_int : Integrable (fun ω ↦ ‖x ω‖ ^ 2) ℙ := integrable_norm_sq_of_memLp_two hx_L2
  have hy_int : Integrable (fun ω ↦ ‖y ω‖ ^ 2) ℙ := integrable_norm_sq_of_memLp_two hy_L2
  have hz_int : Integrable (fun ω ↦ ‖z ω‖ ^ 2) ℙ := integrable_norm_sq_of_memLp_two hz_L2
  have hcr_int : Integrable (fun ω ↦ ⟪U ω, e_noise ω⟫) ℙ :=
    integrable_inner_of_memLp_two hU_L2 he_L2
  have he_int : Integrable (fun ω ↦ ‖e_noise ω‖ ^ 2) ℙ := integrable_norm_sq_of_memLp_two he_L2
  have hcross' : ∫ ω, ⟪U ω, e_noise ω⟫ ∂ℙ = 0 := hcross
  have hcomb := integral_nonconvex_step_combine (d_coeff := 1 / 4) hfk_int hfsucc_int
    hx_int hy_int hz_int hcr_int he_int hcross' hpt_comb
  have hvar_m : ((γ t) ^ 2 * L / 2) * ∫ ω, ‖e_noise ω‖ ^ 2 ∂ℙ ≤
      ((γ t) ^ 2 * L / 2) * σ ^ 2 * weightSqSum p :=
    (mul_le_mul_of_nonneg_left hvar (by positivity)).trans_eq (by ring)
  have hyz_m : γ t * (∫ ω, ‖y ω‖ ^ 2 ∂ℙ + ∫ ω, ‖z ω‖ ^ 2 ∂ℙ) ≤
      γ t * (α ^ 2 * (γ t) ^ 2 * (k : ℝ) ^ 2 * G ^ 2 +
        4 * L ^ 2 * (γ t) ^ 2 * (k : ℝ) ^ 2 * G ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add hy_bound hz_bound) hγ0.le
  rw [show γ t * (1 / 4 : ℝ) = γ t / 4 by ring] at hcomb
  dsimp only [wbar, x] at hcomb
  linarith [hcomb, hvar_m, hyz_m]

/-- **Lemma A.4** (`analysis_fedprox.tex`,
`lemma:fedprox_nonconvex_single_round_global_progress`):
repaired proof of single-round nonconvex FedProx progress for `γ_t ≤ min (1 / L) (1 / (2 α))`. -/
theorem lemma_fedprox_nonconvex_single_round_global_progress [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {α L G σ : ℝ} {γ : ℕ → ℝ} {E t : ℕ} (hα : 0 < α)
    (hL : 0 < L) (hE : 1 ≤ E) (hγ0 : 0 < γ t) (hγ_le : γ t ≤ min (1 / L) (1 / (2 * α)))
    {p : Fin C → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : Fin C, p i = 1)
    {f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradient (f i)))
    (w0 : EuclideanSpace ℝ (Fin D))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' i, Measurable (ξ t' k' i))
    (hξ_indep : iIndepFun (fun idx : ℕ × ℕ × Fin C ↦ ξ idx.1 idx.2.1 idx.2.2) ℙ)
    (h_unbiased : ∀ k < E, ∀ i w, ∫ ω, g i w (ξ t k i ω) ∂ℙ = gradient (f i) w)
    (h_int_g : ∀ k < E, ∀ i w, Integrable (fun ω ↦ g i w (ξ t k i ω)) ℙ)
    (h_var : ∀ k < E, ∀ i w, ∫ ω, ‖g i w (ξ t k i ω) - gradient (f i) w‖ ^ 2 ∂ℙ ≤ σ ^ 2)
    (hg_L2 : ∀ t' k' i, (t' < t ∧ k' < E) ∨ (t' = t ∧ k' < E) → Integrable (fun ω ↦
      ‖g i (fedProxLocal p α γ E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2) ℙ)
    (hG : ∀ k < E, ∀ i, ∫ ω,
      ‖g i (fedProxLocal p α γ E w0 g ξ t k i ω) (ξ t k i ω)‖ ^ 2 ∂ℙ ≤ G ^ 2) :
    (1 / (E : ℝ)) * ∑ k ∈ Finset.range E,
        ∫ ω, ‖gradient (globalObj p f) (fedProxAvg p α γ E w0 g ξ t k ω)‖ ^ 2 ∂ℙ ≤
      (4 / (γ t * (E : ℝ))) * (∫ ω, (globalObj p f (fedProxAvg p α γ E w0 g ξ t 0 ω) -
        globalObj p f (fedProxAvg p α γ E w0 g ξ (t + 1) 0 ω)) ∂ℙ) +
      (2 * γ t * L * σ ^ 2 * weightSqSum p + 2 * γ t * α * (E : ℝ) ^ 2 * G ^ 2 +
        8 * (γ t) ^ 2 * L ^ 2 * (E : ℝ) ^ 2 * G ^ 2 +
        (γ t) ^ 3 * α ^ 2 * L * (E : ℝ) ^ 2 * G ^ 2 / 2) := by
  have hγL := hγ_le.trans (min_le_left _ _)
  have hγα := hγ_le.trans (min_le_right _ _)
  have hE_pos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr (by omega)
  have hf_glob := hasLipschitzGrad_globalObj hp hsum hf_sm
  have hsum_all := Finset.sum_le_sum fun k (hk : k ∈ Finset.range E) ↦
    fedProx_nonconvex_step_le hα hL hγ0 hγL hγα (mem_range.mp hk) hp hsum hf_sm w0 hg_meas
      hξ_meas hξ_indep (h_unbiased k (mem_range.mp hk)) (h_int_g k (mem_range.mp hk))
      (h_var k (mem_range.mp hk)) hg_L2 hG
  rw [← Finset.mul_sum] at hsum_all
  have htele : ∑ k ∈ Finset.range E, (∫ ω, globalObj p f (fedProxAvg p α γ E w0 g ξ t k ω) ∂ℙ -
        ∫ ω, globalObj p f (fedProxAvg p α γ E w0 g ξ t (k + 1) ω) ∂ℙ) =
      ∫ ω, (globalObj p f (fedProxAvg p α γ E w0 g ξ t 0 ω) -
        globalObj p f (fedProxAvg p α γ E w0 g ξ (t + 1) 0 ω)) ∂ℙ := by
    rw [Finset.sum_range_sub' (fun k ↦ ∫ ω, globalObj p f (fedProxAvg p α γ E w0 g ξ t k ω) ∂ℙ) E]
    have hlink : fedProxAvg p α γ E w0 g ξ (t + 1) 0 = fedProxAvg p α γ E w0 g ξ t E := by
      ext ω i
      rw [fedProxAvg_zero hsum, fedProxRoundInit_succ_eq_avg_end]
    rw [hlink, integral_sub (integrable_comp_of_hasLipschitzGrad hf_glob (memLp_two_fedProxAvg
        hg_meas hξ_meas fun t' k' i h ↦ h.elim (fun ⟨ht', hk'⟩ ↦ hg_L2 t' k' i (.inl ⟨ht', hk'⟩))
          fun ⟨_, hk'⟩ ↦ absurd hk' (Nat.not_lt_zero _)))
      (integrable_comp_of_hasLipschitzGrad hf_glob (memLp_two_fedProxAvg hg_meas hξ_meas hg_L2))]
  have hsum_rhs : ∑ k ∈ Finset.range E,
        ((∫ ω, globalObj p f (fedProxAvg p α γ E w0 g ξ t k ω) ∂ℙ -
          ∫ ω, globalObj p f (fedProxAvg p α γ E w0 g ξ t (k + 1) ω) ∂ℙ) +
        ((γ t) ^ 2 * L / 2) * σ ^ 2 * weightSqSum p + γ t *
          (α ^ 2 * (γ t) ^ 2 * (k : ℝ) ^ 2 * G ^ 2 +
            4 * L ^ 2 * (γ t) ^ 2 * (k : ℝ) ^ 2 * G ^ 2)) ≤
      (∫ ω, (globalObj p f (fedProxAvg p α γ E w0 g ξ t 0 ω) -
        globalObj p f (fedProxAvg p α γ E w0 g ξ (t + 1) 0 ω)) ∂ℙ) +
        (E : ℝ) * (((γ t) ^ 2 * L / 2) * σ ^ 2 * weightSqSum p) +
        (γ t * (α ^ 2 * (γ t) ^ 2 * G ^ 2 + 4 * L ^ 2 * (γ t) ^ 2 * G ^ 2)) *
          ((E : ℝ) ^ 3 / 3) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [htele, show ∑ k ∈ Finset.range E, γ t * (α ^ 2 * (γ t) ^ 2 * (k : ℝ) ^ 2 * G ^ 2 +
        4 * L ^ 2 * (γ t) ^ 2 * (k : ℝ) ^ 2 * G ^ 2) =
        (γ t * (α ^ 2 * (γ t) ^ 2 * G ^ 2 + 4 * L ^ 2 * (γ t) ^ 2 * G ^ 2)) *
          ∑ k ∈ Finset.range E, (k : ℝ) ^ 2 by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring]
    linarith [mul_le_mul_of_nonneg_left (sum_sq_range_le_cube_div_three E)
      (by positivity : 0 ≤ γ t * (α ^ 2 * (γ t) ^ 2 * G ^ 2 + 4 * L ^ 2 * (γ t) ^ 2 * G ^ 2))]
  have hmul := mul_le_mul_of_nonneg_left (hsum_all.trans hsum_rhs)
    (by positivity : 0 ≤ 4 / (γ t * E))
  have hlhs : (4 / (γ t * (E : ℝ))) * ((γ t / 4) * ∑ k ∈ Finset.range E,
      ∫ ω, ‖gradient (globalObj p f) (fedProxAvg p α γ E w0 g ξ t k ω)‖ ^ 2 ∂ℙ) =
      (1 / (E : ℝ)) * ∑ k ∈ Finset.range E,
        ∫ ω, ‖gradient (globalObj p f) (fedProxAvg p α γ E w0 g ξ t k ω)‖ ^ 2 ∂ℙ := by
    field_simp [hγ0.ne', hE_pos.ne']
  have hα_half : 2 * α * γ t ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hγα (by positivity : 0 ≤ 2 * α)
    rwa [mul_one_div, div_self (by positivity : 2 * α ≠ 0)] at this
  have h1 : (4 / (γ t * (E : ℝ))) * ((E : ℝ) * (((γ t) ^ 2 * L / 2) * σ ^ 2 * weightSqSum p)) =
      2 * γ t * L * σ ^ 2 * weightSqSum p := by
    field_simp [hγ0.ne', hE_pos.ne']
    ring
  have h2 : (4 / (γ t * (E : ℝ))) * ((γ t * (α ^ 2 * (γ t) ^ 2 * G ^ 2 +
        4 * L ^ 2 * (γ t) ^ 2 * G ^ 2)) * ((E : ℝ) ^ 3 / 3)) =
      (4 / 3) * α ^ 2 * (γ t) ^ 2 * (E : ℝ) ^ 2 * G ^ 2 +
        (16 / 3) * (γ t) ^ 2 * L ^ 2 * (E : ℝ) ^ 2 * G ^ 2 := by
    field_simp [hγ0.ne', hE_pos.ne']
    ring
  have h3 : (4 / 3) * α ^ 2 * (γ t) ^ 2 * (E : ℝ) ^ 2 * G ^ 2 ≤
      2 * γ t * α * (E : ℝ) ^ 2 * G ^ 2 + (γ t) ^ 3 * α ^ 2 * L * (E : ℝ) ^ 2 * G ^ 2 / 2 := by
    have : 0 ≤ α * γ t * (E : ℝ) ^ 2 * G ^ 2 := by positivity
    have : 0 ≤ (γ t) ^ 3 * α ^ 2 * L * (E : ℝ) ^ 2 * G ^ 2 / 2 := by positivity
    nlinarith
  have h4 : (16 / 3) * (γ t) ^ 2 * L ^ 2 * (E : ℝ) ^ 2 * G ^ 2 ≤
      8 * (γ t) ^ 2 * L ^ 2 * (E : ℝ) ^ 2 * G ^ 2 := by
    have : 0 ≤ (γ t) ^ 2 * L ^ 2 * (E : ℝ) ^ 2 * G ^ 2 := by positivity
    nlinarith
  rw [hlhs, mul_add, mul_add, h1, h2] at hmul
  linarith

/-- **Theorem 2** (`main.tex`, `theorem:convergence_fedprox_nonconvex`):
nonconvex FedProx convergence with `γ = (2 (α + L) √(T E))⁻¹` and uniformly sampled `ŵ_T`. -/
theorem theorem_convergence_fedprox_nonconvex [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {α L G σ f_inf : ℝ} (hα : 0 < α) (hL : 0 < L)
    {T E : ℕ} (hT : 1 ≤ T) (hE : 1 ≤ E) {p : Fin C → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i : Fin C, p i = 1) {f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradient (f i)))
    (hf_inf : ∀ w, f_inf ≤ globalObj p f w) (w0 : EuclideanSpace ℝ (Fin D))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' i, Measurable (ξ t' k' i))
    (hξ_indep : iIndepFun (fun idx : ℕ × ℕ × Fin C ↦ ξ idx.1 idx.2.1 idx.2.2) ℙ)
    (h_unbiased : ∀ t' < T, ∀ k' < E, ∀ i w, ∫ ω, g i w (ξ t' k' i ω) ∂ℙ = gradient (f i) w)
    (h_int_g : ∀ t' < T, ∀ k' < E, ∀ i w, Integrable (fun ω ↦ g i w (ξ t' k' i ω)) ℙ)
    (h_var : ∀ t' < T, ∀ k' < E, ∀ i w,
      ∫ ω, ‖g i w (ξ t' k' i ω) - gradient (f i) w‖ ^ 2 ∂ℙ ≤ σ ^ 2)
    (hg_L2 : ∀ t' < T, ∀ k' < E, ∀ i, Integrable (fun ω ↦ ‖g i (fedProxLocal p α
      (fun _ ↦ (2 * (α + L) * Real.sqrt ((T : ℝ) * (E : ℝ)))⁻¹) E w0 g ξ t' k' i ω)
      (ξ t' k' i ω)‖ ^ 2) ℙ)
    (hG : ∀ t' < T, ∀ k' < E, ∀ i, ∫ ω, ‖g i (fedProxLocal p α
      (fun _ ↦ (2 * (α + L) * Real.sqrt ((T : ℝ) * (E : ℝ)))⁻¹) E w0 g ξ t' k' i ω)
      (ξ t' k' i ω)‖ ^ 2 ∂ℙ ≤ G ^ 2) :
    let Lα := α + L
    let γ : ℕ → ℝ := fun _ ↦ (2 * Lα * Real.sqrt ((T : ℝ) * (E : ℝ)))⁻¹
    let Δ := globalObj p f w0 - f_inf
    let S := weightSqSum p
    ∫ z : Ω × (Fin T × Fin E),
        ‖gradient (globalObj p f)
          (fedProxAvg p α γ E w0 g ξ z.2.1.val z.2.2.val z.1)‖ ^ 2
        ∂(ℙ.prod (uniformPairMeasure T E)) ≤
      (1 / Real.sqrt (T : ℝ)) * (8 * Lα * Δ / Real.sqrt (E : ℝ) +
        L * S * σ ^ 2 / (Lα * Real.sqrt (E : ℝ)) + α * ((E : ℝ) ^ ((3 : ℝ) / 2)) * G ^ 2 / Lα) +
      2 * L ^ 2 * (E : ℝ) * G ^ 2 / (Lα ^ 2 * (T : ℝ)) +
      α ^ 2 * L * Real.sqrt (E : ℝ) * G ^ 2 / (16 * Lα ^ 3 * ((T : ℝ) ^ ((3 : ℝ) / 2))) := by
  intro Lα γ Δ S
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hE_pos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtTE1 : 1 ≤ Real.sqrt ((T : ℝ) * (E : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hT) (by exact_mod_cast hE))
  have hsqrtT_pos := Real.sqrt_pos.mpr hT_pos
  have hsqrtE_pos := Real.sqrt_pos.mpr hE_pos
  have hLα : 0 < Lα := add_pos hα hL
  have hγ0 : 0 < γ 0 := by dsimp only [γ]; positivity
  have hγL : γ 0 ≤ 1 / L := by
    dsimp only [γ, Lα]
    rw [one_div]
    exact inv_anti₀ hL (by nlinarith [hα.le, hL.le, hsqrtTE1])
  have hγα : γ 0 ≤ 1 / (2 * α) := by
    dsimp only [γ, Lα]
    rw [one_div]
    exact inv_anti₀ (by positivity) (by nlinarith [hα.le, hL.le, hsqrtTE1])
  have hf_glob := hasLipschitzGrad_globalObj hp hsum hf_sm
  have hF_int : ∀ (t : Fin T) (k : Fin E), Integrable (fun ω ↦
      ‖gradient (globalObj p f) (fedProxAvg p α γ E w0 g ξ t.val k.val ω)‖ ^ 2) ℙ := fun t k ↦
    integrable_norm_sq_of_memLp_two (memLp_gradient_comp_of_hasLipschitzGrad hf_glob
      (memLp_two_fedProxAvg hg_meas hξ_meas fun t' k' i h ↦ h.elim
        (fun ⟨ht', hk'⟩ ↦ hg_L2 t' (lt_trans ht' t.isLt) k' hk' i)
        fun ⟨ht_eq, hk'⟩ ↦ ht_eq ▸ hg_L2 t.val t.isLt k' (lt_trans hk' k.isLt) i))
  change ∫ z : Ω × (Fin T × Fin E),
      ‖gradient (globalObj p f) (fedProxAvg p α γ E w0 g ξ z.2.1.val z.2.2.val z.1)‖ ^ 2
      ∂(ℙ.prod (uniformPairMeasure T E)) ≤ _
  rw [integral_prod_uniformPairMeasure hT hE _ hF_int, show (1 / ((T : ℝ) * (E : ℝ))) *
      ∑ t : Fin T, ∑ k : Fin E,
        ∫ ω, ‖gradient (globalObj p f) (fedProxAvg p α γ E w0 g ξ t.val k.val ω)‖ ^ 2 ∂ℙ =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ((1 / (E : ℝ)) * ∑ k ∈ Finset.range E,
        ∫ ω, ‖gradient (globalObj p f)
          (fedProxAvg p α γ E w0 g ξ t k ω)‖ ^ 2 ∂ℙ) from by
    rw [Fin.sum_univ_eq_sum_range (fun t ↦ ∑ k : Fin E,
      ∫ ω, ‖gradient (globalObj p f) (fedProxAvg p α γ E w0 g ξ t k.val ω)‖ ^ 2 ∂ℙ) T]
    simp_rw [fun t : ℕ ↦ Fin.sum_univ_eq_sum_range (fun k ↦
      ∫ ω, ‖gradient (globalObj p f) (fedProxAvg p α γ E w0 g ξ t k ω)‖ ^ 2 ∂ℙ) E,
      ← Finset.mul_sum]
    ring]
  have hsum_rounds := Finset.sum_le_sum fun t (ht : t ∈ Finset.range T) ↦
    lemma_fedprox_nonconvex_single_round_global_progress (γ := γ) (t := t) hα hL hE hγ0
      (le_min hγL hγα) hp hsum hf_sm w0 hg_meas hξ_meas hξ_indep (h_unbiased t (mem_range.mp ht))
      (h_int_g t (mem_range.mp ht)) (h_var t (mem_range.mp ht))
      (fun t' k' i h ↦ h.elim
        (fun ⟨ht', hk'⟩ ↦ hg_L2 t' (lt_trans ht' (mem_range.mp ht)) k' hk' i)
        fun ⟨ht_eq, hk'⟩ ↦ ht_eq ▸ hg_L2 t (mem_range.mp ht) k' hk' i)
      (fun k' hk' i ↦ hG t (mem_range.mp ht) k' hk' i)
  have hwbar_int : ∀ r ≤ T, Integrable
      (fun ω ↦ globalObj p f (fedProxAvg p α γ E w0 g ξ r 0 ω)) ℙ := fun r hr ↦
    integrable_comp_of_hasLipschitzGrad hf_glob
      (memLp_two_fedProxAvg hg_meas hξ_meas fun t' k' i h ↦
        h.elim (fun ⟨ht', hk'⟩ ↦ hg_L2 t' (lt_of_lt_of_le ht' hr) k' hk' i)
          fun ⟨_, hk'⟩ ↦ absurd hk' (Nat.not_lt_zero _))
  have htele : ∑ t ∈ Finset.range T, ∫ ω, (globalObj p f (fedProxAvg p α γ E w0 g ξ t 0 ω) -
        globalObj p f (fedProxAvg p α γ E w0 g ξ (t + 1) 0 ω)) ∂ℙ =
      globalObj p f w0 - ∫ ω, globalObj p f (fedProxAvg p α γ E w0 g ξ T 0 ω) ∂ℙ := by
    rw [Finset.sum_congr rfl fun t ht ↦ integral_sub (hwbar_int t (mem_range.mp ht).le)
        (hwbar_int (t + 1) (mem_range.mp ht)),
      Finset.sum_range_sub' (fun r ↦ ∫ ω, globalObj p f (fedProxAvg p α γ E w0 g ξ r 0 ω) ∂ℙ) T,
      show (fun ω ↦ globalObj p f (fedProxAvg p α γ E w0 g ξ 0 0 ω)) =
        fun _ ↦ globalObj p f w0 from funext fun _ ↦ by
        rw [fedProxAvg_zero hsum, fedProxRoundInit_zero],
      integral_const, probReal_univ, one_smul]
  have hΔ_bound :
      globalObj p f w0 - ∫ ω, globalObj p f (fedProxAvg p α γ E w0 g ξ T 0 ω) ∂ℙ ≤ Δ := by
    have hm := integral_mono (integrable_const f_inf) (hwbar_int T le_rfl) fun ω ↦ hf_inf _
    simp only [integral_const, probReal_univ, one_smul] at hm
    dsimp only [Δ]
    linarith
  simp_rw [show ∀ t' : ℕ, γ t' = γ 0 from fun _ ↦ rfl] at hsum_rounds
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    at hsum_rounds
  rw [show ∑ t ∈ Finset.range T, (4 / (γ 0 * (E : ℝ))) *
      ∫ ω, (globalObj p f (fedProxAvg p α γ E w0 g ξ t 0 ω) -
        globalObj p f (fedProxAvg p α γ E w0 g ξ (t + 1) 0 ω)) ∂ℙ = (4 / (γ 0 * (E : ℝ))) *
        (globalObj p f w0 - ∫ ω, globalObj p f (fedProxAvg p α γ E w0 g ξ T 0 ω) ∂ℙ)
    by rw [← Finset.mul_sum, htele]] at hsum_rounds
  have hmul := mul_le_mul_of_nonneg_left hsum_rounds (by positivity : 0 ≤ 1 / (T : ℝ))
  have hcoeff1 : (1 / (T : ℝ)) * ((4 / (γ 0 * (E : ℝ))) *
      (globalObj p f w0 - ∫ ω, globalObj p f (fedProxAvg p α γ E w0 g ξ T 0 ω) ∂ℙ)) ≤
      (4 / (γ 0 * (T : ℝ) * (E : ℝ))) * Δ :=
    (by ring : (1 / (T : ℝ)) * ((4 / (γ 0 * (E : ℝ))) * (globalObj p f w0 -
        ∫ ω, globalObj p f (fedProxAvg p α γ E w0 g ξ T 0 ω) ∂ℙ)) =
      (4 / (γ 0 * (T : ℝ) * (E : ℝ))) * (globalObj p f w0 -
        ∫ ω, globalObj p f (fedProxAvg p α γ E w0 g ξ T 0 ω) ∂ℙ)).le.trans
      (mul_le_mul_of_nonneg_left hΔ_bound (by positivity))
  have hcoeff2 : (1 / (T : ℝ)) * (↑T * (2 * γ 0 * L * σ ^ 2 * S) +
      ↑T * (2 * γ 0 * α * ↑E ^ 2 * G ^ 2) + ↑T * (8 * γ 0 ^ 2 * L ^ 2 * ↑E ^ 2 * G ^ 2) +
      ↑T * (γ 0 ^ 3 * α ^ 2 * L * ↑E ^ 2 * G ^ 2 / 2)) =
      2 * γ 0 * L * σ ^ 2 * S + 2 * γ 0 * α * (E : ℝ) ^ 2 * G ^ 2 +
        8 * (γ 0) ^ 2 * L ^ 2 * (E : ℝ) ^ 2 * G ^ 2 +
        (γ 0) ^ 3 * α ^ 2 * L * (E : ℝ) ^ 2 * G ^ 2 / 2 := by field_simp [hT_pos.ne']
  have hident : (4 / (γ 0 * (T : ℝ) * (E : ℝ))) * Δ +
        (2 * γ 0 * L * σ ^ 2 * S + 2 * γ 0 * α * (E : ℝ) ^ 2 * G ^ 2 +
          8 * (γ 0) ^ 2 * L ^ 2 * (E : ℝ) ^ 2 * G ^ 2 +
          (γ 0) ^ 3 * α ^ 2 * L * (E : ℝ) ^ 2 * G ^ 2 / 2) =
      (1 / Real.sqrt (T : ℝ)) * (8 * Lα * Δ / Real.sqrt (E : ℝ) +
        L * S * σ ^ 2 / (Lα * Real.sqrt (E : ℝ)) + α * ((E : ℝ) ^ ((3 : ℝ) / 2)) * G ^ 2 / Lα) +
      2 * L ^ 2 * (E : ℝ) * G ^ 2 / (Lα ^ 2 * (T : ℝ)) +
      α ^ 2 * L * Real.sqrt (E : ℝ) * G ^ 2 / (16 * Lα ^ 3 * ((T : ℝ) ^ ((3 : ℝ) / 2))) := by
    have hrpow : ∀ {x : ℝ}, 0 < x → x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := fun hx ↦ by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have h2 : ∀ {x : ℝ}, 0 ≤ x → Real.sqrt x ^ 2 = x := fun hx ↦ Real.sq_sqrt hx
    have h3 : ∀ {x : ℝ}, 0 ≤ x → Real.sqrt x ^ 3 = x * Real.sqrt x := fun hx ↦ by
      rw [pow_succ, h2 hx]
    have h4 : ∀ {x : ℝ}, 0 ≤ x → Real.sqrt x ^ 4 = x ^ 2 := fun hx ↦ by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2 hx]
    dsimp only [γ]
    rw [Real.sqrt_mul hT_pos.le (E : ℝ), hrpow hE_pos, hrpow hT_pos]
    field_simp [hsqrtT_pos.ne', hsqrtE_pos.ne', hLα.ne']
    ring_nf
    rw [h2 hT_pos.le, h2 hE_pos.le, h3 hT_pos.le, h3 hE_pos.le, h4 hT_pos.le, h4 hE_pos.le]
    ring
  rw [mul_add] at hmul
  dsimp only [S] at hcoeff2 hident ⊢
  exact (hmul.trans (add_le_add hcoeff1 hcoeff2.le)).trans_eq hident

end FedProxNonConvex

/-! ### 2. Counterexample to Appendix A Line 346 Intermediate Inequality -/

section CounterexampleEq346

/-- Concrete genuine FedProx trajectory (`C = 1, D = 1, E = 2, L = 1, α = 1/2, γ = 1`) on
`Ω = Unit` with `Measure.dirac ()` satisfying all standing hypotheses of Lemma A.4 while strictly
violating the unnumbered displayed intermediate inequality at line 346 of
`appendices/analysis_fedprox.tex` (no compiled equation number exists because `main.tex` uses
`\mathtoolsset{showonlyrefs}`; the `eq346` suffix refers to source line 346) at `(t, k) = (0, 1)`
(`1/32 < 1/8`). -/
theorem counterexample_fedprox_nonconvex_eq346 :
    let p : Fin 1 → ℝ := fun _ ↦ 1
    let α : ℝ := 1 / 2
    let L : ℝ := 1
    let G : ℝ := 1
    let σ : ℝ := 1
    let f_inf : ℝ := 0
    let E : ℕ := 2
    let γ : ℕ → ℝ := fun _ ↦ 1
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
    let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) :=
      fun _ w _ ↦ w
    let ξ : ℕ → ℕ → Fin 1 → Unit → Unit := fun _ _ _ _ ↦ ()
    let w0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let ℙ : Measure Unit := Measure.dirac ()
    (0 < α ∧ 0 < L ∧ 1 ≤ E ∧ 0 < γ 0 ∧ γ 0 ≤ min (1 / L) (1 / (2 * α))) ∧
      ((∀ i, 0 ≤ p i) ∧ ∑ i : Fin 1, p i = 1) ∧
      ((∀ i, TauCeti.HasLipschitzGrad L (f i) (gradient (f i))) ∧
        ∀ w, f_inf ≤ globalObj p f w) ∧
      iIndepFun (fun idx : ℕ × ℕ × Fin 1 ↦ ξ idx.1 idx.2.1 idx.2.2) ℙ ∧
      (∀ k < E, ∀ i w, ∫ ω, g i w (ξ 0 k i ω) ∂ℙ = gradient (f i) w) ∧
      (∀ k < E, ∀ i w, ∫ ω, ‖g i w (ξ 0 k i ω) - gradient (f i) w‖ ^ 2 ∂ℙ ≤ σ ^ 2) ∧
      (∀ k < E, ∀ i, ∫ ω,
        ‖g i (fedProxLocal p α γ E w0 g ξ 0 k i ω) (ξ 0 k i ω)‖ ^ 2 ∂ℙ ≤ G ^ 2) ∧
      ((γ 0) ^ 2 * L / 2) * ∫ ω,
          ‖∑ i : Fin 1, p i • g i (fedProxLocal p α γ E w0 g ξ 0 1 i ω) (ξ 0 1 i ω)‖ ^ 2 ∂ℙ +
        ((γ 0) ^ 2 * α ^ 2 * L / 8) * ∫ ω,
          ‖fedProxAvg p α γ E w0 g ξ 0 0 ω - fedProxAvg p α γ E w0 g ξ 0 1 ω‖ ^ 2 ∂ℙ <
        (L / 2) * ∫ ω,
          ‖(α * γ 0) • (fedProxAvg p α γ E w0 g ξ 0 0 ω - fedProxAvg p α γ E w0 g ξ 0 1 ω) -
            γ 0 • ∑ i : Fin 1, p i •
              g i (fedProxLocal p α γ E w0 g ξ 0 1 i ω) (ξ 0 1 i ω)‖ ^ 2 ∂ℙ := by
  intro p α L G σ f_inf E γ f g ξ w0 ℙ
  have hgrad : ∀ (i : Fin 1) (w : EuclideanSpace ℝ (Fin 1)), HasGradientAt (f i) w w := fun i w ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.mpr
      (by
        have heq : f i = fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 / 2 := by
          ext x
          dsimp only [f]
          ring
        exact heq ▸
          (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 1))).hasFDerivAt w)
  have hgrad_eq : ∀ (i : Fin 1) w, gradient (f i) w = w := fun i w ↦ (hgrad i w).gradient
  have hsm : ∀ i : Fin 1, TauCeti.HasLipschitzGrad L (f i) (gradient (f i)) := fun i ↦
    (hasLipschitzGrad_gradient_iff (by norm_num)).mpr
      ⟨fun w ↦ (hgrad i w).differentiableAt, fun v w ↦ by simp [hgrad_eq, L]⟩
  have hind : iIndepFun (fun idx : ℕ × ℕ × Fin 1 ↦ ξ idx.1 idx.2.1 idx.2.2) ℙ := by
    rw [ProbabilityTheory.iIndepFun_iff]
    intro s f' _
    by_cases h : ∀ i ∈ s, () ∈ f' i
    · have hu : ∀ i ∈ s, f' i = Set.univ := fun i hi ↦ by
        ext ⟨⟩
        simpa using h i hi
      have hI : (⋂ i ∈ s, f' i) = Set.univ := by
        ext ⟨⟩
        simpa using h
      rw [hI, Finset.prod_eq_one fun i hi' ↦ by rw [hu i hi']; simp [ℙ]]
      simp [ℙ]
    · push Not at h
      rcases h with ⟨j, hjs, hj⟩
      have hI : (⋂ i ∈ s, f' i) = ∅ := by
        ext ⟨⟩
        simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
        exact ⟨j, hjs, hj⟩
      have hfj : f' j = ∅ := by
        ext ⟨⟩
        simpa using hj
      rw [hI, measure_empty]
      exact (Finset.prod_eq_zero hjs (by rw [hfj, measure_empty])).symm
  have hw0_norm : ‖w0‖ = 1 := by simp [w0]
  have hw00 : ∀ i ω, fedProxLocal p α γ E w0 g ξ 0 0 i ω = w0 := fun _ _ ↦ by
    rw [fedProxLocal_zero, fedProxRoundInit_zero]
  have hw01 : ∀ i ω, fedProxLocal p α γ E w0 g ξ 0 1 i ω = 0 := fun _ _ ↦ by
    rw [fedProxLocal_succ, hw00, fedProxRoundInit_zero]
    dsimp only [α, γ, g]
    module
  have hbar00 : ∀ ω, fedProxAvg p α γ E w0 g ξ 0 0 ω = w0 := fun _ ↦ by
    simp [fedProxAvg_def, hw00, p]
  have hbar01 : ∀ ω, fedProxAvg p α γ E w0 g ξ 0 1 ω = 0 := fun _ ↦ by
    simp [fedProxAvg_def, hw01, p]
  refine ⟨⟨by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩,
    ⟨fun _ ↦ by norm_num, by simp [p]⟩,
    ⟨hsm, fun w ↦ by rw [globalObj_def]; simp only [p, f, f_inf, Fin.sum_univ_one]; positivity⟩,
    hind, fun k _ i w ↦ by simp [g, hgrad_eq, ℙ], fun k _ i w ↦ by simp [g, hgrad_eq, σ, ℙ],
    fun k hk i ↦ by rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
      simp [g, hw00, hw01, hw0_norm, G, ℙ], ?_⟩
  simp only [hbar00, hbar01, hw01, p, g, α, γ, L, sub_zero, Fin.sum_univ_one, one_smul,
    smul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero,
    mul_zero, zero_add, norm_smul, Real.norm_eq_abs, hw0_norm, mul_one, sq_abs, integral_const,
    probReal_univ, ℙ]
  norm_num

end CounterexampleEq346

end Papers.arxiv_2410_05545
