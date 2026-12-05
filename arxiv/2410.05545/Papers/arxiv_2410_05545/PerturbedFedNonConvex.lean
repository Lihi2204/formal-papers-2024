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
public import Papers.arxiv_2410_05545.PerturbedFedIterates

/-!
# Perturbed Federated Algorithm Nonconvex Convergence Analysis and Optimal Local Steps

Nonconvex convergence guarantees for Algorithm 1 under full participation (`arXiv:2410.05545v1`,
Section 4.2 and Appendix B.2, `appendices/analysis_our_algorithm.tex` L286–368), proved under
standard Lean axioms on canonical `TauCeti.HasLipschitzGrad` and `uniformPairMeasure` carriers.

## Main declarations
- `lemma_our_algorithm_nonconvex_single_round_global_progress`: Lemma B.4, single-round nonconvex
  progress for `γ_t ≤ 1 / L`.
- `theorem_convergence_our_algorithm_nonconvex`: Theorem 4, `O(1 / √(T E) + E / T)` nonconvex
  convergence rate for `γ = (2 L √(T E))⁻¹` under `uniformPairMeasure T E`.
- `nonconvexRateFn`, `optimalNonconvexLocalSteps`, `nonconvexRateFn_optimal_eq`,
  `nonconvexRateFn_optimal_le`, `corollary_our_algorithm_optimal_local_steps`,
  `corollary_our_algorithm_theta_cube_root_steps`: Corollary 1, exact optimal local step choice
  `E_opt = (A / (2 B)) ^ (2 / 3) T ^ (1 / 3)` and `O(T ^ (-2 / 3))` nonconvex rate.
-/

public section

namespace Papers.arxiv_2410_05545

open scoped BigOperators RealInnerProductSpace
open MeasureTheory ProbabilityTheory Finset

/-! ### 1. Nonconvex Convergence Analysis (Lemma B.4 and Theorem 4) -/

section PerturbedFedNonConvex

variable {D C : ℕ} {Ω Ξ : Type*}

private theorem perturbed_nonconvex_step_le [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {P : Matrix (Fin C) (Fin C) ℝ}
    (hPsymm : ∀ i j, P i j = P j i) (hPnonneg : ∀ i j, 0 ≤ P i j)
    (hp_pos : ∀ i, 0 < ∑ j : Fin C, P i j) (hPsum : ∑ i : Fin C, ∑ j : Fin C, P i j = 1)
    {β L G σ : ℝ} {γ : ℕ → ℝ} {E t k : ℕ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L) (hγ0 : 0 < γ t) (hγL : γ t ≤ 1 / L) (hk : k < E)
    {f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradient (f i)))
    (w0 : EuclideanSpace ℝ (Fin D))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' i, Measurable (ξ t' k' i))
    (hξ_indep : iIndepFun (fun idx : ℕ × ℕ × Fin C ↦ ξ idx.1 idx.2.1 idx.2.2) ℙ)
    (h_unbiased : ∀ i w, ∫ ω, g i w (ξ t k i ω) ∂ℙ = gradient (f i) w)
    (h_int_g : ∀ i w, Integrable (fun ω ↦ g i w (ξ t k i ω)) ℙ)
    (h_var : ∀ i w, ∫ ω, ‖g i w (ξ t k i ω) - gradient (f i) w‖ ^ 2 ∂ℙ ≤ σ ^ 2)
    (hg_L2 : ∀ t' k' (i : Fin C), (t' < t ∧ k' < E) ∨ (t' = t ∧ k' < E) → Integrable (fun ω ↦
      ‖g i (perturbedTilde P β γ E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2) ℙ)
    (hG : ∀ t' ≤ t, ∀ k' < E, ∀ i : Fin C, ∫ ω,
      ‖g i (perturbedTilde P β γ E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2 ∂ℙ ≤ G ^ 2) :
    let p : Fin C → ℝ := fun i ↦ ∑ j : Fin C, P i j
    (γ t / 2) *
        ∫ ω, ‖gradient (globalObj p f) (perturbedAvg P β γ E w0 g ξ t k ω)‖ ^ 2 ∂ℙ ≤
      (∫ ω, globalObj p f (perturbedAvg P β γ E w0 g ξ t k ω) ∂ℙ -
        ∫ ω, globalObj p f (perturbedAvg P β γ E w0 g ξ t (k + 1) ω) ∂ℙ) +
      ((γ t) ^ 2 * L / 2) * weightSqSum p * σ ^ 2 +
      2 * (γ t) ^ 3 * L ^ 2 * (E : ℝ) ^ 2 * G ^ 2 *
        (4 + (1 - β) ^ 2 +
          if 1 ≤ t then 8 * (γ (t - 1)) ^ 2 / (γ t) ^ 2 * (1 - 1 / β) ^ 2 else 0) := by
  intro p
  have hp : ∀ i : Fin C, 0 ≤ p i := fun i ↦ Finset.sum_nonneg fun j _ ↦ hPnonneg i j
  have hf_glob := hasLipschitzGrad_globalObj hp hPsum hf_sm
  let wbar := perturbedAvg P β γ E w0 g ξ t
  let wtilde := perturbedTilde P β γ E w0 g ξ t k
  obtain ⟨hwbar_k_L2, _, hwbar_succ_L2, hw_L2⟩ := perturbed_step_L2 hk hg_meas hξ_meas hg_L2
  let x_vec : Ω → EuclideanSpace ℝ (Fin D) := fun ω ↦ gradient (globalObj p f) (wbar k ω)
  let gbar : Ω → EuclideanSpace ℝ (Fin D) :=
    fun ω ↦ ∑ i : Fin C, p i • gradient (f i) (wtilde i ω)
  let e_noise : Ω → EuclideanSpace ℝ (Fin D) := fun ω ↦
    ∑ i : Fin C, p i • (g i (wtilde i ω) (ξ t k i ω) - gradient (f i) (wtilde i ω))
  let U : Ω → EuclideanSpace ℝ (Fin D) := fun ω ↦ γ t • x_vec ω - ((γ t) ^ 2 * L) • gbar ω
  let y : Ω → ℝ := fun ω ↦ (1 / 2 : ℝ) * ‖gbar ω - x_vec ω‖ ^ 2
  have hstep_eq : ∀ ω, wbar (k + 1) ω - wbar k ω = -(γ t) • (gbar ω + e_noise ω) := fun ω ↦ by
    have hsum_eq : ∑ i : Fin C, p i • g i (wtilde i ω) (ξ t k i ω) = gbar ω + e_noise ω := by
      simp only [gbar, e_noise, smul_sub, Finset.sum_sub_distrib]
      abel
    dsimp only [wbar]
    rw [perturbedAvg_succ, show ∑ i : Fin C, (∑ j : Fin C, P i j) •
      g i (perturbedTilde P β γ E w0 g ξ t k i ω) (ξ t k i ω) = gbar ω + e_noise ω from hsum_eq,
      neg_smul]
    abel
  have hLγ : L * γ t ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hγL hL.le
    rwa [mul_one_div, div_self hL.ne'] at this
  have hpt_comb : ∀ ω, globalObj p f (wbar (k + 1) ω) - globalObj p f (wbar k ω) ≤
      γ t * (-(1 / 2 : ℝ) * ‖x_vec ω‖ ^ 2 + y ω + 0) -
        ⟪U ω, e_noise ω⟫ + ((γ t) ^ 2 * L / 2) * ‖e_noise ω‖ ^ 2 := fun ω ↦ by
    have hdesc := hf_glob.apply_le_add_inner_add_div_norm_sq (wbar k ω) (wbar (k + 1) ω)
    rw [hstep_eq ω] at hdesc
    have h1 : ⟪x_vec ω, -(γ t) • (gbar ω + e_noise ω)⟫ =
        -(γ t) * ⟪x_vec ω, gbar ω⟫ - γ t * ⟪x_vec ω, e_noise ω⟫ := by
      rw [inner_smul_right, inner_add_right]
      ring
    have h2 : (L / 2) * ‖-(γ t) • (gbar ω + e_noise ω)‖ ^ 2 =
        ((γ t) ^ 2 * L / 2) * ‖gbar ω‖ ^ 2 + ((γ t) ^ 2 * L) * ⟪gbar ω, e_noise ω⟫ +
          ((γ t) ^ 2 * L / 2) * ‖e_noise ω‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs, norm_add_sq_real]
      ring
    have h3 : ⟪U ω, e_noise ω⟫ =
        γ t * ⟪x_vec ω, e_noise ω⟫ - ((γ t) ^ 2 * L) * ⟪gbar ω, e_noise ω⟫ := by
      simp only [U, inner_sub_left, inner_smul_left, conj_trivial]
    have h4 : y ω = (1 / 2 : ℝ) * ‖gbar ω‖ ^ 2 - ⟪x_vec ω, gbar ω⟫ +
        (1 / 2 : ℝ) * ‖x_vec ω‖ ^ 2 := by
      dsimp only [y]
      rw [norm_sub_sq_real, real_inner_comm (gbar ω) (x_vec ω)]
      ring
    have hdrop : 0 ≤ (γ t * (1 - L * γ t) / 2) * ‖gbar ω‖ ^ 2 := by
      have : 0 ≤ 1 - L * γ t := sub_nonneg.mpr hLγ
      positivity
    have hquad : -(γ t) * ⟪x_vec ω, gbar ω⟫ + ((γ t) ^ 2 * L / 2) * ‖gbar ω‖ ^ 2 ≤
        γ t * (-(1 / 2 : ℝ) * ‖x_vec ω‖ ^ 2 + y ω + 0) := by
      have hid : γ t * (-(1 / 2 : ℝ) * ‖x_vec ω‖ ^ 2 + y ω + 0) -
          (-(γ t) * ⟪x_vec ω, gbar ω⟫ + ((γ t) ^ 2 * L / 2) * ‖gbar ω‖ ^ 2) =
          (γ t * (1 - L * γ t) / 2) * ‖gbar ω‖ ^ 2 := by
        rw [h4]
        ring
      linarith
    change globalObj p f (wbar (k + 1) ω) ≤
      globalObj p f (wbar k ω) + ⟪x_vec ω, -(γ t) • (gbar ω + e_noise ω)⟫ +
        L / 2 * ‖-(γ t) • (gbar ω + e_noise ω)‖ ^ 2 at hdesc
    linarith
  have hx_dep : DependsOnlyOn ξ (pastIndices C E t k) x_vec :=
    (dependsOnlyOn_perturbedAvg P β γ E w0 hg_meas ξ t k).comp
      hf_glob.continuous_grad.measurable
  have hgbar_dep : DependsOnlyOn ξ (pastIndices C E t k) gbar :=
    DependsOnlyOn.finsetSum Finset.univ fun i _ ↦
      ((dependsOnlyOn_perturbedTilde P β γ E w0 hg_meas ξ t k i).comp
        (hf_sm i).continuous_grad.measurable).const_smul (p i)
  have hU_dep : DependsOnlyOn ξ (pastIndices C E t k) U :=
    (hx_dep.const_smul (γ t)).sub (hgbar_dep.const_smul ((γ t) ^ 2 * L))
  have hx_L2 : MemLp x_vec 2 ℙ := memLp_gradient_comp_of_hasLipschitzGrad hf_glob hwbar_k_L2
  have hgbar_L2 : MemLp gbar 2 ℙ :=
    memLp_two_finsetSum Finset.univ fun i _ ↦
      (memLp_gradient_comp_of_hasLipschitzGrad (hf_sm i) (hw_L2 i)).const_smul (p i)
  have hU_L2 : MemLp U 2 ℙ := (hx_L2.const_smul (γ t)).sub (hgbar_L2.const_smul ((γ t) ^ 2 * L))
  obtain ⟨he_L2, hcross, hvar⟩ := perturbed_step_noise_ortho_and_var hf_sm hg_meas hξ_meas
    hξ_indep h_unbiased h_int_g h_var (fun i ↦ hg_L2 t k i (.inr ⟨rfl, hk⟩)) hw_L2 hU_dep hU_L2
  have hint_div : ∀ i : Fin C, Integrable (fun ω ↦ ‖wbar k ω - wtilde i ω‖ ^ 2) ℙ := fun i ↦
    integrable_norm_sq_of_memLp_two (hwbar_k_L2.sub (hw_L2 i))
  have hint_sum_div : Integrable (fun ω ↦ ∑ i : Fin C, p i * ‖wbar k ω - wtilde i ω‖ ^ 2) ℙ :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hint_div i).const_mul (p i)
  have hy_int : Integrable y ℙ :=
    (integrable_norm_sq_of_memLp_two (hgbar_L2.sub hx_L2)).const_mul _
  have hy_pt : ∀ ω, y ω ≤ (L ^ 2 / 2) * ∑ i : Fin C, p i * ‖wbar k ω - wtilde i ω‖ ^ 2 :=
    fun ω ↦ by
    have hdiff : gbar ω - x_vec ω =
        ∑ i : Fin C, p i • (gradient (f i) (wtilde i ω) - gradient (f i) (wbar k ω)) := by
      dsimp only [gbar, x_vec]
      rw [gradient_globalObj (fun i ↦ differentiable_of_hasLipschitzGrad (hf_sm i))]
      simp only [smul_sub, Finset.sum_sub_distrib]
    have hcs := norm_sq_convex_sum_le Finset.univ p
      (fun i ↦ gradient (f i) (wtilde i ω) - gradient (f i) (wbar k ω)) (fun i _ ↦ hp i) hPsum
    have hlip_sum :
        ∑ i : Fin C, p i * ‖gradient (f i) (wtilde i ω) - gradient (f i) (wbar k ω)‖ ^ 2 ≤
          L ^ 2 * ∑ i : Fin C, p i * ‖wbar k ω - wtilde i ω‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 := (hf_sm i).lipschitz (wtilde i ω) (wbar k ω)
      rw [norm_sub_rev (wtilde i ω) (wbar k ω)] at h1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow] at h2
      exact (mul_le_mul_of_nonneg_left h2 (hp i)).trans_eq (by ring)
    dsimp only [y]
    rw [hdiff]
    linarith [mul_le_mul_of_nonneg_left (hcs.trans hlip_sum) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hy_mono : ∫ ω, y ω ∂ℙ ≤
      (L ^ 2 / 2) * ∫ ω, ∑ i : Fin C, p i * ‖wbar k ω - wtilde i ω‖ ^ 2 ∂ℙ := by
    have hm := integral_mono hy_int (hint_sum_div.const_mul (L ^ 2 / 2)) hy_pt
    rwa [integral_const_mul (L ^ 2 / 2)] at hm
  have hdiv_le : ∫ ω, ∑ i : Fin C, p i * ‖wbar k ω - wtilde i ω‖ ^ 2 ∂ℙ ≤
      4 * (γ t) ^ 2 * (E : ℝ) ^ 2 * G ^ 2 *
        (4 + (1 - β) ^ 2 +
          if 1 ≤ t then 8 * (γ (t - 1)) ^ 2 / (γ t) ^ 2 * (1 - 1 / β) ^ 2 else 0) :=
    integral_weighted_le Finset.univ p (fun i _ ↦ hp i) hPsum (fun i _ ↦ hint_div i) fun i _ ↦
      lemma_our_algorithm_perturbed_iterates_difference hPsymm hPnonneg hp_pos hPsum hβ0 hβ1 γ
        hγ0 hk.le w0 hg_meas hξ_meas i
        (fun t' k' l h ↦ hg_L2 t' k' l (h.imp id fun ⟨ht', hk'⟩ ↦ ⟨ht', hk'.trans hk⟩))
        (fun m hm l ↦ hG t le_rfl m (hm.trans hk) l)
        (fun _ m hm l ↦ hG (t - 1) (Nat.sub_le t 1) m hm l)
  have hcomb := integral_nonconvex_step_combine (d_coeff := 1 / 2) (c := (γ t) ^ 2 * L / 2)
    (integrable_comp_of_hasLipschitzGrad hf_glob hwbar_k_L2)
    (integrable_comp_of_hasLipschitzGrad hf_glob hwbar_succ_L2)
    (integrable_norm_sq_of_memLp_two hx_L2) hy_int (integrable_const (0 : ℝ))
    (integrable_inner_of_memLp_two hU_L2 he_L2) (integrable_norm_sq_of_memLp_two he_L2)
    hcross hpt_comb
  simp only [integral_zero, add_zero] at hcomb
  have hvar_m : ((γ t) ^ 2 * L / 2) * ∫ ω, ‖e_noise ω‖ ^ 2 ∂ℙ ≤
      ((γ t) ^ 2 * L / 2) * weightSqSum p * σ ^ 2 :=
    (mul_le_mul_of_nonneg_left hvar (by positivity)).trans_eq (by ring)
  have hy_bound : γ t * ∫ ω, y ω ∂ℙ ≤
      2 * (γ t) ^ 3 * L ^ 2 * (E : ℝ) ^ 2 * G ^ 2 *
        (4 + (1 - β) ^ 2 +
          if 1 ≤ t then 8 * (γ (t - 1)) ^ 2 / (γ t) ^ 2 * (1 - 1 / β) ^ 2 else 0) :=
    (mul_le_mul_of_nonneg_left
      (hy_mono.trans (mul_le_mul_of_nonneg_left hdiv_le (by positivity : (0 : ℝ) ≤ L ^ 2 / 2)))
      hγ0.le).trans_eq (by ring)
  rw [show γ t * (1 / 2 : ℝ) = γ t / 2 by ring] at hcomb
  dsimp only [wbar, x_vec] at hcomb
  linarith [hcomb, hvar_m, hy_bound]

/-- **Lemma B.4** (`appendices/analysis_our_algorithm.tex`,
`lemma:our_algorithm_nonconvex_single_round_global_progress`):
single-round nonconvex progress of Algorithm 1 for `0 < β < 1` and `γ_t ≤ 1 / L`. -/
theorem lemma_our_algorithm_nonconvex_single_round_global_progress
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {P : Matrix (Fin C) (Fin C) ℝ} (hPsymm : ∀ i j, P i j = P j i)
    (hPnonneg : ∀ i j, 0 ≤ P i j) (hp_pos : ∀ i, 0 < ∑ j : Fin C, P i j)
    (hPsum : ∑ i : Fin C, ∑ j : Fin C, P i j = 1)
    {β L G σ : ℝ} {γ : ℕ → ℝ} {E t : ℕ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L) (hE : 1 ≤ E) (hγ0 : 0 < γ t) (hγL : γ t ≤ 1 / L)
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
    (hg_L2 : ∀ t' k' (i : Fin C), (t' < t ∧ k' < E) ∨ (t' = t ∧ k' < E) → Integrable (fun ω ↦
      ‖g i (perturbedTilde P β γ E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2) ℙ)
    (hG : ∀ t' ≤ t, ∀ k' < E, ∀ i : Fin C, ∫ ω,
      ‖g i (perturbedTilde P β γ E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2 ∂ℙ ≤ G ^ 2) :
    let p : Fin C → ℝ := fun i ↦ ∑ j : Fin C, P i j
    (1 / (E : ℝ)) * ∑ k ∈ Finset.range E,
        ∫ ω, ‖gradient (globalObj p f) (perturbedAvg P β γ E w0 g ξ t k ω)‖ ^ 2 ∂ℙ ≤
      (2 / (γ t * (E : ℝ))) * (∫ ω, (globalObj p f (perturbedAvg P β γ E w0 g ξ t 0 ω) -
        globalObj p f (perturbedAvg P β γ E w0 g ξ (t + 1) 0 ω)) ∂ℙ) +
      (γ t * L * σ ^ 2 * weightSqSum p +
        4 * (γ t) ^ 2 * L ^ 2 * (E : ℝ) ^ 2 * G ^ 2 *
          (4 + (1 - β) ^ 2 +
            if 1 ≤ t then 8 * (γ (t - 1)) ^ 2 / (γ t) ^ 2 * (1 - 1 / β) ^ 2 else 0)) := by
  intro p
  have hp : ∀ i : Fin C, 0 ≤ p i := fun i ↦ Finset.sum_nonneg fun j _ ↦ hPnonneg i j
  have hE_pos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr (by omega)
  have hf_glob := hasLipschitzGrad_globalObj hp hPsum hf_sm
  have hsum_all := Finset.sum_le_sum fun k (hk : k ∈ Finset.range E) ↦
    perturbed_nonconvex_step_le hPsymm hPnonneg hp_pos hPsum hβ0 hβ1 hL hγ0 hγL (mem_range.mp hk)
      hf_sm w0 hg_meas hξ_meas hξ_indep (h_unbiased k (mem_range.mp hk))
      (h_int_g k (mem_range.mp hk)) (h_var k (mem_range.mp hk)) hg_L2 hG
  rw [← Finset.mul_sum] at hsum_all
  have htele : ∑ k ∈ Finset.range E,
        (∫ ω, globalObj p f (perturbedAvg P β γ E w0 g ξ t k ω) ∂ℙ -
          ∫ ω, globalObj p f (perturbedAvg P β γ E w0 g ξ t (k + 1) ω) ∂ℙ) =
      ∫ ω, (globalObj p f (perturbedAvg P β γ E w0 g ξ t 0 ω) -
        globalObj p f (perturbedAvg P β γ E w0 g ξ (t + 1) 0 ω)) ∂ℙ := by
    rw [Finset.sum_range_sub'
      (fun k ↦ ∫ ω, globalObj p f (perturbedAvg P β γ E w0 g ξ t k ω) ∂ℙ) E]
    simp_rw [perturbedAvg_round_succ_zero hPsum]
    have h0_L2 := memLp_two_perturbedAvg P β γ E w0 hg_meas hξ_meas fun t' k' i h ↦
      h.elim (fun ⟨ht', hk'⟩ ↦ hg_L2 t' k' i (.inl ⟨ht', hk'⟩))
        fun ⟨_, hk'⟩ ↦ absurd hk' (Nat.not_lt_zero _)
    rw [integral_sub (integrable_comp_of_hasLipschitzGrad hf_glob h0_L2)
      (integrable_comp_of_hasLipschitzGrad hf_glob
        (memLp_two_perturbedAvg P β γ E w0 hg_meas hξ_meas hg_L2))]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    at hsum_all
  rw [htele] at hsum_all
  have hmul := mul_le_mul_of_nonneg_left hsum_all (by positivity : 0 ≤ 2 / (γ t * (E : ℝ)))
  rw [show (2 / (γ t * (E : ℝ))) * ((γ t / 2) * ∑ k ∈ Finset.range E,
        ∫ ω, ‖gradient (globalObj p f) (perturbedAvg P β γ E w0 g ξ t k ω)‖ ^ 2 ∂ℙ) =
      (1 / (E : ℝ)) * ∑ k ∈ Finset.range E,
        ∫ ω, ‖gradient (globalObj p f) (perturbedAvg P β γ E w0 g ξ t k ω)‖ ^ 2 ∂ℙ by
      field_simp [hγ0.ne', hE_pos.ne'],
    mul_add, mul_add, add_assoc,
    show (2 / (γ t * (E : ℝ))) * ((E : ℝ) * (((γ t) ^ 2 * L / 2) * weightSqSum p * σ ^ 2)) =
      γ t * L * σ ^ 2 * weightSqSum p by field_simp [hγ0.ne', hE_pos.ne'],
    show (2 / (γ t * (E : ℝ))) * ((E : ℝ) * (2 * (γ t) ^ 3 * L ^ 2 * (E : ℝ) ^ 2 * G ^ 2 *
        (4 + (1 - β) ^ 2 +
          if 1 ≤ t then 8 * (γ (t - 1)) ^ 2 / (γ t) ^ 2 * (1 - 1 / β) ^ 2 else 0))) =
      4 * (γ t) ^ 2 * L ^ 2 * (E : ℝ) ^ 2 * G ^ 2 *
        (4 + (1 - β) ^ 2 +
          if 1 ≤ t then 8 * (γ (t - 1)) ^ 2 / (γ t) ^ 2 * (1 - 1 / β) ^ 2 else 0) by
      field_simp [hγ0.ne', hE_pos.ne']; ring] at hmul
  exact hmul

/-- **Theorem 4** (`main.tex`, `theorem:convergence_our_algorithm_nonconvex`):
nonconvex convergence of Algorithm 1 with `γ = (2 L √(T E))⁻¹` and uniformly sampled `ŵ_T`. -/
theorem theorem_convergence_our_algorithm_nonconvex
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {P : Matrix (Fin C) (Fin C) ℝ} (hPsymm : ∀ i j, P i j = P j i)
    (hPnonneg : ∀ i j, 0 ≤ P i j) (hp_pos : ∀ i, 0 < ∑ j : Fin C, P i j)
    (hPsum : ∑ i : Fin C, ∑ j : Fin C, P i j = 1)
    {β L G σ f_inf : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L)
    {T E : ℕ} (hT : 1 ≤ T) (hE : 1 ≤ E)
    {f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradient (f i)))
    (hf_inf : ∀ w, f_inf ≤ globalObj (fun i ↦ ∑ j : Fin C, P i j) f w)
    (w0 : EuclideanSpace ℝ (Fin D))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' i, Measurable (ξ t' k' i))
    (hξ_indep : iIndepFun (fun idx : ℕ × ℕ × Fin C ↦ ξ idx.1 idx.2.1 idx.2.2) ℙ)
    (h_unbiased : ∀ t' < T, ∀ k' < E, ∀ i w, ∫ ω, g i w (ξ t' k' i ω) ∂ℙ = gradient (f i) w)
    (h_int_g : ∀ t' < T, ∀ k' < E, ∀ i w, Integrable (fun ω ↦ g i w (ξ t' k' i ω)) ℙ)
    (h_var : ∀ t' < T, ∀ k' < E, ∀ i w,
      ∫ ω, ‖g i w (ξ t' k' i ω) - gradient (f i) w‖ ^ 2 ∂ℙ ≤ σ ^ 2)
    (hg_L2 : ∀ t' < T, ∀ k' < E, ∀ i : Fin C, Integrable (fun ω ↦
      ‖g i (perturbedTilde P β (fun _ ↦ (2 * L * Real.sqrt ((T : ℝ) * (E : ℝ)))⁻¹) E w0 g ξ
        t' k' i ω) (ξ t' k' i ω)‖ ^ 2) ℙ)
    (hG : ∀ t' < T, ∀ k' < E, ∀ i : Fin C, ∫ ω,
      ‖g i (perturbedTilde P β (fun _ ↦ (2 * L * Real.sqrt ((T : ℝ) * (E : ℝ)))⁻¹) E w0 g ξ
        t' k' i ω) (ξ t' k' i ω)‖ ^ 2 ∂ℙ ≤ G ^ 2) :
    let p : Fin C → ℝ := fun i ↦ ∑ j : Fin C, P i j
    let γ : ℕ → ℝ := fun _ ↦ (2 * L * Real.sqrt ((T : ℝ) * (E : ℝ)))⁻¹
    let Δ := globalObj p f w0 - f_inf
    let S := weightSqSum p
    ∫ z : Ω × (Fin T × Fin E),
        ‖gradient (globalObj p f) (perturbedAvg P β γ E w0 g ξ z.2.1.val z.2.2.val z.1)‖ ^ 2
        ∂(ℙ.prod (uniformPairMeasure T E)) ≤
      (1 / Real.sqrt (T : ℝ)) *
          (4 * L * Δ / Real.sqrt (E : ℝ) + S * σ ^ 2 / (2 * Real.sqrt (E : ℝ))) +
        ((E : ℝ) * G ^ 2 / (T : ℝ)) * (4 + (1 - β) ^ 2 + 8 * (1 - 1 / β) ^ 2) := by
  intro p γ Δ S
  have hp : ∀ i : Fin C, 0 ≤ p i := fun i ↦ Finset.sum_nonneg fun j _ ↦ hPnonneg i j
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hE_pos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtTE1 : 1 ≤ Real.sqrt ((T : ℝ) * (E : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hT) (by exact_mod_cast hE))
  have hsqrtT_pos := Real.sqrt_pos.mpr hT_pos
  have hsqrtE_pos := Real.sqrt_pos.mpr hE_pos
  have hγ0 : 0 < γ 0 := by dsimp only [γ]; positivity
  have hγL : γ 0 ≤ 1 / L := by
    dsimp only [γ]; rw [one_div]; exact inv_anti₀ hL (by nlinarith [hL.le, hsqrtTE1])
  have hf_glob := hasLipschitzGrad_globalObj hp hPsum hf_sm
  have hF_int : ∀ (t : Fin T) (k : Fin E), Integrable (fun ω ↦
      ‖gradient (globalObj p f) (perturbedAvg P β γ E w0 g ξ t.val k.val ω)‖ ^ 2) ℙ :=
    fun t k ↦ integrable_norm_sq_of_memLp_two (memLp_gradient_comp_of_hasLipschitzGrad hf_glob
      (memLp_two_perturbedAvg P β γ E w0 hg_meas hξ_meas fun t' k' i h ↦ h.elim
        (fun ⟨ht', hk'⟩ ↦ hg_L2 t' (lt_trans ht' t.isLt) k' hk' i)
        fun ⟨ht_eq, hk'⟩ ↦ ht_eq ▸ hg_L2 t.val t.isLt k' (lt_trans hk' k.isLt) i))
  change ∫ z : Ω × (Fin T × Fin E),
      ‖gradient (globalObj p f) (perturbedAvg P β γ E w0 g ξ z.2.1.val z.2.2.val z.1)‖ ^ 2
      ∂(ℙ.prod (uniformPairMeasure T E)) ≤ _
  rw [integral_prod_uniformPairMeasure hT hE _ hF_int, show (1 / ((T : ℝ) * (E : ℝ))) *
      ∑ t : Fin T, ∑ k : Fin E,
        ∫ ω, ‖gradient (globalObj p f) (perturbedAvg P β γ E w0 g ξ t.val k.val ω)‖ ^ 2 ∂ℙ =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ((1 / (E : ℝ)) * ∑ k ∈ Finset.range E,
        ∫ ω, ‖gradient (globalObj p f) (perturbedAvg P β γ E w0 g ξ t k ω)‖ ^ 2 ∂ℙ) from by
    rw [Fin.sum_univ_eq_sum_range (fun t ↦ ∑ k : Fin E,
      ∫ ω, ‖gradient (globalObj p f) (perturbedAvg P β γ E w0 g ξ t k.val ω)‖ ^ 2 ∂ℙ) T]
    simp_rw [fun t : ℕ ↦ Fin.sum_univ_eq_sum_range (fun k ↦
      ∫ ω, ‖gradient (globalObj p f) (perturbedAvg P β γ E w0 g ξ t k ω)‖ ^ 2 ∂ℙ) E,
      ← Finset.mul_sum]
    ring]
  have hsum_rounds := Finset.sum_le_sum fun t (ht : t ∈ Finset.range T) ↦ by
    have hround := lemma_our_algorithm_nonconvex_single_round_global_progress hPsymm hPnonneg
      hp_pos hPsum (γ := γ) (t := t) hβ0 hβ1 hL hE hγ0 hγL hf_sm w0 hg_meas hξ_meas hξ_indep
      (h_unbiased t (mem_range.mp ht)) (h_int_g t (mem_range.mp ht)) (h_var t (mem_range.mp ht))
      (fun t' k' i h ↦ h.elim
        (fun ⟨ht', hk'⟩ ↦ hg_L2 t' (lt_trans ht' (mem_range.mp ht)) k' hk' i)
        fun ⟨ht_eq, hk'⟩ ↦ ht_eq ▸ hg_L2 t (mem_range.mp ht) k' hk' i)
      (fun t' ht' k' hk' i ↦ hG t' (lt_of_le_of_lt ht' (mem_range.mp ht)) k' hk' i)
    have hif_le : (if 1 ≤ t then 8 * (γ (t - 1)) ^ 2 / (γ t) ^ 2 * (1 - 1 / β) ^ 2 else 0) ≤
        8 * (1 - 1 / β) ^ 2 := by
      split_ifs
      · dsimp only [γ]; rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hγ0.ne')]
      · positivity
    have hdrift_le := mul_le_mul_of_nonneg_left
      (add_le_add (le_refl (4 + (1 - β) ^ 2)) hif_le)
      (by positivity : 0 ≤ 4 * (γ t) ^ 2 * L ^ 2 * (E : ℝ) ^ 2 * G ^ 2)
    exact hround.trans (add_le_add le_rfl (add_le_add le_rfl hdrift_le))
  have hwbar_int : ∀ r ≤ T, Integrable
      (fun ω ↦ globalObj p f (perturbedAvg P β γ E w0 g ξ r 0 ω)) ℙ := fun r hr ↦
    integrable_comp_of_hasLipschitzGrad hf_glob
      (memLp_two_perturbedAvg P β γ E w0 hg_meas hξ_meas fun t' k' i h ↦
        h.elim (fun ⟨ht', hk'⟩ ↦ hg_L2 t' (lt_of_lt_of_le ht' hr) k' hk' i)
          fun ⟨_, hk'⟩ ↦ absurd hk' (Nat.not_lt_zero _))
  have htele : ∑ t ∈ Finset.range T, ∫ ω, (globalObj p f (perturbedAvg P β γ E w0 g ξ t 0 ω) -
        globalObj p f (perturbedAvg P β γ E w0 g ξ (t + 1) 0 ω)) ∂ℙ =
      globalObj p f w0 - ∫ ω, globalObj p f (perturbedAvg P β γ E w0 g ξ T 0 ω) ∂ℙ := by
    rw [Finset.sum_congr rfl fun t ht ↦ integral_sub (hwbar_int t (mem_range.mp ht).le)
        (hwbar_int (t + 1) (mem_range.mp ht)),
      Finset.sum_range_sub' (fun r ↦ ∫ ω, globalObj p f (perturbedAvg P β γ E w0 g ξ r 0 ω) ∂ℙ) T,
      show (fun ω ↦ globalObj p f (perturbedAvg P β γ E w0 g ξ 0 0 ω)) =
        fun _ ↦ globalObj p f w0 from funext fun _ ↦ by rw [perturbedAvg_round_zero_zero hPsum],
      integral_const, probReal_univ, one_smul]
  have hΔ_bound :
      globalObj p f w0 - ∫ ω, globalObj p f (perturbedAvg P β γ E w0 g ξ T 0 ω) ∂ℙ ≤ Δ := by
    have hm := integral_mono (integrable_const f_inf) (hwbar_int T le_rfl) fun ω ↦ hf_inf _
    simp only [integral_const, probReal_univ, one_smul] at hm
    dsimp only [Δ]; linarith
  simp_rw [show ∀ t' : ℕ, γ t' = γ 0 from fun _ ↦ rfl] at hsum_rounds
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    at hsum_rounds
  rw [show ∑ t ∈ Finset.range T, (2 / (γ 0 * (E : ℝ))) *
      ∫ ω, (globalObj p f (perturbedAvg P β γ E w0 g ξ t 0 ω) -
        globalObj p f (perturbedAvg P β γ E w0 g ξ (t + 1) 0 ω)) ∂ℙ = (2 / (γ 0 * (E : ℝ))) *
        (globalObj p f w0 - ∫ ω, globalObj p f (perturbedAvg P β γ E w0 g ξ T 0 ω) ∂ℙ)
    by rw [← Finset.mul_sum, htele]] at hsum_rounds
  have hmul := mul_le_mul_of_nonneg_left hsum_rounds (by positivity : 0 ≤ 1 / (T : ℝ))
  have hcoeff1 : (1 / (T : ℝ)) * ((2 / (γ 0 * (E : ℝ))) *
      (globalObj p f w0 - ∫ ω, globalObj p f (perturbedAvg P β γ E w0 g ξ T 0 ω) ∂ℙ)) ≤
      (2 / (γ 0 * (T : ℝ) * (E : ℝ))) * Δ := by
    rw [show (1 / (T : ℝ)) * ((2 / (γ 0 * (E : ℝ))) * (globalObj p f w0 -
        ∫ ω, globalObj p f (perturbedAvg P β γ E w0 g ξ T 0 ω) ∂ℙ)) =
      (2 / (γ 0 * (T : ℝ) * (E : ℝ))) * (globalObj p f w0 -
        ∫ ω, globalObj p f (perturbedAvg P β γ E w0 g ξ T 0 ω) ∂ℙ) by ring]
    exact mul_le_mul_of_nonneg_left hΔ_bound (by positivity)
  have ht1 : (2 / (γ 0 * (T : ℝ) * (E : ℝ))) * Δ =
      (1 / Real.sqrt (T : ℝ)) * (4 * L * Δ / Real.sqrt (E : ℝ)) := by
    dsimp only [γ]; rw [Real.sqrt_mul hT_pos.le (E : ℝ)]
    field_simp [hsqrtT_pos.ne', hsqrtE_pos.ne', hL.ne', hT_pos.ne', hE_pos.ne']
    ring_nf; rw [Real.sq_sqrt hT_pos.le, Real.sq_sqrt hE_pos.le]; ring
  have ht2 : γ 0 * L * σ ^ 2 * S =
      (1 / Real.sqrt (T : ℝ)) * (S * σ ^ 2 / (2 * Real.sqrt (E : ℝ))) := by
    dsimp only [γ]; rw [Real.sqrt_mul hT_pos.le (E : ℝ)]
    field_simp [hsqrtT_pos.ne', hsqrtE_pos.ne', hL.ne']
  have ht3 : 4 * (γ 0) ^ 2 * L ^ 2 * (E : ℝ) ^ 2 * G ^ 2 = (E : ℝ) * G ^ 2 / (T : ℝ) := by
    dsimp only [γ]; rw [inv_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hT_pos.le hE_pos.le)]
    field_simp [hL.ne', hT_pos.ne', hE_pos.ne']; ring
  rw [mul_add, mul_add] at hmul
  rw [show (1 / (T : ℝ)) * ((T : ℝ) * (γ 0 * L * σ ^ 2 * S)) = γ 0 * L * σ ^ 2 * S by
      field_simp [hT_pos.ne'],
    show (1 / (T : ℝ)) * ((T : ℝ) * (4 * (γ 0) ^ 2 * L ^ 2 * (E : ℝ) ^ 2 * G ^ 2 *
        (4 + (1 - β) ^ 2 + 8 * (1 - 1 / β) ^ 2))) =
      4 * (γ 0) ^ 2 * L ^ 2 * (E : ℝ) ^ 2 * G ^ 2 * (4 + (1 - β) ^ 2 + 8 * (1 - 1 / β) ^ 2) by
      field_simp [hT_pos.ne']] at hmul
  have hgoal := hmul.trans (add_le_add hcoeff1 le_rfl)
  dsimp only [p, S] at ht2 hgoal ⊢
  rw [ht1, ht2, ht3, ← add_assoc, ← mul_add] at hgoal
  exact hgoal

end PerturbedFedNonConvex

/-! ### 2. Optimal Local Steps and `O(T^{-2/3})` Convergence Rate (Corollary 1) -/

section CorollaryOptimalLocalSteps

variable {D C : ℕ} {Ω Ξ : Type*}

/-- Nonconvex upper-bound rate function `r(E) = A / √(T E) + B E / T` from Corollary 1
(`appendices/analysis_our_algorithm.tex` L363). -/
noncomputable def nonconvexRateFn (A B T E : ℝ) : ℝ :=
  A / Real.sqrt (T * E) + B * E / T

theorem nonconvexRateFn_def (A B T E : ℝ) :
    nonconvexRateFn A B T E = A / Real.sqrt (T * E) + B * E / T := by rfl

/-- Optimal local step count `E_opt = (A / (2 B)) ^ (2 / 3) * T ^ (1 / 3)` minimizing
`nonconvexRateFn A B T` (`appendices/analysis_our_algorithm.tex` L367). -/
noncomputable def optimalNonconvexLocalSteps (A B : ℝ) (T : ℕ) : ℝ :=
  (A / (2 * B)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3)

theorem optimalNonconvexLocalSteps_def (A B : ℝ) (T : ℕ) :
    optimalNonconvexLocalSteps A B T =
      (A / (2 * B)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) := by rfl

private theorem div_rpow_self {x : ℝ} (hx : 0 < x) (b : ℝ) : x / x ^ b = x ^ (1 - b) := by
  conv_lhs => arg 1; rw [← Real.rpow_one x]
  exact (Real.rpow_sub hx 1 b).symm

private theorem rpow_div_self {x : ℝ} (hx : 0 < x) (a : ℝ) : x ^ a / x = x ^ (a - 1) := by
  conv_lhs => arg 2; rw [← Real.rpow_one x]
  exact (Real.rpow_sub hx a 1).symm

private theorem nonconvexRateFn_eq_thm4_rhs {L Δ S σ G β : ℝ} {T E : ℕ}
    (hT : 0 ≤ (T : ℝ)) :
    (1 / Real.sqrt (T : ℝ)) *
        (4 * L * Δ / Real.sqrt (E : ℝ) + S * σ ^ 2 / (2 * Real.sqrt (E : ℝ))) +
      ((E : ℝ) * G ^ 2 / (T : ℝ)) * (4 + (1 - β) ^ 2 + 8 * (1 - 1 / β) ^ 2) =
    nonconvexRateFn (4 * L * Δ + S * σ ^ 2 / 2)
      (G ^ 2 * (4 + (1 - β) ^ 2 + 8 * (1 - 1 / β) ^ 2)) (T : ℝ) (E : ℝ) := by
  rw [nonconvexRateFn_def, Real.sqrt_mul hT]; ring

private theorem am_gm_three {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    3 * x * y * z ≤ x ^ 3 + y ^ 3 + z ^ 3 := by
  have hid : x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z =
      (1 / 2 : ℝ) * (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by ring
  have hnn : 0 ≤ (1 / 2 : ℝ) * (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by
    positivity
  linarith

/-- Exact optimal value `r(E_opt) = (3 / 2 ^ (2 / 3)) * A ^ (2 / 3) * B ^ (1 / 3) * T ^ (-2 / 3)`
for `0 < A`, `0 < B`, `1 ≤ T` (`appendices/analysis_our_algorithm.tex` L367). -/
theorem nonconvexRateFn_optimal_eq {A B : ℝ} {T : ℕ} (hA : 0 < A) (hB : 0 < B) (hT : 1 ≤ T) :
    nonconvexRateFn A B T (optimalNonconvexLocalSteps A B T) =
      (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) * A ^ ((2 : ℝ) / 3) * B ^ ((1 : ℝ) / 3) *
        (T : ℝ) ^ (-(2 : ℝ) / 3) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2Bpos : 0 < 2 * B := by positivity
  have hABpos : 0 < A / (2 * B) := div_pos hA h2Bpos
  have hsqrt : Real.sqrt ((T : ℝ) * optimalNonconvexLocalSteps A B T) =
      (A / (2 * B)) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [optimalNonconvexLocalSteps_def, Real.sqrt_eq_rpow, Real.mul_rpow hTpos.le (by positivity),
      Real.mul_rpow (Real.rpow_nonneg hABpos.le _) (Real.rpow_nonneg hTpos.le _),
      ← Real.rpow_mul hABpos.le, ← Real.rpow_mul hTpos.le,
      show ((2 : ℝ) / 3) * (1 / 2 : ℝ) = (1 : ℝ) / 3 by norm_num,
      show ((1 : ℝ) / 3) * (1 / 2 : ℝ) = (1 : ℝ) / 6 by norm_num,
      ← mul_assoc, mul_comm ((T : ℝ) ^ (1 / 2 : ℝ)), mul_assoc, ← Real.rpow_add hTpos,
      show (1 / 2 : ℝ) + (1 / 6 : ℝ) = (2 : ℝ) / 3 by norm_num]
  have hTeq1 : ((T : ℝ) ^ ((2 : ℝ) / 3))⁻¹ = (T : ℝ) ^ (-(2 : ℝ) / 3) := by
    rw [← Real.rpow_neg hTpos.le, show -((2 : ℝ) / 3) = -(2 : ℝ) / 3 by ring]
  have hTeq2 : (T : ℝ) ^ ((1 : ℝ) / 3) / (T : ℝ) = (T : ℝ) ^ (-(2 : ℝ) / 3) :=
    (rpow_div_self hTpos _).trans (by norm_num)
  have h2_pow : (2 : ℝ) ^ ((1 : ℝ) / 3) = 2 / (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [div_rpow_self (by norm_num : (0 : ℝ) < 2) ((2 : ℝ) / 3)]; norm_num
  have hterm1 : A / Real.sqrt ((T : ℝ) * optimalNonconvexLocalSteps A B T) =
      (2 / (2 : ℝ) ^ ((2 : ℝ) / 3)) * A ^ ((2 : ℝ) / 3) * B ^ ((1 : ℝ) / 3) *
        (T : ℝ) ^ (-(2 : ℝ) / 3) := by
    rw [hsqrt, Real.div_rpow hA.le h2Bpos.le, Real.mul_rpow (by norm_num) hB.le,
      show A / ((A ^ ((1 : ℝ) / 3) / ((2 : ℝ) ^ ((1 : ℝ) / 3) * B ^ ((1 : ℝ) / 3))) *
          (T : ℝ) ^ ((2 : ℝ) / 3)) =
        (A / A ^ ((1 : ℝ) / 3)) * (2 : ℝ) ^ ((1 : ℝ) / 3) * B ^ ((1 : ℝ) / 3) *
          ((T : ℝ) ^ ((2 : ℝ) / 3))⁻¹ by simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring,
      div_rpow_self hA ((1 : ℝ) / 3), show (1 : ℝ) - (1 : ℝ) / 3 = (2 : ℝ) / 3 by norm_num,
      h2_pow, hTeq1]
    ring
  have hterm2 : B * optimalNonconvexLocalSteps A B T / (T : ℝ) =
      (1 / (2 : ℝ) ^ ((2 : ℝ) / 3)) * A ^ ((2 : ℝ) / 3) * B ^ ((1 : ℝ) / 3) *
        (T : ℝ) ^ (-(2 : ℝ) / 3) := by
    rw [optimalNonconvexLocalSteps_def, Real.div_rpow hA.le h2Bpos.le,
      Real.mul_rpow (by norm_num) hB.le,
      show B * (A ^ ((2 : ℝ) / 3) / ((2 : ℝ) ^ ((2 : ℝ) / 3) * B ^ ((2 : ℝ) / 3)) *
          (T : ℝ) ^ ((1 : ℝ) / 3)) / (T : ℝ) =
        (1 / (2 : ℝ) ^ ((2 : ℝ) / 3)) * A ^ ((2 : ℝ) / 3) * (B / B ^ ((2 : ℝ) / 3)) *
          ((T : ℝ) ^ ((1 : ℝ) / 3) / (T : ℝ)) by ring,
      div_rpow_self hB ((2 : ℝ) / 3), show (1 : ℝ) - (2 : ℝ) / 3 = (1 : ℝ) / 3 by norm_num, hTeq2]
  rw [nonconvexRateFn_def, hterm1, hterm2]; ring

/-- Global optimality of `optimalNonconvexLocalSteps A B T` over all `E > 0` via 3-term AM-GM. -/
theorem nonconvexRateFn_optimal_le {A B : ℝ} {T : ℕ} (hA : 0 < A) (hB : 0 < B) (hT : 1 ≤ T)
    {E : ℝ} (hE : 0 < E) :
    nonconvexRateFn A B T (optimalNonconvexLocalSteps A B T) ≤ nonconvexRateFn A B T E := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtpos : 0 < Real.sqrt ((T : ℝ) * E) := Real.sqrt_pos.mpr (mul_pos hTpos hE)
  let u := A / (2 * Real.sqrt ((T : ℝ) * E))
  let v := B * E / (T : ℝ)
  have hu : 0 < u := div_pos hA (by positivity)
  have hv : 0 < v := div_pos (mul_pos hB hE) hTpos
  let x := u ^ ((1 : ℝ) / 3); let z := v ^ ((1 : ℝ) / 3)
  have ham := am_gm_three (Real.rpow_nonneg hu.le ((1 : ℝ) / 3))
    (Real.rpow_nonneg hu.le ((1 : ℝ) / 3)) (Real.rpow_nonneg hv.le ((1 : ℝ) / 3))
  have hx3 : x ^ 3 = u := by
    dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]; norm_num
  have hz3 : z ^ 3 = v := by
    dsimp only [z]; rw [← Real.rpow_natCast, ← Real.rpow_mul hv.le]; norm_num
  have hrhs : x ^ 3 + x ^ 3 + z ^ 3 = nonconvexRateFn A B T E := by
    rw [hx3, hz3, nonconvexRateFn_def]; dsimp only [u, v]; ring
  have hlhs : 3 * x * x * z = nonconvexRateFn A B T (optimalNonconvexLocalSteps A B T) := by
    rw [nonconvexRateFn_optimal_eq hA hB hT]
    have hprod : x * x * z =
        (1 / (2 : ℝ) ^ ((2 : ℝ) / 3)) * A ^ ((2 : ℝ) / 3) * B ^ ((1 : ℝ) / 3) *
          (T : ℝ) ^ (-(2 : ℝ) / 3) := by
      rw [show x * x = u ^ ((2 : ℝ) / 3) by
        dsimp only [x]; rw [← Real.rpow_add hu, show (1 : ℝ) / 3 + (1 : ℝ) / 3 = (2 : ℝ) / 3 by
          norm_num]]
      dsimp only [u, v, z]
      rw [Real.div_rpow hA.le (by positivity), Real.mul_rpow (by norm_num) hsqrtpos.le,
        Real.sqrt_eq_rpow, Real.mul_rpow hTpos.le hE.le,
        Real.mul_rpow (Real.rpow_nonneg hTpos.le _) (Real.rpow_nonneg hE.le _),
        ← Real.rpow_mul hTpos.le, ← Real.rpow_mul hE.le,
        show (1 / 2 : ℝ) * ((2 : ℝ) / 3) = (1 : ℝ) / 3 by norm_num,
        Real.div_rpow (mul_nonneg hB.le hE.le) hTpos.le, Real.mul_rpow hB.le hE.le,
        show A ^ ((2 : ℝ) / 3) / ((2 : ℝ) ^ ((2 : ℝ) / 3) *
            ((T : ℝ) ^ ((1 : ℝ) / 3) * E ^ ((1 : ℝ) / 3))) *
            (B ^ ((1 : ℝ) / 3) * E ^ ((1 : ℝ) / 3) / (T : ℝ) ^ ((1 : ℝ) / 3)) =
          (1 / (2 : ℝ) ^ ((2 : ℝ) / 3)) * A ^ ((2 : ℝ) / 3) * B ^ ((1 : ℝ) / 3) *
            (((T : ℝ) ^ ((1 : ℝ) / 3))⁻¹ * ((T : ℝ) ^ ((1 : ℝ) / 3))⁻¹) *
            ((E ^ ((1 : ℝ) / 3))⁻¹ * E ^ ((1 : ℝ) / 3)) by
          simp only [div_eq_mul_inv, mul_inv]; ring,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos hE _).ne', mul_one,
        ← Real.rpow_neg hTpos.le, ← Real.rpow_add hTpos,
        show -((1 : ℝ) / 3) + -((1 : ℝ) / 3) = -(2 : ℝ) / 3 by norm_num]
    rw [show 3 * x * x * z = 3 * (x * x * z) by ring, hprod]; ring
  linarith

/-- **Corollary 1 (optimal explicit local steps)** (`main.tex` L369–371,
`appendices/analysis_our_algorithm.tex` L360–368):
choosing `E = max 1 ⌈(A / (2 B))^(2/3) T^(1/3)⌉` in Theorem 4 yields an explicit
`O(T^{-2/3})` nonconvex convergence rate. -/
theorem corollary_our_algorithm_optimal_local_steps
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {P : Matrix (Fin C) (Fin C) ℝ} (hPsymm : ∀ i j, P i j = P j i)
    (hPnonneg : ∀ i j, 0 ≤ P i j) (hp_pos : ∀ i, 0 < ∑ j : Fin C, P i j)
    (hPsum : ∑ i : Fin C, ∑ j : Fin C, P i j = 1)
    {β L G σ f_inf : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L) (hG0 : 0 < G)
    {T : ℕ} (hT : 1 ≤ T)
    {f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradient (f i)))
    (hf_inf : ∀ w, f_inf ≤ globalObj (fun i ↦ ∑ j : Fin C, P i j) f w)
    (w0 : EuclideanSpace ℝ (Fin D))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' i, Measurable (ξ t' k' i))
    (hξ_indep : iIndepFun (fun idx : ℕ × ℕ × Fin C ↦ ξ idx.1 idx.2.1 idx.2.2) ℙ) :
    let p : Fin C → ℝ := fun i ↦ ∑ j : Fin C, P i j
    let Δ := globalObj p f w0 - f_inf
    let S := weightSqSum p
    let A := 4 * L * Δ + S * σ ^ 2 / 2
    let B := G ^ 2 * (4 + (1 - β) ^ 2 + 8 * (1 - 1 / β) ^ 2)
    let E := max 1 (Nat.ceil (optimalNonconvexLocalSteps A B T))
    let γ : ℕ → ℝ := fun _ ↦ (2 * L * Real.sqrt ((T : ℝ) * (E : ℝ)))⁻¹
    (∀ t' < T, ∀ k' < E, ∀ i w, ∫ ω, g i w (ξ t' k' i ω) ∂ℙ = gradient (f i) w) →
    (∀ t' < T, ∀ k' < E, ∀ i w, Integrable (fun ω ↦ g i w (ξ t' k' i ω)) ℙ) →
    (∀ t' < T, ∀ k' < E, ∀ i w,
      ∫ ω, ‖g i w (ξ t' k' i ω) - gradient (f i) w‖ ^ 2 ∂ℙ ≤ σ ^ 2) →
    (∀ t' < T, ∀ k' < E, ∀ i : Fin C, Integrable (fun ω ↦
      ‖g i (perturbedTilde P β γ E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2) ℙ) →
    (∀ t' < T, ∀ k' < E, ∀ i : Fin C, ∫ ω,
      ‖g i (perturbedTilde P β γ E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2 ∂ℙ ≤ G ^ 2) →
    ∫ z : Ω × (Fin T × Fin E),
        ‖gradient (globalObj p f) (perturbedAvg P β γ E w0 g ξ z.2.1.val z.2.2.val z.1)‖ ^ 2
        ∂(ℙ.prod (uniformPairMeasure T E)) ≤
      ((3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) * A ^ ((2 : ℝ) / 3) * B ^ ((1 : ℝ) / 3) + B) *
        (T : ℝ) ^ (-(2 : ℝ) / 3) := by
  intro p Δ S A B E γ h_unbiased h_int_g h_var hg_L2 hG
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hE : 1 ≤ E := le_max_left 1 _
  have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr (hf_inf w0)
  have hS_nn : 0 ≤ S := weightSqSum_nonneg p
  have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hthm := theorem_convergence_our_algorithm_nonconvex hPsymm hPnonneg hp_pos hPsum hβ0 hβ1
    hL hT hE hf_sm hf_inf w0 hg_meas hξ_meas hξ_indep h_unbiased h_int_g h_var hg_L2 hG
  dsimp only at hthm
  rw [nonconvexRateFn_eq_thm4_rhs hT_pos.le] at hthm
  have hE_opt_nn : 0 ≤ optimalNonconvexLocalSteps A B T := by
    rw [optimalNonconvexLocalSteps_def]; positivity
  have hE_le : (E : ℝ) ≤ optimalNonconvexLocalSteps A B T + 1 := by
    dsimp only [E]; rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one hE_opt_nn).le
  have hB_div : B / (T : ℝ) ≤ B * (T : ℝ) ^ (-(2 : ℝ) / 3) := by
    have hinv : 1 / (T : ℝ) ≤ (T : ℝ) ^ (-(2 : ℝ) / 3) := by
      rw [one_div, ← Real.rpow_neg_one (T : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hT) (by norm_num)
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv hB_pos.le
  rcases hA_nn.eq_or_lt with hA0 | hApos
  · have hE1 : (E : ℝ) = 1 := by
      dsimp only [E]
      rw [optimalNonconvexLocalSteps_def, ← hA0, zero_div, Real.zero_rpow (by norm_num),
        zero_mul, Nat.ceil_zero]
      simp
    have hr : nonconvexRateFn A B (T : ℝ) (E : ℝ) = B / (T : ℝ) := by
      rw [nonconvexRateFn_def, ← hA0, zero_div, zero_add, hE1, mul_one]
    have hrhs0 : ((3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) * A ^ ((2 : ℝ) / 3) * B ^ ((1 : ℝ) / 3) + B) *
        (T : ℝ) ^ (-(2 : ℝ) / 3) = B * (T : ℝ) ^ (-(2 : ℝ) / 3) := by
      rw [← hA0, Real.zero_rpow (by norm_num)]; ring
    exact hthm.trans (hr.le.trans (hB_div.trans_eq hrhs0.symm))
  · have hE_ge : optimalNonconvexLocalSteps A B T ≤ (E : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hE_opt_pos : 0 < optimalNonconvexLocalSteps A B T := by
      rw [optimalNonconvexLocalSteps_def]; positivity
    have hterm1 : A / Real.sqrt ((T : ℝ) * (E : ℝ)) ≤
        A / Real.sqrt ((T : ℝ) * optimalNonconvexLocalSteps A B T) :=
      div_le_div_of_nonneg_left hA_nn (Real.sqrt_pos.mpr (mul_pos hT_pos hE_opt_pos))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hE_ge hT_pos.le))
    have hterm2 : B * (E : ℝ) / (T : ℝ) ≤
        B * optimalNonconvexLocalSteps A B T / (T : ℝ) + B / (T : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hE_le (div_nonneg hB_pos.le hT_pos.le)
      linarith [show B * (E : ℝ) / (T : ℝ) = B / (T : ℝ) * (E : ℝ) by ring,
        show B / (T : ℝ) * (optimalNonconvexLocalSteps A B T + 1) =
          B * optimalNonconvexLocalSteps A B T / (T : ℝ) + B / (T : ℝ) by ring]
    have hcomb : nonconvexRateFn A B (T : ℝ) (E : ℝ) ≤
        nonconvexRateFn A B T (optimalNonconvexLocalSteps A B T) + B / (T : ℝ) := by
      rw [nonconvexRateFn_def, nonconvexRateFn_def]; linarith
    rw [nonconvexRateFn_optimal_eq hApos hB_pos hT] at hcomb
    linarith [hthm, hcomb, hB_div]

/-- **Corollary 1 (arbitrary `Θ(T^{1/3})` local steps)** (`main.tex` L369–371):
for any `1 ≤ E` satisfying `c₁ T^{1/3} ≤ E ≤ c₂ T^{1/3}` with `0 < c₁`, Theorem 4 yields
the explicit `O(T^{-2/3})` rate `(A / √c₁ + B c₂) T^{-2/3}`. -/
theorem corollary_our_algorithm_theta_cube_root_steps
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {P : Matrix (Fin C) (Fin C) ℝ} (hPsymm : ∀ i j, P i j = P j i)
    (hPnonneg : ∀ i j, 0 ≤ P i j) (hp_pos : ∀ i, 0 < ∑ j : Fin C, P i j)
    (hPsum : ∑ i : Fin C, ∑ j : Fin C, P i j = 1)
    {β L G σ f_inf c₁ c₂ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L) (hc₁ : 0 < c₁)
    {T E : ℕ} (hT : 1 ≤ T) (hE : 1 ≤ E)
    (hE_lo : c₁ * (T : ℝ) ^ ((1 : ℝ) / 3) ≤ (E : ℝ))
    (hE_hi : (E : ℝ) ≤ c₂ * (T : ℝ) ^ ((1 : ℝ) / 3))
    {f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradient (f i)))
    (hf_inf : ∀ w, f_inf ≤ globalObj (fun i ↦ ∑ j : Fin C, P i j) f w)
    (w0 : EuclideanSpace ℝ (Fin D))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' i, Measurable (ξ t' k' i))
    (hξ_indep : iIndepFun (fun idx : ℕ × ℕ × Fin C ↦ ξ idx.1 idx.2.1 idx.2.2) ℙ)
    (h_unbiased : ∀ t' < T, ∀ k' < E, ∀ i w, ∫ ω, g i w (ξ t' k' i ω) ∂ℙ = gradient (f i) w)
    (h_int_g : ∀ t' < T, ∀ k' < E, ∀ i w, Integrable (fun ω ↦ g i w (ξ t' k' i ω)) ℙ)
    (h_var : ∀ t' < T, ∀ k' < E, ∀ i w,
      ∫ ω, ‖g i w (ξ t' k' i ω) - gradient (f i) w‖ ^ 2 ∂ℙ ≤ σ ^ 2)
    (hg_L2 : ∀ t' < T, ∀ k' < E, ∀ i : Fin C, Integrable (fun ω ↦
      ‖g i (perturbedTilde P β (fun _ ↦ (2 * L * Real.sqrt ((T : ℝ) * (E : ℝ)))⁻¹) E w0 g ξ
        t' k' i ω) (ξ t' k' i ω)‖ ^ 2) ℙ)
    (hG : ∀ t' < T, ∀ k' < E, ∀ i : Fin C, ∫ ω,
      ‖g i (perturbedTilde P β (fun _ ↦ (2 * L * Real.sqrt ((T : ℝ) * (E : ℝ)))⁻¹) E w0 g ξ
        t' k' i ω) (ξ t' k' i ω)‖ ^ 2 ∂ℙ ≤ G ^ 2) :
    let p : Fin C → ℝ := fun i ↦ ∑ j : Fin C, P i j
    let γ : ℕ → ℝ := fun _ ↦ (2 * L * Real.sqrt ((T : ℝ) * (E : ℝ)))⁻¹
    let Δ := globalObj p f w0 - f_inf
    let S := weightSqSum p
    let A := 4 * L * Δ + S * σ ^ 2 / 2
    let B := G ^ 2 * (4 + (1 - β) ^ 2 + 8 * (1 - 1 / β) ^ 2)
    ∫ z : Ω × (Fin T × Fin E),
        ‖gradient (globalObj p f) (perturbedAvg P β γ E w0 g ξ z.2.1.val z.2.2.val z.1)‖ ^ 2
        ∂(ℙ.prod (uniformPairMeasure T E)) ≤
      (A / Real.sqrt c₁ + B * c₂) * (T : ℝ) ^ (-(2 : ℝ) / 3) := by
  intro p γ Δ S A B
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr (hf_inf w0)
  have hS_nn : 0 ≤ S := weightSqSum_nonneg p
  have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hthm := theorem_convergence_our_algorithm_nonconvex hPsymm hPnonneg hp_pos hPsum hβ0 hβ1
    hL hT hE hf_sm hf_inf w0 hg_meas hξ_meas hξ_indep h_unbiased h_int_g h_var hg_L2 hG
  dsimp only at hthm
  rw [nonconvexRateFn_eq_thm4_rhs hT_pos.le, nonconvexRateFn_def] at hthm
  have hsqrt_lo : Real.sqrt c₁ * (T : ℝ) ^ ((2 : ℝ) / 3) ≤ Real.sqrt ((T : ℝ) * (E : ℝ)) := by
    rw [show (T : ℝ) ^ ((2 : ℝ) / 3) = Real.sqrt ((T : ℝ) ^ ((4 : ℝ) / 3)) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le]; norm_num,
      ← Real.sqrt_mul hc₁.le]
    refine Real.sqrt_le_sqrt ?_
    have h1 := mul_le_mul_of_nonneg_left hE_lo hT_pos.le
    have h2 : (T : ℝ) * (c₁ * (T : ℝ) ^ ((1 : ℝ) / 3)) = c₁ * (T : ℝ) ^ ((4 : ℝ) / 3) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (T : ℝ)]
      rw [mul_left_comm, ← Real.rpow_add hT_pos,
        show (1 : ℝ) + (1 : ℝ) / 3 = (4 : ℝ) / 3 by norm_num]
    rwa [h2] at h1
  have hterm1 : A / Real.sqrt ((T : ℝ) * (E : ℝ)) ≤
      (A / Real.sqrt c₁) * (T : ℝ) ^ (-(2 : ℝ) / 3) := by
    have hle := div_le_div_of_nonneg_left hA_nn
      (mul_pos (Real.sqrt_pos.mpr hc₁) (Real.rpow_pos_of_pos hT_pos _)) hsqrt_lo
    rwa [show A / (Real.sqrt c₁ * (T : ℝ) ^ ((2 : ℝ) / 3)) =
        (A / Real.sqrt c₁) * (T : ℝ) ^ (-(2 : ℝ) / 3) by
      rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hT_pos.le,
        show -((2 : ℝ) / 3) = -(2 : ℝ) / 3 by ring]; ring] at hle
  have hterm2 : B * (E : ℝ) / (T : ℝ) ≤ (B * c₂) * (T : ℝ) ^ (-(2 : ℝ) / 3) := by
    have hle := mul_le_mul_of_nonneg_left hE_hi (div_nonneg hB_nn hT_pos.le)
    rwa [show B / (T : ℝ) * (E : ℝ) = B * (E : ℝ) / (T : ℝ) by ring,
      show B / (T : ℝ) * (c₂ * (T : ℝ) ^ ((1 : ℝ) / 3)) =
        (B * c₂) * (T : ℝ) ^ (-(2 : ℝ) / 3) by
      rw [show B / (T : ℝ) * (c₂ * (T : ℝ) ^ ((1 : ℝ) / 3)) =
          B * c₂ * ((T : ℝ) ^ ((1 : ℝ) / 3) / (T : ℝ)) by ring,
        rpow_div_self hT_pos ((1 : ℝ) / 3)]; norm_num] at hle
  linarith [hthm, hterm1, hterm2]

end CorollaryOptimalLocalSteps

end Papers.arxiv_2410_05545
