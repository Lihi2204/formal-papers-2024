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

public import Papers.arxiv_2410_05545.PerturbedFedIterates

/-!
# Strongly Convex Convergence Analysis for Algorithm 1 (Lemma B.3 and Theorem 3)

Formalization of the strongly convex convergence analysis for the perturbed similarity-based
federated algorithm (Algorithm 1, full participation) from Section 4.2 and Appendix B of Emanuel
Buttaci and Giuseppe Carlo Calafiore, *"Aiding Global Convergence in Federated Learning via Local
Perturbation and Mutual Similarity Information"* (`arXiv:2410.05545v1`), proved under standard
Lean axioms.

## Main declarations
- `perturbedGlobalMinimizer`, `perturbedHeterogeneity`: global minimizer `w⋆` and heterogeneity
  `Γ` under row-sum weights `pᵢ = ∑ j, P i j`.
- `perturbed_kappa_le`: per-round contraction bound
  `1 - 1 / β + (1 / β) * (1 - β * μ * γ) ^ E ≤ 1 - μ * γ`.
- `lemma_our_algorithm_single_round_global_progress`: Lemma B.3, single-round squared distance
  contraction and drift bound for Algorithm 1.
- `theorem_convergence_our_algorithm_strongly_convex`: Theorem 3, strongly convex convergence of
  Algorithm 1 with constant step size `γ = (2 L E)⁻¹`.
-/

public section

namespace Papers.arxiv_2410_05545

open scoped BigOperators RealInnerProductSpace
open MeasureTheory ProbabilityTheory Finset

section PerturbedFedStronglyConvex

variable {D C : ℕ} {Ω Ξ : Type*}

/-- Unique global minimizer `w⋆` of `globalObj (fun i ↦ ∑ j, P i j) f` when all client
objectives `fᵢ` are `μ`-strongly convex (`0 < μ`). -/
noncomputable abbrev perturbedGlobalMinimizer {P : Matrix (Fin C) (Fin C) ℝ}
    (hPnonneg : ∀ i j, 0 ≤ P i j) (hPsum : ∑ i : Fin C, ∑ j : Fin C, P i j = 1)
    {μ : ℝ} (hμ : 0 < μ) {f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_sc : ∀ i, StrongConvexOn Set.univ μ (f i)) : EuclideanSpace ℝ (Fin D) :=
  uniqueMinimizer hμ
    (strongConvexOn_globalObj (fun i ↦ Finset.sum_nonneg fun j _ ↦ hPnonneg i j) hPsum hf_sc)

/-- Statistical heterogeneity `Γ` of `f` under row-sum aggregation weights `pᵢ = ∑ j, P i j`
and `μ`-strong convexity (`0 < μ`). -/
noncomputable abbrev perturbedHeterogeneity {P : Matrix (Fin C) (Fin C) ℝ}
    (hPnonneg : ∀ i j, 0 ≤ P i j) (hPsum : ∑ i : Fin C, ∑ j : Fin C, P i j = 1)
    {μ : ℝ} (hμ : 0 < μ) {f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_sc : ∀ i, StrongConvexOn Set.univ μ (f i)) : ℝ :=
  statisticalHeterogeneity (fun i ↦ ∑ j : Fin C, P i j) f
    (perturbedGlobalMinimizer hPnonneg hPsum hμ hf_sc) (fun i ↦ uniqueMinimizer hμ (hf_sc i))

/-- Contraction bound `1 - 1 / β + (1 / β) * (1 - β * μ * γ) ^ E ≤ 1 - μ * γ`
(`appendices/analysis_our_algorithm.tex`, Lemma B.3). -/
theorem perturbed_kappa_le {β μ γ : ℝ} {E : ℕ} (hβ : 0 < β) (hμ : 0 < μ) (hE : 1 ≤ E)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / (β * μ)) :
    1 - 1 / β + (1 / β) * (1 - β * μ * γ) ^ E ≤ 1 - μ * γ := by
  have ha0 : 0 ≤ 1 - β * μ * γ := by
    have h := mul_le_mul_of_nonneg_left hγ1 (mul_pos hβ hμ).le
    rw [mul_one_div_cancel (mul_pos hβ hμ).ne'] at h
    linarith
  have hpow : (1 - β * μ * γ) ^ E ≤ 1 - β * μ * γ :=
    (pow_le_pow_of_le_one ha0 (by linarith only [mul_nonneg (mul_pos hβ hμ).le hγ0]) hE).trans_eq
      (pow_one _)
  have hmul := mul_le_mul_of_nonneg_left hpow (one_div_nonneg.mpr hβ.le)
  have halg : 1 - 1 / β + (1 / β) * (1 - β * μ * γ) = 1 - μ * γ := by
    field_simp [hβ.ne']
    ring
  linarith only [hmul, halg]

private theorem perturbed_strongly_convex_u_norm_sq_le
    {p : Fin C → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : Fin C, p i = 1)
    {β L μ γ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hγ0 : 0 < γ) (hγL : γ ≤ 1 / (2 * L))
    {f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradient (f i)))
    (hf_sc : ∀ i, StrongConvexOn Set.univ μ (f i))
    (wbar w0_r : EuclideanSpace ℝ (Fin D)) (wtilde : Fin C → EuclideanSpace ℝ (Fin D))
    (hw_avg : ∑ i : Fin C, p i • wtilde i = β • wbar + (1 - β) • w0_r)
    (wstar : EuclideanSpace ℝ (Fin D)) (hmin_g : IsMinOn (globalObj p f) Set.univ wstar)
    (wstar_i : Fin C → EuclideanSpace ℝ (Fin D))
    (hmin_i : ∀ i, IsMinOn (f i) Set.univ (wstar_i i)) :
    let Γ := statisticalHeterogeneity p f wstar wstar_i
    let u := (wbar - wstar) - γ • ∑ i : Fin C, p i • gradient (f i) (wtilde i)
    ‖u‖ ^ 2 ≤ (1 - β * μ * γ) * ‖wbar - wstar‖ ^ 2 - (1 - β) * μ * γ * ‖w0_r - wstar‖ ^ 2 +
      μ * γ * β * (1 - β) * ‖wbar - w0_r‖ ^ 2 +
      2 * ∑ i : Fin C, p i * ‖wbar - wtilde i‖ ^ 2 + 6 * γ ^ 2 * L * Γ := by
  intro Γ u
  set gbar := ∑ i : Fin C, p i • gradient (f i) (wtilde i)
  set S_g := ∑ i : Fin C, p i * (f i (wtilde i) - f i (wstar_i i))
  set S_ws := ∑ i : Fin C, p i * (f i wstar - f i (wtilde i))
  set S_div := ∑ i : Fin C, p i * ‖wbar - wtilde i‖ ^ 2
  have hexp_u :
      ‖u‖ ^ 2 = ‖wbar - wstar‖ ^ 2 - 2 * γ * ⟪wbar - wstar, gbar⟫ + γ ^ 2 * ‖gbar‖ ^ 2 := by
    rw [show u = (wbar - wstar) - γ • gbar from rfl, norm_sub_sq_real, norm_smul,
      Real.norm_eq_abs, inner_smul_right, mul_pow, sq_abs]
    ring
  have hgrad_sq : ∀ i : Fin C,
      ‖gradient (f i) (wtilde i)‖ ^ 2 ≤ 2 * L * (f i (wtilde i) - f i (wstar_i i)) := fun i ↦
    (hf_sm i).norm_grad_sq_le_two_mul_sub_of_isMin (hmin_i i) (wtilde i)
  have hgbar_sq : γ ^ 2 * ‖gbar‖ ^ 2 ≤ 2 * L * γ ^ 2 * S_g := by
    have hj := norm_sq_convex_sum_le Finset.univ p (fun i ↦ gradient (f i) (wtilde i))
      (fun i _ ↦ hp i) hsum
    have hsm : ∑ i : Fin C, p i * ‖gradient (f i) (wtilde i)‖ ^ 2 ≤ 2 * L * S_g := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        (mul_le_mul_of_nonneg_left (hgrad_sq i) (hp i)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left (hj.trans hsm) (sq_nonneg γ)).trans_eq (by ring)
  have hcross_term :
      -2 * γ * ⟪wbar - wstar, gbar⟫ ≤ S_div + 2 * L * γ ^ 2 * S_g + 2 * γ * S_ws -
        μ * γ * ∑ i : Fin C, p i * ‖wtilde i - wstar‖ ^ 2 := by
    have hterm : ∀ i : Fin C, -2 * γ * (p i * ⟪wbar - wstar, gradient (f i) (wtilde i)⟫) ≤
        p i * ‖wbar - wtilde i‖ ^ 2 +
          2 * L * γ ^ 2 * (p i * (f i (wtilde i) - f i (wstar_i i))) +
          2 * γ * (p i * (f i wstar - f i (wtilde i))) -
          μ * γ * (p i * ‖wtilde i - wstar‖ ^ 2) := fun i ↦ by
      have hi : -⟪wbar - wstar, gradient (f i) (wtilde i)⟫ =
          ⟪wtilde i - wbar, gradient (f i) (wtilde i)⟫ +
            ⟪wstar - wtilde i, gradient (f i) (wtilde i)⟫ := by
        rw [← inner_neg_left, ← inner_add_left]
        congr 1
        abel
      have hpp :=
        two_inner_le_inv_mul_norm_sq_add hγ0 (wtilde i - wbar) (gradient (f i) (wtilde i))
      rw [norm_sub_rev (wtilde i) wbar] at hpp
      have hsc := strongConvexOn_tangent_le (differentiable_of_hasLipschitzGrad (hf_sm i))
        (hf_sc i) (wtilde i) wstar
      rw [real_inner_comm, norm_sub_rev wstar (wtilde i)] at hsc
      have h1 : -2 * ⟪wbar - wstar, gradient (f i) (wtilde i)⟫ ≤
          γ⁻¹ * ‖wbar - wtilde i‖ ^ 2 + 2 * L * γ * (f i (wtilde i) - f i (wstar_i i)) +
            2 * (f i wstar - f i (wtilde i)) - μ * ‖wtilde i - wstar‖ ^ 2 := by
        linarith only [hi, hpp, hsc, mul_le_mul_of_nonneg_left (hgrad_sq i) hγ0.le]
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hγ0.le (hp i))
      rw [show γ * p i * (-2 * ⟪wbar - wstar, gradient (f i) (wtilde i)⟫) =
          -2 * γ * (p i * ⟪wbar - wstar, gradient (f i) (wtilde i)⟫) by ring,
        show γ * p i * (γ⁻¹ * ‖wbar - wtilde i‖ ^ 2 +
            2 * L * γ * (f i (wtilde i) - f i (wstar_i i)) +
            2 * (f i wstar - f i (wtilde i)) - μ * ‖wtilde i - wstar‖ ^ 2) =
          p i * ‖wbar - wtilde i‖ ^ 2 +
            2 * L * γ ^ 2 * (p i * (f i (wtilde i) - f i (wstar_i i))) +
            2 * γ * (p i * (f i wstar - f i (wtilde i))) -
            μ * γ * (p i * ‖wtilde i - wstar‖ ^ 2) by field_simp [hγ0.ne']] at h2
      exact h2
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin C) _ ↦ hterm i
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
    have hL_eq : -2 * γ * ⟪wbar - wstar, gbar⟫ =
        -2 * γ * ∑ i : Fin C, p i * ⟪wbar - wstar, gradient (f i) (wtilde i)⟫ := by
      simp only [gbar, inner_sum, inner_smul_right]
    dsimp only [S_div, S_g, S_ws] at hsum_le ⊢
    linarith only [hsum_le, hL_eq]
  have ha11 : -μ * γ * ∑ i : Fin C, p i * ‖wtilde i - wstar‖ ^ 2 ≤
      -(β * μ * γ) * ‖wbar - wstar‖ ^ 2 - (1 - β) * μ * γ * ‖w0_r - wstar‖ ^ 2 +
        μ * γ * β * (1 - β) * ‖wbar - w0_r‖ ^ 2 := by
    have hcomb : ∑ i : Fin C, p i • (wtilde i - wstar) =
        β • (wbar - wstar) + (1 - β) • (w0_r - wstar) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul, hw_avg]
      module
    have hj := norm_sq_convex_sum_le Finset.univ p (fun i ↦ wtilde i - wstar)
      (fun i _ ↦ hp i) hsum
    rw [hcomb, norm_sq_convex_comb,
      show (wbar - wstar) - (w0_r - wstar) = wbar - w0_r by abel] at hj
    linarith only [mul_le_mul_of_nonneg_left hj (mul_pos hμ hγ0).le]
  set Δ_bar := globalObj p f wbar - globalObj p f wstar
  set S_fdiff := ∑ i : Fin C, p i * (f i wbar - f i (wtilde i))
  have h1_2L0 : 0 ≤ 1 - 2 * L * γ := sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_left hγL (by positivity)).trans_eq (by field_simp [hL.ne']))
  have hconv_term : 2 * γ * (1 - 2 * L * γ) * S_fdiff ≤
      (1 - 2 * L * γ) * S_div + 2 * L * γ ^ 2 * (1 - 2 * L * γ) * (Δ_bar + Γ) := by
    have hterm_f : ∀ i : Fin C,
        2 * γ * (1 - 2 * L * γ) * (p i * (f i wbar - f i (wtilde i))) ≤
          (1 - 2 * L * γ) * (p i * ‖wbar - wtilde i‖ ^ 2) +
            2 * L * γ ^ 2 * (1 - 2 * L * γ) * (p i * (f i wbar - f i (wstar_i i))) := fun i ↦ by
      have hc := convex_tangent_le_of_strongConvexOn hμ.le
        (differentiable_of_hasLipschitzGrad (hf_sm i)) (hf_sc i) wbar (wtilde i)
      rw [← neg_sub wbar (wtilde i), inner_neg_right] at hc
      have hpp := two_inner_le_inv_mul_norm_sq_add hγ0 (wbar - wtilde i) (gradient (f i) wbar)
      rw [real_inner_comm] at hpp
      have hgn := mul_le_mul_of_nonneg_left
        ((hf_sm i).norm_grad_sq_le_two_mul_sub_of_isMin (hmin_i i) wbar) hγ0.le
      have h1 : 2 * (f i wbar - f i (wtilde i)) ≤
          γ * (2 * L * (f i wbar - f i (wstar_i i))) + γ⁻¹ * ‖wbar - wtilde i‖ ^ 2 := by
        linarith only [hc, hpp, hgn]
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg h1_2L0 hγ0.le) (hp i))
      rw [show (1 - 2 * L * γ) * γ * p i * (2 * (f i wbar - f i (wtilde i))) =
          2 * γ * (1 - 2 * L * γ) * (p i * (f i wbar - f i (wtilde i))) by ring,
        show (1 - 2 * L * γ) * γ * p i * (γ * (2 * L * (f i wbar - f i (wstar_i i))) +
            γ⁻¹ * ‖wbar - wtilde i‖ ^ 2) =
          (1 - 2 * L * γ) * (p i * ‖wbar - wtilde i‖ ^ 2) +
            2 * L * γ ^ 2 * (1 - 2 * L * γ) * (p i * (f i wbar - f i (wstar_i i))) by
          field_simp [hγ0.ne']; ring] at h2
      exact h2
    have hsum_f := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin C) _ ↦ hterm_f i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_f
    have hg_eq : ∑ i : Fin C, p i * (f i wbar - f i (wstar_i i)) = Δ_bar + Γ := by
      simp only [Δ_bar, Γ, statisticalHeterogeneity_def, globalObj_def,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rwa [hg_eq] at hsum_f
  have hΓ_eq : S_g + S_ws = Γ := by
    simp only [S_g, S_ws, Γ, statisticalHeterogeneity_def, globalObj_def,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hSws_eq : -S_ws = Δ_bar + (-S_fdiff) := by
    simp only [S_ws, Δ_bar, S_fdiff, globalObj_def, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hwbar_ge : 0 ≤ Δ_bar := sub_nonneg.mpr (hmin_g (Set.mem_univ wbar))
  have hΓ_ge : 0 ≤ Γ := statisticalHeterogeneity_nonneg hp wstar hmin_i
  have hb1_le : 4 * L * γ ^ 2 * S_g + 2 * γ * S_ws ≤ 6 * γ ^ 2 * L * Γ + S_div := by
    have hLγ : 0 ≤ L * γ := mul_nonneg hL.le hγ0.le
    have hdrop1 : 0 ≤ 2 * γ * (1 - 2 * L * γ) * (1 - L * γ) * Δ_bar := by
      have : 0 ≤ 1 - L * γ := by linarith only [h1_2L0, hLγ]
      positivity
    have hdrop2 : 2 * L * γ ^ 2 * (3 - 2 * L * γ) * Γ ≤ 6 * γ ^ 2 * L * Γ := by
      nlinarith only [hLγ, mul_nonneg (by positivity : 0 ≤ 2 * L * γ ^ 2) hΓ_ge]
    have hdrop3 : (1 - 2 * L * γ) * S_div ≤ S_div := by
      have hsn : 0 ≤ S_div := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (sq_nonneg _)
      nlinarith only [hLγ, hsn]
    have halg : 4 * L * γ ^ 2 * S_g + 2 * γ * S_ws =
        -2 * γ * (1 - 2 * L * γ) * Δ_bar + 4 * γ ^ 2 * L * Γ +
          2 * γ * (1 - 2 * L * γ) * S_fdiff := by
      rw [show S_g = Γ - S_ws by linarith only [hΓ_eq],
        show S_ws = S_fdiff - Δ_bar by linarith only [hSws_eq]]
      ring
    linarith only [hconv_term, hdrop1, hdrop2, hdrop3, halg, (by ring :
      -2 * γ * (1 - 2 * L * γ) * Δ_bar + 4 * γ ^ 2 * L * Γ +
        ((1 - 2 * L * γ) * S_div + 2 * L * γ ^ 2 * (1 - 2 * L * γ) * (Δ_bar + Γ)) =
      -(2 * γ * (1 - 2 * L * γ) * (1 - L * γ) * Δ_bar) +
        2 * L * γ ^ 2 * (3 - 2 * L * γ) * Γ + (1 - 2 * L * γ) * S_div)]
  linarith only [hexp_u, hgbar_sq, hcross_term, ha11, hb1_le]

private theorem perturbed_strongly_convex_step_le [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {P : Matrix (Fin C) (Fin C) ℝ} (hPsymm : ∀ i j, P i j = P j i)
    (hPnonneg : ∀ i j, 0 ≤ P i j) (hp_pos : ∀ i, 0 < ∑ j : Fin C, P i j)
    (hPsum : ∑ i : Fin C, ∑ j : Fin C, P i j = 1)
    {β L μ G σ : ℝ} {γ : ℕ → ℝ} {E t k : ℕ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L) (hμ : 0 < μ) (hγ0 : 0 < γ t)
    (hγL : γ t ≤ 1 / (2 * L)) (hk : k < E)
    {f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradient (f i)))
    (hf_sc : ∀ i, StrongConvexOn Set.univ μ (f i))
    (w0 : EuclideanSpace ℝ (Fin D))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' i, Measurable (ξ t' k' i))
    (hξ_indep : iIndepFun (fun idx : ℕ × ℕ × Fin C ↦ ξ idx.1 idx.2.1 idx.2.2) ℙ)
    (h_unbiased : ∀ i w, ∫ ω, g i w (ξ t k i ω) ∂ℙ = gradient (f i) w)
    (h_int_g : ∀ i w, Integrable (fun ω ↦ g i w (ξ t k i ω)) ℙ)
    (h_var : ∀ i w, ∫ ω, ‖g i w (ξ t k i ω) - gradient (f i) w‖ ^ 2 ∂ℙ ≤ σ ^ 2)
    (hg_L2 : ∀ t' k' (i : Fin C), (t' < t ∧ k' < E) ∨ (t' = t ∧ k' < E) → Integrable
      (fun ω ↦ ‖g i (perturbedTilde P β γ E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2) ℙ)
    (hG : ∀ t' ≤ t, ∀ k' < E, ∀ i : Fin C,
      ∫ ω, ‖g i (perturbedTilde P β γ E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2 ∂ℙ ≤ G ^ 2) :
    let p : Fin C → ℝ := fun i ↦ ∑ j : Fin C, P i j
    let wstar := perturbedGlobalMinimizer hPnonneg hPsum hμ hf_sc
    let Γ := perturbedHeterogeneity hPnonneg hPsum hμ hf_sc
    let S := weightSqSum p
    (∫ ω, ‖perturbedAvg P β γ E w0 g ξ t (k + 1) ω - wstar‖ ^ 2 ∂ℙ) ≤
      (1 - β * μ * γ t) * (∫ ω, ‖perturbedAvg P β γ E w0 g ξ t k ω - wstar‖ ^ 2 ∂ℙ) +
        (-(1 - β) * μ * γ t) * (∫ ω, ‖perturbedAvg P β γ E w0 g ξ t 0 ω - wstar‖ ^ 2 ∂ℙ) +
        (8 * (γ t) ^ 2 * (E : ℝ) ^ 2 * G ^ 2 *
          (4 + (1 - β) ^ 2 +
            if 1 ≤ t then 8 * (γ (t - 1)) ^ 2 * (1 - β) ^ 2 / ((γ t) ^ 2 * β ^ 2) else 0) +
          μ * (γ t) ^ 3 * β * (1 - β) * (E : ℝ) ^ 2 * G ^ 2 +
          (γ t) ^ 2 * S * σ ^ 2 + 6 * (γ t) ^ 2 * L * Γ) := by
  intro p wstar Γ S
  have hp_nn : ∀ i : Fin C, 0 ≤ p i := fun i ↦ Finset.sum_nonneg fun j _ ↦ hPnonneg i j
  obtain ⟨hwbar_k_L2, hwbar_0_L2, _, htilde_L2⟩ := perturbed_step_L2 hk hg_meas hξ_meas hg_L2
  let u : Ω → EuclideanSpace ℝ (Fin D) := fun ω ↦ (perturbedAvg P β γ E w0 g ξ t k ω - wstar) -
    γ t • ∑ i : Fin C, p i • gradient (f i) (perturbedTilde P β γ E w0 g ξ t k i ω)
  let e_noise : Ω → EuclideanSpace ℝ (Fin D) := fun ω ↦
    ∑ i : Fin C, p i • (g i (perturbedTilde P β γ E w0 g ξ t k i ω) (ξ t k i ω) -
      gradient (f i) (perturbedTilde P β γ E w0 g ξ t k i ω))
  have hdecomp :
      ∀ ω, perturbedAvg P β γ E w0 g ξ t (k + 1) ω - wstar = u ω - γ t • e_noise ω := fun ω ↦ by
    rw [perturbedAvg_succ]
    dsimp only [u, e_noise]
    simp only [smul_sub, Finset.sum_sub_distrib]
    module
  have hu_dep : DependsOnlyOn ξ (pastIndices C E t k) u :=
    ((dependsOnlyOn_perturbedAvg P β γ E w0 hg_meas ξ t k).sub
      (dependsOnlyOn_const ξ _ wstar)).sub
      ((DependsOnlyOn.finsetSum Finset.univ fun i _ ↦
        ((dependsOnlyOn_perturbedTilde P β γ E w0 hg_meas ξ t k i).comp
          (hf_sm i).continuous_grad.measurable).const_smul (p i)).const_smul _)
  have hu_L2 : MemLp u 2 ℙ :=
    (hwbar_k_L2.sub (memLp_const wstar)).sub
      ((memLp_two_finsetSum Finset.univ fun i _ ↦
        (memLp_gradient_comp_of_hasLipschitzGrad (hf_sm i) (htilde_L2 i)).const_smul
          (p i)).const_smul (γ t))
  obtain ⟨he_L2, hcross, hvar⟩ := perturbed_step_noise_ortho_and_var hf_sm hg_meas hξ_meas
    hξ_indep h_unbiased h_int_g h_var (fun i ↦ hg_L2 t k i (Or.inr ⟨rfl, hk⟩)) htilde_L2
    hu_dep hu_L2
  have hint_u := integrable_norm_sq_of_memLp_two hu_L2
  let dk : Ω → ℝ := fun ω ↦ ‖perturbedAvg P β γ E w0 g ξ t k ω - wstar‖ ^ 2
  let d0 : Ω → ℝ := fun ω ↦ ‖perturbedAvg P β γ E w0 g ξ t 0 ω - wstar‖ ^ 2
  let k0 : Ω → ℝ := fun ω ↦
    ‖perturbedAvg P β γ E w0 g ξ t k ω - perturbedAvg P β γ E w0 g ξ t 0 ω‖ ^ 2
  let sdiv : Ω → ℝ := fun ω ↦
    ∑ i : Fin C, p i *
      ‖perturbedAvg P β γ E w0 g ξ t k ω - perturbedTilde P β γ E w0 g ξ t k i ω‖ ^ 2
  have hint_dk : Integrable dk ℙ := by
    simpa only [dk, Pi.sub_apply] using
      integrable_norm_sq_of_memLp_two (hwbar_k_L2.sub (memLp_const wstar))
  have hint_d0 : Integrable d0 ℙ := by
    simpa only [d0, Pi.sub_apply] using
      integrable_norm_sq_of_memLp_two (hwbar_0_L2.sub (memLp_const wstar))
  have hint_k0 : Integrable k0 ℙ := by
    simpa only [k0, Pi.sub_apply] using
      integrable_norm_sq_of_memLp_two (hwbar_k_L2.sub hwbar_0_L2)
  have hint_div : ∀ i : Fin C, Integrable (fun ω ↦
      ‖perturbedAvg P β γ E w0 g ξ t k ω - perturbedTilde P β γ E w0 g ξ t k i ω‖ ^ 2) ℙ :=
    fun i ↦ by
      simpa only [Pi.sub_apply] using
        integrable_norm_sq_of_memLp_two (hwbar_k_L2.sub (htilde_L2 i))
  have hint_sdiv : Integrable sdiv ℙ :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hint_div i).const_mul (p i)
  let c1 := 1 - β * μ * γ t
  let c2 := (1 - β) * μ * γ t
  let c3 := μ * γ t * β * (1 - β)
  let c4 := 6 * (γ t) ^ 2 * L * Γ
  have hi1 : Integrable (fun ω ↦ c1 * dk ω - c2 * d0 ω) ℙ :=
    (hint_dk.const_mul c1).sub (hint_d0.const_mul c2)
  have hi2 : Integrable (fun ω ↦ c1 * dk ω - c2 * d0 ω + c3 * k0 ω) ℙ :=
    hi1.add (hint_k0.const_mul c3)
  have hi3 : Integrable (fun ω ↦ c1 * dk ω - c2 * d0 ω + c3 * k0 ω + 2 * sdiv ω) ℙ :=
    hi2.add (hint_sdiv.const_mul 2)
  have hi4 : Integrable (fun ω ↦ c1 * dk ω - c2 * d0 ω + c3 * k0 ω + 2 * sdiv ω + c4) ℙ :=
    hi3.add (integrable_const c4)
  have hInt_u := integral_mono hint_u hi4 fun ω ↦
    perturbed_strongly_convex_u_norm_sq_le hp_nn hPsum hL hμ hγ0 hγL hf_sm hf_sc
      (perturbedAvg P β γ E w0 g ξ t k ω) (perturbedAvg P β γ E w0 g ξ t 0 ω)
      (fun i ↦ perturbedTilde P β γ E w0 g ξ t k i ω)
      (lemma_our_algorithm_average_perturbed_iterate hPsymm (fun i ↦ (hp_pos i).ne')
        hPsum β γ E w0 g ξ t k ω)
      wstar (uniqueMinimizer_isMinOn hμ (strongConvexOn_globalObj hp_nn hPsum hf_sc))
      (fun i ↦ uniqueMinimizer hμ (hf_sc i)) (fun i ↦ uniqueMinimizer_isMinOn hμ (hf_sc i))
  rw [integral_add hi3 (integrable_const _), integral_add hi2 (hint_sdiv.const_mul 2),
    integral_add hi1 (hint_k0.const_mul _),
    integral_sub (hint_dk.const_mul _) (hint_d0.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul] at hInt_u
  have hdev_le := integral_norm_sq_perturbedAvg_sub_init_le hPnonneg hPsum β γ E w0 hk.le
    hwbar_k_L2 hwbar_0_L2 (fun m hm i ↦ hg_L2 t m i (Or.inr ⟨rfl, hm.trans hk⟩))
    (fun m hm i ↦ hG t le_rfl m (hm.trans hk) i)
  have hdiv_le : ∫ ω, sdiv ω ∂ℙ ≤ 4 * (γ t) ^ 2 * (E : ℝ) ^ 2 * G ^ 2 * (4 + (1 - β) ^ 2 +
      if 1 ≤ t then 8 * (γ (t - 1)) ^ 2 * (1 - β) ^ 2 / ((γ t) ^ 2 * β ^ 2) else 0) := by
    refine integral_weighted_le Finset.univ p (fun i _ ↦ hp_nn i) hPsum (fun i _ ↦ hint_div i)
      fun i _ ↦ ?_
    have hb2 := lemma_our_algorithm_perturbed_iterates_difference hPsymm hPnonneg hp_pos hPsum
      hβ0 hβ1 γ hγ0 hk.le w0 hg_meas hξ_meas i
      (fun t' k' l h ↦ hg_L2 t' k' l (h.imp id fun ⟨ht', hk'⟩ ↦ ⟨ht', hk'.trans hk⟩))
      (fun m hm l ↦ hG t le_rfl m (hm.trans hk) l)
      (fun _ m hm l ↦ hG (t - 1) (Nat.sub_le t 1) m hm l)
    have hif_eq : (if 1 ≤ t then 8 * (γ (t - 1)) ^ 2 / (γ t) ^ 2 * (1 - 1 / β) ^ 2 else 0) =
        if 1 ≤ t then 8 * (γ (t - 1)) ^ 2 * (1 - β) ^ 2 / ((γ t) ^ 2 * β ^ 2) else 0 := by
      split_ifs <;> [(field_simp [hβ0.ne', hγ0.ne']; ring); rfl]
    rwa [hif_eq] at hb2
  have heq_int : ∫ ω, ‖perturbedAvg P β γ E w0 g ξ t (k + 1) ω - wstar‖ ^ 2 ∂ℙ =
      (∫ ω, ‖u ω‖ ^ 2 ∂ℙ) + (γ t) ^ 2 * (∫ ω, ‖e_noise ω‖ ^ 2 ∂ℙ) := by
    simp_rw [fun ω ↦ show ‖perturbedAvg P β γ E w0 g ξ t (k + 1) ω - wstar‖ ^ 2 =
        ‖u ω‖ ^ 2 - 2 * γ t * ⟪u ω, e_noise ω⟫ + (γ t) ^ 2 * ‖e_noise ω‖ ^ 2 by
      rw [hdecomp ω, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, mul_pow,
        sq_abs]
      ring]
    have hint_cr := (integrable_inner_of_memLp_two hu_L2 he_L2).const_mul (2 * γ t)
    have hint_e := (integrable_norm_sq_of_memLp_two he_L2).const_mul ((γ t) ^ 2)
    have huc : Integrable (fun ω ↦ ‖u ω‖ ^ 2 - 2 * γ t * ⟪u ω, e_noise ω⟫) ℙ := hint_u.sub hint_cr
    rw [integral_add huc hint_e, integral_sub hint_u hint_cr,
      integral_const_mul, hcross, mul_zero, sub_zero, integral_const_mul]
  linarith only [heq_int, hInt_u,
    mul_le_mul_of_nonneg_left hdev_le (by positivity : (0 : ℝ) ≤ μ * γ t * β * (1 - β)),
    mul_le_mul_of_nonneg_left hdiv_le (by norm_num : (0 : ℝ) ≤ 2),
    mul_le_mul_of_nonneg_left hvar (sq_nonneg (γ t))]

/-- **Lemma B.3** (`lemma:our_algorithm_single_round_global_progress`,
`appendices/analysis_our_algorithm.tex` L112–253):
Single-round progress of Algorithm 1 for `μ`-strongly convex, `L`-smooth objectives when
`γ_t ≤ min (1 / (2 L)) (1 / (β μ))`. -/
theorem lemma_our_algorithm_single_round_global_progress
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {P : Matrix (Fin C) (Fin C) ℝ} (hPsymm : ∀ i j, P i j = P j i)
    (hPnonneg : ∀ i j, 0 ≤ P i j) (hp_pos : ∀ i, 0 < ∑ j : Fin C, P i j)
    (hPsum : ∑ i : Fin C, ∑ j : Fin C, P i j = 1)
    {β L μ G σ : ℝ} {γ : ℕ → ℝ} {E t : ℕ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L) (hμ : 0 < μ) (hE : 1 ≤ E) (hγ0 : 0 < γ t)
    (hγ_le : γ t ≤ min (1 / (2 * L)) (1 / (β * μ)))
    {f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradient (f i)))
    (hf_sc : ∀ i, StrongConvexOn Set.univ μ (f i))
    (w0 : EuclideanSpace ℝ (Fin D))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' i, Measurable (ξ t' k' i))
    (hξ_indep : iIndepFun (fun idx : ℕ × ℕ × Fin C ↦ ξ idx.1 idx.2.1 idx.2.2) ℙ)
    (h_unbiased : ∀ k < E, ∀ i w, ∫ ω, g i w (ξ t k i ω) ∂ℙ = gradient (f i) w)
    (h_int_g : ∀ k < E, ∀ i w, Integrable (fun ω ↦ g i w (ξ t k i ω)) ℙ)
    (h_var : ∀ k < E, ∀ i w, ∫ ω, ‖g i w (ξ t k i ω) - gradient (f i) w‖ ^ 2 ∂ℙ ≤ σ ^ 2)
    (hg_L2 : ∀ t' k' (i : Fin C), (t' < t ∧ k' < E) ∨ (t' = t ∧ k' < E) → Integrable
      (fun ω ↦ ‖g i (perturbedTilde P β γ E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2) ℙ)
    (hG : ∀ t' ≤ t, ∀ k' < E, ∀ i : Fin C,
      ∫ ω, ‖g i (perturbedTilde P β γ E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2 ∂ℙ ≤ G ^ 2) :
    let p : Fin C → ℝ := fun i ↦ ∑ j : Fin C, P i j
    let wstar := perturbedGlobalMinimizer hPnonneg hPsum hμ hf_sc
    let Γ := perturbedHeterogeneity hPnonneg hPsum hμ hf_sc
    let S := weightSqSum p
    let κ := 1 - 1 / β + (1 / β) * (1 - β * μ * γ t) ^ E
    let A := 8 * (γ t) ^ 2 * (E : ℝ) ^ 3 * G ^ 2 * (4 + (1 - β) ^ 2 +
          if 1 ≤ t then 8 * (γ (t - 1)) ^ 2 * (1 - β) ^ 2 / ((γ t) ^ 2 * β ^ 2) else 0) +
      μ * (γ t) ^ 3 * β * (1 - β) * (E : ℝ) ^ 3 * G ^ 2 +
      (γ t) ^ 2 * (E : ℝ) * S * σ ^ 2 + 6 * (γ t) ^ 2 * L * (E : ℝ) * Γ
    κ ≤ 1 - μ * γ t ∧
      (∫ ω, ‖perturbedAvg P β γ E w0 g ξ (t + 1) 0 ω - wstar‖ ^ 2 ∂ℙ) ≤
        κ * (∫ ω, ‖perturbedAvg P β γ E w0 g ξ t 0 ω - wstar‖ ^ 2 ∂ℙ) + A := by
  intro p wstar Γ S κ A
  have hγL := hγ_le.trans (min_le_left _ _)
  have hγβμ := hγ_le.trans (min_le_right _ _)
  refine ⟨perturbed_kappa_le hβ0 hμ hE hγ0.le hγβμ, ?_⟩
  let a := 1 - β * μ * γ t
  let c := 8 * (γ t) ^ 2 * (E : ℝ) ^ 2 * G ^ 2 * (4 + (1 - β) ^ 2 +
      if 1 ≤ t then 8 * (γ (t - 1)) ^ 2 * (1 - β) ^ 2 / ((γ t) ^ 2 * β ^ 2) else 0) +
    μ * (γ t) ^ 3 * β * (1 - β) * (E : ℝ) ^ 2 * G ^ 2 +
    (γ t) ^ 2 * S * σ ^ 2 + 6 * (γ t) ^ 2 * L * Γ
  have ha0 : 0 ≤ a := by
    have h := mul_le_mul_of_nonneg_left hγβμ (mul_pos hβ0 hμ).le
    rw [mul_one_div_cancel (mul_pos hβ0 hμ).ne'] at h
    dsimp only [a]
    linarith
  have hp_nn : ∀ i : Fin C, 0 ≤ p i := fun i ↦ Finset.sum_nonneg fun j _ ↦ hPnonneg i j
  have hΓ_ge := statisticalHeterogeneity_nonneg hp_nn wstar
    fun i ↦ uniqueMinimizer_isMinOn hμ (hf_sc i)
  have hS_ge := weightSqSum_nonneg p
  have hif_ge : 0 ≤ if 1 ≤ t then
      8 * (γ (t - 1)) ^ 2 * (1 - β) ^ 2 / ((γ t) ^ 2 * β ^ 2) else 0 := by
    split_ifs <;> positivity
  have h1mb : 0 ≤ 1 - β := by linarith only [hβ1]
  have hc0 : 0 ≤ c := by dsimp only [c]; positivity
  let D_seq : ℕ → ℝ := fun k ↦ ∫ ω, ‖perturbedAvg P β γ E w0 g ξ t k ω - wstar‖ ^ 2 ∂ℙ
  have hlin := linear_recurrence_le_of_lt ha0
    (by linarith only [mul_pos (mul_pos hβ0 hμ) hγ0]) hc0 (D_seq := D_seq) fun k hk ↦
      perturbed_strongly_convex_step_le hPsymm hPnonneg hp_pos hPsum hβ0 hβ1 hL hμ hγ0 hγL hk
        hf_sm hf_sc w0 hg_meas hξ_meas hξ_indep (h_unbiased k hk) (h_int_g k hk) (h_var k hk)
        hg_L2 hG
  have hcoeff : a ^ E + -(1 - β) * μ * γ t * ((1 - a ^ E) / (1 - a)) = κ := by
    rw [show 1 - a = β * μ * γ t by dsimp only [a]; ring]
    dsimp only [κ]
    field_simp [hβ0.ne', hμ.ne', hγ0.ne']
    ring
  rw [show D_seq E = ∫ ω, ‖perturbedAvg P β γ E w0 g ξ (t + 1) 0 ω - wstar‖ ^ 2 ∂ℙ from
    by simp only [D_seq, perturbedAvg_round_succ_zero hPsum]] at hlin
  rwa [hcoeff, show c * (E : ℝ) = A by dsimp only [c, A]; ring] at hlin

/-- **Theorem 3** (`theorem:convergence_our_algorithm_strongly_convex`, `main.tex` L347–354):
Convergence rate of Algorithm 1 for `μ`-strongly convex, `L`-smooth losses with constant step size
`γ = (2 L E)⁻¹`. -/
theorem theorem_convergence_our_algorithm_strongly_convex
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    (hD : 0 < D) {P : Matrix (Fin C) (Fin C) ℝ} (hPsymm : ∀ i j, P i j = P j i)
    (hPnonneg : ∀ i j, 0 ≤ P i j) (hp_pos : ∀ i, 0 < ∑ j : Fin C, P i j)
    (hPsum : ∑ i : Fin C, ∑ j : Fin C, P i j = 1)
    {β L μ G σ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L) (hμ : 0 < μ)
    {E : ℕ} (hE : 1 ≤ E)
    {f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradient (f i)))
    (hf_sc : ∀ i, StrongConvexOn Set.univ μ (f i))
    (w0 : EuclideanSpace ℝ (Fin D))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' i, Measurable (ξ t' k' i))
    (hξ_indep : iIndepFun (fun idx : ℕ × ℕ × Fin C ↦ ξ idx.1 idx.2.1 idx.2.2) ℙ) (t : ℕ)
    (h_unbiased : ∀ t' < t, ∀ k' < E, ∀ i w, ∫ ω, g i w (ξ t' k' i ω) ∂ℙ = gradient (f i) w)
    (h_int_g : ∀ t' < t, ∀ k' < E, ∀ i w, Integrable (fun ω ↦ g i w (ξ t' k' i ω)) ℙ)
    (h_var : ∀ t' < t, ∀ k' < E, ∀ i w,
      ∫ ω, ‖g i w (ξ t' k' i ω) - gradient (f i) w‖ ^ 2 ∂ℙ ≤ σ ^ 2)
    (hg_L2 : ∀ t' < t, ∀ k' < E, ∀ i : Fin C, Integrable (fun ω ↦
      ‖g i (perturbedTilde P β (fun _ ↦ (2 * L * (E : ℝ))⁻¹) E w0 g ξ t' k' i ω)
        (ξ t' k' i ω)‖ ^ 2) ℙ)
    (hG : ∀ t' < t, ∀ k' < E, ∀ i : Fin C, ∫ ω,
      ‖g i (perturbedTilde P β (fun _ ↦ (2 * L * (E : ℝ))⁻¹) E w0 g ξ t' k' i ω)
        (ξ t' k' i ω)‖ ^ 2 ∂ℙ ≤ G ^ 2) :
    let p : Fin C → ℝ := fun i ↦ ∑ j : Fin C, P i j
    let γ : ℕ → ℝ := fun _ ↦ (2 * L * (E : ℝ))⁻¹
    let wstar := perturbedGlobalMinimizer hPnonneg hPsum hμ hf_sc
    let Γ := perturbedHeterogeneity hPnonneg hPsum hμ hf_sc
    let S := weightSqSum p
    let A_coeff := 4 + (1 - β) ^ 2 + 8 * (1 - 1 / β) ^ 2
    let Δ := globalObj p f w0 - globalObj p f wstar
    (∫ ω, globalObj p f (perturbedAvg P β γ E w0 g ξ t 0 ω) ∂ℙ) - globalObj p f wstar ≤
      (L * Δ / μ) * (1 - μ / ((β + 2) * L)) ^ t +
        S * σ ^ 2 / (4 * μ) + 3 * L * Γ / (2 * μ) +
        2 * A_coeff * (E : ℝ) ^ 2 * G ^ 2 / μ +
        β * (1 - β) * (E : ℝ) * G ^ 2 / (8 * L) := by
  intro p γ wstar Γ S A_coeff Δ
  have hp_nn : ∀ i : Fin C, 0 ≤ p i := fun i ↦ Finset.sum_nonneg fun j _ ↦ hPnonneg i j
  have hf_glob_sm := hasLipschitzGrad_globalObj hp_nn hPsum hf_sm
  have hf_glob_sc := strongConvexOn_globalObj hp_nn hPsum hf_sc
  have hμL : μ ≤ L := mu_le_L_of_hasLipschitzGrad_of_strongConvexOn hD hf_glob_sm hf_glob_sc
  have hE_pos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr (by omega)
  have hE1 : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
  have hγ0 : 0 < γ 0 := by dsimp only [γ]; positivity
  have hγL : γ 0 ≤ 1 / (2 * L) := by
    dsimp only [γ]
    rw [one_div]
    exact inv_anti₀ (by positivity) (by nlinarith only [hL, hE1])
  have hγβμ : γ 0 ≤ 1 / (β * μ) := by
    dsimp only [γ]
    rw [one_div]
    exact inv_anti₀ (mul_pos hβ0 hμ) (by nlinarith only [hβ0, hβ1, hμ, hL, hμL, hE1])
  have hγ_le := le_min hγL hγβμ
  let κ := 1 - 1 / β + (1 / β) * (1 - β * μ * γ 0) ^ E
  let A_const := 8 * (γ 0) ^ 2 * (E : ℝ) ^ 3 * G ^ 2 * A_coeff +
    μ * (γ 0) ^ 3 * β * (1 - β) * (E : ℝ) ^ 3 * G ^ 2 +
    (γ 0) ^ 2 * (E : ℝ) * S * σ ^ 2 + 6 * (γ 0) ^ 2 * L * (E : ℝ) * Γ
  have hκ_half : 1 / 2 ≤ κ := by
    have hstep_le : β * μ * γ 0 ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hγβμ (mul_pos hβ0 hμ).le
      rwa [mul_one_div_cancel (mul_pos hβ0 hμ).ne'] at h
    have hbern := one_add_mul_le_pow (a := -(β * μ * γ 0)) (by linarith only [hstep_le]) E
    rw [show 1 + -(β * μ * γ 0) = 1 - β * μ * γ 0 by ring, show (E : ℝ) * (-(β * μ * γ 0)) =
      -(β * μ / (2 * L)) by dsimp only [γ]; field_simp [hL.ne', hE_pos.ne']] at hbern
    have hmulβ := mul_le_mul_of_nonneg_left hbern (one_div_nonneg.mpr hβ0.le)
    have hident : 1 - 1 / β + (1 / β) * (1 + -(β * μ / (2 * L))) = 1 - μ / (2 * L) := by
      field_simp [hβ0.ne', hL.ne']
      ring
    have hμ2L : μ / (2 * L) ≤ 1 / 2 :=
      (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith only [hμL])
    dsimp only [κ]
    linarith only [hmulβ, hident, hμ2L]
  have hκ_ge : 0 ≤ κ := by linarith only [hκ_half]
  have hκ_le_rate := perturbed_kappa_le hβ0 hμ hE hγ0.le hγβμ
  have hκ_lt : κ < 1 := by linarith only [hκ_le_rate, mul_pos hμ hγ0]
  have hΓ_ge := statisticalHeterogeneity_nonneg hp_nn wstar
    fun i ↦ uniqueMinimizer_isMinOn hμ (hf_sc i)
  have hS_ge := weightSqSum_nonneg p
  have h1mb : 0 ≤ 1 - β := by linarith only [hβ1]
  have hA_ge : 0 ≤ A_const := by dsimp only [A_const, A_coeff]; positivity
  let D_round : ℕ → ℝ := fun r ↦ ∫ ω, ‖perturbedAvg P β γ E w0 g ξ r 0 ω - wstar‖ ^ 2 ∂ℙ
  have hD_unroll : ∀ r ≤ t, D_round r ≤ κ ^ r * D_round 0 +
      A_const * ∑ m ∈ Finset.range r, κ ^ m := fun r ↦ by
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have hstep := (lemma_our_algorithm_single_round_global_progress hPsymm hPnonneg hp_pos hPsum
        (γ := γ) (t := r) hβ0 hβ1 hL hμ hE hγ0 hγ_le hf_sm hf_sc w0 hg_meas hξ_meas hξ_indep
        (h_unbiased r hr) (h_int_g r hr) (h_var r hr)
        (fun t' k' i h ↦ h.elim (fun ⟨ht', hk'⟩ ↦ hg_L2 t' (lt_trans ht' hr) k' hk' i)
          (fun ⟨ht', hk'⟩ ↦ ht' ▸ hg_L2 r hr k' hk' i))
        (fun t' ht' k' hk' i ↦ hG t' (lt_of_le_of_lt ht' hr) k' hk' i)).2
      have hif_le :
          (if 1 ≤ r then 8 * (γ (r - 1)) ^ 2 * (1 - β) ^ 2 / ((γ r) ^ 2 * β ^ 2) else 0) ≤
            8 * (1 - 1 / β) ^ 2 := by
        split_ifs
        · exact (show 8 * (γ (r - 1)) ^ 2 * (1 - β) ^ 2 / ((γ r) ^ 2 * β ^ 2) =
            8 * (1 - 1 / β) ^ 2 by
              dsimp only [γ]; field_simp [hβ0.ne', hL.ne', hE_pos.ne']; ring).le
        · positivity
      have hmulA := mul_le_mul_of_nonneg_left hif_le
        (by positivity : 0 ≤ 8 * (γ 0) ^ 2 * (E : ℝ) ^ 3 * G ^ 2)
      have hstep' : D_round (r + 1) ≤ κ * D_round r + A_const := by
        dsimp only [γ, A_const, A_coeff] at hstep hmulA ⊢
        linarith only [hstep, hmulA]
      have hmul := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hr)) hκ_ge
      rw [Finset.sum_range_succ']
      simp only [pow_zero, pow_succ', ← Finset.mul_sum]
      nlinarith only [hstep', hmul]
  have hsum_geom : ∑ m ∈ Finset.range t, κ ^ m ≤ 1 / (γ 0 * μ) := by
    rw [geom_sum_eq hκ_lt.ne t, show (κ ^ t - 1) / (κ - 1) = (1 - κ ^ t) / (1 - κ) by
      field_simp [sub_ne_zero.mpr hκ_lt.ne, sub_ne_zero.mpr hκ_lt.ne.symm]; ring]
    exact (div_le_div_of_nonneg_left (sub_nonneg.mpr (pow_le_one₀ hκ_ge hκ_lt.le))
      (mul_pos hγ0 hμ) (by linarith only [hκ_le_rate])).trans
      (div_le_div_of_nonneg_right (by linarith only [pow_nonneg hκ_ge t]) (mul_pos hγ0 hμ).le)
  have hDt : D_round t ≤ κ ^ t * D_round 0 + A_const / (γ 0 * μ) := by
    have h2 := mul_le_mul_of_nonneg_left hsum_geom hA_ge
    rw [mul_one_div] at h2
    linarith only [h2, hD_unroll t le_rfl]
  have hD0_le : D_round 0 ≤ 2 * Δ / μ := by
    have hD0_eq : D_round 0 = ‖w0 - wstar‖ ^ 2 := by
      dsimp only [D_round]
      simp_rw [perturbedAvg_round_zero_zero hPsum]
      rw [integral_const, probReal_univ, one_smul]
    rw [hD0_eq, le_div_iff₀ hμ]
    have hqg := hf_glob_sc.half_mul_norm_sub_sq_le_of_isMin
      (uniqueMinimizer_isMinOn hμ hf_glob_sc) w0
    change μ / 2 * ‖w0 - wstar‖ ^ 2 ≤ Δ at hqg
    linarith only [hqg]
  have hwbar_t_L2 : MemLp (perturbedAvg P β γ E w0 g ξ t 0) 2 ℙ :=
    memLp_two_perturbedAvg P β γ E w0 hg_meas hξ_meas fun t' k' i h ↦
      h.elim (fun ⟨ht', hk'⟩ ↦ hg_L2 t' ht' k' hk' i)
        (fun ⟨_, hk'⟩ ↦ absurd hk' (Nat.not_lt_zero _))
  have hobj_le : (∫ ω, globalObj p f (perturbedAvg P β γ E w0 g ξ t 0 ω) ∂ℙ) -
      globalObj p f wstar ≤ (L / 2) * D_round t := by
    have hint_obj := integrable_comp_of_hasLipschitzGrad hf_glob_sm hwbar_t_L2
    have hm := integral_mono (hint_obj.sub (integrable_const _))
      ((integrable_norm_sq_of_memLp_two (hwbar_t_L2.sub (memLp_const wstar))).const_mul (L / 2))
      fun ω ↦ hf_glob_sm.sub_le_half_mul_norm_sub_sq_of_isMin
        (uniqueMinimizer_isMinOn hμ hf_glob_sc) _
    simp only [Pi.sub_apply] at hm
    rwa [integral_sub hint_obj (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_const_mul] at hm
  have hκ_exp : κ ≤ 1 - μ / ((β + 2) * L) := by
    set z := β * μ / (2 * L)
    have hz_pos : 0 < z := by dsimp only [z]; positivity
    have hz_half : z ≤ 1 / 2 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      (by nlinarith only [hβ1, hμ, hμL])
    have hpow := one_sub_div_pow_le_inv_add (z := z) hz_pos hE (by linarith only [hz_half, hE1])
    rw [show z / (E : ℝ) = β * μ * γ 0 by dsimp only [z, γ]; field_simp [hE_pos.ne', hL.ne']]
      at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (one_div_nonneg.mpr hβ0.le)
    have halg : 1 - 1 / β + (1 / β) * (1 / (1 + z)) = 1 - μ / (β * μ + 2 * L) := by
      dsimp only [z]
      have h1z : 1 + β * μ / (2 * L) ≠ 0 := by positivity
      have hden : β * μ + 2 * L ≠ 0 := by positivity
      field_simp [h1z, hden, hβ0.ne', hL.ne']
      ring
    have hdiv_le : μ / ((β + 2) * L) ≤ μ / (β * μ + 2 * L) :=
      div_le_div_of_nonneg_left hμ.le (by positivity : 0 < β * μ + 2 * L)
        (by nlinarith only [hβ0, hμL])
    dsimp only [κ]
    linarith only [hmul, halg, hdiv_le]
  have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr (uniqueMinimizer_isMinOn hμ hf_glob_sc (Set.mem_univ w0))
  have hterm1 : (L / 2) * (κ ^ t * D_round 0) ≤ (L * Δ / μ) * (1 - μ / ((β + 2) * L)) ^ t := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD0_le (pow_nonneg hκ_ge t))
      (by positivity : 0 ≤ L / 2)
    have h2 : (L / 2) * (κ ^ t * (2 * Δ / μ)) = (L * Δ / μ) * κ ^ t := by field_simp [hμ.ne']
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκ_ge hκ_exp t)
      (by positivity : 0 ≤ L * Δ / μ)
    linarith only [h1, h2, h3]
  have hterm2 : (L / 2) * (A_const / (γ 0 * μ)) =
      S * σ ^ 2 / (4 * μ) + 3 * L * Γ / (2 * μ) +
        2 * A_coeff * (E : ℝ) ^ 2 * G ^ 2 / μ + β * (1 - β) * (E : ℝ) * G ^ 2 / (8 * L) := by
    dsimp only [A_const, γ]
    field_simp [hE_pos.ne', hL.ne', hμ.ne']
    ring
  linarith only [hobj_le, mul_le_mul_of_nonneg_left hDt (by positivity : 0 ≤ L / 2),
    hterm1, hterm2]

end PerturbedFedStronglyConvex

end Papers.arxiv_2410_05545
