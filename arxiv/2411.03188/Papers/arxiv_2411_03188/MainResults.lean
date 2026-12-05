module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Gelfreich, A. Vieiro, "On exponentially
   accurate approximation of a near the identity map by an autonomous flow", arXiv:2411.03188,
   https://arxiv.org/abs/2411.03188v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03188.AuxVectorField

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Theorem 1, Optimal Exponential Approximation, and First-Order Bound (`m = 1`)

This module completes the formalization of V. Gelfreich and A. Vieiro,
*"On exponentially accurate approximation of a near the identity map by an autonomous flow"*
(`arXiv:2411.03188`):

1. **Joint holomorphicity and orbit bounds for `X_{m,\mu}` (`main.tex:189, 217-220, 258-264`)**:
   - `(\mu, x) \mapsto X_{m,\mu}(x)` is complex differentiable on
     `\mathrm{ball}\ 0\ \mu_m \times D_{\delta/3}`,
   - for `m \ge 2`, `|\mu| < \mu_m / 4`, and `x_0 \in D_0`, the flow trajectory
     `t \mapsto \Phi^t_{X_{m,\mu}}(x_0)` exists on `[0, 1]` inside `D_{\delta/3}` and satisfies
     `\|\Phi^1_{X_{m,\mu}}(x_0) - x_0\| \le 2 \varepsilon |\mu|` and
     `\|\Phi^1_{X_{m,\mu}}(x_0) - f_\mu(x_0)\| \le 3 \varepsilon |\mu|`,
   - `\mu \mapsto \Phi^1_{X_{m,\mu}}(x_0)` is complex differentiable on
     `\mathrm{ball}\ 0\ (\mu_m / 4)`.
2. **Theorem 1 (`\label{Thm:alaNeishtadt}`, `main.tex:124-141, 264-293`)**:
   - `neishtadt_discrete_averaging_approx`: if `f` is complex differentiable on `D_\delta`,
     `\|f - \xi\|_{D_\delta} \le \varepsilon`, `\varepsilon / \delta \le 1 / (6 e)`, and
     `2 \le m \le M_\varepsilon + 1` where `M_\varepsilon = \frac{\delta}{6 e \varepsilon}`, then
     `X_m` is complex differentiable on `D_{\delta/3}`, `\|X_m\|_{D_{\delta/3}} \le 2 \varepsilon`,
     and `\|\Phi^1_{X_m} - f\|_{D_0} \le 3 \varepsilon (6 (m - 1) \varepsilon / \delta)^m`.
   - `neishtadt_discrete_averaging_exponential_approx`: for the optimal order
     `m = \lfloor M_\varepsilon \rfloor + 1` (`optimalOrder δ ε`),
     `\|\Phi^1_{X_m} - f\|_{D_0} \le 3 \varepsilon \exp(-\delta / (6 e \varepsilon))`.
3. **Remark 2 (`m = 1` bound, `main.tex:298-323`)**:
   - `first_order_interpolating_approx`: for `m = 1`, `X_1(x) = f(x) - x` and when
     `\varepsilon < \delta`, `\|\Phi^1_{X_1} - f\|_{D_0} \le 2 \varepsilon^2 / \delta`.
4. **Finite-dimensional `\mathbb{C}^n` (`Fin n → ℂ`) specializations and non-vacuous witness**:
   - `neishtadt_discrete_averaging_approx_complexPi`,
   - `neishtadt_discrete_averaging_exponential_approx_complexPi`,
   - `first_order_interpolating_approx_complexPi`,
   - `nonvacuous_neishtadt_approx_complexPi`.

## Main declarations

- `Papers.arxiv_2411_03188.differentiableOn_uncurry_interpolatingVectorField_familyMap`
- `Papers.arxiv_2411_03188.differentiableOn_mu_flowTimeOne_interpolatingVectorField_familyMap`
- `Papers.arxiv_2411_03188.norm_flowTimeOne_interpolatingVectorField_sub_le`
- `Papers.arxiv_2411_03188.neishtadt_discrete_averaging_approx`
- `Papers.arxiv_2411_03188.neishtadt_discrete_averaging_exponential_approx`
- `Papers.arxiv_2411_03188.first_order_interpolating_approx`
- `Papers.arxiv_2411_03188.neishtadt_discrete_averaging_approx_complexPi`
- `Papers.arxiv_2411_03188.neishtadt_discrete_averaging_exponential_approx_complexPi`
- `Papers.arxiv_2411_03188.first_order_interpolating_approx_complexPi`

## Source correspondence

- `main.tex` (`arXiv:2411.03188`):
  - Lines 124–141:
    `neishtadt_discrete_averaging_approx`, `neishtadt_discrete_averaging_exponential_approx`.
  - Lines 217–220, 258–293:
    `flow_interpolatingVectorField_familyMap_mem_and_norm_sub_le`,
    `differentiableOn_mu_flowTimeOne_interpolatingVectorField_familyMap`,
    `norm_flowTimeOne_interpolatingVectorField_sub_le`.
  - Lines 298–323 (Remark 2, `m = 1`):
    `first_order_interpolating_approx_pointwise`, `first_order_interpolating_approx`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function Metric Real Set
open scoped BigOperators Topology

namespace Papers.arxiv_2411_03188

section GeneralBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem differentiableOn_sum_finset {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {ι : Type*} (s : Finset ι) {F : ι → V → E} {U : Set V}
    (hF : ∀ i ∈ s, DifferentiableOn ℂ (F i) U) :
    DifferentiableOn ℂ (fun z ↦ ∑ i ∈ s, F i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [sum_empty] using differentiableOn_const (0 : E)
  | @insert a s ha ih =>
    have hfun : (fun z ↦ ∑ i ∈ insert a s, F i z) =
        fun z ↦ F a z + ∑ i ∈ s, F i z := by
      ext z
      exact sum_insert ha
    rw [hfun]
    exact (hF a (mem_insert_self a s)).add (ih fun i hi ↦ hF i (mem_insert_of_mem hi))

/-- The time-one flow of the zero vector field `0 : E → E` is the identity map. -/
@[simp, grind =]
theorem flowTimeOne_zero_vectorField (x₀ : E) :
    flowTimeOne (fun _ : E ↦ (0 : E)) x₀ = x₀ := by
  have hsol := autonomousFlow_isLocalForwardODESol (U := univ) (r := 1) (M := 0) (T := 1)
    (x₀ := x₀) (differentiableOn_const (0 : E)) le_rfl zero_le_one (subset_univ _)
    (fun _ _ ↦ by simp only [norm_zero, le_rfl]) (by norm_num)
  have hnorm : ‖flowTimeOne (fun _ : E ↦ (0 : E)) x₀ - x₀‖ ≤ 0 := by
    rw [flowTimeOne_def]
    simpa only [zero_mul] using hsol.2.2 1 ⟨zero_le_one, le_rfl⟩
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _)))

/-! ### 1. Joint Holomorphicity of `X_{m,\mu}` and `\mu \mapsto \Phi^1_{X_{m,\mu}}(x_0)` -/

omit [CompleteSpace E] in
/-- Joint complex differentiability of `(\mu, x) \mapsto X_{m,\mu}(x)` on
`\mathrm{ball}\ 0\ \mu_m \times D_{\delta/3}` (`main.tex:189`). -/
theorem differentiableOn_uncurry_interpolatingVectorField_familyMap
    {D₀ : Set E} {f : E → E} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (thickening δ D₀))
    (hf_bound : ∀ x ∈ thickening δ D₀, ‖f x - x‖ ≤ ε) (m : ℕ) :
    DifferentiableOn ℂ
      (fun p : ℂ × E ↦ interpolatingVectorField (familyMap f p.1) m p.2)
      (ball 0 (muRadius δ ε m) ×ˢ thickening (δ / 3) D₀) := by
  let W : Set (ℂ × E) := ball 0 (muRadius δ ε m) ×ˢ thickening (δ / 3) D₀
  have hiter_diff :
      ∀ k ≤ m,
        DifferentiableOn ℂ (fun p : ℂ × E ↦ (familyMap f p.1)^[k] p.2) W := by
    intro k
    induction k with
    | zero =>
      intro _
      exact differentiableOn_snd
    | succ k ih =>
      intro hkm
      have hk_diff := ih (by omega)
      have hk_maps : MapsTo (fun p : ℂ × E ↦ (p.1, (familyMap f p.1)^[k] p.2))
          W (univ ×ˢ thickening δ D₀) := fun p hp ↦ by
        refine ⟨mem_univ p.1, ?_⟩
        have hμ_le : ‖p.1‖ ≤ muRadius δ ε m := (mem_ball_zero_iff.mp hp.1).le
        exact (familyMap_iterate_mem_thickening_and_norm_sub_le hδ hε hf_bound hμ_le hp.2 k
          (by omega)).2.1
      have hfam_uncurry : DifferentiableOn ℂ (fun q : ℂ × E ↦ familyMap f q.1 q.2)
          (univ ×ˢ thickening δ D₀) :=
        differentiableOn_uncurry_familyMap hf
      have hfun : (fun p : ℂ × E ↦ (familyMap f p.1)^[k + 1] p.2) =
          (fun q : ℂ × E ↦ familyMap f q.1 q.2) ∘
            (fun p : ℂ × E ↦ (p.1, (familyMap f p.1)^[k] p.2)) := by
        ext p
        exact Function.iterate_succ_apply' (familyMap f p.1) k p.2
      rw [hfun]
      exact hfam_uncurry.comp (differentiableOn_fst.prodMk hk_diff) hk_maps
  have hdiff_k :
      ∀ k ∈ Finset.Icc 1 m,
        DifferentiableOn ℂ (fun p : ℂ × E ↦ finiteDiff (familyMap f p.1) k p.2) W := by
    intro k hk
    obtain ⟨_, hkm⟩ := Finset.mem_Icc.mp hk
    have hfun : (fun p : ℂ × E ↦ finiteDiff (familyMap f p.1) k p.2) =
        fun p : ℂ × E ↦ ∑ i ∈ range (k + 1),
          (((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) • ((familyMap f p.1)^[i] p.2)) := by
      ext p
      exact finiteDiff_eq_sum_iterate_complex (familyMap f p.1) k p.2
    rw [hfun]
    refine differentiableOn_sum_finset (range (k + 1)) fun i hi ↦ ?_
    have hik : i ≤ m := (Nat.lt_succ_iff.mp (mem_range.mp hi)).trans hkm
    exact (hiter_diff i hik).const_smul _
  have hX :
      (fun p : ℂ × E ↦ interpolatingVectorField (familyMap f p.1) m p.2) =
        fun p : ℂ × E ↦ ∑ k ∈ Finset.Icc 1 m,
          (((-1 : ℂ) ^ (k - 1) / (k : ℂ)) • finiteDiff (familyMap f p.1) k p.2) := by
    ext p
    exact interpolatingVectorField_def (familyMap f p.1) m p.2
  rw [hX]
  exact differentiableOn_sum_finset (Finset.Icc 1 m) fun k hk ↦ (hdiff_k k hk).const_smul _

/-- **Orbit existence and displacement bounds for `X_{m,\mu}` on `|\mu| < \mu_m / 4`
(`main.tex:217-220, 258-263`)**:
for `m \ge 2`, `\mu \in \mathrm{ball}\ 0\ (\mu_m / 4)`, and `x_0 \in D_0`, the trajectory
`s \mapsto \Phi^s_{X_{m,\mu}}(x_0)` is a forward ODE solution on `[0, 1]` remaining inside
`D_{\delta/3}`, and satisfies
`\|\Phi^1_{X_{m,\mu}}(x_0) - x_0\| \le 2 \varepsilon \|\mu\|` and
`\|\Phi^1_{X_{m,\mu}}(x_0) - f_\mu(x_0)\| \le 3 \varepsilon \|\mu\|`. -/
theorem flow_interpolatingVectorField_familyMap_mem_and_norm_sub_le
    {D₀ : Set E} {f : E → E} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (thickening δ D₀))
    (hf_bound : ∀ x ∈ thickening δ D₀, ‖f x - x‖ ≤ ε)
    {m : ℕ} (hm2 : 2 ≤ m) {μ : ℂ} (hμ : μ ∈ ball 0 (muRadius δ ε m / 4))
    {x₀ : E} (hx₀ : x₀ ∈ D₀) :
    ODE.IsLocalForwardODESol (interpolatingVectorField (familyMap f μ) m)
      (thickening (δ / 3) D₀) x₀ 1
      (fun s ↦ autonomousFlow (interpolatingVectorField (familyMap f μ) m) s x₀) ∧
    ‖flowTimeOne (interpolatingVectorField (familyMap f μ) m) x₀ - x₀‖ ≤
      2 * ε * ‖μ‖ ∧
    ‖flowTimeOne (interpolatingVectorField (familyMap f μ) m) x₀ - familyMap f μ x₀‖ ≤
      3 * ε * ‖μ‖ := by
  have hμm_pos : 0 < muRadius δ ε m := muRadius_pos hδ hε m
  have hμ_lt : ‖μ‖ < muRadius δ ε m / 4 := mem_ball_zero_iff.mp hμ
  have hμ_le_div4 : ‖μ‖ ≤ muRadius δ ε m / 4 := hμ_lt.le
  have hμ_le_m : ‖μ‖ ≤ muRadius δ ε m := by linarith
  have hm1_ge : (1 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  have h2ε_div4 : 2 * ε * (muRadius δ ε m / 4) ≤ δ / 3 := by
    have heq : 2 * ε * (muRadius δ ε m / 4) = δ / (3 * ((m : ℝ) - 1)) := by
      rw [muRadius_of_two_le δ ε hm2]
      field_simp [hε.ne', hm1_pos.ne']
      ring
    rw [heq]
    exact div_le_div_of_nonneg_left hδ.le (by positivity) (by nlinarith)
  have hMt_lt : (2 * ε * ‖μ‖) * 1 < δ / 3 := by
    have hlt1 : 2 * ε * ‖μ‖ < 2 * ε * (muRadius δ ε m / 4) :=
      mul_lt_mul_of_pos_left hμ_lt (by positivity)
    linarith
  have hball_sub : ball x₀ (δ / 3) ⊆ thickening (δ / 3) D₀ :=
    Metric.ball_subset_thickening hx₀ (δ / 3)
  have hX_diff : DifferentiableOn ℂ (interpolatingVectorField (familyMap f μ) m)
      (thickening (δ / 3) D₀) :=
    differentiableOn_interpolatingVectorField_familyMap hδ hε hf hf_bound hμ_le_m
  have hX_bound : ∀ y ∈ ball x₀ (δ / 3),
      ‖interpolatingVectorField (familyMap f μ) m y‖ ≤ 2 * ε * ‖μ‖ :=
    fun y hy ↦ norm_interpolatingVectorField_familyMap_le_two_mul hδ hε hf hf_bound
      hμ_le_div4 (hball_sub hy)
  have hsol := autonomousFlow_isLocalForwardODESol hX_diff (by positivity) zero_le_one
    hball_sub hX_bound hMt_lt
  have hPhi_sub : ‖flowTimeOne (interpolatingVectorField (familyMap f μ) m) x₀ - x₀‖ ≤
      2 * ε * ‖μ‖ := by
    rw [flowTimeOne_def]
    simpa only [mul_one] using hsol.2.2 1 ⟨zero_le_one, le_rfl⟩
  have hx₀_thick : x₀ ∈ thickening δ D₀ := self_subset_thickening hδ D₀ hx₀
  have hfam_sub : ‖familyMap f μ x₀ - x₀‖ ≤ ε * ‖μ‖ := by
    rw [familyMap_sub_self, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hf_bound x₀ hx₀_thick) (norm_nonneg μ)
  have htot :
      ‖flowTimeOne (interpolatingVectorField (familyMap f μ) m) x₀ - familyMap f μ x₀‖ ≤
        3 * ε * ‖μ‖ := by
    calc ‖flowTimeOne (interpolatingVectorField (familyMap f μ) m) x₀ - familyMap f μ x₀‖
        = ‖(flowTimeOne (interpolatingVectorField (familyMap f μ) m) x₀ - x₀) -
            (familyMap f μ x₀ - x₀)‖ := by abel_nf
      _ ≤ ‖flowTimeOne (interpolatingVectorField (familyMap f μ) m) x₀ - x₀‖ +
            ‖familyMap f μ x₀ - x₀‖ := norm_sub_le _ _
      _ ≤ 2 * ε * ‖μ‖ + ε * ‖μ‖ := add_le_add hPhi_sub hfam_sub
      _ = 3 * ε * ‖μ‖ := by ring
  exact ⟨hsol.2.1, hPhi_sub, htot⟩

/-- **Complex differentiability of `\mu \mapsto \Phi^1_{X_{m,\mu}}(x_0)` on
`\mathrm{ball}\ 0\ (\mu_m / 4)` (`main.tex:221, 264`)**:
for `m \ge 2` and `x_0 \in D_0`, the map `\mu \mapsto \Phi^1_{X_{m,\mu}}(x_0)` is complex
differentiable on `\mathrm{ball}\ 0\ (\mu_m / 4)`. -/
theorem differentiableOn_mu_flowTimeOne_interpolatingVectorField_familyMap
    {D₀ : Set E} {f : E → E} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (thickening δ D₀))
    (hf_bound : ∀ x ∈ thickening δ D₀, ‖f x - x‖ ≤ ε)
    {m : ℕ} (hm2 : 2 ≤ m) {x₀ : E} (hx₀ : x₀ ∈ D₀) :
    DifferentiableOn ℂ
      (fun μ : ℂ ↦ flowTimeOne (interpolatingVectorField (familyMap f μ) m) x₀)
      (ball 0 (muRadius δ ε m / 4)) := by
  intro μ₀ hμ₀
  have hμm_pos : 0 < muRadius δ ε m := muRadius_pos hδ hε m
  have hμ₀_lt : ‖μ₀‖ < muRadius δ ε m / 4 := mem_ball_zero_iff.mp hμ₀
  let R_μ : ℝ := (‖μ₀‖ + muRadius δ ε m / 4) / 2
  have hR_μ_pos : 0 < R_μ := by
    have : 0 ≤ ‖μ₀‖ := norm_nonneg μ₀
    dsimp [R_μ]
    linarith
  have hμ₀_in_R : μ₀ ∈ ball (0 : ℂ) R_μ := by
    rw [mem_ball_zero_iff]
    dsimp [R_μ]
    linarith
  have hR_lt_div4 : R_μ < muRadius δ ε m / 4 := by
    dsimp [R_μ]
    linarith
  have hR_le_m : R_μ ≤ muRadius δ ε m := by linarith
  have hm1_ge : (1 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  have h2ε_div4 : 2 * ε * (muRadius δ ε m / 4) ≤ δ / 3 := by
    have heq : 2 * ε * (muRadius δ ε m / 4) = δ / (3 * ((m : ℝ) - 1)) := by
      rw [muRadius_of_two_le δ ε hm2]
      field_simp [hε.ne', hm1_pos.ne']
      ring
    rw [heq]
    exact div_le_div_of_nonneg_left hδ.le (by positivity) (by nlinarith)
  let M : ℝ := 2 * ε * R_μ
  have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
  have hMt_lt : M * 1 < δ / 3 := by
    have hlt1 : 2 * ε * R_μ < 2 * ε * (muRadius δ ε m / 4) :=
      mul_lt_mul_of_pos_left hR_lt_div4 (by positivity)
    dsimp [M]
    linarith
  have hball_sub : ball x₀ (δ / 3) ⊆ thickening (δ / 3) D₀ :=
    Metric.ball_subset_thickening hx₀ (δ / 3)
  have hV_diff : ∀ μ ∈ ball (0 : ℂ) R_μ,
      DifferentiableOn ℂ (interpolatingVectorField (familyMap f μ) m) (thickening (δ / 3) D₀) :=
    fun μ hμ ↦ differentiableOn_interpolatingVectorField_familyMap hδ hε hf hf_bound
      ((mem_ball_zero_iff.mp hμ).le.trans hR_le_m)
  have hV_uncurry : DifferentiableOn ℂ
      (fun p : ℂ × E ↦ interpolatingVectorField (familyMap f p.1) m p.2)
      (ball 0 R_μ ×ˢ thickening (δ / 3) D₀) :=
    (differentiableOn_uncurry_interpolatingVectorField_familyMap hδ hε hf hf_bound m).mono
      (prod_mono (ball_subset_ball hR_le_m) Subset.rfl)
  have hbound : ∀ μ ∈ ball (0 : ℂ) R_μ, ∀ y ∈ ball x₀ (δ / 3),
      ‖interpolatingVectorField (familyMap f μ) m y‖ ≤ M := fun μ hμ y hy ↦ by
    have hμ_le_R : ‖μ‖ ≤ R_μ := (mem_ball_zero_iff.mp hμ).le
    have hμ_le_div4 : ‖μ‖ ≤ muRadius δ ε m / 4 := hμ_le_R.trans hR_lt_div4.le
    calc ‖interpolatingVectorField (familyMap f μ) m y‖
        ≤ 2 * ε * ‖μ‖ := norm_interpolatingVectorField_familyMap_le_two_mul hδ hε hf hf_bound
            hμ_le_div4 (hball_sub hy)
      _ ≤ 2 * ε * R_μ := mul_le_mul_of_nonneg_left hμ_le_R (by positivity)
  have hdiff_sub : DifferentiableOn ℂ
      (fun μ : ℂ ↦ flowTimeOne (interpolatingVectorField (familyMap f μ) m) x₀)
      (ball 0 R_μ) := by
    simp_rw [flowTimeOne_def]
    exact differentiableOn_mu_autonomousFlow hM_nonneg zero_le_one hMt_lt hball_sub
      hV_diff hV_uncurry hbound
  exact (hdiff_sub.differentiableAt (isOpen_ball.mem_nhds hμ₀_in_R)).differentiableWithinAt

/-! ### 2. Theorem 1 and Optimal Exponential Bound -/

/-- **Pointwise Maximum Modulus Principle estimate of Theorem 1 (`main.tex:264-273`)**:
if `f` is complex differentiable on `D_\delta`, `\|f(x) - x\| \le \varepsilon` on `D_\delta`,
`2 \le m \le M_\varepsilon + 1`, and `x_0 \in D_0`, then
`\|\Phi^1_{X_m}(x_0) - f(x_0)\| \le 3 \varepsilon (4 / \mu_m)^m =
3 \varepsilon (6(m-1)\varepsilon/\delta)^m`. -/
theorem norm_flowTimeOne_interpolatingVectorField_sub_le
    {D₀ : Set E} {f : E → E} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (thickening δ D₀))
    (hf_bound : ∀ x ∈ thickening δ D₀, ‖f x - x‖ ≤ ε)
    {m : ℕ} (hm2 : 2 ≤ m) (hmM : (m : ℝ) ≤ optimalOrderBound δ ε + 1)
    {x₀ : E} (hx₀ : x₀ ∈ D₀) :
    ‖flowTimeOne (interpolatingVectorField f m) x₀ - f x₀‖ ≤
      3 * ε * (4 / muRadius δ ε m) ^ m ∧
    3 * ε * (4 / muRadius δ ε m) ^ m =
      3 * ε * (6 * ((m : ℝ) - 1) * ε / δ) ^ m := by
  let r : ℝ := muRadius δ ε m / 4
  have hexp_le_r : Real.exp 1 ≤ r := (exp_one_le_muRadius_div_four hδ hε hm2 hmM).1
  have h1_lt_exp : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have h1_lt_r : 1 < r := h1_lt_exp.trans_le hexp_le_r
  have hr_pos : 0 < r := zero_lt_one.trans h1_lt_r
  let g : ℂ → E := fun μ ↦
    flowTimeOne (interpolatingVectorField (familyMap f μ) m) x₀ - familyMap f μ x₀
  have hg0 : g 0 = 0 := by
    dsimp [g]
    have hX0 : interpolatingVectorField (familyMap f 0) m = fun _ : E ↦ (0 : E) := by
      ext y
      rw [familyMap_zero, interpolatingVectorField_id]
    rw [hX0, flowTimeOne_zero_vectorField, familyMap_zero, id_eq, sub_self]
  have hfam_diff : DifferentiableOn ℂ (fun μ : ℂ ↦ familyMap f μ x₀) (ball 0 r) := by
    have hfun : (fun μ : ℂ ↦ familyMap f μ x₀) =
        fun μ : ℂ ↦ (1 - μ) • x₀ + μ • f x₀ := by
      ext μ
      exact familyMap_apply f μ x₀
    rw [hfun]
    exact (((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).smul
      (differentiableOn_const x₀)).add
      (differentiableOn_id.smul (differentiableOn_const (f x₀)))
  have hg_diff : DifferentiableOn ℂ g (ball 0 r) :=
    (differentiableOn_mu_flowTimeOne_interpolatingVectorField_familyMap hδ hε hf hf_bound
      hm2 hx₀).sub hfam_diff
  have hg_maps : MapsTo g (ball 0 r) (closedBall (g 0) (3 * ε * r)) := fun μ hμ ↦ by
    rw [hg0, mem_closedBall_zero_iff]
    have hμ_le : ‖μ‖ ≤ r := (mem_ball_zero_iff.mp hμ).le
    calc ‖g μ‖ ≤ 3 * ε * ‖μ‖ :=
          (flow_interpolatingVectorField_familyMap_mem_and_norm_sub_le hδ hε hf hf_bound
            hm2 hμ hx₀).2.2
      _ ≤ 3 * ε * r := mul_le_mul_of_nonneg_left hμ_le (by positivity)
  have hx₀_thick : x₀ ∈ thickening δ D₀ := self_subset_thickening hδ D₀ hx₀
  have hg_o_pow : g =o[𝓝 (0 : ℂ)] (fun μ : ℂ ↦ μ ^ m) :=
    isLittleO_flowTimeOne_interpolatingVectorField_sub_familyMap isOpen_thickening hf
      (by omega : 1 ≤ m) hx₀_thick
  have hg_o : (fun μ : ℂ ↦ g μ - g 0) =o[𝓝 (0 : ℂ)] (fun μ : ℂ ↦ ‖μ - 0‖ ^ m) := by
    simpa only [hg0, sub_zero] using
      hg_o_pow.trans_isBigO (Asymptotics.isBigO_of_le (𝓝 (0 : ℂ)) fun μ ↦ by
        rw [norm_pow, Real.norm_of_nonneg (pow_nonneg (norm_nonneg μ) m)])
  have h1_mem : (1 : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_one]
    exact h1_lt_r
  have hsch := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO
    hg_diff hg_maps hg_o h1_mem
  rw [dist_eq_norm, hg0, sub_zero, dist_zero_right, norm_one] at hsch
  have hg1 : g 1 = flowTimeOne (interpolatingVectorField f m) x₀ - f x₀ := by
    dsimp [g]
    rw [familyMap_one]
  rw [hg1] at hsch
  have hsch_simp : (3 * ε * r) * (1 / r) ^ (m + 1) = 3 * ε * (4 / muRadius δ ε m) ^ m := by
    have h1 : (3 * ε * r) * (1 / r) ^ (m + 1) = 3 * ε * (1 / r) ^ m := by
      rw [pow_succ']
      have hr1 : r * (1 / r) = 1 := mul_one_div_cancel hr_pos.ne'
      calc (3 * ε * r) * ((1 / r) * (1 / r) ^ m)
          = 3 * ε * (r * (1 / r)) * (1 / r) ^ m := by ring
        _ = 3 * ε * 1 * (1 / r) ^ m := by rw [hr1]
        _ = 3 * ε * (1 / r) ^ m := by ring
    have h2 : 1 / r = 4 / muRadius δ ε m := by
      dsimp [r]
      ring
    rw [h1, h2]
  have hm1_pos : 0 < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  have hratio_eq : 4 / muRadius δ ε m = 6 * ((m : ℝ) - 1) * ε / δ := by
    rw [muRadius_of_two_le δ ε hm2]
    field_simp [hδ.ne', hε.ne', hm1_pos.ne']
    ring
  refine ⟨hsch.trans_eq hsch_simp, ?_⟩
  rw [hratio_eq]

/-- **Theorem 1 (`\label{Thm:alaNeishtadt}`, `main.tex:124-134`)**:
if `f` is complex differentiable (analytic) on `D_\delta = \mathrm{thickening}\ \delta\ D_0`,
`\|f(x) - x\| \le \varepsilon` on `D_\delta`, and `2 \le m \le M_\varepsilon + 1` where
`M_\varepsilon = \frac{\delta}{6 e \varepsilon}` (which automatically entails the standing condition
`\varepsilon / \delta \le 1 / (6 e)`), then:
1. the interpolating vector field `X_m` is complex differentiable on `D_{\delta/3}`,
2. `\|X_m\|_{D_{\delta/3}} \le 2 \varepsilon`,
3. for every `x_0 \in D_0`, the autonomous flow `s \mapsto \Phi^s_{X_m}(x_0)` is a forward ODE
   solution on `[0, 1]` remaining inside `D_{\delta/3}` with
   `\|\Phi^1_{X_m}(x_0) - f(x_0)\| \le 3 \varepsilon (6 (m - 1) \varepsilon / \delta)^m`, and
4. the supremum norm on `D_0` satisfies
   `\|\Phi^1_{X_m} - f\|_{D_0} \le 3 \varepsilon (6 (m - 1) \varepsilon / \delta)^m`. -/
theorem neishtadt_discrete_averaging_approx
    {D₀ : Set E} {f : E → E} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (thickening δ D₀))
    (hf_bound : ∀ x ∈ thickening δ D₀, ‖f x - x‖ ≤ ε)
    {m : ℕ} (hm2 : 2 ≤ m) (hmM : (m : ℝ) ≤ optimalOrderBound δ ε + 1) :
    DifferentiableOn ℂ (interpolatingVectorField f m) (thickening (δ / 3) D₀) ∧
    supNormOn (thickening (δ / 3) D₀) (interpolatingVectorField f m) ≤ 2 * ε ∧
    (∀ x₀ ∈ D₀,
      ODE.IsLocalForwardODESol (interpolatingVectorField f m) (thickening (δ / 3) D₀) x₀ 1
        (fun s ↦ autonomousFlow (interpolatingVectorField f m) s x₀) ∧
      ‖flowTimeOne (interpolatingVectorField f m) x₀ - f x₀‖ ≤
        3 * ε * (6 * ((m : ℝ) - 1) * ε / δ) ^ m) ∧
    supNormOn D₀ (fun x ↦ flowTimeOne (interpolatingVectorField f m) x - f x) ≤
      3 * ε * (6 * ((m : ℝ) - 1) * ε / δ) ^ m := by
  have hexp_le : Real.exp 1 ≤ muRadius δ ε m / 4 ∧ 4 ≤ muRadius δ ε m :=
    exp_one_le_muRadius_div_four hδ hε hm2 hmM
  have h1_lt_exp : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have h1_mem_div4 : (1 : ℂ) ∈ ball (0 : ℂ) (muRadius δ ε m / 4) := by
    rw [mem_ball_zero_iff, norm_one]
    exact h1_lt_exp.trans_le hexp_le.1
  have h1_le_m : ‖(1 : ℂ)‖ ≤ muRadius δ ε m := by
    rw [norm_one]
    linarith [hexp_le.2]
  have hX_diff : DifferentiableOn ℂ (interpolatingVectorField f m) (thickening (δ / 3) D₀) := by
    simpa only [familyMap_one] using
      differentiableOn_interpolatingVectorField_familyMap hδ hε hf hf_bound h1_le_m
  have hX_sup : supNormOn (thickening (δ / 3) D₀) (interpolatingVectorField f m) ≤ 2 * ε :=
    supNormOn_le_of_forall_le (by positivity) fun x hx ↦
      norm_interpolatingVectorField_le_two_mul_eps hδ hε hf hf_bound hm2 hmM hx
  have hpt : ∀ x₀ ∈ D₀,
      ODE.IsLocalForwardODESol (interpolatingVectorField f m) (thickening (δ / 3) D₀) x₀ 1
        (fun s ↦ autonomousFlow (interpolatingVectorField f m) s x₀) ∧
      ‖flowTimeOne (interpolatingVectorField f m) x₀ - f x₀‖ ≤
        3 * ε * (6 * ((m : ℝ) - 1) * ε / δ) ^ m := by
    intro x₀ hx₀
    have hsol1 := (flow_interpolatingVectorField_familyMap_mem_and_norm_sub_le hδ hε hf hf_bound
      hm2 h1_mem_div4 hx₀).1
    rw [familyMap_one] at hsol1
    have hbd := norm_flowTimeOne_interpolatingVectorField_sub_le hδ hε hf hf_bound hm2 hmM hx₀
    exact ⟨hsol1, hbd.1.trans_eq hbd.2⟩
  have hm1_nonneg : 0 ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  have hsup_D₀ :
      supNormOn D₀ (fun x ↦ flowTimeOne (interpolatingVectorField f m) x - f x) ≤
        3 * ε * (6 * ((m : ℝ) - 1) * ε / δ) ^ m :=
    supNormOn_le_of_forall_le (by positivity) fun x₀ hx₀ ↦ (hpt x₀ hx₀).2
  exact ⟨hX_diff, hX_sup, hpt, hsup_D₀⟩

/-- **Theorem 1 Optimal-Order Exponential Approximation (`main.tex:135-140, 274-293`)**:
under the hypotheses of Theorem 1 (`\varepsilon / \delta \le 1 / (6 e)`), choosing the optimal
order `m = \lfloor M_\varepsilon \rfloor + 1` (`optimalOrder δ ε`) yields an interpolating vector
field `X_m` analytic on `D_{\delta/3}` with `\|X_m\|_{D_{\delta/3}} \le 2 \varepsilon` and
exponentially small time-one flow error
`\|\Phi^1_{X_m} - f\|_{D_0} \le 3 \varepsilon \exp(-\delta / (6 e \varepsilon))`. -/
theorem neishtadt_discrete_averaging_exponential_approx
    {D₀ : Set E} {f : E → E} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (thickening δ D₀))
    (hf_bound : ∀ x ∈ thickening δ D₀, ‖f x - x‖ ≤ ε)
    (hratio : ε / δ ≤ 1 / (6 * Real.exp 1)) :
    let m := optimalOrder δ ε
    DifferentiableOn ℂ (interpolatingVectorField f m) (thickening (δ / 3) D₀) ∧
    supNormOn (thickening (δ / 3) D₀) (interpolatingVectorField f m) ≤ 2 * ε ∧
    (∀ x₀ ∈ D₀,
      ODE.IsLocalForwardODESol (interpolatingVectorField f m) (thickening (δ / 3) D₀) x₀ 1
        (fun s ↦ autonomousFlow (interpolatingVectorField f m) s x₀) ∧
      ‖flowTimeOne (interpolatingVectorField f m) x₀ - f x₀‖ ≤
        3 * ε * Real.exp (-δ / (6 * Real.exp 1 * ε))) ∧
    supNormOn D₀ (fun x ↦ flowTimeOne (interpolatingVectorField f m) x - f x) ≤
      3 * ε * Real.exp (-δ / (6 * Real.exp 1 * ε)) := by
  intro m
  obtain ⟨hm2, hM_le_m, hm_le_M1⟩ := optimalOrder_spec hδ hε hratio
  obtain ⟨hX_diff, hX_sup, hpt_m, _⟩ :=
    neishtadt_discrete_averaging_approx hδ hε hf hf_bound hm2 hm_le_M1
  have hexp_le : Real.exp 1 ≤ muRadius δ ε m / 4 :=
    (exp_one_le_muRadius_div_four hδ hε hm2 hm_le_M1).1
  have hm1_pos : 0 < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  have hbase_le : 6 * ((m : ℝ) - 1) * ε / δ ≤ Real.exp (-1) := by
    have h1 : 6 * ((m : ℝ) - 1) * ε / δ = 1 / (muRadius δ ε m / 4) := by
      rw [muRadius_of_two_le δ ε hm2]
      field_simp [hδ.ne', hε.ne', hm1_pos.ne']
      ring
    rw [h1, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos 1) hexp_le
  have hpow_le : (6 * ((m : ℝ) - 1) * ε / δ) ^ m ≤ Real.exp (-δ / (6 * Real.exp 1 * ε)) := by
    calc (6 * ((m : ℝ) - 1) * ε / δ) ^ m
        ≤ (Real.exp (-1)) ^ m := pow_le_pow_left₀ (by positivity) hbase_le m
      _ = Real.exp (-(m : ℝ)) := by
          have hexp_pow : (Real.exp (-1)) ^ m = Real.exp ((m : ℝ) * (-1)) :=
            (Real.exp_nat_mul (-1) m).symm
          rw [hexp_pow]
          congr 1
          ring
      _ ≤ Real.exp (-optimalOrderBound δ ε) := by
          exact Real.exp_le_exp.mpr (neg_le_neg hM_le_m)
      _ = Real.exp (-δ / (6 * Real.exp 1 * ε)) := by
          rw [optimalOrderBound_def, neg_div]
  have hpt : ∀ x₀ ∈ D₀,
      ODE.IsLocalForwardODESol (interpolatingVectorField f m) (thickening (δ / 3) D₀) x₀ 1
        (fun s ↦ autonomousFlow (interpolatingVectorField f m) s x₀) ∧
      ‖flowTimeOne (interpolatingVectorField f m) x₀ - f x₀‖ ≤
        3 * ε * Real.exp (-δ / (6 * Real.exp 1 * ε)) := by
    intro x₀ hx₀
    obtain ⟨hsol, hbd⟩ := hpt_m x₀ hx₀
    refine ⟨hsol, hbd.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))⟩
  have hsup :
      supNormOn D₀ (fun x ↦ flowTimeOne (interpolatingVectorField f m) x - f x) ≤
        3 * ε * Real.exp (-δ / (6 * Real.exp 1 * ε)) :=
    supNormOn_le_of_forall_le (by positivity) fun x₀ hx₀ ↦ (hpt x₀ hx₀).2
  exact ⟨hX_diff, hX_sup, hpt, hsup⟩

/-! ### 3. Remark 2: First-Order Interpolating Vector Field (`m = 1`, `main.tex:298-323`) -/

/-- **Pointwise first-order (`m = 1`) approximation bound (Remark 2, `main.tex:298-323`)**:
for `m = 1`, `X_1(x) = f(x) - x`, and if `f` is complex differentiable on `D_\delta` with
`\|f(x) - x\| \le \varepsilon < \delta` on `D_\delta`, then for every `x_0 \in D_0`, the flow
`s \mapsto \Phi^s_{X_1}(x_0)` stays in `D_\delta` on `[0, 1]` and satisfies
`\|\Phi^1_{X_1}(x_0) - f(x_0)\| \le 2 \varepsilon^2 / \delta`. -/
theorem first_order_interpolating_approx_pointwise
    {D₀ : Set E} {f : E → E} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (thickening δ D₀))
    (hf_bound : ∀ x ∈ thickening δ D₀, ‖f x - x‖ ≤ ε)
    (hεδ : ε < δ) {x₀ : E} (hx₀ : x₀ ∈ D₀) :
    ODE.IsLocalForwardODESol (interpolatingVectorField f 1) (thickening δ D₀) x₀ 1
      (fun s ↦ autonomousFlow (interpolatingVectorField f 1) s x₀) ∧
    ‖flowTimeOne (interpolatingVectorField f 1) x₀ - f x₀‖ ≤ 2 * ε ^ 2 / δ := by
  let μ₀ : ℝ := δ / ε
  have h1_lt_μ₀ : 1 < μ₀ := (one_lt_div hε).mpr hεδ
  have hμ₀_pos : 0 < μ₀ := zero_lt_one.trans h1_lt_μ₀
  have hball_sub : ball x₀ δ ⊆ thickening δ D₀ := Metric.ball_subset_thickening hx₀ δ
  have hX1_eq : ∀ (μ : ℂ) (x : E),
      interpolatingVectorField (familyMap f μ) 1 x = μ • (f x - x) := by
    intro μ x
    rw [interpolatingVectorField_one, familyMap_sub_self]
  have hX1_bound : ∀ μ : ℂ, ∀ x ∈ thickening δ D₀,
      ‖interpolatingVectorField (familyMap f μ) 1 x‖ ≤ ε * ‖μ‖ := by
    intro μ x hx
    rw [hX1_eq, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hf_bound x hx) (norm_nonneg μ)
  have hflow_μ : ∀ μ ∈ ball (0 : ℂ) μ₀,
      ODE.IsLocalForwardODESol (interpolatingVectorField (familyMap f μ) 1) (thickening δ D₀) x₀ 1
        (fun s ↦ autonomousFlow (interpolatingVectorField (familyMap f μ) 1) s x₀) ∧
      ‖flowTimeOne (interpolatingVectorField (familyMap f μ) 1) x₀ - familyMap f μ x₀‖ ≤
        2 * ε * ‖μ‖ := by
    intro μ hμ
    have hμ_lt : ‖μ‖ < δ / ε := mem_ball_zero_iff.mp hμ
    have hMt_lt : (ε * ‖μ‖) * 1 < δ := by
      have : ‖μ‖ * ε < δ := (lt_div_iff₀ hε).mp hμ_lt
      linarith
    have hX_diff : DifferentiableOn ℂ (interpolatingVectorField (familyMap f μ) 1)
        (thickening δ D₀) := by
      have hfun : interpolatingVectorField (familyMap f μ) 1 = fun x ↦ μ • (f x - x) := by
        ext x
        exact hX1_eq μ x
      rw [hfun]
      exact (hf.sub differentiableOn_id).const_smul μ
    have hsol := autonomousFlow_isLocalForwardODESol hX_diff (by positivity) zero_le_one
      hball_sub (fun y hy ↦ hX1_bound μ y (hball_sub hy)) hMt_lt
    have hPhi_sub : ‖flowTimeOne (interpolatingVectorField (familyMap f μ) 1) x₀ - x₀‖ ≤
        ε * ‖μ‖ := by
      rw [flowTimeOne_def]
      simpa only [mul_one] using hsol.2.2 1 ⟨zero_le_one, le_rfl⟩
    have hfam_sub : ‖familyMap f μ x₀ - x₀‖ ≤ ε * ‖μ‖ := by
      rw [familyMap_sub_self, norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (hf_bound x₀ (self_subset_thickening hδ D₀ hx₀)) (norm_nonneg μ)
    have htot :
        ‖flowTimeOne (interpolatingVectorField (familyMap f μ) 1) x₀ - familyMap f μ x₀‖ ≤
          2 * ε * ‖μ‖ := by
      calc ‖flowTimeOne (interpolatingVectorField (familyMap f μ) 1) x₀ - familyMap f μ x₀‖
          = ‖(flowTimeOne (interpolatingVectorField (familyMap f μ) 1) x₀ - x₀) -
              (familyMap f μ x₀ - x₀)‖ := by abel_nf
        _ ≤ ‖flowTimeOne (interpolatingVectorField (familyMap f μ) 1) x₀ - x₀‖ +
              ‖familyMap f μ x₀ - x₀‖ := norm_sub_le _ _
        _ ≤ ε * ‖μ‖ + ε * ‖μ‖ := add_le_add hPhi_sub hfam_sub
        _ = 2 * ε * ‖μ‖ := by ring
    exact ⟨hsol.2.1, htot⟩
  have hPhi_diff : DifferentiableOn ℂ
      (fun μ : ℂ ↦ flowTimeOne (interpolatingVectorField (familyMap f μ) 1) x₀)
      (ball 0 μ₀) := by
    intro μ₁ hμ₁
    have hμ₁_lt : ‖μ₁‖ < μ₀ := mem_ball_zero_iff.mp hμ₁
    let R_μ : ℝ := (‖μ₁‖ + μ₀) / 2
    have hμ₁_in_R : μ₁ ∈ ball (0 : ℂ) R_μ := by
      rw [mem_ball_zero_iff]
      dsimp [R_μ]
      linarith
    have hR_lt : R_μ < δ / ε := by
      dsimp [R_μ, μ₀]
      linarith
    let M : ℝ := ε * R_μ
    have hM_nonneg : 0 ≤ M := by
      have : 0 ≤ ‖μ₁‖ := norm_nonneg μ₁
      dsimp [M, R_μ]
      positivity
    have hMt_lt : M * 1 < δ := by
      have : R_μ * ε < δ := (lt_div_iff₀ hε).mp hR_lt
      dsimp [M]
      linarith
    have hV_diff : ∀ μ ∈ ball (0 : ℂ) R_μ,
        DifferentiableOn ℂ (interpolatingVectorField (familyMap f μ) 1) (thickening δ D₀) := by
      intro μ _
      have hfun : interpolatingVectorField (familyMap f μ) 1 = fun x ↦ μ • (f x - x) := by
        ext x
        exact hX1_eq μ x
      rw [hfun]
      exact (hf.sub differentiableOn_id).const_smul μ
    have hV_uncurry : DifferentiableOn ℂ
        (fun p : ℂ × E ↦ interpolatingVectorField (familyMap f p.1) 1 p.2)
        (ball 0 R_μ ×ˢ thickening δ D₀) := by
      have hfun : (fun p : ℂ × E ↦ interpolatingVectorField (familyMap f p.1) 1 p.2) =
          fun p : ℂ × E ↦ p.1 • (f p.2 - p.2) := by
        ext p
        exact hX1_eq p.1 p.2
      rw [hfun]
      exact differentiableOn_fst.smul
        ((hf.sub differentiableOn_id).comp differentiableOn_snd (fun _ hp ↦ hp.2))
    have hbound : ∀ μ ∈ ball (0 : ℂ) R_μ, ∀ y ∈ ball x₀ δ,
        ‖interpolatingVectorField (familyMap f μ) 1 y‖ ≤ M := fun μ hμ y hy ↦ by
      have hμ_le : ‖μ‖ ≤ R_μ := (mem_ball_zero_iff.mp hμ).le
      calc ‖interpolatingVectorField (familyMap f μ) 1 y‖
          ≤ ε * ‖μ‖ := hX1_bound μ y (hball_sub hy)
        _ ≤ ε * R_μ := mul_le_mul_of_nonneg_left hμ_le hε.le
    have hdiff_sub : DifferentiableOn ℂ
        (fun μ : ℂ ↦ flowTimeOne (interpolatingVectorField (familyMap f μ) 1) x₀)
        (ball 0 R_μ) := by
      simp_rw [flowTimeOne_def]
      exact differentiableOn_mu_autonomousFlow hM_nonneg zero_le_one hMt_lt hball_sub
        hV_diff hV_uncurry hbound
    exact (hdiff_sub.differentiableAt (isOpen_ball.mem_nhds hμ₁_in_R)).differentiableWithinAt
  let g : ℂ → E := fun μ ↦
    flowTimeOne (interpolatingVectorField (familyMap f μ) 1) x₀ - familyMap f μ x₀
  have hg0 : g 0 = 0 := by
    dsimp [g]
    have hX0 : interpolatingVectorField (familyMap f 0) 1 = fun _ : E ↦ (0 : E) := by
      ext y
      rw [familyMap_zero, interpolatingVectorField_id]
    rw [hX0, flowTimeOne_zero_vectorField, familyMap_zero, id_eq, sub_self]
  have hfam_diff : DifferentiableOn ℂ (fun μ : ℂ ↦ familyMap f μ x₀) (ball 0 μ₀) := by
    have hfun : (fun μ : ℂ ↦ familyMap f μ x₀) =
        fun μ : ℂ ↦ (1 - μ) • x₀ + μ • f x₀ := by
      ext μ
      exact familyMap_apply f μ x₀
    rw [hfun]
    exact (((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).smul
      (differentiableOn_const x₀)).add
      (differentiableOn_id.smul (differentiableOn_const (f x₀)))
  have hg_diff : DifferentiableOn ℂ g (ball 0 μ₀) := hPhi_diff.sub hfam_diff
  have hg_maps : MapsTo g (ball 0 μ₀) (closedBall (g 0) (2 * ε * μ₀)) := fun μ hμ ↦ by
    rw [hg0, mem_closedBall_zero_iff]
    have hμ_le : ‖μ‖ ≤ μ₀ := (mem_ball_zero_iff.mp hμ).le
    calc ‖g μ‖ ≤ 2 * ε * ‖μ‖ := (hflow_μ μ hμ).2
      _ ≤ 2 * ε * μ₀ := mul_le_mul_of_nonneg_left hμ_le (by positivity)
  have hg_o_pow : g =o[𝓝 (0 : ℂ)] (fun μ : ℂ ↦ μ ^ 1) :=
    isLittleO_flowTimeOne_interpolatingVectorField_sub_familyMap isOpen_thickening hf
      le_rfl (self_subset_thickening hδ D₀ hx₀)
  have hg_o : (fun μ : ℂ ↦ g μ - g 0) =o[𝓝 (0 : ℂ)] (fun μ : ℂ ↦ ‖μ - 0‖ ^ 1) := by
    simpa only [hg0, sub_zero] using
      hg_o_pow.trans_isBigO (Asymptotics.isBigO_of_le (𝓝 (0 : ℂ)) fun μ ↦ by
        rw [pow_one, pow_one, Real.norm_of_nonneg (norm_nonneg μ)])
  have h1_mem : (1 : ℂ) ∈ ball (0 : ℂ) μ₀ := by
    rw [mem_ball_zero_iff, norm_one]
    exact h1_lt_μ₀
  have hsch := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO
    hg_diff hg_maps hg_o h1_mem
  rw [dist_eq_norm, hg0, sub_zero, dist_zero_right, norm_one] at hsch
  have hg1 : g 1 = flowTimeOne (interpolatingVectorField f 1) x₀ - f x₀ := by
    dsimp [g]
    rw [familyMap_one]
  rw [hg1] at hsch
  have hsol1 : ODE.IsLocalForwardODESol (interpolatingVectorField f 1) (thickening δ D₀) x₀ 1
      (fun s ↦ autonomousFlow (interpolatingVectorField f 1) s x₀) := by
    simpa only [familyMap_one] using (hflow_μ 1 h1_mem).1
  have halg : (2 * ε * μ₀) * (1 / μ₀) ^ (1 + 1) = 2 * ε ^ 2 / δ := by
    dsimp [μ₀]
    field_simp [hδ.ne', hε.ne']
  exact ⟨hsol1, hsch.trans_eq halg⟩

/-- **Remark 2 (`m = 1` bound, `main.tex:298-323`)**:
for `m = 1`, `X_1(x) = f(x) - x`, and if `f` is complex differentiable on `D_\delta` with
`\|f(x) - x\| \le \varepsilon < \delta` on `D_\delta`, then `X_1` is complex differentiable on
`D_\delta`, `\|X_1\|_{D_\delta} \le \varepsilon`, and
`\|\Phi^1_{X_1} - f\|_{D_0} \le 2 \varepsilon^2 / \delta`. -/
theorem first_order_interpolating_approx
    {D₀ : Set E} {f : E → E} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (thickening δ D₀))
    (hf_bound : ∀ x ∈ thickening δ D₀, ‖f x - x‖ ≤ ε)
    (hεδ : ε < δ) :
    (∀ x : E, interpolatingVectorField f 1 x = f x - x) ∧
    DifferentiableOn ℂ (interpolatingVectorField f 1) (thickening δ D₀) ∧
    supNormOn (thickening δ D₀) (interpolatingVectorField f 1) ≤ ε ∧
    (∀ x₀ ∈ D₀,
      ODE.IsLocalForwardODESol (interpolatingVectorField f 1) (thickening δ D₀) x₀ 1
        (fun s ↦ autonomousFlow (interpolatingVectorField f 1) s x₀) ∧
      ‖flowTimeOne (interpolatingVectorField f 1) x₀ - f x₀‖ ≤ 2 * ε ^ 2 / δ) ∧
    supNormOn D₀ (fun x ↦ flowTimeOne (interpolatingVectorField f 1) x - f x) ≤
      2 * ε ^ 2 / δ := by
  have hX1_eq : interpolatingVectorField f 1 = fun x ↦ f x - x := by
    ext x
    exact interpolatingVectorField_one f x
  have hX1_diff : DifferentiableOn ℂ (interpolatingVectorField f 1) (thickening δ D₀) := by
    rw [hX1_eq]
    exact hf.sub differentiableOn_id
  have hX1_sup : supNormOn (thickening δ D₀) (interpolatingVectorField f 1) ≤ ε :=
    supNormOn_le_of_forall_le hε.le fun x hx ↦ by
      rw [interpolatingVectorField_one]
      exact hf_bound x hx
  have hpt : ∀ x₀ ∈ D₀,
      ODE.IsLocalForwardODESol (interpolatingVectorField f 1) (thickening δ D₀) x₀ 1
        (fun s ↦ autonomousFlow (interpolatingVectorField f 1) s x₀) ∧
      ‖flowTimeOne (interpolatingVectorField f 1) x₀ - f x₀‖ ≤ 2 * ε ^ 2 / δ :=
    fun x₀ hx₀ ↦ first_order_interpolating_approx_pointwise hδ hε hf hf_bound hεδ hx₀
  have hsup : supNormOn D₀ (fun x ↦ flowTimeOne (interpolatingVectorField f 1) x - f x) ≤
      2 * ε ^ 2 / δ :=
    supNormOn_le_of_forall_le (by positivity) fun x₀ hx₀ ↦ (hpt x₀ hx₀).2
  exact ⟨interpolatingVectorField_one f, hX1_diff, hX1_sup, hpt, hsup⟩

end GeneralBanach

/-! ### 4. Specializations to `\mathbb{C}^n` (`Fin n → ℂ`) and Non-Vacuous Witness -/

section ComplexPi

/-- **Theorem 1 specialized to `\mathbb{C}^n` (`Fin n → ℂ` with the `L^\infty` norm,
`main.tex:96-141`)**. -/
theorem neishtadt_discrete_averaging_approx_complexPi
    {n : ℕ} {D₀ : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (thickening δ D₀))
    (hf_bound : ∀ x ∈ thickening δ D₀, ‖f x - x‖ ≤ ε)
    {m : ℕ} (hm2 : 2 ≤ m) (hmM : (m : ℝ) ≤ optimalOrderBound δ ε + 1) :
    DifferentiableOn ℂ (interpolatingVectorField f m) (thickening (δ / 3) D₀) ∧
    supNormOn (thickening (δ / 3) D₀) (interpolatingVectorField f m) ≤ 2 * ε ∧
    (∀ x₀ ∈ D₀,
      ODE.IsLocalForwardODESol (interpolatingVectorField f m) (thickening (δ / 3) D₀) x₀ 1
        (fun s ↦ autonomousFlow (interpolatingVectorField f m) s x₀) ∧
      ‖flowTimeOne (interpolatingVectorField f m) x₀ - f x₀‖ ≤
        3 * ε * (6 * ((m : ℝ) - 1) * ε / δ) ^ m) ∧
    supNormOn D₀ (fun x ↦ flowTimeOne (interpolatingVectorField f m) x - f x) ≤
      3 * ε * (6 * ((m : ℝ) - 1) * ε / δ) ^ m :=
  neishtadt_discrete_averaging_approx hδ hε hf hf_bound hm2 hmM

/-- **Optimal-order exponential bound of Theorem 1 specialized to `\mathbb{C}^n` (`Fin n → ℂ`
with the `L^\infty` norm, `main.tex:135-140`)**. -/
theorem neishtadt_discrete_averaging_exponential_approx_complexPi
    {n : ℕ} {D₀ : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (thickening δ D₀))
    (hf_bound : ∀ x ∈ thickening δ D₀, ‖f x - x‖ ≤ ε)
    (hratio : ε / δ ≤ 1 / (6 * Real.exp 1)) :
    let m := optimalOrder δ ε
    DifferentiableOn ℂ (interpolatingVectorField f m) (thickening (δ / 3) D₀) ∧
    supNormOn (thickening (δ / 3) D₀) (interpolatingVectorField f m) ≤ 2 * ε ∧
    (∀ x₀ ∈ D₀,
      ODE.IsLocalForwardODESol (interpolatingVectorField f m) (thickening (δ / 3) D₀) x₀ 1
        (fun s ↦ autonomousFlow (interpolatingVectorField f m) s x₀) ∧
      ‖flowTimeOne (interpolatingVectorField f m) x₀ - f x₀‖ ≤
        3 * ε * Real.exp (-δ / (6 * Real.exp 1 * ε))) ∧
    supNormOn D₀ (fun x ↦ flowTimeOne (interpolatingVectorField f m) x - f x) ≤
      3 * ε * Real.exp (-δ / (6 * Real.exp 1 * ε)) :=
  neishtadt_discrete_averaging_exponential_approx hδ hε hf hf_bound hratio

/-- **Remark 2 (`m = 1`) bound specialized to `\mathbb{C}^n` (`Fin n → ℂ` with the `L^\infty`
norm, `main.tex:298-323`)**. -/
theorem first_order_interpolating_approx_complexPi
    {n : ℕ} {D₀ : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (thickening δ D₀))
    (hf_bound : ∀ x ∈ thickening δ D₀, ‖f x - x‖ ≤ ε)
    (hεδ : ε < δ) :
    (∀ x : Fin n → ℂ, interpolatingVectorField f 1 x = f x - x) ∧
    DifferentiableOn ℂ (interpolatingVectorField f 1) (thickening δ D₀) ∧
    supNormOn (thickening δ D₀) (interpolatingVectorField f 1) ≤ ε ∧
    (∀ x₀ ∈ D₀,
      ODE.IsLocalForwardODESol (interpolatingVectorField f 1) (thickening δ D₀) x₀ 1
        (fun s ↦ autonomousFlow (interpolatingVectorField f 1) s x₀) ∧
      ‖flowTimeOne (interpolatingVectorField f 1) x₀ - f x₀‖ ≤ 2 * ε ^ 2 / δ) ∧
    supNormOn D₀ (fun x ↦ flowTimeOne (interpolatingVectorField f 1) x - f x) ≤
      2 * ε ^ 2 / δ :=
  first_order_interpolating_approx hδ hε hf hf_bound hεδ

/-- **Non-vacuous intended-domain witness on `\mathbb{C}^2` (`Fin 2 → ℂ`)**:
there exist a nonempty open domain `D_0 \subset \mathbb{C}^2`, positive scale parameters
`\delta, \varepsilon > 0` satisfying `\varepsilon / \delta \le 1 / (6 e)`, and a non-identity
analytic map `f : \mathbb{C}^2 \to \mathbb{C}^2` satisfying all hypotheses of Theorem 1 and
Remark 2 simultaneously. -/
theorem nonvacuous_neishtadt_approx_complexPi :
    ∃ (D₀ : Set (Fin 2 → ℂ)) (f : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (δ ε : ℝ),
      D₀.Nonempty ∧ 0 < δ ∧ 0 < ε ∧ ε / δ ≤ 1 / (6 * Real.exp 1) ∧
      (∃ x₀ ∈ D₀, f x₀ ≠ x₀) ∧
      DifferentiableOn ℂ f (thickening δ D₀) ∧
      (∀ x ∈ thickening δ D₀, ‖f x - x‖ ≤ ε) ∧
      supNormOn D₀
        (fun x ↦ flowTimeOne (interpolatingVectorField f (optimalOrder δ ε)) x - f x) ≤
        3 * ε * Real.exp (-δ / (6 * Real.exp 1 * ε)) ∧
      supNormOn D₀ (fun x ↦ flowTimeOne (interpolatingVectorField f 1) x - f x) ≤
        2 * ε ^ 2 / δ := by
  let D₀ : Set (Fin 2 → ℂ) := ball 0 1
  let v : Fin 2 → ℂ := fun _ ↦ (1 : ℂ)
  let f : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun x ↦ x + v
  let δ : ℝ := 60 * Real.exp 1
  let ε : ℝ := 1
  have hD₀_ne : D₀.Nonempty := ⟨0, mem_ball_self zero_lt_one⟩
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hε : 0 < ε := zero_lt_one
  have hratio : ε / δ ≤ 1 / (6 * Real.exp 1) := by
    dsimp [δ, ε]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Real.exp_pos 1]
  have hne_id : ∃ x₀ ∈ D₀, f x₀ ≠ x₀ := by
    refine ⟨0, mem_ball_self zero_lt_one, ?_⟩
    intro h
    have h0 : f 0 0 = (0 : Fin 2 → ℂ) 0 := congr_fun h 0
    dsimp [f, v] at h0
    norm_num at h0
  have hf_diff : DifferentiableOn ℂ f (thickening δ D₀) :=
    differentiableOn_id.add (differentiableOn_const v)
  have hv_norm : ‖v‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    simp [v]
  have hf_bound : ∀ x ∈ thickening δ D₀, ‖f x - x‖ ≤ ε := by
    intro x _
    dsimp [f, ε]
    rw [add_sub_cancel_left]
    exact hv_norm
  have hexp := (neishtadt_discrete_averaging_exponential_approx_complexPi hδ hε
    hf_diff hf_bound hratio).2.2.2
  have h1_lt_exp : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hεδ : ε < δ := by
    dsimp [δ, ε]
    linarith
  have hfirst := (first_order_interpolating_approx_complexPi hδ hε hf_diff hf_bound hεδ).2.2.2.2
  exact ⟨D₀, f, δ, ε, hD₀_ne, hδ, hε, hratio, hne_id, hf_diff, hf_bound, hexp, hfirst⟩

end ComplexPi

end Papers.arxiv_2411_03188
