module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, and Lejla
Smajlović, "Constructing heat kernels on infinite graphs", arXiv:2404.11535 (v2),
https://arxiv.org/abs/2404.11535. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11535.Laplacian
public import Papers.arxiv_2404_11535.NeumannSeries
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Parametrix Definition and Heat Operator Applied to a Convolution

This module formalizes Definition 6 (`main.tex:591–615`) and Lemma 7 (`main.tex:619–628`)
of Section 4 in `arXiv:2404.11535v2`:

- **Definition 6 (`main.tex:591–615`)**: `IsParametrix`, characterizing a parametrix $H$
  of order $k \ge 0$ for the heat operator $L_{G,x} = \Delta_{G,x} + \partial_t$.
- **Time-derivative Leibniz rule**: `hasDerivAt_graphConv_parametrix`, differentiating
  $(H * f)(x, y; t) = \int_0^t \langle H(x, \cdot; t - r), f(\cdot, y; r) \rangle_\theta \, dr$
  in $t > 0$ via Fubini's theorem and the Fundamental Theorem of Calculus.
- **Lemma 7 (`main.tex:619–628`)**: `heatOp_graphConv`, proving
  $L_{G,x}(H * f)(x, y; t) = f(x, y; t) + (L_{G,x} H * f)(x, y; t)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.11535v2`):
- Section 4 (`main.tex:571–737`): Definition 6 (`main.tex:591–615`) and Lemma 7
  (`main.tex:619–628`).
-/

public section

open scoped ENNReal NNReal Topology Filter Interval

namespace Papers.arxiv_2404_11535

/-! ### 1. Definition 6: Parametrix of Order $k$ -/

section ParametrixDef

/-- **Definition 6 (`main.tex:591–615`)**: A kernel
$H : V \to V \to \mathbb{R} \to \mathbb{R}$ is a *parametrix of order $k \ge 0$* for
$L_{G,x} = \Delta_{G,x} + \partial_t$ if $H$ is continuous on $[0, \infty)$ and smooth on
$(0, \infty)$ in $t$, integrable in each spatial variable with locally uniform right-$L^1(\theta)$
bound, satisfies $H(x, y; 0) = \theta(x)^{-1} \delta_{x=y}$, $L_{G,x} H(x, y; t)$ extends
continuously to $[0, \infty)$, $\Delta_{G,x} H(x, \cdot; t), \partial_t H(x, \cdot; t) \in
L^1(\theta)$ with locally bounded $\|\partial_t H(x, \cdot; s)\|_{1, \theta}$ and uniform
left-$L^1(\theta)$ bound on $L_{G,x} H(\cdot, y; s)$, and $|L_{G,x} H(x, y; t)| \le C(t_0) t^k$
for $t \in (0, t_0)$. -/
@[expose] def IsParametrix {V : Type*} (w : V → V → ℝ) (θ : V → ℝ) (k : ℕ)
    (H : V → V → ℝ → ℝ) : Prop :=
  (∀ x y : V, ContinuousOn (fun t ↦ H x y t) (Set.Ici 0)) ∧
  (∀ x y : V, ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ H x y t) (Set.Ioi 0)) ∧
  (∀ x : V, ∀ t : ℝ, 0 < t → InLpTheta θ 1 (fun y ↦ H x y t)) ∧
  (∀ y : V, ∀ t : ℝ, 0 < t → InLpTheta θ 1 (fun x ↦ H x y t)) ∧
  (∀ t₀ : ℝ, 0 < t₀ → ∃ M_H : ℝ, ∀ x : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀,
    lpThetaNorm θ 1 (fun y ↦ H x y s) ≤ M_H) ∧
  (∀ x y : V, H x y 0 = by classical exact if x = y then (θ x)⁻¹ else 0) ∧
  (∀ x y : V, ∃ g : ℝ → ℝ, ContinuousOn g (Set.Ici 0) ∧
    ∀ t : ℝ, 0 < t → g t = heatOp w θ H x y t) ∧
  (∀ x : V, ∀ t : ℝ, 0 < t →
    InLpTheta θ 1 (fun y ↦ graphWeightLaplacian w θ (fun z ↦ H z y t) x)) ∧
  (∀ x : V, ∀ t : ℝ, 0 < t →
    InLpTheta θ 1 (fun y ↦ deriv (fun s ↦ H x y s) t)) ∧
  (∀ (x : V) (t₀ : ℝ), 0 < t₀ → ∃ M_d : ℝ, ∀ s ∈ Set.Ioo (0 : ℝ) t₀,
    lpThetaNorm θ 1 (fun y ↦ deriv (fun u ↦ H x y u) s) ≤ M_d) ∧
  (∀ t₀ : ℝ, 0 < t₀ → ∃ M₁ : ℝ, ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀,
    InLpTheta θ 1 (fun z ↦ heatOp w θ H z y s) ∧
      lpThetaNorm θ 1 (fun z ↦ heatOp w θ H z y s) ≤ M₁) ∧
  (∀ t₀ : ℝ, 0 < t₀ → ∃ C : ℝ, ∀ x y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀,
    |heatOp w θ H x y s| ≤ C * s ^ k)

lemma isParametrix_def {V : Type*} (w : V → V → ℝ) (θ : V → ℝ) (k : ℕ)
    (H : V → V → ℝ → ℝ) :
    IsParametrix w θ k H =
      ((∀ x y : V, ContinuousOn (fun t ↦ H x y t) (Set.Ici 0)) ∧
      (∀ x y : V, ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ H x y t) (Set.Ioi 0)) ∧
      (∀ x : V, ∀ t : ℝ, 0 < t → InLpTheta θ 1 (fun y ↦ H x y t)) ∧
      (∀ y : V, ∀ t : ℝ, 0 < t → InLpTheta θ 1 (fun x ↦ H x y t)) ∧
      (∀ t₀ : ℝ, 0 < t₀ → ∃ M_H : ℝ, ∀ x : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀,
        lpThetaNorm θ 1 (fun y ↦ H x y s) ≤ M_H) ∧
      (∀ x y : V, H x y 0 = by classical exact if x = y then (θ x)⁻¹ else 0) ∧
      (∀ x y : V, ∃ g : ℝ → ℝ, ContinuousOn g (Set.Ici 0) ∧
        ∀ t : ℝ, 0 < t → g t = heatOp w θ H x y t) ∧
      (∀ x : V, ∀ t : ℝ, 0 < t →
        InLpTheta θ 1 (fun y ↦ graphWeightLaplacian w θ (fun z ↦ H z y t) x)) ∧
      (∀ x : V, ∀ t : ℝ, 0 < t →
        InLpTheta θ 1 (fun y ↦ deriv (fun s ↦ H x y s) t)) ∧
      (∀ (x : V) (t₀ : ℝ), 0 < t₀ → ∃ M_d : ℝ, ∀ s ∈ Set.Ioo (0 : ℝ) t₀,
        lpThetaNorm θ 1 (fun y ↦ deriv (fun u ↦ H x y u) s) ≤ M_d) ∧
      (∀ t₀ : ℝ, 0 < t₀ → ∃ M₁ : ℝ, ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀,
        InLpTheta θ 1 (fun z ↦ heatOp w θ H z y s) ∧
          lpThetaNorm θ 1 (fun z ↦ heatOp w θ H z y s) ≤ M₁) ∧
      (∀ t₀ : ℝ, 0 < t₀ → ∃ C : ℝ, ∀ x y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀,
        |heatOp w θ H x y s| ≤ C * s ^ k)) := by rfl

namespace IsParametrix

variable {V : Type*} {w : V → V → ℝ} {θ : V → ℝ} {k : ℕ} {H : V → V → ℝ → ℝ}

lemma continuousOn (hH : IsParametrix w θ k H) (x y : V) :
    ContinuousOn (fun t ↦ H x y t) (Set.Ici 0) := hH.1 x y

lemma contDiffOn (hH : IsParametrix w θ k H) (x y : V) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ H x y t) (Set.Ioi 0) := hH.2.1 x y

lemma differentiableAt (hH : IsParametrix w θ k H) (x y : V) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (fun s ↦ H x y s) t :=
  ((hH.contDiffOn x y).differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds ht)

lemma continuousOn_deriv (hH : IsParametrix w θ k H) (x y : V) :
    ContinuousOn (deriv (fun s ↦ H x y s)) (Set.Ioi 0) :=
  ContDiffOn.continuousOn_deriv_of_isOpen (hH.contDiffOn x y) isOpen_Ioi (by simp)

lemma inLpTheta_right (hH : IsParametrix w θ k H) (x : V) {t : ℝ} (ht : 0 < t) :
    InLpTheta θ 1 (fun y ↦ H x y t) := hH.2.2.1 x t ht

lemma inLpTheta_left (hH : IsParametrix w θ k H) (y : V) {t : ℝ} (ht : 0 < t) :
    InLpTheta θ 1 (fun x ↦ H x y t) := hH.2.2.2.1 y t ht

lemma l1_right_bdd (hH : IsParametrix w θ k H) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ M_H : ℝ, ∀ x : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, lpThetaNorm θ 1 (fun y ↦ H x y s) ≤ M_H :=
  hH.2.2.2.2.1 t₀ ht₀

lemma at_zero (hH : IsParametrix w θ k H) (x y : V) :
    H x y 0 = by classical exact if x = y then (θ x)⁻¹ else 0 :=
  hH.2.2.2.2.2.1 x y

lemma heatOp_continuousExtension (hH : IsParametrix w θ k H) (x y : V) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Set.Ici 0) ∧ ∀ t : ℝ, 0 < t → g t = heatOp w θ H x y t :=
  hH.2.2.2.2.2.2.1 x y

lemma continuousOn_heatOp (hH : IsParametrix w θ k H) (x y : V) :
    ContinuousOn (fun t ↦ heatOp w θ H x y t) (Set.Ioi 0) := by
  obtain ⟨g, hg_cont, hg_eq⟩ := hH.heatOp_continuousExtension x y
  exact (hg_cont.mono Set.Ioi_subset_Ici_self).congr fun t ht ↦ (hg_eq t ht).symm

lemma laplacian_inLpTheta (hH : IsParametrix w θ k H) (x : V) {t : ℝ} (ht : 0 < t) :
    InLpTheta θ 1 (fun y ↦ graphWeightLaplacian w θ (fun z ↦ H z y t) x) :=
  hH.2.2.2.2.2.2.2.1 x t ht

lemma deriv_inLpTheta (hH : IsParametrix w θ k H) (x : V) {t : ℝ} (ht : 0 < t) :
    InLpTheta θ 1 (fun y ↦ deriv (fun s ↦ H x y s) t) :=
  hH.2.2.2.2.2.2.2.2.1 x t ht

lemma deriv_l1_bdd (hH : IsParametrix w θ k H) (x : V) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ M_d : ℝ, ∀ s ∈ Set.Ioo (0 : ℝ) t₀,
      lpThetaNorm θ 1 (fun y ↦ deriv (fun u ↦ H x y u) s) ≤ M_d :=
  hH.2.2.2.2.2.2.2.2.2.1 x t₀ ht₀

lemma heatOp_l1_left_bdd (hH : IsParametrix w θ k H) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ M₁ : ℝ, ∀ y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀,
      InLpTheta θ 1 (fun z ↦ heatOp w θ H z y s) ∧
        lpThetaNorm θ 1 (fun z ↦ heatOp w θ H z y s) ≤ M₁ :=
  hH.2.2.2.2.2.2.2.2.2.2.1 t₀ ht₀

lemma heatOp_bound (hH : IsParametrix w θ k H) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ C : ℝ, ∀ x y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀, |heatOp w θ H x y s| ≤ C * s ^ k :=
  hH.2.2.2.2.2.2.2.2.2.2.2 t₀ ht₀

/-- Remark after Definition 6 (`main.tex:616`): $L_{G,x} H(x, \cdot; t) \in L^1(\theta)$ for all
$x \in V$ and $t > 0$. -/
lemma heatOp_inLpTheta_right (hH : IsParametrix w θ k H) (x : V) {t : ℝ} (ht : 0 < t) :
    InLpTheta θ 1 (fun y ↦ heatOp w θ H x y t) := by
  have hfun : (fun y ↦ heatOp w θ H x y t) =
      (fun y ↦ graphWeightLaplacian w θ (fun z ↦ H z y t) x) +
        (fun y ↦ deriv (fun s ↦ H x y s) t) :=
    funext fun y ↦ heatOp_def w θ H x y t
  rw [hfun]
  exact inLpTheta_add (hH.laplacian_inLpTheta x ht) (hH.deriv_inLpTheta x ht)

/-- Under `(G2)`, a parametrix $H$ is uniformly bounded on $V \times V \times [0, T]$ for every
$T > 0$, deduced directly from `l1_right_bdd`, `at_zero`, and $\inf \theta > \eta > 0$. -/
lemma pt_bdd [Countable V] {η : ℝ} [hη : HasVertexWeightLowerBound θ η]
    (hH : IsParametrix w θ k H) {T : ℝ} (hT : 0 < T) :
    ∃ B_H : ℝ, ∀ x y : V, ∀ t ∈ Set.Icc (0 : ℝ) T, |H x y t| ≤ B_H := by
  have hθ : ∀ z, 0 < θ z := fun z ↦ hη.lower_pos.trans (hη.lt_apply z)
  have hθ_nn : ∀ z, 0 ≤ θ z := fun z ↦ (hθ z).le
  obtain ⟨M_H, hM_H⟩ := hH.l1_right_bdd (t₀ := T + 1) (by linarith)
  refine ⟨max η⁻¹ (η⁻¹ * max M_H 0), fun x y t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [hH.at_zero x y]
    classical
    split_ifs with hxy
    · rw [abs_of_nonneg (inv_nonneg.mpr (hθ_nn x))]
      exact (inv_θ_le x).trans (le_max_left _ _)
    · rw [abs_zero]
      exact le_trans (inv_nonneg.mpr hη.lower_pos.le) (le_max_left _ _)
  · have h_summ := (inLpTheta_one_iff hθ_nn (fun z ↦ H x z t)).mp (hH.inLpTheta_right x ht0)
    have h_le_norm : |H x y t| * θ y ≤ lpThetaNorm θ 1 (fun z ↦ H x z t) := by
      rw [lpThetaNorm_one_eq_tsum hθ_nn]
      have h_pt := h_summ.le_tsum y (fun z _ ↦ mul_nonneg (norm_nonneg _) (hθ_nn z))
      simpa [Real.norm_eq_abs] using h_pt
    have h_le_MH : |H x y t| * θ y ≤ max M_H 0 :=
      h_le_norm.trans ((hM_H x t ⟨ht0, by linarith [ht.2]⟩).trans (le_max_left _ _))
    have h_div : |H x y t| ≤ (θ y)⁻¹ * max M_H 0 := by
      rw [inv_mul_eq_div, le_div_iff₀ (hθ y)]
      exact h_le_MH
    exact (h_div.trans (mul_le_mul_of_nonneg_right (inv_θ_le y) (le_max_right _ _))).trans
      (le_max_right _ _)

end IsParametrix

end ParametrixDef

/-! ### 2. Lemma 7: Heat Operator Applied to a Convolution $H * f$ -/

section HeatOpConvolution

private lemma graphWeightLaplacian_graphConv_eq {V : Type*} {w : V → V → ℝ} {θ : V → ℝ}
    {k : ℕ} [hG : IsInfiniteWeightedGraph V w θ]
    {H : V → V → ℝ → ℝ} (hH : IsParametrix w θ k H)
    {f : V → V → ℝ → ℝ}
    (hf_cont : ∀ x y : V, ContinuousOn (fun s ↦ f x y s) (Set.Ioi 0))
    (hf_bdd : ∀ t₀ : ℝ, 0 < t₀ → ∃ B_f : ℝ, ∀ x y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀,
      |f x y s| ≤ B_f)
    (x y : V) {t : ℝ} (ht : 0 < t) :
    graphWeightLaplacian w θ (fun z ↦ graphConv θ H f z y t) x =
      graphConv θ (fun u v s ↦ graphWeightLaplacian w θ (fun z ↦ H z v s) u) f x y t := by
  have hc : Countable V := hG.countable
  have hθ : ∀ z, 0 < θ z := hG.weight_pos
  have hθ_nn : ∀ z, 0 ≤ θ z := fun z ↦ (hθ z).le
  have hw := hG.graphWeight
  let t₀ : ℝ := t + 1
  have ht₀ : 0 < t₀ := by dsimp [t₀]; linarith
  obtain ⟨M_H, hM_H_spec⟩ := hH.l1_right_bdd ht₀
  obtain ⟨B_f, hB_f_spec⟩ := hf_bdd t₀ ht₀
  have hM_H : 0 ≤ M_H := (lpThetaNorm_nonneg θ 1 (fun z ↦ H x z (t / 2))).trans
    (hM_H_spec x (t / 2) ⟨by linarith, by linarith⟩)
  have hB_f : 0 ≤ B_f := (abs_nonneg (f x y (t / 2))).trans
    (hB_f_spec x y (t / 2) ⟨by linarith, by linarith⟩)
  let μI : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 t)
  have hae_ioo : MeasureTheory.volume.restrict (Set.Ioo 0 t) = μI :=
    MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc
  rw [graphWeightLaplacian_real, graphConv_def, intervalIntegral.integral_of_le ht.le]
  let ψ : V → ℝ → ℝ := fun u r ↦
    w x u * (thetaInner θ (fun z ↦ H x z (t - r)) (fun z ↦ f z y r) -
      thetaInner θ (fun z ↦ H u z (t - r)) (fun z ↦ f z y r))
  have hψ_meas : ∀ u : V, MeasureTheory.AEStronglyMeasurable (ψ u) μI := fun u ↦ by
    rw [← hae_ioo]
    dsimp only [ψ]
    simp_rw [thetaInner_def]
    refine MeasureTheory.AEStronglyMeasurable.const_mul
      ((AEMeasurable.tsum fun z ↦ ?_).aestronglyMeasurable.sub
        (AEMeasurable.tsum fun z ↦ ?_).aestronglyMeasurable) _
    · have hcH : ContinuousOn (fun r : ℝ ↦ H x z (t - r)) (Set.Ioo 0 t) :=
        ((hH.continuousOn x z).mono Set.Ioi_subset_Ici_self).comp
          (continuous_const.sub continuous_id).continuousOn
          fun r hr ↦ by dsimp [Set.Ioi]; linarith [hr.2]
      have hcf : ContinuousOn (fun r : ℝ ↦ f z y r) (Set.Ioo 0 t) :=
        (hf_cont z y).mono fun r hr ↦ hr.1
      exact (((hcH.mul hcf).mul continuousOn_const).aestronglyMeasurable
        measurableSet_Ioo).aemeasurable
    · have hcH : ContinuousOn (fun r : ℝ ↦ H u z (t - r)) (Set.Ioo 0 t) :=
        ((hH.continuousOn u z).mono Set.Ioi_subset_Ici_self).comp
          (continuous_const.sub continuous_id).continuousOn
          fun r hr ↦ by dsimp [Set.Ioi]; linarith [hr.2]
      have hcf : ContinuousOn (fun r : ℝ ↦ f z y r) (Set.Ioo 0 t) :=
        (hf_cont z y).mono fun r hr ↦ hr.1
      exact (((hcH.mul hcf).mul continuousOn_const).aestronglyMeasurable
        measurableSet_Ioo).aemeasurable
  have hψ_bound : ∀ u : V, ∀ r ∈ Set.Ioo (0 : ℝ) t, ‖ψ u r‖ ≤ w x u * (2 * M_H * B_f) := by
    intro u r ⟨hr0, hrt⟩
    dsimp only [ψ]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw.nonneg x u)]
    refine mul_le_mul_of_nonneg_left ?_ (hw.nonneg x u)
    have h_inner_le : ∀ v : V,
        |thetaInner θ (fun z ↦ H v z (t - r)) (fun z ↦ f z y r)| ≤ M_H * B_f := fun v ↦ by
      rw [thetaInner_def]
      have hl1 := hH.inLpTheta_right v (t := t - r) (by linarith)
      have htop := inLpTheta_top_of_bdd hθ (B := B_f) (fun z ↦ by
        rw [Real.norm_eq_abs]; exact hB_f_spec z y r ⟨hr0, by dsimp [t₀]; linarith⟩)
      calc |∑' z : V, H v z (t - r) * f z y r * θ z|
          ≤ lpThetaNorm θ 1 (fun z ↦ H v z (t - r)) * lpThetaNorm θ ∞ (fun z ↦ f z y r) :=
            abs_tsum_mul_theta_le hθ_nn hl1 htop
        _ ≤ M_H * B_f :=
            mul_le_mul (hM_H_spec v (t - r) ⟨by linarith, by dsimp [t₀]; linarith⟩)
              (lpThetaNorm_top_le hθ hB_f fun z ↦ by
                rw [Real.norm_eq_abs]; exact hB_f_spec z y r ⟨hr0, by dsimp [t₀]; linarith⟩)
              (lpThetaNorm_nonneg _ _ _) hM_H
    calc |thetaInner θ (fun z ↦ H x z (t - r)) (fun z ↦ f z y r) -
            thetaInner θ (fun z ↦ H u z (t - r)) (fun z ↦ f z y r)|
        ≤ |thetaInner θ (fun z ↦ H x z (t - r)) (fun z ↦ f z y r)| +
            |thetaInner θ (fun z ↦ H u z (t - r)) (fun z ↦ f z y r)| := abs_sub _ _
      _ ≤ M_H * B_f + M_H * B_f := add_le_add (h_inner_le x) (h_inner_le u)
      _ = 2 * M_H * B_f := by ring
  have hψ_lint : (∑' u : V, MeasureTheory.lintegral μI (fun r ↦ ‖ψ u r‖ₑ)) ≠ ⊤ := by
    have h_each : ∀ u : V, MeasureTheory.lintegral μI (fun r ↦ ‖ψ u r‖ₑ) ≤
        ENNReal.ofReal (t * (w x u * (2 * M_H * B_f))) := by
      intro u
      rw [ENNReal.ofReal_mul ht.le, ← hae_ioo]
      simp_rw [← ofReal_norm]
      refine (MeasureTheory.setLIntegral_mono'
        (g := fun _ ↦ ENNReal.ofReal (w x u * (2 * M_H * B_f)))
        measurableSet_Ioo fun r hr ↦ ENNReal.ofReal_le_ofReal (hψ_bound u r hr)).trans ?_
      rw [MeasureTheory.lintegral_const, MeasureTheory.Measure.restrict_apply_univ,
        Real.volume_Ioo, sub_zero, mul_comm]
    have h_summ_u : Summable (fun u : V ↦ t * (w x u * (2 * M_H * B_f))) :=
      ((hw.summable x).mul_right (2 * M_H * B_f)).mul_left t
    have h_lt : (∑' u : V, MeasureTheory.lintegral μI (fun r ↦ ‖ψ u r‖ₑ)) < ∞ := by
      refine (tsum_le_tsum h_each).trans_lt ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun u ↦ mul_nonneg ht.le
        (mul_nonneg (hw.nonneg x u) (mul_nonneg (mul_nonneg (by norm_num) hM_H) hB_f))) h_summ_u]
      exact ENNReal.ofReal_lt_top
    exact h_lt.ne
  have h_int_v : ∀ v : V,
      MeasureTheory.Integrable
        (fun r : ℝ ↦ thetaInner θ (fun z ↦ H v z (t - r)) (fun z ↦ f z y r)) μI := by
    intro v
    have hm : MeasureTheory.AEStronglyMeasurable
        (fun r : ℝ ↦ thetaInner θ (fun z ↦ H v z (t - r)) (fun z ↦ f z y r)) μI := by
      rw [← hae_ioo]
      simp_rw [thetaInner_def]
      refine (AEMeasurable.tsum fun z ↦ ?_).aestronglyMeasurable
      have hcH : ContinuousOn (fun r : ℝ ↦ H v z (t - r)) (Set.Ioo 0 t) :=
        ((hH.continuousOn v z).mono Set.Ioi_subset_Ici_self).comp
          (continuous_const.sub continuous_id).continuousOn
          fun r hr ↦ by dsimp [Set.Ioi]; linarith [hr.2]
      have hcf : ContinuousOn (fun r : ℝ ↦ f z y r) (Set.Ioo 0 t) :=
        (hf_cont z y).mono fun r hr ↦ hr.1
      exact (((hcH.mul hcf).mul continuousOn_const).aestronglyMeasurable
        measurableSet_Ioo).aemeasurable
    refine MeasureTheory.Integrable.of_bound hm (M_H * B_f) ?_
    rw [← hae_ioo, MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
    refine Filter.Eventually.of_forall fun r ⟨hr0, hrt⟩ ↦ ?_
    rw [Real.norm_eq_abs, thetaInner_def]
    have hl1 := hH.inLpTheta_right v (t := t - r) (by linarith)
    have htop := inLpTheta_top_of_bdd hθ (B := B_f) (fun z ↦ by
      rw [Real.norm_eq_abs]; exact hB_f_spec z y r ⟨hr0, by dsimp [t₀]; linarith⟩)
    exact (abs_tsum_mul_theta_le hθ_nn hl1 htop).trans
      (mul_le_mul (hM_H_spec v (t - r) ⟨by linarith, by dsimp [t₀]; linarith⟩)
        (lpThetaNorm_top_le hθ hB_f fun z ↦ by
          rw [Real.norm_eq_abs]; exact hB_f_spec z y r ⟨hr0, by dsimp [t₀]; linarith⟩)
        (lpThetaNorm_nonneg _ _ _) hM_H)
  have h_term_u : ∀ u : V,
      w x u * ((∫ r in Set.Ioc 0 t, thetaInner θ (fun z ↦ H x z (t - r)) (fun z ↦ f z y r)) -
        graphConv θ H f u y t) = MeasureTheory.integral μI (ψ u) := fun u ↦ by
    rw [graphConv_def, intervalIntegral.integral_of_le ht.le,
      ← MeasureTheory.integral_sub (h_int_v x) (h_int_v u), ← MeasureTheory.integral_const_mul]
  have h_tsum : MeasureTheory.integral μI (fun r : ℝ ↦ ∑' u : V, ψ u r) =
      ∑' u : V, MeasureTheory.integral μI (ψ u) :=
    MeasureTheory.integral_tsum hψ_meas hψ_lint
  have h_mul : (θ x)⁻¹ * MeasureTheory.integral μI (fun r : ℝ ↦ ∑' u : V, ψ u r) =
      MeasureTheory.integral μI (fun r : ℝ ↦ (θ x)⁻¹ * ∑' u : V, ψ u r) :=
    (MeasureTheory.integral_const_mul (θ x)⁻¹ (fun r : ℝ ↦ ∑' u : V, ψ u r)).symm
  have h_congr_u :
      (∑' u : V, w x u * ((∫ r in Set.Ioc 0 t, thetaInner θ (fun z ↦ H x z (t - r))
        (fun z ↦ f z y r)) - graphConv θ H f u y t)) =
        ∑' u : V, MeasureTheory.integral μI (ψ u) :=
    tsum_congr h_term_u
  rw [h_congr_u, ← h_tsum, h_mul, graphConv_def, intervalIntegral.integral_of_le ht.le]
  refine MeasureTheory.integral_congr_ae ?_
  rw [← hae_ioo]
  refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr
    (Filter.Eventually.of_forall fun r ⟨hr0, hrt⟩ ↦ ?_)
  dsimp only [ψ]
  have h_term_uz : ∀ u z : V,
      w x u * (H x z (t - r) * f z y r * θ z - H u z (t - r) * f z y r * θ z) =
        w x u * (H x z (t - r) - H u z (t - r)) * (f z y r * θ z) := fun u z ↦ by ring
  have h_summ_z : ∀ u : V, Summable (fun z : V ↦
      w x u * (H x z (t - r) - H u z (t - r)) * (f z y r * θ z)) := fun u ↦ by
    have hl1x := (inLpTheta_one_iff hθ_nn (fun z ↦ H x z (t - r))).mp
      (hH.inLpTheta_right x (t := t - r) (by linarith))
    have hl1u := (inLpTheta_one_iff hθ_nn (fun z ↦ H u z (t - r))).mp
      (hH.inLpTheta_right u (t := t - r) (by linarith))
    have h_abs_add : Summable (fun z : V ↦ |H x z (t - r)| * θ z + |H u z (t - r)| * θ z) :=
      (hl1x.add hl1u).congr fun z ↦ by simp [Real.norm_eq_abs]
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun z ↦ ?_)
      (h_abs_add.mul_left (w x u * B_f)))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hw.nonneg x u),
      abs_of_nonneg (hθ_nn z)]
    have hfb := hB_f_spec z y r ⟨hr0, by dsimp [t₀]; linarith⟩
    calc w x u * |H x z (t - r) - H u z (t - r)| * (|f z y r| * θ z)
        ≤ w x u * (|H x z (t - r)| + |H u z (t - r)|) * (B_f * θ z) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (abs_sub _ _) (hw.nonneg x u))
            (mul_le_mul_of_nonneg_right hfb (hθ_nn z))
            (mul_nonneg (abs_nonneg (f z y r)) (hθ_nn z))
            (mul_nonneg (hw.nonneg x u)
              (add_nonneg (abs_nonneg (H x z (t - r))) (abs_nonneg (H u z (t - r)))))
      _ = w x u * B_f * (|H x z (t - r)| * θ z + |H u z (t - r)| * θ z) := by ring
  have h_prod_uz : Summable (Function.uncurry fun u z : V ↦
      w x u * (H x z (t - r) - H u z (t - r)) * (f z y r * θ z)) := by
    refine Summable.of_norm ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun u ↦ (h_summ_z u).norm, ?_⟩)
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun u ↦ ?_)
      ((hw.summable x).mul_right (2 * M_H * B_f))
    have h_norm_le : ∀ z : V,
        ‖w x u * (H x z (t - r) - H u z (t - r)) * (f z y r * θ z)‖ ≤
          w x u * B_f * (|H x z (t - r)| * θ z + |H u z (t - r)| * θ z) := fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hw.nonneg x u),
        abs_of_nonneg (hθ_nn z)]
      have hfb := hB_f_spec z y r ⟨hr0, by dsimp [t₀]; linarith⟩
      calc w x u * |H x z (t - r) - H u z (t - r)| * (|f z y r| * θ z)
          ≤ w x u * (|H x z (t - r)| + |H u z (t - r)|) * (B_f * θ z) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (abs_sub _ _) (hw.nonneg x u))
              (mul_le_mul_of_nonneg_right hfb (hθ_nn z))
              (mul_nonneg (abs_nonneg (f z y r)) (hθ_nn z))
              (mul_nonneg (hw.nonneg x u)
                (add_nonneg (abs_nonneg (H x z (t - r))) (abs_nonneg (H u z (t - r)))))
        _ = w x u * B_f * (|H x z (t - r)| * θ z + |H u z (t - r)| * θ z) := by ring
    have hl1x := (inLpTheta_one_iff hθ_nn (fun z ↦ H x z (t - r))).mp
      (hH.inLpTheta_right x (t := t - r) (by linarith))
    have hl1u := (inLpTheta_one_iff hθ_nn (fun z ↦ H u z (t - r))).mp
      (hH.inLpTheta_right u (t := t - r) (by linarith))
    have h_abs_add : Summable (fun z : V ↦ |H x z (t - r)| * θ z + |H u z (t - r)| * θ z) :=
      (hl1x.add hl1u).congr fun z ↦ by simp [Real.norm_eq_abs]
    have h_dom_z := h_abs_add.mul_left (w x u * B_f)
    refine ((h_summ_z u).norm.tsum_le_tsum h_norm_le h_dom_z).trans ?_
    rw [tsum_mul_left, (hl1x.congr fun z ↦ by simp [Real.norm_eq_abs]).tsum_add
      (hl1u.congr fun z ↦ by simp [Real.norm_eq_abs])]
    have h_eq1 : (∑' z : V, |H x z (t - r)| * θ z) = lpThetaNorm θ 1 (fun z ↦ H x z (t - r)) := by
      rw [lpThetaNorm_one_eq_tsum hθ_nn]; exact tsum_congr fun z ↦ by simp [Real.norm_eq_abs]
    have h_eq2 : (∑' z : V, |H u z (t - r)| * θ z) = lpThetaNorm θ 1 (fun z ↦ H u z (t - r)) := by
      rw [lpThetaNorm_one_eq_tsum hθ_nn]; exact tsum_congr fun z ↦ by simp [Real.norm_eq_abs]
    rw [h_eq1, h_eq2]
    have hb1 := hM_H_spec x (t - r) ⟨by linarith, by dsimp [t₀]; linarith⟩
    have hb2 := hM_H_spec u (t - r) ⟨by linarith, by dsimp [t₀]; linarith⟩
    calc w x u * B_f * (lpThetaNorm θ 1 (fun z ↦ H x z (t - r)) +
          lpThetaNorm θ 1 (fun z ↦ H u z (t - r)))
        ≤ w x u * B_f * (M_H + M_H) :=
          mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (mul_nonneg (hw.nonneg x u) hB_f)
      _ = w x u * (2 * M_H * B_f) := by ring
  calc (θ x)⁻¹ * ∑' u : V, w x u *
        (thetaInner θ (fun z ↦ H x z (t - r)) (fun z ↦ f z y r) -
          thetaInner θ (fun z ↦ H u z (t - r)) (fun z ↦ f z y r))
      = (θ x)⁻¹ * ∑' u : V, ∑' z : V,
          w x u * (H x z (t - r) - H u z (t - r)) * (f z y r * θ z) := by
          congr 1
          refine tsum_congr fun u ↦ ?_
          have htop := inLpTheta_top_of_bdd hθ (B := B_f) (fun z ↦ by
            rw [Real.norm_eq_abs]; exact hB_f_spec z y r ⟨hr0, by dsimp [t₀]; linarith⟩)
          have h_sx : Summable (fun z : V ↦ H x z (t - r) * f z y r * θ z) :=
            summable_mul_theta_of_holder hθ_nn (hH.inLpTheta_right x (t := t - r) (by linarith))
              htop
          have h_su : Summable (fun z : V ↦ H u z (t - r) * f z y r * θ z) :=
            summable_mul_theta_of_holder hθ_nn (hH.inLpTheta_right u (t := t - r) (by linarith))
              htop
          rw [thetaInner_def, thetaInner_def, ← h_sx.tsum_sub h_su, ← tsum_mul_left]
          exact tsum_congr (h_term_uz u)
    _ = (θ x)⁻¹ * ∑' z : V, ∑' u : V,
          w x u * (H x z (t - r) - H u z (t - r)) * (f z y r * θ z) := by
          rw [h_prod_uz.tsum_comm]
    _ = thetaInner θ (fun z ↦ graphWeightLaplacian w θ (fun u ↦ H u z (t - r)) x)
          (fun z ↦ f z y r) := by
          rw [thetaInner_def, ← tsum_mul_left]
          refine tsum_congr fun z ↦ ?_
          rw [graphWeightLaplacian_real]
          have h_factor : ∀ u : V,
              w x u * (H x z (t - r) - H u z (t - r)) * (f z y r * θ z) =
                (f z y r * θ z) * (w x u * (H x z (t - r) - H u z (t - r))) := fun u ↦ by ring
          rw [tsum_congr h_factor, tsum_mul_left]
          ring

private lemma tendsto_tsum_of_dominated_param {V : Type*} {α : Type*} {l : Filter α}
    {u : α → V → ℝ} {v : V → ℝ} {w : V → ℝ}
    (hw : Summable w) (hu_lim : ∀ z : V, Filter.Tendsto (fun a ↦ u a z) l (𝓝 (v z)))
    (hu_bound : ∀ᶠ a in l, ∀ z : V, ‖u a z‖ ≤ w z) :
    Filter.Tendsto (fun a ↦ ∑' z : V, u a z) l (𝓝 (∑' z : V, v z)) := by
  classical
  by_cases hl : l = ⊥
  · subst hl; simp
  have : l.NeBot := ⟨hl⟩
  have hv_bound : ∀ z : V, ‖v z‖ ≤ w z := fun z ↦
    le_of_tendsto ((hu_lim z).norm) (hu_bound.mono fun a ha ↦ ha z)
  have hw_nn : ∀ z : V, 0 ≤ w z := fun z ↦ (norm_nonneg (v z)).trans (hv_bound z)
  have hv_summ : Summable v := Summable.of_norm_bounded hw hv_bound
  have hv_norm_summ : Summable (fun z : V ↦ ‖v z‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hv_bound hw
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h_fin_lim :
      ∀ s : Finset V, Filter.Tendsto (fun a ↦ ∑ z ∈ s, u a z) l (𝓝 (∑ z ∈ s, v z)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert z s' hzs ih =>
      simp only [Finset.sum_insert hzs]
      exact (hu_lim z).add ih
  have h_tail : ∃ s : Finset V, (∑' z : V, w z) - (∑ z ∈ s, w z) < ε / 4 := by
    have ht := Metric.tendsto_nhds.mp hw.hasSum (ε / 4) (by linarith)
    rcases ht.exists with ⟨s, hs⟩
    refine ⟨s, ?_⟩
    rw [Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (hw.sum_le_tsum s (fun z _ ↦ hw_nn z)))] at hs
    exact hs
  rcases h_tail with ⟨s, hs⟩
  have h_fin : ∀ᶠ a in l, dist (∑ z ∈ s, u a z) (∑ z ∈ s, v z) < ε / 2 :=
    Metric.tendsto_nhds.mp (h_fin_lim s) (ε / 2) (by linarith)
  refine (hu_bound.and h_fin).mono fun a ⟨ha_bd, ha_fin⟩ ↦ ?_
  have hu_summ : Summable (u a) := Summable.of_norm_bounded hw ha_bd
  have hu_norm_summ : Summable (fun z : V ↦ ‖u a z‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ha_bd hw
  let Sc : Set V := (↑s : Set V)ᶜ
  have h_tail_le : ∀ (φ : V → ℝ), Summable φ → Summable (fun z : V ↦ ‖φ z‖) →
      (∀ z : V, ‖φ z‖ ≤ w z) →
      dist (∑' z : V, φ z) (∑ z ∈ s, φ z) ≤ (∑' z : V, w z) - (∑ z ∈ s, w z) := by
    intro φ hφ hφn hφw
    have hsplit : (∑' z : V, φ z) - (∑ z ∈ s, φ z) = ∑' z : Sc, φ z := by
      rw [← hφ.sum_add_tsum_compl (s := s), add_sub_cancel_left]
    have hsplit_w : (∑' z : V, w z) - (∑ z ∈ s, w z) = ∑' z : Sc, w z := by
      rw [← hw.sum_add_tsum_compl (s := s), add_sub_cancel_left]
    rw [Real.dist_eq, hsplit, hsplit_w]
    refine (norm_tsum_le_tsum_norm (hφn.subtype (fun z ↦ z ∈ Sc))).trans ?_
    exact (hφn.subtype (fun z ↦ z ∈ Sc)).tsum_le_tsum (fun z ↦ hφw z.1)
      (hw.subtype (fun z ↦ z ∈ Sc))
  have h1 := h_tail_le (u a) hu_summ hu_norm_summ ha_bd
  have h2 := h_tail_le v hv_summ hv_norm_summ hv_bound
  calc dist (∑' z : V, u a z) (∑' z : V, v z)
      ≤ dist (∑' z : V, u a z) (∑ z ∈ s, u a z) + dist (∑ z ∈ s, u a z) (∑' z : V, v z) :=
        dist_triangle _ _ _
    _ ≤ dist (∑' z : V, u a z) (∑ z ∈ s, u a z) +
          (dist (∑ z ∈ s, u a z) (∑ z ∈ s, v z) + dist (∑ z ∈ s, v z) (∑' z : V, v z)) :=
        add_le_add le_rfl (dist_triangle _ _ _)
    _ = dist (∑' z : V, u a z) (∑ z ∈ s, u a z) +
          dist (∑ z ∈ s, u a z) (∑ z ∈ s, v z) + dist (∑' z : V, v z) (∑ z ∈ s, v z) := by
        rw [dist_comm (∑ z ∈ s, v z)]; ring
    _ < ε / 4 + ε / 2 + ε / 4 := by linarith
    _ = ε := by ring

/-- **Leibniz rule for convolution with a parametrix**: for any parametrix $H$ and any function
$f$ continuous in $t > 0$ and locally uniformly bounded on $V \times V \times (0, t_0)$,
$$\frac{\partial}{\partial t}(H * f)(x, y; t) = f(x, y; t) + (\partial_t H * f)(x, y; t).$$ -/
theorem hasDerivAt_graphConv_parametrix {V : Type*} {w : V → V → ℝ} {θ : V → ℝ}
    {k : ℕ} [hG : IsInfiniteWeightedGraph V w θ]
    {H : V → V → ℝ → ℝ} (hH : IsParametrix w θ k H)
    {f : V → V → ℝ → ℝ}
    (hf_cont : ∀ x y : V, ContinuousOn (fun s ↦ f x y s) (Set.Ioi 0))
    (hf_bdd : ∀ t₀ : ℝ, 0 < t₀ → ∃ B_f : ℝ, ∀ x y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀,
      |f x y s| ≤ B_f)
    (x y : V) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ graphConv θ H f x y s)
      (f x y t + graphConv θ (fun u v s ↦ deriv (fun τ ↦ H u v τ) s) f x y t) t := by
  have hc : Countable V := hG.countable
  have hθ : ∀ z, 0 < θ z := hG.weight_pos
  have hθ_nn : ∀ z, 0 ≤ θ z := fun z ↦ (hθ z).le
  let T : ℝ := t + 2
  have hT : 0 < T := by dsimp [T]; linarith
  obtain ⟨M_d, hM_d_spec⟩ := hH.deriv_l1_bdd x hT
  obtain ⟨B_f, hB_f_spec⟩ := hf_bdd T hT
  have hM_d : 0 ≤ M_d := (lpThetaNorm_nonneg θ 1 (fun z ↦ deriv (fun u ↦ H x z u) (t / 2))).trans
    (hM_d_spec (t / 2) ⟨by linarith, by linarith⟩)
  have hB_f : 0 ≤ B_f := (abs_nonneg (f x y (t / 2))).trans
    (hB_f_spec x y (t / 2) ⟨by linarith, by linarith⟩)
  let g : ℝ → ℝ → ℝ := fun s r ↦ thetaInner θ (fun z ↦ H x z s) (fun z ↦ f z y r)
  let g₁ : ℝ → ℝ → ℝ := fun s r ↦
    thetaInner θ (fun z ↦ deriv (fun u ↦ H x z u) s) (fun z ↦ f z y r)
  have hg_zero : ∀ r : ℝ, g 0 r = f x y r := by
    intro r
    dsimp only [g]
    rw [thetaInner_def, tsum_eq_single x]
    · rw [hH.at_zero x x]
      simp only [↓reduceIte]
      field_simp [(hθ x).ne']
    · intro z hz
      rw [hH.at_zero x z]
      simp [Ne.symm hz]
  have hg₁_bound : ∀ s ∈ Set.Ioo (0 : ℝ) T, ∀ r ∈ Set.Ioo (0 : ℝ) T,
      |g₁ s r| ≤ M_d * B_f := by
    intro s hs r hr
    dsimp only [g₁]
    rw [thetaInner_def]
    have hl1 := hH.deriv_inLpTheta x hs.1
    have htop := inLpTheta_top_of_bdd hθ (B := B_f) (fun z ↦ by
      rw [Real.norm_eq_abs]; exact hB_f_spec z y r hr)
    exact (abs_tsum_mul_theta_le hθ_nn hl1 htop).trans
      (mul_le_mul (hM_d_spec s hs)
        (lpThetaNorm_top_le hθ hB_f fun z ↦ by
          rw [Real.norm_eq_abs]; exact hB_f_spec z y r hr)
        (lpThetaNorm_nonneg _ _ _) hM_d)
  have h_g1_aem_left : ∀ (b : ℝ) (r : ℝ), 0 < b → b < T →
      MeasureTheory.AEStronglyMeasurable (fun τ : ℝ ↦ g₁ τ r)
        (MeasureTheory.volume.restrict (Set.Ioc 0 b)) := by
    intro b r _ hbT
    rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    dsimp only [g₁]
    simp_rw [thetaInner_def]
    refine (AEMeasurable.tsum fun z ↦ ?_).aestronglyMeasurable
    exact (((hH.continuousOn_deriv x z).mono (fun τ (hτ : τ ∈ Set.Ioo 0 b) ↦ hτ.1)).mul
      continuousOn_const |>.mul continuousOn_const).aestronglyMeasurable
      measurableSet_Ioo |>.aemeasurable
  let ψ_inner : ℝ → ℝ := fun v ↦ f x y v + ∫ r in (0 : ℝ)..v, g₁ (v - r) r
  have h_ftc_fubini : ∀ s ∈ Set.Ioo (0 : ℝ) (t + 1),
      graphConv θ H f x y s = ∫ v in (0 : ℝ)..s, ψ_inner v := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hsT : s < T := by dsimp [T]; linarith [hs.2]
    have h_step1 : ∀ r ∈ Set.Ioo (0 : ℝ) s,
        g (s - r) r - f x y r = ∫ v in r..s, g₁ (v - r) r := by
      intro r hr
      have hr0 : 0 < r := hr.1
      have hrs : r < s := hr.2
      let u : ℝ := s - r
      have hu0 : 0 < u := sub_pos.mpr hrs
      have huT : u < T := by dsimp [u, T]; linarith [hs.2]
      have h_ftc_z : ∀ z : V,
          H x z u - H x z 0 = ∫ τ in (0 : ℝ)..u, deriv (fun v ↦ H x z v) τ := by
        intro z
        have h_deriv_bd_z : ∀ τ ∈ Set.Ioo (0 : ℝ) u,
            |deriv (fun v ↦ H x z v) τ| ≤ M_d / θ z := by
          intro τ hτ
          have h_summ := (inLpTheta_one_iff hθ_nn
            (fun w ↦ deriv (fun v ↦ H x w v) τ)).mp (hH.deriv_inLpTheta x hτ.1)
          have h_pt := h_summ.le_tsum z (fun w _ ↦ mul_nonneg (norm_nonneg _) (hθ_nn w))
          rw [Real.norm_eq_abs] at h_pt
          have h_norm : (∑' w : V, ‖deriv (fun v ↦ H x w v) τ‖ * θ w) =
              lpThetaNorm θ 1 (fun w ↦ deriv (fun v ↦ H x w v) τ) := by
            rw [lpThetaNorm_one_eq_tsum hθ_nn]
          rw [h_norm] at h_pt
          have h_le : |deriv (fun v ↦ H x z v) τ| * θ z ≤ M_d :=
            h_pt.trans (hM_d_spec τ ⟨hτ.1, hτ.2.trans huT⟩)
          exact (le_div_iff₀ (hθ z)).mpr h_le
        have h_int_z : IntervalIntegrable (fun τ : ℝ ↦ deriv (fun v ↦ H x z v) τ)
            MeasureTheory.volume 0 u := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hu0.le]
          refine MeasureTheory.Integrable.of_bound
            (((hH.continuousOn_deriv x z).mono
              (fun τ (hτ : τ ∈ Set.Ioo 0 u) ↦ hτ.1)).aestronglyMeasurable measurableSet_Ioo)
            (M_d / θ z) ?_
          refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr
            (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
          rw [Real.norm_eq_abs]
          exact h_deriv_bd_z τ hτ
        refine tendsto_nhds_unique (f := fun ε : ℝ ↦ H x z u - H x z ε)
          (l := nhdsWithin 0 (Set.Ioi 0)) ?_ ?_
        · have h0 : Filter.Tendsto (fun ε : ℝ ↦ H x z ε) (nhdsWithin 0 (Set.Ioi 0))
              (nhds (H x z 0)) :=
            ((hH.continuousOn x z) 0 le_rfl).mono_left
              (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
          exact tendsto_const_nhds.sub h0
        · have h_eq_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) u,
              H x z u - H x z ε = ∫ τ in ε..u, deriv (fun v ↦ H x z v) τ := by
            intro ε hε
            refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := fun v ↦ H x z v) (f' := fun v ↦ deriv (fun a ↦ H x z a) v)
              (fun τ hτ ↦ ?_) ?_).symm
            · rw [Set.uIcc_of_le hε.2.le] at hτ
              exact (hH.differentiableAt x z (lt_of_lt_of_le hε.1 hτ.1)).hasDerivAt
            · exact h_int_z.mono_set (by
                rw [Set.uIcc_of_le hε.2.le, Set.uIcc_of_le hu0.le]
                exact Set.Icc_subset_Icc hε.1.le le_rfl)
          refine Filter.Tendsto.congr'
            (Filter.eventually_of_mem (Ioo_mem_nhdsGT hu0) fun ε hε ↦ (h_eq_eps ε hε).symm) ?_
          have h_cont_indef : ContinuousOn (fun a : ℝ ↦ ∫ τ in a..u, deriv (fun v ↦ H x z v) τ)
              (Set.Icc 0 u) := by
            have h_prim : ContinuousOn (fun a : ℝ ↦ ∫ τ in (0 : ℝ)..a, deriv (fun v ↦ H x z v) τ)
                (Set.Icc 0 u) :=
              (intervalIntegral.continuousOn_primitive_Icc
                ((intervalIntegrable_iff_integrableOn_Icc_of_le hu0.le).mp h_int_z)).congr
                fun a ha ↦ by
                  dsimp only
                  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
                    ← intervalIntegral.integral_of_le ha.1]
            refine ((continuousOn_const (c := ∫ τ in (0 : ℝ)..u,
              deriv (fun v ↦ H x z v) τ)).sub h_prim).congr fun a ha ↦ ?_
            have h_add := intervalIntegral.integral_add_adjacent_intervals
              (h_int_z.mono_set (by
                rw [Set.uIcc_of_le ha.1, Set.uIcc_of_le hu0.le]
                exact Set.Icc_subset_Icc le_rfl ha.2))
              (h_int_z.mono_set (by
                rw [Set.uIcc_of_le ha.2, Set.uIcc_of_le hu0.le]
                exact Set.Icc_subset_Icc ha.1 le_rfl))
            dsimp only [Pi.sub_apply]
            linarith
          exact (h_cont_indef.continuousWithinAt ⟨le_rfl, hu0.le⟩).mono_of_mem_nhdsWithin
            (Filter.mem_of_superset (Ioo_mem_nhdsGT hu0) Set.Ioo_subset_Icc_self)
      let μu : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 u)
      have hae_u : MeasureTheory.volume.restrict (Set.Ioo 0 u) = μu :=
        MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc
      let φ : V → ℝ → ℝ := fun z τ ↦ deriv (fun v ↦ H x z v) τ * f z y r * θ z
      have hφ_meas : ∀ z : V, MeasureTheory.AEStronglyMeasurable (φ z) μu := fun z ↦ by
        rw [← hae_u]
        exact (((hH.continuousOn_deriv x z).mono
          (fun τ (hτ : τ ∈ Set.Ioo 0 u) ↦ hτ.1)).mul continuousOn_const |>.mul
          continuousOn_const).aestronglyMeasurable measurableSet_Ioo
      have hφ_lint : (∑' z : V, MeasureTheory.lintegral μu (fun τ ↦ ‖φ z τ‖ₑ)) ≠ ⊤ := by
        rw [← MeasureTheory.lintegral_tsum (fun z ↦ (hφ_meas z).eNorm)]
        have h_ae_le : ∀ᵐ τ ∂μu,
            (∑' z : V, ‖φ z τ‖ₑ) ≤ ENNReal.ofReal (B_f * M_d) := by
          rw [← hae_u, MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
          refine Filter.Eventually.of_forall fun τ hτ ↦ ?_
          have h_summ_φ : Summable (fun z : V ↦ ‖φ z τ‖) := by
            have h_d := (inLpTheta_one_iff hθ_nn
              (fun z ↦ deriv (fun v ↦ H x z v) τ)).mp (hH.deriv_inLpTheta x hτ.1)
            refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun z ↦ ?_)
              (h_d.mul_left B_f)
            dsimp only [φ]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hθ_nn z)]
            have hfb := hB_f_spec z y r ⟨hr0, hrs.trans hsT⟩
            calc |deriv (fun v ↦ H x z v) τ| * |f z y r| * θ z
                ≤ |deriv (fun v ↦ H x z v) τ| * B_f * θ z :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hfb (abs_nonneg _)) (hθ_nn z)
              _ = B_f * (‖deriv (fun v ↦ H x z v) τ‖ * θ z) := by
                  rw [Real.norm_eq_abs]; ring
          have h_tsum_le : (∑' z : V, ‖φ z τ‖) ≤ B_f * M_d := by
            have h_d := (inLpTheta_one_iff hθ_nn
              (fun z ↦ deriv (fun v ↦ H x z v) τ)).mp (hH.deriv_inLpTheta x hτ.1)
            refine (h_summ_φ.tsum_le_tsum (fun z ↦ ?_) (h_d.mul_left B_f)).trans ?_
            · dsimp only [φ]
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hθ_nn z)]
              have hfb := hB_f_spec z y r ⟨hr0, hrs.trans hsT⟩
              calc |deriv (fun v ↦ H x z v) τ| * |f z y r| * θ z
                  ≤ |deriv (fun v ↦ H x z v) τ| * B_f * θ z :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hfb (abs_nonneg _)) (hθ_nn z)
                _ = B_f * (‖deriv (fun v ↦ H x z v) τ‖ * θ z) := by
                    rw [Real.norm_eq_abs]; ring
            · rw [tsum_mul_left, ← lpThetaNorm_one_eq_tsum hθ_nn]
              exact mul_le_mul_of_nonneg_left (hM_d_spec τ ⟨hτ.1, hτ.2.trans huT⟩) hB_f
          simp_rw [← ofReal_norm]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) h_summ_φ]
          exact ENNReal.ofReal_le_ofReal h_tsum_le
        have h_lt : MeasureTheory.lintegral μu (fun τ ↦ ∑' z : V, ‖φ z τ‖ₑ) < ⊤ := by
          refine (MeasureTheory.lintegral_mono_ae h_ae_le).trans_lt ?_
          rw [MeasureTheory.lintegral_const, MeasureTheory.Measure.restrict_apply_univ,
            Real.volume_Ioc, sub_zero]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
        exact h_lt.ne
      have h_int_tsum := MeasureTheory.integral_tsum hφ_meas hφ_lint
      have h_lhs_eq : (∫ τ in (0 : ℝ)..u, g₁ τ r) =
          MeasureTheory.integral μu (fun τ ↦ ∑' z : V, φ z τ) := by
        rw [intervalIntegral.integral_of_le hu0.le]
        dsimp only [g₁, μu, φ]
        simp_rw [thetaInner_def]
      have h_rhs_eq : (∑' z : V, MeasureTheory.integral μu (φ z)) =
          ∑' z : V, (H x z u * f z y r * θ z - H x z 0 * f z y r * θ z) := by
        refine tsum_congr fun z ↦ ?_
        dsimp only [μu, φ]
        rw [← intervalIntegral.integral_of_le hu0.le]
        have h1 : (fun τ : ℝ ↦ deriv (fun v ↦ H x z v) τ * f z y r * θ z) =
            fun τ : ℝ ↦ (f z y r * θ z) * deriv (fun v ↦ H x z v) τ := funext fun τ ↦ by ring
        rw [h1, intervalIntegral.integral_const_mul, ← h_ftc_z z]
        ring
      have h_summ_u : Summable (fun z : V ↦ H x z u * f z y r * θ z) :=
        summable_mul_theta_of_holder hθ_nn (hH.inLpTheta_right x hu0)
          (inLpTheta_top_of_bdd hθ (B := B_f) (fun z ↦ by
            rw [Real.norm_eq_abs]; exact hB_f_spec z y r ⟨hr0, hrs.trans hsT⟩))
      have h_summ_0 : Summable (fun z : V ↦ H x z 0 * f z y r * θ z) := by
        refine summable_of_ne_finset_zero (s := {x}) fun z hz ↦ ?_
        have hzx : z ≠ x := Finset.notMem_singleton.mp hz
        rw [hH.at_zero x z]
        classical
        simp [Ne.symm hzx]
      have h_sub_tsum : (∑' z : V, (H x z u * f z y r * θ z - H x z 0 * f z y r * θ z)) =
          g u r - f x y r := by
        rw [h_summ_u.tsum_sub h_summ_0, ← thetaInner_def, ← thetaInner_def, ← hg_zero r]
      have h_sub_var : (∫ v in r..s, g₁ (v - r) r) = ∫ τ in (0 : ℝ)..u, g₁ τ r := by
        have hc := intervalIntegral.integral_comp_sub_right (fun τ ↦ g₁ τ r) r (a := r) (b := s)
        simpa [sub_self, u] using hc
      rw [h_sub_var, h_lhs_eq, h_int_tsum, h_rhs_eq, h_sub_tsum]
    have h_int_rs : ∀ r ∈ Set.Ioo (0 : ℝ) s,
        IntervalIntegrable (fun v : ℝ ↦ g₁ (v - r) r) MeasureTheory.volume r s := by
      intro r hr
      have hr0 : 0 < r := hr.1
      have hrs : r < s := hr.2
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hrs.le]
      refine MeasureTheory.Integrable.of_bound ?_ (M_d * B_f) ?_
      · dsimp only [g₁]
        simp_rw [thetaInner_def]
        refine (AEMeasurable.tsum fun z ↦ ?_).aestronglyMeasurable
        exact (((hH.continuousOn_deriv x z).comp (continuousOn_id.sub continuousOn_const)
          (fun v (hv : v ∈ Set.Ioo r s) ↦ sub_pos.mpr hv.1)).mul
          continuousOn_const |>.mul continuousOn_const).aestronglyMeasurable
          measurableSet_Ioo |>.aemeasurable
      · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr
          (Filter.Eventually.of_forall fun v hv ↦ ?_)
        rw [Real.norm_eq_abs]
        exact hg₁_bound (v - r) ⟨sub_pos.mpr hv.1, by linarith [hv.2]⟩ r ⟨hr0, hrs.trans hsT⟩
    let μs : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 s)
    have hae_s : MeasureTheory.volume.restrict (Set.Ioo 0 s) = μs :=
      MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc
    let U_tri : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < s}
    have hU_open : IsOpen U_tri :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const))
    let tri : ℝ × ℝ → ℝ := fun p ↦ if p ∈ U_tri then g₁ (p.2 - p.1) p.1 else 0
    have h_tri_int : MeasureTheory.Integrable tri (μs.prod μs) := by
      have : MeasureTheory.IsFiniteMeasure μs :=
        ⟨by simp [μs, Real.volume_Ioc]⟩
      have h_cont_term : ∀ z : V, ContinuousOn
          (fun p : ℝ × ℝ ↦ deriv (fun u ↦ H x z u) (p.2 - p.1) * f z y p.1 * θ z) U_tri := by
        intro z
        refine ((ContinuousOn.mul ?_ ?_).mul continuousOn_const)
        · exact (hH.continuousOn_deriv x z).comp (continuousOn_snd.sub continuousOn_fst)
            fun q hq ↦ sub_pos.mpr hq.2.1
        · exact (hf_cont z y).comp continuousOn_fst fun q hq ↦ hq.1
      have h_aem_term : ∀ z : V, AEMeasurable (fun p : ℝ × ℝ ↦
          if p ∈ U_tri then deriv (fun u ↦ H x z u) (p.2 - p.1) * f z y p.1 * θ z else 0)
          (μs.prod μs) := by
        intro z
        have h_ind : (fun p : ℝ × ℝ ↦
            if p ∈ U_tri then deriv (fun u ↦ H x z u) (p.2 - p.1) * f z y p.1 * θ z else 0) =
            U_tri.indicator (fun p : ℝ × ℝ ↦
              deriv (fun u ↦ H x z u) (p.2 - p.1) * f z y p.1 * θ z) := by
          ext p; simp [Set.indicator_apply]
        rw [h_ind]
        exact ((aestronglyMeasurable_indicator_iff hU_open.measurableSet).mpr
          ((h_cont_term z).aestronglyMeasurable hU_open.measurableSet)).aemeasurable
      have h_eq_tsum : tri = fun p : ℝ × ℝ ↦ ∑' z : V,
          if p ∈ U_tri then deriv (fun u ↦ H x z u) (p.2 - p.1) * f z y p.1 * θ z else 0 := by
        ext p
        dsimp only [tri, g₁]
        rw [thetaInner_def]
        split_ifs with hp
        · rfl
        · simp
      have h_tri_aem : MeasureTheory.AEStronglyMeasurable tri (μs.prod μs) := by
        rw [h_eq_tsum]
        exact (AEMeasurable.tsum h_aem_term).aestronglyMeasurable
      refine MeasureTheory.Integrable.of_bound h_tri_aem (M_d * B_f)
        (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only [tri]
      split_ifs with hp
      · rw [Real.norm_eq_abs]
        exact hg₁_bound (p.2 - p.1) ⟨sub_pos.mpr hp.2.1, by dsimp [T]; linarith [hp.1, hp.2.2, hsT]⟩
          p.1 ⟨hp.1, (hp.2.1.trans hp.2.2).trans hsT⟩
      · rw [Real.norm_eq_abs, abs_zero]
        exact mul_nonneg hM_d hB_f
    have h_f_int : IntervalIntegrable (fun r : ℝ ↦ f x y r) MeasureTheory.volume 0 s := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs0.le]
      refine MeasureTheory.Integrable.of_bound
        (((hf_cont x y).mono fun _ (h : _ ∈ Set.Ioo 0 s) ↦ h.1).aestronglyMeasurable
          measurableSet_Ioo) B_f ?_
      refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr
        (Filter.Eventually.of_forall fun r hr ↦ ?_)
      rw [Real.norm_eq_abs]; exact hB_f_spec x y r ⟨hr.1, hr.2.trans hsT⟩
    have h_ind_rv : ∀ r ∈ Set.Ioo (0 : ℝ) s, ∀ v : ℝ, v ≠ s →
        (Set.Ioo 0 s).indicator (fun w ↦ tri (r, w)) v =
          (Set.Ioc r s).indicator (fun w ↦ g₁ (w - r) r) v := by
      intro r hr v hv
      dsimp only [tri, U_tri]
      simp only [Set.indicator_apply, Set.mem_Ioo, Set.mem_Ioc, Set.mem_ofPred_eq]
      by_cases hrv : r < v <;> by_cases hvs : v < s
      · simp [hr.1, hr.1.trans hrv, hrv, hvs, hvs.le]
      · have hvs' : ¬(v ≤ s) := fun h ↦ hvs (lt_of_le_of_ne h hv)
        simp [hrv, hvs, hvs']
      · simp [hrv, hvs]
      · have hvs' : ¬(v ≤ s) := fun h ↦ hvs (lt_of_le_of_ne h hv)
        simp [hrv, hvs, hvs']
    have h_ind_rv' : ∀ v ∈ Set.Ioo (0 : ℝ) s, ∀ r : ℝ, r ≠ v →
        (Set.Ioo 0 s).indicator (fun w ↦ tri (w, v)) r =
          (Set.Ioc 0 v).indicator (fun w ↦ g₁ (v - w) w) r := by
      intro v hv r hr
      dsimp only [tri, U_tri]
      simp only [Set.indicator_apply, Set.mem_Ioo, Set.mem_Ioc, Set.mem_ofPred_eq]
      by_cases hr0' : 0 < r <;> by_cases hrv : r < v
      · simp [hr0', hrv, hrv.le, hv.2, hrv.trans hv.2]
      · have hrv' : ¬(r ≤ v) := fun h ↦ hrv (lt_of_le_of_ne h hr)
        simp [hr0', hrv, hrv']
      · simp [hr0']
      · simp [hr0']
    have h_g_int : IntervalIntegrable (fun r : ℝ ↦ g (s - r) r) MeasureTheory.volume 0 s := by
      have h_eq : Set.EqOn (fun r : ℝ ↦ g (s - r) r)
          (fun r : ℝ ↦ f x y r + ∫ v in (0 : ℝ)..s, tri (r, v)) (Set.Ioo 0 s) := by
        intro r hr
        have h1 := h_step1 r hr
        have h2 : (∫ v in (0 : ℝ)..s, tri (r, v)) = ∫ v in r..s, g₁ (v - r) r := by
          dsimp only [μs] at hae_s
          rw [intervalIntegral.integral_of_le hs0.le, ← hae_s,
            intervalIntegral.integral_of_le hr.2.le,
            ← MeasureTheory.integral_indicator measurableSet_Ioc,
            ← MeasureTheory.integral_indicator measurableSet_Ioo]
          refine MeasureTheory.integral_congr_ae ?_
          have hne : ∀ᵐ v : ℝ, v ≠ s := MeasureTheory.ae_iff.mpr (by simp)
          exact hne.mono fun v hv ↦ h_ind_rv r hr v hv
        linarith
      refine (h_f_int.add (g := fun r : ℝ ↦ ∫ v in (0 : ℝ)..s, tri (r, v)) ?_).congr_ae ?_
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs0.le]
        exact h_tri_int.integral_prod_left.congr
          (Filter.Eventually.of_forall fun r ↦ (intervalIntegral.integral_of_le hs0.le).symm)
      · rw [Set.uIoc_of_le hs0.le]
        change (fun r : ℝ ↦ f x y r + ∫ v in (0 : ℝ)..s, tri (r, v)) =ᵐ[μs]
          fun r : ℝ ↦ g (s - r) r
        rw [← hae_s, Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
        exact Filter.Eventually.of_forall fun r hr ↦ (h_eq hr).symm
    dsimp only [g] at h_g_int h_step1
    rw [graphConv_def, ← sub_left_inj (a := ∫ r in (0 : ℝ)..s, f x y r),
      ← intervalIntegral.integral_sub h_g_int h_f_int]
    have h_lhs : (∫ r in (0 : ℝ)..s, (thetaInner θ (fun z ↦ H x z (s - r)) (fun z ↦ f z y r) -
        f x y r)) = ∫ r in (0 : ℝ)..s, ∫ v in (0 : ℝ)..s, tri (r, v) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ r : ℝ, r ≠ s := MeasureTheory.ae_iff.mpr (by simp)
      refine hne.mono fun r hr_ne hr_mem ↦ ?_
      rw [Set.uIoc_of_le hs0.le] at hr_mem
      have hr : r ∈ Set.Ioo 0 s := ⟨hr_mem.1, lt_of_le_of_ne hr_mem.2 hr_ne⟩
      dsimp only [μs] at hae_s
      rw [h_step1 r hr, intervalIntegral.integral_of_le hs0.le, ← hae_s,
        intervalIntegral.integral_of_le hr.2.le,
        ← MeasureTheory.integral_indicator measurableSet_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Ioo]
      refine MeasureTheory.integral_congr_ae ?_
      have hne' : ∀ᵐ v : ℝ, v ≠ s := MeasureTheory.ae_iff.mpr (by simp)
      exact hne'.mono fun v hv ↦ (h_ind_rv r hr v hv).symm
    have h_swap : (∫ r in (0 : ℝ)..s, ∫ v in (0 : ℝ)..s, tri (r, v)) =
        ∫ v in (0 : ℝ)..s, ∫ r in (0 : ℝ)..v, g₁ (v - r) r := by
      rw [intervalIntegral.integral_of_le hs0.le, intervalIntegral.integral_of_le hs0.le]
      simp_rw [intervalIntegral.integral_of_le hs0.le]
      dsimp only [μs] at hae_s h_tri_int
      rw [MeasureTheory.integral_integral_swap h_tri_int, ← hae_s]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
      rw [intervalIntegral.integral_of_le hv.1.le,
        ← MeasureTheory.integral_indicator measurableSet_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Ioo]
      refine MeasureTheory.integral_congr_ae ?_
      have hne' : ∀ᵐ r : ℝ, r ≠ v := MeasureTheory.ae_iff.mpr (by simp)
      exact hne'.mono fun r hr ↦ h_ind_rv' v hv r hr
    have h_v_int : IntervalIntegrable (fun v : ℝ ↦ ∫ r in (0 : ℝ)..v, g₁ (v - r) r)
        MeasureTheory.volume 0 s := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs0.le]
      have h_v_eq : (fun v : ℝ ↦ ∫ r in (0 : ℝ)..s, tri (r, v)) =ᵐ[μs]
          fun v : ℝ ↦ ∫ r in (0 : ℝ)..v, g₁ (v - r) r := by
        dsimp only [μs] at hae_s ⊢
        rw [← hae_s, Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
        refine Filter.Eventually.of_forall fun v hv ↦ ?_
        rw [intervalIntegral.integral_of_le hs0.le, ← hae_s,
          intervalIntegral.integral_of_le hv.1.le,
          ← MeasureTheory.integral_indicator measurableSet_Ioc,
          ← MeasureTheory.integral_indicator measurableSet_Ioo]
        refine MeasureTheory.integral_congr_ae ?_
        have hne' : ∀ᵐ r : ℝ, r ≠ v := MeasureTheory.ae_iff.mpr (by simp)
        exact hne'.mono fun r hr ↦ h_ind_rv' v hv r hr
      have h_prod_r : MeasureTheory.Integrable (fun v : ℝ ↦ ∫ r in (0 : ℝ)..s, tri (r, v)) μs :=
        (h_tri_int.integral_prod_right).congr
          (Filter.Eventually.of_forall fun v ↦ (intervalIntegral.integral_of_le hs0.le).symm)
      exact h_prod_r.congr h_v_eq
    rw [h_lhs, h_swap, intervalIntegral.integral_add h_f_int h_v_int,
      add_sub_cancel_left]
  have h_ψ_cont : ∀ τ ∈ Set.Ioo (0 : ℝ) (t + 1), ContinuousAt ψ_inner τ := by
    intro τ hτ
    have hτ0 : 0 < τ := hτ.1
    refine ContinuousAt.add
      ((hf_cont x y).continuousAt (isOpen_Ioi.mem_nhds hτ0)) ?_
    let μt : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioo 0 (t + 1))
    let Φ : ℝ → ℝ → ℝ := fun v u ↦ if u < v then g₁ u (v - u) else 0
    have h_eq_Φ : ∀ v ∈ Set.Ioo (τ / 2) (t + 1),
        (∫ r in (0 : ℝ)..v, g₁ (v - r) r) = MeasureTheory.integral μt (Φ v) := by
      intro v hv
      have hv0 : 0 < v := lt_trans (half_pos hτ0) hv.1
      have h_sub : (∫ r in (0 : ℝ)..v, g₁ (v - r) r) = ∫ u in (0 : ℝ)..v, g₁ u (v - u) := by
        have hcomp := intervalIntegral.integral_comp_sub_left (fun u ↦ g₁ u (v - u)) v
          (a := 0) (b := v)
        simpa using hcomp
      rw [h_sub, intervalIntegral.integral_of_le hv0.le,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      simp only [μt]
      rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
      refine MeasureTheory.integral_congr_ae ?_
      have hne1 : ∀ᵐ u : ℝ, u ≠ v := MeasureTheory.ae_iff.mpr (by simp)
      refine hne1.mono fun u huv ↦ ?_
      simp only [Set.indicator_apply, Set.mem_Ioo, Set.mem_Ioc]
      by_cases hu0 : 0 < u <;> by_cases huv_lt : u < v
      · simp [hu0, huv_lt, huv_lt.le, huv_lt.trans hv.2]
      · have huv_le : ¬(u ≤ v) := fun h ↦ huv_lt (lt_of_le_of_ne h huv)
        simp [hu0, huv_lt, huv_le]
      · simp [hu0]
      · simp [hu0]
    have h_tend : Filter.Tendsto (fun v : ℝ ↦ MeasureTheory.integral μt (Φ v))
        (nhds τ) (nhds (MeasureTheory.integral μt (Φ τ))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun _ : ℝ ↦ M_d * B_f) ?_ ?_ ?_ ?_
      · refine Filter.eventually_of_mem (Ioo_mem_nhds (half_lt_self hτ0) hτ.2) fun v hv ↦ ?_
        have h_aem_u : MeasureTheory.AEStronglyMeasurable (fun u : ℝ ↦ g₁ u (v - u))
            (MeasureTheory.volume.restrict (Set.Ioo 0 v)) := by
          dsimp only [g₁]
          simp_rw [thetaInner_def]
          refine (AEMeasurable.tsum fun z ↦ ?_).aestronglyMeasurable
          have hc1 : ContinuousOn (fun u : ℝ ↦ deriv (fun a ↦ H x z a) u) (Set.Ioo 0 v) :=
            (hH.continuousOn_deriv x z).mono fun u hu ↦ hu.1
          have hc2 : ContinuousOn (fun u : ℝ ↦ f z y (v - u)) (Set.Ioo 0 v) :=
            (hf_cont z y).comp (continuousOn_const.sub continuousOn_id)
              (fun u hu ↦ sub_pos.mpr hu.2)
          exact ((hc1.mul hc2).mul continuousOn_const).aestronglyMeasurable
            measurableSet_Ioo |>.aemeasurable
        have h_ind_meas : MeasureTheory.AEStronglyMeasurable
            ((Set.Ioo 0 v).indicator (fun u : ℝ ↦ g₁ u (v - u)))
            (MeasureTheory.volume.restrict (Set.Ioo 0 (t + 1))) := by
          rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo,
            MeasureTheory.Measure.restrict_restrict measurableSet_Ioo,
            Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right hv.2.le)]
          exact h_aem_u
        refine h_ind_meas.congr ?_
        rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
        refine Filter.Eventually.of_forall fun u hu ↦ ?_
        simp only [Set.indicator_apply, Set.mem_Ioo]
        split_ifs with h1 h2 <;> simp_all
      · refine Filter.eventually_of_mem (Ioo_mem_nhds (half_lt_self hτ0) hτ.2) fun v hv ↦ ?_
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
        refine Filter.Eventually.of_forall fun u hu ↦ ?_
        split_ifs with huv
        · rw [Real.norm_eq_abs]
          exact hg₁_bound u ⟨hu.1, by dsimp [T]; linarith [hu.2]⟩
            (v - u) ⟨sub_pos.mpr huv, by dsimp [T]; linarith [hu.1, hv.2]⟩
        · rw [Real.norm_eq_abs, abs_zero]
          exact mul_nonneg hM_d hB_f
      · exact MeasureTheory.integrableOn_const (hs := by simp [Real.volume_Ioo])
      · rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
        have hne : ∀ᵐ u : ℝ, u ≠ τ := MeasureTheory.ae_iff.mpr (by simp)
        refine hne.mono fun u huτ hu ↦ ?_
        rcases lt_or_gt_of_ne huτ with huτ_lt | huτ_gt
        · have h_ev : ∀ᶠ v : ℝ in nhds τ, Φ v u = g₁ u (v - u) :=
            Filter.eventually_of_mem (Ioi_mem_nhds huτ_lt) fun v hv ↦ ite_eq_left_iff.mpr
              fun h ↦ absurd hv h
          have h_lim : Filter.Tendsto (fun v : ℝ ↦ g₁ u (v - u)) (nhds τ)
              (nhds (g₁ u (τ - u))) := by
            dsimp only [g₁]
            simp_rw [thetaInner_def]
            have hw_summ : Summable (fun z : V ↦
                B_f * |deriv (fun a ↦ H x z a) u| * θ z) := by
              have h_d := (inLpTheta_one_iff hθ_nn
                (fun z ↦ deriv (fun a ↦ H x z a) u)).mp (hH.deriv_inLpTheta x hu.1)
              exact (h_d.mul_left B_f).congr fun z ↦ by rw [Real.norm_eq_abs]; ring
            refine tendsto_tsum_of_dominated_param hw_summ (fun z ↦ ?_) ?_
            · have hfc : Filter.Tendsto (fun v : ℝ ↦ f z y (v - u))
                  (nhds τ) (nhds (f z y (τ - u))) :=
                Filter.Tendsto.comp
                  ((hf_cont z y).continuousAt (isOpen_Ioi.mem_nhds (sub_pos.mpr huτ_lt)))
                  (Filter.Tendsto.sub Filter.tendsto_id tendsto_const_nhds)
              exact (tendsto_const_nhds.mul hfc).mul tendsto_const_nhds
            · refine Filter.eventually_of_mem
                (Ioo_mem_nhds huτ_lt (lt_add_one τ)) fun v hv z ↦ ?_
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hθ_nn z)]
              have hv_sub : v - u ∈ Set.Ioo (0 : ℝ) T :=
                ⟨sub_pos.mpr hv.1, by dsimp [T]; linarith [hu.1, hv.2, hτ.2]⟩
              calc |deriv (fun a ↦ H x z a) u| * |f z y (v - u)| * θ z
                  ≤ |deriv (fun a ↦ H x z a) u| * B_f * θ z :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (hB_f_spec z y (v - u) hv_sub) (abs_nonneg _))
                      (hθ_nn z)
                _ = B_f * |deriv (fun a ↦ H x z a) u| * θ z := by ring
          have h_tau : Φ τ u = g₁ u (τ - u) := ite_eq_left_iff.mpr fun h ↦ absurd huτ_lt h
          change Filter.Tendsto (fun v : ℝ ↦ Φ v u) (nhds τ) (nhds (Φ τ u))
          rw [h_tau]
          exact h_lim.congr' (h_ev.mono fun _ h ↦ h.symm)
        · have h_ev : ∀ᶠ v : ℝ in nhds τ, Φ v u = 0 :=
            Filter.eventually_of_mem (Iio_mem_nhds huτ_gt) fun v hv ↦
              ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hv)
          have h_tau : Φ τ u = 0 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt huτ_gt)
          change Filter.Tendsto (fun v : ℝ ↦ Φ v u) (nhds τ) (nhds (Φ τ u))
          rw [h_tau]
          exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm)
    change Filter.Tendsto (fun v : ℝ ↦ ∫ r in (0 : ℝ)..v, g₁ (v - r) r)
      (nhds τ) (nhds (∫ r in (0 : ℝ)..τ, g₁ (τ - r) r))
    rw [h_eq_Φ τ ⟨half_lt_self hτ0, hτ.2⟩]
    exact h_tend.congr' (Filter.eventually_of_mem (Ioo_mem_nhds (half_lt_self hτ0) hτ.2) fun v hv ↦
      (h_eq_Φ v hv).symm)
  have h_ftc_t : HasDerivAt (fun s : ℝ ↦ ∫ v in (0 : ℝ)..s, ψ_inner v) (ψ_inner t) t := by
    have h_cont_t := h_ψ_cont t ⟨ht, by linarith⟩
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ h_cont_t
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le]
      refine MeasureTheory.Integrable.of_bound
        (ContinuousOn.aestronglyMeasurable
          (fun v (hv : v ∈ Set.Ioo 0 t) ↦
            (h_ψ_cont v ⟨hv.1, by linarith [hv.2]⟩).continuousWithinAt)
          measurableSet_Ioo) (B_f + t * (M_d * B_f)) ?_
      refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr
        (Filter.Eventually.of_forall fun v hv ↦ ?_)
      rw [Real.norm_eq_abs]
      dsimp only [ψ_inner]
      refine (abs_add_le _ _).trans (add_le_add
        (hB_f_spec x y v ⟨hv.1, by dsimp [T]; linarith [hv.2]⟩) ?_)
      rw [intervalIntegral.integral_of_le hv.1.le, ← Real.norm_eq_abs]
      let μv : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 v)
      have h_int_v : MeasureTheory.Integrable (fun _ : ℝ ↦ M_d * B_f) μv :=
        MeasureTheory.integrableOn_const (hs := by simp [Real.volume_Ioc])
      refine (MeasureTheory.norm_integral_le_of_norm_le h_int_v ?_).trans ?_
      · dsimp only [μv]
        rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
          MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
        refine Filter.Eventually.of_forall fun r hr ↦ ?_
        rw [Real.norm_eq_abs]
        exact hg₁_bound (v - r) ⟨sub_pos.mpr hr.2, by dsimp [T]; linarith [hr.1, hv.2]⟩
          r ⟨hr.1, by dsimp [T]; linarith [hr.2, hv.2]⟩
      · rw [MeasureTheory.integral_const, MeasureTheory.Measure.real_def,
          MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hv.1.le, smul_eq_mul, mul_comm]
        have : M_d * B_f * v ≤ t * (M_d * B_f) := by nlinarith [hv.2, mul_nonneg hM_d hB_f]
        exact this
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        (fun v hv ↦ (h_ψ_cont v hv).continuousWithinAt) t ⟨ht, lt_add_one t⟩
  have h_ev_eq : (fun s : ℝ ↦ graphConv θ H f x y s) =ᶠ[nhds t]
      fun s : ℝ ↦ ∫ v in (0 : ℝ)..s, ψ_inner v :=
    Filter.eventually_of_mem (Ioo_mem_nhds (half_lt_self ht) (lt_add_one t)) fun s hs ↦
      h_ftc_fubini s ⟨lt_trans (half_pos ht) hs.1, hs.2⟩
  have h_deriv_eq : ψ_inner t =
      f x y t + graphConv θ (fun u v s ↦ deriv (fun τ ↦ H u v τ) s) f x y t := by
    dsimp only [ψ_inner, g₁]
    rw [graphConv_def]
  rw [← h_deriv_eq]
  exact h_ftc_t.congr_of_eventuallyEq h_ev_eq

/-- **Lemma 7** (`main.tex:619–628`): For any parametrix $H$ and any function $f$ continuous
in $t > 0$ and locally uniformly bounded on $V \times V \times (0, t_0)$,
$$L_{G,x}(H * f)(x, y; t) = f(x, y; t) + (L_{G,x} H * f)(x, y; t).$$ -/
theorem heatOp_graphConv {V : Type*} {w : V → V → ℝ} {θ : V → ℝ} {M : ℝ} {k : ℕ}
    [hG : IsInfiniteWeightedGraph V w θ] [IsLaplacianBounded w θ M]
    {H : V → V → ℝ → ℝ} (hH : IsParametrix w θ k H)
    {f : V → V → ℝ → ℝ}
    (hf_cont : ∀ x y : V, ContinuousOn (fun s ↦ f x y s) (Set.Ioi 0))
    (hf_bdd : ∀ t₀ : ℝ, 0 < t₀ → ∃ B_f : ℝ, ∀ x y : V, ∀ s ∈ Set.Ioo (0 : ℝ) t₀,
      |f x y s| ≤ B_f)
    (x y : V) {t : ℝ} (ht : 0 < t) :
    heatOp w θ (graphConv θ H f) x y t =
      f x y t + graphConv θ (heatOp w θ H) f x y t := by
  have hc : Countable V := hG.countable
  have hθ : ∀ z, 0 < θ z := hG.weight_pos
  have hθ_nn : ∀ z, 0 ≤ θ z := fun z ↦ (hθ z).le
  rw [heatOp_def, graphWeightLaplacian_graphConv_eq hH hf_cont hf_bdd x y ht,
    (hasDerivAt_graphConv_parametrix hH hf_cont hf_bdd x y ht).deriv, add_left_comm]
  congr 1
  rw [graphConv_def, graphConv_def, graphConv_def]
  let t₀ : ℝ := t + 1
  have ht₀ : 0 < t₀ := by dsimp [t₀]; linarith
  obtain ⟨B_f, hB_f_spec⟩ := hf_bdd t₀ ht₀
  have hB_f : 0 ≤ B_f := (abs_nonneg (f x y (t / 2))).trans
    (hB_f_spec x y (t / 2) ⟨by linarith, by linarith⟩)
  obtain ⟨M_d, hM_d_spec⟩ := hH.deriv_l1_bdd x ht₀
  have hM_d : 0 ≤ M_d := (lpThetaNorm_nonneg θ 1 (fun z ↦ deriv (fun u ↦ H x z u) (t / 2))).trans
    (hM_d_spec (t / 2) ⟨by linarith, by linarith⟩)
  obtain ⟨M_H, hM_H_spec⟩ := hH.l1_right_bdd ht₀
  have hM_H : 0 ≤ M_H := (lpThetaNorm_nonneg θ 1 (fun z ↦ H x z (t / 2))).trans
    (hM_H_spec x (t / 2) ⟨by linarith, by linarith⟩)
  obtain ⟨M₁, hM₁_spec⟩ := hH.heatOp_l1_left_bdd ht₀
  have hM₁ : 0 ≤ M₁ := (lpThetaNorm_nonneg θ 1 (fun z ↦ heatOp w θ H z y (t / 2))).trans
    (hM₁_spec y (t / 2) ⟨by linarith, by linarith⟩).2
  have h_lap_norm : ∀ s ∈ Set.Ioo (0 : ℝ) t₀,
      lpThetaNorm θ 1 (fun z ↦ graphWeightLaplacian w θ (fun u ↦ H u z s) x) ≤ 2 * M * M_H := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hw := hG.graphWeight
    have hbd : IsLaplacianBounded w θ M := inferInstance
    rw [lpThetaNorm_one_eq_tsum hθ_nn]
    have hl1x := (inLpTheta_one_iff hθ_nn (fun z ↦ H x z s)).mp (hH.inLpTheta_right x hs0)
    have h_pt_z : ∀ z : V, ‖graphWeightLaplacian w θ (fun u ↦ H u z s) x‖ * θ z ≤
        (θ x)⁻¹ * ∑' u : V, w x u * (|H x z s| * θ z + |H u z s| * θ z) := by
      intro z
      rw [Real.norm_eq_abs, graphWeightLaplacian_real, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (hθ_nn x))]
      have h_dom_u : Summable (fun u : V ↦ w x u * (|H x z s| + |H u z s|)) := by
        have hw_x : Summable (fun u : V ↦ w x u * |H x z s|) :=
          (hw.summable x).mul_right |H x z s|
        have hl1_z := (inLpTheta_one_iff hθ_nn (fun u ↦ H u z s)).mp (hH.inLpTheta_left z hs0)
        have hw_u : Summable (fun u : V ↦ w x u * |H u z s|) :=
          Summable.of_nonneg_of_le (fun u ↦ mul_nonneg (hw.nonneg x u) (abs_nonneg _))
            (fun u ↦ calc w x u * |H u z s|
                ≤ (M * θ u) * |H u z s| :=
                  mul_le_mul_of_nonneg_right (weight_le_mul_theta_right M hw hθ x u) (abs_nonneg _)
              _ = M * (‖H u z s‖ * θ u) := by rw [Real.norm_eq_abs]; ring)
            (hl1_z.mul_left M)
        exact (hw_x.add hw_u).congr fun u ↦ by ring
      have h_summ_u : Summable (fun u : V ↦ ‖w x u * (H x z s - H u z s)‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun u ↦ ?_) h_dom_u
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw.nonneg x u)]
        exact mul_le_mul_of_nonneg_left (abs_sub _ _) (hw.nonneg x u)
      have h_ts : |∑' u : V, w x u * (H x z s - H u z s)| ≤
          ∑' u : V, w x u * (|H x z s| + |H u z s|) := by
        refine (norm_tsum_le_tsum_norm h_summ_u).trans (h_summ_u.tsum_le_tsum (fun u ↦ ?_) h_dom_u)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw.nonneg x u)]
        exact mul_le_mul_of_nonneg_left (abs_sub _ _) (hw.nonneg x u)
      calc (θ x)⁻¹ * |∑' u : V, w x u * (H x z s - H u z s)| * θ z
          ≤ (θ x)⁻¹ * (∑' u : V, w x u * (|H x z s| + |H u z s|)) * θ z :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h_ts (inv_nonneg.mpr (hθ_nn x))) (hθ_nn z)
          _ = (θ x)⁻¹ * ∑' u : V, w x u * (|H x z s| * θ z + |H u z s| * θ z) := by
            rw [mul_assoc, ← tsum_mul_right]
            congr 1
            refine tsum_congr fun u ↦ ?_
            ring
    have h_prod : Summable (Function.uncurry fun z u : V ↦
        w x u * (|H x z s| * θ z + |H u z s| * θ z)) := by
      refine (summable_prod_of_nonneg
        (fun p ↦ mul_nonneg (hw.nonneg x p.2)
          (add_nonneg (mul_nonneg (abs_nonneg _) (hθ_nn p.1))
            (mul_nonneg (abs_nonneg _) (hθ_nn p.1))))).mpr ⟨fun z ↦ ?_, ?_⟩
      · have hl1_z := (inLpTheta_one_iff hθ_nn (fun u ↦ H u z s)).mp (hH.inLpTheta_left z hs0)
        have hw_x : Summable (fun u : V ↦ w x u * |H x z s|) :=
          (hw.summable x).mul_right |H x z s|
        have hw_u : Summable (fun u : V ↦ w x u * |H u z s|) :=
          Summable.of_nonneg_of_le (fun u ↦ mul_nonneg (hw.nonneg x u) (abs_nonneg _))
            (fun u ↦ calc w x u * |H u z s|
                ≤ (M * θ u) * |H u z s| :=
                  mul_le_mul_of_nonneg_right (weight_le_mul_theta_right M hw hθ x u) (abs_nonneg _)
              _ = M * (‖H u z s‖ * θ u) := by rw [Real.norm_eq_abs]; ring)
            (hl1_z.mul_left M)
        exact ((hw_x.add hw_u).mul_right (θ z)).congr fun u ↦ by ring
      · have h_swap_sum : Summable (Function.uncurry fun u z : V ↦
            w x u * (|H x z s| * θ z + |H u z s| * θ z)) := by
          refine (summable_prod_of_nonneg
            (fun p ↦ mul_nonneg (hw.nonneg x p.1)
              (add_nonneg (mul_nonneg (abs_nonneg _) (hθ_nn p.2))
                (mul_nonneg (abs_nonneg _) (hθ_nn p.2))))).mpr ⟨fun u ↦ ?_, ?_⟩
          · have hl1u := (inLpTheta_one_iff hθ_nn (fun z ↦ H u z s)).mp (hH.inLpTheta_right u hs0)
            exact ((hl1x.add hl1u).congr fun z ↦ by simp [Real.norm_eq_abs]).mul_left (w x u)
          · refine Summable.of_nonneg_of_le
              (fun u ↦ tsum_nonneg fun z ↦ mul_nonneg (hw.nonneg x u)
                (add_nonneg (mul_nonneg (abs_nonneg _) (hθ_nn z))
                  (mul_nonneg (abs_nonneg _) (hθ_nn z))))
              (fun u ↦ ?_) ((hw.summable x).mul_right (2 * M_H))
            have hl1u := (inLpTheta_one_iff hθ_nn (fun z ↦ H u z s)).mp (hH.inLpTheta_right u hs0)
            dsimp only
            rw [tsum_mul_left, Summable.tsum_add (hl1x.congr fun z ↦ by simp [Real.norm_eq_abs])
              (hl1u.congr fun z ↦ by simp [Real.norm_eq_abs])]
            have h_eq1 : (∑' z : V, |H x z s| * θ z) = lpThetaNorm θ 1 (fun z ↦ H x z s) := by
              rw [lpThetaNorm_one_eq_tsum hθ_nn]
              exact tsum_congr fun z ↦ by simp [Real.norm_eq_abs]
            have h_eq2 : (∑' z : V, |H u z s| * θ z) = lpThetaNorm θ 1 (fun z ↦ H u z s) := by
              rw [lpThetaNorm_one_eq_tsum hθ_nn]
              exact tsum_congr fun z ↦ by simp [Real.norm_eq_abs]
            rw [h_eq1, h_eq2]
            have hb1 := hM_H_spec x s hs
            have hb2 := hM_H_spec u s hs
            have hwu := hw.nonneg x u
            calc w x u * (lpThetaNorm θ 1 (fun z ↦ H x z s) + lpThetaNorm θ 1 (fun z ↦ H u z s))
                ≤ w x u * (M_H + M_H) := by gcongr
              _ = w x u * (2 * M_H) := by ring
        have h_prod_comm : Summable (Function.uncurry fun z u : V ↦
            w x u * (|H x z s| * θ z + |H u z s| * θ z)) :=
          (h_swap_sum.comp_injective (Equiv.prodComm V V).injective).congr fun _ ↦ rfl
        exact ((summable_prod_of_nonneg (fun p ↦ mul_nonneg (hw.nonneg x p.2)
          (add_nonneg (mul_nonneg (abs_nonneg _) (hθ_nn p.1))
            (mul_nonneg (abs_nonneg _) (hθ_nn p.1))))).mp h_prod_comm).2
    have h_dom_z : Summable (fun z : V ↦
        (θ x)⁻¹ * ∑' u : V, w x u * (|H x z s| * θ z + |H u z s| * θ z)) :=
      ((summable_prod_of_nonneg (fun p ↦ mul_nonneg (hw.nonneg x p.2)
        (add_nonneg (mul_nonneg (abs_nonneg _) (hθ_nn p.1))
          (mul_nonneg (abs_nonneg _) (hθ_nn p.1))))).mp h_prod).2.mul_left (θ x)⁻¹
    have hl1_lap := (inLpTheta_one_iff hθ_nn
      (fun z ↦ graphWeightLaplacian w θ (fun u ↦ H u z s) x)).mp (hH.laplacian_inLpTheta x hs0)
    refine (hl1_lap.tsum_le_tsum h_pt_z h_dom_z).trans ?_
    rw [tsum_mul_left, ← Summable.tsum_comm h_prod]
    have h_u_le : ∀ u : V,
        (∑' z : V, w x u * (|H x z s| * θ z + |H u z s| * θ z)) ≤ w x u * (2 * M_H) := by
      intro u
      have hl1u := (inLpTheta_one_iff hθ_nn (fun z ↦ H u z s)).mp (hH.inLpTheta_right u hs0)
      rw [tsum_mul_left, Summable.tsum_add (hl1x.congr fun z ↦ by simp [Real.norm_eq_abs])
        (hl1u.congr fun z ↦ by simp [Real.norm_eq_abs])]
      have h_eq1 : (∑' z : V, |H x z s| * θ z) = lpThetaNorm θ 1 (fun z ↦ H x z s) := by
        rw [lpThetaNorm_one_eq_tsum hθ_nn]; exact tsum_congr fun z ↦ by simp [Real.norm_eq_abs]
      have h_eq2 : (∑' z : V, |H u z s| * θ z) = lpThetaNorm θ 1 (fun z ↦ H u z s) := by
        rw [lpThetaNorm_one_eq_tsum hθ_nn]; exact tsum_congr fun z ↦ by simp [Real.norm_eq_abs]
      rw [h_eq1, h_eq2]
      have hb1 := hM_H_spec x s hs
      have hb2 := hM_H_spec u s hs
      have hwu := hw.nonneg x u
      calc w x u * (lpThetaNorm θ 1 (fun z ↦ H x z s) + lpThetaNorm θ 1 (fun z ↦ H u z s))
          ≤ w x u * (M_H + M_H) := by gcongr
        _ = w x u * (2 * M_H) := by ring
    have h_summ_u : Summable (fun u : V ↦
        ∑' z : V, w x u * (|H x z s| * θ z + |H u z s| * θ z)) :=
      Summable.of_nonneg_of_le (fun u ↦ tsum_nonneg fun z ↦
        mul_nonneg (hw.nonneg x u)
          (add_nonneg (mul_nonneg (abs_nonneg _) (hθ_nn z))
            (mul_nonneg (abs_nonneg _) (hθ_nn z))))
        h_u_le ((hw.summable x).mul_right (2 * M_H))
    calc (θ x)⁻¹ * ∑' u : V, ∑' z : V, w x u * (|H x z s| * θ z + |H u z s| * θ z)
        ≤ (θ x)⁻¹ * ∑' u : V, w x u * (2 * M_H) :=
          mul_le_mul_of_nonneg_left (h_summ_u.tsum_le_tsum h_u_le
            ((hw.summable x).mul_right (2 * M_H))) (inv_nonneg.mpr (hθ_nn x))
      _ = (WeightedGraph.weightedDegree w x / θ x) * (2 * M_H) := by
          rw [tsum_mul_right, ← WeightedGraph.weightedDegree_def]; ring
      _ ≤ M * (2 * M_H) :=
          mul_le_mul_of_nonneg_right (hbd.ratio_le x) (by positivity)
      _ = 2 * M * M_H := by ring
  have h_int1 : IntervalIntegrable
      (fun r : ℝ ↦ thetaInner θ (fun z ↦ graphWeightLaplacian w θ (fun u ↦ H u z (t - r)) x)
        (fun z ↦ f z y r)) MeasureTheory.volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le]
    refine MeasureTheory.Integrable.of_bound ?_ ((2 * M * M_H) * B_f) ?_
    · simp_rw [thetaInner_def]
      refine (AEMeasurable.tsum fun z ↦ ?_).aestronglyMeasurable
      have hcL : ContinuousOn (fun r : ℝ ↦ graphWeightLaplacian w θ (fun u ↦ H u z (t - r)) x)
          (Set.Ioo 0 t) := by
        have h_rw : (fun r : ℝ ↦ graphWeightLaplacian w θ (fun u ↦ H u z (t - r)) x) =
            fun r : ℝ ↦ heatOp w θ H x z (t - r) - deriv (fun τ ↦ H x z τ) (t - r) :=
          funext fun r ↦ by rw [heatOp_def]; ring
        rw [h_rw]
        exact ((hH.continuousOn_heatOp x z).comp (continuous_const.sub continuous_id).continuousOn
          (fun r hr ↦ by dsimp [Set.Ioi]; linarith [hr.2])).sub
          ((hH.continuousOn_deriv x z).comp (continuous_const.sub continuous_id).continuousOn
            (fun r hr ↦ by dsimp [Set.Ioi]; linarith [hr.2]))
      have hcf : ContinuousOn (fun r : ℝ ↦ f z y r) (Set.Ioo 0 t) :=
        (hf_cont z y).mono fun r hr ↦ hr.1
      exact (((hcL.mul hcf).mul continuousOn_const).aestronglyMeasurable
        measurableSet_Ioo).aemeasurable
    · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr
        (Filter.Eventually.of_forall fun r ⟨hr0, hrt⟩ ↦ ?_)
      rw [Real.norm_eq_abs, thetaInner_def]
      have hl1 := hH.laplacian_inLpTheta x (t := t - r) (by linarith)
      have htop := inLpTheta_top_of_bdd hθ (B := B_f) (fun z ↦ by
        rw [Real.norm_eq_abs]; exact hB_f_spec z y r ⟨hr0, by dsimp [t₀]; linarith⟩)
      have hbd : IsLaplacianBounded w θ M := inferInstance
      have hM_pos := hbd.bound_pos
      exact (abs_tsum_mul_theta_le hθ_nn hl1 htop).trans
        (mul_le_mul (h_lap_norm (t - r) ⟨by linarith, by dsimp [t₀]; linarith⟩)
          (lpThetaNorm_top_le hθ hB_f fun z ↦ by
            rw [Real.norm_eq_abs]; exact hB_f_spec z y r ⟨hr0, by dsimp [t₀]; linarith⟩)
          (lpThetaNorm_nonneg _ _ _) (by positivity))
  have h_int2 : IntervalIntegrable
      (fun r : ℝ ↦ thetaInner θ (fun z ↦ deriv (fun τ ↦ H x z τ) (t - r)) (fun z ↦ f z y r))
      MeasureTheory.volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le]
    refine MeasureTheory.Integrable.of_bound ?_ (M_d * B_f) ?_
    · simp_rw [thetaInner_def]
      refine (AEMeasurable.tsum fun z ↦ ?_).aestronglyMeasurable
      have hcD : ContinuousOn (fun r : ℝ ↦ deriv (fun τ ↦ H x z τ) (t - r)) (Set.Ioo 0 t) :=
        (hH.continuousOn_deriv x z).comp (continuous_const.sub continuous_id).continuousOn
          fun r hr ↦ by dsimp [Set.Ioi]; linarith [hr.2]
      have hcf : ContinuousOn (fun r : ℝ ↦ f z y r) (Set.Ioo 0 t) :=
        (hf_cont z y).mono fun r hr ↦ hr.1
      exact (((hcD.mul hcf).mul continuousOn_const).aestronglyMeasurable
        measurableSet_Ioo).aemeasurable
    · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr
        (Filter.Eventually.of_forall fun r ⟨hr0, hrt⟩ ↦ ?_)
      rw [Real.norm_eq_abs, thetaInner_def]
      have hl1 := hH.deriv_inLpTheta x (t := t - r) (by linarith)
      have htop := inLpTheta_top_of_bdd hθ (B := B_f) (fun z ↦ by
        rw [Real.norm_eq_abs]; exact hB_f_spec z y r ⟨hr0, by dsimp [t₀]; linarith⟩)
      exact (abs_tsum_mul_theta_le hθ_nn hl1 htop).trans
        (mul_le_mul (hM_d_spec (t - r) ⟨by linarith, by dsimp [t₀]; linarith⟩)
          (lpThetaNorm_top_le hθ hB_f fun z ↦ by
            rw [Real.norm_eq_abs]; exact hB_f_spec z y r ⟨hr0, by dsimp [t₀]; linarith⟩)
          (lpThetaNorm_nonneg _ _ _) hM_d)
  rw [← intervalIntegral.integral_add h_int1 h_int2]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ r : ℝ, r ≠ t := MeasureTheory.ae_iff.mpr (by simp)
  refine hne.mono fun r hr_ne hr_mem ↦ ?_
  rw [Set.uIoc_of_le ht.le] at hr_mem
  have hr0 : 0 < r := hr_mem.1
  have hrt : r < t := lt_of_le_of_ne hr_mem.2 hr_ne
  have h_sum1 : Summable (fun z : V ↦
      graphWeightLaplacian w θ (fun u ↦ H u z (t - r)) x * f z y r * θ z) :=
    summable_mul_theta_of_holder hθ_nn
      (hH.laplacian_inLpTheta x (t := t - r) (by linarith))
      (inLpTheta_top_of_bdd hθ (B := B_f) (fun z ↦ by
        rw [Real.norm_eq_abs]; exact hB_f_spec z y r ⟨hr0, by dsimp [t₀]; linarith⟩))
  have h_sum2 : Summable (fun z : V ↦
      deriv (fun τ ↦ H x z τ) (t - r) * f z y r * θ z) :=
    summable_mul_theta_of_holder hθ_nn
      (hH.deriv_inLpTheta x (t := t - r) (by linarith))
      (inLpTheta_top_of_bdd hθ (B := B_f) (fun z ↦ by
        rw [Real.norm_eq_abs]; exact hB_f_spec z y r ⟨hr0, by dsimp [t₀]; linarith⟩))
  rw [thetaInner_def, thetaInner_def, thetaInner_def, ← h_sum1.tsum_add h_sum2]
  refine tsum_congr fun z ↦ ?_
  rw [heatOp_def]; ring

end HeatOpConvolution

end Papers.arxiv_2404_11535
