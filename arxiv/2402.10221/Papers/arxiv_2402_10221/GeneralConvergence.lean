/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihan Zhu, Yanhao Zhang, Yong Xia,
   "Convergence Rate of Projected Subgradient Method with Time-varying Step-sizes",
   arXiv:2402.10221, https://arxiv.org/abs/2402.10221, DOI:
   https://doi.org/10.1007/s11590-024-02142-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10221.ProjectedSubgradient

import PaperLib.Optimization.FirstOrder.UniversalWeights

/-!
# Projected Subgradient Formulation and Parameterized Weighted Ergodic Convergence

This module formalizes the Euclidean constrained nonsmooth convex optimization problem
$\min_{x \in \mathcal{X}} f(x)$ on a compact convex subset $\mathcal{X} \subseteq \mathbb{R}^n$,
the classical projected subgradient (PSG) recurrence with explicit unprojected intermediate
iterates, the fixed-horizon constant step-size $R L / \sqrt{t}$ ergodic and best-iterate
convergence bounds, and the parameterized weighted ergodic convergence analysis for positive
nonincreasing step-size schedules with weight exponent $k \ge -1$.

## Main declarations

- `Papers.arxiv_2402_10221.isProjSubgradTraj_iff_exists_unprojected`: equivalence between
  `IsProjSubgradTraj` on compact convex `X ⊆ EuclideanSpace ℝ (Fin n)` and the two-step
  recurrence with explicit unprojected iterates `y (t + 1) = x t - η t • g t` and Euclidean
  distance minimization `x (t + 1) ∈ argmin_{z ∈ X} ‖z - y (t + 1)‖`.
- `Papers.arxiv_2402_10221.exists_isMinOn_and_isProjSubgradTraj_of_isCompact`: simultaneous
  existence of a constrained minimizer `x_star ∈ X`, a nonnegative bounding ball radius `R ≥ 0`
  with `X ⊆ Metric.closedBall x_star R`, and a `1`-indexed projected subgradient trajectory
  starting from any `x₁ ∈ X` whenever `hilbertSubdiff f` is nonempty and uniformly norm-bounded on
  `X`.
- `Papers.arxiv_2402_10221.psg_euclid_step_inner_eq_polar`: Euclidean subgradient step
  three-point polarization identity expressing `⟪g_s, x_s - x_star⟫_ℝ` in terms of
  `x_s - η_s • g_s`.
- `Papers.arxiv_2402_10221.psg_euclid_one_step_sub_le`: Euclidean projection contraction
  `‖x (s + 1) - x_star‖ ^ 2 ≤ ‖(x s - η s • g s) - x_star‖ ^ 2` and the fundamental one-step
  suboptimality inequality along a projected subgradient trajectory.
- `Papers.arxiv_2402_10221.psg_euclid_weighted_regret_le`: parameterized `1 / η s ^ k` weighted
  cumulative suboptimality bound over `s ∈ Finset.Icc 1 t` via Abel summation for `k ≥ -1` and
  positive nonincreasing step sizes.
- `Papers.arxiv_2402_10221.psg_euclid_weighted_ergodic_sub_le`,
  `Papers.arxiv_2402_10221.psg_euclid_weighted_ergodic_gap_bounds`: one-sided suboptimality and
  two-sided optimality-gap bounds for the `1 / η s ^ k` weighted ergodic iterate under positive
  nonincreasing step sizes and `k ≥ -1`.
- `Papers.arxiv_2402_10221.psg_euclid_constStepsize_ergodic_sub_le`,
  `Papers.arxiv_2402_10221.psg_euclid_constStepsize_ergodic_gap_bounds`: fixed-horizon constant
  step-size (`η_s = R / (L * √t)`) uniform ergodic convergence rate `R * L / √t` in one-sided
  and two-sided optimality-gap forms.
- `Papers.arxiv_2402_10221.psg_euclid_constStepsize_inf_sub_le`,
  `Papers.arxiv_2402_10221.psg_euclid_constStepsize_inf_gap_bounds`: fixed-horizon constant
  step-size best-iterate (`min_{1 ≤ s ≤ t} f (x s)`) convergence rate `R * L / √t` in one-sided
  and two-sided optimality-gap forms.

## Source correspondence

Formalizes Section 1 (excluding `\eqref{size2}` and Theorem 1 `\label{main}`) and Section 2
Theorem 2 of Zhihan Zhu, Yanhao Zhang, and Yong Xia, *Convergence Rate of Projected Subgradient
Method with Time-varying Step-sizes* (`main.tex`,
`arXiv:2402.10221`):

- Section 1 constrained problem setup (`x^* ∈ \mathrm{argmin}_{x ∈ \mathcal{X}} f(x)` on compact
  convex `\mathcal{X} ⊂ \mathbb{R}^n` inside `B(x^*, R)` with nonempty `L`-bounded
  subdifferentials) and two-line PSG recurrence:
  `Papers.arxiv_2402_10221.isProjSubgradTraj_iff_exists_unprojected`,
  `Papers.arxiv_2402_10221.exists_isMinOn_and_isProjSubgradTraj_of_isCompact`.
- Section 1 constant step-size schedule `\eqref{size1}`, optimal ergodic convergence rate
  `\eqref{rate1}`, and Footnote 1 (`\min_{s=1,\dots,t} f(x_s)` replacement):
  `Papers.arxiv_2402_10221.psg_euclid_constStepsize_ergodic_sub_le`,
  `Papers.arxiv_2402_10221.psg_euclid_constStepsize_ergodic_gap_bounds`,
  `Papers.arxiv_2402_10221.psg_euclid_constStepsize_inf_sub_le`,
  `Papers.arxiv_2402_10221.psg_euclid_constStepsize_inf_gap_bounds`.
- Section 2 proof of Theorem 2 — polarization identity `\eqref{eq1}`:
  `Papers.arxiv_2402_10221.psg_euclid_step_inner_eq_polar`.
- Section 2 proof of Theorem 2 — projection contraction and one-step subgradient inequality
  `\eqref{ineq1}`: `Papers.arxiv_2402_10221.psg_euclid_one_step_sub_le`.
- Section 2 proof of Theorem 2 — weighted summation and telescoping inequalities `\eqref{ineq2}`
  and `\eqref{ineq3}`: `Papers.arxiv_2402_10221.psg_euclid_weighted_regret_le`.
- Section 2 Theorem 2 (`\label{Convergence}`, Eq. `\eqref{bound}`):
  `Papers.arxiv_2402_10221.psg_euclid_weighted_ergodic_sub_le`,
  `Papers.arxiv_2402_10221.psg_euclid_weighted_ergodic_gap_bounds`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_10221

open Optimization Set BigOperators
open scoped InnerProductSpace

/-! ### Private Jensen helper -/

private lemma jensen_sub_le_general {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} {f : E → ℝ} (hf_conv : ConvexOn ℝ X f) {I : Finset ℕ} {w : ℕ → ℝ} {x : ℕ → E}
    (x_star : E) (hw : ∀ s ∈ I, 0 ≤ w s) (hW : 0 < ∑ s ∈ I, w s) (hx : ∀ s ∈ I, x s ∈ X) :
    f ((∑ s ∈ I, w s)⁻¹ • ∑ s ∈ I, w s • x s) - f x_star ≤
      (∑ s ∈ I, w s)⁻¹ * ∑ s ∈ I, w s * (f (x s) - f x_star) := by
  have hjensen : f (I.centerMass w x) ≤ I.centerMass w (f ∘ x) :=
    hf_conv.map_centerMass_le hw hW hx
  simp only [Finset.centerMass, Function.comp_apply, smul_eq_mul] at hjensen
  have hconst : (∑ s ∈ I, w s)⁻¹ * ∑ s ∈ I, w s * f x_star = f x_star := by
    rw [← Finset.sum_mul, inv_mul_cancel_left₀ hW.ne']
  have hsplit : (∑ s ∈ I, w s)⁻¹ * ∑ s ∈ I, w s * (f (x s) - f x_star) =
      (∑ s ∈ I, w s)⁻¹ * (∑ s ∈ I, w s * f (x s)) - f x_star := by
    simp only [mul_sub, Finset.sum_sub_distrib]; rw [hconst]
  linarith

/-! ### 1. Euclidean PSG formulation and existence on compact convex sets -/

section FormulationAndExistence

/-- On a compact convex set `X ⊆ EuclideanSpace ℝ (Fin n)`, `(x, g)` is a `1`-indexed projected
subgradient trajectory for `(X, f, η)` if and only if `x 1 ∈ X` and there exists an unprojected
iterate sequence `y` such that for every `t ≥ 1`, `y (t + 1) = x t - η t • g t`,
`g t ∈ hilbertSubdiff f (x t)`, `x (t + 1) ∈ X`, and `x (t + 1)` minimizes `z ↦ ‖z - y (t + 1)‖`
over `X`. -/
theorem isProjSubgradTraj_iff_exists_unprojected {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {η : ℕ → ℝ}
    {x g : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsProjSubgradTraj X f η x g ↔
      x 1 ∈ X ∧ ∃ y : ℕ → EuclideanSpace ℝ (Fin n), ∀ t ≥ 1,
        y (t + 1) = x t - η t • g t ∧ g t ∈ hilbertSubdiff f (x t) ∧
          x (t + 1) ∈ X ∧ IsMinOn (fun z ↦ ‖z - y (t + 1)‖) X (x (t + 1)) := by
  rw [isProjSubgradTraj_iff_isMinOn_norm_sub hX_comp.isClosed hX_conv]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨y, hy⟩ s hs ↦ ?_⟩
  · refine ⟨fun k ↦ x (k - 1) - η (k - 1) • g (k - 1), fun t ht ↦ ?_⟩
    obtain ⟨hg, hx_mem, hmin⟩ := h t ht
    exact ⟨rfl, hg, hx_mem, hmin⟩
  · obtain ⟨hy_eq, hg, hx_mem, hmin⟩ := hy s hs
    rw [hy_eq] at hmin
    exact ⟨hg, hx_mem, hmin⟩

/-- If `X ⊆ EuclideanSpace ℝ (Fin n)` is compact and convex, `x₁ ∈ X`, and `hilbertSubdiff f z` is
nonempty and uniformly bounded in norm by `L` at every `z ∈ X`, then `f` attains a minimum on `X`
at some `x_star ∈ X`, `X` is contained in `Metric.closedBall x_star R` for some `R ≥ 0`, and for
any step-size schedule `η : ℕ → ℝ` there exists a `1`-indexed projected subgradient trajectory
`(x, g)` starting at `x 1 = x₁`. -/
theorem exists_isMinOn_and_isProjSubgradTraj_of_isCompact {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    {x₁ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ X)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (η : ℕ → ℝ)
    (hne : ∀ z ∈ X, (hilbertSubdiff f z).Nonempty)
    (hf_lip : ∀ z ∈ X, ∀ v ∈ hilbertSubdiff f z, ‖v‖ ≤ L) :
    ∃ (x_star : EuclideanSpace ℝ (Fin n)) (R : ℝ) (x g : ℕ → EuclideanSpace ℝ (Fin n)),
      x_star ∈ X ∧ IsMinOn f X x_star ∧ 0 ≤ R ∧ X ⊆ Metric.closedBall x_star R ∧
        x 1 = x₁ ∧ IsProjSubgradTraj X f η x g := by
  have hcont : ContinuousOn f X := by
    rw [Metric.continuousOn_iff]
    intro z hz ε hε
    set M := max L 1
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right L 1)
    refine ⟨ε / M, div_pos hε hM_pos, fun y hy hyd ↦ ?_⟩
    rw [Real.dist_eq]
    calc |f y - f z|
        ≤ L * ‖y - z‖ := abs_sub_le_of_forall_mem_hilbertSubdiff_norm_le hne hf_lip hy hz
      _ = L * dist y z := by rw [dist_eq_norm]
      _ ≤ M * dist y z := mul_le_mul_of_nonneg_right (le_max_left L 1) dist_nonneg
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hyd hM_pos
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  obtain ⟨x_star, hx_star, hx_min⟩ := hX_comp.exists_isMinOn ⟨x₁, hx₁⟩ hcont
  obtain ⟨R₀, hXR₀⟩ := hX_comp.isBounded.subset_closedBall x_star
  obtain ⟨x, g, hx1, hPSG⟩ := exists_isProjSubgradTraj hX_comp.isClosed hX_conv η hx₁ hne
  exact ⟨x_star, max R₀ 0, x, g, hx_star, hx_min, le_max_right R₀ 0,
    hXR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0)), hx1, hPSG⟩

end FormulationAndExistence

/-! ### 2. Polarization, one-step subgradient inequality, and weighted ergodic convergence -/

section WeightedErgodicConvergence

/-- Three-point Euclidean polarization identity for an unprojected subgradient step
`x_s - η_s • g_s` with nonzero step size `η_s ≠ 0`. -/
theorem psg_euclid_step_inner_eq_polar {n : ℕ} {η_s : ℝ} (hη : η_s ≠ 0)
    (x_s g_s x_star : EuclideanSpace ℝ (Fin n)) :
    ⟪g_s, x_s - x_star⟫_ℝ =
      (‖x_s - (x_s - η_s • g_s)‖ ^ 2 + ‖x_s - x_star‖ ^ 2 -
        ‖(x_s - η_s • g_s) - x_star‖ ^ 2) / (2 * η_s) := by
  set y := x_s - η_s • g_s
  have hg_eq : g_s = (1 / η_s) • (x_s - y) := by
    dsimp [y]
    rw [sub_sub_cancel, smul_smul, one_div_mul_cancel hη, one_smul]
  rw [hg_eq, real_inner_smul_left, eq_div_iff (mul_ne_zero two_ne_zero hη)]
  have hmul :
      (1 / η_s) * ⟪x_s - y, x_s - x_star⟫_ℝ * (2 * η_s) = 2 * ⟪x_s - y, x_s - x_star⟫_ℝ := by
    field_simp [hη]
  have hexp : ‖y - x_star‖ ^ 2 = ‖x_s - x_star‖ ^ 2 - 2 * ⟪x_s - x_star, x_s - y⟫_ℝ +
      ‖x_s - y‖ ^ 2 := by
    rw [show y - x_star = (x_s - x_star) - (x_s - y) by abel, norm_sub_sq_real]
  rw [real_inner_comm] at hexp; linarith

/-- Along any `1`-indexed projected subgradient trajectory on `X ⊆ EuclideanSpace ℝ (Fin n)`,
for every `x_star ∈ X` and step `s ≥ 1` with `‖g s‖ ≤ L` and `0 < η s`, the metric projection step
contracts squared Euclidean distance to `x_star` and bounds `f (x s) - f x_star` by the scaled
squared-distance drop plus `η s / 2 * L ^ 2`. -/
theorem psg_euclid_one_step_sub_le {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x_star : EuclideanSpace ℝ (Fin n)} (hx_star : x_star ∈ X)
    {L : ℝ} {η : ℕ → ℝ} {x g : ℕ → EuclideanSpace ℝ (Fin n)} (hPSG : IsProjSubgradTraj X f η x g)
    {s : ℕ} (hs : 1 ≤ s) (hL : ‖g s‖ ≤ L) (hη : 0 < η s) :
    ‖x (s + 1) - x_star‖ ^ 2 ≤ ‖(x s - η s • g s) - x_star‖ ^ 2 ∧
      f (x s) - f x_star ≤
        (‖x s - x_star‖ ^ 2 - ‖x (s + 1) - x_star‖ ^ 2) / (2 * η s) + η s / 2 * L ^ 2 := by
  set y_s := x s - η s • g s
  have hproj_dist : ‖x (s + 1) - x_star‖ ≤ ‖y_s - x_star‖ := by
    have hlip := (lipschitzWith_one_metricProj X).dist_le_mul y_s x_star
    rw [metricProj_eq_self hx_star, NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      ← projSubgradStep_def, ← hPSG.step_eq hs] at hlip
    exact hlip
  have hproj_sq : ‖x (s + 1) - x_star‖ ^ 2 ≤ ‖y_s - x_star‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hproj_dist 2
  refine ⟨hproj_sq, ?_⟩
  have hsub : f (x s) + ⟪g s, x_star - x s⟫_ℝ ≤ f x_star :=
    mem_hilbertSubdiff_iff.mp (hPSG.subgrad_mem hs) x_star
  have hinner_neg : -⟪g s, x_star - x s⟫_ℝ = ⟪g s, x s - x_star⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  have hpolar := psg_euclid_step_inner_eq_polar hη.ne' (x s) (g s) x_star
  have hstep_norm : ‖x s - y_s‖ ^ 2 = η s ^ 2 * ‖g s‖ ^ 2 := by
    dsimp [y_s]; rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hη, mul_pow]
  have hg_sq : ‖g s‖ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hL 2
  calc f (x s) - f x_star ≤ -⟪g s, x_star - x s⟫_ℝ := by linarith
    _ = ⟪g s, x s - x_star⟫_ℝ := hinner_neg
    _ = (‖x s - x_star‖ ^ 2 - ‖y_s - x_star‖ ^ 2) / (2 * η s) +
          (η s ^ 2 * ‖g s‖ ^ 2) / (2 * η s) := by rw [hpolar, hstep_norm]; ring
    _ = (‖x s - x_star‖ ^ 2 - ‖y_s - x_star‖ ^ 2) / (2 * η s) + η s / 2 * ‖g s‖ ^ 2 := by
          congr 1; field_simp [hη.ne']
    _ ≤ (‖x s - x_star‖ ^ 2 - ‖x (s + 1) - x_star‖ ^ 2) / (2 * η s) + η s / 2 * L ^ 2 :=
          add_le_add (div_le_div_of_nonneg_right (by linarith) (by linarith))
            (mul_le_mul_of_nonneg_left hg_sq (by linarith))

/-- Weighted cumulative suboptimality bound over `Finset.Icc 1 t` (`1 ≤ t`) along a projected
subgradient trajectory on compact convex `X ⊆ EuclideanSpace ℝ (Fin n)` contained in
`Metric.closedBall x_star R`, with subgradients bounded in norm by `L`, weight exponent `-1 ≤ k`,
and positive nonincreasing step sizes on `Set.Icc 1 t`. -/
theorem psg_euclid_weighted_regret_le {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x_star : EuclideanSpace ℝ (Fin n)} (hx_star : x_star ∈ X)
    {R : ℝ} (hXR : X ⊆ Metric.closedBall x_star R) {L : ℝ}
    {η : ℕ → ℝ} {x g : ℕ → EuclideanSpace ℝ (Fin n)} (hPSG : IsProjSubgradTraj X f η x g)
    (hf_lip : ∀ z ∈ X, ∀ v ∈ hilbertSubdiff f z, ‖v‖ ≤ L)
    {k : ℝ} (hk : -1 ≤ k) {t : ℕ} (ht : 1 ≤ t)
    (hη_pos : ∀ s ∈ Finset.Icc 1 t, 0 < η s) (hη_anti : AntitoneOn η (Set.Icc 1 t)) :
    ∑ s ∈ Finset.Icc 1 t, (1 / η s ^ k) * (f (x s) - f x_star) ≤
      R ^ 2 / (2 * η t ^ (k + 1)) + ∑ s ∈ Finset.Icc 1 t, L ^ 2 / (2 * η s ^ (k - 1)) := by
  set I := Finset.Icc 1 t
  set a : ℕ → ℝ := fun s ↦ 1 / (2 * η s ^ (k + 1))
  set d : ℕ → ℝ := fun m ↦ ‖x (m + 1) - x_star‖ ^ 2
  have hk1_nn : 0 ≤ k + 1 := neg_le_iff_add_nonneg.mp hk
  have h1_mem : 1 ∈ I := Finset.mem_Icc.mpr ⟨le_rfl, ht⟩
  have ha1_nn : 0 ≤ a 1 :=
    (div_pos one_pos (mul_pos two_pos (Real.rpow_pos_of_pos (hη_pos 1 h1_mem) (k + 1)))).le
  have ha_mono : ∀ i, 1 ≤ i → i < t → a i ≤ a (i + 1) := fun i hi hit ↦ by
    have hηv : 0 < η (i + 1) := hη_pos (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    exact div_le_div_of_nonneg_left zero_le_one
      (mul_pos two_pos (Real.rpow_pos_of_pos hηv (k + 1)))
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hηv.le (hη_anti ⟨hi, hit.le⟩ ⟨by omega, by omega⟩ (Nat.le_succ i))
          hk1_nn) zero_le_two)
  have hd_bdd : ∀ i < t, d i ≤ R ^ 2 := fun i hit ↦ by
    have hdist : ‖x (i + 1) - x_star‖ ≤ R := by
      simpa only [dist_eq_norm] using Metric.mem_closedBall.mp
        (hXR (hPSG.mem hX_comp.isClosed hX_conv (by omega : 1 ≤ i + 1)))
    exact pow_le_pow_left₀ (norm_nonneg _) hdist 2
  have hterm : ∀ s ∈ I, (1 / η s ^ k) * (f (x s) - f x_star) ≤
      a s * (d (s - 1) - d s) + L ^ 2 / (2 * η s ^ (k - 1)) := fun s hs ↦ by
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hηs : 0 < η s := hη_pos s hs
    have hstep := (psg_euclid_one_step_sub_le hx_star hPSG hs1
      (hf_lip (x s) (hPSG.mem hX_comp.isClosed hX_conv hs1) (g s) (hPSG.subgrad_mem hs1)) hηs).2
    have hw_nn : 0 ≤ 1 / η s ^ k := (div_pos one_pos (Real.rpow_pos_of_pos hηs k)).le
    have hmul := mul_le_mul_of_nonneg_left hstep hw_nn
    have hηk_ne : η s ^ k ≠ 0 := (Real.rpow_pos_of_pos hηs k).ne'
    have hfirst : (1 / η s ^ k) * ((d (s - 1) - d s) / (2 * η s)) = a s * (d (s - 1) - d s) := by
      dsimp [a]
      rw [Real.rpow_add_one hηs.ne' k]
      field_simp [hηs.ne', hηk_ne]
    have hsecond : (1 / η s ^ k) * (η s / 2 * L ^ 2) = L ^ 2 / (2 * η s ^ (k - 1)) := by
      rw [Real.rpow_sub_one hηs.ne' k]
      field_simp [hηs.ne', hηk_ne]
    have hd_prev : d (s - 1) = ‖x s - x_star‖ ^ 2 := by
      dsimp [d]; rw [Nat.sub_add_cancel hs1]
    rw [← hd_prev] at hmul
    linarith
  have habel := sum_Icc_mul_sub_le_of_bdd ha1_nn ha_mono (sq_nonneg _) hd_bdd ht
  calc ∑ s ∈ I, (1 / η s ^ k) * (f (x s) - f x_star)
      ≤ ∑ s ∈ I, (a s * (d (s - 1) - d s) + L ^ 2 / (2 * η s ^ (k - 1))) :=
        Finset.sum_le_sum hterm
    _ = (∑ s ∈ I, a s * (d (s - 1) - d s)) + ∑ s ∈ I, L ^ 2 / (2 * η s ^ (k - 1)) :=
        Finset.sum_add_distrib
    _ ≤ a t * R ^ 2 + ∑ s ∈ I, L ^ 2 / (2 * η s ^ (k - 1)) :=
        add_le_add_left habel _
    _ = R ^ 2 / (2 * η t ^ (k + 1)) + ∑ s ∈ I, L ^ 2 / (2 * η s ^ (k - 1)) := by
        dsimp [a]; ring

/-- Parameterized weighted ergodic convergence bound for the projected subgradient method on a
compact convex set `X ⊆ EuclideanSpace ℝ (Fin n)` contained in `Metric.closedBall x_star R`, for
convex `f` on `X` with subgradients bounded in norm by `L`, weight exponent `-1 ≤ k`, horizon
`1 ≤ t`, and positive nonincreasing step sizes `η` on `Set.Icc 1 t`. -/
theorem psg_euclid_weighted_ergodic_sub_le {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_conv : ConvexOn ℝ X f)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_star : x_star ∈ X)
    {R : ℝ} (hXR : X ⊆ Metric.closedBall x_star R) {L : ℝ}
    {η : ℕ → ℝ} {x g : ℕ → EuclideanSpace ℝ (Fin n)} (hPSG : IsProjSubgradTraj X f η x g)
    (hf_lip : ∀ z ∈ X, ∀ v ∈ hilbertSubdiff f z, ‖v‖ ≤ L)
    {k : ℝ} (hk : -1 ≤ k) {t : ℕ} (ht : 1 ≤ t)
    (hη_pos : ∀ s ∈ Finset.Icc 1 t, 0 < η s) (hη_anti : AntitoneOn η (Set.Icc 1 t)) :
    f ((∑ s ∈ Finset.Icc 1 t, 1 / η s ^ k)⁻¹ • ∑ s ∈ Finset.Icc 1 t, (1 / η s ^ k) • x s) -
        f x_star ≤
      (R ^ 2 / η t ^ (k + 1) + L ^ 2 * ∑ s ∈ Finset.Icc 1 t, 1 / η s ^ (k - 1)) /
        (2 * ∑ s ∈ Finset.Icc 1 t, 1 / η s ^ k) := by
  set I := Finset.Icc 1 t
  set w : ℕ → ℝ := fun s ↦ 1 / η s ^ k
  have hw_pos : ∀ s ∈ I, 0 < w s := fun s hs ↦
    div_pos one_pos (Real.rpow_pos_of_pos (hη_pos s hs) k)
  have hW_pos : 0 < ∑ s ∈ I, w s :=
    Finset.sum_pos hw_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩⟩
  have hj := jensen_sub_le_general hf_conv x_star (fun s hs ↦ (hw_pos s hs).le) hW_pos
    (fun s hs ↦ hPSG.mem hX_comp.isClosed hX_conv (Finset.mem_Icc.mp hs).1)
  have hreg := psg_euclid_weighted_regret_le hX_comp hX_conv hx_star hXR hPSG hf_lip hk ht
    hη_pos hη_anti
  have hsum_rhs : R ^ 2 / (2 * η t ^ (k + 1)) + ∑ s ∈ I, L ^ 2 / (2 * η s ^ (k - 1)) =
      (R ^ 2 / η t ^ (k + 1) + L ^ 2 * ∑ s ∈ I, 1 / η s ^ (k - 1)) / 2 := by
    rw [Finset.mul_sum, add_div, Finset.sum_div]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun s _ ↦ ?_; ring
  refine le_trans hj ?_
  calc (∑ s ∈ I, w s)⁻¹ * ∑ s ∈ I, w s * (f (x s) - f x_star)
      ≤ (∑ s ∈ I, w s)⁻¹ *
          ((R ^ 2 / η t ^ (k + 1) + L ^ 2 * ∑ s ∈ I, 1 / η s ^ (k - 1)) / 2) :=
        mul_le_mul_of_nonneg_left (hsum_rhs ▸ hreg) (inv_nonneg.mpr hW_pos.le)
    _ = (R ^ 2 / η t ^ (k + 1) + L ^ 2 * ∑ s ∈ I, 1 / η s ^ (k - 1)) / (2 * ∑ s ∈ I, w s) := by
        field_simp [hW_pos.ne']

/-- Two-sided optimality-gap bounds for the `1 / η s ^ k` weighted ergodic iterate on compact
convex `X ⊆ EuclideanSpace ℝ (Fin n)` when `x_star ∈ X` minimizes `f` over `X`. -/
theorem psg_euclid_weighted_ergodic_gap_bounds {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_conv : ConvexOn ℝ X f)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_star : x_star ∈ X) (hx_min : IsMinOn f X x_star)
    {R : ℝ} (hXR : X ⊆ Metric.closedBall x_star R) {L : ℝ}
    {η : ℕ → ℝ} {x g : ℕ → EuclideanSpace ℝ (Fin n)} (hPSG : IsProjSubgradTraj X f η x g)
    (hf_lip : ∀ z ∈ X, ∀ v ∈ hilbertSubdiff f z, ‖v‖ ≤ L)
    {k : ℝ} (hk : -1 ≤ k) {t : ℕ} (ht : 1 ≤ t)
    (hη_pos : ∀ s ∈ Finset.Icc 1 t, 0 < η s) (hη_anti : AntitoneOn η (Set.Icc 1 t)) :
    0 ≤ f ((∑ s ∈ Finset.Icc 1 t, 1 / η s ^ k)⁻¹ • ∑ s ∈ Finset.Icc 1 t, (1 / η s ^ k) • x s) -
        f x_star ∧
      f ((∑ s ∈ Finset.Icc 1 t, 1 / η s ^ k)⁻¹ • ∑ s ∈ Finset.Icc 1 t, (1 / η s ^ k) • x s) -
          f x_star ≤
        (R ^ 2 / η t ^ (k + 1) + L ^ 2 * ∑ s ∈ Finset.Icc 1 t, 1 / η s ^ (k - 1)) /
          (2 * ∑ s ∈ Finset.Icc 1 t, 1 / η s ^ k) := by
  set I := Finset.Icc 1 t
  set w : ℕ → ℝ := fun s ↦ 1 / η s ^ k
  have hw_pos : ∀ s ∈ I, 0 < w s := fun s hs ↦
    div_pos one_pos (Real.rpow_pos_of_pos (hη_pos s hs) k)
  have hx_bar_mem : I.centerMass w x ∈ X :=
    hX_conv.centerMass_mem (fun s hs ↦ (hw_pos s hs).le)
      (Finset.sum_pos hw_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩⟩)
      (fun s hs ↦ hPSG.mem hX_comp.isClosed hX_conv (Finset.mem_Icc.mp hs).1)
  exact ⟨sub_nonneg.mpr (hx_min hx_bar_mem),
    psg_euclid_weighted_ergodic_sub_le hX_comp hX_conv hf_conv hx_star hXR hPSG hf_lip hk ht
      hη_pos hη_anti⟩

end WeightedErgodicConvergence

/-! ### 3. Fixed-horizon constant step-size ergodic and best-iterate rates -/

section ConstantStepsizeRates

private lemma constStepsize_avg_sub_le {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x_star : EuclideanSpace ℝ (Fin n)} (hx_star : x_star ∈ X)
    {R L : ℝ} (hXR : X ⊆ Metric.closedBall x_star R) {t : ℕ} (ht : 1 ≤ t)
    {x g : ℕ → EuclideanSpace ℝ (Fin n)}
    (hPSG : IsProjSubgradTraj X f (psgConstStepsize R L t) x g)
    (hf_lip : ∀ z ∈ X, ∀ v ∈ hilbertSubdiff f z, ‖v‖ ≤ L) :
    (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t, (f (x s) - f x_star) ≤ R * L / Real.sqrt t := by
  set I := Finset.Icc 1 t
  have hR_nn : 0 ≤ R := by simpa [dist_self] using Metric.mem_closedBall.mp (hXR hx_star)
  have hL_nn : 0 ≤ L :=
    le_trans (norm_nonneg (g 1)) (hf_lip (x 1) hPSG.mem_one (g 1) (hPSG.subgrad_mem le_rfl))
  rcases hR_nn.eq_or_lt with rfl | hR_pos
  · have h0 : ∀ s ∈ I, f (x s) - f x_star = 0 := fun s hs ↦ by
      rw [dist_le_zero.mp (Metric.mem_closedBall.mp
        (hXR (hPSG.mem hX_comp.isClosed hX_conv (Finset.mem_Icc.mp hs).1))), sub_self]
    rw [Finset.sum_eq_zero h0, mul_zero, zero_mul, zero_div]
  · rcases hL_nn.eq_or_lt with rfl | hL_pos
    · have hnp : ∀ s ∈ I, f (x s) - f x_star ≤ 0 := fun s hs ↦ by
        have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
        have hgs : g s ∈ hilbertSubdiff f (x s) := hPSG.subgrad_mem hs1
        have hg0 : g s = 0 :=
          norm_le_zero_iff.mp (hf_lip (x s) (hPSG.mem hX_comp.isClosed hX_conv hs1) (g s) hgs)
        have hsub := mem_hilbertSubdiff_iff.mp hgs x_star
        rw [hg0, inner_zero_left, add_zero] at hsub; linarith
      rw [mul_zero, zero_div]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg t))
        (Finset.sum_nonpos hnp)
    · have hreg := psg_euclid_weighted_regret_le hX_comp hX_conv hx_star hXR hPSG hf_lip
        (by norm_num : (-1 : ℝ) ≤ 0) ht (fun s _ ↦ psgConstStepsize_pos hR_pos hL_pos ht s)
        (antitoneOn_psgConstStepsize R L t (Set.Icc 1 t))
      have hcard : (I.card : ℝ) = t := by simp only [I, Nat.card_Icc, show t + 1 - 1 = t by omega]
      have hsf : ∑ s ∈ I, (1 / (psgConstStepsize R L t s) ^ (0 : ℝ)) * (f (x s) - f x_star) =
          ∑ s ∈ I, (f (x s) - f x_star) := by simp [Real.rpow_zero]
      have hwm1 : ∑ s ∈ I, L ^ 2 / (2 * (psgConstStepsize R L t s) ^ ((0 : ℝ) - 1)) =
          ∑ s ∈ I, (L ^ 2 / 2) * psgConstStepsize R L t s :=
        Finset.sum_congr rfl fun s _ ↦ by
          rw [zero_sub, Real.rpow_neg_one, div_mul_eq_div_div, div_inv_eq_mul]
      rw [hsf, hwm1, zero_add, Real.rpow_one] at hreg
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
      have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
      have hrhs : R ^ 2 / (2 * psgConstStepsize R L t t) +
          ∑ s ∈ I, (L ^ 2 / 2) * psgConstStepsize R L t s = R * L * Real.sqrt t := by
        simp only [psgConstStepsize_apply, Finset.sum_const, nsmul_eq_mul, hcard]
        field_simp [hR_pos.ne', hL_pos.ne', hsq_pos.ne']
        nlinarith [Real.mul_self_sqrt ht_pos.le]
      rw [hrhs] at hreg
      calc (t : ℝ)⁻¹ * ∑ s ∈ I, (f (x s) - f x_star)
          ≤ (t : ℝ)⁻¹ * (R * L * Real.sqrt t) :=
            mul_le_mul_of_nonneg_left hreg (inv_nonneg.mpr ht_pos.le)
        _ = R * L / Real.sqrt t := by
            field_simp [ht_pos.ne', hsq_pos.ne']
            rw [Real.sq_sqrt ht_pos.le]

/-- Under the fixed-horizon constant step size `psgConstStepsize R L t` (`s ↦ R / (L * √t)`), the
uniform ergodic average over `Finset.Icc 1 t` (`1 ≤ t`) on compact convex
`X ⊆ EuclideanSpace ℝ (Fin n)` satisfies `f x̄ - f x_star ≤ R * L / √t` for convex `f` on `X` with
subgradients bounded in norm by `L`. -/
theorem psg_euclid_constStepsize_ergodic_sub_le {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_conv : ConvexOn ℝ X f)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_star : x_star ∈ X)
    {R L : ℝ} (hXR : X ⊆ Metric.closedBall x_star R) {t : ℕ} (ht : 1 ≤ t)
    {x g : ℕ → EuclideanSpace ℝ (Fin n)}
    (hPSG : IsProjSubgradTraj X f (psgConstStepsize R L t) x g)
    (hf_lip : ∀ z ∈ X, ∀ v ∈ hilbertSubdiff f z, ‖v‖ ≤ L) :
    f ((t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, x s) - f x_star ≤ R * L / Real.sqrt t := by
  set I := Finset.Icc 1 t
  have hcard : (I.card : ℝ) = t := by simp only [I, Nat.card_Icc, show t + 1 - 1 = t by omega]
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
  have hj := jensen_sub_le_general hf_conv (I := I) (w := fun _ ↦ (1 : ℝ)) (x := x) x_star
    (fun _ _ ↦ zero_le_one) (by simp [hcard, ht_pos])
    (fun s hs ↦ hPSG.mem hX_comp.isClosed hX_conv (Finset.mem_Icc.mp hs).1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_smul, one_mul, hcard] at hj
  simpa only [one_mul] using le_trans hj
    (constStepsize_avg_sub_le hX_comp hX_conv hx_star hXR ht hPSG hf_lip)

/-- Two-sided optimality-gap bounds `0 ≤ f x̄ - f x_star ≤ R * L / √t` for the uniform ergodic
average under `psgConstStepsize R L t` when `x_star ∈ X` minimizes `f` over compact convex `X`. -/
theorem psg_euclid_constStepsize_ergodic_gap_bounds {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_conv : ConvexOn ℝ X f)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_star : x_star ∈ X) (hx_min : IsMinOn f X x_star)
    {R L : ℝ} (hXR : X ⊆ Metric.closedBall x_star R) {t : ℕ} (ht : 1 ≤ t)
    {x g : ℕ → EuclideanSpace ℝ (Fin n)}
    (hPSG : IsProjSubgradTraj X f (psgConstStepsize R L t) x g)
    (hf_lip : ∀ z ∈ X, ∀ v ∈ hilbertSubdiff f z, ‖v‖ ≤ L) :
    0 ≤ f ((t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, x s) - f x_star ∧
      f ((t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, x s) - f x_star ≤ R * L / Real.sqrt t := by
  set I := Finset.Icc 1 t
  have hcard : (I.card : ℝ) = t := by simp only [I, Nat.card_Icc, show t + 1 - 1 = t by omega]
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
  have hx_avg_mem : I.centerMass (fun _ ↦ (1 : ℝ)) x ∈ X :=
    hX_conv.centerMass_mem (fun _ _ ↦ zero_le_one)
      (by simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]; exact ht_pos)
      (fun s hs ↦ hPSG.mem hX_comp.isClosed hX_conv (Finset.mem_Icc.mp hs).1)
  simp only [Finset.centerMass, Finset.sum_const, nsmul_eq_mul, mul_one, one_smul, hcard]
    at hx_avg_mem
  exact ⟨sub_nonneg.mpr (hx_min hx_avg_mem),
    psg_euclid_constStepsize_ergodic_sub_le hX_comp hX_conv hf_conv hx_star hXR ht hPSG hf_lip⟩

/-- Under the fixed-horizon constant step size `psgConstStepsize R L t`, the best objective value
among iterates `s ∈ Finset.Icc 1 t` (`1 ≤ t`) on compact convex `X ⊆ EuclideanSpace ℝ (Fin n)`
satisfies `(min_{1 ≤ s ≤ t} f (x s)) - f x_star ≤ R * L / √t` whenever subgradients on `X` are
bounded in norm by `L`. -/
theorem psg_euclid_constStepsize_inf_sub_le {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_star : x_star ∈ X)
    {R L : ℝ} (hXR : X ⊆ Metric.closedBall x_star R) {t : ℕ} (ht : 1 ≤ t)
    {x g : ℕ → EuclideanSpace ℝ (Fin n)}
    (hPSG : IsProjSubgradTraj X f (psgConstStepsize R L t) x g)
    (hf_lip : ∀ z ∈ X, ∀ v ∈ hilbertSubdiff f z, ‖v‖ ≤ L) :
    (Finset.Icc 1 t).inf' (Finset.nonempty_Icc.mpr ht) (fun s ↦ f (x s)) - f x_star ≤
      R * L / Real.sqrt t := by
  set I := Finset.Icc 1 t; set m := I.inf' (Finset.nonempty_Icc.mpr ht) (fun s ↦ f (x s))
  have hcard : (I.card : ℝ) = t := by simp only [I, Nat.card_Icc, show t + 1 - 1 = t by omega]
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
  have hsum_ge : (t : ℝ) * (m - f x_star) ≤ ∑ s ∈ I, (f (x s) - f x_star) := by
    calc (t : ℝ) * (m - f x_star) = ∑ _s ∈ I, (m - f x_star) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ s ∈ I, (f (x s) - f x_star) :=
          Finset.sum_le_sum fun s hs ↦ sub_le_sub_right (Finset.inf'_le _ hs) _
  have hinf_le : m - f x_star ≤ (t : ℝ)⁻¹ * ∑ s ∈ I, (f (x s) - f x_star) := by
    calc m - f x_star = (t : ℝ)⁻¹ * ((t : ℝ) * (m - f x_star)) := by field_simp [ht_pos.ne']
      _ ≤ (t : ℝ)⁻¹ * ∑ s ∈ I, (f (x s) - f x_star) :=
          mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr ht_pos.le)
  exact le_trans hinf_le (constStepsize_avg_sub_le hX_comp hX_conv hx_star hXR ht hPSG hf_lip)

/-- Two-sided optimality-gap bounds `0 ≤ (min_{1 ≤ s ≤ t} f (x s)) - f x_star ≤ R * L / √t` under
`psgConstStepsize R L t` when `x_star ∈ X` minimizes `f` over compact convex `X`. -/
theorem psg_euclid_constStepsize_inf_gap_bounds {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_star : x_star ∈ X) (hx_min : IsMinOn f X x_star)
    {R L : ℝ} (hXR : X ⊆ Metric.closedBall x_star R) {t : ℕ} (ht : 1 ≤ t)
    {x g : ℕ → EuclideanSpace ℝ (Fin n)}
    (hPSG : IsProjSubgradTraj X f (psgConstStepsize R L t) x g)
    (hf_lip : ∀ z ∈ X, ∀ v ∈ hilbertSubdiff f z, ‖v‖ ≤ L) :
    0 ≤ (Finset.Icc 1 t).inf' (Finset.nonempty_Icc.mpr ht) (fun s ↦ f (x s)) - f x_star ∧
      (Finset.Icc 1 t).inf' (Finset.nonempty_Icc.mpr ht) (fun s ↦ f (x s)) - f x_star ≤
        R * L / Real.sqrt t := by
  have hle_inf : f x_star ≤
      (Finset.Icc 1 t).inf' (Finset.nonempty_Icc.mpr ht) (fun s ↦ f (x s)) :=
    Finset.le_inf' _ _ fun s hs ↦
      hx_min (hPSG.mem hX_comp.isClosed hX_conv (Finset.mem_Icc.mp hs).1)
  exact ⟨sub_nonneg.mpr hle_inf,
    psg_euclid_constStepsize_inf_sub_le hX_comp hX_conv hx_star hXR ht hPSG hf_lip⟩

end ConstantStepsizeRates

end Papers.arxiv_2402_10221

end
end
