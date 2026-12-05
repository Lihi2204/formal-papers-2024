module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bergamaschi, Andrea Cristofari,
   Vyacheslav Kungurtsev, Francesco Rinaldi, "Probabilistic Iterative Hard Thresholding for
   Sparse Learning", arXiv:2409.01413, https://arxiv.org/abs/2409.01413. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01413.AlgorithmAccuracy

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# PIHT Single-Step Descent, Subspace-Clipped Acceptance, and Benchmarks

This module formalizes the deterministic single-step descent lemmas (Lemma 2, Lemma 3 bounds),
subspace-clipped trial points, step acceptance guarantees (Lemma 4 and Lemma 5), and concrete
`Fin 2` non-vacuity benchmarks for Probabilistic Iterative Hard Thresholding (PIHT) in Lean with
standard axioms. The underlying operators (`clippedStepScale`, `pihtClippedPoint`,
`pseudoHardThreshold`, `pihtTrialPoint`, `linearModel`, `predictedDecrease`) and accuracy/update
definitions (`IsFuncEstimateAccurate`, `IsModelAccurate`, `IsFirstOrderAccurate`,
`IsAcceptedLiteral`, `IsAcceptedModel`, `nextRadius`, `nextIterate`) are defined in
`Papers.arxiv_2409_01413.AlgorithmOps` and `Papers.arxiv_2409_01413.AlgorithmAccuracy` and
re-exported here.

## Main declarations

- **Single-step descent and step-comparison bounds**:
  `Papers.arxiv_2409_01413.objective_decrease_of_step_norm`,
  `Papers.arxiv_2409_01413.objective_decrease_of_step_norm_firstOrder`,
  `Papers.arxiv_2409_01413.objective_decrease_of_step_norm_subset`,
  `Papers.arxiv_2409_01413.norm_sub_pihtTrialPoint_le_add_two_mul`,
  `Papers.arxiv_2409_01413.norm_sub_pihtTrialPoint_true_le`,
  `Papers.arxiv_2409_01413.norm_sub_pihtTrialPoint_le_sqrt_three`.
- **Subspace-clipped trial points and acceptance guarantees**:
  `Papers.arxiv_2409_01413.subspaceClippedTrialPoint`,
  `Papers.arxiv_2409_01413.one_sub_div_le_of_sqrt_div_lt`,
  `Papers.arxiv_2409_01413.isAcceptedLiteral_of_subspaceClipped`,
  `Papers.arxiv_2409_01413.isAcceptedModel_of_predictedDecrease`,
  `Papers.arxiv_2409_01413.objective_decrease_of_isAcceptedLiteral`,
  `Papers.arxiv_2409_01413.objective_decrease_of_isAcceptedModel`.
- **Concrete non-vacuity benchmarks**:
  `Papers.arxiv_2409_01413.piht_fin_two_quadratic_benchmark`,
  `Papers.arxiv_2409_01413.piht_fin_two_model_accurate_benchmark`.

## Source correspondence

Corresponds to `main_rev_coap.tex` (`arXiv:2409.01413`),
deterministic lemmas of Section 4 (`\label{sec:convergence}`, lines 576–846):
- `\label{lem:gooddec0}` (Lemma 2): `objective_decrease_of_step_norm`,
  `objective_decrease_of_step_norm_firstOrder`, `objective_decrease_of_step_norm_subset`.
- `\label{lem:gooddec2}` (Lemma 3): `norm_sub_pihtTrialPoint_true_le`,
  `norm_sub_pihtTrialPoint_le_sqrt_three` (showing `\eqref{cond_delta_b}` is impossible for all
  $x \in C_K$; universal refutations in `Lemma3Disproof.lean` and `ErrataAlgorithm.lean` at
  $x = 0$).
- `\label{lem:stepaccept}` (Lemma 4, lines 796–824): `subspaceClippedTrialPoint`,
  `isAcceptedLiteral_of_subspaceClipped`, `isAcceptedModel_of_predictedDecrease`.
- `\label{lem:stepaccept}` (Lemma 5, lines 826–846): `objective_decrease_of_isAcceptedLiteral`,
  `objective_decrease_of_isAcceptedModel`.
- Worked non-vacuity witnesses: `piht_fin_two_quadratic_benchmark`,
  `piht_fin_two_model_accurate_benchmark`.

## Implementation notes

- In `\eqref{eq:sigk}` and Lemma 3 (`\label{lem:gooddec2}`, lines 704–791), `clippedStepScale`
  explicitly guards $\alpha \le 0$ and $g = 0$, and `norm_sub_pihtTrialPoint_true_le` holds
  unconditionally for all gradients. Furthermore, `norm_sub_pihtTrialPoint_le_sqrt_three` shows
  $\|x - \mathbf{PHT}_{I_k}(x - \tau v)\| \le \sqrt{3}\,\delta$ for all $x \in C_K$,
  $\sigma \in \tilde{\Sigma}(|x - \tau g|)$, and every vector $v$; hence condition
  `\eqref{cond_delta_b}` in Lemma 3 is impossible for all $x \in C_K$; the vacuous Lemma 3 ports
  are omitted here, disproved in `Lemma3Disproof.lean` (and `ErrataAlgorithm.lean` at $x = 0$).
- In Lemma 4 (`\label{lem:stepaccept}`, lines 796–824), the acceptance inequality matches
  $\rho_k \ge \eta_1$ verbatim for the subspace-clipped support-preserving step
  (`isAcceptedLiteral_of_subspaceClipped`) whenever $\alpha \ge (1 - \eta_1) / (2 \varepsilon_f +
  \kappa_f \delta_{\max})$, while the general support-swapping step uses predicted model decrease
  (`isAcceptedModel_of_predictedDecrease`).
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2409_01413

/-! ### 1. Single-step descent lemmas and subspace-clipped acceptance -/

section AlgorithmRulesAndDescentLemmas

/-- **General objective decrease under step-norm dominance**: when the model is
$(\kappa_f, \kappa_g)$-$\delta$ accurate on $I_k = \mathrm{topKIndices}\,K\,\sigma$ and
$\delta \le \frac{1}{4 \alpha \kappa_f \delta_{\max}} \|x - \hat{x}\|$, the trial step reduces the
true objective by at least $\frac{1}{4 \alpha} \|\hat{x} - x\|^2$. -/
theorem objective_decrease_of_step_norm {n K : ℕ} (hKn : K ≤ n) {α δ δmax κf κg : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hδmax : δ ≤ δmax) (hκf : 0 < κf)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x g : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ sparseSet n K) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ sortingPerms (absVec (pihtClippedPoint α δ x g)))
    (hAcc : IsModelAccurate κf κg δ (topKIndices K σ) f x g)
    (hstep : δ ≤ (1 / (4 * α * κf * δmax)) *
      ‖x - pihtTrialPoint α δ (topKIndices K σ) x g‖) :
    (1 / (4 * α)) * ‖pihtTrialPoint α δ (topKIndices K σ) x g - x‖ ^ 2 ≤
      f x - f (pihtTrialPoint α δ (topKIndices K σ) x g) := by
  set xHat := pihtTrialPoint α δ (topKIndices K σ) x g
  have hδmax_pos : 0 < δmax := lt_of_lt_of_le hδ hδmax
  have hlin : |f xHat - f x - ⟪g, xHat - x⟫_ℝ| ≤ (κf * δmax) * ‖xHat - x‖ * δ :=
    abs_sub_linearModel_pihtTrialPoint_le_of_isModelAccurate hAcc hα.le hδ.le hδmax hκf.le
  have hdesc : ⟪g, xHat - x⟫_ℝ ≤ -(1 / (2 * α)) * ‖xHat - x‖ ^ 2 :=
    inner_pihtTrialPoint_sub_le hKn hα hδ hx hσ
  have herr_le : (κf * δmax) * ‖xHat - x‖ * δ ≤ (1 / (4 * α)) * ‖xHat - x‖ ^ 2 := by
    have hstep' : δ ≤ (1 / (4 * α * κf * δmax)) * ‖xHat - x‖ := by simpa [norm_sub_rev] using hstep
    calc (κf * δmax) * ‖xHat - x‖ * δ
        ≤ (κf * δmax) * ‖xHat - x‖ * ((1 / (4 * α * κf * δmax)) * ‖xHat - x‖) :=
          mul_le_mul_of_nonneg_left hstep' (by positivity)
      _ = (1 / (4 * α)) * ‖xHat - x‖ ^ 2 := by field_simp [hα.ne', hκf.ne', hδmax_pos.ne']
  have hhalf : -(1 / (2 * α)) * ‖xHat - x‖ ^ 2 + (1 / (4 * α)) * ‖xHat - x‖ ^ 2 =
      -(1 / (4 * α)) * ‖xHat - x‖ ^ 2 := by ring
  linarith [(abs_le.mp hlin).2]

/-- **Objective decrease under first-order accuracy and step-norm dominance**:
if `IsFirstOrderAccurate κf κg δ f x g` and
$\delta \le \frac{1}{4 \alpha \kappa_f} \|x - \hat{x}\|$,
then $f(x) - f(\hat{x}) \ge \frac{1}{4 \alpha} \|\hat{x} - x\|^2$. -/
theorem objective_decrease_of_step_norm_firstOrder {n K : ℕ} (hKn : K ≤ n) {α δ κf κg : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hκf : 0 < κf) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x g : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sparseSet n K) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ sortingPerms (absVec (pihtClippedPoint α δ x g)))
    (hAcc : IsFirstOrderAccurate κf κg δ f x g)
    (hstep : δ ≤ (1 / (4 * α * κf)) * ‖x - pihtTrialPoint α δ (topKIndices K σ) x g‖) :
    (1 / (4 * α)) * ‖pihtTrialPoint α δ (topKIndices K σ) x g - x‖ ^ 2 ≤
      f x - f (pihtTrialPoint α δ (topKIndices K σ) x g) := by
  set xHat := pihtTrialPoint α δ (topKIndices K σ) x g
  have hlin : |f xHat - f x - ⟪g, xHat - x⟫_ℝ| ≤ κf * ‖xHat - x‖ * δ :=
    abs_sub_linearModel_pihtTrialPoint_le_of_isFirstOrderAccurate hKn hx hσ hAcc hα.le hδ.le
  have hdesc : ⟪g, xHat - x⟫_ℝ ≤ -(1 / (2 * α)) * ‖xHat - x‖ ^ 2 :=
    inner_pihtTrialPoint_sub_le hKn hα hδ hx hσ
  have herr_le : κf * ‖xHat - x‖ * δ ≤ (1 / (4 * α)) * ‖xHat - x‖ ^ 2 := by
    have hstep' : δ ≤ (1 / (4 * α * κf)) * ‖xHat - x‖ := by simpa [norm_sub_rev] using hstep
    calc κf * ‖xHat - x‖ * δ
        ≤ κf * ‖xHat - x‖ * ((1 / (4 * α * κf)) * ‖xHat - x‖) :=
          mul_le_mul_of_nonneg_left hstep' (by positivity)
      _ = (1 / (4 * α)) * ‖xHat - x‖ ^ 2 := by field_simp [hα.ne', hκf.ne']
  have hhalf : -(1 / (2 * α)) * ‖xHat - x‖ ^ 2 + (1 / (4 * α)) * ‖xHat - x‖ ^ 2 =
      -(1 / (4 * α)) * ‖xHat - x‖ ^ 2 := by ring
  linarith [(abs_le.mp hlin).2]

/-- **Support-preserving objective decrease**: when $I_{\mathcal{I}}(x) \subseteq I$ and
$\delta \le \frac{1}{2 \alpha \kappa_f \delta_{\max}} \|x - \hat{x}\|$, the trial step achieves the
exact decrease $f(x) - f(\hat{x}) \ge \frac{1}{2 \alpha} \|\hat{x} - x\|^2$. -/
theorem objective_decrease_of_step_norm_subset {n : ℕ} {α δ δmax κf κg : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hδmax : δ ≤ δmax) (hκf : 0 < κf)
    {I : Finset (Fin n)} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x g : EuclideanSpace ℝ (Fin n)}
    (hsub : inactiveSet x ⊆ I) (hAcc : IsModelAccurate κf κg δ I f x g)
    (hstep : δ ≤ (1 / (2 * α * κf * δmax)) * ‖x - pihtTrialPoint α δ I x g‖) :
    (1 / (2 * α)) * ‖pihtTrialPoint α δ I x g - x‖ ^ 2 ≤
      f x - f (pihtTrialPoint α δ I x g) := by
  set xHat := pihtTrialPoint α δ I x g
  have hδmax_pos : 0 < δmax := lt_of_lt_of_le hδ hδmax
  have hlin : |f xHat - f x - ⟪g, xHat - x⟫_ℝ| ≤ (κf * δmax) * ‖xHat - x‖ * δ :=
    abs_sub_linearModel_pihtTrialPoint_le_of_isModelAccurate hAcc hα.le hδ.le hδmax hκf.le
  have hdesc : ⟪g, xHat - x⟫_ℝ ≤ -(1 / α) * ‖xHat - x‖ ^ 2 :=
    inner_pihtTrialPoint_sub_le_of_subset hα hδ hsub g
  have herr_le : (κf * δmax) * ‖xHat - x‖ * δ ≤ (1 / (2 * α)) * ‖xHat - x‖ ^ 2 := by
    have hstep' : δ ≤ (1 / (2 * α * κf * δmax)) * ‖xHat - x‖ := by simpa [norm_sub_rev] using hstep
    calc (κf * δmax) * ‖xHat - x‖ * δ
        ≤ (κf * δmax) * ‖xHat - x‖ * ((1 / (2 * α * κf * δmax)) * ‖xHat - x‖) :=
          mul_le_mul_of_nonneg_left hstep' (by positivity)
      _ = (1 / (2 * α)) * ‖xHat - x‖ ^ 2 := by field_simp [hα.ne', hκf.ne', hδmax_pos.ne']
  have hhalf : -(1 / α) * ‖xHat - x‖ ^ 2 + (1 / (2 * α)) * ‖xHat - x‖ ^ 2 =
      -(1 / (2 * α)) * ‖xHat - x‖ ^ 2 := by ring
  linarith [(abs_le.mp hlin).2]

/-- Unconditional clipped-step triangle comparison: for any two vectors $g_1, g_2$ and any
support set $I$, $\|x - P_I(x - \tau_1 g_1)\| \le \|x - P_I(x - \tau_2 g_2)\| + 2 \delta$,
without zero-gradient division. -/
theorem norm_sub_pihtTrialPoint_le_add_two_mul {n : ℕ} {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (I : Finset (Fin n)) (x g₁ g₂ : EuclideanSpace ℝ (Fin n)) :
    ‖x - pihtTrialPoint α δ I x g₁‖ ≤ ‖x - pihtTrialPoint α δ I x g₂‖ + 2 * δ := by
  have hdiff : pihtTrialPoint α δ I x g₂ - pihtTrialPoint α δ I x g₁ =
      subspaceProj I (clippedStepScale α δ g₁ • g₁ - clippedStepScale α δ g₂ • g₂) := by
    rw [pihtTrialPoint_def, pihtTrialPoint_def, ← subspaceProj_sub, pihtClippedPoint_def,
      pihtClippedPoint_def]
    congr 1; abel
  have hbound : ‖pihtTrialPoint α δ I x g₂ - pihtTrialPoint α δ I x g₁‖ ≤ 2 * δ := by
    rw [hdiff]
    calc ‖subspaceProj I (clippedStepScale α δ g₁ • g₁ - clippedStepScale α δ g₂ • g₂)‖
        ≤ ‖clippedStepScale α δ g₁ • g₁ - clippedStepScale α δ g₂ • g₂‖ :=
          norm_subspaceProj_le I _
      _ ≤ ‖clippedStepScale α δ g₁ • g₁‖ + ‖clippedStepScale α δ g₂ • g₂‖ := norm_sub_le _ _
      _ ≤ δ + δ :=
          add_le_add (norm_clippedStepScale_smul_le hα hδ g₁)
            (norm_clippedStepScale_smul_le hα hδ g₂)
      _ = 2 * δ := by ring
  calc ‖x - pihtTrialPoint α δ I x g₁‖
      = ‖(x - pihtTrialPoint α δ I x g₂) +
          (pihtTrialPoint α δ I x g₂ - pihtTrialPoint α δ I x g₁)‖ := by congr 1; abel
    _ ≤ ‖x - pihtTrialPoint α δ I x g₂‖ +
          ‖pihtTrialPoint α δ I x g₂ - pihtTrialPoint α δ I x g₁‖ := norm_add_le _ _
    _ ≤ ‖x - pihtTrialPoint α δ I x g₂‖ + 2 * δ := by linarith

/-- Step-comparison triangle bound with $\sqrt{K}$ scaling: for $1 \le K$, $\alpha > 0$,
$\delta > 0$, and any $I$,
$\|x - P_I(x - \tau(\nabla f(x)) \nabla f(x))\| \le \|x - P_I(x - \tau(g) g)\| + 2 \sqrt{K} \delta$.
-/
theorem norm_sub_pihtTrialPoint_true_le {n K : ℕ} (hK : 1 ≤ K) {α δ : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (I : Finset (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x g : EuclideanSpace ℝ (Fin n)) :
    ‖x - pihtTrialPoint α δ I x (gradient f x)‖ ≤
      ‖x - pihtTrialPoint α δ I x g‖ + 2 * Real.sqrt K * δ := by
  have h1 := norm_sub_pihtTrialPoint_le_add_two_mul hα.le hδ.le I x (gradient f x) g
  have hsqrt : (1 : ℝ) ≤ Real.sqrt K := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hK)
  nlinarith

/-- Universal clipped trial-step norm bound: for $K \le n$, $\alpha \ge 0$, $\delta \ge 0$,
$x \in C_K$, $\sigma \in \tilde{\Sigma}(|x - \tau(\alpha, \delta, g) g|)$, and any vector $v$,
$\|x - \mathbf{PHT}_{I_k}(x - \tau(\alpha, \delta, v) v)\| \le \sqrt{3}\,\delta$. -/
theorem norm_sub_pihtTrialPoint_le_sqrt_three {n K : ℕ} (hKn : K ≤ n) {α δ : ℝ}
    (hα : 0 ≤ α) (hδ : 0 ≤ δ) {x g : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ sparseSet n K) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ sortingPerms (absVec (pihtClippedPoint α δ x g)))
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖x - pihtTrialPoint α δ (topKIndices K σ) x v‖ ≤ Real.sqrt 3 * δ := by
  classical
  set I := topKIndices K σ; set u := pihtClippedPoint α δ x g
  set z := pihtTrialPoint α δ I x v; set s := clippedStepScale α δ g • g
  set sv := clippedStepScale α δ v • v
  have hsplit : ‖x - z‖ ^ 2 = ∑ i ∈ I, (sv i) ^ 2 + ∑ j ∈ Iᶜ, (x j) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_sum_compl I (fun i ↦ ((x - z) i) ^ 2)]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by
        simp [z, sv, pihtTrialPoint_apply, hi, sub_sub_cancel]
    · exact Finset.sum_congr rfl fun j hj ↦ by
        simp [z, pihtTrialPoint_apply, Finset.mem_compl.mp hj]
  have hfirst_sum : ∑ i ∈ I, (sv i) ^ 2 ≤ δ ^ 2 :=
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
      fun _ _ _ ↦ sq_nonneg _).trans_eq (EuclideanSpace.real_norm_sq_eq sv).symm).trans
      ((sq_le_sq₀ (norm_nonneg _) hδ).mpr (norm_clippedStepScale_smul_le hα hδ v))
  let J : Finset (Fin n) := inactiveSet x \ I
  let I' : Finset (Fin n) := I \ inactiveSet x
  have hcompl_eq : ∑ j ∈ Iᶜ, (x j) ^ 2 = ∑ j ∈ J, (x j) ^ 2 := by
    refine (Finset.sum_subset (fun j hj ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj).2)
      fun j hjc hjJ ↦ ?_).symm
    have hxj : x j = 0 := by
      by_contra hnz
      exact hjJ (Finset.mem_sdiff.mpr ⟨mem_inactiveSet_iff.mpr hnz, Finset.mem_compl.mp hjc⟩)
    simp [hxj]
  have hcard_le : J.card ≤ I'.card := by
    have h1 : (inactiveSet x ∩ I).card + J.card = (inactiveSet x).card :=
      Finset.card_inter_add_card_sdiff (inactiveSet x) I
    have h2 : (inactiveSet x ∩ I).card + I'.card = I.card := by
      simpa [Finset.inter_comm] using Finset.card_inter_add_card_sdiff I (inactiveSet x)
    have hIcard : I.card = K := card_topKIndices_of_le hKn σ
    have hInact : (inactiveSet x).card ≤ K := by
      rw [card_inactiveSet_eq_l0Norm]; exact mem_sparseSet_iff.mp hx
    omega
  obtain ⟨I₀, hI₀_sub, hI₀_card⟩ := Finset.exists_subset_card_eq hcard_le
  obtain ⟨e⟩ : Nonempty (↥J ≃ ↥I₀) :=
    Fintype.card_eq.mp (by rw [Fintype.card_coe, Fintype.card_coe, hI₀_card])
  have hpointwise : ∀ j : ↥J, (x j.1) ^ 2 ≤ 2 * (s (e j).1) ^ 2 + 2 * (s j.1) ^ 2 := fun j ↦ by
    have hiI' : (e j).1 ∈ I' := hI₀_sub (e j).2
    have hxi0 : x (e j).1 = 0 := by
      by_contra hnz; exact (Finset.mem_sdiff.mp hiI').2 (mem_inactiveSet_iff.mpr hnz)
    have hlt_i : (σ.symm (e j).1 : ℕ) < K := mem_topKIndices_iff.mp (Finset.mem_sdiff.mp hiI').1
    have hge_j : K ≤ (σ.symm j.1 : ℕ) :=
      not_lt.mp (fun hlt ↦ (Finset.mem_sdiff.mp j.2).2 (mem_topKIndices_iff.mpr hlt))
    have hle_idx : σ.symm (e j).1 ≤ σ.symm j.1 := by
      change (σ.symm (e j).1 : ℕ) ≤ (σ.symm j.1 : ℕ); omega
    have hanti := mem_sortingPerms_iff.mp hσ hle_idx
    simp only [absVec_apply, σ.apply_symm_apply] at hanti
    have hui : |u (e j).1| = |s (e j).1| := by simp [u, s, pihtClippedPoint_apply, hxi0]
    have hx_eq : x j.1 = u j.1 + s j.1 := by simp [u, s, pihtClippedPoint_apply]
    have habs_x : |x j.1| ≤ |s (e j).1| + |s j.1| := by
      calc |x j.1| = |u j.1 + s j.1| := by rw [hx_eq]
        _ ≤ |u j.1| + |s j.1| := abs_add_le _ _
        _ ≤ |u (e j).1| + |s j.1| := add_le_add_left hanti _
        _ = |s (e j).1| + |s j.1| := by rw [hui]
    have hsq_x : (x j.1) ^ 2 ≤ (|s (e j).1| + |s j.1|) ^ 2 := by
      rw [← sq_abs (x j.1)]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr habs_x
    nlinarith [sq_nonneg (|s (e j).1| - |s j.1|), sq_abs (s (e j).1), sq_abs (s j.1)]
  have hsum_I₀ : ∑ j : ↥J, (s (e j).1) ^ 2 ≤ ∑ i ∈ I', (s i) ^ 2 :=
    ((Equiv.sum_comp e (fun i : ↥I₀ ↦ (s i.1) ^ 2)).trans
      (Finset.sum_coe_sort I₀ (fun i ↦ (s i) ^ 2))).trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg hI₀_sub fun _ _ _ ↦ sq_nonneg _)
  have hdisj : Disjoint I' J := Finset.disjoint_left.mpr fun _ hiI' hiJ ↦
    (Finset.mem_sdiff.mp hiJ).2 (Finset.mem_sdiff.mp hiI').1
  have hsum_disj : ∑ i ∈ I', (s i) ^ 2 + ∑ j ∈ J, (s j) ^ 2 ≤ δ ^ 2 := by
    rw [← Finset.sum_union hdisj]
    exact ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ sq_nonneg _).trans_eq (EuclideanSpace.real_norm_sq_eq s).symm).trans
      ((sq_le_sq₀ (norm_nonneg _) hδ).mpr (norm_clippedStepScale_smul_le hα hδ g))
  have hsecond_sum : ∑ j ∈ Iᶜ, (x j) ^ 2 ≤ 2 * δ ^ 2 := by
    rw [hcompl_eq, ← Finset.sum_coe_sort J (fun j ↦ (x j) ^ 2)]
    calc ∑ j : ↥J, (x j.1) ^ 2
        ≤ ∑ j : ↥J, (2 * (s (e j).1) ^ 2 + 2 * (s j.1) ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hpointwise j
      _ = 2 * (∑ j : ↥J, (s (e j).1) ^ 2) + 2 * (∑ j : ↥J, (s j.1) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * (∑ i ∈ I', (s i) ^ 2) + 2 * (∑ j ∈ J, (s j) ^ 2) := by
          gcongr; exact (Finset.sum_coe_sort J (fun j ↦ (s j) ^ 2)).le
      _ ≤ 2 * δ ^ 2 := by linarith
  have hsq_total : ‖x - z‖ ^ 2 ≤ (Real.sqrt 3 * δ) ^ 2 := by
    rw [hsplit, mul_pow, Real.sq_sqrt (by norm_num)]; linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_total

/-- Subspace-clipped trial point $P_I(x - \tau(\alpha, \delta, P_I(g)) g)$, normalizing the step
by the projected gradient norm $\|P_I(g)\|$. -/
noncomputable def subspaceClippedTrialPoint {n : ℕ} (α δ : ℝ) (I : Finset (Fin n))
    (x g : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  subspaceProj I (x - clippedStepScale α δ (subspaceProj I g) • g)

/-- Definitional unfolding of `subspaceClippedTrialPoint`. -/
lemma subspaceClippedTrialPoint_def {n : ℕ} (α δ : ℝ) (I : Finset (Fin n))
    (x g : EuclideanSpace ℝ (Fin n)) :
    subspaceClippedTrialPoint α δ I x g =
      subspaceProj I (x - clippedStepScale α δ (subspaceProj I g) • g) := by rfl

@[simp, grind =]
lemma subspaceClippedTrialPoint_apply {n : ℕ} (α δ : ℝ) (I : Finset (Fin n))
    (x g : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    subspaceClippedTrialPoint α δ I x g i =
      if i ∈ I then x i - clippedStepScale α δ (subspaceProj I g) * g i else 0 := by
  rw [subspaceClippedTrialPoint_def, subspaceProj_apply]; simp

theorem subspaceClippedTrialPoint_mem_sparseSet {n K : ℕ} {α δ : ℝ} {I : Finset (Fin n)}
    (hI : I.card ≤ K) (x g : EuclideanSpace ℝ (Fin n)) :
    subspaceClippedTrialPoint α δ I x g ∈ sparseSet n K :=
  subspaceProj_mem_sparseSet hI _

/-- Automatic stepsize compatibility: $\sqrt{K} / (\kappa_f \delta_{\max}) < \alpha$ with
$1 \le K$, $0 < \eta_1 < 1$, and $0 \le \varepsilon_f$ implies
$(1 - \eta_1) / (2 \varepsilon_f + \kappa_f \delta_{\max}) \le \alpha$. -/
lemma one_sub_div_le_of_sqrt_div_lt {K : ℕ} (hK1 : 1 ≤ K) {α η₁ εf κf δmax : ℝ}
    (hη₁ : 0 < η₁) (hεf : 0 ≤ εf) (hκf : 0 < κf) (hδmax : 0 < δmax)
    (hα_gt : Real.sqrt K / (κf * δmax) < α) :
    (1 - η₁) / (2 * εf + κf * δmax) ≤ α := by
  have hsqrt : (1 : ℝ) ≤ Real.sqrt K := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hK1)
  have hden1 : 0 < κf * δmax := mul_pos hκf hδmax
  calc (1 - η₁) / (2 * εf + κf * δmax)
      ≤ Real.sqrt K / (2 * εf + κf * δmax) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
    _ ≤ Real.sqrt K / (κf * δmax) :=
        div_le_div_of_nonneg_left (by positivity) hden1 (by linarith)
    _ ≤ α := hα_gt.le

/-- **Literal step acceptance for the subspace-clipped support-preserving step**:
under $I_{\mathcal{I}}(x) \subseteq I$, $\varepsilon_f$-accurate function estimates,
$(\kappa_f, \kappa_g)$-$\delta$ model accuracy, $\alpha \ge (1 - \eta_1) / (2\varepsilon_f +
\kappa_f \delta_{\max})$, and $\delta \le \min\{1/\eta_2, (1 - \eta_1) / (2\varepsilon_f +
\kappa_f \delta_{\max})\} \|P_I(g)\|$, the literal acceptance test `IsAcceptedLiteral` holds. -/
theorem isAcceptedLiteral_of_subspaceClipped {n : ℕ} {α δ δmax η₁ η₂ εf κf κg f0 fs : ℝ}
    {I : Finset (Fin n)} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x g : EuclideanSpace ℝ (Fin n)} (hsub : inactiveSet x ⊆ I)
    (hδ : 0 < δ) (hδmax : δ ≤ δmax) (hη₁_lt : η₁ < 1) (hη₂ : 0 < η₂)
    (hεf : 0 ≤ εf) (hκf : 0 < κf)
    (hα_ge : (1 - η₁) / (2 * εf + κf * δmax) ≤ α)
    (hF : IsFuncEstimateAccurate εf δ f x (subspaceClippedTrialPoint α δ I x g) f0 fs)
    (hM : IsModelAccurate κf κg δ I f x g)
    (hδ_le : δ ≤ min (1 / η₂) ((1 - η₁) / (2 * εf + κf * δmax)) * ‖subspaceProj I g‖) :
    IsAcceptedLiteral η₁ η₂ δ I g f0 fs := by
  set gI := subspaceProj I g
  set xHat := subspaceClippedTrialPoint α δ I x g
  have hδmax_pos : 0 < δmax := lt_of_lt_of_le hδ hδmax
  have hden_pos : 0 < 2 * εf + κf * δmax := by positivity
  have hα_pos : 0 < α := lt_of_lt_of_le (div_pos (sub_pos.mpr hη₁_lt) hden_pos) hα_ge
  have hgI_η₂ : η₂ * δ ≤ ‖gI‖ := by
    have h1 : δ ≤ (1 / η₂) * ‖gI‖ :=
      hδ_le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
    have h2 : η₂ * δ ≤ η₂ * ((1 / η₂) * ‖gI‖) := mul_le_mul_of_nonneg_left h1 hη₂.le
    have heq : η₂ * ((1 / η₂) * ‖gI‖) = ‖gI‖ := by field_simp [hη₂.ne']
    linarith
  have hgI_pos : 0 < ‖gI‖ := lt_of_lt_of_le (mul_pos hη₂ hδ) hgI_η₂
  have hδ_le_ratio : δ ≤ ((1 - η₁) / (2 * εf + κf * δmax)) * ‖gI‖ :=
    hδ_le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  have hτ_eq : clippedStepScale α δ gI = δ / ‖gI‖ :=
    clippedStepScale_eq_div_of_le hα_pos (norm_pos_iff.mp hgI_pos)
      (hδ_le_ratio.trans (mul_le_mul_of_nonneg_right hα_ge (norm_nonneg _)))
  have hxHat_diff : xHat - x = -(clippedStepScale α δ gI • gI) := by
    ext i; by_cases hi : i ∈ I
    · simp [xHat, gI, hi]
    · have hxi : x i = 0 := by by_contra hnz; exact hi (hsub (mem_inactiveSet_iff.mpr hnz))
      simp [xHat, gI, hi, hxi]
  have hout : ∀ i ∉ I, xHat i = x i := fun i hi ↦ by
    have hxi : x i = 0 := by by_contra hnz; exact hi (hsub (mem_inactiveSet_iff.mpr hnz))
    simp [xHat, hi, hxi]
  have hxHat_proj : subspaceProj I (xHat - x) = xHat - x := by
    rw [hxHat_diff]; ext i; by_cases hi : i ∈ I <;> simp [gI, hi]
  have hnorm_proj : ‖subspaceProj I (xHat - x)‖ = δ := by
    rw [hxHat_proj, hxHat_diff, norm_neg, norm_smul, hτ_eq,
      Real.norm_of_nonneg (div_nonneg hδ.le hgI_pos.le), div_mul_cancel₀ _ hgI_pos.ne']
  have hinner_eq : -⟪gI, subspaceProj I (xHat - x)⟫_ℝ = ‖gI‖ * δ := by
    rw [hxHat_proj, hxHat_diff, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hτ_eq]
    field_simp [hgI_pos.ne']
  have hprop2 := abs_sub_subspaceProj_inner_le_of_isModelAccurate hM hnorm_proj.le hout
  rw [hnorm_proj] at hprop2
  have herr_model : |(f x - f xHat) - ‖gI‖ * δ| ≤ κf * δmax * δ ^ 2 := by
    have hid : (f x - f xHat) - ‖gI‖ * δ =
        -(f xHat - f x - ⟪gI, subspaceProj I (xHat - x)⟫_ℝ) := by linarith
    rw [hid, abs_neg]
    exact hprop2.trans (by gcongr)
  obtain ⟨hF1, hF2⟩ := isFuncEstimateAccurate_iff.mp hF
  have herr_fs : |f xHat - fs| ≤ εf * δ ^ 2 := by simpa [abs_sub_comm] using hF2
  have htot : |(f0 - fs) - ‖gI‖ * δ| ≤ (2 * εf + κf * δmax) * δ ^ 2 := by
    have hsplit : (f0 - fs) - ‖gI‖ * δ =
        (f0 - f x) + (f xHat - fs) + ((f x - f xHat) - ‖gI‖ * δ) := by ring
    rw [hsplit]
    calc |(f0 - f x) + (f xHat - fs) + ((f x - f xHat) - ‖gI‖ * δ)|
        ≤ |f0 - f x| + |f xHat - fs| + |(f x - f xHat) - ‖gI‖ * δ| :=
          (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ (2 * εf + κf * δmax) * δ ^ 2 := by linarith [hF1, herr_fs, herr_model]
  have hbound : (2 * εf + κf * δmax) * δ ^ 2 ≤ (1 - η₁) * (‖gI‖ * δ) := by
    have h1 : (2 * εf + κf * δmax) * δ ≤ (1 - η₁) * ‖gI‖ := by
      calc (2 * εf + κf * δmax) * δ
          ≤ (2 * εf + κf * δmax) * (((1 - η₁) / (2 * εf + κf * δmax)) * ‖gI‖) :=
            mul_le_mul_of_nonneg_left hδ_le_ratio hden_pos.le
        _ = (1 - η₁) * ‖gI‖ := by field_simp [hden_pos.ne']
    nlinarith
  have hmul_le : η₁ * (‖gI‖ * δ) ≤ f0 - fs := by linarith [(abs_le.mp (htot.trans hbound)).1]
  exact isAcceptedLiteral_iff.mpr ⟨(le_div_iff₀ (mul_pos hgI_pos hδ)).mpr hmul_le, hgI_η₂⟩

/-- **General PHT predicted-decrease acceptance** (compatible with support swaps):
when $x \in C_K$, $\sigma$ sorts $|x - \tau g|$, function estimates are $\varepsilon_f$-accurate,
the first-order model is $(\kappa_f, \kappa_g)$-$\delta$ accurate, and
$\mathrm{predictedDecrease}(g, x, \hat{x}) \ge \max\{\eta_2, (2\varepsilon_f + 2\kappa_f) /
(1 - \eta_1)\} \delta^2$, the model acceptance test `IsAcceptedModel` holds. -/
theorem isAcceptedModel_of_predictedDecrease {n K : ℕ} (hKn : K ≤ n)
    {α δ η₁ η₂ εf κf κg f0 fs : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hη₁_lt : η₁ < 1) (hκf : 0 ≤ κf)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x g : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ sparseSet n K) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ sortingPerms (absVec (pihtClippedPoint α δ x g)))
    (hF : IsFuncEstimateAccurate εf δ f x (pihtTrialPoint α δ (topKIndices K σ) x g) f0 fs)
    (hM : IsFirstOrderAccurate κf κg δ f x g)
    (hpred : max η₂ ((2 * εf + 2 * κf) / (1 - η₁)) * δ ^ 2 ≤
      predictedDecrease g x (pihtTrialPoint α δ (topKIndices K σ) x g)) :
    IsAcceptedModel η₁ η₂ δ g x (pihtTrialPoint α δ (topKIndices K σ) x g) f0 fs := by
  set xHat := pihtTrialPoint α δ (topKIndices K σ) x g
  have hη₂_bound : η₂ * δ ^ 2 ≤ predictedDecrease g x xHat :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg δ)).trans hpred
  have h1m_pos : 0 < 1 - η₁ := sub_pos.mpr hη₁_lt
  have hratio_bound : (2 * εf + 2 * κf) * δ ^ 2 ≤ (1 - η₁) * predictedDecrease g x xHat := by
    have h1 : ((2 * εf + 2 * κf) / (1 - η₁)) * δ ^ 2 ≤ predictedDecrease g x xHat :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg δ)).trans hpred
    calc (2 * εf + 2 * κf) * δ ^ 2
        = (1 - η₁) * (((2 * εf + 2 * κf) / (1 - η₁)) * δ ^ 2) := by field_simp [h1m_pos.ne']
      _ ≤ (1 - η₁) * predictedDecrease g x xHat := mul_le_mul_of_nonneg_left h1 h1m_pos.le
  have hstep_norm : ‖xHat - x‖ ≤ 2 * δ := norm_pihtTrialPoint_sub_le hKn hα.le hδ.le hx hσ
  have hmodel_err : |f xHat - f x - ⟪g, xHat - x⟫_ℝ| ≤ 2 * κf * δ ^ 2 := by
    calc |f xHat - f x - ⟪g, xHat - x⟫_ℝ|
        ≤ κf * ‖xHat - x‖ * δ := (isFirstOrderAccurate_iff.mp hM xHat hstep_norm).2
      _ ≤ κf * (2 * δ) * δ := by gcongr
      _ = 2 * κf * δ ^ 2 := by ring
  obtain ⟨hF1, hF2⟩ := isFuncEstimateAccurate_iff.mp hF
  have herr_fs : |f xHat - fs| ≤ εf * δ ^ 2 := by simpa [abs_sub_comm] using hF2
  have hsplit : (f0 - fs) - predictedDecrease g x xHat =
      (f0 - f x) + (f xHat - fs) - (f xHat - f x - ⟪g, xHat - x⟫_ℝ) := by
    rw [predictedDecrease_def]; ring
  have htot : |(f0 - fs) - predictedDecrease g x xHat| ≤ (2 * εf + 2 * κf) * δ ^ 2 := by
    rw [hsplit]
    calc |(f0 - f x) + (f xHat - fs) - (f xHat - f x - ⟪g, xHat - x⟫_ℝ)|
        ≤ |f0 - f x| + |f xHat - fs| + |f xHat - f x - ⟪g, xHat - x⟫_ℝ| :=
          (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ (2 * εf + 2 * κf) * δ ^ 2 := by linarith [hF1, herr_fs, hmodel_err]
  exact isAcceptedModel_iff.mpr
    ⟨by linarith [(abs_le.mp (htot.trans hratio_bound)).1], hη₂_bound⟩

/-- **True objective decrease on an accepted literal step**: if function estimates are
$\varepsilon_f$-accurate with $\varepsilon_f < \eta_1 \eta_2 / 2$ and `IsAcceptedLiteral` holds,
then $0 < \eta_1 \eta_2 - 2 \varepsilon_f$ and
$f(\hat{x}) - f(x) \le -(\eta_1 \eta_2 - 2 \varepsilon_f) \delta^2$. -/
theorem objective_decrease_of_isAcceptedLiteral {n : ℕ} {δ η₁ η₂ εf f0 fs : ℝ}
    {I : Finset (Fin n)} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x xHat g : EuclideanSpace ℝ (Fin n)} (hδ : 0 < δ) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hεf : εf < η₁ * η₂ / 2) (hF : IsFuncEstimateAccurate εf δ f x xHat f0 fs)
    (hAcc : IsAcceptedLiteral η₁ η₂ δ I g f0 fs) :
    0 < η₁ * η₂ - 2 * εf ∧ f xHat - f x ≤ -(η₁ * η₂ - 2 * εf) * δ ^ 2 := by
  refine ⟨by linarith, ?_⟩
  obtain ⟨hAcc1, hAcc2⟩ := isAcceptedLiteral_iff.mp hAcc
  obtain ⟨hF1, hF2⟩ := isFuncEstimateAccurate_iff.mp hF
  have hD_pos : 0 < ‖subspaceProj I g‖ * δ :=
    mul_pos (lt_of_lt_of_le (mul_pos hη₂ hδ) hAcc2) hδ
  have h1 : η₁ * (‖subspaceProj I g‖ * δ) ≤ f0 - fs := (le_div_iff₀ hD_pos).mp hAcc1
  have h2 : η₁ * η₂ * δ ^ 2 ≤ η₁ * (‖subspaceProj I g‖ * δ) := by
    calc η₁ * η₂ * δ ^ 2 = η₁ * (η₂ * δ * δ) := by ring
      _ ≤ η₁ * (‖subspaceProj I g‖ * δ) := by gcongr
  have hf0 : f0 - f x ≤ εf * δ ^ 2 := (abs_le.mp hF1).2
  have hfs : f xHat - fs ≤ εf * δ ^ 2 := (abs_le.mp (by simpa [abs_sub_comm] using hF2)).2
  linarith

/-- **True objective decrease on an accepted model-reduction step**: if function estimates are
$\varepsilon_f$-accurate with $\varepsilon_f < \eta_1 \eta_2 / 2$ and `IsAcceptedModel` holds,
then $0 < \eta_1 \eta_2 - 2 \varepsilon_f$ and
$f(\hat{x}) - f(x) \le -(\eta_1 \eta_2 - 2 \varepsilon_f) \delta^2$. -/
theorem objective_decrease_of_isAcceptedModel {n : ℕ} {δ η₁ η₂ εf f0 fs : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x xHat g : EuclideanSpace ℝ (Fin n)}
    (hη₁ : 0 < η₁) (hεf : εf < η₁ * η₂ / 2)
    (hF : IsFuncEstimateAccurate εf δ f x xHat f0 fs)
    (hAcc : IsAcceptedModel η₁ η₂ δ g x xHat f0 fs) :
    0 < η₁ * η₂ - 2 * εf ∧ f xHat - f x ≤ -(η₁ * η₂ - 2 * εf) * δ ^ 2 := by
  refine ⟨by linarith, ?_⟩
  obtain ⟨hAcc1, hAcc2⟩ := isAcceptedModel_iff.mp hAcc
  obtain ⟨hF1, hF2⟩ := isFuncEstimateAccurate_iff.mp hF
  have hf_est_diff : η₁ * η₂ * δ ^ 2 ≤ f0 - fs := by
    calc η₁ * η₂ * δ ^ 2 = η₁ * (η₂ * δ ^ 2) := by ring
      _ ≤ η₁ * predictedDecrease g x xHat := mul_le_mul_of_nonneg_left hAcc2 hη₁.le
      _ ≤ f0 - fs := hAcc1
  have hf0 : f0 - f x ≤ εf * δ ^ 2 := (abs_le.mp hF1).2
  have hfs : f xHat - fs ≤ εf * δ ^ 2 := (abs_le.mp (by simpa [abs_sub_comm] using hF2)).2
  linarith

end AlgorithmRulesAndDescentLemmas

/-! ### 2. Concrete non-vacuity benchmark on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityBenchmark

/-- Joint non-vacuity witness on $\mathbb{R}^2$ ($K = 1$): for the $1$-smooth quadratic
$f(x) = \frac{1}{2}((x_0 - 1)^2 + x_1^2)$ at $x = 0$ with exact gradient $g = (-1, 0)^T$ and
parameters $\alpha = 1$, $\delta = 1/4$, $\eta_1 = 1/4$, $\eta_2 = 1/2$, $\varepsilon_f = 1/64$,
$\kappa_f = 1$, $\kappa_g = 2$, the first-order accuracy condition holds, both `IsAcceptedLiteral`
and `IsAcceptedModel` hold at $\hat{x} = (1/4, 0)^T$, and $f$ decreases accordingly. -/
theorem piht_fin_two_quadratic_benchmark :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ((x 0 - 1) ^ 2 + (x 1) ^ 2)
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let g : EuclideanSpace ℝ (Fin 2) := gradient f x
    let σ : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
    let I := topKIndices 1 σ
    let xHat := pihtTrialPoint 1 (1 / 4) I x g
    x ∈ sparseSet 2 1 ∧
      σ ∈ sortingPerms (absVec (pihtClippedPoint 1 (1 / 4) x g)) ∧
      IsFirstOrderAccurate 1 2 (1 / 4) f x g ∧
      IsAcceptedLiteral (1 / 4) (1 / 2) (1 / 4) I g (f x) (f xHat) ∧
      IsAcceptedModel (1 / 4) (1 / 2) (1 / 4) g x xHat (f x) (f xHat) ∧
      f xHat - f x ≤ -((1 / 4) * (1 / 2) - 2 * (1 / 64)) * (1 / 4) ^ 2 := by
  intro f x g σ I xHat
  let gradMap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u 0 - 1, u 1]
  have hgrad : ∀ u : EuclideanSpace ℝ (Fin 2), HasGradientAt f (gradMap u) u := fun u ↦ by
    let e0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 (1 : ℝ))
    let e1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 1 (1 : ℝ))
    have he0 : ∀ v : EuclideanSpace ℝ (Fin 2), e0 v = v 0 := fun v ↦ by
      simp [e0, PiLp.inner_apply, PiLp.single_apply]
    have he1 : ∀ v : EuclideanSpace ℝ (Fin 2), e1 v = v 1 := fun v ↦ by
      simp [e1, PiLp.inner_apply, PiLp.single_apply]
    have h0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 - 1) e0 u := by
      have hfun : (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 - 1) = fun v ↦ e0 v - 1 := by
        ext v; rw [he0 v]
      rw [hfun]; exact e0.hasFDerivAt.sub_const 1
    have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) e1 u := by
      rw [show (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) = ⇑e1 from funext fun v ↦ (he1 v).symm]
      exact e1.hasFDerivAt
    have h0sq : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0 - 1) ^ 2)
        ((2 * (u 0 - 1)) • e0) u := by
      have hfun : (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0 - 1) ^ 2) =
          fun v ↦ (v 0 - 1) * (v 0 - 1) := by ext v; ring
      rw [hfun]; convert h0.mul h0 using 1; ext v; simp [smul_eq_mul]; ring
    have h1sq : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 1) ^ 2)
        ((2 * u 1) • e1) u := by
      have hfun : (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 1) ^ 2) = fun v ↦ v 1 * v 1 := by
        ext v; ring
      rw [hfun]; convert h1.mul h1 using 1; ext v; simp [smul_eq_mul]; ring
    have hsum := (h0sq.add h1sq).const_mul (1 / 2 : ℝ)
    rw [hasGradientAt_iff_hasFDerivAt]; convert hsum using 1; ext v
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    simp [gradMap, he0, he1]; ring
  have hgrad_eq : gradient f = gradMap := funext fun u ↦ (hgrad u).gradient
  have hDiff : Differentiable ℝ f := fun u ↦ (hgrad u).differentiableAt
  have hLip : LipschitzWith (Real.toNNReal 1) (gradient f) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.coe_toNNReal 1 zero_le_one, one_mul, dist_eq_norm, dist_eq_norm, hgrad_eq,
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [gradMap]
  have hg_val : g 0 = -1 ∧ g 1 = 0 := by
    rw [show g = gradMap x from congr_fun hgrad_eq x]; simp [gradMap, x]
  have hg_norm : ‖g‖ = 1 := by
    have hsq : ‖g‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hg_val.1, hg_val.2]; norm_num
    nlinarith [norm_nonneg g]
  have hg_ne : g ≠ 0 := fun h ↦ by simp [h] at hg_norm
  have hscale : clippedStepScale 1 (1 / 4) g = 1 / 4 := by
    rw [clippedStepScale_eq_div_of_le zero_lt_one hg_ne (by rw [hg_norm]; norm_num), hg_norm,
      div_one]
  have hsort : σ ∈ sortingPerms (absVec (pihtClippedPoint 1 (1 / 4) x g)) := by
    rw [mem_sortingPerms_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | simp [σ, absVec_apply, pihtClippedPoint_apply, hg_val.1, hg_val.2, x]
  have hI : I = {0} := by ext i; fin_cases i <;> simp [I, σ, mem_topKIndices_iff]
  have hxHat_val : xHat 0 = 1 / 4 ∧ xHat 1 = 0 := by
    have hscale' : clippedStepScale 1 (4⁻¹ : ℝ) g = 1 / 4 := by simpa using hscale
    simp [xHat, hI, pihtTrialPoint_apply, hscale', hg_val.1, x]
  have hFO : IsFirstOrderAccurate 1 2 (1 / 4) f x g := by
    have h : IsFirstOrderAccurate (1 + 0) (2 * 1 + 0) (1 / 4) f x g :=
      isFirstOrderAccurate_of_lipschitz_gradient hDiff hLip zero_le_one (by simp [g])
    simpa using h
  have hF_acc : IsFuncEstimateAccurate (1 / 64) (1 / 4) f x xHat (f x) (f xHat) := by
    rw [isFuncEstimateAccurate_iff]; norm_num
  have hgI_norm : ‖subspaceProj I g‖ = 1 := by
    have hsq : ‖subspaceProj I g‖ ^ 2 = 1 := by
      rw [norm_subspaceProj_sq, hI, Finset.sum_singleton, hg_val.1]; norm_num
    nlinarith [norm_nonneg (subspaceProj I g)]
  have hfx : f x = 1 / 2 := by simp [f, x]
  have hfxHat : f xHat = 9 / 32 := by simp only [f, hxHat_val.1, hxHat_val.2]; norm_num
  have hpred_val : predictedDecrease g x xHat = 1 / 4 := by
    rw [predictedDecrease_def, PiLp.inner_apply, Fin.sum_univ_two]
    simp [hg_val.1, hg_val.2, hxHat_val.1, hxHat_val.2, x]
  have hLit : IsAcceptedLiteral (1 / 4) (1 / 2) (1 / 4) I g (f x) (f xHat) := by
    rw [isAcceptedLiteral_iff, hgI_norm, hfx, hfxHat]; norm_num
  have hMod : IsAcceptedModel (1 / 4) (1 / 2) (1 / 4) g x xHat (f x) (f xHat) :=
    isAcceptedModel_of_predictedDecrease (by decide : 1 ≤ 2) zero_lt_one (by norm_num)
      (by norm_num) zero_le_one (zero_mem_sparseSet 2 1) hsort hF_acc hFO
      (by rw [hpred_val]; norm_num)
  have hdec := (objective_decrease_of_isAcceptedModel (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num) hF_acc hMod).2
  exact ⟨zero_mem_sparseSet 2 1, hsort, hFO, hLit, hMod, hdec⟩

/-- Joint non-vacuity witness on $\mathbb{R}^2$ ($K = 1$) for the linear model accuracy framework:
for $f(u) = -u_0$ at $x = (1, 0)^T$ with exact gradient $g = (-1, 0)^T$, $\alpha = 1$,
$\delta = \delta_{\max} = 1 / 4$, $\kappa_f = 1 / 4$, $\kappa_g = 1$, $\eta_1 = 3 / 4$,
$\eta_2 = 1$, and $\varepsilon_f = 1 / 8$, the model accuracy condition `IsModelAccurate`,
Proposition 2 (`abs_sub_subspaceProj_inner_le_of_isModelAccurate`), Lemma 2
(`objective_decrease_of_step_norm`), and Lemma 4 (`isAcceptedLiteral_of_subspaceClipped`) hold
simultaneously. -/
theorem piht_fin_two_model_accurate_benchmark :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ -u 0
    let x : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let g : EuclideanSpace ℝ (Fin 2) := gradient f x
    let σ : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
    let I := topKIndices 1 σ
    let xHat := pihtTrialPoint 1 (1 / 4) I x g
    let xSub := subspaceClippedTrialPoint 1 (1 / 4) I x g
    x ∈ sparseSet 2 1 ∧
      inactiveSet x ⊆ I ∧
      σ ∈ sortingPerms (absVec (pihtClippedPoint 1 (1 / 4) x g)) ∧
      IsModelAccurate (1 / 4) 1 (1 / 4) I f x g ∧
      |f xHat - f x - ⟪subspaceProj I g, subspaceProj I (xHat - x)⟫_ℝ| ≤
        (1 / 4) * ‖subspaceProj I (xHat - x)‖ * (1 / 4 : ℝ) ^ 2 ∧
      (1 / (4 * 1 : ℝ)) * ‖xHat - x‖ ^ 2 ≤ f x - f xHat ∧
      IsAcceptedLiteral (3 / 4) 1 (1 / 4) I g (f x) (f xSub) := by
  intro f x g σ I xHat xSub
  let gVec : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 0]
  have hgrad : ∀ u : EuclideanSpace ℝ (Fin 2), HasGradientAt f gVec u := fun _ ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hlin : f = ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) gVec) := by
      ext v; rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp [f, gVec]
    rw [hlin]; exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) gVec).hasFDerivAt
  have hg_eq : g = gVec := (hgrad x).gradient
  have hinact : inactiveSet x = {0} := by ext i; fin_cases i <;> simp [x]
  have hx_mem : x ∈ sparseSet 2 1 := mem_sparseSet_iff.mpr
    (by rw [← card_inactiveSet_eq_l0Norm, hinact, Finset.card_singleton])
  have hg_val : g 0 = -1 ∧ g 1 = 0 := by rw [hg_eq]; simp [gVec]
  have hg_norm : ‖g‖ = 1 := by
    have hsq : ‖g‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hg_val.1, hg_val.2]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hg_ne : g ≠ 0 := fun h ↦ by simp [h] at hg_norm
  have hscale : clippedStepScale 1 (4⁻¹ : ℝ) g = 1 / 4 := by
    rw [show (4⁻¹ : ℝ) = 1 / 4 by norm_num, clippedStepScale_eq_div_of_le zero_lt_one hg_ne
      (by rw [hg_norm]; norm_num), hg_norm, div_one]
  have hsort : σ ∈ sortingPerms (absVec (pihtClippedPoint 1 (1 / 4) x g)) := by
    rw [mem_sortingPerms_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | simp [σ, absVec_apply, pihtClippedPoint_apply, hg_val.1, hg_val.2, x]
  have hI : I = {0} := by ext i; fin_cases i <;> simp [I, σ, mem_topKIndices_iff]
  have hsub : inactiveSet x ⊆ I := by simp [hinact, hI]
  have hM : IsModelAccurate (1 / 4) 1 (1 / 4) I f x g := by
    rw [isModelAccurate_iff]; intro y _
    refine ⟨by rw [(hgrad y).gradient, hg_eq, sub_self, norm_zero]; norm_num, ?_⟩
    have hlin : f y - f x - ⟪g, y - x⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [f, hg_val.1, hg_val.2]; ring
    rw [hlin, abs_zero]; positivity
  have hxHat_val : xHat 0 = 5 / 4 ∧ xHat 1 = 0 := by
    simp [xHat, hI, pihtTrialPoint_apply, hscale, hg_val.1, x]; norm_num
  have hnorm_xHat : ‖xHat - x‖ = 1 / 4 := by
    have hsq : ‖xHat - x‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [hxHat_val.1, hxHat_val.2, x]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hout : ∀ i ∉ I, xHat i = x i := fun i hi ↦ by
    fin_cases i
    · exact absurd (by simp [hI]) hi
    · simp [hxHat_val.2, x]
  have hproj_xHat : subspaceProj I (xHat - x) = xHat - x := by
    ext i; fin_cases i <;> simp [hI, hxHat_val.2, x]
  have hProp2 := abs_sub_subspaceProj_inner_le_of_isModelAccurate hM
    (by rw [hproj_xHat, hnorm_xHat]) hout
  have hstep : (1 / 4 : ℝ) ≤ (1 / (4 * 1 * (1 / 4) * (1 / 4))) * ‖x - xHat‖ := by
    rw [norm_sub_rev, hnorm_xHat]; norm_num
  have hLem2 := objective_decrease_of_step_norm (by decide : 1 ≤ 2) zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 4) (le_rfl : (1 / 4 : ℝ) ≤ 1 / 4)
    (by norm_num : (0 : ℝ) < 1 / 4) hx_mem hsort hM hstep
  have hpg : subspaceProj I g = g := by ext i; fin_cases i <;> simp [hI, hg_val.2]
  have hgI_norm : ‖subspaceProj I g‖ = 1 := by rw [hpg, hg_norm]
  have hF_acc : IsFuncEstimateAccurate (1 / 8) (1 / 4) f x xSub (f x) (f xSub) := by
    rw [isFuncEstimateAccurate_iff]; norm_num
  have hLem4 := isAcceptedLiteral_of_subspaceClipped hsub (by norm_num : (0 : ℝ) < 1 / 4)
    (le_rfl : (1 / 4 : ℝ) ≤ 1 / 4) (by norm_num : (3 / 4 : ℝ) < 1) (zero_lt_one : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hF_acc hM
    (by rw [hgI_norm]; norm_num)
  exact ⟨hx_mem, hsub, hsort, hM, hProp2, hLem2, hLem4⟩

end NonVacuityBenchmark

end Papers.arxiv_2409_01413
