module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Amrein, "Residual growth control for
   general maps and an approximate inverse function result", arXiv:2412.05324,
   https://arxiv.org/abs/2412.05324v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mario Amrein, "Residual growth control for
general maps and an approximate inverse function result", arXiv:2412.05324 (v1),
https://arxiv.org/abs/2412.05324v1 (Archiv der Mathematik, 2024,
https://doi.org/10.1007/s00013-024-02035-4). Original paper copyright (c) 2024 Mario Amrein,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2412_05324/README.md.
-/

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2412_05324.OdeMotivation

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.LinearAlgebra.Dimension.Finite
import Papers.arxiv_2412_05324.BanachCore

/-!
# Infinite-Dimensional Compact-Embedding Corollaries, Nonlinear `ℓ²` Witness, and Counterexamples

This module completes the infinite-dimensional theory of Mario Amrein, *Residual growth control for
general maps and an approximate inverse function result* (arXiv:2412.05324v1, Subsection 2.1), in
standard Lean axioms:

1. **`j`-continuous operator corollaries**: When both $\mathcal{F} : X \to Y$ and
   $\mathcal{A} : X \to \mathcal{L}(Y, Y)$ are continuous on $\overline{B}_r(x_0)$ with respect to
   the pullback topology along an injective compact linear map $j : X \to \widetilde{X}$ (or factor
   through continuous maps on $j(\overline{B}_r(x_0))$), boundedness above and attainment of
   $\kappa = \sup_{x \in \overline{B}_r(x_0)} \|\mathcal{A}(x) + \mathrm{Id}_Y\|$ follow
   automatically without an external `BddAbove` hypothesis, yielding self-contained Lipschitz
   residual-control path theorems and approximate inverse function theorems expressed directly in
   terms of `Papers.arxiv_2412_05324.residualDeviationSup` and
   `Papers.arxiv_2412_05324.residualHomotopy`.
2. **Concrete infinite-dimensional nonlinear witness on $\ell^2(\mathbb{N})$**: We prove that
   `lp (fun _ : ℕ ↦ ℝ) 2` is genuinely infinite-dimensional, construct the injective diagonal
   operator `diagCompactOp` with weights $2^{-n}$ and prove compactness of its closed-unit-ball
   image, and instantiate the factored path and approximate inverse theorems on a concrete
   non-affine quadratic perturbation on `lp (fun _ : ℕ ↦ ℝ) 2` with $\kappa = 1 / 4$.
3. **Counterexamples to reversed compact embedding on $\ell^2(\mathbb{N})$**: We verify that the
   standard basis sequence in the closed unit ball of `lp (fun _ : ℕ ↦ ℝ) 2` has no convergent
   subsequence, and that reversing the direction of the compact embedding (taking
   $\iota = \text{diagCompactOp} : \widetilde{X} \to X$ into $X = \ell^2(\mathbb{N})$) refutes the
   existence of an $\widetilde{X}$-valued residual-control path for $y_0(n) = 3^{-1} 2^{-n}$.

## Main declarations

- **Automatic-extremum `j`-continuous path and approximate inverse corollaries**:
  - `Papers.arxiv_2412_05324.exists_lipschitz_path_of_j_continuous_op`
  - `Papers.arxiv_2412_05324.exists_lipschitz_path_of_factored_maps`
  - `Papers.arxiv_2412_05324.exists_approx_inverse_neg_slope_of_j_continuous_op`
  - `Papers.arxiv_2412_05324.exists_approx_inverse_sub_id_of_j_continuous_op`
  - `Papers.arxiv_2412_05324.exists_approx_inverse_hasLineDerivAt_of_j_continuous_op`
- **Infinite-dimensional $\ell^2(\mathbb{N})$ compact operator and nonlinear witness**:
  - `Papers.arxiv_2412_05324.not_finiteDimensional_lp_two`
  - `Papers.arxiv_2412_05324.diagCompactOp`, `Papers.arxiv_2412_05324.diagCompactOp_def`,
    `Papers.arxiv_2412_05324.diagCompactOp_apply`,
    `Papers.arxiv_2412_05324.injective_diagCompactOp`,
    `Papers.arxiv_2412_05324.isCompact_image_closedBall_diagCompactOp`
  - `Papers.arxiv_2412_05324.nonlinearLpTwoMapTilde`,
  `Papers.arxiv_2412_05324.nonlinearLpTwoMapTilde_def`,
    `Papers.arxiv_2412_05324.nonlinearLpTwoMapTilde_zero`,
    `Papers.arxiv_2412_05324.continuous_nonlinearLpTwoMapTilde`
  - `Papers.arxiv_2412_05324.nonlinearLpTwoMap`,
  `Papers.arxiv_2412_05324.nonlinearLpTwoMap_def`,
    `Papers.arxiv_2412_05324.nonlinearLpTwoMap_apply`,
    `Papers.arxiv_2412_05324.nonlinearLpTwoMap_zero_ne_zero`,
    `Papers.arxiv_2412_05324.nonlinearLpTwoMap_not_affine`
  - `Papers.arxiv_2412_05324.dampedLpTwoOp`, `Papers.arxiv_2412_05324.dampedLpTwoOp_def`,
    `Papers.arxiv_2412_05324.dampedLpTwoOp_apply`,
    `Papers.arxiv_2412_05324.residualDeviationSup_dampedLpTwoOp`
  - `Papers.arxiv_2412_05324.exists_hasLineDerivAt_nonlinearLpTwoMap`
  - `Papers.arxiv_2412_05324.exists_nonlinear_lp_two_residual_path`
  - `Papers.arxiv_2412_05324.exists_nonlinear_lp_two_approx_inverse`
- **Counterexamples to the literal reversed compact-embedding prose**:
  - `Papers.arxiv_2412_05324.not_exists_subseq_convergent_lp_two_basis`
  - `Papers.arxiv_2412_05324.reversedEmbedTarget`,
  `Papers.arxiv_2412_05324.reversedEmbedTarget_def`,
    `Papers.arxiv_2412_05324.reversedEmbedTarget_apply`,
    `Papers.arxiv_2412_05324.mem_closedBall_reversedEmbedTarget`,
    `Papers.arxiv_2412_05324.notMem_range_diagCompactOp_reversedEmbedTarget`,
    `Papers.arxiv_2412_05324.counterexample_reversed_compact_embedding_lp_two`

## Source correspondence

References to arXiv:2412.05324v1:
- Subsection 2.1:
  `Papers.arxiv_2412_05324.exists_lipschitz_path_of_j_continuous_op`,
  `Papers.arxiv_2412_05324.exists_lipschitz_path_of_factored_maps`,
  `Papers.arxiv_2412_05324.exists_nonlinear_lp_two_residual_path`,
  `Papers.arxiv_2412_05324.not_exists_subseq_convergent_lp_two_basis`,
  `Papers.arxiv_2412_05324.counterexample_reversed_compact_embedding_lp_two`.
- Subsection 2.1:
  `Papers.arxiv_2412_05324.exists_approx_inverse_neg_slope_of_j_continuous_op`,
  `Papers.arxiv_2412_05324.exists_approx_inverse_sub_id_of_j_continuous_op`,
  `Papers.arxiv_2412_05324.exists_approx_inverse_hasLineDerivAt_of_j_continuous_op`,
  `Papers.arxiv_2412_05324.exists_nonlinear_lp_two_approx_inverse`.

## Formalization Notes

- Subsection 2.1 (`\label{theo:04}`, introductory paragraph) states that $\widetilde{X} \subseteq X$
  is compactly embedded in $X$ and equates this with every bounded sequence in $X$ having a
  subsequence in $\widetilde{X}$ converging in $X$. In an infinite-dimensional normed space such as
  $X = \ell^2(\mathbb{N})$, bounded sequences need not admit norm-convergent subsequences
  (`Papers.arxiv_2412_05324.not_exists_subseq_convergent_lp_two_basis`), and when $\widetilde{X}$
  is
  genuinely compactly embedded into $X$ via $\iota : \widetilde{X} \to X$, an affine map
  $\mathcal{F}(x) = x - y_0$ with $y_0 \in \overline{B}_1(0) \setminus \mathrm{range}(\iota)$ and
  $\mathcal{A}(x) = -\mathrm{Id}_X$ satisfies continuity of $\mathcal{F} \circ \iota$ and
  $\mathcal{A} \circ \iota$ and all directional-derivative assumptions while admitting no curve in
  $\mathrm{range}(\iota)$ meeting the residual bound
  (`Papers.arxiv_2412_05324.counterexample_reversed_compact_embedding_lp_two`). Placing the
  compact map in
  the forward direction $j : X \to \widetilde{X}$ yields the valid infinite-dimensional theorems
  (`Papers.arxiv_2412_05324.exists_lipschitz_path_of_j_continuous_op`,
  `Papers.arxiv_2412_05324.exists_lipschitz_path_of_factored_maps`).
-/

public section

namespace Papers.arxiv_2412_05324

/-! ### Complete `j`-continuous operator corollaries -/

section JContinuousCorollaries

variable {X X_tilde Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X_tilde] [NormedSpace ℝ X_tilde]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Infinite-dimensional Lipschitz residual-control path theorem under `j`-continuity of both `F`
and `A`: if `j : X →L[ℝ] X_tilde` is injective and maps the closed unit ball of `X` onto a compact
subset of `X_tilde`, both `F : X → Y` and `A : X → Y →L[ℝ] Y` are `j`-continuous on
`Metric.closedBall x₀ r` (`0 < r`), and at every `x ∈ Metric.ball x₀ r` there exists a direction
`h ∈ Metric.closedBall 0 r` along which the right-hand directional derivative of `F` equals
`A x (F x₀)`, then `residualDeviationSup A (Metric.closedBall x₀ r)` is attained on
`Metric.closedBall x₀ r` and there exists an `r`-Lipschitz, norm-continuous curve `x : ℝ → X` on
`[0, 1]` starting at `x₀`, remaining in `Metric.closedBall x₀ r`, and satisfying the homotopy
residual bound `‖residualHomotopy F x₀ (x t) t‖ ≤ κ * t * ‖F x₀‖` on `[0, 1]`. -/
theorem exists_lipschitz_path_of_j_continuous_op {j : X →L[ℝ] X_tilde} {x₀ : X} {r : ℝ}
    (hr : 0 < r) (hj_inj : Function.Injective j)
    (hcomp : IsCompact (j '' Metric.closedBall (0 : X) 1))
    {F : X → Y}
    (hF : ∀ ⦃x : X⦄, x ∈ Metric.closedBall x₀ r →
      Filter.Tendsto F
        (Filter.comap j (nhds (j x)) ⊓ Filter.principal (Metric.closedBall x₀ r))
        (nhds (F x)))
    {A : X → Y →L[ℝ] Y}
    (hA : ∀ ⦃x : X⦄, x ∈ Metric.closedBall x₀ r →
      Filter.Tendsto A
        (Filter.comap j (nhds (j x)) ⊓ Filter.principal (Metric.closedBall x₀ r))
        (nhds (A x)))
    (hdir : ∀ x ∈ Metric.ball x₀ r, ∃ h ∈ Metric.closedBall (0 : X) r,
      Filter.Tendsto (fun τ : ℝ ↦ τ⁻¹ • (F (x + τ • h) - F x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x (F x₀)))) :
    IsGreatest ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall x₀ r)
      (residualDeviationSup A (Metric.closedBall x₀ r)) ∧
    ∃ x : ℝ → X,
      x 0 = x₀ ∧
      LipschitzOnWith (Real.toNNReal r) x (Set.Icc 0 1) ∧
      ContinuousOn x (Set.Icc 0 1) ∧
      Set.MapsTo x (Set.Icc 0 1) (Metric.closedBall x₀ r) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖residualHomotopy F x₀ (x t) t‖ ≤
          residualDeviationSup A (Metric.closedBall x₀ r) * t * ‖F x₀‖ ∧
        ‖F (x t) - (1 - t) • F x₀‖ ≤
          residualDeviationSup A (Metric.closedBall x₀ r) * t * ‖F x₀‖ := by
  have hmax :
      IsGreatest ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall x₀ r)
        (residualDeviationSup A (Metric.closedBall x₀ r)) := by
    rw [residualDeviationSup_def]
    exact isGreatest_norm_add_id_on_closedBall hcomp x₀ hr hA
  have hbdd :
      BddAbove ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall x₀ r) :=
    bddAbove_norm_add_id_on_closedBall hcomp x₀ hr hA
  rcases exists_lipschitz_path_norm_sub_le hr hj_inj hcomp hF hbdd hdir with
    ⟨x, hx0, hlip, hcont, hmaps, hest⟩
  refine ⟨hmax, x, hx0, hlip, hcont, hmaps, fun t ht ↦ ?_⟩
  have hbound : ‖F (x t) - (1 - t) • F x₀‖ ≤
      residualDeviationSup A (Metric.closedBall x₀ r) * t * ‖F x₀‖ := by
    rw [residualDeviationSup_def]
    exact hest t ht
  rw [residualHomotopy_def]
  exact ⟨hbound, hbound⟩

/-- Factored specialization of `exists_lipschitz_path_of_j_continuous_op`: when `F` and `A` agree
on `Metric.closedBall x₀ r` (`0 < r`) with `F_tilde ∘ j` and `A_tilde ∘ j` for maps `F_tilde` and
`A_tilde` continuous on `j '' Metric.closedBall x₀ r`, the operator-norm deviation supremum is
attained and an `r`-Lipschitz residual-control path exists on `[0, 1]`. -/
theorem exists_lipschitz_path_of_factored_maps {j : X →L[ℝ] X_tilde} {x₀ : X} {r : ℝ}
    (hr : 0 < r) (hj_inj : Function.Injective j)
    (hcomp : IsCompact (j '' Metric.closedBall (0 : X) 1))
    {F : X → Y} {F_tilde : X_tilde → Y}
    (hF_tilde : ContinuousOn F_tilde (j '' Metric.closedBall x₀ r))
    (hF_eq : Set.EqOn F (F_tilde ∘ j) (Metric.closedBall x₀ r))
    {A : X → Y →L[ℝ] Y} {A_tilde : X_tilde → Y →L[ℝ] Y}
    (hA_tilde : ContinuousOn A_tilde (j '' Metric.closedBall x₀ r))
    (hA_eq : Set.EqOn A (A_tilde ∘ j) (Metric.closedBall x₀ r))
    (hdir : ∀ x ∈ Metric.ball x₀ r, ∃ h ∈ Metric.closedBall (0 : X) r,
      Filter.Tendsto (fun τ : ℝ ↦ τ⁻¹ • (F (x + τ • h) - F x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x (F x₀)))) :
    IsGreatest ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall x₀ r)
      (residualDeviationSup A (Metric.closedBall x₀ r)) ∧
    ∃ x : ℝ → X,
      x 0 = x₀ ∧
      LipschitzOnWith (Real.toNNReal r) x (Set.Icc 0 1) ∧
      ContinuousOn x (Set.Icc 0 1) ∧
      Set.MapsTo x (Set.Icc 0 1) (Metric.closedBall x₀ r) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖residualHomotopy F x₀ (x t) t‖ ≤
          residualDeviationSup A (Metric.closedBall x₀ r) * t * ‖F x₀‖ ∧
        ‖F (x t) - (1 - t) • F x₀‖ ≤
          residualDeviationSup A (Metric.closedBall x₀ r) * t * ‖F x₀‖ :=
  exists_lipschitz_path_of_j_continuous_op hr hj_inj hcomp
    (tendsto_comap_closedBall_of_continuousOn_image hF_tilde hF_eq)
    (tendsto_comap_closedBall_of_continuousOn_image hA_tilde hA_eq)
    hdir

/-- Infinite-dimensional approximate inverse theorem with negated one-sided directional derivatives
and automatic operator-norm boundedness from `j`-continuity of `A` on `Metric.closedBall 0 r`. -/
theorem exists_approx_inverse_neg_slope_of_j_continuous_op {j : X →L[ℝ] X_tilde} {r : ℝ}
    (hr : 0 < r) (hj_inj : Function.Injective j)
    (hcomp : IsCompact (j '' Metric.closedBall (0 : X) 1)) {Ψ : X → Y} (hΨ0 : Ψ 0 = 0)
    (hΨ : ∀ ⦃x : X⦄, x ∈ Metric.closedBall (0 : X) r →
      Filter.Tendsto Ψ
        (Filter.comap j (nhds (j x)) ⊓ Filter.principal (Metric.closedBall (0 : X) r))
        (nhds (Ψ x)))
    {A : X → Y →L[ℝ] Y}
    (hA : ∀ ⦃x : X⦄, x ∈ Metric.closedBall (0 : X) r →
      Filter.Tendsto A
        (Filter.comap j (nhds (j x)) ⊓ Filter.principal (Metric.closedBall (0 : X) r))
        (nhds (A x)))
    {g : Y}
    (hdir : ∀ x ∈ Metric.ball (0 : X) r, ∃ h ∈ Metric.closedBall (0 : X) r,
      Filter.Tendsto (fun τ : ℝ ↦ τ⁻¹ • (Ψ (x + τ • h) - Ψ x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(A x g)))) :
    IsGreatest ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall (0 : X) r)
      (residualDeviationSup A (Metric.closedBall (0 : X) r)) ∧
    ∃ u ∈ Metric.closedBall (0 : X) r,
      ‖Ψ u - g‖ ≤ residualDeviationSup A (Metric.closedBall (0 : X) r) * ‖g‖ := by
  have hmax :
      IsGreatest ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall (0 : X) r)
        (residualDeviationSup A (Metric.closedBall (0 : X) r)) := by
    rw [residualDeviationSup_def]
    exact isGreatest_norm_add_id_on_closedBall hcomp 0 hr hA
  have hbdd :
      BddAbove ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall (0 : X) r) :=
    bddAbove_norm_add_id_on_closedBall hcomp 0 hr hA
  rcases exists_approx_inverse_of_neg_slope hr hj_inj hcomp hΨ0 hΨ hbdd hdir with
    ⟨u, hu_mem, hu_est⟩
  refine ⟨hmax, u, hu_mem, ?_⟩
  rw [residualDeviationSup_def]
  exact hu_est

/-- Infinite-dimensional approximate inverse theorem for right-hand directional derivatives equal to
`A x g`, deriving attainment and boundedness of `‖A x - id‖` (`= ‖-A x + id‖`) automatically from
`j`-continuity of `A` on `Metric.closedBall 0 r`. -/
theorem exists_approx_inverse_sub_id_of_j_continuous_op {j : X →L[ℝ] X_tilde} {r : ℝ}
    (hr : 0 < r) (hj_inj : Function.Injective j)
    (hcomp : IsCompact (j '' Metric.closedBall (0 : X) 1)) {Ψ : X → Y} (hΨ0 : Ψ 0 = 0)
    (hΨ : ∀ ⦃x : X⦄, x ∈ Metric.closedBall (0 : X) r →
      Filter.Tendsto Ψ
        (Filter.comap j (nhds (j x)) ⊓ Filter.principal (Metric.closedBall (0 : X) r))
        (nhds (Ψ x)))
    {A : X → Y →L[ℝ] Y}
    (hA : ∀ ⦃x : X⦄, x ∈ Metric.closedBall (0 : X) r →
      Filter.Tendsto A
        (Filter.comap j (nhds (j x)) ⊓ Filter.principal (Metric.closedBall (0 : X) r))
        (nhds (A x)))
    {g : Y}
    (hdir : ∀ x ∈ Metric.ball (0 : X) r, ∃ h ∈ Metric.closedBall (0 : X) r,
      Filter.Tendsto (fun τ : ℝ ↦ τ⁻¹ • (Ψ (x + τ • h) - Ψ x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x g))) :
    IsGreatest ((fun x ↦ ‖A x - ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall (0 : X) r)
      (residualDeviationSup (-A) (Metric.closedBall (0 : X) r)) ∧
    ∃ u ∈ Metric.closedBall (0 : X) r,
      ‖Ψ u - g‖ ≤ residualDeviationSup (-A) (Metric.closedBall (0 : X) r) * ‖g‖ ∧
      ‖Ψ u - g‖ ≤
        sSup ((fun x ↦ ‖A x - ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall (0 : X) r) *
          ‖g‖ := by
  have hnorm_eq : (fun x : X ↦ ‖(-A) x + ContinuousLinearMap.id ℝ Y‖) =
      (fun x : X ↦ ‖A x - ContinuousLinearMap.id ℝ Y‖) := by
    ext x
    have hsub : (-A) x + ContinuousLinearMap.id ℝ Y = -(A x - ContinuousLinearMap.id ℝ Y) := by
      simp only [Pi.neg_apply]
      abel
    rw [hsub, norm_neg]
  have hA_neg : ∀ ⦃x : X⦄, x ∈ Metric.closedBall (0 : X) r →
      Filter.Tendsto (-A)
        (Filter.comap j (nhds (j x)) ⊓ Filter.principal (Metric.closedBall (0 : X) r))
        (nhds ((-A) x)) := fun x hx ↦ (hA hx).neg
  have hmax :
      IsGreatest ((fun x ↦ ‖A x - ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall (0 : X) r)
        (residualDeviationSup (-A) (Metric.closedBall (0 : X) r)) := by
    rw [residualDeviationSup_def, ← hnorm_eq]
    exact isGreatest_norm_add_id_on_closedBall hcomp 0 hr hA_neg
  have hbdd :
      BddAbove ((fun x ↦ ‖A x - ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall (0 : X) r) :=
    hmax.bddAbove
  rcases exists_approx_inverse_of_sub_id hr hj_inj hcomp hΨ0 hΨ hbdd hdir with
    ⟨u, hu_mem, hu_est⟩
  have hsup_eq :
      residualDeviationSup (-A) (Metric.closedBall (0 : X) r) =
        sSup ((fun x ↦ ‖A x - ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall (0 : X) r) := by
    rw [residualDeviationSup_def, hnorm_eq]
  exact ⟨hmax, u, hu_mem, hsup_eq.symm ▸ hu_est, hu_est⟩

/-- Infinite-dimensional approximate inverse theorem under two-sided line derivatives
`HasLineDerivAt ℝ Ψ (A x g) x h`, deriving attainment and boundedness of
`residualDeviationSup A (Metric.closedBall 0 r)` automatically from `j`-continuity of `A`. -/
theorem exists_approx_inverse_hasLineDerivAt_of_j_continuous_op {j : X →L[ℝ] X_tilde} {r : ℝ}
    (hr : 0 < r) (hj_inj : Function.Injective j)
    (hcomp : IsCompact (j '' Metric.closedBall (0 : X) 1)) {Ψ : X → Y} (hΨ0 : Ψ 0 = 0)
    (hΨ : ∀ ⦃x : X⦄, x ∈ Metric.closedBall (0 : X) r →
      Filter.Tendsto Ψ
        (Filter.comap j (nhds (j x)) ⊓ Filter.principal (Metric.closedBall (0 : X) r))
        (nhds (Ψ x)))
    {A : X → Y →L[ℝ] Y}
    (hA : ∀ ⦃x : X⦄, x ∈ Metric.closedBall (0 : X) r →
      Filter.Tendsto A
        (Filter.comap j (nhds (j x)) ⊓ Filter.principal (Metric.closedBall (0 : X) r))
        (nhds (A x)))
    {g : Y}
    (hdir : ∀ x ∈ Metric.ball (0 : X) r, ∃ h ∈ Metric.closedBall (0 : X) r,
      HasLineDerivAt ℝ Ψ (A x g) x h) :
    IsGreatest ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall (0 : X) r)
      (residualDeviationSup A (Metric.closedBall (0 : X) r)) ∧
    ∃ u ∈ Metric.closedBall (0 : X) r,
      ‖Ψ u - g‖ ≤ residualDeviationSup A (Metric.closedBall (0 : X) r) * ‖g‖ := by
  have hmax :
      IsGreatest ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall (0 : X) r)
        (residualDeviationSup A (Metric.closedBall (0 : X) r)) := by
    rw [residualDeviationSup_def]
    exact isGreatest_norm_add_id_on_closedBall hcomp 0 hr hA
  have hbdd :
      BddAbove ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' Metric.closedBall (0 : X) r) :=
    bddAbove_norm_add_id_on_closedBall hcomp 0 hr hA
  rcases exists_approx_inverse_of_hasLineDerivAt hr hj_inj hcomp hΨ0 hΨ hbdd hdir with
    ⟨u, hu_mem, hu_est⟩
  refine ⟨hmax, u, hu_mem, ?_⟩
  rw [residualDeviationSup_def]
  exact hu_est

end JContinuousCorollaries

/-! ### Infinite-dimensional compact operator and nonlinear witness on `ℓ²(ℕ)` -/

section LpTwoCompactNonlinearWitness

private lemma linearIndependent_lp_two_single :
    LinearIndependent ℝ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) := by
  rw [linearIndependent_iff']
  intro s g hg j hj
  have heval : (∑ i ∈ s, g i • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ)) j = 0 := by
    rw [hg]
    rfl
  rw [lp.coeFn_sum, Finset.sum_apply] at heval
  have hsum : (∑ i ∈ s, (g i • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ)) j) = g j := by
    trans ∑ i ∈ s, if i = j then g j else 0
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        simp
      · rw [Pi.single_eq_of_ne (Ne.symm hij), ite_eq_right hij, mul_zero]
    · simp [hj]
  exact hsum.symm.trans heval

/-- The sequence space `lp (fun _ : ℕ ↦ ℝ) 2` ($\ell^2(\mathbb{N})$) is infinite-dimensional over
$\mathbb{R}$. -/
theorem not_finiteDimensional_lp_two : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  exact Module.Finite.not_linearIndependent_of_infinite _ linearIndependent_lp_two_single

private lemma half_pow_sq (n : ℕ) : ((2 : ℝ)⁻¹ ^ n) ^ 2 = (4 : ℝ)⁻¹ ^ n := by
  rw [← pow_mul, mul_comm n 2, pow_mul]
  norm_num

private lemma lp_two_norm_sq (w : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖w‖ ^ 2 = ∑' n : ℕ, (w n) ^ 2 := by
  have hpos : 0 < (2 : ENNReal).toReal := by norm_num
  have hrpow := lp.norm_rpow_eq_tsum hpos w
  have htoReal : (2 : ENNReal).toReal = 2 := by norm_num
  rw [htoReal, Real.rpow_two] at hrpow
  refine hrpow.trans (tsum_congr fun n ↦ ?_)
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma memℓp_diag_half_pow (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n * u n) 2 := by
  refine u.prop.mono' fun n ↦ ?_
  have hpow_nonneg : 0 ≤ (2 : ℝ)⁻¹ ^ n := by positivity
  have hpow_le : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [norm_mul, Real.norm_of_nonneg hpow_nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) hpow_le

/-- The injective diagonal compact continuous linear operator on $\ell^2(\mathbb{N})$ sending a
square-summable sequence $u$ to $n \mapsto 2^{-n} u_n$. -/
noncomputable def diagCompactOp : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun n ↦ (2 : ℝ)⁻¹ ^ n * u n, memℓp_diag_half_pow u⟩
      map_add' := fun u v ↦ by
        ext n
        exact mul_add _ (u n) (v n)
      map_smul' := fun c u ↦ by
        ext n
        change (2 : ℝ)⁻¹ ^ n * (c * u n) = c * ((2 : ℝ)⁻¹ ^ n * u n)
        ring }
    1
    (fun u ↦ by
      rw [one_mul]
      refine lp.norm_mono (by norm_num) fun n ↦ ?_
      have hpow_nonneg : 0 ≤ (2 : ℝ)⁻¹ ^ n := by positivity
      have hpow_le : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      change ‖(2 : ℝ)⁻¹ ^ n * u n‖ ≤ ‖u n‖
      rw [norm_mul, Real.norm_of_nonneg hpow_nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) hpow_le)

/-- Explicit sequence formula for `diagCompactOp`. -/
theorem diagCompactOp_def (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    (diagCompactOp u : ℕ → ℝ) = fun n ↦ (2 : ℝ)⁻¹ ^ n * u n := by rfl

@[simp, grind =]
theorem diagCompactOp_apply (u : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    diagCompactOp u n = (2 : ℝ)⁻¹ ^ n * u n := by rfl

/-- The diagonal operator `diagCompactOp` is injective on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem injective_diagCompactOp : Function.Injective diagCompactOp := by
  intro u v huv
  ext n
  have hn : diagCompactOp u n = diagCompactOp v n := congrArg (fun w ↦ w n) huv
  simp only [diagCompactOp_apply] at hn
  exact mul_left_cancel₀ (pow_ne_zero n (by norm_num)) hn

/-- The image of the closed unit ball of `lp (fun _ : ℕ ↦ ℝ) 2` under `diagCompactOp` is compact in
the $\ell^2(\mathbb{N})$ norm topology. -/
theorem isCompact_image_closedBall_diagCompactOp :
    IsCompact (diagCompactOp '' Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) := by
  refine IsSeqCompact.isCompact fun y hy ↦ ?_
  choose u hu_ball hu_eq using hy
  have hu_norm : ∀ k : ℕ, ‖u k‖ ≤ 1 := fun k ↦ by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hu_ball k
  let K : Set (ℕ → ℝ) := Set.pi Set.univ fun _ : ℕ ↦ Set.Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hu_K : ∀ k : ℕ, (u k : ℕ → ℝ) ∈ K := by
    intro k n _
    refine abs_le.mp ?_
    rw [← Real.norm_eq_abs]
    exact (lp.norm_apply_le_norm (by norm_num) (u k) n).trans (hu_norm k)
  rcases hK.tendsto_subseq hu_K with ⟨c, hc_K, φ, hφ, hc_lim⟩
  have hsub_bdd : Bornology.IsBounded (Set.range fun m : ℕ ↦ u (φ m)) := by
    refine (Metric.isBounded_closedBall
      (x := (0 : lp (fun _ : ℕ ↦ ℝ) 2)) (r := 1)).subset ?_
    rintro _ ⟨m, rfl⟩
    exact hu_ball (φ m)
  have hc_mem : Memℓp c 2 := lp.memℓp_of_tendsto hsub_bdd hc_lim
  let u_lim : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨c, hc_mem⟩
  have hu_lim_ball : u_lim ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact lp.norm_le_of_tendsto (Filter.Eventually.of_forall fun m ↦ hu_norm (φ m)) hc_lim
  have hsq_tendsto :
      Filter.Tendsto (fun m : ℕ ↦ ‖diagCompactOp (u (φ m)) - diagCompactOp u_lim‖ ^ 2)
        Filter.atTop (nhds 0) := by
    have hsq_eq : (fun m : ℕ ↦ ‖diagCompactOp (u (φ m)) - diagCompactOp u_lim‖ ^ 2) =
        fun m : ℕ ↦ ∑' n : ℕ, (4 : ℝ)⁻¹ ^ n * (u (φ m) n - c n) ^ 2 := by
      ext m
      rw [lp_two_norm_sq]
      refine tsum_congr fun n ↦ ?_
      change ((2 : ℝ)⁻¹ ^ n * u (φ m) n - (2 : ℝ)⁻¹ ^ n * c n) ^ 2 =
        (4 : ℝ)⁻¹ ^ n * (u (φ m) n - c n) ^ 2
      calc ((2 : ℝ)⁻¹ ^ n * u (φ m) n - (2 : ℝ)⁻¹ ^ n * c n) ^ 2
          = ((2 : ℝ)⁻¹ ^ n) ^ 2 * (u (φ m) n - c n) ^ 2 := by ring
        _ = (4 : ℝ)⁻¹ ^ n * (u (φ m) n - c n) ^ 2 := by rw [half_pow_sq]
    rw [hsq_eq]
    have hbound_sum : Summable (fun n : ℕ ↦ (4 : ℝ) * (4 : ℝ)⁻¹ ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 4
    have hterm_lim : ∀ n : ℕ,
        Filter.Tendsto (fun m : ℕ ↦ (4 : ℝ)⁻¹ ^ n * (u (φ m) n - c n) ^ 2)
          Filter.atTop (nhds (0 : ℝ)) := by
      intro n
      have hcoord : Filter.Tendsto (fun m : ℕ ↦ u (φ m) n) Filter.atTop (nhds (c n)) :=
        tendsto_pi_nhds.mp hc_lim n
      have hzero : (4 : ℝ)⁻¹ ^ n * (c n - c n) ^ 2 = 0 := by ring
      rw [← hzero]
      exact ((hcoord.sub tendsto_const_nhds).pow 2).const_mul ((4 : ℝ)⁻¹ ^ n)
    have hdom : ∀ᶠ m : ℕ in Filter.atTop, ∀ n : ℕ,
        ‖(4 : ℝ)⁻¹ ^ n * (u (φ m) n - c n) ^ 2‖ ≤ (4 : ℝ) * (4 : ℝ)⁻¹ ^ n := by
      refine Filter.Eventually.of_forall fun m n ↦ ?_
      have hum_abs : |u (φ m) n| ≤ 1 := abs_le.mpr (hu_K (φ m) n trivial)
      have hc_abs : |c n| ≤ 1 := abs_le.mpr (hc_K n trivial)
      have hdiff_abs : |u (φ m) n - c n| ≤ 2 := by
        calc |u (φ m) n - c n| ≤ |u (φ m) n| + |c n| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add hum_abs hc_abs
          _ = 2 := by norm_num
      have hdiff_sq : (u (φ m) n - c n) ^ 2 ≤ 4 := by
        nlinarith [sq_abs (u (φ m) n - c n), abs_nonneg (u (φ m) n - c n)]
      have hnonneg : 0 ≤ (4 : ℝ)⁻¹ ^ n * (u (φ m) n - c n) ^ 2 := by positivity
      rw [Real.norm_of_nonneg hnonneg, mul_comm (4 : ℝ)]
      exact mul_le_mul_of_nonneg_left hdiff_sq (by positivity)
    simpa using tendsto_tsum_of_dominated_convergence hbound_sum hterm_lim hdom
  have hnorm_tendsto :
      Filter.Tendsto (fun m : ℕ ↦ ‖diagCompactOp (u (φ m)) - diagCompactOp u_lim‖)
        Filter.atTop (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun m ↦ ?_
    exact Real.sqrt_sq (norm_nonneg _)
  refine ⟨diagCompactOp u_lim, Set.mem_image_of_mem diagCompactOp hu_lim_ball, φ, hφ, ?_⟩
  have hlim_op : Filter.Tendsto (fun m : ℕ ↦ diagCompactOp (u (φ m)))
      Filter.atTop (nhds (diagCompactOp u_lim)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tendsto
  exact hlim_op.congr fun m ↦ hu_eq (φ m)

/-- Concrete nonlinear map $\widetilde{\mathcal{F}} : \ell^2(\mathbb{N}) \to \ell^2(\mathbb{N})$
defined by
$\widetilde{\mathcal{F}}(v) = v + \tfrac{1}{8} v_0^2 e_0 - (\tfrac{1}{4} e_0 + \tfrac{1}{8} e_1)$.
-/
noncomputable def nonlinearLpTwoMapTilde (v : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  v + ((8 : ℝ)⁻¹ * (v 0) ^ 2) • lp.single 2 0 (1 : ℝ) -
    ((4 : ℝ)⁻¹ • lp.single 2 0 (1 : ℝ) + (8 : ℝ)⁻¹ • lp.single 2 1 (1 : ℝ))

/-- Explicit formula for `nonlinearLpTwoMapTilde`. -/
theorem nonlinearLpTwoMapTilde_def (v : lp (fun _ : ℕ ↦ ℝ) 2) :
    nonlinearLpTwoMapTilde v =
      v + ((8 : ℝ)⁻¹ * (v 0) ^ 2) • lp.single 2 0 (1 : ℝ) -
        ((4 : ℝ)⁻¹ • lp.single 2 0 (1 : ℝ) + (8 : ℝ)⁻¹ • lp.single 2 1 (1 : ℝ)) := by rfl

@[simp, grind =]
theorem nonlinearLpTwoMapTilde_zero :
    nonlinearLpTwoMapTilde 0 =
      -((4 : ℝ)⁻¹ • lp.single 2 0 (1 : ℝ) + (8 : ℝ)⁻¹ • lp.single 2 1 (1 : ℝ)) := by
  simp [nonlinearLpTwoMapTilde]

/-- Continuity of the concrete nonlinear map `nonlinearLpTwoMapTilde` on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem continuous_nonlinearLpTwoMapTilde : Continuous nonlinearLpTwoMapTilde := by
  have heval0 : Continuous (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) :=
    (lp.lipschitzWith_one_eval 2 0).continuous
  have hquad : Continuous (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (8 : ℝ)⁻¹ * (v 0) ^ 2) :=
    continuous_const.mul (heval0.pow 2)
  exact (continuous_id.add (hquad.smul continuous_const)).sub continuous_const

/-- Concrete infinite-dimensional nonlinear map
$\mathcal{F} = \widetilde{\mathcal{F}} \circ \text{diagCompactOp}$ on $\ell^2(\mathbb{N})$. -/
noncomputable def nonlinearLpTwoMap (u : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  nonlinearLpTwoMapTilde (diagCompactOp u)

/-- Explicit formula for `nonlinearLpTwoMap`. -/
theorem nonlinearLpTwoMap_def (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    nonlinearLpTwoMap u = nonlinearLpTwoMapTilde (diagCompactOp u) := by rfl

@[simp, grind =]
theorem nonlinearLpTwoMap_apply (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    nonlinearLpTwoMap u = nonlinearLpTwoMapTilde (diagCompactOp u) := by rfl

/-- At the initial point $x_0 = 0$, the residual `nonlinearLpTwoMap 0` is nonzero. -/
theorem nonlinearLpTwoMap_zero_ne_zero : nonlinearLpTwoMap 0 ≠ 0 := by
  intro h0
  have heval : nonlinearLpTwoMap 0 0 = 0 := by
    rw [h0]
    rfl
  simp only [nonlinearLpTwoMap_apply, map_zero, nonlinearLpTwoMapTilde_zero, lp.coeFn_neg,
    lp.coeFn_add, lp.coeFn_smul, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, lp.single_apply,
    smul_eq_mul] at heval
  have h10 : (0 : ℕ) ≠ 1 := by decide
  rw [Pi.single_eq_same, Pi.single_eq_of_ne h10] at heval
  norm_num at heval

/-- The map `nonlinearLpTwoMap` is genuinely non-affine: the midpoint-symmetry identity
$\mathcal{F}(e_0) + \mathcal{F}(-e_0) = 2\mathcal{F}(0)$ fails at $e_0 = \text{single}(0, 1)$. -/
theorem nonlinearLpTwoMap_not_affine :
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    nonlinearLpTwoMap e₀ + nonlinearLpTwoMap (-e₀) ≠ (2 : ℝ) • nonlinearLpTwoMap 0 := by
  intro e₀ haff
  have heval : (nonlinearLpTwoMap e₀ + nonlinearLpTwoMap (-e₀)) 0 =
      ((2 : ℝ) • nonlinearLpTwoMap 0) 0 := congrArg (fun w ↦ w 0) haff
  have h10 : (0 : ℕ) ≠ 1 := by decide
  simp only [e₀, nonlinearLpTwoMap_apply, nonlinearLpTwoMapTilde_def, map_neg, map_zero,
    lp.coeFn_add, lp.coeFn_sub, lp.coeFn_neg, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
    Pi.neg_apply, Pi.smul_apply, diagCompactOp_apply, lp.single_apply, smul_eq_mul, pow_zero,
    Pi.single_eq_same, Pi.single_eq_of_ne h10] at heval
  norm_num at heval

/-- Constant damped operator map $\mathcal{A}(x) = -\tfrac{3}{4}\,\mathrm{Id}_{\ell^2(\mathbb{N})}$
on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def dampedLpTwoOp :
    lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  fun _ ↦ -((3 / 4 : ℝ) • ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2))

/-- Explicit formula for `dampedLpTwoOp`. -/
theorem dampedLpTwoOp_def (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    dampedLpTwoOp u = -((3 / 4 : ℝ) • ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := by rfl

@[simp, grind =]
theorem dampedLpTwoOp_apply (u w : lp (fun _ : ℕ ↦ ℝ) 2) :
    dampedLpTwoOp u w = -((3 / 4 : ℝ) • w) := by rfl

/-- On any nonempty subset $U \subseteq \ell^2(\mathbb{N})$ (in particular on the closed unit ball),
the operator-norm deviation supremum of `dampedLpTwoOp` equals $1 / 4$. -/
theorem residualDeviationSup_dampedLpTwoOp {U : Set (lp (fun _ : ℕ ↦ ℝ) 2)} (hU : U.Nonempty) :
    residualDeviationSup dampedLpTwoOp U = 1 / 4 := by
  have hop_eq : (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦
      ‖dampedLpTwoOp x + ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)‖) = fun _ ↦ 1 / 4 := by
    ext x
    have hlin : dampedLpTwoOp x + ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) =
        (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
      rw [dampedLpTwoOp_def]
      module
    have hnt : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) :=
      ⟨lp.single 2 0 (1 : ℝ), 0, fun h ↦ by
        have h1 : lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) 0 = 0 := congrArg (fun v ↦ v 0) h
        simp at h1⟩
    rw [hlin, norm_smul, ContinuousLinearMap.norm_id, mul_one]
    norm_num
  rw [residualDeviationSup_def, hop_eq, hU.image_const, csSup_singleton]

private lemma hasLineDerivAt_nonlinearLpTwoMap_any (x h : lp (fun _ : ℕ ↦ ℝ) 2) :
    HasLineDerivAt ℝ nonlinearLpTwoMap
      (diagCompactOp h + ((x 0 / 4) * h 0) • lp.single 2 0 (1 : ℝ)) x h := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let e₁ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 (1 : ℝ)
  change HasDerivAt (fun t : ℝ ↦ nonlinearLpTwoMap (x + t • h))
    (diagCompactOp h + ((x 0 / 4) * h 0) • e₀) 0
  have hfun : (fun t : ℝ ↦ nonlinearLpTwoMap (x + t • h)) =
      fun t : ℝ ↦ diagCompactOp (x + t • h) +
        ((8 : ℝ)⁻¹ * (x 0 + t * h 0) ^ 2) • e₀ -
        ((4 : ℝ)⁻¹ • e₀ + (8 : ℝ)⁻¹ • e₁) := by
    funext t
    have h0 : diagCompactOp (x + t • h) 0 = x 0 + t * h 0 := by
      rw [diagCompactOp_apply, pow_zero, one_mul]
      rfl
    rw [nonlinearLpTwoMap_apply, nonlinearLpTwoMapTilde_def, h0]
  rw [hfun]
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x
  have hdiag : HasDerivAt (fun t : ℝ ↦ diagCompactOp (x + t • h)) (diagCompactOp h) 0 :=
    diagCompactOp.hasFDerivAt.comp_hasDerivAt 0 hline
  have hcoord : HasDerivAt (fun t : ℝ ↦ x 0 + t * h 0) (h 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h 0)).const_add (x 0)
  have hsq : HasDerivAt (fun t : ℝ ↦ (8 : ℝ)⁻¹ * (x 0 + t * h 0) ^ 2)
      ((x 0 / 4) * h 0) 0 := by
    convert (hcoord.pow 2).const_mul (8 : ℝ)⁻¹ using 1
    simp only [Nat.cast_ofNat, zero_mul, add_zero, Nat.add_one_sub_one, pow_one]
    ring
  have hquad_vec :
      HasDerivAt (fun t : ℝ ↦ ((8 : ℝ)⁻¹ * (x 0 + t * h 0) ^ 2) • e₀)
        (((x 0 / 4) * h 0) • e₀) 0 :=
    hsq.smul_const e₀
  simpa using (hdiag.add hquad_vec).sub_const ((4 : ℝ)⁻¹ • e₀ + (8 : ℝ)⁻¹ • e₁)

/-- At every point $x$ in the open unit ball of $\ell^2(\mathbb{N})$, there exists a direction $h$
in the closed unit ball along which `nonlinearLpTwoMap` has two-sided line derivative (and hence
right-hand directional derivative) equal to `dampedLpTwoOp x (nonlinearLpTwoMap 0)`. -/
theorem exists_hasLineDerivAt_nonlinearLpTwoMap {x : lp (fun _ : ℕ ↦ ℝ) 2}
    (hx : x ∈ Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) :
    ∃ h ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1,
      HasLineDerivAt ℝ nonlinearLpTwoMap (dampedLpTwoOp x (nonlinearLpTwoMap 0)) x h ∧
      Filter.Tendsto (fun τ : ℝ ↦ τ⁻¹ • (nonlinearLpTwoMap (x + τ • h) - nonlinearLpTwoMap x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (dampedLpTwoOp x (nonlinearLpTwoMap 0))) := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let e₁ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 (1 : ℝ)
  have hx_norm : ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
  have hx0_abs : |x 0| < 1 := by
    rw [← Real.norm_eq_abs]
    exact (lp.norm_apply_le_norm (by norm_num) x 0).trans_lt hx_norm
  have hden_gt : 3 / 4 < 1 + x 0 / 4 := by linarith [(abs_lt.mp hx0_abs).1]
  have hden_pos : 0 < 1 + x 0 / 4 := by linarith
  let c₀ : ℝ := (3 / 16 : ℝ) / (1 + x 0 / 4)
  let h : lp (fun _ : ℕ ↦ ℝ) 2 := c₀ • e₀ + (3 / 16 : ℝ) • e₁
  have hc₀_nonneg : 0 ≤ c₀ := div_nonneg (by norm_num) hden_pos.le
  have hc₀_le : c₀ ≤ 1 / 4 := by
    rw [div_le_iff₀ hden_pos]
    linarith
  have hh_ball : h ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm0 : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single]
    have hnorm1 : ‖e₁‖ = 1 := by simp [e₁, lp.norm_single]
    calc ‖h‖
        ≤ ‖c₀ • e₀‖ + ‖(3 / 16 : ℝ) • e₁‖ := norm_add_le _ _
      _ = c₀ * 1 + (3 / 16 : ℝ) * 1 := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₀_nonneg,
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 16), hnorm0, hnorm1]
      _ ≤ 1 / 4 + 3 / 16 := by linarith
      _ ≤ 1 := by norm_num
  have hderiv_val :
      diagCompactOp h + ((x 0 / 4) * h 0) • e₀ =
        dampedLpTwoOp x (nonlinearLpTwoMap 0) := by
    have hh0 : h 0 = c₀ := by
      change c₀ * e₀ 0 + (3 / 16 : ℝ) * e₁ 0 = c₀
      simp [e₀, e₁]
    have hdiag_e0 : diagCompactOp e₀ = e₀ := by
      ext n
      by_cases hn : n = 0
      · subst hn; simp [e₀]
      · simp [e₀, Pi.single_eq_of_ne hn]
    have hdiag_e1 : diagCompactOp e₁ = (2 : ℝ)⁻¹ • e₁ := by
      ext n
      by_cases hn : n = 1
      · subst hn; simp [e₁]
      · simp [e₁, Pi.single_eq_of_ne hn]
    have hcancel : (x 0 / 4) * c₀ = 3 / 16 - c₀ := by
      have hfac : c₀ + (x 0 / 4) * c₀ = 3 / 16 := by
        calc c₀ + (x 0 / 4) * c₀ = (1 + x 0 / 4) * c₀ := by ring
          _ = 3 / 16 := mul_div_cancel₀ _ hden_pos.ne'
      linarith
    have hF0 : nonlinearLpTwoMap 0 = -((4 : ℝ)⁻¹ • e₀ + (8 : ℝ)⁻¹ • e₁) := by
      rw [nonlinearLpTwoMap_def, map_zero, nonlinearLpTwoMapTilde_def]
      simp [e₀, e₁]
    have hdigh : diagCompactOp h = c₀ • e₀ + (3 / 16 : ℝ) • ((2 : ℝ)⁻¹ • e₁) := by
      simp only [h, map_add, map_smul, hdiag_e0, hdiag_e1]
    rw [hh0, hcancel, hdigh, hF0, dampedLpTwoOp_apply]
    module
  have hline : HasLineDerivAt ℝ nonlinearLpTwoMap (dampedLpTwoOp x (nonlinearLpTwoMap 0)) x h := by
    rw [← hderiv_val]
    exact hasLineDerivAt_nonlinearLpTwoMap_any x h
  exact ⟨h, hh_ball, hline, hline.tendsto_slope_zero_right⟩

/-- Concrete infinite-dimensional instantiation on $\ell^2(\mathbb{N})$: the genuinely
infinite-dimensional space `lp (fun _ : ℕ ↦ ℝ) 2`, the compact diagonal operator `diagCompactOp`,
the non-affine map `nonlinearLpTwoMap` ($\mathcal{F}(0) \neq 0$), and the damped operator
`dampedLpTwoOp` ($\kappa = 1 / 4$) jointly satisfy all hypotheses of
`exists_lipschitz_path_of_factored_maps` on the unit ball and admit a $1$-Lipschitz path
$x : [0, 1] \to \overline{B}_1(0)$ with
$\|\mathcal{F}(x(t)) - (1 - t)\mathcal{F}(0)\| \le \tfrac{1}{4} t \|\mathcal{F}(0)\|$. -/
theorem exists_nonlinear_lp_two_residual_path :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    nonlinearLpTwoMap 0 ≠ 0 ∧
    residualDeviationSup dampedLpTwoOp
      (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) = 1 / 4 ∧
    ∃ x : ℝ → lp (fun _ : ℕ ↦ ℝ) 2,
      x 0 = 0 ∧
      LipschitzOnWith 1 x (Set.Icc 0 1) ∧
      ContinuousOn x (Set.Icc 0 1) ∧
      Set.MapsTo x (Set.Icc 0 1) (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖residualHomotopy nonlinearLpTwoMap 0 (x t) t‖ ≤
          (1 / 4 : ℝ) * t * ‖nonlinearLpTwoMap 0‖ ∧
        ‖nonlinearLpTwoMap (x t) - (1 - t) • nonlinearLpTwoMap 0‖ ≤
          (1 / 4 : ℝ) * t * ‖nonlinearLpTwoMap 0‖ := by
  have hκ : residualDeviationSup dampedLpTwoOp
      (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) = 1 / 4 :=
    residualDeviationSup_dampedLpTwoOp ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let A_tilde : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    fun _ ↦ -((3 / 4 : ℝ) • ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
  rcases (exists_lipschitz_path_of_factored_maps
      (j := diagCompactOp) (x₀ := (0 : lp (fun _ : ℕ ↦ ℝ) 2)) (r := 1)
      zero_lt_one injective_diagCompactOp isCompact_image_closedBall_diagCompactOp
      continuous_nonlinearLpTwoMapTilde.continuousOn (fun _ _ ↦ rfl)
      (F_tilde := nonlinearLpTwoMapTilde) (F := nonlinearLpTwoMap)
      (A_tilde := A_tilde) (A := dampedLpTwoOp)
      continuousOn_const (fun _ _ ↦ rfl)
      (fun x hx ↦ by
        rcases exists_hasLineDerivAt_nonlinearLpTwoMap hx with ⟨h, hh_mem, -, hh_slope⟩
        exact ⟨h, hh_mem, hh_slope⟩)).2 with ⟨x, hx0, hlip, hcont, hmaps, hest⟩
  refine ⟨not_finiteDimensional_lp_two, nonlinearLpTwoMap_zero_ne_zero, hκ, x, hx0, ?_, hcont,
    hmaps, fun t ht ↦ ?_⟩
  · simpa using hlip
  · simpa only [hκ] using hest t ht

/-- Concrete infinite-dimensional approximate inverse instantiation on $\ell^2(\mathbb{N})$: for
$\Psi(u) = \mathcal{F}(u) - \mathcal{F}(0)$ (satisfying $\Psi(0) = 0$) and nonzero target
$g = -\mathcal{F}(0)$, there exists $u$ in the closed unit ball of `lp (fun _ : ℕ ↦ ℝ) 2` with
$\|\Psi(u) - g\| \le \tfrac{1}{4}\|g\|$. -/
theorem exists_nonlinear_lp_two_approx_inverse :
    let Ψ : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 :=
      fun u ↦ nonlinearLpTwoMap u - nonlinearLpTwoMap 0
    let g : lp (fun _ : ℕ ↦ ℝ) 2 := -nonlinearLpTwoMap 0
    Ψ 0 = 0 ∧
      g ≠ 0 ∧
      ∃ u ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1,
        ‖Ψ u - g‖ ≤ (1 / 4 : ℝ) * ‖g‖ := by
  intro Ψ g
  have hΨ0 : Ψ 0 = 0 := sub_self _
  have hg_ne : g ≠ 0 := neg_ne_zero.mpr nonlinearLpTwoMap_zero_ne_zero
  have hΨ_cont : ∀ ⦃x : lp (fun _ : ℕ ↦ ℝ) 2⦄,
      x ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 →
        Filter.Tendsto Ψ
          (Filter.comap diagCompactOp (nhds (diagCompactOp x)) ⊓
            Filter.principal (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1))
          (nhds (Ψ x)) :=
    tendsto_comap_closedBall_of_continuousOn_image
      (G := fun v ↦ nonlinearLpTwoMapTilde v - nonlinearLpTwoMap 0)
      (continuous_nonlinearLpTwoMapTilde.sub continuous_const).continuousOn
      (fun _ _ ↦ rfl)
  have hA_cont : ∀ ⦃x : lp (fun _ : ℕ ↦ ℝ) 2⦄,
      x ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 →
        Filter.Tendsto dampedLpTwoOp
          (Filter.comap diagCompactOp (nhds (diagCompactOp x)) ⊓
            Filter.principal (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1))
          (nhds (dampedLpTwoOp x)) :=
    tendsto_comap_closedBall_of_continuousOn_image
      (G := fun _ : lp (fun _ : ℕ ↦ ℝ) 2 ↦
        -((3 / 4 : ℝ) • ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)))
      continuousOn_const (fun _ _ ↦ rfl)
  have hdir : ∀ x ∈ Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1,
      ∃ h ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1,
        HasLineDerivAt ℝ Ψ (dampedLpTwoOp x g) x h := by
    intro x hx
    rcases exists_hasLineDerivAt_nonlinearLpTwoMap hx with ⟨h, hh_mem, hh_line, -⟩
    refine ⟨-h, by simpa only [Metric.mem_closedBall, dist_zero_right, norm_neg] using hh_mem, ?_⟩
    have hΨ_line : HasLineDerivAt ℝ Ψ (dampedLpTwoOp x (nonlinearLpTwoMap 0)) x h := by
      change HasDerivAt (fun t : ℝ ↦ nonlinearLpTwoMap (x + t • h) - nonlinearLpTwoMap 0) _ 0
      exact hh_line.sub_const (nonlinearLpTwoMap 0)
    have hneg_line := hΨ_line.smul (-1 : ℝ)
    have hgoal_eq : -(dampedLpTwoOp x (nonlinearLpTwoMap 0)) = dampedLpTwoOp x g := by
      rw [show g = -nonlinearLpTwoMap 0 from rfl, map_neg]
    rwa [neg_one_smul, neg_one_smul, hgoal_eq] at hneg_line
  rcases (exists_approx_inverse_hasLineDerivAt_of_j_continuous_op
      zero_lt_one injective_diagCompactOp isCompact_image_closedBall_diagCompactOp
      hΨ0 hΨ_cont hA_cont hdir).2 with ⟨u, hu_mem, hu_est⟩
  have hκ : residualDeviationSup dampedLpTwoOp
      (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) = 1 / 4 :=
    residualDeviationSup_dampedLpTwoOp ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  exact ⟨hΨ0, hg_ne, u, hu_mem, hκ ▸ hu_est⟩

end LpTwoCompactNonlinearWitness

/-! ### Counterexamples to reversed compact embedding on `ℓ²(ℕ)` -/

section ReversedEmbeddingCounterexample

/-- The standard unit basis vectors $e_n = \text{single}(n, 1)$ lie in the closed unit ball of
`lp (fun _ : ℕ ↦ ℝ) 2` and satisfy $\mathrm{dist}(e_n, e_m) \ge 1$ for $n \neq m$, so no
subsequence converges in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem not_exists_subseq_convergent_lp_two_basis :
    (∀ n : ℕ, lp.single 2 n (1 : ℝ) ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) ∧
    (∀ ⦃n m : ℕ⦄, n ≠ m →
      1 ≤ dist (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ))
        (lp.single (E := fun _ : ℕ ↦ ℝ) 2 m (1 : ℝ))) ∧
    ¬ ∃ (w : lp (fun _ : ℕ ↦ ℝ) 2) (φ : ℕ → ℕ),
      StrictMono φ ∧
        Filter.Tendsto (fun k ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 (φ k) (1 : ℝ))
          Filter.atTop (nhds w) := by
  have hmem : ∀ n : ℕ, lp.single 2 n (1 : ℝ) ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
    intro n
    simp [Metric.mem_closedBall, dist_zero_right, lp.norm_single]
  have hsep : ∀ ⦃n m : ℕ⦄, n ≠ m →
      1 ≤ dist (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ))
        (lp.single (E := fun _ : ℕ ↦ ℝ) 2 m (1 : ℝ)) := by
    intro n m hnm
    rw [dist_eq_norm]
    have hcoord := lp.norm_apply_le_norm (by norm_num)
      (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) -
        lp.single (E := fun _ : ℕ ↦ ℝ) 2 m (1 : ℝ)) n
    simpa [lp.single_apply, Pi.single_eq_of_ne hnm] using hcoord
  refine ⟨hmem, hsep, ?_⟩
  rintro ⟨w, φ, hφ, hlim⟩
  rcases Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num) with ⟨N, hN⟩
  have hN0 : dist (lp.single (E := fun _ : ℕ ↦ ℝ) 2 (φ N) (1 : ℝ)) w < 1 / 2 := hN N le_rfl
  have hN1 : dist (lp.single (E := fun _ : ℕ ↦ ℝ) 2 (φ (N + 1)) (1 : ℝ)) w < 1 / 2 :=
    hN (N + 1) (Nat.le_succ N)
  have hne : φ N ≠ φ (N + 1) := (hφ (Nat.lt_succ_self N)).ne
  have h1 : 1 ≤ dist (lp.single (E := fun _ : ℕ ↦ ℝ) 2 (φ N) (1 : ℝ))
      (lp.single (E := fun _ : ℕ ↦ ℝ) 2 (φ (N + 1)) (1 : ℝ)) := hsep hne
  have htri : dist (lp.single (E := fun _ : ℕ ↦ ℝ) 2 (φ N) (1 : ℝ))
      (lp.single (E := fun _ : ℕ ↦ ℝ) 2 (φ (N + 1)) (1 : ℝ)) ≤
      dist (lp.single (E := fun _ : ℕ ↦ ℝ) 2 (φ N) (1 : ℝ)) w +
        dist w (lp.single (E := fun _ : ℕ ↦ ℝ) 2 (φ (N + 1)) (1 : ℝ)) :=
    dist_triangle _ w _
  rw [dist_comm w] at htri
  linarith

private lemma memℓp_reversedEmbedTarget :
    Memℓp (fun n : ℕ ↦ (3 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n) 2 := by
  apply memℓp_gen
  have htoReal : (2 : ENNReal).toReal = 2 := by norm_num
  rw [htoReal]
  have heq : (fun n : ℕ ↦ ‖(3 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n‖ ^ (2 : ℝ)) =
      fun n : ℕ ↦ (9 : ℝ)⁻¹ * (4 : ℝ)⁻¹ ^ n := by
    ext n
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    calc ((3 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n) ^ 2
        = (9 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ n) ^ 2 := by ring
      _ = (9 : ℝ)⁻¹ * (4 : ℝ)⁻¹ ^ n := by rw [half_pow_sq]
  rw [heq]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (9 : ℝ)⁻¹

/-- Target vector $y_0 \in \ell^2(\mathbb{N})$ with coordinates $y_0(n) = 3^{-1} 2^{-n}$, lying in
the closed unit ball of `lp (fun _ : ℕ ↦ ℝ) 2` outside the range of `diagCompactOp`. -/
noncomputable def reversedEmbedTarget : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n ↦ (3 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n, memℓp_reversedEmbedTarget⟩

/-- Explicit sequence formula for `reversedEmbedTarget`. -/
theorem reversedEmbedTarget_def :
    (reversedEmbedTarget : ℕ → ℝ) = fun n ↦ (3 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n := by rfl

@[simp, grind =]
theorem reversedEmbedTarget_apply (n : ℕ) :
    reversedEmbedTarget n = (3 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n := by rfl

/-- The vector `reversedEmbedTarget` has squared $\ell^2$ norm $4 / 27$ and therefore belongs to
`Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1`. -/
theorem mem_closedBall_reversedEmbedTarget :
    reversedEmbedTarget ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖reversedEmbedTarget‖ ^ 2 = 4 / 27 := by
    rw [lp_two_norm_sq]
    have hterm : (fun n : ℕ ↦ (reversedEmbedTarget n) ^ 2) =
        fun n : ℕ ↦ (9 : ℝ)⁻¹ * (4 : ℝ)⁻¹ ^ n := by
      ext n
      rw [reversedEmbedTarget_apply]
      calc ((3 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n) ^ 2
          = (9 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ n) ^ 2 := by ring
        _ = (9 : ℝ)⁻¹ * (4 : ℝ)⁻¹ ^ n := by rw [half_pow_sq]
    rw [hterm]
    have hsum : HasSum (fun n : ℕ ↦ (9 : ℝ)⁻¹ * (4 : ℝ)⁻¹ ^ n)
        ((9 : ℝ)⁻¹ * (1 - (4 : ℝ)⁻¹)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (9 : ℝ)⁻¹
    rw [hsum.tsum_eq]
    norm_num
  nlinarith [norm_nonneg reversedEmbedTarget]

/-- The vector `reversedEmbedTarget` does not belong to the range of `diagCompactOp` because its
unique coordinatewise preimage is the constant non-square-summable sequence $n \mapsto 1 / 3$. -/
theorem notMem_range_diagCompactOp_reversedEmbedTarget :
    reversedEmbedTarget ∉ Set.range diagCompactOp := by
  rintro ⟨v, hv⟩
  have hv_const : ∀ n : ℕ, v n = (3 : ℝ)⁻¹ := by
    intro n
    have hn : diagCompactOp v n = reversedEmbedTarget n := congrArg (fun w ↦ w n) hv
    rw [diagCompactOp_apply, reversedEmbedTarget_apply, mul_comm (3 : ℝ)⁻¹] at hn
    exact mul_left_cancel₀ (pow_ne_zero n (by norm_num)) hn
  have hsum : Summable (fun n : ℕ ↦ ‖v n‖ ^ (2 : ENNReal).toReal) :=
    v.prop.summable (by norm_num)
  have htoReal : (2 : ENNReal).toReal = 2 := by norm_num
  have hconst_sum : Summable (fun _ : ℕ ↦ (9 : ℝ)⁻¹) := by
    refine hsum.congr fun n ↦ ?_
    rw [htoReal, hv_const n, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    norm_num
  have hzero : (9 : ℝ)⁻¹ = 0 := tendsto_const_nhds_iff.mp hconst_sum.tendsto_atTop_zero
  norm_num at hzero

/-- Counterexample to the reversed compact-embedding direction on $X = Y = \ell^2(\mathbb{N})$:
embedding $\widetilde{X} = \ell^2(\mathbb{N})$ compactly into $X$ via
$\iota = \text{diagCompactOp}$ and setting $\mathcal{F}(x) = x - y_0$ with
$y_0 = \text{reversedEmbedTarget} \in \overline{B}_1(0) \setminus \mathrm{range}(\iota)$,
$x_0 = 0 \in \mathrm{range}(\iota)$, $r = 1$, and $\mathcal{A}(x) = -\mathrm{Id}_X$, both
$\mathcal{F} \circ \iota$ and $\mathcal{A} \circ \iota$ are continuous, $\kappa = 0$, and every
$x \in B_1(0)$ admits $h \in \overline{B}_1(0)$ with two-sided line derivative (and right-hand
directional derivative) equal to $\mathcal{A}(x)\mathcal{F}(x_0)$, yet no map
$\tilde{x} : \mathbb{R} \to \widetilde{X}$ satisfies
$\|\mathcal{F}(\iota(\tilde{x}(t))) - (1 - t)\mathcal{F}(x_0)\| \le \kappa t \|\mathcal{F}(x_0)\|$
for all $t \in [0, 1]$. -/
theorem counterexample_reversed_compact_embedding_lp_two :
    let ι : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := diagCompactOp
    let y₀ : lp (fun _ : ℕ ↦ ℝ) 2 := reversedEmbedTarget
    let F : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 := fun x ↦ x - y₀
    let x₀ : lp (fun _ : ℕ ↦ ℝ) 2 := 0
    let A : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
      fun _ ↦ -ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
    Function.Injective ι ∧
      IsCompact (ι '' Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) ∧
      x₀ ∈ Set.range ι ∧
      y₀ ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ∧
      y₀ ∉ Set.range ι ∧
      Continuous (F ∘ ι) ∧
      Continuous (A ∘ ι) ∧
      residualDeviationSup A (Metric.closedBall x₀ 1) = 0 ∧
      (∀ x ∈ Metric.ball x₀ 1, ∃ h ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1,
        HasLineDerivAt ℝ F (A x (F x₀)) x h ∧
          Filter.Tendsto (fun τ : ℝ ↦ τ⁻¹ • (F (x + τ • h) - F x))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x (F x₀)))) ∧
      ¬ ∃ x_tilde : ℝ → lp (fun _ : ℕ ↦ ℝ) 2, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖F (ι (x_tilde t)) - (1 - t) • F x₀‖ ≤
          residualDeviationSup A (Metric.closedBall x₀ 1) * t * ‖F x₀‖ := by
  intro ι y₀ F x₀ A
  have hx₀_range : x₀ ∈ Set.range ι := ⟨0, map_zero ι⟩
  have hF_cont : Continuous (F ∘ ι) := ι.continuous.sub continuous_const
  have hA_cont : Continuous (A ∘ ι) := continuous_const
  have hκ : residualDeviationSup A (Metric.closedBall x₀ 1) = 0 := residualDeviationSup_neg_id _
  have hdir : ∀ x ∈ Metric.ball x₀ 1, ∃ h ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1,
      HasLineDerivAt ℝ F (A x (F x₀)) x h ∧
        Filter.Tendsto (fun τ : ℝ ↦ τ⁻¹ • (F (x + τ • h) - F x))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x (F x₀))) := by
    intro x _
    have hline : HasLineDerivAt ℝ F (A x (F x₀)) x y₀ := by
      change HasDerivAt (fun t : ℝ ↦ x + t • y₀ - y₀) (-(0 - y₀)) 0
      have hlin : HasDerivAt (fun t : ℝ ↦ x + t • y₀) y₀ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y₀).const_add x
      simpa using hlin.sub_const y₀
    exact ⟨y₀, mem_closedBall_reversedEmbedTarget, hline, hline.tendsto_slope_zero_right⟩
  have hno_path : ¬ ∃ x_tilde : ℝ → lp (fun _ : ℕ ↦ ℝ) 2, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖F (ι (x_tilde t)) - (1 - t) • F x₀‖ ≤
        residualDeviationSup A (Metric.closedBall x₀ 1) * t * ‖F x₀‖ := by
    rintro ⟨x_tilde, hx_tilde⟩
    have h1 := hx_tilde 1 ⟨zero_le_one, le_rfl⟩
    rw [hκ] at h1
    simp only [sub_self, zero_smul, sub_zero, zero_mul, norm_le_zero_iff] at h1
    have heq : ι (x_tilde 1) = y₀ := sub_eq_zero.mp h1
    exact notMem_range_diagCompactOp_reversedEmbedTarget ⟨x_tilde 1, heq⟩
  exact ⟨injective_diagCompactOp, isCompact_image_closedBall_diagCompactOp, hx₀_range,
    mem_closedBall_reversedEmbedTarget, notMem_range_diagCompactOp_reversedEmbedTarget,
    hF_cont, hA_cont, hκ, hdir, hno_path⟩

end ReversedEmbeddingCounterexample

end Papers.arxiv_2412_05324

end
