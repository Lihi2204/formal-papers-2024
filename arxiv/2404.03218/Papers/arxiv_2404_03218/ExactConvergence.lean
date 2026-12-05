/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinian Jin, Qin Huang, "An adaptive heavy
   ball method for ill-posed inverse problems", arXiv:2404.03218,
   https://arxiv.org/abs/2404.03218. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03218.Algorithms

/-!
# Strong Convergence Analysis for Exact Data (Algorithm 2)

Descent properties, finite-termination invariance, general Bregman-convergence criterion,
erratum counterexample and sharp repair for the orthogonal-kernel claim in Proposition 3.4,
and strong convergence of Algorithm 2 (`ahb0Seq`) under exact data $y$.

## Main declarations

- Lemma 3.2: `ahb0Seq_descent`, `ahb0Seq_mem_closedBall_two_rho`,
  `ahb0Seq_bregmanDistReal_antitone`, `ahb0Seq_summable_alpha_sq`,
  `ahb0Seq_summable_residual_sq`, `ahb0Seq_tendsto_apply`.
- Lemma 3.3: `ahb0Seq_eq_of_apply_eq`, `ahb0Seq_eq_of_xi_succ_eq`.
- Proposition 3.4: `exists_tendsto_bregmanDistReal_zero`,
  `prop34_erratum_counterexample`, `prop34_eq_rMinimizer_of_sub_mem_orthogonal_ker`.
- Theorem 3.5:
  `ahb0Seq_strong_convergence_of_lt_one`, `ahb0Seq_strong_convergence`,
  `ahb0Seq_limit_eq_rMinimizer`.

## Source correspondence

- `main_2024.tex` (`arXiv:2404.03218`):
  - Lemma 3.2: `ahb0Seq_descent`, `ahb0Seq_bregmanDistReal_antitone`,
    `ahb0Seq_summable_alpha_sq`.
  - Lemma 3.3: `ahb0Seq_eq_of_apply_eq`, `ahb0Seq_eq_of_xi_succ_eq`.
  - Proposition 3.4:
    `exists_tendsto_bregmanDistReal_zero`, `prop34_eq_rMinimizer_of_sub_mem_orthogonal_ker`.
  - Theorem 3.5:
    `ahb0Seq_strong_convergence`, `ahb0Seq_limit_eq_rMinimizer`.

## Formalization Notes

- Proposition 3.4 (`\label{general}`, p. 11) asserts that if
  $\xi_{n+1} - \xi_n \in \mathrm{Ker}(L(x^\dagger))^\perp$ for all $n$, then $x^* = x^\dagger$.
  This omits the initialization condition $\xi_0^{\mathrm{seq}} - \xi_0 \in
  \mathrm{Ker}(L(x^\dagger))^\perp$ (where $\xi_0$ defines $x^\dagger$); see
  `prop34_erratum_counterexample` and the sharp repair
  `prop34_eq_rMinimizer_of_sub_mem_orthogonal_ker`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators

namespace Papers.arxiv_2404_03218

section ExactDescent

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {R : X → EReal} {σ : ℝ} {F : X → Y} {D : Set X} {y : Y}
  {x₀ ξ₀ : X} {ρ : ℝ} {L : X → (X →L[ℝ] Y)} {η Lmax : ℝ}

private lemma inner_adjoint_residual_ge_of_sol
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {x xhat : X} (hxB : x ∈ Metric.closedBall x₀ (2 * ρ))
    (hxhatB : xhat ∈ Metric.closedBall x₀ (2 * ρ)) (hxhatF : F xhat = y) :
    (1 - η) * ‖F x - y‖ ^ 2 ≤ ⟪(L x).adjoint (F x - y), x - xhat⟫_ℝ := by
  have hadj : ⟪(L x).adjoint (F x - y), x - xhat⟫_ℝ = ⟪F x - y, L x (x - xhat)⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left (L x) (x - xhat) (F x - y)
  have hdecomp : L x (x - xhat) = (F x - y) + (F xhat - F x - L x (xhat - x)) := by
    rw [hxhatF, show xhat - x = -(x - xhat) by abel, map_neg]; abel
  rw [hadj, hdecomp, inner_add_right, real_inner_self_eq_norm_sq]
  have hcone : ‖F xhat - F x - L x (xhat - x)‖ ≤ η * ‖F x - y‖ := by
    have hc := hA.tangentialConeOn.2.2.2.2.2 xhat hxhatB x hxB
    change ‖F xhat - F x - L x (xhat - x)‖ ≤ η * ‖F xhat - F x‖ at hc
    calc ‖F xhat - F x - L x (xhat - x)‖ ≤ η * ‖F xhat - F x‖ := hc
      _ = η * ‖y - F x‖ := by rw [hxhatF]
      _ = η * ‖F x - y‖ := by rw [norm_sub_rev]
  have hinner_ge : -(‖F x - y‖ * (η * ‖F x - y‖)) ≤
      ⟪F x - y, F xhat - F x - L x (xhat - x)⟫_ℝ := by
    have h1 := neg_abs_le ⟪F x - y, F xhat - F x - L x (xhat - x)⟫_ℝ
    have h2 : |⟪F x - y, F xhat - F x - L x (xhat - x)⟫_ℝ| ≤
        ‖F x - y‖ * ‖F xhat - F x - L x (xhat - x)‖ := abs_real_inner_le_norm _ _
    have h3 : ‖F x - y‖ * ‖F xhat - F x - L x (xhat - x)‖ ≤ ‖F x - y‖ * (η * ‖F x - y‖) :=
      mul_le_mul_of_nonneg_left hcone (norm_nonneg _)
    linarith
  linarith

private lemma ahb0Step_descent_aux
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hμ₀_pos : 0 < p.μ₀) (hμ₁_pos : 0 < p.μ₁)
    {xhat : X} (hxhatB : xhat ∈ Metric.closedBall x₀ (2 * ρ))
    (hxhatF : F xhat = y) (hxhat_top : R xhat ≠ ⊤)
    {s : AHBState X} (hsx : s.x = conjGrad R s.xi)
    (hsB : s.x ∈ Metric.closedBall x₀ (2 * ρ))
    (hsur : ⟪s.xi - s.xiPrev, s.x - xhat⟫_ℝ ≤ s.gammaTilde) :
    let s' := ahb0Step p R σ F L η Lmax y s
    ⟪s'.xi - s'.xiPrev, s'.x - xhat⟫_ℝ ≤ s'.gammaTilde ∧
      bregmanDistReal R s'.xi xhat s'.x ≤ bregmanDistReal R s.xi xhat s.x -
        (1 - η - p.μ₀ / (4 * σ)) * ahb0Alpha p F L Lmax y s.x * ‖F s.x - y‖ ^ 2 := by
  rw [ahb0Step_def]
  set r : Y := F s.x - y
  set g : X := (L s.x).adjoint r
  set α : ℝ := ahb0Alpha p F L Lmax y s.x
  set m : X := s.xi - s.xiPrev
  set βn : ℝ := ahbBeta p σ g m α s.gammaTilde
  set xiNext : X := s.xi - α • g + βn • m
  set xNext : X := conjGrad R xiNext
  have hσ_pos : 0 < σ := hA.isRegPotential.sigma_pos
  have hα_nonneg : 0 ≤ α := ahb0Alpha_nonneg hμ₀_pos.le hμ₁_pos.le F L Lmax y s.x
  have hβ_nonneg : 0 ≤ βn := ahbBeta_nonneg p σ g m α s.gammaTilde
  have hcoerc : (1 - η) * ‖r‖ ^ 2 ≤ ⟪g, s.x - xhat⟫_ℝ :=
    inner_adjoint_residual_ge_of_sol hA hsB hxhatB hxhatF
  have hstep_inner : ⟪xiNext - s.xi, s.x - xhat⟫_ℝ ≤
      -(1 - η) * α * ‖r‖ ^ 2 + βn * s.gammaTilde := by
    have hdiff : xiNext - s.xi = βn • m - α • g := by dsimp only [xiNext]; abel
    rw [hdiff, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    have h1 := mul_le_mul_of_nonneg_left hsur hβ_nonneg
    have h2 := mul_le_mul_of_nonneg_left hcoerc hα_nonneg
    linarith
  refine ⟨?_, ?_⟩
  · have hsplit : xNext - xhat = (xNext - s.x) + (s.x - xhat) := by abel
    rw [hsplit, inner_add_right]
    linarith
  · rw [bregmanDistReal_conjGrad_eq hA.isRegPotential xiNext xhat hxhat_top,
      hsx, bregmanDistReal_conjGrad_eq hA.isRegPotential s.xi xhat hxhat_top]
    have hquad := fenchelConjugate_sub_le_quad hA.isRegPotential xiNext s.xi
    rw [← hsx] at hquad
    have hdiff : xiNext - s.xi = βn • m - α • g := by dsimp only [xiNext]; abel
    have hnorm_sq : ‖xiNext - s.xi‖ ^ 2 =
        βn ^ 2 * ‖m‖ ^ 2 - 2 * α * βn * ⟪g, m⟫_ℝ + α ^ 2 * ‖g‖ ^ 2 := by
      rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left, inner_smul_right,
        real_inner_comm]
      simp only [conj_trivial]
      ring
    have hβ_quad := ahbBeta_quad_nonpos p hσ_pos g m α s.gammaTilde
    have hα_quad : α ^ 2 * ‖g‖ ^ 2 ≤ p.μ₀ * α * ‖r‖ ^ 2 := by
      by_cases hr0 : r = 0
      · have hg0 : g = 0 := by dsimp only [g]; rw [hr0, map_zero]
        simp [hr0, hg0]
      · have hb := (ahb0Alpha_bounds hA hμ₀_pos hμ₁_pos hsB (sub_ne_zero.mp hr0)).2
        calc α ^ 2 * ‖g‖ ^ 2 = α * (α * ‖g‖ ^ 2) := by ring
          _ ≤ α * (p.μ₀ * ‖r‖ ^ 2) := mul_le_mul_of_nonneg_left hb hα_nonneg
          _ = p.μ₀ * α * ‖r‖ ^ 2 := by ring
    have hdiv_quad : (1 / (4 * σ)) * ‖xiNext - s.xi‖ ^ 2 + βn * s.gammaTilde ≤
        (p.μ₀ / (4 * σ)) * α * ‖r‖ ^ 2 := by
      have hlin : (1 / (4 * σ)) * ‖xiNext - s.xi‖ ^ 2 + βn * s.gammaTilde =
          ((1 / (4 * σ)) * βn ^ 2 * ‖m‖ ^ 2 + βn * s.gammaTilde -
            (1 / (2 * σ)) * α * βn * ⟪g, m⟫_ℝ) +
            (1 / (4 * σ)) * (α ^ 2 * ‖g‖ ^ 2) := by
        rw [hnorm_sq]; field_simp [hσ_pos.ne']; ring
      have hterm2 : (1 / (4 * σ)) * (α ^ 2 * ‖g‖ ^ 2) ≤ (p.μ₀ / (4 * σ)) * α * ‖r‖ ^ 2 := by
        have hpos : (0 : ℝ) ≤ 1 / (4 * σ) := by positivity
        calc (1 / (4 * σ)) * (α ^ 2 * ‖g‖ ^ 2) ≤ (1 / (4 * σ)) * (p.μ₀ * α * ‖r‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hα_quad hpos
          _ = (p.μ₀ / (4 * σ)) * α * ‖r‖ ^ 2 := by ring
      linarith
    have hinner_diff : ⟪xiNext, xhat⟫_ℝ - ⟪s.xi, xhat⟫_ℝ = ⟪xiNext - s.xi, xhat⟫_ℝ :=
      (inner_sub_left xiNext s.xi xhat).symm
    have hinner_split : ⟪xiNext - s.xi, s.x⟫_ℝ - ⟪xiNext - s.xi, xhat⟫_ℝ =
        ⟪xiNext - s.xi, s.x - xhat⟫_ℝ :=
      (inner_sub_right (xiNext - s.xi) s.x xhat).symm
    have hrhs : -(1 - η) * α * ‖r‖ ^ 2 + (p.μ₀ / (4 * σ)) * α * ‖r‖ ^ 2 =
        -((1 - η - p.μ₀ / (4 * σ)) * α * ‖r‖ ^ 2) := by ring
    linarith

/-- Iterate localization and surrogate bound for `ahb0Seq` (Lemma 3.2):
$x_n \in B_{2\rho}(x_0)$ and $\langle \xi_n - \xi_{n-1}, x_n - x^\dagger \rangle \le
\tilde{\gamma}_n$ for all $n \ge 0$. -/
theorem ahb0Seq_mem_closedBall_two_rho
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hμ₀_pos : 0 < p.μ₀) (hμ₀_lt : p.μ₀ < 4 * σ * (1 - η))
    (hμ₁_pos : 0 < p.μ₁) (n : ℕ) :
    (ahb0Seq p R σ F L η Lmax y ξ₀ n).x ∈ Metric.closedBall x₀ (2 * ρ) ∧
      ⟪(ahb0Seq p R σ F L η Lmax y ξ₀ n).xi - (ahb0Seq p R σ F L η Lmax y ξ₀ n).xiPrev,
        (ahb0Seq p R σ F L η Lmax y ξ₀ n).x -
          rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax⟫_ℝ ≤
        (ahb0Seq p R σ F L η Lmax y ξ₀ n).gammaTilde ∧
      bregmanDistReal R (ahb0Seq p R σ F L η Lmax y ξ₀ n).xi
        (rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax)
        (ahb0Seq p R σ F L η Lmax y ξ₀ n).x ≤ σ * ρ ^ 2 := by
  set xDag := rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax
  have hxDagB2 : xDag ∈ Metric.closedBall x₀ (2 * ρ) := rMinimizer_mem_closedBall_two_rho hA
  have hxDagF : F xDag = y := rMinimizer_apply_eq hA
  have hxDag_top : R xDag ≠ ⊤ := rMinimizer_ne_top hA
  have hσ_pos : 0 < σ := hA.isRegPotential.sigma_pos
  have hc1_pos : 0 < 1 - η - p.μ₀ / (4 * σ) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]; linarith
  induction n with
  | zero =>
    simp only [ahb0Seq_zero, sub_self, inner_zero_left, le_rfl, true_and]
    rw [← hA.x₀_eq_conjGrad]
    refine ⟨?_, (rMinimizer_mem_closedBall_rho hA).1⟩
    rw [Metric.mem_closedBall, dist_self]
    linarith [hA.rho_pos]
  | succ n ih =>
    obtain ⟨hnB, hnsur, hn_breg⟩ := ih
    have hstep := ahb0Step_descent_aux hA hμ₀_pos hμ₁_pos hxDagB2 hxDagF hxDag_top
      (ahb0Seq_x_eq_conjGrad p R σ F L η Lmax y ξ₀ n) hnB hnsur
    rw [ahb0Seq_succ]
    have hα_nonneg : 0 ≤ ahb0Alpha p F L Lmax y (ahb0Seq p R σ F L η Lmax y ξ₀ n).x :=
      ahb0Alpha_nonneg hμ₀_pos.le hμ₁_pos.le F L Lmax y _
    have hdrop_nonneg : 0 ≤ (1 - η - p.μ₀ / (4 * σ)) *
        ahb0Alpha p F L Lmax y (ahb0Seq p R σ F L η Lmax y ξ₀ n).x *
          ‖F (ahb0Seq p R σ F L η Lmax y ξ₀ n).x - y‖ ^ 2 := by positivity
    have hnext_breg : bregmanDistReal R (ahb0Seq p R σ F L η Lmax y ξ₀ (n + 1)).xi xDag
        (ahb0Seq p R σ F L η Lmax y ξ₀ (n + 1)).x ≤ σ * ρ ^ 2 := by
      rw [ahb0Seq_succ]; linarith [hstep.2]
    refine ⟨?_, hstep.1, by rw [← ahb0Seq_succ]; exact hnext_breg⟩
    have hquad := bregmanDistReal_ge_of_mem_subdiff hA.isRegPotential
      (mem_subdiff_conjGrad hA.isRegPotential
        (ahb0Seq p R σ F L η Lmax y ξ₀ (n + 1)).xi) hxDag_top
    rw [← ahb0Seq_x_eq_conjGrad p R σ F L η Lmax y ξ₀ (n + 1)] at hquad
    have hsq : ‖xDag - (ahb0Seq p R σ F L η Lmax y ξ₀ (n + 1)).x‖ ^ 2 ≤ ρ ^ 2 :=
      le_of_mul_le_mul_left (hquad.trans hnext_breg) hσ_pos
    have hdist1 : ‖(ahb0Seq p R σ F L η Lmax y ξ₀ (n + 1)).x - xDag‖ ≤ ρ := by
      rw [norm_sub_rev]
      nlinarith [norm_nonneg (xDag - (ahb0Seq p R σ F L η Lmax y ξ₀ (n + 1)).x), hA.rho_pos]
    have hdist2 : ‖xDag - x₀‖ ≤ ρ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using (rMinimizer_mem_closedBall_rho hA).2
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖(ahb0Seq p R σ F L η Lmax y ξ₀ (n + 1)).x - x₀‖
        = ‖((ahb0Seq p R σ F L η Lmax y ξ₀ (n + 1)).x - xDag) + (xDag - x₀)‖ := by
            congr 1; abel
      _ ≤ ‖(ahb0Seq p R σ F L η Lmax y ξ₀ (n + 1)).x - xDag‖ + ‖xDag - x₀‖ := norm_add_le _ _
      _ ≤ ρ + ρ := add_le_add hdist1 hdist2
      _ = 2 * ρ := by ring

/-- Exact-data descent inequality and surrogate bound (Lemma 3.2):
for any solution $\hat{x} \in B_{2\rho}(x_0) \cap \mathrm{dom}(\mathcal{R})$,
$\Delta_{n+1} \le \Delta_n - (1 - \eta - \mu_0/(4\sigma))\alpha_n \|F(x_n) - y\|^2$. -/
theorem ahb0Seq_descent
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hμ₀_pos : 0 < p.μ₀) (hμ₀_lt : p.μ₀ < 4 * σ * (1 - η))
    (hμ₁_pos : 0 < p.μ₁)
    {xhat : X} (hxhatB : xhat ∈ Metric.closedBall x₀ (2 * ρ))
    (hxhatF : F xhat = y) (hxhat_top : R xhat ≠ ⊤) (n : ℕ) :
    ⟪(ahb0Seq p R σ F L η Lmax y ξ₀ n).xi - (ahb0Seq p R σ F L η Lmax y ξ₀ n).xiPrev,
        (ahb0Seq p R σ F L η Lmax y ξ₀ n).x - xhat⟫_ℝ ≤
      (ahb0Seq p R σ F L η Lmax y ξ₀ n).gammaTilde ∧
      bregmanDistReal R (ahb0Seq p R σ F L η Lmax y ξ₀ (n + 1)).xi xhat
          (ahb0Seq p R σ F L η Lmax y ξ₀ (n + 1)).x ≤
        bregmanDistReal R (ahb0Seq p R σ F L η Lmax y ξ₀ n).xi xhat
            (ahb0Seq p R σ F L η Lmax y ξ₀ n).x -
          (1 - η - p.μ₀ / (4 * σ)) *
            ahb0Alpha p F L Lmax y (ahb0Seq p R σ F L η Lmax y ξ₀ n).x *
              ‖F (ahb0Seq p R σ F L η Lmax y ξ₀ n).x - y‖ ^ 2 := by
  induction n with
  | zero =>
    have h0B := (ahb0Seq_mem_closedBall_two_rho hA hμ₀_pos hμ₀_lt hμ₁_pos 0).1
    have h0sur : ⟪(ahb0Seq p R σ F L η Lmax y ξ₀ 0).xi -
        (ahb0Seq p R σ F L η Lmax y ξ₀ 0).xiPrev,
        (ahb0Seq p R σ F L η Lmax y ξ₀ 0).x - xhat⟫_ℝ ≤
        (ahb0Seq p R σ F L η Lmax y ξ₀ 0).gammaTilde := by simp
    refine ⟨h0sur, ?_⟩
    rw [ahb0Seq_succ]
    exact (ahb0Step_descent_aux hA hμ₀_pos hμ₁_pos hxhatB hxhatF hxhat_top
      (ahb0Seq_x_eq_conjGrad p R σ F L η Lmax y ξ₀ 0) h0B h0sur).2
  | succ n ih =>
    have hnB := (ahb0Seq_mem_closedBall_two_rho hA hμ₀_pos hμ₀_lt hμ₁_pos n).1
    have hstep := ahb0Step_descent_aux hA hμ₀_pos hμ₁_pos hxhatB hxhatF hxhat_top
      (ahb0Seq_x_eq_conjGrad p R σ F L η Lmax y ξ₀ n) hnB ih.1
    rw [ahb0Seq_succ]
    refine ⟨hstep.1, ?_⟩
    have hn1B := (ahb0Seq_mem_closedBall_two_rho hA hμ₀_pos hμ₀_lt hμ₁_pos (n + 1)).1
    rw [ahb0Seq_succ]
    exact (ahb0Step_descent_aux hA hμ₀_pos hμ₁_pos hxhatB hxhatF hxhat_top
      (ahb0Seq_x_eq_conjGrad p R σ F L η Lmax y ξ₀ (n + 1)) hn1B hstep.1).2

/-- Monotonicity of $n \mapsto D_{\mathcal{R}}^{\xi_n}(\hat{x}, x_n)$ in Algorithm 2
(Lemma 3.2). -/
theorem ahb0Seq_bregmanDistReal_antitone
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hμ₀_pos : 0 < p.μ₀) (hμ₀_lt : p.μ₀ < 4 * σ * (1 - η))
    (hμ₁_pos : 0 < p.μ₁)
    {xhat : X} (hxhatB : xhat ∈ Metric.closedBall x₀ (2 * ρ))
    (hxhatF : F xhat = y) (hxhat_top : R xhat ≠ ⊤) :
    Antitone (fun n ↦ bregmanDistReal R (ahb0Seq p R σ F L η Lmax y ξ₀ n).xi xhat
      (ahb0Seq p R σ F L η Lmax y ξ₀ n).x) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hdesc := (ahb0Seq_descent hA hμ₀_pos hμ₀_lt hμ₁_pos hxhatB hxhatF hxhat_top n).2
  have hσ_pos : 0 < σ := hA.isRegPotential.sigma_pos
  have hc1_pos : 0 < 1 - η - p.μ₀ / (4 * σ) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]; linarith
  have hα_nonneg := ahb0Alpha_nonneg hμ₀_pos.le hμ₁_pos.le F L Lmax y
    (ahb0Seq p R σ F L η Lmax y ξ₀ n).x
  have hdrop : 0 ≤ (1 - η - p.μ₀ / (4 * σ)) *
      ahb0Alpha p F L Lmax y (ahb0Seq p R σ F L η Lmax y ξ₀ n).x *
        ‖F (ahb0Seq p R σ F L η Lmax y ξ₀ n).x - y‖ ^ 2 := by positivity
  linarith

omit [CompleteSpace Y] in
private lemma rMinimizer_bregman_props
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax) :
    let xDag := rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax
    xDag ∈ Metric.closedBall x₀ (2 * ρ) ∧ F xDag = y ∧ R xDag ≠ ⊤ :=
  ⟨rMinimizer_mem_closedBall_two_rho hA, rMinimizer_apply_eq hA, rMinimizer_ne_top hA⟩

/-- Summability $\sum_{n=0}^\infty \alpha_n \|F(x_n) - y\|^2 < \infty$ in Algorithm 2
(Lemma 3.2). -/
theorem ahb0Seq_summable_alpha_sq
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hμ₀_pos : 0 < p.μ₀) (hμ₀_lt : p.μ₀ < 4 * σ * (1 - η))
    (hμ₁_pos : 0 < p.μ₁) :
    Summable (fun n ↦ ahb0Alpha p F L Lmax y (ahb0Seq p R σ F L η Lmax y ξ₀ n).x *
      ‖F (ahb0Seq p R σ F L η Lmax y ξ₀ n).x - y‖ ^ 2) := by
  set xDag := rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax
  obtain ⟨hxDagB, hxDagF, hxDag_top⟩ := rMinimizer_bregman_props hA
  have hσ_pos : 0 < σ := hA.isRegPotential.sigma_pos
  have hc1_pos : 0 < 1 - η - p.μ₀ / (4 * σ) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]; linarith
  set c₁ : ℝ := 1 - η - p.μ₀ / (4 * σ)
  set Δ : ℕ → ℝ := fun n ↦ bregmanDistReal R (ahb0Seq p R σ F L η Lmax y ξ₀ n).xi xDag
    (ahb0Seq p R σ F L η Lmax y ξ₀ n).x
  refine summable_of_sum_range_le (c := Δ 0 / c₁) (fun n ↦ ?_) (fun N ↦ ?_)
  · have hα_nonneg := ahb0Alpha_nonneg hμ₀_pos.le hμ₁_pos.le F L Lmax y
      (ahb0Seq p R σ F L η Lmax y ξ₀ n).x
    positivity
  · rw [le_div_iff₀' hc1_pos, Finset.mul_sum]
    have hterm : ∀ n ∈ Finset.range N,
        c₁ * (ahb0Alpha p F L Lmax y (ahb0Seq p R σ F L η Lmax y ξ₀ n).x *
          ‖F (ahb0Seq p R σ F L η Lmax y ξ₀ n).x - y‖ ^ 2) ≤ Δ n - Δ (n + 1) := by
      intro n _
      have hdesc := (ahb0Seq_descent hA hμ₀_pos hμ₀_lt hμ₁_pos hxDagB hxDagF hxDag_top n).2
      dsimp only [Δ, c₁]; linarith
    have hsum := Finset.sum_le_sum hterm
    have htel : ∑ n ∈ Finset.range N, (Δ n - Δ (n + 1)) = Δ 0 - Δ N :=
      Finset.sum_range_sub' Δ N
    have hΔN_nonneg : 0 ≤ Δ N := by
      dsimp only [Δ]
      rw [ahb0Seq_x_eq_conjGrad]
      exact bregmanDistReal_nonneg_of_mem_subdiff hA.isRegPotential
        (mem_subdiff_conjGrad hA.isRegPotential _) hxDag_top
    linarith

/-- Square-summability $\sum_{n=0}^\infty \|F(x_n) - y\|^2 < \infty$ in Algorithm 2
(Theorem 3.5 proof). -/
theorem ahb0Seq_summable_residual_sq
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hμ₀_pos : 0 < p.μ₀) (hμ₀_lt : p.μ₀ < 4 * σ * (1 - η))
    (hμ₁_pos : 0 < p.μ₁) :
    Summable (fun n ↦ ‖F (ahb0Seq p R σ F L η Lmax y ξ₀ n).x - y‖ ^ 2) := by
  have hLmax : 0 < Lmax := hA.tangentialConeOn.2.2.1
  set c₃ : ℝ := min (p.μ₀ / Lmax ^ 2) p.μ₁
  have hc₃_pos : 0 < c₃ := lt_min (by positivity) hμ₁_pos
  have hsum_c₃ : Summable (fun n ↦ c₃ * ‖F (ahb0Seq p R σ F L η Lmax y ξ₀ n).x - y‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      (ahb0Seq_summable_alpha_sq hA hμ₀_pos hμ₀_lt hμ₁_pos)
    by_cases hres : F (ahb0Seq p R σ F L η Lmax y ξ₀ n).x = y
    · simp [hres]
    · have hnB := (ahb0Seq_mem_closedBall_two_rho hA hμ₀_pos hμ₀_lt hμ₁_pos n).1
      exact mul_le_mul_of_nonneg_right
        (ahb0Alpha_bounds hA hμ₀_pos hμ₁_pos hnB hres).1 (sq_nonneg _)
  simpa [mul_comm, div_eq_mul_inv, mul_assoc, hc₃_pos.ne'] using hsum_c₃.mul_left c₃⁻¹

/-- Convergence of residuals $F(x_n) \to y$ in Algorithm 2. -/
theorem ahb0Seq_tendsto_apply
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hμ₀_pos : 0 < p.μ₀) (hμ₀_lt : p.μ₀ < 4 * σ * (1 - η))
    (hμ₁_pos : 0 < p.μ₁) :
    Tendsto (fun n ↦ F (ahb0Seq p R σ F L η Lmax y ξ₀ n).x) atTop (𝓝 y) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n ↦ ‖F (ahb0Seq p R σ F L η Lmax y ξ₀ n).x - y‖ ^ 2) atTop (𝓝 0) :=
    (ahb0Seq_summable_residual_sq hA hμ₀_pos hμ₀_lt hμ₁_pos).tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at hsq ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hsq (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  nlinarith [norm_nonneg (F (ahb0Seq p R σ F L η Lmax y ξ₀ n).x - y)]

end ExactDescent

section FiniteTermination

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {R : X → EReal} {σ : ℝ} {F : X → Y} {D : Set X} {y : Y}
  {x₀ ξ₀ : X} {ρ : ℝ} {L : X → (X →L[ℝ] Y)} {η Lmax : ℝ}

private lemma ahb0Seq_xiPrev_succ (p : AHBParams) (R : X → EReal) (σ : ℝ) (F : X → Y)
    (L : X → (X →L[ℝ] Y)) (η Lmax : ℝ) (y : Y) (ξ₀ : X) (n : ℕ) :
    (ahb0Seq p R σ F L η Lmax y ξ₀ (n + 1)).xiPrev =
      (ahb0Seq p R σ F L η Lmax y ξ₀ n).xi := by
  rw [ahb0Seq_succ, ahb0Step_def]

private lemma ahb0Seq_xi_succ (p : AHBParams) (R : X → EReal) (σ : ℝ) (F : X → Y)
    (L : X → (X →L[ℝ] Y)) (η Lmax : ℝ) (y : Y) (ξ₀ : X) (n : ℕ) :
    let s := ahb0Seq p R σ F L η Lmax y ξ₀
    (s (n + 1)).xi = (s n).xi -
      ahb0Alpha p F L Lmax y (s n).x • (L (s n).x).adjoint (F (s n).x - y) +
      ahbBeta p σ ((L (s n).x).adjoint (F (s n).x - y)) ((s n).xi - (s n).xiPrev)
        (ahb0Alpha p F L Lmax y (s n).x) (s n).gammaTilde • ((s n).xi - (s n).xiPrev) := by
  dsimp only
  rw [ahb0Seq_succ, ahb0Step_def]

/-- Lemma 3.3 (i): if $F(x_n) = y$ for some $n \ge 0$, then
$x_m = x_n$ for all $m > n$. -/
theorem ahb0Seq_eq_of_apply_eq
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hμ₀_pos : 0 < p.μ₀) (hμ₀_lt : p.μ₀ < 4 * σ * (1 - η))
    (hμ₁_pos : 0 < p.μ₁) {n : ℕ}
    (hres : F (ahb0Seq p R σ F L η Lmax y ξ₀ n).x = y)
    {m : ℕ} (hnm : n < m) :
    (ahb0Seq p R σ F L η Lmax y ξ₀ m).x = (ahb0Seq p R σ F L η Lmax y ξ₀ n).x := by
  set s := ahb0Seq p R σ F L η Lmax y ξ₀
  have hnB := (ahb0Seq_mem_closedBall_two_rho hA hμ₀_pos hμ₀_lt hμ₁_pos n).1
  have hn_top : R (s n).x ≠ ⊤ := by
    rw [ahb0Seq_x_eq_conjGrad]; exact apply_conjGrad_ne_top hA.isRegPotential _
  have hn_bot : R (s n).x ≠ ⊥ := by
    rw [ahb0Seq_x_eq_conjGrad]; exact apply_conjGrad_ne_bot hA.isRegPotential _
  have hant := ahb0Seq_bregmanDistReal_antitone hA hμ₀_pos hμ₀_lt hμ₁_pos hnB hres hn_top
  have hle : bregmanDistReal R (s m).xi (s n).x (s m).x ≤
      bregmanDistReal R (s n).xi (s n).x (s n).x := hant hnm.le
  rw [bregmanDistReal_self hn_top hn_bot] at hle
  have hquad := bregmanDistReal_ge_of_mem_subdiff hA.isRegPotential
    (mem_subdiff_conjGrad hA.isRegPotential (s m).xi) hn_top
  rw [← ahb0Seq_x_eq_conjGrad] at hquad
  have hsq : σ * ‖(s n).x - (s m).x‖ ^ 2 ≤ 0 := hquad.trans hle
  have hnorm0 : ‖(s n).x - (s m).x‖ = 0 := by
    have hsq0 : ‖(s n).x - (s m).x‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hsq hA.isRegPotential.sigma_pos
    nlinarith [norm_nonneg ((s n).x - (s m).x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm

/-- Lemma 3.3 (ii): if $\xi_{n+1} = \xi_n$ for some $n \ge 0$, then
$F(x_n) = y$, $x_m = x_n$, and $\xi_m = \xi_n$ for all $m > n$. -/
theorem ahb0Seq_eq_of_xi_succ_eq
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hμ₀_pos : 0 < p.μ₀) (hμ₀_lt : p.μ₀ < 4 * σ * (1 - η))
    (hμ₁_pos : 0 < p.μ₁) {n : ℕ}
    (hxi : (ahb0Seq p R σ F L η Lmax y ξ₀ (n + 1)).xi =
      (ahb0Seq p R σ F L η Lmax y ξ₀ n).xi) :
    F (ahb0Seq p R σ F L η Lmax y ξ₀ n).x = y ∧
      ∀ m : ℕ, n < m →
        (ahb0Seq p R σ F L η Lmax y ξ₀ m).x = (ahb0Seq p R σ F L η Lmax y ξ₀ n).x ∧
        (ahb0Seq p R σ F L η Lmax y ξ₀ m).xi = (ahb0Seq p R σ F L η Lmax y ξ₀ n).xi := by
  set s := ahb0Seq p R σ F L η Lmax y ξ₀
  have hx_eq : (s (n + 1)).x = (s n).x := by
    rw [ahb0Seq_x_eq_conjGrad, ahb0Seq_x_eq_conjGrad, hxi]
  set xDag := rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax
  obtain ⟨hxDagB, hxDagF, hxDag_top⟩ := rMinimizer_bregman_props hA
  have hdesc := (ahb0Seq_descent hA hμ₀_pos hμ₀_lt hμ₁_pos hxDagB hxDagF hxDag_top n).2
  change bregmanDistReal R (s (n + 1)).xi xDag (s (n + 1)).x ≤
    bregmanDistReal R (s n).xi xDag (s n).x -
      (1 - η - p.μ₀ / (4 * σ)) * ahb0Alpha p F L Lmax y (s n).x * ‖F (s n).x - y‖ ^ 2 at hdesc
  rw [hxi, hx_eq] at hdesc
  have hσ_pos : 0 < σ := hA.isRegPotential.sigma_pos
  have hc1_pos : 0 < 1 - η - p.μ₀ / (4 * σ) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]; linarith
  have hres : F (s n).x = y := by
    by_contra hne
    have hnB := (ahb0Seq_mem_closedBall_two_rho hA hμ₀_pos hμ₀_lt hμ₁_pos n).1
    have hα_ge := (ahb0Alpha_bounds hA hμ₀_pos hμ₁_pos hnB hne).1
    have hLmax : 0 < Lmax := hA.tangentialConeOn.2.2.1
    have hα_pos : 0 < ahb0Alpha p F L Lmax y (s n).x :=
      lt_of_lt_of_le (lt_min (by positivity) hμ₁_pos) hα_ge
    have hr_pos : 0 < ‖F (s n).x - y‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hdrop_pos : 0 < (1 - η - p.μ₀ / (4 * σ)) *
        ahb0Alpha p F L Lmax y (s n).x * ‖F (s n).x - y‖ ^ 2 := by positivity
    linarith
  have hx_all : ∀ m : ℕ, n < m → (s m).x = (s n).x := fun m hm ↦
    ahb0Seq_eq_of_apply_eq hA hμ₀_pos hμ₀_lt hμ₁_pos hres hm
  have hxi_shift : ∀ k : ℕ,
      (s (n + 1 + k)).xi = (s n).xi ∧ (s (n + 1 + k)).xiPrev = (s n).xi := by
    intro k
    induction k with
    | zero =>
      have hp0 : (s (n + 1)).xiPrev = (s n).xi :=
        ahb0Seq_xiPrev_succ p R σ F L η Lmax y ξ₀ n
      simpa using And.intro hxi hp0
    | succ k ihk =>
      have hnt : n < n + 1 + k := by omega
      have hxt : F (s (n + 1 + k)).x - y = 0 := by rw [hx_all (n + 1 + k) hnt, hres, sub_self]
      have hp : (s (n + 1 + (k + 1))).xiPrev = (s n).xi := by
        rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega]
        exact (ahb0Seq_xiPrev_succ p R σ F L η Lmax y ξ₀ (n + 1 + k)).trans ihk.1
      have hsucc := ahb0Seq_xi_succ p R σ F L η Lmax y ξ₀ (n + 1 + k)
      dsimp only at hsucc
      rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega]
      refine ⟨?_, by rw [← show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega]; exact hp⟩
      rw [hsucc]
      change (s (n + 1 + k)).xi - _ • (L (s (n + 1 + k)).x).adjoint (F (s (n + 1 + k)).x - y) +
        _ • ((s (n + 1 + k)).xi - (s (n + 1 + k)).xiPrev) = (s n).xi
      rw [hxt, map_zero, smul_zero, sub_zero, ihk.1, ihk.2, sub_self, smul_zero, add_zero]
  refine ⟨hres, fun m hm ↦ ⟨hx_all m hm, ?_⟩⟩
  rw [show m = n + 1 + (m - n - 1) by omega]
  exact (hxi_shift (m - n - 1)).1

end FiniteTermination

section GeneralProposition

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {R : X → EReal} {σ : ℝ} {F : X → Y} {D : Set X} {y : Y}
  {x₀ ξ₀ : X} {ρ : ℝ} {L : X → (X →L[ℝ] Y)} {η Lmax : ℝ}

/-- Proposition 3.4: general Bregman convergence
criterion for sequences $\{x_n\} \subset B_{2\rho}(x_0) \cap \mathrm{dom}(\mathcal{R})$ and
$\{\xi_n\} \subset X$. -/
theorem exists_tendsto_bregmanDistReal_zero
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {x xi : ℕ → X}
    (hi : ∀ n, x n ∈ Metric.closedBall x₀ (2 * ρ) ∧ R (x n) ≠ ⊤ ∧ xi n ∈ subdiff R (x n))
    (hii : ∀ xhat ∈ Metric.closedBall x₀ (2 * ρ), F xhat = y → R xhat ≠ ⊤ →
      ∃ Lx : ℝ, Tendsto (fun n ↦ bregmanDistReal R (xi n) xhat (x n)) atTop (𝓝 Lx))
    (hiii : Tendsto (fun n ↦ ‖F (x n) - y‖) atTop (𝓝 0))
    (hiv : ∃ nk : ℕ → ℕ, StrictMono nk ∧
      ∀ xhat ∈ Metric.closedBall x₀ (2 * ρ), F xhat = y → R xhat ≠ ⊤ →
        (∀ l, BddAbove
          ((fun k ↦ |⟪xi (nk k) - xi (nk l), x (nk k) - xhat⟫_ℝ|) '' Set.Ici l)) ∧
        Tendsto (fun l ↦ sSup
          ((fun k ↦ |⟪xi (nk k) - xi (nk l), x (nk k) - xhat⟫_ℝ|) '' Set.Ici l))
          atTop (𝓝 0)) :
    ∃ xStar ∈ Metric.closedBall x₀ (2 * ρ), F xStar = y ∧ R xStar ≠ ⊤ ∧
      Tendsto (fun n ↦ bregmanDistReal R (xi n) xStar (x n)) atTop (𝓝 0) ∧
      Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨nk, hnk_mono, hnk_lim⟩ := hiv
  set xDag := rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax
  have hxDagB := rMinimizer_mem_closedBall_two_rho hA
  have hxDagF := rMinimizer_apply_eq hA
  have hxDag_top := rMinimizer_ne_top hA
  have hσ_pos : 0 < σ := hA.isRegPotential.sigma_pos
  obtain ⟨Ldag, hLdag⟩ := hii xDag hxDagB hxDagF hxDag_top
  have hLdag_sub : Tendsto (fun k ↦ bregmanDistReal R (xi (nk k)) xDag (x (nk k)))
      atTop (𝓝 Ldag) := hLdag.comp hnk_mono.tendsto_atTop
  have hLdag_cauchy := Metric.cauchySeq_iff.mp hLdag_sub.cauchySeq
  obtain ⟨hsup_bdd, hsup_lim⟩ := hnk_lim xDag hxDagB hxDagF hxDag_top
  have hbreg_subseq_unif : ∀ ε > 0, ∃ N : ℕ, ∀ l ≥ N, ∀ k ≥ l,
      bregmanDistReal R (xi (nk l)) (x (nk k)) (x (nk l)) < ε := by
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hLdag_cauchy (ε / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hsup_lim (ε / 2) (by positivity)
    refine ⟨max N₁ N₂, fun l hl k hlk ↦ ?_⟩
    have hl1 : N₁ ≤ l := le_trans (le_max_left _ _) hl
    have hk1 : N₁ ≤ k := le_trans hl1 hlk
    have hl2 : N₂ ≤ l := le_trans (le_max_right _ _) hl
    have h3pt := bregmanDistReal_three_point
      hxDag_top (hA.isRegPotential.isProperPotential.ne_bot xDag)
      (hi (nk k)).2.1 (hA.isRegPotential.isProperPotential.ne_bot (x (nk k)))
      (hi (nk l)).2.1 (hA.isRegPotential.isProperPotential.ne_bot (x (nk l)))
      (xi (nk k)) (xi (nk l))
    have hinner_eq : ⟪xi (nk l) - xi (nk k), xDag - x (nk k)⟫_ℝ =
        ⟪xi (nk k) - xi (nk l), x (nk k) - xDag⟫_ℝ := by
      rw [← neg_sub (xi (nk k)), ← neg_sub (x (nk k)), inner_neg_left, inner_neg_right, neg_neg]
    have hdist_d := hN₁ l hl1 k hk1
    rw [Real.dist_eq] at hdist_d
    have hdiff_lt : bregmanDistReal R (xi (nk l)) xDag (x (nk l)) -
        bregmanDistReal R (xi (nk k)) xDag (x (nk k)) < ε / 2 :=
      lt_of_le_of_lt (le_abs_self _) hdist_d
    have hsup_lt := hN₂ l hl2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sSup_nonneg (by
      rintro _ ⟨m, _, rfl⟩; exact abs_nonneg _))] at hsup_lt
    have hinner_le : |⟪xi (nk k) - xi (nk l), x (nk k) - xDag⟫_ℝ| ≤
        sSup ((fun m ↦ |⟪xi (nk m) - xi (nk l), x (nk m) - xDag⟫_ℝ|) '' Set.Ici l) :=
      le_csSup (hsup_bdd l) (mem_image_of_mem _ hlk)
    have hinner_lt : ⟪xi (nk k) - xi (nk l), x (nk k) - xDag⟫_ℝ < ε / 2 :=
      lt_of_le_of_lt ((le_abs_self _).trans hinner_le) hsup_lt
    linarith
  have hx_cauchy : CauchySeq (fun k ↦ x (nk k)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hbreg_subseq_unif (σ * ε ^ 2) (by positivity)
    refine ⟨N, fun k hk l hl ↦ ?_⟩
    rcases le_total l k with hlk | hkl
    · have hb := hN l hl k hlk
      have hquad := bregmanDistReal_ge_of_mem_subdiff hA.isRegPotential
        (hi (nk l)).2.2 (hi (nk k)).2.1
      have hsq : ‖x (nk k) - x (nk l)‖ ^ 2 < ε ^ 2 :=
        lt_of_mul_lt_mul_left (hquad.trans_lt hb) hσ_pos.le
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (x (nk k) - x (nk l))]
    · have hb := hN k hk l hkl
      have hquad := bregmanDistReal_ge_of_mem_subdiff hA.isRegPotential
        (hi (nk k)).2.2 (hi (nk l)).2.1
      have hsq : ‖x (nk l) - x (nk k)‖ ^ 2 < ε ^ 2 :=
        lt_of_mul_lt_mul_left (hquad.trans_lt hb) hσ_pos.le
      rw [dist_eq_norm, norm_sub_rev]
      nlinarith [norm_nonneg (x (nk l) - x (nk k))]
  obtain ⟨xStar, hxStar_lim⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  have hxStarB : xStar ∈ Metric.closedBall x₀ (2 * ρ) :=
    Metric.isClosed_closedBall.mem_of_tendsto hxStar_lim
      (Eventually.of_forall fun k ↦ (hi (nk k)).1)
  have hxStarF : F xStar = y := by
    have hF_cont := continuousOn_of_tangentialConeOn hA.tangentialConeOn
    have hF_lim1 : Tendsto (fun k ↦ F (x (nk k))) atTop (𝓝 (F xStar)) :=
      (hF_cont.continuousWithinAt hxStarB).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxStar_lim
          (Eventually.of_forall fun k ↦ (hi (nk k)).1))
    have hF_lim2 : Tendsto (fun k ↦ F (x (nk k))) atTop (𝓝 y) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact hiii.comp hnk_mono.tendsto_atTop
    exact tendsto_nhds_unique hF_lim1 hF_lim2
  have hxStar_sublim : ∀ ε > 0, ∃ N : ℕ, ∀ l ≥ N,
      R xStar ≠ ⊤ ∧ bregmanDistReal R (xi (nk l)) xStar (x (nk l)) ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hbreg_subseq_unif ε hε
    refine ⟨N, fun l hl ↦ ?_⟩
    have hep_closed : IsClosed {p : X × ℝ | R p.1 ≤ (p.2 : EReal)} :=
      hA.isRegPotential.lowerSemicontinuous.isClosed_epigraph.preimage
        (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))
    let rhs : ℕ → ℝ := fun m ↦ (R (x (nk l))).toReal + ε +
      ⟪xi (nk l), x (nk (m + l)) - x (nk l)⟫_ℝ
    have hmem : ∀ m : ℕ, (x (nk (m + l)), rhs m) ∈ {p : X × ℝ | R p.1 ≤ (p.2 : EReal)} := by
      intro m
      simp only [Set.mem_ofPred_eq, rhs]
      have hbl := (hN l hl (m + l) (Nat.le_add_left l m)).le
      rw [bregmanDistReal_eq_of_mem_subdiff (hi (nk l)).2.2 (hi (nk (m + l))).2.1] at hbl
      rw [← EReal.coe_toReal (hi (nk (m + l))).2.1
        (hA.isRegPotential.isProperPotential.ne_bot (x (nk (m + l)))), EReal.coe_le_coe_iff]
      linarith
    have hlim_pair : Tendsto (fun m : ℕ ↦ (x (nk (m + l)), rhs m)) atTop
        (𝓝 (xStar, (R (x (nk l))).toReal + ε + ⟪xi (nk l), xStar - x (nk l)⟫_ℝ)) := by
      refine (hxStar_lim.comp (tendsto_add_atTop_nat l)).prodMk_nhds ?_
      have hinner_t : Tendsto (fun m : ℕ ↦ ⟪xi (nk l), x (nk (m + l)) - x (nk l)⟫_ℝ) atTop
          (𝓝 ⟪xi (nk l), xStar - x (nk l)⟫_ℝ) :=
        ((innerSL ℝ (xi (nk l))).continuous.tendsto _).comp
          ((hxStar_lim.comp (tendsto_add_atTop_nat l)).sub tendsto_const_nhds)
      exact tendsto_const_nhds.add hinner_t
    have hep := hep_closed.mem_of_tendsto hlim_pair (Eventually.of_forall hmem)
    simp only [Set.mem_ofPred_eq] at hep
    have hxStar_top : R xStar ≠ ⊤ := fun ht ↦ by
      rw [ht] at hep; exact EReal.coe_ne_top _ (top_le_iff.mp hep)
    refine ⟨hxStar_top, ?_⟩
    rw [bregmanDistReal_eq_of_mem_subdiff (hi (nk l)).2.2 hxStar_top]
    rw [← EReal.coe_toReal hxStar_top (hA.isRegPotential.isProperPotential.ne_bot xStar),
      EReal.coe_le_coe_iff] at hep
    linarith
  have hxStar_top : R xStar ≠ ⊤ :=
    ((hxStar_sublim 1 zero_lt_one).choose_spec _ le_rfl).1
  have hbreg_sub_zero : Tendsto (fun l ↦ bregmanDistReal R (xi (nk l)) xStar (x (nk l)))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hxStar_sublim (ε / 2) (by positivity)
    refine ⟨N, fun l hl ↦ ?_⟩
    have hnonneg :=
      bregmanDistReal_nonneg_of_mem_subdiff hA.isRegPotential (hi (nk l)).2.2 hxStar_top
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    linarith [(hN l hl).2]
  obtain ⟨Lstar, hLstar⟩ := hii xStar hxStarB hxStarF hxStar_top
  have hLstar_eq : Lstar = 0 :=
    tendsto_nhds_unique (hLstar.comp hnk_mono.tendsto_atTop) hbreg_sub_zero
  rw [hLstar_eq] at hLstar
  have hx_full : Tendsto x atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hLstar (σ * ε ^ 2) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    have hnonneg := bregmanDistReal_nonneg_of_mem_subdiff hA.isRegPotential (hi n).2.2 hxStar_top
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at h1
    have hquad := bregmanDistReal_ge_of_mem_subdiff hA.isRegPotential (hi n).2.2 hxStar_top
    have hsq : ‖xStar - x n‖ ^ 2 < ε ^ 2 :=
      lt_of_mul_lt_mul_left (hquad.trans_lt h1) hσ_pos.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_sub_rev]
    nlinarith [norm_nonneg (xStar - x n)]
  exact ⟨xStar, hxStarB, hxStarF, hxStar_top, hLstar, hx_full⟩

/-- Sharp repair for the orthogonal-kernel claim in Proposition 3.4: assuming both
$\xi_0^{\mathrm{seq}} - \xi_0 \in \mathrm{Ker}(L(x^\dagger))^\perp$ and
$\xi_{n+1} - \xi_n \in \mathrm{Ker}(L(x^\dagger))^\perp$ for all $n$, any limit $x^*$
with $D_{\mathcal{R}}^{\xi_n}(x^*, x_n) \to 0$ coincides with $x^\dagger$. -/
theorem prop34_eq_rMinimizer_of_sub_mem_orthogonal_ker
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {x xi : ℕ → X}
    (hi : ∀ n, x n ∈ Metric.closedBall x₀ (2 * ρ) ∧ R (x n) ≠ ⊤ ∧ xi n ∈ subdiff R (x n))
    {xStar : X} (hxStarB : xStar ∈ Metric.closedBall x₀ (2 * ρ))
    (hxStarF : F xStar = y) (hxStar_top : R xStar ≠ ⊤)
    (hbreg_zero : Tendsto (fun n ↦ bregmanDistReal R (xi n) xStar (x n)) atTop (𝓝 0))
    (hinit : xi 0 - ξ₀ ∈
      (LinearMap.ker (L (rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax) : X →ₗ[ℝ] Y))ᗮ)
    (hstep : ∀ n, xi (n + 1) - xi n ∈
      (LinearMap.ker (L (rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax) : X →ₗ[ℝ] Y))ᗮ) :
    xStar = rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax := by
  set xDag := rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax
  have hxDagB := rMinimizer_mem_closedBall_two_rho hA
  have hxDagF := rMinimizer_apply_eq hA
  have hxDag_top := rMinimizer_ne_top hA
  have hσ_pos : 0 < σ := hA.isRegPotential.sigma_pos
  have hker : xDag - xStar ∈ LinearMap.ker (L xDag : X →ₗ[ℝ] Y) := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have hlin := norm_linearization_le_of_tangentialConeOn hA.tangentialConeOn hxStarB hxDagB
    rw [hxStarF, hxDagF, sub_self, norm_zero, mul_zero] at hlin
    have h0 : L xDag (xStar - xDag) = 0 := norm_le_zero_iff.mp hlin
    rw [show xDag - xStar = -(xStar - xDag) by abel, map_neg, h0, neg_zero]
  have horth_n : ∀ n : ℕ, xi n - ξ₀ ∈ (LinearMap.ker (L xDag : X →ₗ[ℝ] Y))ᗮ := by
    intro n
    induction n with
    | zero => exact hinit
    | succ n ihn =>
      rw [show xi (n + 1) - ξ₀ = (xi (n + 1) - xi n) + (xi n - ξ₀) by abel]
      exact Submodule.add_mem _ (hstep n) ihn
  have hmin : bregmanDistReal R ξ₀ xDag x₀ ≤ bregmanDistReal R ξ₀ xStar x₀ :=
    bregmanDistReal_rMinimizer_le hA (hA.closedBall_two_rho_subset hxStarB) hxStarF hxStar_top
  have hquad_le : ∀ n : ℕ, σ * ‖xDag - x n‖ ^ 2 ≤ bregmanDistReal R (xi n) xStar (x n) := by
    intro n
    have horth0 : ⟪xi n - ξ₀, xDag - xStar⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' _ _).mp (horth_n n) _ hker
    have hid : bregmanDistReal R (xi n) xDag (x n) - bregmanDistReal R (xi n) xStar (x n) =
        bregmanDistReal R ξ₀ xDag x₀ - bregmanDistReal R ξ₀ xStar x₀ -
          ⟪xi n - ξ₀, xDag - xStar⟫_ℝ := by
      rw [bregmanDistReal_eq_of_mem_subdiff (hi n).2.2 hxDag_top,
        bregmanDistReal_eq_of_mem_subdiff (hi n).2.2 hxStar_top,
        bregmanDistReal_eq_of_mem_subdiff hA.mem_subdiff_x₀ hxDag_top,
        bregmanDistReal_eq_of_mem_subdiff hA.mem_subdiff_x₀ hxStar_top]
      have hlin1 : ⟪xi n, xDag - x n⟫_ℝ - ⟪xi n, xStar - x n⟫_ℝ = ⟪xi n, xDag - xStar⟫_ℝ := by
        rw [← inner_sub_right]; congr 1; abel
      have hlin2 : ⟪ξ₀, xDag - x₀⟫_ℝ - ⟪ξ₀, xStar - x₀⟫_ℝ = ⟪ξ₀, xDag - xStar⟫_ℝ := by
        rw [← inner_sub_right]; congr 1; abel
      have hlin3 : ⟪xi n - ξ₀, xDag - xStar⟫_ℝ =
          ⟪xi n, xDag - xStar⟫_ℝ - ⟪ξ₀, xDag - xStar⟫_ℝ := inner_sub_left _ _ _
      linarith
    have hquad := bregmanDistReal_ge_of_mem_subdiff hA.isRegPotential (hi n).2.2 hxDag_top
    linarith
  have hx_to_xDag : Tendsto x atTop (𝓝 xDag) := by
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hbreg_zero (σ * ε ^ 2) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    have hnonneg := bregmanDistReal_nonneg_of_mem_subdiff hA.isRegPotential (hi n).2.2 hxStar_top
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at h1
    have hsq : ‖xDag - x n‖ ^ 2 < ε ^ 2 :=
      lt_of_mul_lt_mul_left ((hquad_le n).trans_lt h1) hσ_pos.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_sub_rev]
    nlinarith [norm_nonneg (xDag - x n)]
  have hx_to_xStar : Tendsto x atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hbreg_zero (σ * ε ^ 2) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    have hnonneg := bregmanDistReal_nonneg_of_mem_subdiff hA.isRegPotential (hi n).2.2 hxStar_top
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at h1
    have hquad := bregmanDistReal_ge_of_mem_subdiff hA.isRegPotential (hi n).2.2 hxStar_top
    have hsq : ‖xStar - x n‖ ^ 2 < ε ^ 2 :=
      lt_of_mul_lt_mul_left (hquad.trans_lt h1) hσ_pos.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_sub_rev]
    nlinarith [norm_nonneg (xStar - x n)]
  exact tendsto_nhds_unique hx_to_xStar hx_to_xDag

/-- Counterexample to the unamended orthogonal-kernel claim in Proposition 3.4: on
$X = \mathbb{R}^2$ with $\mathcal{R}(x) = \frac{1}{2}\|x\|^2$, $F(u_0, u_1) = u_0$, $y = 0$,
$x_0 = \xi_0 = (0, 0)$ (so $x^\dagger = (0, 0)$), the constant sequence $x_n = \xi_n = (0, 1)$
satisfies all hypotheses (i)–(iv) of Proposition 3.4 and
$\xi_{n+1} - \xi_n = 0 \in \mathrm{Ker}(L(x^\dagger))^\perp$, yet $x^* = (0, 1) \ne
x^\dagger$. -/
theorem prop34_erratum_counterexample :
    ∃ (R : EuclideanSpace ℝ (Fin 2) → EReal) (σ : ℝ)
      (F : EuclideanSpace ℝ (Fin 2) → ℝ) (D : Set (EuclideanSpace ℝ (Fin 2))) (y : ℝ)
      (x₀ ξ₀ : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ)
      (L : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) (η Lmax : ℝ)
      (x xi : ℕ → EuclideanSpace ℝ (Fin 2)),
      InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax ∧
      (∀ n, x n ∈ Metric.closedBall x₀ (2 * ρ) ∧ R (x n) ≠ ⊤ ∧ xi n ∈ subdiff R (x n)) ∧
      (∀ xhat ∈ Metric.closedBall x₀ (2 * ρ), F xhat = y → R xhat ≠ ⊤ →
        ∃ Lx : ℝ, Tendsto (fun n ↦ bregmanDistReal R (xi n) xhat (x n)) atTop (𝓝 Lx)) ∧
      Tendsto (fun n ↦ ‖F (x n) - y‖) atTop (𝓝 0) ∧
      (∃ nk : ℕ → ℕ, StrictMono nk ∧
        ∀ xhat ∈ Metric.closedBall x₀ (2 * ρ), F xhat = y → R xhat ≠ ⊤ →
          (∀ l, BddAbove
            ((fun k ↦ |⟪xi (nk k) - xi (nk l), x (nk k) - xhat⟫_ℝ|) '' Set.Ici l)) ∧
          Tendsto (fun l ↦ sSup
            ((fun k ↦ |⟪xi (nk k) - xi (nk l), x (nk k) - xhat⟫_ℝ|) '' Set.Ici l))
            atTop (𝓝 0)) ∧
      (∀ n, xi (n + 1) - xi n ∈
        (LinearMap.ker (L (rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ))ᗮ) ∧
      ∃ xStar ∈ Metric.closedBall x₀ (2 * ρ), F xStar = y ∧ R xStar ≠ ⊤ ∧
        Tendsto (fun n ↦ bregmanDistReal R (xi n) xStar (x n)) atTop (𝓝 0) ∧
        xStar ≠ rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax := by
  let R : EuclideanSpace ℝ (Fin 2) → EReal :=
    fun z ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ e₀
  have hR_sub : ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ subdiff R z := by
    intro z
    rw [mem_subdiff_iff, TauCeti.mem_subdifferential_iff]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun x' ↦ ?_⟩
    dsimp only [R]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply]
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖x' - z‖ ^ 2 := by positivity
    have hexp : ‖x'‖ ^ 2 = ‖z‖ ^ 2 + 2 * ⟪x' - z, z⟫_ℝ + ‖x' - z‖ ^ 2 := by
      calc ‖x'‖ ^ 2 = ‖(x' - z) + z‖ ^ 2 := by congr 2; abel
        _ = ‖x' - z‖ ^ 2 + 2 * ⟪x' - z, z⟫_ℝ + ‖z‖ ^ 2 := norm_add_sq_real _ _
        _ = ‖z‖ ^ 2 + 2 * ⟪x' - z, z⟫_ℝ + ‖x' - z‖ ^ 2 := by ring
    linarith
  have hR_reg : IsRegPotential R (1 / 2) := by
    rw [isRegPotential_iff_comb]
    refine ⟨by norm_num, ⟨fun z ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩,
      (continuous_coe_real_ereal.comp
        (continuous_const.mul (continuous_norm.pow 2))).lowerSemicontinuous, ?_⟩
    intro xbar x _ _ t _ _
    dsimp only [R]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.toReal_coe, EReal.toReal_coe]
    have h1 : ‖t • xbar + (1 - t) • x‖ ^ 2 =
        t ^ 2 * ‖xbar‖ ^ 2 + 2 * t * (1 - t) * ⟪xbar, x⟫_ℝ + (1 - t) ^ 2 * ‖x‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      ring
    have h2 : ‖xbar - x‖ ^ 2 = ‖xbar‖ ^ 2 - 2 * ⟪xbar, x⟫_ℝ + ‖x‖ ^ 2 := norm_sub_sq_real _ _
    nlinarith [sq_nonneg ‖xbar‖, sq_nonneg ‖x‖]
  have hA_norm : ‖A‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound A zero_le_one fun z ↦ ?_
    dsimp only [A, innerSL_apply_apply]
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    calc |⟪e₀, z⟫_ℝ| ≤ ‖e₀‖ * ‖z‖ := abs_real_inner_le_norm e₀ z
      _ = 1 * ‖z‖ := by rw [he₀]
  have hTC : TangentialConeOn A (fun _ ↦ A) (Metric.closedBall 0 (2 * 2)) 0 1 := by
    refine ⟨le_rfl, zero_lt_one, zero_lt_one, continuousOn_const, fun _ _ ↦ hA_norm,
      fun u _ v _ ↦ ?_⟩
    simp [map_sub]
  have hA_assump : InverseProblemAssumptions R (1 / 2) A Set.univ 0 0 0 2 (fun _ ↦ A) 0 1 := by
    refine ⟨hR_reg, by norm_num, hR_sub 0, Set.subset_univ _, ?_,
      ContinuousLinearMap.weaklyClosedOn_univ A, hTC⟩
    refine ⟨0, Set.mem_univ _, map_zero A, ?_⟩
    rw [bregmanDist_apply]
    dsimp only [R]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      EReal.coe_zero, sub_zero, inner_zero_left]
    norm_cast
    norm_num
  have hxDag_eq : rMinimizer R (1 / 2) A Set.univ 0 0 0 2 (fun _ ↦ A) 0 1 = 0 := by
    refine (eq_rMinimizer_of_le hA_assump (Set.mem_univ _) (map_zero A) (EReal.coe_ne_top _)
      ?_).symm
    have h0 : bregmanDistReal R 0 0 0 = 0 :=
      bregmanDistReal_self (R := R) (EReal.coe_ne_top _) (EReal.coe_ne_bot _) 0
    rw [h0]
    exact bregmanDistReal_nonneg_of_mem_subdiff hR_reg (hR_sub 0) (rMinimizer_ne_top hA_assump)
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hAe₁ : A e₁ = 0 := by
    dsimp only [A, innerSL_apply_apply, e₀, e₁]
    rw [EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.single]
  refine ⟨R, 1 / 2, A, Set.univ, 0, 0, 0, 2, fun _ ↦ A, 0, 1,
    fun _ ↦ e₁, fun _ ↦ e₁, hA_assump, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, EReal.coe_ne_top _, hR_sub e₁⟩
    rw [Metric.mem_closedBall, dist_zero_right, he₁_norm]; norm_num
  · intro xhat _ _ _
    exact ⟨bregmanDistReal R e₁ xhat e₁, tendsto_const_nhds⟩
  · simp [hAe₁]
  · refine ⟨id, strictMono_id, fun xhat _ _ _ ↦ ⟨?_, ?_⟩⟩
    · intro l
      refine ⟨0, ?_⟩
      rintro _ ⟨k, _, rfl⟩
      simp
    · have hconst : (fun l : ℕ ↦ sSup
          ((fun k : ℕ ↦ |⟪e₁ - e₁, e₁ - xhat⟫_ℝ|) '' Set.Ici l)) = fun _ ↦ 0 := by
        ext l
        have himg : ((fun k : ℕ ↦ |⟪e₁ - e₁, e₁ - xhat⟫_ℝ|) '' Set.Ici l) = {0} := by
          ext r
          simp only [Set.mem_image, Set.mem_Ici, Set.mem_singleton_iff, sub_self, inner_zero_left,
            abs_zero]
          exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨l, le_rfl, hr.symm⟩⟩
        rw [himg, csSup_singleton]
      rw [hconst]
      exact tendsto_const_nhds
  · intro n
    rw [sub_self]
    exact Submodule.zero_mem _
  · refine ⟨e₁, ?_, hAe₁, EReal.coe_ne_top _, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, he₁_norm]; norm_num
    · simp_rw [bregmanDistReal_self (R := R) (EReal.coe_ne_top _) (EReal.coe_ne_bot _) e₁]
      exact tendsto_const_nhds
    · rw [hxDag_eq]
      intro h0
      have h1 : ‖e₁‖ = ‖(0 : EuclideanSpace ℝ (Fin 2))‖ := congrArg norm h0
      rw [he₁_norm, norm_zero] at h1
      norm_num at h1

end GeneralProposition

section StrongConvergence

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {R : X → EReal} {σ : ℝ} {F : X → Y} {D : Set X} {y : Y}
  {x₀ ξ₀ : X} {ρ : ℝ} {L : X → (X →L[ℝ] Y)} {η Lmax : ℝ}

private lemma ahb0Seq_xi_sub_eq_sum
    (p : AHBParams) (R : X → EReal) (σ : ℝ) (F : X → Y)
    (L : X → (X →L[ℝ] Y)) (η Lmax : ℝ) (y : Y) (ξ₀ : X) (n : ℕ) :
    let s := ahb0Seq p R σ F L η Lmax y ξ₀
    (s (n + 1)).xi - (s n).xi =
      -∑ i ∈ Finset.range (n + 1),
        (∏ j ∈ Finset.Icc (i + 1) n,
          ahbBeta p σ ((L (s j).x).adjoint (F (s j).x - y)) ((s j).xi - (s j).xiPrev)
            (ahb0Alpha p F L Lmax y (s j).x) (s j).gammaTilde) •
        (ahb0Alpha p F L Lmax y (s i).x • (L (s i).x).adjoint (F (s i).x - y)) := by
  dsimp only
  set s := ahb0Seq p R σ F L η Lmax y ξ₀
  set g : ℕ → X := fun j ↦ (L (s j).x).adjoint (F (s j).x - y)
  set α : ℕ → ℝ := fun j ↦ ahb0Alpha p F L Lmax y (s j).x
  set β : ℕ → ℝ := fun j ↦
    ahbBeta p σ (g j) ((s j).xi - (s j).xiPrev) (α j) (s j).gammaTilde
  induction n with
  | zero =>
    have h0 := ahb0Seq_xi_succ p R σ F L η Lmax y ξ₀ 0
    dsimp only at h0
    change (s 1).xi = (s 0).xi - α 0 • g 0 + β 0 • ((s 0).xi - (s 0).xiPrev) at h0
    have hm0 : (s 0).xi - (s 0).xiPrev = 0 := ahb0Seq_zero_m _ _ _ _ _ _ _ _ _
    rw [h0, hm0, smul_zero, add_zero, sub_sub_cancel_left]
    simp [g, α]
  | succ n ih =>
    have hsucc := ahb0Seq_xi_succ p R σ F L η Lmax y ξ₀ (n + 1)
    dsimp only at hsucc
    have hprev := ahb0Seq_xiPrev_succ p R σ F L η Lmax y ξ₀ n
    change (s (n + 2)).xi = (s (n + 1)).xi - α (n + 1) • g (n + 1) +
      β (n + 1) • ((s (n + 1)).xi - (s (n + 1)).xiPrev) at hsucc
    change (s (n + 1)).xiPrev = (s n).xi at hprev
    have hstep : (s (n + 2)).xi - (s (n + 1)).xi =
        -(α (n + 1) • g (n + 1)) + β (n + 1) • ((s (n + 1)).xi - (s n).xi) := by
      rw [hsucc, hprev]; abel
    rw [hstep, ih, smul_neg, Finset.smul_sum]
    have htop : Finset.Icc (n + 1 + 1) (n + 1) = ∅ := Finset.Icc_eq_empty (by omega)
    have hrhs : ∑ i ∈ Finset.range (n + 1 + 1),
        (∏ j ∈ Finset.Icc (i + 1) (n + 1), β j) • (α i • g i) =
        α (n + 1) • g (n + 1) +
          ∑ i ∈ Finset.range (n + 1),
            β (n + 1) • ((∏ j ∈ Finset.Icc (i + 1) n, β j) • (α i • g i)) := by
      rw [Finset.sum_range_succ, htop, Finset.prod_empty, one_smul, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ n := Finset.mem_range_succ_iff.mp hi
      have hins : Finset.Icc (i + 1) (n + 1) = insert (n + 1) (Finset.Icc (i + 1) n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : n + 1 ∉ Finset.Icc (i + 1) n := by
        simp only [Finset.mem_Icc]; omega
      rw [hins, Finset.prod_insert hnotmem, mul_smul]
    dsimp only [α, g] at hrhs ⊢
    rw [hrhs, neg_add]

private lemma ahb0WeightedSum_eq
    (b : ℝ) (a : ℕ → ℝ) (M : ℕ) :
    (∑ n ∈ Finset.range M, ∑ i ∈ Finset.range (n + 1), b ^ (n - i) * a i) =
      ∑ i ∈ Finset.range M, (∑ d ∈ Finset.range (M - i), b ^ d) * a i := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    have hsplit : ∑ i ∈ Finset.range M, (∑ d ∈ Finset.range (M + 1 - i), b ^ d) * a i =
        (∑ i ∈ Finset.range M, (∑ d ∈ Finset.range (M - i), b ^ d) * a i) +
          ∑ i ∈ Finset.range M, b ^ (M - i) * a i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < M := Finset.mem_range.mp hi
      rw [show M + 1 - i = (M - i) + 1 by omega, Finset.sum_range_succ, add_mul]
    rw [hsplit, Finset.sum_range_succ]
    simp [add_assoc]

private lemma ahb0WeightedSum_sub_eq
    (b : ℝ) (a : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    (∑ n ∈ Finset.range B, ∑ i ∈ Finset.range (n + 1), b ^ (n - i) * a i) -
        (∑ n ∈ Finset.range A, ∑ i ∈ Finset.range (n + 1), b ^ (n - i) * a i) =
      ∑ m ∈ Finset.range (B - A),
        ∑ i ∈ Finset.range (A + m + 1), b ^ (A + m - i) * a i := by
  have hB : B = A + (B - A) := (Nat.add_sub_of_le hAB).symm
  conv_lhs => arg 1; rw [hB, Finset.sum_range_add]
  ring

private lemma adjoint_mem_orthogonal_ker (A : X →L[ℝ] Y) (v : Y) :
    A.adjoint v ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro w hw
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw
  rw [ContinuousLinearMap.adjoint_inner_left, hw, inner_zero_right]

/-- Strong convergence of Algorithm 2 for any $0 \le \beta < 1$
(`p.β < 1` in $\mathbb{R}_{\ge 0}^\infty$). -/
theorem ahb0Seq_strong_convergence_of_lt_one
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hβ_lt : p.β < 1)
    (hμ₀_pos : 0 < p.μ₀) (hμ₀_lt : p.μ₀ < 4 * σ * (1 - η))
    (hμ₁_pos : 0 < p.μ₁) :
    ∃ xStar ∈ Metric.closedBall x₀ (2 * ρ), F xStar = y ∧ R xStar ≠ ⊤ ∧
      Tendsto (fun n ↦ bregmanDistReal R (ahb0Seq p R σ F L η Lmax y ξ₀ n).xi xStar
        (ahb0Seq p R σ F L η Lmax y ξ₀ n).x) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (ahb0Seq p R σ F L η Lmax y ξ₀ n).x) atTop (𝓝 xStar) := by
  classical
  set s := ahb0Seq p R σ F L η Lmax y ξ₀
  set r : ℕ → Y := fun n ↦ F (s n).x - y
  set g : ℕ → X := fun n ↦ (L (s n).x).adjoint (r n)
  set α : ℕ → ℝ := fun n ↦ ahb0Alpha p F L Lmax y (s n).x
  set β : ℕ → ℝ := fun n ↦
    ahbBeta p σ (g n) ((s n).xi - (s n).xiPrev) (α n) (s n).gammaTilde
  have hβ_ne_top : p.β ≠ ⊤ := hβ_lt.ne_top
  have hβ_real_lt : p.β.toReal < 1 := by
    have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
    rw [h1] at hβ_lt
    simpa [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal hβ_ne_top ENNReal.ofReal_ne_top).mpr hβ_lt
  have hβ_real_nonneg : 0 ≤ p.β.toReal := ENNReal.toReal_nonneg
  have hr_lim : Tendsto (fun n ↦ ‖r n‖) atTop (𝓝 0) := by
    rw [← tendsto_iff_norm_sub_tendsto_zero]
    exact ahb0Seq_tendsto_apply hA hμ₀_pos hμ₀_lt hμ₁_pos
  have hex_next : ∀ m : ℕ, ∃ n : ℕ, m + 1 ≤ n ∧ ‖r n‖ ≤ ‖r m‖ := by
    intro m
    by_cases hrm : ‖r m‖ = 0
    · have hFm : F (s m).x = y := sub_eq_zero.mp (norm_eq_zero.mp hrm)
      have hxm1 : (s (m + 1)).x = (s m).x :=
        ahb0Seq_eq_of_apply_eq hA hμ₀_pos hμ₀_lt hμ₁_pos hFm (Nat.lt_succ_self m)
      exact ⟨m + 1, le_rfl, by dsimp only [r]; rw [hxm1]⟩
    · have hpos : 0 < ‖r m‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hrm)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hr_lim ‖r m‖ hpos
      refine ⟨max (m + 1) N, le_max_left _ _, ?_⟩
      have h1 := hN (max (m + 1) N) (le_max_right _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.le
  let nk : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ Nat.find (hex_next prev))
  have hnk_succ_ge : ∀ k : ℕ, nk k + 1 ≤ nk (k + 1) := fun k ↦
    (Nat.find_spec (hex_next (nk k))).1
  have hnk_succ_le : ∀ k : ℕ, ‖r (nk (k + 1))‖ ≤ ‖r (nk k)‖ := fun k ↦
    (Nat.find_spec (hex_next (nk k))).2
  have hnk_mono : StrictMono nk := strictMono_nat_of_lt_succ fun k ↦ by
    have := hnk_succ_ge k; omega
  have hnk_pref_min : ∀ k n : ℕ, n ≤ nk k → ‖r (nk k)‖ ≤ ‖r n‖ := by
    intro k
    induction k with
    | zero =>
      intro n hn
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
      subst hn0; exact le_rfl
    | succ k ihk =>
      intro n hn
      rcases le_or_gt n (nk k) with hle | hgt
      · exact (hnk_succ_le k).trans (ihk n hle)
      · rcases eq_or_lt_of_le hn with rfl | hlt
        · exact le_rfl
        · have hnot : ¬(nk k + 1 ≤ n ∧ ‖r n‖ ≤ ‖r (nk k)‖) :=
            Nat.find_min (hex_next (nk k)) hlt
          have hr_gt : ‖r (nk k)‖ < ‖r n‖ := by
            by_contra hle'
            push Not at hle'
            exact hnot ⟨by omega, hle'⟩
          exact (hnk_succ_le k).trans hr_gt.le
  set b : ℝ := p.β.toReal
  set S : ℕ → ℝ := fun M ↦ ∑ n ∈ Finset.range M, ∑ i ∈ Finset.range (n + 1),
    b ^ (n - i) * α i * ‖r i‖ ^ 2
  have hS_mono : Monotone S := by
    refine monotone_nat_of_le_succ fun M ↦ ?_
    dsimp only [S]
    rw [Finset.sum_range_succ]
    have hnonneg : 0 ≤ ∑ i ∈ Finset.range (M + 1), b ^ (M - i) * α i * ‖r i‖ ^ 2 := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hαi := ahb0Alpha_nonneg hμ₀_pos.le hμ₁_pos.le F L Lmax y (s i).x
      positivity
    linarith
  have hS_bdd : ∀ M : ℕ, S M ≤ (1 / (1 - b)) * ∑' i : ℕ, α i * ‖r i‖ ^ 2 := by
    intro M
    have h1b_pos : 0 < 1 - b := sub_pos.mpr hβ_real_lt
    have hrew : S M = ∑ i ∈ Finset.range M, (∑ d ∈ Finset.range (M - i), b ^ d) *
        (α i * ‖r i‖ ^ 2) := by
      simpa [S, mul_assoc] using ahb0WeightedSum_eq b (fun i ↦ α i * ‖r i‖ ^ 2) M
    rw [hrew]
    have hgeom : ∀ m : ℕ, ∑ d ∈ Finset.range m, b ^ d ≤ 1 / (1 - b) := by
      intro m
      rw [le_div_iff₀' h1b_pos]
      have htel : (1 - b) * ∑ d ∈ Finset.range m, b ^ d = 1 - b ^ m := by
        have h1 := geom_sum_mul_neg b m; linarith
      have hbm : 0 ≤ b ^ m := pow_nonneg hβ_real_nonneg m
      linarith
    have hsum_le : ∑ i ∈ Finset.range M, (∑ d ∈ Finset.range (M - i), b ^ d) *
        (α i * ‖r i‖ ^ 2) ≤ ∑ i ∈ Finset.range M, (1 / (1 - b)) * (α i * ‖r i‖ ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hαi := ahb0Alpha_nonneg hμ₀_pos.le hμ₁_pos.le F L Lmax y (s i).x
      exact mul_le_mul_of_nonneg_right (hgeom (M - i)) (by positivity)
    rw [← Finset.mul_sum] at hsum_le
    have htsum := (ahb0Seq_summable_alpha_sq hA hμ₀_pos hμ₀_lt hμ₁_pos).sum_le_tsum
      (Finset.range M) (fun i _ ↦ by
        have hαi := ahb0Alpha_nonneg hμ₀_pos.le hμ₁_pos.le F L Lmax y (s i).x
        positivity)
    exact hsum_le.trans (mul_le_mul_of_nonneg_left htsum (by positivity))
  have hS_lim : Tendsto S atTop (𝓝 (⨆ M : ℕ, S M)) :=
    tendsto_atTop_ciSup hS_mono ⟨(1 / (1 - b)) * ∑' i : ℕ, α i * ‖r i‖ ^ 2, by
      rintro _ ⟨M, rfl⟩; exact hS_bdd M⟩
  have hS_cauchy := Metric.cauchySeq_iff.mp hS_lim.cauchySeq
  have h1η_nonneg : 0 ≤ 1 + η := by linarith [hA.tangentialConeOn.1]
  refine exists_tendsto_bregmanDistReal_zero hA
    (fun n ↦ ?_) (fun xhat hxhatB hxhatF hxhat_top ↦ ?_)
    hr_lim ⟨nk, hnk_mono, fun xhat hxhatB hxhatF hxhat_top ↦ ?_⟩
  · refine ⟨(ahb0Seq_mem_closedBall_two_rho hA hμ₀_pos hμ₀_lt hμ₁_pos n).1, ?_, ?_⟩
    · rw [ahb0Seq_x_eq_conjGrad]; exact apply_conjGrad_ne_top hA.isRegPotential _
    · rw [ahb0Seq_x_eq_conjGrad]; exact mem_subdiff_conjGrad hA.isRegPotential _
  · have hant :=
      ahb0Seq_bregmanDistReal_antitone hA hμ₀_pos hμ₀_lt hμ₁_pos hxhatB hxhatF hxhat_top
    refine ⟨⨅ n : ℕ, bregmanDistReal R (s n).xi xhat (s n).x, tendsto_atTop_ciInf hant ⟨0, ?_⟩⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [ahb0Seq_x_eq_conjGrad]
    exact bregmanDistReal_nonneg_of_mem_subdiff hA.isRegPotential
      (mem_subdiff_conjGrad hA.isRegPotential _) hxhat_top
  · have hbound_kl : ∀ l k : ℕ, l ≤ k →
        |⟪(s (nk k)).xi - (s (nk l)).xi, (s (nk k)).x - xhat⟫_ℝ| ≤
          3 * (1 + η) * (S (nk k) - S (nk l)) := by
      intro l k hlk
      have hnkl_le : nk l ≤ nk k := hnk_mono.monotone hlk
      have htel : (s (nk k)).xi - (s (nk l)).xi =
          ∑ m ∈ Finset.range (nk k - nk l),
            ((s (nk l + m + 1)).xi - (s (nk l + m)).xi) := by
        have hsub := Finset.sum_range_sub (fun m ↦ (s (nk l + m)).xi) (nk k - nk l)
        rw [Nat.add_sub_of_le hnkl_le, add_zero] at hsub
        simpa [Nat.add_assoc] using hsub.symm
      rw [htel, sum_inner]
      have habs_sum : |∑ m ∈ Finset.range (nk k - nk l),
          ⟪(s (nk l + m + 1)).xi - (s (nk l + m)).xi, (s (nk k)).x - xhat⟫_ℝ| ≤
          ∑ m ∈ Finset.range (nk k - nk l),
            |⟪(s (nk l + m + 1)).xi - (s (nk l + m)).xi, (s (nk k)).x - xhat⟫_ℝ| :=
        Finset.abs_sum_le_sum_abs _ _
      have hterm_n : ∀ n : ℕ, n < nk k →
          |⟪(s (n + 1)).xi - (s n).xi, (s (nk k)).x - xhat⟫_ℝ| ≤
            3 * (1 + η) * ∑ i ∈ Finset.range (n + 1), b ^ (n - i) * α i * ‖r i‖ ^ 2 := by
        intro n hn_lt
        rw [ahb0Seq_xi_sub_eq_sum]
        change |⟪-∑ i ∈ Finset.range (n + 1),
            (∏ j ∈ Finset.Icc (i + 1) n, β j) • (α i • g i), (s (nk k)).x - xhat⟫_ℝ| ≤ _
        rw [inner_neg_left, abs_neg, sum_inner]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_le_n : i ≤ n := Finset.mem_range_succ_iff.mp hi
        rw [real_inner_smul_left, real_inner_smul_left, abs_mul, abs_mul]
        have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.Icc (i + 1) n, β j :=
          Finset.prod_nonneg fun j _ ↦ ahbBeta_nonneg _ _ _ _ _ _
        have hprod_le : ∏ j ∈ Finset.Icc (i + 1) n, β j ≤ b ^ (n - i) := by
          have hcard : (Finset.Icc (i + 1) n).card = n - i := by rw [Nat.card_Icc]; omega
          rw [← hcard]
          refine Finset.induction_on (Finset.Icc (i + 1) n) (by simp) fun a S ha ihS ↦ ?_
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
          exact mul_le_mul (ahbBeta_le_toReal hβ_ne_top _ _ _ _ _) ihS
            (Finset.prod_nonneg fun j _ ↦ ahbBeta_nonneg _ _ _ _ _ _) hβ_real_nonneg
        have hαi_nonneg : 0 ≤ α i := ahb0Alpha_nonneg hμ₀_pos.le hμ₁_pos.le F L Lmax y (s i).x
        have hadj : ⟪g i, (s (nk k)).x - xhat⟫_ℝ =
            ⟪r i, L (s i).x ((s (nk k)).x - xhat)⟫_ℝ :=
          ContinuousLinearMap.adjoint_inner_left _ _ _
        have hiB := (ahb0Seq_mem_closedBall_two_rho hA hμ₀_pos hμ₀_lt hμ₁_pos i).1
        have hnkB := (ahb0Seq_mem_closedBall_two_rho hA hμ₀_pos hμ₀_lt hμ₁_pos (nk k)).1
        have hL_bound : ‖L (s i).x ((s (nk k)).x - xhat)‖ ≤ 3 * (1 + η) * ‖r i‖ := by
          have hsplit : (s (nk k)).x - xhat =
              ((s (nk k)).x - (s i).x) + ((s i).x - xhat) := by abel
          have h1 := norm_linearization_le_of_tangentialConeOn hA.tangentialConeOn hnkB hiB
          have h2 := norm_linearization_le_of_tangentialConeOn hA.tangentialConeOn hxhatB hiB
          have hF1 : ‖F (s (nk k)).x - F (s i).x‖ ≤ ‖r (nk k)‖ + ‖r i‖ := by
            have heq : F (s (nk k)).x - F (s i).x = r (nk k) - r i := by dsimp only [r]; abel
            rw [heq]; exact norm_sub_le _ _
          have hF2 : ‖F xhat - F (s i).x‖ = ‖r i‖ := by
            dsimp only [r]; rw [hxhatF, norm_sub_rev]
          have hmin_r : ‖r (nk k)‖ ≤ ‖r i‖ := hnk_pref_min k i (by omega)
          calc ‖L (s i).x ((s (nk k)).x - xhat)‖
              = ‖L (s i).x ((s (nk k)).x - (s i).x) + L (s i).x ((s i).x - xhat)‖ := by
                  rw [hsplit, map_add]
            _ ≤ ‖L (s i).x ((s (nk k)).x - (s i).x)‖ +
                  ‖L (s i).x ((s i).x - xhat)‖ := norm_add_le _ _
            _ ≤ (1 + η) * (‖r (nk k)‖ + ‖r i‖) + (1 + η) * ‖r i‖ := by
                  have hb1 : ‖L (s i).x ((s (nk k)).x - (s i).x)‖ ≤
                      (1 + η) * (‖r (nk k)‖ + ‖r i‖) :=
                    h1.trans (mul_le_mul_of_nonneg_left hF1 h1η_nonneg)
                  have hb2 : ‖L (s i).x ((s i).x - xhat)‖ ≤ (1 + η) * ‖r i‖ := by
                    have hneg : ‖L (s i).x ((s i).x - xhat)‖ =
                        ‖L (s i).x (xhat - (s i).x)‖ := by
                      rw [← norm_neg, ← map_neg, neg_sub]
                    rw [hneg]
                    change ‖L (s i).x (xhat - (s i).x)‖ ≤ (1 + η) * ‖F xhat - F (s i).x‖ at h2
                    simpa [hF2] using h2
                  linarith
            _ ≤ (1 + η) * (‖r i‖ + ‖r i‖) + (1 + η) * ‖r i‖ := by nlinarith
            _ = 3 * (1 + η) * ‖r i‖ := by ring
        have hcs : |⟪g i, (s (nk k)).x - xhat⟫_ℝ| ≤ 3 * (1 + η) * ‖r i‖ ^ 2 := by
          rw [hadj]
          calc |⟪r i, L (s i).x ((s (nk k)).x - xhat)⟫_ℝ|
              ≤ ‖r i‖ * ‖L (s i).x ((s (nk k)).x - xhat)‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖r i‖ * (3 * (1 + η) * ‖r i‖) :=
                  mul_le_mul_of_nonneg_left hL_bound (norm_nonneg _)
            _ = 3 * (1 + η) * ‖r i‖ ^ 2 := by ring
        rw [abs_of_nonneg hprod_nonneg, abs_of_nonneg hαi_nonneg]
        calc (∏ j ∈ Finset.Icc (i + 1) n, β j) * (α i * |⟪g i, (s (nk k)).x - xhat⟫_ℝ|)
            ≤ b ^ (n - i) * (α i * (3 * (1 + η) * ‖r i‖ ^ 2)) :=
                mul_le_mul hprod_le (mul_le_mul_of_nonneg_left hcs hαi_nonneg) (by positivity)
                  (pow_nonneg hβ_real_nonneg _)
          _ = 3 * (1 + η) * (b ^ (n - i) * α i * ‖r i‖ ^ 2) := by ring
      calc |∑ m ∈ Finset.range (nk k - nk l),
            ⟪(s (nk l + m + 1)).xi - (s (nk l + m)).xi, (s (nk k)).x - xhat⟫_ℝ|
          ≤ ∑ m ∈ Finset.range (nk k - nk l),
              |⟪(s (nk l + m + 1)).xi - (s (nk l + m)).xi, (s (nk k)).x - xhat⟫_ℝ| := habs_sum
        _ ≤ ∑ m ∈ Finset.range (nk k - nk l),
              3 * (1 + η) *
                ∑ i ∈ Finset.range (nk l + m + 1), b ^ (nk l + m - i) * α i * ‖r i‖ ^ 2 := by
              refine Finset.sum_le_sum fun m hm ↦ hterm_n (nk l + m) ?_
              have := Finset.mem_range.mp hm; omega
        _ = 3 * (1 + η) * (S (nk k) - S (nk l)) := by
              have hsubS := ahb0WeightedSum_sub_eq b (fun i ↦ α i * ‖r i‖ ^ 2) hnkl_le
              dsimp only [S]
              conv_lhs => rw [← Finset.mul_sum]
              congr 1
              have h1 : (∑ m ∈ Finset.range (nk k - nk l),
                  ∑ i ∈ Finset.range (nk l + m + 1), b ^ (nk l + m - i) * α i * ‖r i‖ ^ 2) =
                  ∑ m ∈ Finset.range (nk k - nk l),
                    ∑ i ∈ Finset.range (nk l + m + 1), b ^ (nk l + m - i) * (α i * ‖r i‖ ^ 2) :=
                Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
              exact (h1.trans hsubS.symm).trans (by simp [mul_assoc])
    refine ⟨fun l ↦ ?_, ?_⟩
    · refine ⟨3 * (1 + η) * ((1 / (1 - b)) * ∑' i : ℕ, α i * ‖r i‖ ^ 2), ?_⟩
      rintro _ ⟨k, hlk, rfl⟩
      have hS_nonneg : 0 ≤ S (nk l) := by
        dsimp only [S]
        refine Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun i _ ↦ ?_
        have hαi := ahb0Alpha_nonneg hμ₀_pos.le hμ₁_pos.le F L Lmax y (s i).x
        positivity
      exact (hbound_kl l k hlk).trans (mul_le_mul_of_nonneg_left
        (by linarith [hS_bdd (nk k)]) (by positivity))
    · rw [Metric.tendsto_atTop]
      intro ε hε
      set C : ℝ := 3 * (1 + η) + 1
      have hC_pos : 0 < C := by positivity
      obtain ⟨N, hN⟩ := hS_cauchy (ε / C) (by positivity)
      refine ⟨N, fun l hl ↦ ?_⟩
      have hnonneg : 0 ≤ sSup ((fun k ↦
          |⟪(s (nk k)).xi - (s (nk l)).xi, (s (nk k)).x - xhat⟫_ℝ|) '' Set.Ici l) :=
        Real.sSup_nonneg (by rintro _ ⟨m, _, rfl⟩; exact abs_nonneg _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
      have hsup_le : sSup ((fun k ↦
          |⟪(s (nk k)).xi - (s (nk l)).xi, (s (nk k)).x - xhat⟫_ℝ|) '' Set.Ici l) ≤
          3 * (1 + η) * (ε / C) := by
        refine csSup_le ⟨|⟪(s (nk l)).xi - (s (nk l)).xi, (s (nk l)).x - xhat⟫_ℝ|,
          mem_image_of_mem _ (Set.mem_Ici.mpr le_rfl)⟩ ?_
        rintro _ ⟨k, hlk, rfl⟩
        have hkl_le : S (nk k) - S (nk l) ≤ ε / C := by
          have hnkl_ge : N ≤ nk l := hl.trans (hnk_mono.id_le l)
          have hnkk_ge : N ≤ nk k := hnkl_ge.trans (hnk_mono.monotone hlk)
          have hd := hN (nk k) hnkk_ge (nk l) hnkl_ge
          rw [Real.dist_eq] at hd
          exact (le_abs_self _).trans hd.le
        exact (hbound_kl l k hlk).trans (mul_le_mul_of_nonneg_left hkl_le (by positivity))
      have hlt_eps : 3 * (1 + η) * (ε / C) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ hC_pos]
        dsimp only [C]; nlinarith
      exact hsup_le.trans_lt hlt_eps

/-- Theorem 3.5: strong convergence of Algorithm 2
(`ahb0Seq`) under $0 < \mu_0 < 4\sigma(1 - \eta)$ and $0 < \beta < 1$. -/
theorem ahb0Seq_strong_convergence
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (_hβ_pos : 0 < p.β) (hβ_lt : p.β < 1)
    (hμ₀_pos : 0 < p.μ₀) (hμ₀_lt : p.μ₀ < 4 * σ * (1 - η))
    (hμ₁_pos : 0 < p.μ₁) :
    ∃ xStar ∈ Metric.closedBall x₀ (2 * ρ), F xStar = y ∧ R xStar ≠ ⊤ ∧
      Tendsto (fun n ↦ bregmanDistReal R (ahb0Seq p R σ F L η Lmax y ξ₀ n).xi xStar
        (ahb0Seq p R σ F L η Lmax y ξ₀ n).x) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (ahb0Seq p R σ F L η Lmax y ξ₀ n).x) atTop (𝓝 xStar) :=
  ahb0Seq_strong_convergence_of_lt_one hA hβ_lt hμ₀_pos hμ₀_lt hμ₁_pos

/-- Identification $x^* = x^\dagger$ in Theorem 3.5 when
$\mathrm{Ker}(L(x^\dagger)) \subseteq \mathrm{Ker}(L(x))$ for all $x \in B_{2\rho}(x_0)$. -/
theorem ahb0Seq_limit_eq_rMinimizer
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hμ₀_pos : 0 < p.μ₀) (hμ₀_lt : p.μ₀ < 4 * σ * (1 - η))
    (hμ₁_pos : 0 < p.μ₁)
    (hker_sub : ∀ x ∈ Metric.closedBall x₀ (2 * ρ),
      LinearMap.ker (L (rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax) : X →ₗ[ℝ] Y) ≤
        LinearMap.ker (L x : X →ₗ[ℝ] Y))
    {xStar : X} (hxStarB : xStar ∈ Metric.closedBall x₀ (2 * ρ))
    (hxStarF : F xStar = y) (hxStar_top : R xStar ≠ ⊤)
    (hbreg_zero : Tendsto (fun n ↦ bregmanDistReal R (ahb0Seq p R σ F L η Lmax y ξ₀ n).xi xStar
      (ahb0Seq p R σ F L η Lmax y ξ₀ n).x) atTop (𝓝 0)) :
    xStar = rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax := by
  set s := ahb0Seq p R σ F L η Lmax y ξ₀
  set xDag := rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax
  have hstep_orth : ∀ n : ℕ,
      (s (n + 1)).xi - (s n).xi ∈ (LinearMap.ker (L xDag : X →ₗ[ℝ] Y))ᗮ := by
    intro n
    induction n with
    | zero =>
      have h0 := ahb0Seq_xi_succ p R σ F L η Lmax y ξ₀ 0
      dsimp only at h0
      change (s 1).xi = (s 0).xi -
        ahb0Alpha p F L Lmax y (s 0).x • (L (s 0).x).adjoint (F (s 0).x - y) +
        ahbBeta p σ ((L (s 0).x).adjoint (F (s 0).x - y)) ((s 0).xi - (s 0).xiPrev)
          (ahb0Alpha p F L Lmax y (s 0).x) (s 0).gammaTilde • ((s 0).xi - (s 0).xiPrev) at h0
      have hm0 : (s 0).xi - (s 0).xiPrev = 0 := ahb0Seq_zero_m _ _ _ _ _ _ _ _ _
      rw [h0, hm0, smul_zero, add_zero, sub_sub_cancel_left]
      refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
      exact Submodule.orthogonal_le (hker_sub _
        (ahb0Seq_mem_closedBall_two_rho hA hμ₀_pos hμ₀_lt hμ₁_pos 0).1)
        (adjoint_mem_orthogonal_ker _ _)
    | succ n ihn =>
      have hsucc := ahb0Seq_xi_succ p R σ F L η Lmax y ξ₀ (n + 1)
      dsimp only at hsucc
      have hprev := ahb0Seq_xiPrev_succ p R σ F L η Lmax y ξ₀ n
      change (s (n + 2)).xi = (s (n + 1)).xi -
        ahb0Alpha p F L Lmax y (s (n + 1)).x • (L (s (n + 1)).x).adjoint (F (s (n + 1)).x - y) +
        ahbBeta p σ ((L (s (n + 1)).x).adjoint (F (s (n + 1)).x - y))
          ((s (n + 1)).xi - (s (n + 1)).xiPrev)
          (ahb0Alpha p F L Lmax y (s (n + 1)).x) (s (n + 1)).gammaTilde •
          ((s (n + 1)).xi - (s (n + 1)).xiPrev) at hsucc
      change (s (n + 1)).xiPrev = (s n).xi at hprev
      rw [hsucc, hprev, show (s (n + 1)).xi - _ • _ + _ • ((s (n + 1)).xi - (s n).xi) -
        (s (n + 1)).xi = -(ahb0Alpha p F L Lmax y (s (n + 1)).x •
          (L (s (n + 1)).x).adjoint (F (s (n + 1)).x - y)) +
        ahbBeta p σ ((L (s (n + 1)).x).adjoint (F (s (n + 1)).x - y))
          ((s (n + 1)).xi - (s n).xi) (ahb0Alpha p F L Lmax y (s (n + 1)).x)
          (s (n + 1)).gammaTilde • ((s (n + 1)).xi - (s n).xi) by abel]
      refine Submodule.add_mem _ (Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_))
        (Submodule.smul_mem _ _ ihn)
      exact Submodule.orthogonal_le (hker_sub _
        (ahb0Seq_mem_closedBall_two_rho hA hμ₀_pos hμ₀_lt hμ₁_pos (n + 1)).1)
        (adjoint_mem_orthogonal_ker _ _)
  refine prop34_eq_rMinimizer_of_sub_mem_orthogonal_ker hA (fun n ↦ ?_)
    hxStarB hxStarF hxStar_top hbreg_zero ?_ hstep_orth
  · refine ⟨(ahb0Seq_mem_closedBall_two_rho hA hμ₀_pos hμ₀_lt hμ₁_pos n).1, ?_, ?_⟩
    · rw [ahb0Seq_x_eq_conjGrad]; exact apply_conjGrad_ne_top hA.isRegPotential _
    · rw [ahb0Seq_x_eq_conjGrad]; exact mem_subdiff_conjGrad hA.isRegPotential _
  · simp [s]

end StrongConvergence

end Papers.arxiv_2404_03218
