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

public import Papers.arxiv_2404_03218.DiscrepancyTermination
public import Papers.arxiv_2404_03218.ExactConvergence
public import Papers.arxiv_2404_03218.InverseModels

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Data.Nat.Nth
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weak and Strong Convergence under the Discrepancy Principle (Noisy Data)

Formalization of the main convergence theorems of Jin–Huang (`arXiv:2404.03218`) for Algorithm 1
(`ahbSeq`) terminated by the discrepancy principle (`discrepancyStop`):
1. **Theorem 3.1**: subsequence weak convergence for any
   $\beta \in (0, \infty]$ and full-sequence weak convergence to $x^\dagger$ when
   $\mathcal{R}(x) = \frac{1}{2}\|x\|^2$ and
   $\mathrm{Ker}(L(x^\dagger)) \subseteq \mathrm{Ker}(L(x))$ on $B_{2\rho}(x_0)$.
2. **Lemma 3.6**: stability as $\delta_l \to 0^+$ connecting Algorithm 1
   (`ahbSeq`) to exact-data Algorithm 2 (`ahb0Seq`) for $0 \le n \le \hat{n} \le
   \liminf_{l \to \infty} n_{\delta_l}$ when $\beta < \infty$.
3. **Theorem 3.7**: strong convergence $D_{\mathcal{R}}^{\xi_{n_\delta}^\delta}
   (x^*, x_{n_\delta}^\delta) \to 0$ and $\|x_{n_\delta}^\delta - x^*\| \to 0$ as $\delta \to 0^+$
   when $0 \le \beta < 1$, with identification $x^* = x^\dagger$ under the kernel-inclusion
   condition.
4. End-to-end instantiations on Example 4.1 (`L²[0, 1]` Fredholm integral equation) and the
   strictly nonlinear $\ell^2(\mathbb{N})$ model.

## Main declarations

- Theorem 3.1: `ahbSeq_weak_subseq_convergence`,
  `ahbSeq_weak_convergence_quadratic`.
- Lemma 3.6: `eventually_le_iff_le_liminf_nat`,
  `ahbSeq_tendsto_ahb0Seq`, `ahbSeq_tendsto_ahb0Seq_of_le_liminf`.
- Theorem 3.7: `ahbSeq_strong_convergence`,
  `ahbSeq_strong_convergence_rMinimizer`.
- End-to-end model instantiations: `example1_weak_convergence_rMinimizer`,
  `nonlin_strong_convergence_rMinimizer`.

## Source correspondence

- `main_2024.tex` (`arXiv:2404.03218`):
  - Weak convergence theorem (`\label{AHB:thm1}`, L695–709): `ahbSeq_weak_subseq_convergence`,
    `ahbSeq_weak_convergence_quadratic`.
  - Stability lemma (`\label{AHB.lem6}`, L1035–1047): `ahbSeq_tendsto_ahb0Seq`,
    `ahbSeq_tendsto_ahb0Seq_of_le_liminf`.
  - Strong convergence theorem (`\label{AHB.thm4}`, L1155–1166): `ahbSeq_strong_convergence`,
    `ahbSeq_strong_convergence_rMinimizer`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators

namespace Papers.arxiv_2404_03218

/-! ### Weak convergence under the discrepancy principle (Theorem 3.1) -/

section WeakConvergence

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {R : X → EReal} {σ : ℝ} {F : X → Y} {D : Set X} {y : Y}
  {x₀ ξ₀ : X} {ρ : ℝ} {L : X → (X →L[ℝ] Y)} {η Lmax : ℝ}

omit [CompleteSpace X] in
private lemma mem_of_tendsto_toWeakSpace {C : Set X} (hc : IsClosed C) (hconv : Convex ℝ C)
    {u : ℕ → X} {x : X} (hu : ∀ l, u l ∈ C)
    (hlim : Tendsto (fun l ↦ toWeakSpace ℝ X (u l)) atTop (𝓝 (toWeakSpace ℝ X x))) :
    x ∈ C := by
  have hcl : IsClosed (toWeakSpace ℝ X '' C) := by
    rw [← closure_eq_iff_isClosed]
    exact (hconv.toWeakSpace_closure ℝ).symm.trans (congrArg (toWeakSpace ℝ X '' ·) hc.closure_eq)
  have hmem : toWeakSpace ℝ X x ∈ toWeakSpace ℝ X '' C :=
    hcl.mem_of_tendsto hlim (Eventually.of_forall fun l ↦ mem_image_of_mem _ (hu l))
  rcases hmem with ⟨x', hx', heq⟩
  rwa [← (toWeakSpace ℝ X).injective heq]

private lemma tendsto_clm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℕ → E →L[ℝ] F} {A₀ : E →L[ℝ] F} (hA : Tendsto A atTop (𝓝 A₀))
    {v : ℕ → E} {v₀ : E} (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun l ↦ A l (v l)) atTop (𝓝 (A₀ v₀)) := by
  have h1 : Tendsto (fun l ↦ ‖A l‖ * ‖v l - v₀‖) atTop (𝓝 (‖A₀‖ * 0)) :=
    hA.norm.mul (tendsto_iff_norm_sub_tendsto_zero.mp hv)
  have h2 : Tendsto (fun l ↦ ‖A l - A₀‖ * ‖v₀‖) atTop (𝓝 (0 * ‖v₀‖)) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hA).mul tendsto_const_nhds
  rw [mul_zero] at h1; rw [zero_mul] at h2
  have hsum := h1.add h2
  rw [add_zero] at hsum
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ norm_nonneg _) fun l ↦ ?_
  calc ‖A l (v l) - A₀ v₀‖
      = ‖A l (v l - v₀) + (A l - A₀) v₀‖ := by
          congr 1; simp [map_sub]
    _ ≤ ‖A l (v l - v₀)‖ + ‖(A l - A₀) v₀‖ := norm_add_le _ _
    _ ≤ ‖A l‖ * ‖v l - v₀‖ + ‖A l - A₀‖ * ‖v₀‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)

private lemma ahbSeq_stop_mem_closedBall_rMinimizer
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hτ : 1 < p.τ) (hμ₀ : 0 < p.μ₀) (hμ₁ : 0 < p.μ₁)
    (hc₀ : 0 < 1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ))
    {yδ : Y} {δ : ℝ} (hδ : 0 < δ) (hyδ : ‖yδ - y‖ ≤ δ) :
    let s := ahbSeq p R σ F L η Lmax yδ δ ξ₀
    let nδ := discrepancyStop p R σ F L η Lmax yδ δ ξ₀
    let xDag := rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax
    (s nδ).x ∈ Metric.closedBall xDag ρ ∧ (s nδ).x ∈ Metric.closedBall x₀ (2 * ρ) := by
  intro s nδ xDag
  have hR := hA.isRegPotential
  have hxDagB := rMinimizer_mem_closedBall_two_rho hA
  have hxDagF := rMinimizer_apply_eq hA
  have hxDag_top := rMinimizer_ne_top hA
  have hxDag_rho := rMinimizer_mem_closedBall_rho hA
  have hinit := ahbSeq_bregmanDistReal_le_init hA hτ hμ₀ hμ₁ hc₀ hδ.le hyδ nδ
    (fun _ hn ↦ lt_discrepancyStop hn) hxDagB hxDagF hxDag_top nδ le_rfl
  have hx_sub : (s nδ).xi ∈ subdiff R (s nδ).x := by
    rw [ahbSeq_x_eq_conjGrad]; exact mem_subdiff_conjGrad hR _
  have hsc := bregmanDistReal_ge_of_mem_subdiff hR hx_sub hxDag_top
  have hsq : ‖xDag - (s nδ).x‖ ^ 2 ≤ ρ ^ 2 :=
    le_of_mul_le_mul_left (hsc.trans (hinit.trans hxDag_rho.1)) hR.sigma_pos
  have hdist1 : ‖(s nδ).x - xDag‖ ≤ ρ := by
    rw [norm_sub_rev]; nlinarith [norm_nonneg (xDag - (s nδ).x), hA.rho_pos]
  have hball1 : (s nδ).x ∈ Metric.closedBall xDag ρ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hdist1
  refine ⟨hball1, ?_⟩
  have hdist2 : ‖xDag - x₀‖ ≤ ρ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hxDag_rho.2
  rw [Metric.mem_closedBall, dist_eq_norm]
  calc ‖(s nδ).x - x₀‖ = ‖((s nδ).x - xDag) + (xDag - x₀)‖ := by congr 1; abel
    _ ≤ ‖(s nδ).x - xDag‖ + ‖xDag - x₀‖ := norm_add_le _ _
    _ ≤ ρ + ρ := add_le_add hdist1 hdist2
    _ = 2 * ρ := by ring

private lemma ahbSeq_weak_cluster_props
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hτ : 1 < p.τ) (hμ₀ : 0 < p.μ₀) (hμ₁ : 0 < p.μ₁)
    (hc₀ : 0 < 1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ))
    {yδ : ℕ → Y} {δ : ℕ → ℝ}
    (hδ_pos : ∀ k, 0 < δ k) (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hyδ : ∀ k, ‖yδ k - y‖ ≤ δ k)
    {φ : ℕ → ℕ} (hφ_top : Tendsto φ atTop atTop) {xStar : X}
    (hweak : Tendsto (fun l ↦ toWeakSpace ℝ X
      ((ahbSeq p R σ F L η Lmax (yδ (φ l)) (δ (φ l)) ξ₀
        (discrepancyStop p R σ F L η Lmax (yδ (φ l)) (δ (φ l)) ξ₀)).x))
      atTop (𝓝 (toWeakSpace ℝ X xStar))) :
    xStar ∈ D ∧ F xStar = y ∧
      xStar ∈ Metric.closedBall (rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax) ρ ∧
      xStar ∈ Metric.closedBall x₀ (2 * ρ) := by
  let xk : ℕ → X := fun k ↦ (ahbSeq p R σ F L η Lmax (yδ k) (δ k) ξ₀
    (discrepancyStop p R σ F L η Lmax (yδ k) (δ k) ξ₀)).x
  have hxk_ball : ∀ k, xk k ∈ Metric.closedBall x₀ (2 * ρ) := fun k ↦
    (ahbSeq_stop_mem_closedBall_rMinimizer hA hτ hμ₀ hμ₁ hc₀ (hδ_pos k) (hyδ k)).2
  have hFx_lim : Tendsto (fun l ↦ F (xk (φ l))) atTop (𝓝 y) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdom : ∀ l, ‖F (xk (φ l)) - y‖ ≤ (p.τ + 1) * δ (φ l) := by
      intro l
      have hdp := (discrepancyStop_spec hA hτ hμ₀ hμ₁ hc₀ (hδ_pos (φ l)) (hyδ (φ l))).1
      have hy := hyδ (φ l)
      have heq : F (xk (φ l)) - y = (F (xk (φ l)) - yδ (φ l)) + (yδ (φ l) - y) := by abel
      calc ‖F (xk (φ l)) - y‖
          ≤ ‖F (xk (φ l)) - yδ (φ l)‖ + ‖yδ (φ l) - y‖ := by
              rw [heq]; exact norm_add_le _ _
        _ ≤ p.τ * δ (φ l) + δ (φ l) := add_le_add hdp hy
        _ = (p.τ + 1) * δ (φ l) := by ring
    have hrhs : Tendsto (fun l ↦ (p.τ + 1) * δ (φ l)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hδ_lim.comp hφ_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ norm_nonneg _) hdom
  obtain ⟨hxStarD, hxStarF⟩ := hA.weaklyClosedOn
    (fun l ↦ hA.closedBall_two_rho_subset (hxk_ball (φ l))) hweak hFx_lim
  set xDag := rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax
  have hxStar_ball1 : xStar ∈ Metric.closedBall xDag ρ :=
    mem_of_tendsto_toWeakSpace Metric.isClosed_closedBall (convex_closedBall xDag ρ)
      (fun l ↦ (ahbSeq_stop_mem_closedBall_rMinimizer hA hτ hμ₀ hμ₁ hc₀
        (hδ_pos (φ l)) (hyδ (φ l))).1) hweak
  have hxStar_ball2 : xStar ∈ Metric.closedBall x₀ (2 * ρ) :=
    mem_of_tendsto_toWeakSpace Metric.isClosed_closedBall (convex_closedBall x₀ (2 * ρ))
      (fun l ↦ hxk_ball (φ l)) hweak
  exact ⟨hxStarD, hxStarF, hxStar_ball1, hxStar_ball2⟩

/-- **Theorem 3.1** (`\label{AHB:thm1}`, first part): for any $\beta \in (0, \infty]$ and any
sequence of noisy data $\{y^{\delta_k}\}$ with $\|y^{\delta_k} - y\| \le \delta_k$ and
$0 < \delta_k \to 0$, there exists a subsequence along which $x_{n_{\delta_{k_l}}}^{\delta_{k_l}}
\rightharpoonup x^*$ for some solution $x^* \in B_{2\rho}(x_0)$ of $F(x) = y$. -/
theorem ahbSeq_weak_subseq_convergence
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hτ : 1 < p.τ) (hμ₀ : 0 < p.μ₀) (hμ₁ : 0 < p.μ₁)
    (hc₀ : 0 < 1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ))
    {yδ : ℕ → Y} {δ : ℕ → ℝ}
    (hδ_pos : ∀ k, 0 < δ k) (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hyδ : ∀ k, ‖yδ k - y‖ ≤ δ k) :
    ∃ (xStar : X) (φ : ℕ → ℕ), StrictMono φ ∧
      xStar ∈ D ∧ F xStar = y ∧ xStar ∈ Metric.closedBall x₀ (2 * ρ) ∧
      Tendsto (fun l ↦ toWeakSpace ℝ X
        ((ahbSeq p R σ F L η Lmax (yδ (φ l)) (δ (φ l)) ξ₀
          (discrepancyStop p R σ F L η Lmax (yδ (φ l)) (δ (φ l)) ξ₀)).x))
        atTop (𝓝 (toWeakSpace ℝ X xStar)) := by
  have hcomp : IsCompact (closure (toWeakSpace ℝ X '' Metric.closedBall x₀ (2 * ρ))) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := X))
      Metric.isBounded_closedBall
  obtain ⟨xStar, φ, hφ_mono, hweak⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun k ↦
      (ahbSeq_stop_mem_closedBall_rMinimizer hA hτ hμ₀ hμ₁ hc₀ (hδ_pos k) (hyδ k)).2
  obtain ⟨hxStarD, hxStarF, _, hxStar_ball2⟩ :=
    ahbSeq_weak_cluster_props hA hτ hμ₀ hμ₁ hc₀ hδ_pos hδ_lim hyδ hφ_mono.tendsto_atTop hweak
  exact ⟨xStar, φ, hφ_mono, hxStarD, hxStarF, hxStar_ball2, hweak⟩

private lemma conjGrad_half_norm_sq (ξ : X) :
    conjGrad (fun z : X ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) ξ = ξ := by
  have hR : IsRegPotential (fun z : X ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) (1 / 2) := by
    refine ⟨by norm_num, ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩,
      (continuous_coe_real_ereal.comp
        (continuous_const.mul (continuous_norm.pow 2))).lowerSemicontinuous, ?_⟩
    rw [VariationalAnalysis.isStronglyConvexWith_coe_iff, strongConvexOn_iff_convex]
    have heq : (fun z : X ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 - (2 * (1 / 2 : ℝ)) / 2 * ‖z‖ ^ 2) =
        fun _ ↦ (0 : ℝ) := by
      ext z; ring
    rw [heq]
    exact convexOn_const (0 : ℝ) convex_univ
  symm
  rw [eq_conjGrad_iff_mem_subdiff hR]
  rw [mem_subdiff_iff, TauCeti.mem_subdifferential_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun x' ↦ ?_⟩
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply]
  have hsq : 0 ≤ (1 / 2 : ℝ) * ‖x' - ξ‖ ^ 2 := by positivity
  have hexp : ‖x'‖ ^ 2 = ‖ξ‖ ^ 2 + 2 * ⟪x' - ξ, ξ⟫_ℝ + ‖x' - ξ‖ ^ 2 := by
    calc ‖x'‖ ^ 2 = ‖(x' - ξ) + ξ‖ ^ 2 := by congr 2; abel
      _ = ‖x' - ξ‖ ^ 2 + 2 * ⟪x' - ξ, ξ⟫_ℝ + ‖ξ‖ ^ 2 := norm_add_sq_real _ _
      _ = ‖ξ‖ ^ 2 + 2 * ⟪x' - ξ, ξ⟫_ℝ + ‖x' - ξ‖ ^ 2 := by ring
  linarith

private lemma ahbSeq_xi_sub_mem_orthogonal_ker
    (p : AHBParams) (yδ : Y) (δ : ℝ)
    (hker_sub : ∀ x ∈ Metric.closedBall x₀ (2 * ρ),
      LinearMap.ker (L (rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax) : X →ₗ[ℝ] Y) ≤
        LinearMap.ker (L x : X →ₗ[ℝ] Y))
    (n : ℕ)
    (hnB : ∀ m < n, (ahbSeq p R σ F L η Lmax yδ δ ξ₀ m).x ∈ Metric.closedBall x₀ (2 * ρ)) :
    (ahbSeq p R σ F L η Lmax yδ δ ξ₀ n).xi - ξ₀ ∈
      (LinearMap.ker (L (rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax) : X →ₗ[ℝ] Y))ᗮ := by
  set s := ahbSeq p R σ F L η Lmax yδ δ ξ₀
  set K := (LinearMap.ker (L (rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax) : X →ₗ[ℝ] Y))ᗮ
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      simp [s, ahbSeq_zero]
    | succ m =>
      have hm_lt : m < m + 1 := Nat.lt_succ_self m
      have ihm : (s m).xi - ξ₀ ∈ K :=
        ih m hm_lt fun j hj ↦ hnB j (Nat.lt_trans hj hm_lt)
      have hm_prev : (s m).xiPrev - ξ₀ ∈ K := by
        cases m with
        | zero => simp [s, ahbSeq_zero]
        | succ j =>
          have hprev : (s (j + 1)).xiPrev = (s j).xi := rfl
          rw [hprev]
          exact ih j (by omega) fun i hi ↦ hnB i (by omega)
      have hmom : (s m).xi - (s m).xiPrev ∈ K := by
        have heq : (s m).xi - (s m).xiPrev = ((s m).xi - ξ₀) - ((s m).xiPrev - ξ₀) := by abel
        rw [heq]; exact Submodule.sub_mem K ihm hm_prev
      have hgrad : (L (s m).x).adjoint (F (s m).x - yδ) ∈ K := by
        refine Submodule.orthogonal_le (hker_sub _ (hnB m hm_lt)) ?_
        rw [Submodule.mem_orthogonal']
        intro w hw
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw
        rw [ContinuousLinearMap.adjoint_inner_left, hw, inner_zero_right]
      have hsucc : (s (m + 1)).xi - ξ₀ =
          ((s m).xi - ξ₀) -
            ahbAlpha p F L Lmax yδ δ (s m).x • (L (s m).x).adjoint (F (s m).x - yδ) +
            ahbBeta p σ ((L (s m).x).adjoint (F (s m).x - yδ)) ((s m).xi - (s m).xiPrev)
              (ahbAlpha p F L Lmax yδ δ (s m).x) (s m).gammaTilde •
              ((s m).xi - (s m).xiPrev) := by
        simp only [s, ahbSeq_succ, ahbStep_def]; abel
      rw [hsucc]
      exact Submodule.add_mem K (Submodule.sub_mem K ihm (Submodule.smul_mem K _ hgrad))
        (Submodule.smul_mem K _ hmom)

/-- **Theorem 3.1** (`\label{AHB:thm1}`, second part): when $\mathcal{R}(x) = \frac{1}{2}\|x\|^2$,
$\xi_0 = x_0$, and $\mathrm{Ker}(L(x^\dagger)) \subseteq \mathrm{Ker}(L(x))$ for all
$x \in B_{2\rho}(x_0)$, the entire sequence $x_{n_{\delta_k}}^{\delta_k}$ converges weakly to
the unique $x_0$-minimum norm solution $x^\dagger$. -/
theorem ahbSeq_weak_convergence_quadratic
    (hA : InverseProblemAssumptions (fun z : X ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal))
      (1 / 2) F D y x₀ x₀ ρ L η Lmax)
    {p : AHBParams} (hτ : 1 < p.τ) (hμ₀ : 0 < p.μ₀) (hμ₁ : 0 < p.μ₁)
    (hc₀ : 0 < 1 - (1 + η) / p.τ - η - p.μ₀ / (4 * (1 / 2)))
    (hker_sub : ∀ x ∈ Metric.closedBall x₀ (2 * ρ),
      LinearMap.ker (L (rMinimizer (fun z : X ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal))
        (1 / 2) F D y x₀ x₀ ρ L η Lmax) : X →ₗ[ℝ] Y) ≤
        LinearMap.ker (L x : X →ₗ[ℝ] Y))
    {yδ : ℕ → Y} {δ : ℕ → ℝ}
    (hδ_pos : ∀ k, 0 < δ k) (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hyδ : ∀ k, ‖yδ k - y‖ ≤ δ k) :
    let R := fun z : X ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)
    let xDag := rMinimizer R (1 / 2) F D y x₀ x₀ ρ L η Lmax
    Tendsto (fun k ↦ toWeakSpace ℝ X
      ((ahbSeq p R (1 / 2) F L η Lmax (yδ k) (δ k) x₀
        (discrepancyStop p R (1 / 2) F L η Lmax (yδ k) (δ k) x₀)).x))
      atTop (𝓝 (toWeakSpace ℝ X xDag)) := by
  intro R xDag
  let xk : ℕ → X := fun k ↦ (ahbSeq p R (1 / 2) F L η Lmax (yδ k) (δ k) x₀
    (discrepancyStop p R (1 / 2) F L η Lmax (yδ k) (δ k) x₀)).x
  set K := (LinearMap.ker (L xDag : X →ₗ[ℝ] Y))ᗮ
  have hxk_orth : ∀ k, xk k - x₀ ∈ K := by
    intro k
    have hxi_eq : xk k = (ahbSeq p R (1 / 2) F L η Lmax (yδ k) (δ k) x₀
        (discrepancyStop p R (1 / 2) F L η Lmax (yδ k) (δ k) x₀)).xi := by
      dsimp only [xk]
      rw [ahbSeq_x_eq_conjGrad]
      exact conjGrad_half_norm_sq _
    rw [hxi_eq]
    have hball := ahbSeq_mem_closedBall_two_rho hA hτ hμ₀ hμ₁ hc₀ (hδ_pos k).le (hyδ k)
      (discrepancyStop p R (1 / 2) F L η Lmax (yδ k) (δ k) x₀)
      (fun _ hn ↦ lt_discrepancyStop hn)
    exact ahbSeq_xi_sub_mem_orthogonal_ker p (yδ k) (δ k) hker_sub _
      (fun m hm ↦ hball m hm.le)
  have hcomp : IsCompact (closure (toWeakSpace ℝ X '' Metric.closedBall x₀ (2 * ρ))) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := X))
      Metric.isBounded_closedBall
  refine tendsto_of_subseq_tendsto fun ψ hψ_top ↦ ?_
  obtain ⟨xStar, θ, hθ_mono, hweak⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun m ↦
      (ahbSeq_stop_mem_closedBall_rMinimizer hA hτ hμ₀ hμ₁ hc₀
        (hδ_pos (ψ m)) (hyδ (ψ m))).2
  have hφ_top : Tendsto (ψ ∘ θ) atTop atTop := hψ_top.comp hθ_mono.tendsto_atTop
  obtain ⟨_, hxStarF, _, hxStar_ball2⟩ :=
    ahbSeq_weak_cluster_props hA hτ hμ₀ hμ₁ hc₀ hδ_pos hδ_lim hyδ hφ_top hweak
  let C : Set X := {z : X | z - x₀ ∈ K}
  have hC_closed : IsClosed C :=
    (Submodule.isClosed_orthogonal (K := LinearMap.ker (L xDag : X →ₗ[ℝ] Y))).preimage
      (continuous_id.sub continuous_const)
  have hC_conv : Convex ℝ C := by
    intro u hu v hv a b ha hb hab
    change (a • u + b • v) - x₀ ∈ K
    have heq : (a • u + b • v) - x₀ = a • (u - x₀) + b • (v - x₀) := by
      calc (a • u + b • v) - x₀ = (a • u + b • v) - (a + b) • x₀ := by rw [hab, one_smul]
        _ = a • (u - x₀) + b • (v - x₀) := by module
    rw [heq]
    exact K.add_mem (K.smul_mem a hu) (K.smul_mem b hv)
  have hxStar_orth : xStar - x₀ ∈ K :=
    mem_of_tendsto_toWeakSpace hC_closed hC_conv (fun l ↦ hxk_orth ((ψ ∘ θ) l)) hweak
  have hxDag_orth : xDag - x₀ ∈ K := rMinimizer_sub_mem_orthogonal_ker_quadratic hA
  have hdiff_orth : xStar - xDag ∈ K := by
    have heq : xStar - xDag = (xStar - x₀) - (xDag - x₀) := by abel
    rw [heq]; exact K.sub_mem hxStar_orth hxDag_orth
  have hdiff_ker : xStar - xDag ∈ LinearMap.ker (L xDag : X →ₗ[ℝ] Y) := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have hlin := norm_linearization_le_of_tangentialConeOn hA.tangentialConeOn
      hxStar_ball2 (rMinimizer_mem_closedBall_two_rho hA)
    rw [hxStarF, rMinimizer_apply_eq hA, sub_self, norm_zero, mul_zero] at hlin
    exact norm_le_zero_iff.mp hlin
  have hmem_bot : xStar - xDag ∈
      LinearMap.ker (L xDag : X →ₗ[ℝ] Y) ⊓ K := ⟨hdiff_ker, hdiff_orth⟩
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem_bot
  refine ⟨θ, ?_⟩
  rwa [hmem_bot] at hweak

end WeakConvergence

/-! ### Stability connecting Algorithm 1 and Algorithm 2 (Lemma 3.6) -/

section Stability

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {R : X → EReal} {σ : ℝ} {F : X → Y} {D : Set X} {y : Y}
  {x₀ ξ₀ : X} {ρ : ℝ} {L : X → (X →L[ℝ] Y)} {η Lmax : ℝ}

/-- Helper relating `(nhat : ℕ∞) ≤ Filter.liminf (fun l ↦ (n l : ℕ∞)) atTop` to eventual
dominance `∀ᶠ l in atTop, nhat ≤ n l` for `ℕ`-valued sequences. -/
theorem eventually_le_iff_le_liminf_nat {u : ℕ → ℕ} {nhat : ℕ} :
    (∀ᶠ l in atTop, nhat ≤ u l) ↔ (nhat : ℕ∞) ≤ Filter.liminf (fun l ↦ (u l : ℕ∞)) atTop := by
  constructor
  · intro hev
    refine le_liminf_of_le (by isBoundedDefault) ?_
    exact hev.mono fun l hl ↦ Nat.cast_le.mpr hl
  · intro hle
    cases nhat with
    | zero => exact Eventually.of_forall fun _ ↦ Nat.zero_le _
    | succ m =>
      have hlt : (m : ℕ∞) < Filter.liminf (fun l ↦ (u l : ℕ∞)) atTop :=
        lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self m)) hle
      have hev := eventually_lt_of_lt_liminf hlt (by isBoundedDefault)
      exact hev.mono fun l hl ↦ Nat.succ_le_of_lt (Nat.cast_lt.mp hl)

omit [CompleteSpace X] in
private lemma ahbBeta_tendsto_of_ne_zero {p : AHBParams} (hβ : p.β ≠ ⊤) (σ : ℝ)
    {ag : ℕ → X} {ag₀ : X} (hag : Tendsto ag atTop (𝓝 ag₀))
    {m : ℕ → X} {m₀ : X} (hm : Tendsto m atTop (𝓝 m₀)) (hm₀ : m₀ ≠ 0)
    {gt : ℕ → ℝ} {gt₀ : ℝ} (hgt : Tendsto gt atTop (𝓝 gt₀))
    {g : ℕ → X} {α : ℕ → ℝ} (hag_eq : ∀ l, ag l = α l • g l)
    {g₀ : X} {α₀ : ℝ} (hag₀_eq : ag₀ = α₀ • g₀) :
    Tendsto (fun l ↦ ahbBeta p σ (g l) (m l) (α l) (gt l)) atTop
      (𝓝 (ahbBeta p σ g₀ m₀ α₀ gt₀)) := by
  have hm₀_norm : ‖m₀‖ ≠ 0 := norm_ne_zero_iff.mpr hm₀
  have hnorm_lim : Tendsto (fun l ↦ ‖m l‖) atTop (𝓝 ‖m₀‖) := hm.norm
  have hev_ne : ∀ᶠ l in atTop, ‖m l‖ ≠ 0 :=
    hnorm_lim.eventually (isOpen_ne.mem_nhds hm₀_norm)
  have hraw : Tendsto (fun l ↦ (⟪ag l, m l⟫_ℝ - 2 * σ * gt l) / ‖m l‖ ^ 2) atTop
      (𝓝 ((⟪ag₀, m₀⟫_ℝ - 2 * σ * gt₀) / ‖m₀‖ ^ 2)) :=
    ((hag.inner hm).sub (tendsto_const_nhds.mul hgt)).div
      (hnorm_lim.pow 2) (pow_ne_zero 2 hm₀_norm)
  have hclamp : Tendsto (fun l ↦ min (max 0 ((⟪ag l, m l⟫_ℝ - 2 * σ * gt l) / ‖m l‖ ^ 2))
      p.β.toReal) atTop
      (𝓝 (min (max 0 ((⟪ag₀, m₀⟫_ℝ - 2 * σ * gt₀) / ‖m₀‖ ^ 2)) p.β.toReal)) :=
    (tendsto_const_nhds.max hraw).min tendsto_const_nhds
  refine Tendsto.congr' ?_ (hclamp.trans_eq ?_)
  · refine hev_ne.mono fun l hl ↦ ?_
    simp only [ahbBeta_def, hl, ↓reduceIte, hβ, hag_eq l, real_inner_smul_left]
  · simp only [ahbBeta_def, hm₀_norm, ↓reduceIte, hβ, hag₀_eq, real_inner_smul_left]

private lemma ahbAlpha_smul_grad_tendsto
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hμ₀ : 0 < p.μ₀) (hμ₁ : 0 < p.μ₁)
    {yδ : ℕ → Y} {δ : ℕ → ℝ}
    (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hyδ : ∀ l, ‖yδ l - y‖ ≤ δ l)
    {u : ℕ → X} {u₀ : X}
    (hu_ball : ∀ᶠ l in atTop, u l ∈ Metric.closedBall x₀ (2 * ρ))
    (hu₀_ball : u₀ ∈ Metric.closedBall x₀ (2 * ρ))
    (hu_lim : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun l ↦ ahbAlpha p F L Lmax (yδ l) (δ l) (u l) •
        (L (u l)).adjoint (F (u l) - yδ l)) atTop
      (𝓝 (ahb0Alpha p F L Lmax y u₀ • (L u₀).adjoint (F u₀ - y))) := by
  have hF_cont : ContinuousOn F (Metric.closedBall x₀ (2 * ρ)) :=
    continuousOn_of_tangentialConeOn hA.tangentialConeOn
  have hL_cont : ContinuousOn L (Metric.closedBall x₀ (2 * ρ)) :=
    hA.tangentialConeOn.2.2.2.1
  have hL_bnd : ∀ x ∈ Metric.closedBall x₀ (2 * ρ), ‖L x‖ ≤ Lmax :=
    hA.tangentialConeOn.2.2.2.2.1
  have hyδ_lim : Tendsto yδ atTop (𝓝 y) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ_lim
      (fun _ ↦ norm_nonneg _) hyδ
  have hFu_lim : Tendsto (fun l ↦ F (u l)) atTop (𝓝 (F u₀)) :=
    (hF_cont.continuousWithinAt hu₀_ball).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim hu_ball)
  have hLu_lim : Tendsto (fun l ↦ L (u l)) atTop (𝓝 (L u₀)) :=
    (hL_cont.continuousWithinAt hu₀_ball).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim hu_ball)
  have hr_lim : Tendsto (fun l ↦ F (u l) - yδ l) atTop (𝓝 (F u₀ - y)) :=
    hFu_lim.sub hyδ_lim
  by_cases hr0 : F u₀ - y = 0
  · have hdom : ∀ᶠ l in atTop, ‖ahbAlpha p F L Lmax (yδ l) (δ l) (u l) •
        (L (u l)).adjoint (F (u l) - yδ l)‖ ≤
        max (p.μ₀ / Lmax ^ 2) p.μ₁ * (Lmax * ‖F (u l) - yδ l‖) := by
      refine hu_ball.mono fun l hl ↦ ?_
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (ahbAlpha_nonneg hμ₀.le hμ₁.le F L Lmax (yδ l) (δ l) (u l))]
      refine mul_le_mul (ahbAlpha_le_max hμ₀.le hμ₁.le F L Lmax (yδ l) (δ l) (u l)) ?_
        (norm_nonneg _) (le_max_of_le_left (by positivity))
      calc ‖(L (u l)).adjoint (F (u l) - yδ l)‖ ≤
            ‖(L (u l)).adjoint‖ * ‖F (u l) - yδ l‖ := (L (u l)).adjoint.le_opNorm _
        _ = ‖L (u l)‖ * ‖F (u l) - yδ l‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ Lmax * ‖F (u l) - yδ l‖ :=
            mul_le_mul_of_nonneg_right (hL_bnd (u l) hl) (norm_nonneg _)
    have hr_zero : Tendsto (fun l ↦ F (u l) - yδ l) atTop (𝓝 0) := by rwa [hr0] at hr_lim
    have hrhs : Tendsto (fun l ↦ max (p.μ₀ / Lmax ^ 2) p.μ₁ *
        (Lmax * ‖F (u l) - yδ l‖)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_const_nhds.mul hr_zero.norm)
    have hzero : ahb0Alpha p F L Lmax y u₀ • (L u₀).adjoint (F u₀ - y) = 0 := by simp [hr0]
    rw [hzero, tendsto_iff_norm_sub_tendsto_zero]
    simpa using tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hdom
  · have hr_pos : 0 < ‖F u₀ - y‖ := norm_pos_iff.mpr hr0
    have hadj_lim : Tendsto (fun l ↦ (L (u l)).adjoint) atTop (𝓝 (L u₀).adjoint) :=
      ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := X) (F := Y)).continuous.tendsto _).comp hLu_lim
    have hg_lim : Tendsto (fun l ↦ (L (u l)).adjoint (F (u l) - yδ l)) atTop
        (𝓝 ((L u₀).adjoint (F u₀ - y))) :=
      tendsto_clm_apply hadj_lim hr_lim
    have hg0_ne : (L u₀).adjoint (F u₀ - y) ≠ 0 := by
      intro hg0
      have hcoerc := inner_adjoint_residual_ge hA hu₀_ball
      change (1 - η) * ‖F u₀ - y‖ ^ 2 ≤ ⟪(L u₀).adjoint (F u₀ - y), u₀ - _⟫_ℝ at hcoerc
      rw [hg0, inner_zero_left] at hcoerc
      have hpos : 0 < (1 - η) * ‖F u₀ - y‖ ^ 2 :=
        mul_pos (sub_pos.mpr hA.tangentialConeOn.2.1) (sq_pos_of_pos hr_pos)
      linarith
    have hα_lim : Tendsto (fun l ↦ ahbAlpha p F L Lmax (yδ l) (δ l) (u l)) atTop
        (𝓝 (ahb0Alpha p F L Lmax y u₀)) := by
      cases hrule : p.rule
      · simp [ahbAlpha_def, ahb0Alpha_def, hrule]
      · have hdiff_lim : Tendsto (fun l ↦ ‖F (u l) - yδ l‖ - p.τ * δ l) atTop
            (𝓝 ‖F u₀ - y‖) := by
          simpa using hr_lim.norm.sub (tendsto_const_nhds.mul hδ_lim)
        have hev_gt : ∀ᶠ l in atTop, p.τ * δ l < ‖F (u l) - yδ l‖ :=
          (hdiff_lim.eventually (Ioi_mem_nhds hr_pos)).mono fun l hl ↦ sub_pos.mp hl
        have hquot : Tendsto (fun l ↦ min (p.μ₀ * ‖F (u l) - yδ l‖ ^ 2 /
            ‖(L (u l)).adjoint (F (u l) - yδ l)‖ ^ 2) p.μ₁) atTop
            (𝓝 (min (p.μ₀ * ‖F u₀ - y‖ ^ 2 /
              ‖(L u₀).adjoint (F u₀ - y)‖ ^ 2) p.μ₁)) :=
          (((tendsto_const_nhds.mul (hr_lim.norm.pow 2)).div (hg_lim.norm.pow 2)
            (pow_ne_zero 2 (norm_ne_zero_iff.mpr hg0_ne))).min tendsto_const_nhds)
        refine Tendsto.congr' ?_ (hquot.trans_eq ?_)
        · exact hev_gt.mono fun l hl ↦ by simp [ahbAlpha_def, hrule, hl]
        · simp [ahb0Alpha_def, hrule, hr_pos]
    exact hα_lim.smul hg_lim

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma mu0_lt_four_sigma_sub
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hτ : 1 < p.τ)
    (hc₀ : 0 < 1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ)) :
    p.μ₀ < 4 * σ * (1 - η) := by
  have hσ : 0 < σ := hA.isRegPotential.sigma_pos
  have hτ_pos : 0 < p.τ := by linarith
  have h1 : 0 ≤ (1 + η) / p.τ := div_nonneg (by linarith [hA.tangentialConeOn.1]) hτ_pos.le
  have hdiv : p.μ₀ / (4 * σ) < 1 - η := by linarith
  rw [div_lt_iff₀ (by positivity)] at hdiv
  linarith

/-- **Lemma 3.6** (`\label{AHB.lem6}`, stability per step `n`): when $\beta < \infty$ (`p.β ≠ ⊤`),
for any step `n` with $n \le n_{\delta_l}$ eventually as $l \to \infty$, we have
$\xi_n^{\delta_l} \to \xi_n$ and $x_n^{\delta_l} \to x_n$. -/
theorem ahbSeq_tendsto_ahb0Seq
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hβ : p.β ≠ ⊤) (hτ : 1 < p.τ) (hμ₀ : 0 < p.μ₀) (hμ₁ : 0 < p.μ₁)
    (hc₀ : 0 < 1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ))
    {yδ : ℕ → Y} {δ : ℕ → ℝ}
    (hδ_pos : ∀ l, 0 < δ l) (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hyδ : ∀ l, ‖yδ l - y‖ ≤ δ l)
    (n : ℕ)
    (hn_le : ∀ᶠ l in atTop, n ≤ discrepancyStop p R σ F L η Lmax (yδ l) (δ l) ξ₀) :
    let sl := fun l ↦ ahbSeq p R σ F L η Lmax (yδ l) (δ l) ξ₀
    let s0 := ahb0Seq p R σ F L η Lmax y ξ₀
    Tendsto (fun l ↦ (sl l n).xi) atTop (𝓝 (s0 n).xi) ∧
      Tendsto (fun l ↦ (sl l n).x) atTop (𝓝 (s0 n).x) := by
  intro sl s0
  have hR := hA.isRegPotential
  have hμ₀_lt : p.μ₀ < 4 * σ * (1 - η) := mu0_lt_four_sigma_sub hA hτ hc₀
  have hF_cont : ContinuousOn F (Metric.closedBall x₀ (2 * ρ)) :=
    continuousOn_of_tangentialConeOn hA.tangentialConeOn
  have hL_cont : ContinuousOn L (Metric.closedBall x₀ (2 * ρ)) :=
    hA.tangentialConeOn.2.2.2.1
  have hL_bnd : ∀ x ∈ Metric.closedBall x₀ (2 * ρ), ‖L x‖ ≤ Lmax :=
    hA.tangentialConeOn.2.2.2.2.1
  have hyδ_lim : Tendsto yδ atTop (𝓝 y) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ_lim
      (fun _ ↦ norm_nonneg _) hyδ
  have hsl_ball : ∀ m ≤ n, ∀ᶠ l in atTop, (sl l m).x ∈ Metric.closedBall x₀ (2 * ρ) := by
    intro m hm
    refine hn_le.mono fun l hl ↦ ?_
    have hb := ahbSeq_mem_closedBall_two_rho hA hτ hμ₀ hμ₁ hc₀ (hδ_pos l).le (hyδ l)
      (discrepancyStop p R σ F L η Lmax (yδ l) (δ l) ξ₀)
      (fun _ hj ↦ lt_discrepancyStop hj)
    exact hb m (hm.trans hl)
  have hs0_ball : ∀ m, (s0 m).x ∈ Metric.closedBall x₀ (2 * ρ) := fun m ↦
    (ahb0Seq_mem_closedBall_two_rho hA hμ₀ hμ₀_lt hμ₁ m).1
  suffices hmain : ∀ m ≤ n,
      Tendsto (fun l ↦ (sl l m).xi) atTop (𝓝 (s0 m).xi) ∧
      Tendsto (fun l ↦ (sl l m).x) atTop (𝓝 (s0 m).x) ∧
      ((∀ j < m, (s0 (j + 1)).xi ≠ (s0 j).xi) →
        Tendsto (fun l ↦ ahbAlpha p F L Lmax (yδ l) (δ l) (sl l m).x •
            (L (sl l m).x).adjoint (F (sl l m).x - yδ l)) atTop
          (𝓝 (ahb0Alpha p F L Lmax y (s0 m).x •
            (L (s0 m).x).adjoint (F (s0 m).x - y))) ∧
        Tendsto (fun l ↦ ahbBeta p σ
            ((L (sl l m).x).adjoint (F (sl l m).x - yδ l)) ((sl l m).xi - (sl l m).xiPrev)
            (ahbAlpha p F L Lmax (yδ l) (δ l) (sl l m).x) (sl l m).gammaTilde) atTop
          (𝓝 (ahbBeta p σ
            ((L (s0 m).x).adjoint (F (s0 m).x - y)) ((s0 m).xi - (s0 m).xiPrev)
            (ahb0Alpha p F L Lmax y (s0 m).x) (s0 m).gammaTilde)) ∧
        Tendsto (fun l ↦ (sl l m).gammaTilde) atTop (𝓝 (s0 m).gammaTilde)) by
    exact ⟨(hmain n le_rfl).1, (hmain n le_rfl).2.1⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    cases m with
    | zero =>
      have hx_lim0 : Tendsto (fun l ↦ (sl l 0).x) atTop (𝓝 (s0 0).x) := by
        simp [sl, s0, ahbSeq_zero, ahb0Seq_zero]
      refine ⟨by simp [sl, s0, ahbSeq_zero, ahb0Seq_zero], hx_lim0, fun _ ↦ ?_⟩
      refine ⟨ahbAlpha_smul_grad_tendsto hA hμ₀ hμ₁ hδ_lim hyδ (hsl_ball 0 hm) (hs0_ball 0) hx_lim0,
        by simp [sl, s0, ahbSeq_zero, ahb0Seq_zero, ahbBeta_def],
        by simp [sl, s0, ahbSeq_zero, ahb0Seq_zero]⟩
    | succ k =>
      have hk_le : k ≤ n := Nat.le_of_succ_le hm
      obtain ⟨ih_xi, ih_x, ih_rest⟩ := ih k (Nat.lt_succ_self k) hk_le
      by_cases hstall_k : ∀ j < k, (s0 (j + 1)).xi ≠ (s0 j).xi
      · obtain ⟨ih_αg, ih_β, ih_gt⟩ := ih_rest hstall_k
        have hxi_succ : Tendsto (fun l ↦ (sl l (k + 1)).xi) atTop (𝓝 (s0 (k + 1)).xi) := by
          simp only [sl, s0, ahbSeq_succ, ahb0Seq_succ, ahbStep_def, ahb0Step_def]
          have hm_lim : Tendsto (fun l ↦ (sl l k).xi - (sl l k).xiPrev) atTop
              (𝓝 ((s0 k).xi - (s0 k).xiPrev)) := by
            cases k with
            | zero => simp [sl, s0, ahbSeq_zero, ahb0Seq_zero]
            | succ j =>
              have hprev_l : ∀ l, (sl l (j + 1)).xiPrev = (sl l j).xi := fun _ ↦ rfl
              have hprev_0 : (s0 (j + 1)).xiPrev = (s0 j).xi := rfl
              simp_rw [hprev_l, hprev_0]
              exact ih_xi.sub (ih j (by omega) (by omega)).1
          exact (ih_xi.sub ih_αg).add (ih_β.smul hm_lim)
        have hx_succ : Tendsto (fun l ↦ (sl l (k + 1)).x) atTop (𝓝 (s0 (k + 1)).x) := by
          have hxl : ∀ l, (sl l (k + 1)).x = conjGrad R (sl l (k + 1)).xi := fun l ↦
            ahbSeq_x_eq_conjGrad _ _ _ _ _ _ _ _ _ _ _
          have hx0 : (s0 (k + 1)).x = conjGrad R (s0 (k + 1)).xi :=
            ahb0Seq_x_eq_conjGrad _ _ _ _ _ _ _ _ _ (k + 1)
          simp_rw [hxl, hx0]
          exact ((continuous_conjGrad hR).tendsto _).comp hxi_succ
        refine ⟨hxi_succ, hx_succ, fun hstall_succ ↦ ?_⟩
        have hFk_lim : Tendsto (fun l ↦ F (sl l k).x) atTop (𝓝 (F (s0 k).x)) :=
          (hF_cont.continuousWithinAt (hs0_ball k)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ih_x (hsl_ball k hk_le))
        have hrk_lim : Tendsto (fun l ↦ F (sl l k).x - yδ l) atTop (𝓝 (F (s0 k).x - y)) :=
          hFk_lim.sub hyδ_lim
        have hαk_r_sq : Tendsto (fun l ↦ ahbAlpha p F L Lmax (yδ l) (δ l) (sl l k).x *
            ‖F (sl l k).x - yδ l‖ ^ 2) atTop
            (𝓝 (ahb0Alpha p F L Lmax y (s0 k).x * ‖F (s0 k).x - y‖ ^ 2)) := by
          by_cases hrk0 : F (s0 k).x - y = 0
          · have hdom : ∀ l, ‖ahbAlpha p F L Lmax (yδ l) (δ l) (sl l k).x *
                ‖F (sl l k).x - yδ l‖ ^ 2‖ ≤
                max (p.μ₀ / Lmax ^ 2) p.μ₁ * ‖F (sl l k).x - yδ l‖ ^ 2 := by
              intro l
              rw [Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (ahbAlpha_nonneg hμ₀.le hμ₁.le F L Lmax (yδ l) (δ l) (sl l k).x),
                abs_of_nonneg (sq_nonneg _)]
              exact mul_le_mul_of_nonneg_right
                (ahbAlpha_le_max hμ₀.le hμ₁.le F L Lmax (yδ l) (δ l) (sl l k).x) (sq_nonneg _)
            have hr_zero : Tendsto (fun l ↦ F (sl l k).x - yδ l) atTop (𝓝 0) := by
              rwa [hrk0] at hrk_lim
            have hrhs : Tendsto (fun l ↦ max (p.μ₀ / Lmax ^ 2) p.μ₁ *
                ‖F (sl l k).x - yδ l‖ ^ 2) atTop (𝓝 0) := by
              simpa using tendsto_const_nhds.mul (hr_zero.norm.pow 2)
            simp only [hrk0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              mul_zero]
            rw [tendsto_iff_norm_sub_tendsto_zero]
            simpa using tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
              (fun _ ↦ norm_nonneg _) hdom
          · have hr_pos : 0 < ‖F (s0 k).x - y‖ := norm_pos_iff.mpr hrk0
            have hLk_lim : Tendsto (fun l ↦ L (sl l k).x) atTop (𝓝 (L (s0 k).x)) :=
              (hL_cont.continuousWithinAt (hs0_ball k)).tendsto.comp
                (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ih_x (hsl_ball k hk_le))
            have hadjk_lim : Tendsto (fun l ↦ (L (sl l k).x).adjoint) atTop
                (𝓝 (L (s0 k).x).adjoint) :=
              ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := X) (F := Y)).continuous.tendsto _).comp
                hLk_lim
            have hgk_lim : Tendsto (fun l ↦ (L (sl l k).x).adjoint (F (sl l k).x - yδ l)) atTop
                (𝓝 ((L (s0 k).x).adjoint (F (s0 k).x - y))) :=
              tendsto_clm_apply hadjk_lim hrk_lim
            have hgk0_ne : (L (s0 k).x).adjoint (F (s0 k).x - y) ≠ 0 := by
              intro hg0
              have hcoerc := inner_adjoint_residual_ge hA (hs0_ball k)
              change (1 - η) * ‖F (s0 k).x - y‖ ^ 2 ≤
                ⟪(L (s0 k).x).adjoint (F (s0 k).x - y), (s0 k).x - _⟫_ℝ at hcoerc
              rw [hg0, inner_zero_left] at hcoerc
              have hpos : 0 < (1 - η) * ‖F (s0 k).x - y‖ ^ 2 :=
                mul_pos (sub_pos.mpr hA.tangentialConeOn.2.1) (sq_pos_of_pos hr_pos)
              linarith
            have hα_lim : Tendsto (fun l ↦ ahbAlpha p F L Lmax (yδ l) (δ l) (sl l k).x) atTop
                (𝓝 (ahb0Alpha p F L Lmax y (s0 k).x)) := by
              cases hrule : p.rule
              · simp [ahbAlpha_def, ahb0Alpha_def, hrule]
              · have hdiff_lim : Tendsto (fun l ↦ ‖F (sl l k).x - yδ l‖ - p.τ * δ l) atTop
                    (𝓝 ‖F (s0 k).x - y‖) := by
                  simpa using hrk_lim.norm.sub (tendsto_const_nhds.mul hδ_lim)
                have hev_gt : ∀ᶠ l in atTop, p.τ * δ l < ‖F (sl l k).x - yδ l‖ :=
                  (hdiff_lim.eventually (Ioi_mem_nhds hr_pos)).mono fun l hl ↦ sub_pos.mp hl
                have hquot : Tendsto (fun l ↦ min (p.μ₀ * ‖F (sl l k).x - yδ l‖ ^ 2 /
                    ‖(L (sl l k).x).adjoint (F (sl l k).x - yδ l)‖ ^ 2) p.μ₁) atTop
                    (𝓝 (min (p.μ₀ * ‖F (s0 k).x - y‖ ^ 2 /
                      ‖(L (s0 k).x).adjoint (F (s0 k).x - y)‖ ^ 2) p.μ₁)) :=
                  (((tendsto_const_nhds.mul (hrk_lim.norm.pow 2)).div (hgk_lim.norm.pow 2)
                    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hgk0_ne))).min tendsto_const_nhds)
                refine Tendsto.congr' ?_ (hquot.trans_eq ?_)
                · exact hev_gt.mono fun l hl ↦ by simp [ahbAlpha_def, hrule, hl]
                · simp [ahb0Alpha_def, hrule, hr_pos]
            exact hα_lim.mul (hrk_lim.norm.pow 2)
        have hαk_δ_r : Tendsto (fun l ↦ (1 + η) * ahbAlpha p F L Lmax (yδ l) (δ l) (sl l k).x *
            δ l * ‖F (sl l k).x - yδ l‖) atTop (𝓝 0) := by
          have hdom : ∀ l, (1 + η) * ahbAlpha p F L Lmax (yδ l) (δ l) (sl l k).x *
              δ l * ‖F (sl l k).x - yδ l‖ ≤
              (1 + η) * max (p.μ₀ / Lmax ^ 2) p.μ₁ * (δ l * ‖F (sl l k).x - yδ l‖) := by
            intro l
            have h1η : 0 ≤ 1 + η := by linarith [hA.tangentialConeOn.1]
            have hα_le := ahbAlpha_le_max hμ₀.le hμ₁.le F L Lmax (yδ l) (δ l) (sl l k).x
            have hδr_nn : 0 ≤ δ l * ‖F (sl l k).x - yδ l‖ :=
              mul_nonneg (hδ_pos l).le (norm_nonneg _)
            calc (1 + η) * ahbAlpha p F L Lmax (yδ l) (δ l) (sl l k).x * δ l *
                  ‖F (sl l k).x - yδ l‖
                = ((1 + η) * ahbAlpha p F L Lmax (yδ l) (δ l) (sl l k).x) *
                    (δ l * ‖F (sl l k).x - yδ l‖) := by ring
              _ ≤ ((1 + η) * max (p.μ₀ / Lmax ^ 2) p.μ₁) * (δ l * ‖F (sl l k).x - yδ l‖) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_le h1η) hδr_nn
          have hlow : ∀ l, (0 : ℝ) ≤ (1 + η) * ahbAlpha p F L Lmax (yδ l) (δ l) (sl l k).x *
              δ l * ‖F (sl l k).x - yδ l‖ := by
            intro l
            have h1η : 0 ≤ 1 + η := by linarith [hA.tangentialConeOn.1]
            have hα_nn := ahbAlpha_nonneg hμ₀.le hμ₁.le F L Lmax (yδ l) (δ l) (sl l k).x
            have hδ_nn := (hδ_pos l).le
            have hr_nn : 0 ≤ ‖F (sl l k).x - yδ l‖ := norm_nonneg _
            positivity
          have hrhs : Tendsto (fun l ↦ (1 + η) * max (p.μ₀ / Lmax ^ 2) p.μ₁ *
              (δ l * ‖F (sl l k).x - yδ l‖)) atTop (𝓝 0) := by
            have hprod := hδ_lim.mul hrk_lim.norm
            rw [zero_mul] at hprod
            simpa using tendsto_const_nhds.mul hprod
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le
            (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0)) hrhs hlow hdom
        have hgt_succ : Tendsto (fun l ↦ (sl l (k + 1)).gammaTilde) atTop
            (𝓝 (s0 (k + 1)).gammaTilde) := by
          have h1 := ((hxi_succ.sub ih_xi).inner (hx_succ.sub ih_x)).sub
            ((tendsto_const_nhds (x := 1 - η)).mul hαk_r_sq)
          have h2 := (h1.add hαk_δ_r).add (ih_β.mul ih_gt)
          simpa only [sl, s0, ahbSeq_succ, ahb0Seq_succ, ahbStep_def, ahb0Step_def,
            mul_assoc, add_zero] using h2
        have hαg_succ := ahbAlpha_smul_grad_tendsto hA hμ₀ hμ₁ hδ_lim hyδ
          (hsl_ball (k + 1) hm) (hs0_ball (k + 1)) hx_succ
        have hβ_succ := ahbBeta_tendsto_of_ne_zero hβ σ hαg_succ (hxi_succ.sub ih_xi)
          (sub_ne_zero.mpr (hstall_succ k (Nat.lt_succ_self k))) hgt_succ
          (fun _ ↦ rfl) rfl
        exact ⟨hαg_succ, hβ_succ, hgt_succ⟩
      · push Not at hstall_k
        obtain ⟨j, hj_lt, hj_eq⟩ := hstall_k
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
        have hst_base := ahb0Seq_eq_of_xi_succ_eq hA hμ₀ hμ₀_lt hμ₁ hj_eq
        have hst_ge : ∀ m, j ≤ m → (s0 m).x = (s0 j).x ∧ (s0 m).xi = (s0 j).xi := by
          intro m hm_ge
          rcases eq_or_lt_of_le hm_ge with rfl | hlt
          · exact ⟨rfl, rfl⟩
          · exact hst_base.2 m hlt
        have hst_k' := hst_ge k' (by omega)
        have hst_k'1 := hst_ge (k' + 1) (by omega)
        have hFk1 : F (s0 (k' + 1)).x = y := by rw [hst_k'1.1]; exact hst_base.1
        have hxi_succ_eq : (s0 (k' + 1 + 1)).xi = (s0 (k' + 1)).xi :=
          (hst_ge (k' + 1 + 1) (by omega)).2.trans hst_k'1.2.symm
        have hm_lim : Tendsto (fun l ↦ (sl l (k' + 1)).xi - (sl l (k' + 1)).xiPrev)
            atTop (𝓝 0) := by
          have hprev_l : ∀ l, (sl l (k' + 1)).xiPrev = (sl l k').xi := fun _ ↦ rfl
          simp_rw [hprev_l]
          have hdiff0 : (s0 (k' + 1)).xi - (s0 k').xi = 0 := by
            rw [hst_k'1.2, hst_k'.2, sub_self]
          rw [← hdiff0]
          exact ih_xi.sub (ih k' (by omega) (by omega)).1
        have hαg_zero : Tendsto (fun l ↦ ahbAlpha p F L Lmax (yδ l) (δ l) (sl l (k' + 1)).x •
            (L (sl l (k' + 1)).x).adjoint (F (sl l (k' + 1)).x - yδ l)) atTop (𝓝 0) := by
          have hlim := ahbAlpha_smul_grad_tendsto hA hμ₀ hμ₁ hδ_lim hyδ
            (hsl_ball (k' + 1) hk_le) (hs0_ball (k' + 1)) ih_x
          simpa [hFk1] using hlim
        have hβm_zero : Tendsto (fun l ↦ ahbBeta p σ
            ((L (sl l (k' + 1)).x).adjoint (F (sl l (k' + 1)).x - yδ l))
            ((sl l (k' + 1)).xi - (sl l (k' + 1)).xiPrev)
            (ahbAlpha p F L Lmax (yδ l) (δ l) (sl l (k' + 1)).x) (sl l (k' + 1)).gammaTilde •
            ((sl l (k' + 1)).xi - (sl l (k' + 1)).xiPrev)) atTop (𝓝 0) := by
          have hdom : ∀ l, ‖ahbBeta p σ
              ((L (sl l (k' + 1)).x).adjoint (F (sl l (k' + 1)).x - yδ l))
              ((sl l (k' + 1)).xi - (sl l (k' + 1)).xiPrev)
              (ahbAlpha p F L Lmax (yδ l) (δ l) (sl l (k' + 1)).x) (sl l (k' + 1)).gammaTilde •
              ((sl l (k' + 1)).xi - (sl l (k' + 1)).xiPrev)‖ ≤
              p.β.toReal * ‖(sl l (k' + 1)).xi - (sl l (k' + 1)).xiPrev‖ := by
            intro l
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ahbBeta_nonneg _ _ _ _ _ _)]
            exact mul_le_mul_of_nonneg_right (ahbBeta_le_toReal hβ _ _ _ _ _) (norm_nonneg _)
          have hrhs : Tendsto (fun l ↦ p.β.toReal *
              ‖(sl l (k' + 1)).xi - (sl l (k' + 1)).xiPrev‖) atTop (𝓝 0) := by
            simpa using tendsto_const_nhds.mul hm_lim.norm
          rw [tendsto_iff_norm_sub_tendsto_zero]
          simpa using tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
            (fun _ ↦ norm_nonneg _) hdom
        have hxi_succ : Tendsto (fun l ↦ (sl l (k' + 1 + 1)).xi) atTop
            (𝓝 (s0 (k' + 1 + 1)).xi) := by
          rw [hxi_succ_eq]
          have hstep_l : ∀ l, (sl l (k' + 1 + 1)).xi =
              (sl l (k' + 1)).xi -
                ahbAlpha p F L Lmax (yδ l) (δ l) (sl l (k' + 1)).x •
                  (L (sl l (k' + 1)).x).adjoint (F (sl l (k' + 1)).x - yδ l) +
                ahbBeta p σ
                  ((L (sl l (k' + 1)).x).adjoint (F (sl l (k' + 1)).x - yδ l))
                  ((sl l (k' + 1)).xi - (sl l (k' + 1)).xiPrev)
                  (ahbAlpha p F L Lmax (yδ l) (δ l) (sl l (k' + 1)).x)
                  (sl l (k' + 1)).gammaTilde •
                  ((sl l (k' + 1)).xi - (sl l (k' + 1)).xiPrev) := fun _ ↦ rfl
          simp_rw [hstep_l]
          simpa using (ih_xi.sub hαg_zero).add hβm_zero
        have hx_succ : Tendsto (fun l ↦ (sl l (k' + 1 + 1)).x) atTop
            (𝓝 (s0 (k' + 1 + 1)).x) := by
          have hxl : ∀ l, (sl l (k' + 1 + 1)).x = conjGrad R (sl l (k' + 1 + 1)).xi := fun l ↦
            ahbSeq_x_eq_conjGrad _ _ _ _ _ _ _ _ _ _ _
          have hx0 : (s0 (k' + 1 + 1)).x = conjGrad R (s0 (k' + 1 + 1)).xi :=
            ahb0Seq_x_eq_conjGrad _ _ _ _ _ _ _ _ _ (k' + 1 + 1)
          simp_rw [hxl, hx0]
          exact ((continuous_conjGrad hR).tendsto _).comp hxi_succ
        exact ⟨hxi_succ, hx_succ, fun hstall_succ ↦ absurd hj_eq (hstall_succ j (by omega))⟩

/-- **Lemma 3.6** (`\label{AHB.lem6}`, liminf formulation): for any finite integer
$\hat{n} \le \liminf_{l \to \infty} n_{\delta_l}$ and every $0 \le n \le \hat{n}$,
$\xi_n^{\delta_l} \to \xi_n$ and $x_n^{\delta_l} \to x_n$ as $l \to \infty$. -/
theorem ahbSeq_tendsto_ahb0Seq_of_le_liminf
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hβ : p.β ≠ ⊤) (hτ : 1 < p.τ) (hμ₀ : 0 < p.μ₀) (hμ₁ : 0 < p.μ₁)
    (hc₀ : 0 < 1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ))
    {yδ : ℕ → Y} {δ : ℕ → ℝ}
    (hδ_pos : ∀ l, 0 < δ l) (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hyδ : ∀ l, ‖yδ l - y‖ ≤ δ l)
    (nhat : ℕ)
    (hnhat : (nhat : ℕ∞) ≤ Filter.liminf (fun l ↦
      (discrepancyStop p R σ F L η Lmax (yδ l) (δ l) ξ₀ : ℕ∞)) atTop) :
    let sl := fun l ↦ ahbSeq p R σ F L η Lmax (yδ l) (δ l) ξ₀
    let s0 := ahb0Seq p R σ F L η Lmax y ξ₀
    ∀ n ≤ nhat,
      Tendsto (fun l ↦ (sl l n).xi) atTop (𝓝 (s0 n).xi) ∧
      Tendsto (fun l ↦ (sl l n).x) atTop (𝓝 (s0 n).x) := by
  intro sl s0 n hn
  have hn_le : ∀ᶠ l in atTop, n ≤ discrepancyStop p R σ F L η Lmax (yδ l) (δ l) ξ₀ :=
    eventually_le_iff_le_liminf_nat.mpr (le_trans (Nat.cast_le.mpr hn) hnhat)
  exact ahbSeq_tendsto_ahb0Seq hA hβ hτ hμ₀ hμ₁ hc₀ hδ_pos hδ_lim hyδ n hn_le

end Stability

/-! ### Strong convergence under the discrepancy principle (Theorem 3.7) -/

section StrongConvergence

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {R : X → EReal} {σ : ℝ} {F : X → Y} {D : Set X} {y : Y}
  {x₀ ξ₀ : X} {ρ : ℝ} {L : X → (X →L[ℝ] Y)} {η Lmax : ℝ}

omit [CompleteSpace X] in
private lemma bregmanDistReal_eventually_lt_of_tendsto
    (hR : IsRegPotential R σ) {xStar : X} (hxStar_top : R xStar ≠ ⊤)
    {xi : ℕ → X} {xi₀ : X} (hxi : Tendsto xi atTop (𝓝 xi₀))
    {x : ℕ → X} {x_lim : X} (hx : Tendsto x atTop (𝓝 x_lim))
    (hx_top : ∀ k, R (x k) ≠ ⊤) (hx_lim_top : R x_lim ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      bregmanDistReal R (xi k) xStar (x k) < bregmanDistReal R xi₀ xStar x_lim + ε := by
  have hx_lim_bot : R x_lim ≠ ⊥ := hR.isProperPotential.ne_bot x_lim
  have hxStar_bot : R xStar ≠ ⊥ := hR.isProperPotential.ne_bot xStar
  have hlsc : ∀ᶠ k in atTop,
      (((R x_lim).toReal - ε / 2 : ℝ) : EReal) < R (x k) := by
    have hlt : (((R x_lim).toReal - ε / 2 : ℝ) : EReal) < R x_lim := by
      conv_rhs => rw [← EReal.coe_toReal hx_lim_top hx_lim_bot]
      rw [EReal.coe_lt_coe_iff]
      linarith
    have hopen : ∀ᶠ x' in 𝓝 x_lim, (((R x_lim).toReal - ε / 2 : ℝ) : EReal) < R x' :=
      hR.lowerSemicontinuous.lowerSemicontinuousAt x_lim _ hlt
    exact hx.eventually hopen
  have hinner_lim : Tendsto (fun k ↦ ⟪xi k, xStar - x k⟫_ℝ) atTop
      (𝓝 ⟪xi₀, xStar - x_lim⟫_ℝ) :=
    hxi.inner (tendsto_const_nhds.sub hx)
  have hinner_ev : ∀ᶠ k in atTop,
      ⟪xi₀, xStar - x_lim⟫_ℝ - ε / 2 < ⟪xi k, xStar - x k⟫_ℝ :=
    hinner_lim.eventually (Ioi_mem_nhds (by linarith))
  refine (hlsc.and hinner_ev).mono fun k ⟨hRk, hink⟩ ↦ ?_
  have hxk_top : R (x k) ≠ ⊤ := hx_top k
  have hxk_bot : R (x k) ≠ ⊥ := hR.isProperPotential.ne_bot (x k)
  have hRk_gt : (R x_lim).toReal - ε / 2 < (R (x k)).toReal := by
    conv_rhs at hRk => rw [← EReal.coe_toReal hxk_top hxk_bot]
    exact EReal.coe_lt_coe_iff.mp hRk
  rw [bregmanDistReal_eq_sub hxStar_top hxStar_bot hxk_top hxk_bot,
    bregmanDistReal_eq_sub hxStar_top hxStar_bot hx_lim_top hx_lim_bot]
  linarith

private lemma ahbSeq_bregmanDistReal_mono
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hτ : 1 < p.τ) (hμ₀ : 0 < p.μ₀) (hμ₁ : 0 < p.μ₁)
    (hc₀ : 0 < 1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ))
    {yδ : Y} {δ : ℝ} (hδ : 0 ≤ δ) (hyδ : ‖yδ - y‖ ≤ δ) (k : ℕ)
    (hk : ∀ n < k, p.τ * δ < ‖F (ahbSeq p R σ F L η Lmax yδ δ ξ₀ n).x - yδ‖)
    {xhat : X} (hxhatB : xhat ∈ Metric.closedBall x₀ (2 * ρ)) (hxhatF : F xhat = y)
    (hxhat_top : R xhat ≠ ⊤) {N m : ℕ} (hNm : N ≤ m) (hmk : m ≤ k) :
    let s := ahbSeq p R σ F L η Lmax yδ δ ξ₀
    bregmanDistReal R (s m).xi xhat (s m).x ≤ bregmanDistReal R (s N).xi xhat (s N).x := by
  intro s
  have hsucc := ahbSeq_bregmanDistReal_succ_le hA hτ hμ₀ hμ₁ hc₀ hδ hyδ k hk
    hxhatB hxhatF hxhat_top
  induction m with
  | zero =>
    have hN0 : N = 0 := Nat.eq_zero_of_le_zero hNm
    subst hN0
    exact le_rfl
  | succ j ih =>
    rcases Nat.of_le_succ hNm with hNj | rfl
    · have hstep := hsucc j (Nat.lt_of_succ_le hmk)
      have hterm_nn : 0 ≤ (1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ)) *
          ahbAlpha p F L Lmax yδ δ (s j).x * ‖F (s j).x - yδ‖ ^ 2 := by
        have hα_nn := ahbAlpha_nonneg hμ₀.le hμ₁.le F L Lmax yδ δ (s j).x
        positivity
      exact (hstep.trans (sub_le_self _ hterm_nn)).trans (ih hNj (Nat.le_of_succ_le hmk))
    · exact le_rfl

private lemma ahbSeq_strong_convergence_seq_of_lim
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hβ_lt : p.β < 1) (hτ : 1 < p.τ) (hμ₀ : 0 < p.μ₀) (hμ₁ : 0 < p.μ₁)
    (hc₀ : 0 < 1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ))
    {xStar : X} (hxStarB : xStar ∈ Metric.closedBall x₀ (2 * ρ))
    (hxStarF : F xStar = y) (hxStar_top : R xStar ≠ ⊤)
    (hbreg0 : Tendsto (fun n ↦ bregmanDistReal R (ahb0Seq p R σ F L η Lmax y ξ₀ n).xi xStar
      (ahb0Seq p R σ F L η Lmax y ξ₀ n).x) atTop (𝓝 0))
    (hx0 : Tendsto (fun n ↦ (ahb0Seq p R σ F L η Lmax y ξ₀ n).x) atTop (𝓝 xStar))
    {yδ : ℕ → Y} {δ : ℕ → ℝ}
    (hδ_pos : ∀ l, 0 < δ l) (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hyδ : ∀ l, ‖yδ l - y‖ ≤ δ l) :
    let sl := fun l ↦ ahbSeq p R σ F L η Lmax (yδ l) (δ l) ξ₀
    let nl := fun l ↦ discrepancyStop p R σ F L η Lmax (yδ l) (δ l) ξ₀
    Tendsto (fun l ↦ bregmanDistReal R (sl l (nl l)).xi xStar (sl l (nl l)).x) atTop (𝓝 0) ∧
      Tendsto (fun l ↦ (sl l (nl l)).x) atTop (𝓝 xStar) := by
  intro sl nl
  have hR := hA.isRegPotential
  have hβ : p.β ≠ ⊤ := hβ_lt.ne_top
  have hμ₀_lt : p.μ₀ < 4 * σ * (1 - η) := mu0_lt_four_sigma_sub hA hτ hc₀
  have hF_cont : ContinuousOn F (Metric.closedBall x₀ (2 * ρ)) :=
    continuousOn_of_tangentialConeOn hA.tangentialConeOn
  have hnonneg : ∀ l, 0 ≤ bregmanDistReal R (sl l (nl l)).xi xStar (sl l (nl l)).x := by
    intro l
    have hsub : (sl l (nl l)).xi ∈ subdiff R (sl l (nl l)).x := by
      rw [ahbSeq_x_eq_conjGrad]
      exact mem_subdiff_conjGrad hR _
    exact bregmanDistReal_nonneg_of_mem_subdiff hR hsub hxStar_top
  have hbreg_lim : Tendsto
      (fun l ↦ bregmanDistReal R (sl l (nl l)).xi xStar (sl l (nl l)).x) atTop (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun φ hφ_top ↦ ?_
    let u : ℕ → ℕ := fun m ↦ nl (φ m)
    by_cases hbdd : ∃ B : ℕ, ∀ᶠ m in atTop, u m ≤ B
    · obtain ⟨B, hB⟩ := hbdd
      rw [eventually_atTop] at hB
      obtain ⟨M₀, hM₀⟩ := hB
      let f : ℕ → Fin (B + 1) := fun k ↦
        ⟨u (k + M₀), Nat.lt_succ_of_le (hM₀ (k + M₀) (Nat.le_add_left M₀ k))⟩
      obtain ⟨cFin, hc_inf⟩ := Finite.exists_infinite_fiber f
      let c : ℕ := cFin.val
      let P : ℕ → Prop := fun k ↦ f k = cFin
      have hP_inf : (Set.ofPred P).Infinite := Set.infinite_coe_iff.mp hc_inf
      let θ₀ : ℕ → ℕ := Nat.nth P
      have hθ₀_mono : StrictMono θ₀ := Nat.nth_strictMono hP_inf
      have hθ₀_mem : ∀ k, u (θ₀ k + M₀) = c := fun k ↦
        congrArg Fin.val (Nat.nth_mem_of_infinite hP_inf k)
      let θ : ℕ → ℕ := fun k ↦ θ₀ k + M₀
      have hθ_mono : StrictMono θ := fun a b hab ↦ Nat.add_lt_add_right (hθ₀_mono hab) M₀
      let ψ : ℕ → ℕ := φ ∘ θ
      have hψ_top : Tendsto ψ atTop atTop := hφ_top.comp hθ_mono.tendsto_atTop
      have hnl_eq : ∀ k, nl (ψ k) = c := fun k ↦ hθ₀_mem k
      have hδψ_pos : ∀ k, 0 < δ (ψ k) := fun k ↦ hδ_pos (ψ k)
      have hδψ_lim : Tendsto (δ ∘ ψ) atTop (𝓝 0) := hδ_lim.comp hψ_top
      have hyδψ : ∀ k, ‖yδ (ψ k) - y‖ ≤ δ (ψ k) := fun k ↦ hyδ (ψ k)
      obtain ⟨hxi_c, hx_c⟩ := ahbSeq_tendsto_ahb0Seq hA hβ hτ hμ₀ hμ₁ hc₀
        hδψ_pos hδψ_lim hyδψ c (Eventually.of_forall fun k ↦ (hnl_eq k).ge)
      set s0 := ahb0Seq p R σ F L η Lmax y ξ₀
      have hsl_ball : ∀ k, (sl (ψ k) c).x ∈ Metric.closedBall x₀ (2 * ρ) := by
        intro k
        have hspec := discrepancyStop_spec hA hτ hμ₀ hμ₁ hc₀ (hδ_pos (ψ k)) (hyδ (ψ k))
        have hball := ahbSeq_mem_closedBall_two_rho hA hτ hμ₀ hμ₁ hc₀ (hδ_pos (ψ k)).le
          (hyδ (ψ k)) (nl (ψ k)) hspec.2 (nl (ψ k)) le_rfl
        simpa [hnl_eq k] using hball
      have hs0_ball : (s0 c).x ∈ Metric.closedBall x₀ (2 * ρ) :=
        (ahb0Seq_mem_closedBall_two_rho hA hμ₀ hμ₀_lt hμ₁ c).1
      have hFc : F (s0 c).x = y := by
        have hF_lim : Tendsto (fun k ↦ F (sl (ψ k) c).x) atTop (𝓝 (F (s0 c).x)) :=
          (hF_cont.continuousWithinAt hs0_ball).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_c
              (Eventually.of_forall hsl_ball))
        have hyδψ_lim : Tendsto (fun k ↦ yδ (ψ k)) atTop (𝓝 y) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδψ_lim
            (fun _ ↦ norm_nonneg _) hyδψ
        have hres_lim : Tendsto (fun k ↦ ‖F (sl (ψ k) c).x - yδ (ψ k)‖) atTop
            (𝓝 ‖F (s0 c).x - y‖) :=
          (hF_lim.sub hyδψ_lim).norm
        have hres_le : ∀ k, ‖F (sl (ψ k) c).x - yδ (ψ k)‖ ≤ p.τ * δ (ψ k) := by
          intro k
          have hspec := (discrepancyStop_spec hA hτ hμ₀ hμ₁ hc₀ (hδ_pos (ψ k)) (hyδ (ψ k))).1
          simpa [sl, nl, hnl_eq k] using hspec
        have hτδ_lim : Tendsto (fun k ↦ p.τ * δ (ψ k)) atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul hδψ_lim
        have hnorm_le : ‖F (s0 c).x - y‖ ≤ 0 :=
          le_of_tendsto_of_tendsto' hres_lim hτδ_lim hres_le
        exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm_le)
      have hs0_eq : ∀ m ≥ c, (s0 m).x = (s0 c).x := by
        intro m hm
        rcases eq_or_lt_of_le hm with rfl | hlt
        · rfl
        · exact ahb0Seq_eq_of_apply_eq hA hμ₀ hμ₀_lt hμ₁ hFc hlt
      have hs0c_eq : (s0 c).x = xStar := by
        have hconst : Tendsto (fun m ↦ (s0 (m + c)).x) atTop (𝓝 (s0 c).x) := by
          have heq : (fun m ↦ (s0 (m + c)).x) = fun _ ↦ (s0 c).x := by
            ext m
            exact hs0_eq (m + c) (Nat.le_add_left c m)
          rw [heq]
          exact tendsto_const_nhds
        exact tendsto_nhds_unique hconst (hx0.comp (tendsto_add_atTop_nat c))
      refine ⟨θ, ?_⟩
      change Tendsto (fun k ↦ bregmanDistReal R (sl (ψ k) (nl (ψ k))).xi xStar
        (sl (ψ k) (nl (ψ k))).x) atTop (𝓝 0)
      have heq_sub : (fun k ↦ bregmanDistReal R (sl (ψ k) (nl (ψ k))).xi xStar
          (sl (ψ k) (nl (ψ k))).x) =
          fun k ↦ bregmanDistReal R (sl (ψ k) c).xi xStar (sl (ψ k) c).x := by
        ext k
        rw [hnl_eq k]
      rw [heq_sub, Metric.tendsto_atTop]
      intro ε hε
      have hev := bregmanDistReal_eventually_lt_of_tendsto hR hxStar_top hxi_c
        (hs0c_eq ▸ hx_c)
        (fun k ↦ by rw [ahbSeq_x_eq_conjGrad]; exact apply_conjGrad_ne_top hR _)
        hxStar_top hε
      rw [bregmanDistReal_self hxStar_top (hR.isProperPotential.ne_bot xStar),
        zero_add, eventually_atTop] at hev
      obtain ⟨K, hK⟩ := hev
      refine ⟨K, fun k hk ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by simpa [hnl_eq k] using hnonneg (ψ k))]
      exact hK k hk
    · push Not at hbdd
      have hunb : ∀ B N : ℕ, ∃ m ≥ N, B < u m := by
        intro B N
        have hfreq := hbdd B
        rw [Filter.frequently_atTop] at hfreq
        exact hfreq N
      let θ : ℕ → ℕ := Nat.rec
        (Classical.choose (hunb 0 0))
        (fun k prev ↦ Classical.choose (hunb (k + 1) (prev + 1)))
      have hθ_mono : StrictMono θ := by
        refine strictMono_nat_of_lt_succ fun k ↦ ?_
        exact Nat.lt_of_succ_le (Classical.choose_spec (hunb (k + 1) (θ k + 1))).1
      have hθ_ge : ∀ k, k ≤ u (θ k) := by
        intro k
        cases k with
        | zero => exact Nat.zero_le _
        | succ k => exact (Classical.choose_spec (hunb (k + 1) (θ k + 1))).2.le
      let ψ : ℕ → ℕ := φ ∘ θ
      have hψ_top : Tendsto ψ atTop atTop := hφ_top.comp hθ_mono.tendsto_atTop
      have hnl_ge : ∀ k, k ≤ nl (ψ k) := fun k ↦ hθ_ge k
      have hδψ_pos : ∀ k, 0 < δ (ψ k) := fun k ↦ hδ_pos (ψ k)
      have hδψ_lim : Tendsto (δ ∘ ψ) atTop (𝓝 0) := hδ_lim.comp hψ_top
      have hyδψ : ∀ k, ‖yδ (ψ k) - y‖ ≤ δ (ψ k) := fun k ↦ hyδ (ψ k)
      set s0 := ahb0Seq p R σ F L η Lmax y ξ₀
      refine ⟨θ, ?_⟩
      change Tendsto (fun k ↦ bregmanDistReal R (sl (ψ k) (nl (ψ k))).xi xStar
        (sl (ψ k) (nl (ψ k))).x) atTop (𝓝 0)
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hbreg0_ev := (Metric.tendsto_atTop.mp hbreg0) (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := hbreg0_ev
      have hDN_lt : bregmanDistReal R (s0 N).xi xStar (s0 N).x < ε / 2 := by
        have hd := hN N le_rfl
        have h0_nn : 0 ≤ bregmanDistReal R (s0 N).xi xStar (s0 N).x := by
          have hsub : (s0 N).xi ∈ subdiff R (s0 N).x := by
            rw [ahb0Seq_x_eq_conjGrad]; exact mem_subdiff_conjGrad hR _
          exact bregmanDistReal_nonneg_of_mem_subdiff hR hsub hxStar_top
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg h0_nn] at hd
      obtain ⟨hxi_N, hx_N⟩ := ahbSeq_tendsto_ahb0Seq hA hβ hτ hμ₀ hμ₁ hc₀
        hδψ_pos hδψ_lim hyδψ N
        (eventually_atTop.mpr ⟨N, fun k hk ↦ hk.trans (hnl_ge k)⟩)
      have hs0N_top : R (s0 N).x ≠ ⊤ := by
        rw [ahb0Seq_x_eq_conjGrad]; exact apply_conjGrad_ne_top hR _
      have hev_N := bregmanDistReal_eventually_lt_of_tendsto hR hxStar_top hxi_N hx_N
        (fun k ↦ by rw [ahbSeq_x_eq_conjGrad]; exact apply_conjGrad_ne_top hR _)
        hs0N_top (half_pos hε)
      rw [eventually_atTop] at hev_N
      obtain ⟨K₁, hK₁⟩ := hev_N
      refine ⟨max N K₁, fun k hk ↦ ?_⟩
      have hNk : N ≤ k := (le_max_left N K₁).trans hk
      have hK₁k : K₁ ≤ k := (le_max_right N K₁).trans hk
      have hspec := discrepancyStop_spec hA hτ hμ₀ hμ₁ hc₀ (hδ_pos (ψ k)) (hyδ (ψ k))
      have hmono := ahbSeq_bregmanDistReal_mono hA hτ hμ₀ hμ₁ hc₀ (hδ_pos (ψ k)).le
        (hyδ (ψ k)) (nl (ψ k)) hspec.2 hxStarB hxStarF hxStar_top
        (hNk.trans (hnl_ge k)) le_rfl
      have hlt_eps : bregmanDistReal R (sl (ψ k) (nl (ψ k))).xi xStar
          (sl (ψ k) (nl (ψ k))).x < ε := by
        have h1 := hK₁ k hK₁k
        linarith
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg (ψ k))]
      exact hlt_eps
  refine ⟨hbreg_lim, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdom : ∀ l, ‖(sl l (nl l)).x - xStar‖ ^ 2 ≤
      (1 / σ) * bregmanDistReal R (sl l (nl l)).xi xStar (sl l (nl l)).x := by
    intro l
    have hsub : (sl l (nl l)).xi ∈ subdiff R (sl l (nl l)).x := by
      rw [ahbSeq_x_eq_conjGrad]; exact mem_subdiff_conjGrad hR _
    have hsc := bregmanDistReal_ge_of_mem_subdiff hR hsub hxStar_top
    rw [norm_sub_rev]
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hR.sigma_pos]
    linarith
  have hsq_lim : Tendsto (fun l ↦ ‖(sl l (nl l)).x - xStar‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.mul hbreg_lim) (fun _ ↦ sq_nonneg _) hdom
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_lim.sqrt

/-- **Theorem 3.7** (`\label{AHB.thm4}`, L1155–1166): when $0 \le \beta < 1$ and
$0 < \mu_0 < 4\sigma(1 - \eta - (1 + \eta)/\tau)$, there exists a solution
$x^* \in B_{2\rho}(x_0) \cap \mathrm{dom}(\mathcal{R})$ of $F(x) = y$ such that
$D_{\mathcal{R}}^{\xi_{n_\delta}^\delta}(x^*, x_{n_\delta}^\delta) \to 0$ and
$\|x_{n_\delta}^\delta - x^*\| \to 0$ as $\delta \to 0^+$. -/
theorem ahbSeq_strong_convergence
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hβ_lt : p.β < 1) (hτ : 1 < p.τ) (hμ₀ : 0 < p.μ₀) (hμ₁ : 0 < p.μ₁)
    (hc₀ : 0 < 1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ)) :
    ∃ xStar ∈ Metric.closedBall x₀ (2 * ρ), F xStar = y ∧ R xStar ≠ ⊤ ∧
      ∀ ε > 0, ∃ δ₀ > 0, ∀ {yδ : Y} {δ : ℝ}, 0 < δ → δ < δ₀ → ‖yδ - y‖ ≤ δ →
        let s := ahbSeq p R σ F L η Lmax yδ δ ξ₀
        let nδ := discrepancyStop p R σ F L η Lmax yδ δ ξ₀
        bregmanDistReal R (s nδ).xi xStar (s nδ).x < ε ∧ ‖(s nδ).x - xStar‖ < ε := by
  have hR := hA.isRegPotential
  have hμ₀_lt : p.μ₀ < 4 * σ * (1 - η) := mu0_lt_four_sigma_sub hA hτ hc₀
  obtain ⟨xStar, hxStarB, hxStarF, hxStar_top, hbreg0, hx0⟩ :=
    ahb0Seq_strong_convergence_of_lt_one hA hβ_lt hμ₀ hμ₀_lt hμ₁
  refine ⟨xStar, hxStarB, hxStarF, hxStar_top, fun ε hε ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  have hseq : ∀ l : ℕ, ∃ (yδ : Y) (δ : ℝ),
      0 < δ ∧ δ < 1 / ((l : ℝ) + 1) ∧ ‖yδ - y‖ ≤ δ ∧
      ¬ (bregmanDistReal R
          (ahbSeq p R σ F L η Lmax yδ δ ξ₀
            (discrepancyStop p R σ F L η Lmax yδ δ ξ₀)).xi xStar
          (ahbSeq p R σ F L η Lmax yδ δ ξ₀
            (discrepancyStop p R σ F L η Lmax yδ δ ξ₀)).x < ε ∧
        ‖(ahbSeq p R σ F L η Lmax yδ δ ξ₀
            (discrepancyStop p R σ F L η Lmax yδ δ ξ₀)).x - xStar‖ < ε) :=
    fun l ↦ hnot (1 / ((l : ℝ) + 1)) (by positivity)
  choose yδ δ hδ_pos hδ_lt hyδ hbad using hseq
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun l ↦ (hδ_pos l).le) (fun l ↦ (hδ_lt l).le)
  obtain ⟨hbreg_lim, hx_lim⟩ := ahbSeq_strong_convergence_seq_of_lim hA hβ_lt hτ hμ₀ hμ₁ hc₀
    hxStarB hxStarF hxStar_top hbreg0 hx0 hδ_pos hδ_lim hyδ
  have hev1 : ∀ᶠ l in atTop,
      bregmanDistReal R
        (ahbSeq p R σ F L η Lmax (yδ l) (δ l) ξ₀
          (discrepancyStop p R σ F L η Lmax (yδ l) (δ l) ξ₀)).xi xStar
        (ahbSeq p R σ F L η Lmax (yδ l) (δ l) ξ₀
          (discrepancyStop p R σ F L η Lmax (yδ l) (δ l) ξ₀)).x < ε :=
    hbreg_lim.eventually (Iio_mem_nhds hε)
  have hev2 : ∀ᶠ l in atTop,
      ‖(ahbSeq p R σ F L η Lmax (yδ l) (δ l) ξ₀
          (discrepancyStop p R σ F L η Lmax (yδ l) (δ l) ξ₀)).x - xStar‖ < ε :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hx_lim).eventually (Iio_mem_nhds hε)
  obtain ⟨l, hl1, hl2⟩ := (hev1.and hev2).exists
  exact hbad l ⟨hl1, hl2⟩

/-- Identification $x^* = x^\dagger$ in Theorem 3.7 (`\label{AHB.thm4}`, L1164–1166) when
$\mathrm{Ker}(L(x^\dagger)) \subseteq \mathrm{Ker}(L(x))$ for all $x \in B_{2\rho}(x_0)$. -/
theorem ahbSeq_strong_convergence_rMinimizer
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hβ_lt : p.β < 1) (hτ : 1 < p.τ) (hμ₀ : 0 < p.μ₀) (hμ₁ : 0 < p.μ₁)
    (hc₀ : 0 < 1 - (1 + η) / p.τ - η - p.μ₀ / (4 * σ))
    (hker_sub : ∀ x ∈ Metric.closedBall x₀ (2 * ρ),
      LinearMap.ker (L (rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax) : X →ₗ[ℝ] Y) ≤
        LinearMap.ker (L x : X →ₗ[ℝ] Y)) :
    let xDag := rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax
    ∀ ε > 0, ∃ δ₀ > 0, ∀ {yδ : Y} {δ : ℝ}, 0 < δ → δ < δ₀ → ‖yδ - y‖ ≤ δ →
      let s := ahbSeq p R σ F L η Lmax yδ δ ξ₀
      let nδ := discrepancyStop p R σ F L η Lmax yδ δ ξ₀
      bregmanDistReal R (s nδ).xi xDag (s nδ).x < ε ∧ ‖(s nδ).x - xDag‖ < ε := by
  intro xDag
  have hR := hA.isRegPotential
  have hμ₀_lt : p.μ₀ < 4 * σ * (1 - η) := mu0_lt_four_sigma_sub hA hτ hc₀
  obtain ⟨xStar, hxStarB, hxStarF, hxStar_top, hbreg0, hx0⟩ :=
    ahb0Seq_strong_convergence_of_lt_one hA hβ_lt hμ₀ hμ₀_lt hμ₁
  have hxStar_eq : xStar = xDag :=
    ahb0Seq_limit_eq_rMinimizer hA hμ₀ hμ₀_lt hμ₁ hker_sub hxStarB hxStarF hxStar_top hbreg0
  have hseq_all : ∀ {yδ : ℕ → Y} {δ : ℕ → ℝ},
      (∀ l, 0 < δ l) → Tendsto δ atTop (𝓝 0) → (∀ l, ‖yδ l - y‖ ≤ δ l) →
      Tendsto (fun l ↦ bregmanDistReal R
        (ahbSeq p R σ F L η Lmax (yδ l) (δ l) ξ₀
          (discrepancyStop p R σ F L η Lmax (yδ l) (δ l) ξ₀)).xi xDag
        (ahbSeq p R σ F L η Lmax (yδ l) (δ l) ξ₀
          (discrepancyStop p R σ F L η Lmax (yδ l) (δ l) ξ₀)).x) atTop (𝓝 0) ∧
      Tendsto (fun l ↦ (ahbSeq p R σ F L η Lmax (yδ l) (δ l) ξ₀
        (discrepancyStop p R σ F L η Lmax (yδ l) (δ l) ξ₀)).x) atTop (𝓝 xDag) := by
    intro yδ δ hδ_pos hδ_lim hyδ
    have hbreg0' : Tendsto (fun n ↦ bregmanDistReal R (ahb0Seq p R σ F L η Lmax y ξ₀ n).xi xDag
        (ahb0Seq p R σ F L η Lmax y ξ₀ n).x) atTop (𝓝 0) := hxStar_eq ▸ hbreg0
    have hx0' : Tendsto (fun n ↦ (ahb0Seq p R σ F L η Lmax y ξ₀ n).x) atTop (𝓝 xDag) :=
      hxStar_eq ▸ hx0
    exact ahbSeq_strong_convergence_seq_of_lim hA hβ_lt hτ hμ₀ hμ₁ hc₀
      (rMinimizer_mem_closedBall_two_rho hA) (rMinimizer_apply_eq hA) (rMinimizer_ne_top hA)
      hbreg0' hx0' hδ_pos hδ_lim hyδ
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hseq : ∀ l : ℕ, ∃ (yδ : Y) (δ : ℝ),
      0 < δ ∧ δ < 1 / ((l : ℝ) + 1) ∧ ‖yδ - y‖ ≤ δ ∧
      ¬ (bregmanDistReal R
          (ahbSeq p R σ F L η Lmax yδ δ ξ₀
            (discrepancyStop p R σ F L η Lmax yδ δ ξ₀)).xi xDag
          (ahbSeq p R σ F L η Lmax yδ δ ξ₀
            (discrepancyStop p R σ F L η Lmax yδ δ ξ₀)).x < ε ∧
        ‖(ahbSeq p R σ F L η Lmax yδ δ ξ₀
            (discrepancyStop p R σ F L η Lmax yδ δ ξ₀)).x - xDag‖ < ε) :=
    fun l ↦ hnot (1 / ((l : ℝ) + 1)) (by positivity)
  choose yδ δ hδ_pos hδ_lt hyδ hbad using hseq
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun l ↦ (hδ_pos l).le) (fun l ↦ (hδ_lt l).le)
  obtain ⟨hbreg_lim, hx_lim⟩ := hseq_all hδ_pos hδ_lim hyδ
  have hev1 : ∀ᶠ l in atTop,
      bregmanDistReal R
        (ahbSeq p R σ F L η Lmax (yδ l) (δ l) ξ₀
          (discrepancyStop p R σ F L η Lmax (yδ l) (δ l) ξ₀)).xi xDag
        (ahbSeq p R σ F L η Lmax (yδ l) (δ l) ξ₀
          (discrepancyStop p R σ F L η Lmax (yδ l) (δ l) ξ₀)).x < ε :=
    hbreg_lim.eventually (Iio_mem_nhds hε)
  have hev2 : ∀ᶠ l in atTop,
      ‖(ahbSeq p R σ F L η Lmax (yδ l) (δ l) ξ₀
          (discrepancyStop p R σ F L η Lmax (yδ l) (δ l) ξ₀)).x - xDag‖ < ε :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hx_lim).eventually (Iio_mem_nhds hε)
  obtain ⟨l, hl1, hl2⟩ := (hev1.and hev2).exists
  exact hbad l ⟨hl1, hl2⟩

end StrongConvergence

/-! ### End-to-end convergence instantiations on Section 4 models -/

section ModelInstantiations

/-- End-to-end weak convergence of Algorithm 1 (`ahbSeq`) with discrepancy stopping to
$x^\dagger$ on Example 4.1 (`example1Op` on $L^2[0, 1]$)
for any $\beta \in (0, \infty]$ and parameters $\tau = 1.01$, $\mu_0 = 0.99(2 - 2/\tau)$,
$\mu_1 = 1$. -/
theorem example1_weak_convergence_rMinimizer (β : ℝ≥0∞)
    {yδ : ℕ → MeasureTheory.Lp ℝ 2 unitIntervalMeasure} {δ : ℕ → ℝ}
    (hδ_pos : ∀ k, 0 < δ k) (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hyδ : ∀ k, ‖yδ k - example1ExactY‖ ≤ δ k) :
    let R : MeasureTheory.Lp ℝ 2 unitIntervalMeasure → EReal :=
      fun z ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)
    let L : MeasureTheory.Lp ℝ 2 unitIntervalMeasure →
        (MeasureTheory.Lp ℝ 2 unitIntervalMeasure →L[ℝ]
          MeasureTheory.Lp ℝ 2 unitIntervalMeasure) :=
      fun _ ↦ example1Op
    let Lmax : ℝ := max ‖example1Op‖ 1
    let p : AHBParams :=
      { rule := StepSizeRule.adaptive
        β := β
        τ := 1.01
        μ₀ := 0.99 * (2 - 2 / 1.01)
        μ₁ := 1 }
    Tendsto (fun k ↦ toWeakSpace ℝ (MeasureTheory.Lp ℝ 2 unitIntervalMeasure)
      ((ahbSeq p R (1 / 2) example1Op L 0 Lmax (yδ k) (δ k) 0
        (discrepancyStop p R (1 / 2) example1Op L 0 Lmax (yδ k) (δ k) 0)).x))
      atTop (𝓝 (toWeakSpace ℝ (MeasureTheory.Lp ℝ 2 unitIntervalMeasure)
        (rMinimizer R (1 / 2) example1Op Set.univ example1ExactY 0 0
          (max ‖example1xDag‖ 1) L 0 Lmax))) := by
  intro R L Lmax p
  have hfeas := example1_joint_feasible
  dsimp only at hfeas
  obtain ⟨hA, hτ, hμ₀, hμ₁, hc₀, hker_sub⟩ := hfeas
  exact ahbSeq_weak_convergence_quadratic (p := p) hA hτ hμ₀ hμ₁ hc₀ hker_sub hδ_pos hδ_lim hyδ

/-- End-to-end strong convergence of Algorithm 1 (`ahbSeq`) with discrepancy stopping to
$x^\dagger$ on the strictly nonlinear $\ell^2(\mathbb{N})$ model (`nonlinOp`,
`nonlinDeriv`) with $\beta = 1/2$, $\tau = 3$, $\mu_0 = 1/2$, and $\mu_1 = 1$. -/
theorem nonlin_strong_convergence_rMinimizer :
    let R : lp (fun _ : ℕ ↦ ℝ) 2 → EReal :=
      fun z ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)
    let p : AHBParams :=
      { rule := StepSizeRule.adaptive
        β := (1 / 2 : ℝ≥0)
        τ := 3
        μ₀ := 1 / 2
        μ₁ := 1 }
    let xDag := rMinimizer R (1 / 2) nonlinOp Set.univ nonlinExactY 0 0 1 nonlinDeriv (1 / 4) 2
    ∀ ε > 0, ∃ δ₀ > 0,
      ∀ {yδ : lp (fun _ : ℕ ↦ ℝ) 2} {δ : ℝ}, 0 < δ → δ < δ₀ → ‖yδ - nonlinExactY‖ ≤ δ →
        let s := ahbSeq p R (1 / 2) nonlinOp nonlinDeriv (1 / 4) 2 yδ δ 0
        let nδ := discrepancyStop p R (1 / 2) nonlinOp nonlinDeriv (1 / 4) 2 yδ δ 0
        bregmanDistReal R (s nδ).xi xDag (s nδ).x < ε ∧ ‖(s nδ).x - xDag‖ < ε := by
  intro R p xDag
  have hfeas := nonlin_joint_feasible
  dsimp only at hfeas
  obtain ⟨hA, hτ, hμ₀, hμ₁, hc₀, _, _, _, hker_sub⟩ := hfeas
  have hβ_lt : p.β < 1 := by
    change ((1 / 2 : ℝ≥0) : ℝ≥0∞) < 1
    norm_num
  exact ahbSeq_strong_convergence_rMinimizer (p := p) hA hβ_lt hτ hμ₀ hμ₁ hc₀ hker_sub

end ModelInstantiations

end Papers.arxiv_2404_03218
