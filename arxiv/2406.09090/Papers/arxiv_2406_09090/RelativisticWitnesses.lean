module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petru Jebelean, "Potential systems with
   singular $\Phi$-Laplacian", arXiv:2406.09090, https://arxiv.org/abs/2406.09090, DOI:
   https://doi.org/10.1142/s0219199725500415. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2406_09090.MinimumEnergy
public import Papers.arxiv_2406_09090.SaddlePointSolutions

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Relativistic Potential System Instantiations and Joint Non-Vacuity

Concrete instantiations of the main existence theorems on the relativistic singular
$\phi$-Laplacian $\mathcal{R}u = [u' / \sqrt{1 - \|u'\|^2}]'$ ($a = 1$, $T = 1$) across
homogeneous Dirichlet, periodic pendulum, strip–Steklov saddle-point, and super-coercive
regimes for Petru Jebelean, *Potential systems with singular $\phi$-Laplacian*,
`arXiv:2406.09090v1` (`main.tex`, Sections 1 and 4). All
declarations are proved under standard Lean axioms.

## Main declarations

- `relativistic_dirichlet_nonvacuous`: joint non-vacuity and existence of a classical solution
  for the 2-dimensional relativistic Dirichlet problem with $F(t, x) = -\|x\|^2$, verifying
  $\lambda_1 > 0$ (`thm_4_1_l1poz` and `cor_4_2_corl1`).
- `relativistic_periodic_pendulum_nonvacuous`: joint non-vacuity and existence for the scalar
  periodic relativistic pendulum (`example_4_10_pendulum` and `cor_4_6_Fperiodic`).
- `relativistic_saddle_stripSteklov_nonvacuous`: joint non-vacuity and existence of a saddle-point
  solution satisfying strip–Steklov boundary conditions (`thm_4_12_talp2` and `example_4_13_triex`).
- `relativistic_coercive_saddle_nonvacuous`: joint non-vacuity and existence for a periodic
  super-coercive relativistic system with unbounded gradient $F(t, x) = \|x\|^2$
  (`thm_4_14_talpcoerc`).

## Source correspondence

- Relativistic operator $\mathcal{R}$ (`main.tex` lines 100–106) combined with Theorem 4.1
  `\label{l1poz}`, Corollary 4.2 `\label{corl1}`, Example 4.10 `\label{secex}`, Example 4.13
  `\label{triex}`, and Theorem 4.14 `\label{talpcoerc}` (`main.tex` lines 609–657, 925–1038).
-/

public section

namespace Papers.arxiv_2406_09090

open Filter MeasureTheory Set Topology
open scoped ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

private lemma isPotentialNonlinearity_norm_sq (N : ℕ) (T : ℝ) :
    IsPotentialNonlinearity T (fun _ (x : VecN N) ↦ ‖x‖ ^ 2) := by
  have hgrad : ∀ x : VecN N, gradient (fun y : VecN N ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := fun x ↦ by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hasFDerivAt_id x).norm_sq).congr_fderiv ?_
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  refine ⟨((continuous_norm.pow 2).comp continuous_snd).continuousOn,
    fun _ _ ↦ ((contDiff_norm_sq ℝ).differentiable one_ne_zero), ?_, fun _ _ ↦ by simp⟩
  have hcont : Continuous fun p : ℝ × VecN N ↦ gradient (fun y : VecN N ↦ ‖y‖ ^ 2) p.2 := by
    have heq : (fun p : ℝ × VecN N ↦ gradient (fun y : VecN N ↦ ‖y‖ ^ 2) p.2) =
        fun p : ℝ × VecN N ↦ (2 : ℝ) • p.2 := funext fun p ↦ hgrad p.2
    rw [heq]; exact (continuous_const (y := (2 : ℝ))).smul continuous_snd
  exact hcont.continuousOn

private lemma isPotentialNonlinearity_neg_norm_sq (N : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    IsPotentialNonlinearity T (fun _ (x : VecN N) ↦ -‖x‖ ^ 2) := by
  have hpos := isPotentialNonlinearity_norm_sq N T
  have hgrad : ∀ x : VecN N, gradient (fun y : VecN N ↦ -‖y‖ ^ 2) x = -(2 : ℝ) • x := fun x ↦ by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (((hasFDerivAt_id x).norm_sq).neg).congr_fderiv ?_
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  refine ⟨((continuous_norm.pow 2).comp continuous_snd).neg.continuousOn,
    fun _ _ ↦ (hpos.2.1 _ (Set.left_mem_Icc.mpr hT)).neg, ?_, fun _ _ ↦ by simp⟩
  have hcont : Continuous fun p : ℝ × VecN N ↦ gradient (fun y : VecN N ↦ -‖y‖ ^ 2) p.2 := by
    have heq : (fun p : ℝ × VecN N ↦ gradient (fun y : VecN N ↦ -‖y‖ ^ 2) p.2) =
        fun p : ℝ × VecN N ↦ -(2 : ℝ) • p.2 := funext fun p ↦ hgrad p.2
    rw [heq]; exact (continuous_const (y := (-2 : ℝ))).smul continuous_snd
  exact hcont.continuousOn

/-- **Joint non-vacuity for Theorem 4.1 and Corollary 4.2**: on $\mathbb{R}^2$ over $[0, 1]$ with
the relativistic $\phi$-Laplacian ($a = 1$), potential $F(t, x) = -\|x\|^2$, and homogeneous
Dirichlet boundary condition $j = I_{\{0\}}$, the eigenvalue constant $\lambda_1(1, I_{\{0\}})$
is strictly positive and a classical solution exists. -/
theorem relativistic_dirichlet_nonvacuous :
    let Φ := relativisticPotential 2
    let ϕ := relativisticPhi 2
    let F : ℝ → VecN 2 → ℝ := fun _ x ↦ -‖x‖ ^ 2
    let j : EndpointSpace 2 → EReal := MonotoneOperator.indicatorEReal {(0 : EndpointSpace 2)}
    0 < firstEigenvalueConst (by norm_num : (0 : ℝ) ≤ 1) 1 Φ j ∧
      ∃ u : PathSpace 1 2, IsProblemSolution 1 1 ϕ F j u := by
  intro Φ ϕ F j
  have hT : (0 : ℝ) < 1 := zero_lt_one
  have hj : IsBoundaryPotential j :=
    isBoundaryPotential_indicatorEReal isClosed_singleton (convex_singleton 0) rfl
  have hcone : closure (conicalHull {z : EndpointSpace 2 | j z ≠ ⊤}) ∩ diagSubspace 2 = {0} := by
    have hdom : {z : EndpointSpace 2 | j z ≠ ⊤} = {0} := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun hz ↦ by_contra fun hnot ↦
        hz (MonotoneOperator.indicatorEReal_of_notMem hnot), fun hz ↦ ?_⟩
      subst hz; simp [j]
    rw [hdom]
    have hch : conicalHull ({0} : Set (EndpointSpace 2)) = {0} := by
      ext w; simp only [conicalHull_def, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, z, hz, hw⟩ ↦ by subst hz; simp [hw],
        fun hw ↦ ⟨0, le_rfl, 0, rfl, by simp [hw]⟩⟩
    rw [hch, closure_singleton]
    ext z; simp [diagSubspace_def]
  have hl1 : 0 < firstEigenvalueConst hT.le 1 Φ j :=
    firstEigenvalueConst_pos_of_closure_conicalHull_inter_diag_eq_zero
      (by norm_num) hT zero_lt_one Φ hj hcone
  obtain ⟨_, u, _, _, _, hsol⟩ := thm_4_1_l1poz (isSingularPhiPotential_relativistic 2)
    (isPotentialNonlinearity_neg_norm_sq 2 hT.le) hj hT hl1
  exact ⟨hl1, u, hsol⟩

/-- **Joint non-vacuity for Corollary 4.6 and Example 4.10 (pendulum)**: the scalar periodic
relativistic pendulum $[\phi(u')]' = \sin u$ on $[0, 1]$ ($N = 1$, $a = 1$, $\rho = 1$,
$h = 0$) admits a classical periodic solution. -/
theorem relativistic_periodic_pendulum_nonvacuous :
    let ϕ := relativisticPhi 1
    let F : ℝ → VecN 1 → ℝ := fun _ x ↦ 1 * (Real.cos (x.ofLp 0) - 1)
    let j : EndpointSpace 1 → EReal := MonotoneOperator.indicatorEReal (diagSubspace 1)
    ∃ u : PathSpace 1 1, IsForcedProblemSolution 1 1 ϕ F 0 j u := by
  intro ϕ F j
  have hT : (0 : ℝ) < 1 := zero_lt_one
  have hj : IsBoundaryPotential j := isBoundaryPotential_indicatorEReal
    (isClosed_diagSubspace 1) (convex_diagSubspace 1) (zero_mem_diagSubspace 1)
  obtain ⟨u, hsol, _⟩ := example_4_10_pendulum (ρ := 1) (isSingularPhiPotential_relativistic 1)
    hj (fun z hz ζ hζ ↦ by
      rw [mem_diagSubspace_iff] at hζ
      have hz_diag : z ∈ diagSubspace 1 := by
        by_contra hnot
        exact hz (MonotoneOperator.indicatorEReal_of_notMem hnot)
      have hsum_diag : z + ζ ∈ diagSubspace 1 := by
        rw [mem_diagSubspace_iff]; change z.ofLp.1 + ζ.ofLp.1 = z.ofLp.2 + ζ.ofLp.2
        rw [mem_diagSubspace_iff.mp hz_diag, hζ]
      simp [j, MonotoneOperator.indicatorEReal_of_mem hsum_diag,
        MonotoneOperator.indicatorEReal_of_mem hz_diag]) hT (meanVal_zero 1)
  exact ⟨u, hsol⟩

/-- **Joint non-vacuity for Theorem 4.12 and Example 4.13**: on $\mathbb{R}^2$ over $[0, 1]$
with the relativistic $\phi$-Laplacian ($a = 1$), trigonometric potential ($\rho = 1$,
$\beta = -\pi / 2$, $h = 0$), and exponential strip–Steklov boundary potential
$j = g + I_{S_{1/2}}$ where $g(x, y) = \frac{1}{2}(e^{\|x - y\|^2} - 1)$, a classical solution
satisfying the strip–Steklov boundary condition exists. -/
theorem relativistic_saddle_stripSteklov_nonvacuous :
    let ϕ := relativisticPhi 2
    let f : VecN 2 → ℝ := fun x ↦ (Real.exp (‖x‖ ^ 2) - 1) / 2
    let g : EndpointSpace 2 → ℝ := fun z ↦ f (z.ofLp.1 - z.ofLp.2)
    let σ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
    let j : EndpointSpace 2 → EReal :=
      fun z ↦ (g z : EReal) + MonotoneOperator.indicatorEReal (stripSet 2 (σ : ℝ≥0∞)) z
    let F : ℝ → VecN 2 → ℝ := fun _ x ↦
      1 * (Real.cos (‖x‖ - (-Real.pi / 2)) - Real.cos (-Real.pi / 2) -
        Real.sin (-Real.pi / 2) * ‖x‖)
    ∃ u : PathSpace 1 2,
      IsForcedProblemSolution 1 1 ϕ F 0 j u ∧
        IsStripSteklovBC (by norm_num : (0 : ℝ) < 1) 1 ϕ g (σ : ℝ≥0∞) u ∧
        IsDiffStripSteklovBC (by norm_num : (0 : ℝ) < 1) 1 ϕ (gradient f) (σ : ℝ≥0∞) u := by
  intro ϕ f g σ j F
  have hT : (0 : ℝ) < 1 := zero_lt_one
  have hf_cont : ContDiff ℝ 1 f :=
    ((Real.contDiff_exp.comp (contDiff_norm_sq ℝ)).sub contDiff_const).div_const 2
  have hf_conv : ConvexOn ℝ Set.univ f := by
    have h1 : ConvexOn ℝ Set.univ (fun x : VecN 2 ↦ Real.exp (‖x‖ ^ 2)) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hnorm_conv : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
        have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
          (norm_add_le _ _).trans (by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
        have hsq1 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (a • x + b • y), norm_nonneg x, norm_nonneg y]) htri
        have hdiff : (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2 =
            a * b * (‖x‖ - ‖y‖) ^ 2 := by
          have hb_eq : b = 1 - a := by linarith
          subst hb_eq; ring
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
      exact (Real.exp_le_exp.mpr hnorm_conv).trans
        (by simpa [smul_eq_mul] using
          (convexOn_exp.2 (Set.mem_univ (‖x‖ ^ 2)) (Set.mem_univ (‖y‖ ^ 2)) ha hb hab))
    have h2 : ConvexOn ℝ Set.univ (fun x : VecN 2 ↦ (1 / 2 : ℝ) • (Real.exp (‖x‖ ^ 2) - 1)) :=
      (h1.sub (concaveOn_const 1 convex_univ)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simpa [f, div_eq_inv_mul] using h2
  have hf0 : f 0 = 0 := by simp [f]
  have hgrad0 : gradient f 0 = 0 := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsq : HasFDerivAt (fun x : VecN 2 ↦ ‖x‖ ^ 2) (0 : VecN 2 →L[ℝ] ℝ) 0 := by
      simpa using (hasFDerivAt_id (0 : VecN 2)).norm_sq
    have hexp := ((Real.hasDerivAt_exp (‖(0 : VecN 2)‖ ^ 2)).comp_hasFDerivAt 0 hsq).sub_const 1
    have hmul := hexp.const_mul (1 / 2 : ℝ)
    have hmul' : HasFDerivAt f
        ((1 / 2 : ℝ) • ((Real.exp (‖(0 : VecN 2)‖ ^ 2)) • (0 : VecN 2 →L[ℝ] ℝ))) 0 :=
      hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by dsimp [f]; ring)
    refine hmul'.congr_fderiv ?_
    ext v; simp
  obtain ⟨_, _, u, hsol, hbc, hdiff_bc⟩ := example_4_13_triex (ρ := 1) (β := -Real.pi / 2)
    (isSingularPhiPotential_relativistic 2) hT hf_conv hf_cont hf0 hgrad0 σ zero_lt_one
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (meanVal_zero 1)
  exact ⟨u, hsol, hbc, hdiff_bc⟩

/-- **Joint non-vacuity for Theorem 4.14**: on $\mathbb{R}^2$ over $[0, 1]$ with the relativistic
$\phi$-Laplacian ($a = 1$), super-coercive potential $F(t, x) = \|x\|^2$ (whose gradient
$\nabla_u F(t, x) = 2x$ is unbounded), and periodic boundary condition $j = I_{d_2^1}$, a
classical solution exists. -/
theorem relativistic_coercive_saddle_nonvacuous :
    let ϕ := relativisticPhi 2
    let F : ℝ → VecN 2 → ℝ := fun _ x ↦ ‖x‖ ^ 2
    let j : EndpointSpace 2 → EReal := MonotoneOperator.indicatorEReal (diagSubspace 2)
    ∃ u : PathSpace 1 2, IsProblemSolution 1 1 ϕ F j u := by
  intro ϕ F j
  have hT : (0 : ℝ) < 1 := zero_lt_one
  have hj : IsBoundaryPotential j := isBoundaryPotential_indicatorEReal
    (isClosed_diagSubspace 2) (convex_diagSubspace 2) (zero_mem_diagSubspace 2)
  refine thm_4_14_talpcoerc (isSingularPhiPotential_relativistic 2)
    (isPotentialNonlinearity_norm_sq 2 1) hj hT (Or.inr ⟨?_, ?_, ?_⟩)
  · intro z hz
    simp [j, MonotoneOperator.indicatorEReal_of_mem hz]
  · refine ⟨0, fun z hz ↦ ?_⟩
    have hz_diag : z ∈ diagSubspace 2 := by
      by_contra hnot
      exact hz (MonotoneOperator.indicatorEReal_of_notMem hnot)
    simp [j, MonotoneOperator.indicatorEReal_of_mem hz_diag]
  · intro M
    refine ⟨Real.sqrt (max M 0) + 1, by positivity, fun _ _ x hx ↦ ?_⟩
    have hnn : 0 ≤ Real.sqrt (max M 0) := Real.sqrt_nonneg _
    have hsq : Real.sqrt (max M 0) ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    rw [Real.sq_sqrt (le_max_right _ _)] at hsq
    exact (le_max_left M 0).trans hsq

end Papers.arxiv_2406_09090
