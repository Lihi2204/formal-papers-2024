module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihui Liu, "Numerical Ergodicity of
   Stochastic Allen--Cahn Equation driven by Multiplicative White Noise", arXiv:2408.02935v2,
   https://arxiv.org/abs/2408.02935v2, DOI: https://doi.org/10.4208/cmr.2024-0042. Original paper
   copyright (c) 2024-2025 Zhihui Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02935.Defs
public import PaperLib.Probability.Martingale.BurkholderDavisGundy
public import PaperLib.Probability.StochasticPartialDifferentialEquation.SpectralHeat
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Martingale.Transform.Isometry
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Discrete Stochastic Convolution and Lemma 3.1 (`arXiv:2408.02935v2`, Section 3.1)

Formalizes the discrete stochastic convolution $W^N_j$ (eq. (3.1)) and Lemma 3.1 (eq. (3.2)) of
Zhihui Liu, *"Numerical Ergodicity of Stochastic Allen--Cahn Equation driven by Multiplicative
White Noise"* (`arXiv:2408.02935v2`):

1. **Discrete stochastic convolution $W^N_j$** (eq. (3.1)):
   - Recursive definition `discreteStochConv` with `discreteStochConv_zero`,
     `discreteStochConv_succ`, explicit convolution sum formula `discreteStochConv_eq_sum`,
     coordinate expansion `discreteStochConv_apply`, and implicit Euler resolvent identity
     `sub_smul_galerkinLaplacian_discreteStochConv_succ`.
2. **Eigenvalue trace series and mode geometric sum bounds** (lines 442–449):
   - Sharp fractional Dirichlet trace summability `summable_dirichletEigenvalue_rpow_sub_one_iff`
     and `summable_dirichletEigenvalue_rpow_sub_one` for $\beta < 1 / 2$.
   - Geometric resolvent mode sum inequality `sum_inv_one_add_mul_dirichletEigenvalue_sq_le`
     (`geom_sum_diegSemigroup_mode_sq_le`) and weighted spectral sum bound
     `sum_rpow_mul_sum_inv_one_add_mul_dirichletEigenvalue_sq_le`.
3. **Conditional Gaussian noise and Lemma 3.1** (eq. (3.2)):
   - Conditional Gaussian increment law `IsCondGaussianNoise` for
     $\eta_j = \mathcal{P}_N G(X^N_j)\delta_j W$, proved to yield zero conditional expectation on
     every coordinate (`condExp_coord_noise_eq_zero`), the martingale property of
     `stochConvModeProcess` (`martingale_stochConvModeProcess`), and $L^q$-integrability of $W^N_j$.
   - Explicit uniform moment constant `stochConvUniformConst` depending only on $(q, \beta, K_6)$
     via `MeasureTheory.discreteBdgConst`, `gaussianMomentBoundConst`, and
     $\sum_{n=0}^\infty \lambda_n^{\beta - 1}$.
   - Mean-square fractional Sobolev bound `integral_sobolevNormSq_discreteStochConv_le` and uniform
     $q$-th moment bound `uniform_moment_bound_discreteStochConv` in $\dot H^\beta(0, 1)$ and
     $L^q(0, 1)$ (`integral_spatialLqNormPow_discreteStochConv_le`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix NNReal ENNReal Real Topology Nat

namespace Papers.arxiv_2408_02935

/-! ### 1. Discrete Stochastic Convolution $W^N_j$ (eq. (3.1)) -/

/-- The discrete stochastic convolution $W^N_j \in V_N$ defined recursively by $W^N_0 = 0$ and
$W^N_{j+1} = S_{N,\tau}(W^N_j + \eta_j)$, equal to $\sum_{k=0}^{j-1} S_{N,\tau}^{j-k} \eta_k$
(eq. (3.1)). -/
noncomputable def discreteStochConv (τ : ℝ) {N : ℕ} (η : ℕ → GalerkinSpace N) :
    ℕ → GalerkinSpace N
  | 0 => 0
  | j + 1 => diegSemigroup τ (discreteStochConv τ η j + η j)

@[simp]
theorem discreteStochConv_zero (τ : ℝ) {N : ℕ} (η : ℕ → GalerkinSpace N) :
    discreteStochConv τ η 0 = 0 := by rfl

@[simp]
theorem discreteStochConv_succ (τ : ℝ) {N : ℕ} (η : ℕ → GalerkinSpace N) (j : ℕ) :
    discreteStochConv τ η (j + 1) =
      diegSemigroup τ (discreteStochConv τ η j + η j) := by rfl

private lemma diegSemigroup_finset_sum (τ : ℝ) {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → GalerkinSpace N) :
    diegSemigroup τ (∑ i ∈ s, f i) = ∑ i ∈ s, diegSemigroup τ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, diegSemigroup_add, ih, Finset.sum_insert ha]

/-- Explicit convolution sum representation (3.1):
$W^N_j = \sum_{k=0}^{j-1} S_{N,\tau}^{j-k} \eta_k$ for all $j \in \mathbb{N}$. -/
theorem discreteStochConv_eq_sum (τ : ℝ) {N : ℕ} (η : ℕ → GalerkinSpace N) (j : ℕ) :
    discreteStochConv τ η j =
      ∑ k ∈ Finset.range j, (diegSemigroup τ)^[j - k] (η k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [discreteStochConv_succ, ih, diegSemigroup_add, diegSemigroup_finset_sum,
      Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k < j := Finset.mem_range.mp hk
      have hsub : j + 1 - k = (j - k) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply']
    · simp

/-- Coordinate formula for the discrete stochastic convolution $W^N_j$ on mode
$n \in \mathrm{Fin}\,N$:
$(W^N_j)_n = \sum_{k=0}^{j-1} (1 + \tau \lambda_n)^{-(j-k)} (\eta_k)_n$. -/
theorem discreteStochConv_apply (τ : ℝ) {N : ℕ} (η : ℕ → GalerkinSpace N) (j : ℕ) (n : Fin N) :
    discreteStochConv τ η j n =
      ∑ k ∈ Finset.range j, ((1 + τ * dirichletEigenvalue n.1)⁻¹) ^ (j - k) * η k n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [discreteStochConv_succ, diegSemigroup_apply, PiLp.add_apply, ih, Finset.sum_range_succ,
      Nat.add_sub_cancel_left, pow_one, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k < j := Finset.mem_range.mp hk
    have hsub : j + 1 - k = (j - k) + 1 := by omega
    rw [hsub, pow_succ', mul_assoc]

/-- Implicit Euler resolvent recursion $(\mathrm{Id} - \tau \Delta_N) W^N_{j+1} = W^N_j + \eta_j$
for $\tau \ge 0$ (used to derive eq. (3.4)). -/
theorem sub_smul_galerkinLaplacian_discreteStochConv_succ {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ}
    (η : ℕ → GalerkinSpace N) (j : ℕ) :
    discreteStochConv τ η (j + 1) -
      τ • galerkinLaplacian (discreteStochConv τ η (j + 1)) =
      discreteStochConv τ η j + η j := by
  rw [discreteStochConv_succ]
  exact sub_smul_galerkinLaplacian_diegSemigroup hτ _

/-! ### 2. Eigenvalue Series and Mode Geometric Sum Bounds (lines 442–449) -/

/-- Sharp fractional spectral trace summability criterion on $(0, 1)$:
$\sum_{n=0}^\infty \lambda_n^{\beta - 1} < \infty$ if and only if $\beta < 1 / 2$. -/
theorem summable_dirichletEigenvalue_rpow_sub_one_iff (β : ℝ) :
    Summable (fun n : ℕ ↦ (dirichletEigenvalue n) ^ (β - 1)) ↔ β < 1 / 2 := by
  have hcongr : (fun n : ℕ ↦ (dirichletEigenvalue n) ^ (β - 1)) =
      fun n : ℕ ↦ (Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (1 : ℝ) ^ 2) ^ (β - 1) := by
    ext n; congr 1; rw [dirichletEigenvalue_def]; ring
  rw [hcongr]
  exact ProbabilityTheory.summable_rpow_dirichletLaplacian_iff zero_lt_one

/-- For $\beta < 1 / 2$, the fractional Dirichlet eigenvalue series
$\sum_{n=0}^\infty \lambda_n^{\beta - 1}$ is summable (lines 446–448). -/
theorem summable_dirichletEigenvalue_rpow_sub_one {β : ℝ} (hβ : β < 1 / 2) :
    Summable (fun n : ℕ ↦ (dirichletEigenvalue n) ^ (β - 1)) :=
  (summable_dirichletEigenvalue_rpow_sub_one_iff β).mpr hβ

theorem tsum_dirichletEigenvalue_rpow_sub_one_pos {β : ℝ} (hβ : β < 1 / 2) :
    0 < ∑' n : ℕ, (dirichletEigenvalue n) ^ (β - 1) := by
  have hsum := summable_dirichletEigenvalue_rpow_sub_one hβ
  have h0 : 0 < (dirichletEigenvalue 0) ^ (β - 1) :=
    Real.rpow_pos_of_pos (dirichletEigenvalue_pos 0) (β - 1)
  exact lt_of_lt_of_le h0
    (hsum.le_tsum 0 fun n _ ↦ Real.rpow_nonneg (dirichletEigenvalue_nonneg n) (β - 1))

/-- Geometric sum bound for the squared one-step resolvent multiplier on mode $n \in \mathbb{N}$
(lines 444–449): for $\tau > 0$ and $j \in \mathbb{N}$,
$\sum_{k=0}^{j-1} (1 + \tau \lambda_n)^{-2(j-k)} \le (2 \tau \lambda_n)^{-1}$. -/
theorem sum_inv_one_add_mul_dirichletEigenvalue_sq_le {τ : ℝ} (hτ : 0 < τ) (n j : ℕ) :
    (∑ k ∈ Finset.range j, ((1 + τ * dirichletEigenvalue n)⁻¹) ^ (2 * (j - k))) ≤
      (2 * τ * dirichletEigenvalue n)⁻¹ := by
  set a : ℝ := τ * dirichletEigenvalue n
  have ha_pos : 0 < a := mul_pos hτ (dirichletEigenvalue_pos n)
  have h1a_pos : 0 < 1 + a := by linarith
  have hrew : (2 * τ * dirichletEigenvalue n)⁻¹ = (2 * a)⁻¹ := by
    dsimp [a]; rw [mul_assoc]
  rw [hrew]
  change (∑ k ∈ Finset.range j, ((1 + a)⁻¹) ^ (2 * (j - k))) ≤ (2 * a)⁻¹
  induction j with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ j ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, mul_one]
    have hfactor : (∑ k ∈ Finset.range j, ((1 + a)⁻¹) ^ (2 * (j + 1 - k))) + ((1 + a)⁻¹) ^ 2 =
        ((1 + a)⁻¹) ^ 2 *
          ((∑ k ∈ Finset.range j, ((1 + a)⁻¹) ^ (2 * (j - k))) + 1) := by
      rw [mul_add, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k < j := Finset.mem_range.mp hk
      have hsub : 2 * (j + 1 - k) = 2 + 2 * (j - k) := by omega
      rw [hsub, pow_add]
    rw [hfactor]
    have hstep1 : ((1 + a)⁻¹) ^ 2 * ((∑ k ∈ Finset.range j, ((1 + a)⁻¹) ^ (2 * (j - k))) + 1) ≤
        ((1 + a)⁻¹) ^ 2 * ((2 * a)⁻¹ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    refine hstep1.trans ?_
    have h2a_pos : 0 < 2 * a := by positivity
    have hsq_pos : 0 < (1 + a) ^ 2 := sq_pos_of_pos h1a_pos
    have h2a_ne : 2 * a ≠ 0 := h2a_pos.ne'
    have hsq_ne : (1 + a) ^ 2 ≠ 0 := hsq_pos.ne'
    have hprod_pos : 0 < (1 + a) ^ 2 * (2 * a) := mul_pos hsq_pos h2a_pos
    refine le_of_mul_le_mul_left ?_ hprod_pos
    rw [inv_pow]
    have hL : (1 + a) ^ 2 * (2 * a) * (((1 + a) ^ 2)⁻¹ * ((2 * a)⁻¹ + 1)) = 1 + 2 * a := by
      field_simp
    have hR : (1 + a) ^ 2 * (2 * a) * (2 * a)⁻¹ = (1 + a) ^ 2 := by
      field_simp
    rw [hL, hR]
    nlinarith

/-- Alias for `sum_inv_one_add_mul_dirichletEigenvalue_sq_le` (geometric sum bound for the squared
resolvent mode multiplier, lines 444–448). -/
theorem geom_sum_diegSemigroup_mode_sq_le {τ : ℝ} (hτ : 0 < τ) (n j : ℕ) :
    (∑ k ∈ Finset.range j, ((1 + τ * dirichletEigenvalue n)⁻¹) ^ (2 * (j - k))) ≤
      (2 * τ * dirichletEigenvalue n)⁻¹ :=
  sum_inv_one_add_mul_dirichletEigenvalue_sq_le hτ n j

/-- Weighted spectral mode geometric sum bound (lines 447–449): for $\beta < 1 / 2$, $\tau > 0$,
and $N, j \in \mathbb{N}$,
$\tau \sum_{n \in \mathrm{Fin}\,N} \lambda_n^\beta \sum_{k=0}^{j-1} (1 + \tau \lambda_n)^{-2(j-k)}
\le \frac{1}{2} \sum_{n=0}^\infty \lambda_n^{\beta - 1}$. -/
theorem sum_rpow_mul_sum_inv_one_add_mul_dirichletEigenvalue_sq_le {β : ℝ} (hβ : β < 1 / 2)
    {τ : ℝ} (hτ : 0 < τ) (N j : ℕ) :
    τ * (∑ n : Fin N, (dirichletEigenvalue n.1) ^ β *
      ∑ k ∈ Finset.range j, ((1 + τ * dirichletEigenvalue n.1)⁻¹) ^ (2 * (j - k))) ≤
      (1 / 2) * ∑' n : ℕ, (dirichletEigenvalue n) ^ (β - 1) := by
  rw [Finset.mul_sum]
  have hterm : ∀ n : Fin N,
      τ * ((dirichletEigenvalue n.1) ^ β *
        ∑ k ∈ Finset.range j, ((1 + τ * dirichletEigenvalue n.1)⁻¹) ^ (2 * (j - k))) ≤
      (1 / 2) * (dirichletEigenvalue n.1) ^ (β - 1) := fun n ↦ by
    have hlam_pos := dirichletEigenvalue_pos n.1
    have hgeom := sum_inv_one_add_mul_dirichletEigenvalue_sq_le hτ n.1 j
    calc τ * ((dirichletEigenvalue n.1) ^ β *
            ∑ k ∈ Finset.range j, ((1 + τ * dirichletEigenvalue n.1)⁻¹) ^ (2 * (j - k)))
        ≤ τ * ((dirichletEigenvalue n.1) ^ β * (2 * τ * dirichletEigenvalue n.1)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hgeom (Real.rpow_nonneg hlam_pos.le β)) hτ.le
      _ = (1 / 2) * ((dirichletEigenvalue n.1) ^ β * (dirichletEigenvalue n.1)⁻¹) := by
          have hτ_ne : τ ≠ 0 := hτ.ne'
          have hlam_ne : dirichletEigenvalue n.1 ≠ 0 := hlam_pos.ne'
          field_simp
      _ = (1 / 2) * (dirichletEigenvalue n.1) ^ (β - 1) := by
          congr 1
          rw [← Real.rpow_neg_one (dirichletEigenvalue n.1), ← Real.rpow_add hlam_pos,
            sub_eq_add_neg]
  calc ∑ n : Fin N, τ * ((dirichletEigenvalue n.1) ^ β *
          ∑ k ∈ Finset.range j, ((1 + τ * dirichletEigenvalue n.1)⁻¹) ^ (2 * (j - k)))
      ≤ ∑ n : Fin N, (1 / 2) * (dirichletEigenvalue n.1) ^ (β - 1) :=
        Finset.sum_le_sum fun n _ ↦ hterm n
    _ = (1 / 2) * ∑ n ∈ Finset.range N, (dirichletEigenvalue n) ^ (β - 1) := by
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun n ↦ (dirichletEigenvalue n) ^ (β - 1))]
    _ ≤ (1 / 2) * ∑' n : ℕ, (dirichletEigenvalue n) ^ (β - 1) :=
        mul_le_mul_of_nonneg_left
          ((summable_dirichletEigenvalue_rpow_sub_one hβ).sum_le_tsum (Finset.range N)
            fun n _ ↦ Real.rpow_nonneg (dirichletEigenvalue_nonneg n) (β - 1))
          (by norm_num)

/-! ### 3. Spatial $L^q(0, 1)$ and Fractional Sobolev Norm Bounds -/

/-- Uniform pointwise bound $|e_n(\xi)| = |\sqrt{2} \sin((n + 1)\pi\xi)| \le \sqrt{2}$ on
$\mathbb{R}$. -/
theorem abs_dirichletEigenfun_le_sqrt_two (n : ℕ) (ξ : ℝ) :
    |dirichletEigenfun n ξ| ≤ Real.sqrt 2 := by
  rw [dirichletEigenfun_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _)

theorem sq_dirichletEigenfun_le_two (n : ℕ) (ξ : ℝ) :
    (dirichletEigenfun n ξ) ^ 2 ≤ 2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_dirichletEigenfun_le_sqrt_two n ξ) 2
  rwa [sq_abs, Real.sq_sqrt zero_le_two] at h

/-- Quadratic form upper bound $\langle [\mathcal{P}_N G(x)][\mathcal{P}_N G(x)]^\top v, v \rangle
\le K_6^2 \|v\|^2$ for all $x, v \in V_N$ under condition (2.11). -/
theorem dotProduct_galerkinDiffusionCov_mulVec_le {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ}
    (hbou : HasBoundedDiffusion g K₆) {N : ℕ} (x v : GalerkinSpace N) :
    star (WithLp.ofLp v) ⬝ᵥ (galerkinDiffusionCov g x *ᵥ WithLp.ofLp v) ≤ K₆ ^ 2 * ‖v‖ ^ 2 := by
  obtain ⟨_, hbou_abs⟩ := hasBoundedDiffusion_iff.mp hbou
  rw [dotProduct_galerkinDiffusionCov_mulVec hg x (WithLp.ofLp v), WithLp.toLp_ofLp,
    ← integral_galerkinFun_sq v, ← intervalIntegral.integral_const_mul]
  have hint1 : IntervalIntegrable
      (fun ξ ↦ (g (galerkinFun x ξ)) ^ 2 * (galerkinFun v ξ) ^ 2) volume 0 1 :=
    (((hg.comp (continuous_galerkinFun x)).pow 2).mul
      ((continuous_galerkinFun v).pow 2)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun ξ ↦ K₆ ^ 2 * (galerkinFun v ξ) ^ 2) volume 0 1 :=
    (continuous_const.mul ((continuous_galerkinFun v).pow 2)).intervalIntegrable 0 1
  refine intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun ξ _ ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have habs : |g (galerkinFun x ξ)| ≤ K₆ := hbou_abs (galerkinFun x ξ)
  have hsq : |g (galerkinFun x ξ)| ^ 2 ≤ K₆ ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg (g (galerkinFun x ξ))) habs 2
  rwa [sq_abs] at hsq

/-- Spatial $L^q(0, 1)$ norm raised to the $q$-th power
$\|u\|_{L^q(0, 1)}^q = \int_0^1 |u^N(\xi)|^q\,\mathrm{d}\xi$ for $u \in V_N$. -/
noncomputable def spatialLqNormPow (q : ℝ) {N : ℕ} (u : GalerkinSpace N) : ℝ :=
  ∫ ξ in (0 : ℝ)..1, |galerkinFun u ξ| ^ q

theorem spatialLqNormPow_def (q : ℝ) {N : ℕ} (u : GalerkinSpace N) :
    spatialLqNormPow q u = ∫ ξ in (0 : ℝ)..1, |galerkinFun u ξ| ^ q := by rfl

theorem spatialLqNormPow_nonneg (q : ℝ) {N : ℕ} (u : GalerkinSpace N) :
    0 ≤ spatialLqNormPow q u :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q

@[simp]
theorem spatialLqNormPow_two {N : ℕ} (u : GalerkinSpace N) :
    spatialLqNormPow 2 u = ‖u‖ ^ 2 := by
  rw [spatialLqNormPow_def, ← integral_galerkinFun_sq u]
  refine intervalIntegral.integral_congr fun _ _ ↦ ?_
  rw [Real.rpow_two, sq_abs]

theorem continuous_spatialLqNormPow {q : ℝ} (hq : 0 ≤ q) (N : ℕ) :
    Continuous (spatialLqNormPow q (N := N)) := by
  change Continuous (fun u : GalerkinSpace N ↦ ∫ ξ in (0 : ℝ)..1, |galerkinFun u ξ| ^ q)
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  exact (continuous_abs.comp (continuous_uncurry_galerkinFun N)).rpow_const fun _ ↦ Or.inr hq

/-- Pointwise $L^\infty(0, 1)$ bound on $V_N$: for any $u \in V_N$ and $\xi \in \mathbb{R}$,
$|u^N(\xi)| \le \sqrt{2 N} \|u\|$. -/
theorem abs_galerkinFun_le_sqrt_two_mul_norm {N : ℕ} (u : GalerkinSpace N) (ξ : ℝ) :
    |galerkinFun u ξ| ≤ Real.sqrt (2 * (N : ℝ)) * ‖u‖ := by
  rw [galerkinFun_def]
  have h1 : |∑ k : Fin N, u k * dirichletEigenfun k.1 ξ| ≤
      ∑ k : Fin N, |u k| * Real.sqrt 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_dirichletEigenfun_le_sqrt_two k.1 ξ) (abs_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin N ↦ Real.sqrt 2) (fun k : Fin N ↦ |u k|)
  have hsum_const : (∑ _ : Fin N, (Real.sqrt 2) ^ 2) = 2 * (N : ℝ) := by
    simp [Real.sq_sqrt zero_le_two, mul_comm]
  have hsum_u : (∑ k : Fin N, |u k| ^ 2) = ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs]
  have hsum_comm : (∑ k : Fin N, |u k| * Real.sqrt 2) =
      ∑ k : Fin N, Real.sqrt 2 * |u k| :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hsum_const, hsum_u, ← hsum_comm,
    ← Real.sq_sqrt (by positivity : 0 ≤ 2 * (N : ℝ)), ← mul_pow] at hcs
  have hnn_lhs : 0 ≤ ∑ k : Fin N, |u k| * Real.sqrt 2 :=
    Finset.sum_nonneg fun k _ ↦ by positivity
  have hnn_rhs : 0 ≤ Real.sqrt (2 * (N : ℝ)) * ‖u‖ := by positivity
  have h2 : ∑ k : Fin N, |u k| * Real.sqrt 2 ≤ Real.sqrt (2 * (N : ℝ)) * ‖u‖ := by
    nlinarith
  exact h1.trans h2

/-- Spatial $L^q(0, 1)$ bound on $V_N$ in terms of the $\dot H^0 = L^2(0, 1)$ Sobolev norm
`sobolevNorm 0 u = ‖u‖` for any $q \ge 0$:
$\|u\|_{L^q(0, 1)}^q \le (2 N)^{q / 2} \|u\|_0^q$. -/
theorem spatialLqNormPow_le_sobolevNorm_zero_exp_rpow {q : ℝ} (hq : 0 ≤ q) {N : ℕ}
    (u : GalerkinSpace N) :
    spatialLqNormPow q u ≤ (2 * (N : ℝ)) ^ (q / 2) * (sobolevNorm 0 u) ^ q := by
  rw [spatialLqNormPow_def, sobolevNorm_zero_exp]
  have hint_lhs : IntervalIntegrable (fun ξ ↦ |galerkinFun u ξ| ^ q) volume 0 1 :=
    ((continuous_abs.comp (continuous_galerkinFun u)).rpow_const
      fun _ ↦ Or.inr hq).intervalIntegrable 0 1
  have hconst : (∫ _ in (0 : ℝ)..1, (2 * (N : ℝ)) ^ (q / 2) * ‖u‖ ^ q) =
      (2 * (N : ℝ)) ^ (q / 2) * ‖u‖ ^ q := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  rw [← hconst]
  refine intervalIntegral.integral_mono_on zero_le_one hint_lhs intervalIntegrable_const
    fun ξ _ ↦ ?_
  have hle := Real.rpow_le_rpow (abs_nonneg _)
    (abs_galerkinFun_le_sqrt_two_mul_norm u ξ) hq
  refine hle.trans_eq ?_
  rw [Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg u),
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ 2 * (N : ℝ))]
  ring_nf

/-- Weighted discrete Hölder / Jensen bound for the $q$-th power of the fractional Sobolev norm
$\|u\|_\beta^q$ on $V_N$ ($q \ge 2$):
$\|u\|_\beta^q \le (\sum_{n \in \mathrm{Fin}\,N} \lambda_n^{\beta - 1})^{q/2 - 1}
\sum_{n \in \mathrm{Fin}\,N} \lambda_n^{\beta - 1 + q/2} |u_n|^q$. -/
theorem sobolevNorm_rpow_le_sum {q : ℝ} (hq : 2 ≤ q) (β : ℝ) {N : ℕ} (u : GalerkinSpace N) :
    (sobolevNorm β u) ^ q ≤
      (∑ n : Fin N, (dirichletEigenvalue n.1) ^ (β - 1)) ^ (q / 2 - 1) *
        ∑ n : Fin N, (dirichletEigenvalue n.1) ^ (β - 1 + q / 2) * |u n| ^ q := by
  have hq0 : 0 < q := by linarith
  have hq2 : 1 ≤ q / 2 := by linarith
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [sobolevNorm_def, sobolevNormSq_def, Real.zero_rpow hq0.ne']
  · set S : ℝ := ∑ n : Fin N, (dirichletEigenvalue n.1) ^ (β - 1)
    have h0_mem : (⟨0, hN_pos⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
    have hS_pos : 0 < S :=
      Finset.sum_pos (fun n _ ↦ Real.rpow_pos_of_pos (dirichletEigenvalue_pos n.1) (β - 1))
        ⟨⟨0, hN_pos⟩, h0_mem⟩
    let w : Fin N → ℝ := fun n ↦ (dirichletEigenvalue n.1) ^ (β - 1) / S
    let z : Fin N → ℝ := fun n ↦ dirichletEigenvalue n.1 * (u n) ^ 2
    have hw_nn : ∀ n ∈ (Finset.univ : Finset (Fin N)), 0 ≤ w n := fun n _ ↦
      div_nonneg (Real.rpow_nonneg (dirichletEigenvalue_nonneg n.1) (β - 1)) hS_pos.le
    have hw_sum : ∑ n : Fin N, w n = 1 := by
      dsimp [w]; rw [← Finset.sum_div, div_self hS_pos.ne']
    have hz_nn : ∀ n ∈ (Finset.univ : Finset (Fin N)), z n ∈ Ici (0 : ℝ) := fun n _ ↦
      mul_nonneg (dirichletEigenvalue_nonneg n.1) (sq_nonneg (u n))
    have hjensen := (convexOn_rpow hq2).map_sum_le hw_nn hw_sum hz_nn
    simp only [smul_eq_mul] at hjensen
    have hmul := mul_le_mul_of_nonneg_left hjensen (Real.rpow_nonneg hS_pos.le (q / 2))
    have hL : S ^ (q / 2) * (∑ n : Fin N, w n * z n) ^ (q / 2) = (sobolevNorm β u) ^ q := by
      have hsum_nn : 0 ≤ ∑ n : Fin N, w n * z n :=
        Finset.sum_nonneg fun n _ ↦ mul_nonneg (hw_nn n (Finset.mem_univ n))
          (hz_nn n (Finset.mem_univ n))
      rw [← Real.mul_rpow hS_pos.le hsum_nn, Finset.mul_sum]
      have hinner : (∑ n : Fin N, S * (w n * z n)) = sobolevNormSq β u := by
        rw [sobolevNormSq_def]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        dsimp [w, z]
        have hlam_pos := dirichletEigenvalue_pos n.1
        calc S * ((dirichletEigenvalue n.1) ^ (β - 1) / S * (dirichletEigenvalue n.1 * (u n) ^ 2))
            = ((dirichletEigenvalue n.1) ^ (β - 1) * dirichletEigenvalue n.1) * (u n) ^ 2 := by
              field_simp [hS_pos.ne']
          _ = (dirichletEigenvalue n.1) ^ β * (u n) ^ 2 := by
              rw [← Real.rpow_add_one hlam_pos.ne', sub_add_cancel]
      rw [hinner, ← sobolevNorm_sq, ← Real.rpow_natCast (sobolevNorm β u) 2,
        ← Real.rpow_mul (sobolevNorm_nonneg β u)]
      congr 1; push_cast; ring
    have hR : S ^ (q / 2) * (∑ n : Fin N, w n * (z n) ^ (q / 2)) =
        S ^ (q / 2 - 1) *
          ∑ n : Fin N, (dirichletEigenvalue n.1) ^ (β - 1 + q / 2) * |u n| ^ q := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp [w, z]
      have hlam_pos := dirichletEigenvalue_pos n.1
      have hSq : S ^ (q / 2) * ((dirichletEigenvalue n.1) ^ (β - 1) / S) =
          S ^ (q / 2 - 1) * (dirichletEigenvalue n.1) ^ (β - 1) := by
        rw [Real.rpow_sub hS_pos, Real.rpow_one]
        ring
      have hzq : (dirichletEigenvalue n.1 * (u n) ^ 2) ^ (q / 2) =
          (dirichletEigenvalue n.1) ^ (q / 2) * |u n| ^ q := by
        rw [Real.mul_rpow hlam_pos.le (sq_nonneg (u n)), ← sq_abs (u n),
          ← Real.rpow_natCast |u n| 2, ← Real.rpow_mul (abs_nonneg (u n))]
        congr 2; push_cast; ring
      calc S ^ (q / 2) * ((dirichletEigenvalue n.1) ^ (β - 1) / S *
              (dirichletEigenvalue n.1 * (u n) ^ 2) ^ (q / 2))
          = (S ^ (q / 2) * ((dirichletEigenvalue n.1) ^ (β - 1) / S)) *
              (dirichletEigenvalue n.1 * (u n) ^ 2) ^ (q / 2) := by ring
        _ = S ^ (q / 2 - 1) *
              (((dirichletEigenvalue n.1) ^ (β - 1) * (dirichletEigenvalue n.1) ^ (q / 2)) *
                |u n| ^ q) := by
            rw [hSq, hzq]; ring
        _ = S ^ (q / 2 - 1) *
              ((dirichletEigenvalue n.1) ^ (β - 1 + q / 2) * |u n| ^ q) := by
            rw [← Real.rpow_add hlam_pos]
    rwa [hL, hR] at hmul

/-! ### 4. Conditional Gaussian Noise and Lemma 3.1 (eq. (3.2)) -/

/-- Stopped partial-sum martingale process on mode $n \in \mathrm{Fin}\,N$ associated with the
discrete stochastic convolution $W^N_j$ at horizon $j \in \mathbb{N}$ (Lemma 3.1 proof,
lines 423–425). -/
noncomputable def stochConvModeProcess (τ : ℝ) {N : ℕ} {Ω : Type*}
    (η : ℕ → Ω → GalerkinSpace N) (j : ℕ) (n : Fin N) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (min m j),
    ((1 + τ * dirichletEigenvalue n.1)⁻¹) ^ (j - k) * η k ω n

theorem stochConvModeProcess_def (τ : ℝ) {N : ℕ} {Ω : Type*}
    (η : ℕ → Ω → GalerkinSpace N) (j : ℕ) (n : Fin N) (m : ℕ) (ω : Ω) :
    stochConvModeProcess τ η j n m ω =
      ∑ k ∈ Finset.range (min m j),
        ((1 + τ * dirichletEigenvalue n.1)⁻¹) ^ (j - k) * η k ω n := by rfl

@[simp]
theorem stochConvModeProcess_zero (τ : ℝ) {N : ℕ} {Ω : Type*}
    (η : ℕ → Ω → GalerkinSpace N) (j : ℕ) (n : Fin N) (ω : Ω) :
    stochConvModeProcess τ η j n 0 ω = 0 := by
  simp [stochConvModeProcess_def]

@[simp]
theorem stochConvModeProcess_self (τ : ℝ) {N : ℕ} {Ω : Type*}
    (η : ℕ → Ω → GalerkinSpace N) (j : ℕ) (n : Fin N) (ω : Ω) :
    stochConvModeProcess τ η j n j ω =
      discreteStochConv τ (fun k ↦ η k ω) j n := by
  rw [stochConvModeProcess_def, min_self, discreteStochConv_apply]

/-- Quadratic variation of `stochConvModeProcess` at horizon $j \in \mathbb{N}$:
$[M^{(j, n)}]_j(\omega) = \sum_{k=0}^{j-1} (1 + \tau \lambda_n)^{-2(j-k)} (\eta_k(\omega)_n)^2$. -/
theorem quadraticVariation_stochConvModeProcess (τ : ℝ) {N : ℕ} {Ω : Type*}
    (η : ℕ → Ω → GalerkinSpace N) (j : ℕ) (n : Fin N) (ω : Ω) :
    quadraticVariation (stochConvModeProcess τ η j n) j ω =
      ∑ k ∈ Finset.range j,
        ((1 + τ * dirichletEigenvalue n.1)⁻¹) ^ (2 * (j - k)) * (η k ω n) ^ 2 := by
  rw [quadraticVariation_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : k < j := Finset.mem_range.mp hk
  have hmin1 : min (k + 1) j = k + 1 := min_eq_left hkj
  have hmin0 : min k j = k := min_eq_left hkj.le
  rw [stochConvModeProcess_def, stochConvModeProcess_def, hmin1, hmin0, Finset.sum_range_succ,
    add_sub_cancel_left, Real.norm_eq_abs, sq_abs, mul_pow, ← pow_mul, mul_comm (j - k) 2]

/-- Conditional Gaussian increment specification for the DIEG noise sequence
$\eta_j = \mathcal{P}_N G(X^N_j)\delta_j W$: $X^N$ is $\mathcal{F}$-adapted, $\eta_j$ is
$\mathcal{F}_{j+1}$-measurable, and conditional on $\mathcal{F}_j$, the law of $\eta_j$ is
$\mathcal{N}(0, \tau [\mathcal{P}_N G(X^N_j)][\mathcal{P}_N G(X^N_j)]^\top)$. -/
structure IsCondGaussianNoise (g : ℝ → ℝ) (τ : ℝ) {N : ℕ} {Ω : Type*}
    {m0 : MeasurableSpace Ω} (ℱ : Filtration ℕ m0)
    (X η : ℕ → Ω → GalerkinSpace N) (μ : Measure Ω) : Prop where
  adapted_X : Adapted ℱ X
  adapted_eta : ∀ j : ℕ, StronglyMeasurable[ℱ (j + 1)] (η j)
  lintegral_set_eq : ∀ (j : ℕ) {A : Set Ω}, MeasurableSet[ℱ j] A →
    ∀ {f : GalerkinSpace N → ℝ≥0∞}, Measurable f →
    ∫⁻ ω in A, f (η j ω) ∂μ =
      ∫⁻ ω in A,
        (∫⁻ z, f z ∂(multivariateGaussian 0 (τ • galerkinDiffusionCov g (X j ω)))) ∂μ

/-- Moment comparison constant
$((2 \lceil q / 2 \rceil - 1)!!)^{q / (2 \lceil q / 2 \rceil)} > 0$
bounding $\mathbb{E}[|Z|^q]$ for centered Gaussian $Z \sim \mathcal{N}(0, v)$ by $v^{q/2}$. -/
noncomputable def gaussianMomentBoundConst (q : ℝ) : ℝ :=
  ((2 * Nat.ceil (q / 2) - 1 : ℕ)‼ : ℝ) ^ (q / (2 * (Nat.ceil (q / 2) : ℝ)))

theorem gaussianMomentBoundConst_def (q : ℝ) :
    gaussianMomentBoundConst q =
      ((2 * Nat.ceil (q / 2) - 1 : ℕ)‼ : ℝ) ^ (q / (2 * (Nat.ceil (q / 2) : ℝ))) := by rfl

theorem gaussianMomentBoundConst_pos (q : ℝ) : 0 < gaussianMomentBoundConst q := by
  rw [gaussianMomentBoundConst_def]
  have hdf_pos : (0 : ℝ) < ((2 * Nat.ceil (q / 2) - 1 : ℕ)‼ : ℝ) := by
    exact_mod_cast Nat.doubleFactorial_pos (2 * Nat.ceil (q / 2) - 1)
  exact Real.rpow_pos_of_pos hdf_pos _

/-- Explicit uniform constant $C(q, \beta, K_6) > 0$ in Lemma 3.1 (eq. (3.2)), depending only on
$q, \beta, K_6$ and constructed from `MeasureTheory.discreteBdgConst`, `gaussianMomentBoundConst`,
and $\sum_{n=0}^\infty \lambda_n^{\beta - 1}$. -/
noncomputable def stochConvUniformConst (q β K₆ : ℝ) : ℝ :=
  discreteBdgConst q * gaussianMomentBoundConst q *
    (((1 / 2) * (K₆ ^ 2 + 1) * ∑' n : ℕ, (dirichletEigenvalue n) ^ (β - 1)) ^ (q / 2))

theorem stochConvUniformConst_def (q β K₆ : ℝ) :
    stochConvUniformConst q β K₆ =
      discreteBdgConst q * gaussianMomentBoundConst q *
        (((1 / 2) * (K₆ ^ 2 + 1) * ∑' n : ℕ, (dirichletEigenvalue n) ^ (β - 1)) ^ (q / 2)) := by
  rfl

theorem stochConvUniformConst_pos (q : ℝ) {β : ℝ} (hβ : β < 1 / 2) (K₆ : ℝ) :
    0 < stochConvUniformConst q β K₆ := by
  rw [stochConvUniformConst_def]
  have hbdg := discreteBdgConst_pos q
  have hgm := gaussianMomentBoundConst_pos q
  have htsumβ := tsum_dirichletEigenvalue_rpow_sub_one_pos hβ
  have hK : 0 < K₆ ^ 2 + 1 := by positivity
  positivity

private lemma stronglyMeasurable_eta_coord {g : ℝ → ℝ} {τ : ℝ} {N : ℕ}
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {X η : ℕ → Ω → GalerkinSpace N} {μ : Measure Ω}
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ) (k : ℕ) (n : Fin N) :
    StronglyMeasurable (fun ω ↦ η k ω n) :=
  (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) n).comp_stronglyMeasurable
    ((hnoise.adapted_eta k).mono (ℱ.le (k + 1)))

private lemma lintegral_set_eta_coord_eq {g : ℝ → ℝ} (hg : Continuous g) {τ : ℝ} (hτ : 0 ≤ τ)
    {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {X η : ℕ → Ω → GalerkinSpace N} {μ : Measure Ω}
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ) (k : ℕ) (n : Fin N)
    {A : Set Ω} (hA : MeasurableSet[ℱ k] A) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ ω in A, ψ (η k ω n) ∂μ =
      ∫⁻ ω in A, (∫⁻ y, ψ y ∂gaussianReal 0
        ((τ * galerkinDiffusionCov g (X k ω) n n).toNNReal)) ∂μ := by
  have hmeas_f : Measurable (fun z : GalerkinSpace N ↦ ψ (z n)) :=
    hψ.comp (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) n).measurable
  refine (hnoise.lintegral_set_eq k hA hmeas_f).trans (lintegral_congr fun ω ↦ ?_)
  have hS : (τ • galerkinDiffusionCov g (X k ω)).PosSemidef :=
    (posSemidef_galerkinDiffusionCov hg (X k ω)).smul hτ
  have hmp := measurePreserving_eval_multivariateGaussian hS
    (μ := (0 : GalerkinSpace N)) (i := n)
  have hcomp := hmp.lintegral_comp hψ
  rw [PiLp.zero_apply, Matrix.smul_apply, smul_eq_mul] at hcomp
  exact hcomp

private lemma lintegral_eta_coord_even_pow_le {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ}
    (hbou : HasBoundedDiffusion g K₆) {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ}
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {X η : ℕ → Ω → GalerkinSpace N} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ) (k : ℕ) (n : Fin N) (m₀ : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((η k ω n) ^ (2 * m₀)) ∂μ ≤
      ENNReal.ofReal ((τ * K₆ ^ 2) ^ m₀ * ((2 * m₀ - 1 : ℕ)‼ : ℝ)) := by
  rw [← setLIntegral_univ]
  have hmeas : Measurable (fun y : ℝ ↦ ENNReal.ofReal (y ^ (2 * m₀))) :=
    ENNReal.measurable_ofReal.comp (continuous_pow (2 * m₀)).measurable
  rw [lintegral_set_eta_coord_eq hg hτ hnoise k n MeasurableSet.univ hmeas, setLIntegral_univ]
  have hpt : ∀ ω,
      (∫⁻ y, ENNReal.ofReal (y ^ (2 * m₀))
        ∂gaussianReal 0 ((τ * galerkinDiffusionCov g (X k ω) n n).toNNReal)) ≤
      ENNReal.ofReal ((τ * K₆ ^ 2) ^ m₀ * ((2 * m₀ - 1 : ℕ)‼ : ℝ)) := fun ω ↦ by
    set v : ℝ≥0 := (τ * galerkinDiffusionCov g (X k ω) n n).toNNReal
    have hS_nn : 0 ≤ τ * galerkinDiffusionCov g (X k ω) n n := by
      have hS := (posSemidef_galerkinDiffusionCov hg (X k ω)).smul hτ
      simpa [Matrix.smul_apply, smul_eq_mul] using hS.diag_nonneg (i := n)
    have hv_le : (v : ℝ) ≤ τ * K₆ ^ 2 := by
      rw [Real.coe_toNNReal _ hS_nn]
      exact mul_le_mul_of_nonneg_left (galerkinDiffusionCov_diag_le hg hbou (X k ω) n) hτ
    rcases eq_or_ne m₀ 0 with rfl | hm₀
    · simp only [mul_zero, pow_zero, zero_tsub, Nat.doubleFactorial, Nat.cast_one, mul_one,
        ENNReal.ofReal_one, lintegral_const, measure_univ]
      exact le_rfl
    · have hmem : MemLp (id : ℝ → ℝ) ((2 * m₀ : ℕ) : ℝ≥0) (gaussianReal 0 v) :=
        memLp_id_gaussianReal _
      have hint_abs : Integrable (fun y : ℝ ↦ ‖y‖ ^ (2 * m₀)) (gaussianReal 0 v) :=
        hmem.integrable_norm_pow (by omega)
      have hint : Integrable (fun y : ℝ ↦ y ^ (2 * m₀)) (gaussianReal 0 v) := by
        refine hint_abs.congr (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]
      have hnn : ∀ y : ℝ, 0 ≤ y ^ (2 * m₀) := fun y ↦ by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg y) m₀
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]
      have hmom := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v m₀
      simp only [sub_zero] at hmom
      rw [hmom]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.2 hv_le m₀) (Nat.cast_nonneg _))
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

private lemma eLpNorm_eta_coord_two_mul_le {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ}
    (hbou : HasBoundedDiffusion g K₆) {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ}
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {X η : ℕ → Ω → GalerkinSpace N} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ) (k : ℕ) (n : Fin N)
    {m₀ : ℕ} (hm₀ : 1 ≤ m₀) :
    eLpNorm (fun ω ↦ η k ω n) ((2 * m₀ : ℕ) : ℝ≥0∞) μ ≤
      (ENNReal.ofReal ((τ * K₆ ^ 2) ^ m₀ * ((2 * m₀ - 1 : ℕ)‼ : ℝ))) ^
        (1 / (2 * (m₀ : ℝ))) := by
  let p : ℝ≥0∞ := ((2 * m₀ : ℕ) : ℝ≥0∞)
  have hp0 : p ≠ 0 := by
    dsimp [p]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hptop : p ≠ ∞ := ENNReal.natCast_ne_top _
  have hp_toReal : p.toReal = 2 * (m₀ : ℝ) := by
    dsimp [p]
    rw [ENNReal.toReal_natCast]
    push_cast
    ring
  have hsm : AEStronglyMeasurable (fun ω ↦ η k ω n) μ :=
    (stronglyMeasurable_eta_coord hnoise k n).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hsm, hp_toReal]
  have hrew : (fun ω ↦ ‖η k ω n‖ₑ ^ (2 * (m₀ : ℝ))) =
      fun ω ↦ ENNReal.ofReal ((η k ω n) ^ (2 * m₀)) := by
    ext ω
    rw [Real.eNorm_eq_ofReal_abs, show (2 * (m₀ : ℝ)) = ((2 * m₀ : ℕ) : ℝ) by push_cast; ring,
      ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _), pow_mul, sq_abs, ← pow_mul]
  rw [hrew]
  exact ENNReal.rpow_le_rpow (lintegral_eta_coord_even_pow_le hg hbou hτ hnoise k n m₀)
    (by positivity)

private lemma memLp_eta_coord_two_mul {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ}
    (hbou : HasBoundedDiffusion g K₆) {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ}
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {X η : ℕ → Ω → GalerkinSpace N} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ) (k : ℕ) (n : Fin N)
    {m₀ : ℕ} (hm₀ : 1 ≤ m₀) :
    MemLp (fun ω ↦ η k ω n) ((2 * m₀ : ℕ) : ℝ≥0∞) μ :=
  lt_of_le_of_lt (eLpNorm_eta_coord_two_mul_le hg hbou hτ hnoise k n hm₀)
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)

private lemma memLp_eta_coord {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ}
    (hbou : HasBoundedDiffusion g K₆) {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ}
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {X η : ℕ → Ω → GalerkinSpace N} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ) (k : ℕ) (n : Fin N)
    {r : ℝ} (_hr : 0 ≤ r) :
    MemLp (fun ω ↦ η k ω n) (ENNReal.ofReal r) μ := by
  let m₀ : ℕ := max 1 (Nat.ceil (r / 2))
  have hm₀ : 1 ≤ m₀ := le_max_left 1 _
  have hr_le : r ≤ ((2 * m₀ : ℕ) : ℝ) := by
    have hceil : r / 2 ≤ (Nat.ceil (r / 2) : ℝ) := Nat.le_ceil (r / 2)
    have hmax : (Nat.ceil (r / 2) : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast le_max_right 1 _
    push_cast
    linarith
  have hle : ENNReal.ofReal r ≤ ((2 * m₀ : ℕ) : ℝ≥0∞) := by
    calc ENNReal.ofReal r ≤ ENNReal.ofReal ((2 * m₀ : ℕ) : ℝ) := ENNReal.ofReal_le_ofReal hr_le
      _ = ((2 * m₀ : ℕ) : ℝ≥0∞) := ENNReal.ofReal_natCast (2 * m₀)
  exact (memLp_eta_coord_two_mul hg hbou hτ hnoise k n hm₀).mono_exponent hle

private lemma integrable_eta_coord {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ}
    (hbou : HasBoundedDiffusion g K₆) {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ}
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {X η : ℕ → Ω → GalerkinSpace N} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ) (k : ℕ) (n : Fin N) :
    Integrable (fun ω ↦ η k ω n) μ := by
  have hmem := memLp_eta_coord hg hbou hτ hnoise k n zero_le_one
  rw [ENNReal.ofReal_one] at hmem
  exact memLp_one_iff_integrable.mp hmem

private lemma integral_eta_coord_sq_le {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ}
    (hbou : HasBoundedDiffusion g K₆) {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ}
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {X η : ℕ → Ω → GalerkinSpace N} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ) (k : ℕ) (n : Fin N) :
    ∫ ω, (η k ω n) ^ 2 ∂μ ≤ τ * K₆ ^ 2 := by
  have hmem2 : MemLp (fun ω ↦ η k ω n) 2 μ := by
    simpa using memLp_eta_coord_two_mul hg hbou hτ hnoise k n (m₀ := 1) le_rfl
  have hint : Integrable (fun ω ↦ (η k ω n) ^ 2) μ := hmem2.integrable_sq
  have hlin := lintegral_eta_coord_even_pow_le hg hbou hτ hnoise k n 1
  simp only [mul_one, pow_one, show (2 * 1 - 1 : ℕ) = 1 from rfl,
    Nat.doubleFactorial, Nat.cast_one] at hlin
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω ↦ sq_nonneg _)] at hlin
  have hτK_nn : 0 ≤ τ * K₆ ^ 2 := mul_nonneg hτ (sq_nonneg K₆)
  exact (ENNReal.ofReal_le_ofReal_iff hτK_nn).mp hlin

private lemma integral_eta_coord_abs_rpow_le {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ}
    (hbou : HasBoundedDiffusion g K₆) {τ : ℝ} (hτ : 0 ≤ τ) {q : ℝ} (hq : 2 ≤ q) {N : ℕ}
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {X η : ℕ → Ω → GalerkinSpace N} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ) (k : ℕ) (n : Fin N) :
    ∫ ω, |η k ω n| ^ q ∂μ ≤ (τ * K₆ ^ 2) ^ (q / 2) * gaussianMomentBoundConst q := by
  let m₀ : ℕ := Nat.ceil (q / 2)
  have hm₀ : 1 ≤ m₀ := Nat.one_le_ceil_iff.mpr (by linarith)
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀
  have hq0 : 0 < q := by linarith
  have hq_le : q ≤ ((2 * m₀ : ℕ) : ℝ) := by
    have hceil : q / 2 ≤ (m₀ : ℝ) := Nat.le_ceil (q / 2)
    push_cast
    linarith
  have hp_le : ENNReal.ofReal q ≤ ((2 * m₀ : ℕ) : ℝ≥0∞) := by
    calc ENNReal.ofReal q ≤ ENNReal.ofReal ((2 * m₀ : ℕ) : ℝ) := ENNReal.ofReal_le_ofReal hq_le
      _ = ((2 * m₀ : ℕ) : ℝ≥0∞) := ENNReal.ofReal_natCast (2 * m₀)
  have heLp_cmp : eLpNorm (fun ω ↦ η k ω n) (ENNReal.ofReal q) μ ≤
      eLpNorm (fun ω ↦ η k ω n) ((2 * m₀ : ℕ) : ℝ≥0∞) μ :=
    eLpNorm_le_eLpNorm_of_exponent_le hp_le
  have heLp_ub := heLp_cmp.trans (eLpNorm_eta_coord_two_mul_le hg hbou hτ hnoise k n hm₀)
  have hpow := ENNReal.rpow_le_rpow heLp_ub hq0.le
  have hp0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq0
  have hptop : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have hsm : AEStronglyMeasurable (fun ω ↦ η k ω n) μ :=
    (stronglyMeasurable_eta_coord hnoise k n).aestronglyMeasurable
  have hlhs : (eLpNorm (fun ω ↦ η k ω n) (ENNReal.ofReal q) μ) ^ q =
      ∫⁻ ω, ENNReal.ofReal (|η k ω n| ^ q) ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hsm,
      ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
      ENNReal.rpow_one]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
  have hmemq : MemLp (fun ω ↦ η k ω n) (ENNReal.ofReal q) μ :=
    memLp_eta_coord hg hbou hτ hnoise k n hq0.le
  have hint_q : Integrable (fun ω ↦ |η k ω n| ^ q) μ := by
    have h1 := hmemq.integrable_norm_rpow hp0 hptop
    simpa [ENNReal.toReal_ofReal hq0.le, Real.norm_eq_abs] using h1
  have hlin_lhs : (eLpNorm (fun ω ↦ η k ω n) (ENNReal.ofReal q) μ) ^ q =
      ENNReal.ofReal (∫ ω, |η k ω n| ^ q ∂μ) := by
    rw [hlhs, ofReal_integral_eq_lintegral_ofReal hint_q
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (abs_nonneg _) q)]
  have hτK_nn : 0 ≤ τ * K₆ ^ 2 := mul_nonneg hτ (sq_nonneg K₆)
  have hdf_nn : 0 ≤ ((2 * m₀ - 1 : ℕ)‼ : ℝ) := Nat.cast_nonneg _
  have hrhs_eq : ((ENNReal.ofReal ((τ * K₆ ^ 2) ^ m₀ * ((2 * m₀ - 1 : ℕ)‼ : ℝ))) ^
        (1 / (2 * (m₀ : ℝ)))) ^ q =
      ENNReal.ofReal ((τ * K₆ ^ 2) ^ (q / 2) * gaussianMomentBoundConst q) := by
    have hbase_nn : 0 ≤ (τ * K₆ ^ 2) ^ m₀ * ((2 * m₀ - 1 : ℕ)‼ : ℝ) :=
      mul_nonneg (pow_nonneg hτK_nn m₀) hdf_nn
    rw [← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg hbase_nn (by positivity)]
    congr 1
    rw [one_div_mul_eq_div, Real.mul_rpow (pow_nonneg hτK_nn m₀) hdf_nn,
      ← Real.rpow_natCast (τ * K₆ ^ 2) m₀, ← Real.rpow_mul hτK_nn, gaussianMomentBoundConst_def]
    congr 1
    congr 1
    field_simp [hm₀_pos.ne']
  rw [hlin_lhs, hrhs_eq] at hpow
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.rpow_nonneg hτK_nn _) (gaussianMomentBoundConst_pos q).le)).mp hpow

/-- Conditional expectation of each noise coordinate $\eta_k(\cdot)_n$ given $\mathcal{F}_k$
vanishes almost surely under `IsCondGaussianNoise`. -/
theorem condExp_coord_noise_eq_zero {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ}
    (hbou : HasBoundedDiffusion g K₆) {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ}
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {X η : ℕ → Ω → GalerkinSpace N} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ) (k : ℕ) (n : Fin N) :
    μ[fun ω ↦ η k ω n | ℱ k] =ᵐ[μ] 0 := by
  have hint : Integrable (fun ω ↦ η k ω n) μ :=
    integrable_eta_coord hg hbou hτ hnoise k n
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) hint
    (fun s _ _ ↦ (integrable_zero _ _ _).integrableOn)
    (fun s hs _ ↦ ?_) aestronglyMeasurable_const).symm
  simp only [Pi.zero_apply, integral_zero]
  have hpos_int : Integrable (fun ω ↦ max (η k ω n) 0) μ :=
    hint.pos_part
  have hneg_int : Integrable (fun ω ↦ max (-(η k ω n)) 0) μ :=
    hint.neg.pos_part
  have hlin_pos : ∫⁻ ω in s, ENNReal.ofReal (max (η k ω n) 0) ∂μ =
      ∫⁻ ω in s, (∫⁻ y, ENNReal.ofReal (max y 0)
        ∂gaussianReal 0 ((τ * galerkinDiffusionCov g (X k ω) n n).toNNReal)) ∂μ :=
    lintegral_set_eta_coord_eq hg hτ hnoise k n hs
      (ENNReal.measurable_ofReal.comp (continuous_id.max continuous_const).measurable)
  have hlin_neg : ∫⁻ ω in s, ENNReal.ofReal (max (-(η k ω n)) 0) ∂μ =
      ∫⁻ ω in s, (∫⁻ y, ENNReal.ofReal (max (-y) 0)
        ∂gaussianReal 0 ((τ * galerkinDiffusionCov g (X k ω) n n).toNNReal)) ∂μ :=
    lintegral_set_eta_coord_eq hg hτ hnoise k n hs
      (ENNReal.measurable_ofReal.comp (continuous_neg.max continuous_const).measurable)
  have hgauss_symm : ∀ v : ℝ≥0,
      ∫⁻ y, ENNReal.ofReal (max (-y) 0) ∂(gaussianReal 0 v) =
      ∫⁻ y, ENNReal.ofReal (max y 0) ∂(gaussianReal 0 v) := fun v ↦ by
    have hmap : (gaussianReal 0 v).map (fun y : ℝ ↦ -y) = gaussianReal 0 v := by
      simpa using (gaussianReal_map_neg (μ := 0) (v := v))
    have hmeas_pos : Measurable (fun y : ℝ ↦ ENNReal.ofReal (max y 0)) :=
      ENNReal.measurable_ofReal.comp (continuous_id.max continuous_const).measurable
    calc ∫⁻ y, ENNReal.ofReal (max (-y) 0) ∂(gaussianReal 0 v)
        = ∫⁻ y, ENNReal.ofReal (max y 0) ∂((gaussianReal 0 v).map (fun y : ℝ ↦ -y)) :=
          (lintegral_map hmeas_pos measurable_neg).symm
      _ = ∫⁻ y, ENNReal.ofReal (max y 0) ∂(gaussianReal 0 v) := by rw [hmap]
  have hlin_eq : ∫⁻ ω in s, ENNReal.ofReal (max (η k ω n) 0) ∂μ =
      ∫⁻ ω in s, ENNReal.ofReal (max (-(η k ω n)) 0) ∂μ := by
    rw [hlin_pos, hlin_neg]
    refine setLIntegral_congr_fun (ℱ.le k s hs) fun ω _ ↦ (hgauss_symm _).symm
  have hint_pos_eq : ENNReal.ofReal (∫ ω in s, max (η k ω n) 0 ∂μ) =
      ENNReal.ofReal (∫ ω in s, max (-(η k ω n)) 0 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hpos_int.integrableOn
        (Eventually.of_forall fun ω ↦ le_max_right _ _),
      ofReal_integral_eq_lintegral_ofReal hneg_int.integrableOn
        (Eventually.of_forall fun ω ↦ le_max_right _ _)]
    exact hlin_eq
  have hset_eq : ∫ ω in s, max (η k ω n) 0 ∂μ = ∫ ω in s, max (-(η k ω n)) 0 ∂μ :=
    (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg (ℱ.le k s hs) fun ω _ ↦ le_max_right _ _)
      (setIntegral_nonneg (ℱ.le k s hs) fun ω _ ↦ le_max_right _ _)).mp hint_pos_eq
  have hsplit : (fun ω ↦ η k ω n) =
      fun ω ↦ max (η k ω n) 0 - max (-(η k ω n)) 0 := by
    ext ω
    exact (max_zero_sub_max_neg_zero_eq_self _).symm
  rw [hsplit, integral_sub hpos_int.integrableOn hneg_int.integrableOn, hset_eq, sub_self]

/-- The stopped mode partial-sum process `stochConvModeProcess τ η j n` is a martingale with
respect to `ℱ` and `μ` under `IsCondGaussianNoise`. -/
theorem martingale_stochConvModeProcess {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ}
    (hbou : HasBoundedDiffusion g K₆) {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ}
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {X η : ℕ → Ω → GalerkinSpace N} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ) (j : ℕ) (n : Fin N) :
    Martingale (stochConvModeProcess τ η j n) ℱ μ := by
  let c : ℕ → ℝ := fun k ↦ ((1 + τ * dirichletEigenvalue n.1)⁻¹) ^ (j - k)
  have hadp : StronglyAdapted ℱ (stochConvModeProcess τ η j n) := fun m ↦ by
    change StronglyMeasurable[ℱ m]
      (fun ω ↦ ∑ k ∈ Finset.range (min m j), c k * η k ω n)
    refine Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ ?_
    have hkm : k < m := (Finset.mem_range.mp hk).trans_le (min_le_left m j)
    have hmeas_k : StronglyMeasurable[ℱ m] (fun ω ↦ η k ω n) :=
      (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) n).comp_stronglyMeasurable
        ((hnoise.adapted_eta k).mono (ℱ.mono hkm))
    exact hmeas_k.const_mul (c k)
  have hint : ∀ m : ℕ, Integrable (stochConvModeProcess τ η j n m) μ := fun m ↦ by
    change Integrable (fun ω ↦ ∑ k ∈ Finset.range (min m j), c k * η k ω n) μ
    exact integrable_finsetSum _ fun k _ ↦
      (integrable_eta_coord hg hbou hτ hnoise k n).const_mul (c k)
  refine martingale_nat hadp hint fun m ↦ ?_
  by_cases hm : m < j
  · have hmin1 : min (m + 1) j = m + 1 := min_eq_left hm
    have hmin0 : min m j = m := min_eq_left hm.le
    have hsucc_eq : stochConvModeProcess τ η j n (m + 1) =
        stochConvModeProcess τ η j n m + fun ω ↦ c m * η m ω n := by
      ext ω
      simp only [stochConvModeProcess_def, hmin1, hmin0, Finset.sum_range_succ, Pi.add_apply]
      rfl
    have hterm_int : Integrable (fun ω ↦ c m * η m ω n) μ :=
      (integrable_eta_coord hg hbou hτ hnoise m n).const_mul (c m)
    have hce_add := condExp_add (hint m) hterm_int (ℱ m)
    have hce_m := condExp_of_stronglyMeasurable (ℱ.le m) (hadp m) (hint m)
    have hce_term : μ[fun ω ↦ c m * η m ω n | ℱ m] =ᵐ[μ] 0 := by
      have hsm : μ[c m • fun ω ↦ η m ω n | ℱ m] =ᵐ[μ] c m • μ[fun ω ↦ η m ω n | ℱ m] :=
        condExp_smul (c m) (fun ω ↦ η m ω n) (ℱ m)
      have hz := condExp_coord_noise_eq_zero hg hbou hτ hnoise m n
      filter_upwards [hsm, hz] with ω h1 h2
      change μ[fun ω' ↦ c m * η m ω' n | ℱ m] ω = 0
      rw [show (fun ω' ↦ c m * η m ω' n) = c m • fun ω' ↦ η m ω' n from rfl, h1]
      simp [h2]
    filter_upwards [hce_add, hce_term] with ω ha ht
    rw [hsucc_eq, ha, Pi.add_apply, hce_m, ht]
    simp
  · have hm_ge : j ≤ m := not_lt.mp hm
    have hmin1 : min (m + 1) j = j := min_eq_right (hm_ge.trans (Nat.le_succ m))
    have hmin0 : min m j = j := min_eq_right hm_ge
    have heq : stochConvModeProcess τ η j n (m + 1) = stochConvModeProcess τ η j n m := by
      ext ω
      simp only [stochConvModeProcess_def, hmin1, hmin0]
    rw [heq]
    exact (condExp_of_stronglyMeasurable (ℱ.le m) (hadp m) (hint m)).symm.eventuallyEq

private lemma memLp_stochConvModeProcess {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ}
    (hbou : HasBoundedDiffusion g K₆) {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ}
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {X η : ℕ → Ω → GalerkinSpace N} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ) (j : ℕ) (n : Fin N) (m : ℕ)
    {r : ℝ} (hr : 0 ≤ r) :
    MemLp (stochConvModeProcess τ η j n m) (ENNReal.ofReal r) μ := by
  change MemLp (fun ω ↦ ∑ k ∈ Finset.range (min m j),
    ((1 + τ * dirichletEigenvalue n.1)⁻¹) ^ (j - k) * η k ω n) (ENNReal.ofReal r) μ
  refine memLp_finsetSum _ fun k _ ↦ ?_
  exact (memLp_eta_coord hg hbou hτ hnoise k n hr).const_mul _

/-- $L^r(\mu)$ membership for each coordinate $(W^N_j)_n$ of the discrete stochastic convolution
under `IsCondGaussianNoise` for all $r \ge 0$. -/
theorem memLp_discreteStochConv_coord {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ}
    (hbou : HasBoundedDiffusion g K₆) {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ}
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {X η : ℕ → Ω → GalerkinSpace N} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ) (j : ℕ) (n : Fin N)
    {r : ℝ} (hr : 0 ≤ r) :
    MemLp (fun ω ↦ discreteStochConv τ (fun k ↦ η k ω) j n) (ENNReal.ofReal r) μ := by
  have heq : (fun ω ↦ discreteStochConv τ (fun k ↦ η k ω) j n) =
      stochConvModeProcess τ η j n j :=
    funext fun ω ↦ (stochConvModeProcess_self τ η j n ω).symm
  rw [heq]
  exact memLp_stochConvModeProcess hg hbou hτ hnoise j n j hr

private lemma continuous_diegSemigroup (τ : ℝ) (N : ℕ) :
    Continuous (diegSemigroup τ (N := N)) := by
  have hfn : diegSemigroup τ (N := N) =
      fun u : GalerkinSpace N ↦
        WithLp.toLp 2 fun k : Fin N ↦ (1 + τ * dirichletEigenvalue k.1)⁻¹ * u k := by
    ext u : 1
    exact diegSemigroup_def τ u
  rw [hfn]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
  exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) k)

private lemma stronglyMeasurable_discreteStochConv {g : ℝ → ℝ} {τ : ℝ} {N : ℕ}
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {X η : ℕ → Ω → GalerkinSpace N} {μ : Measure Ω}
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ) (j : ℕ) :
    StronglyMeasurable (fun ω ↦ discreteStochConv τ (fun k ↦ η k ω) j) := by
  induction j with
  | zero =>
    simp only [discreteStochConv_zero]
    exact stronglyMeasurable_const
  | succ j ih =>
    simp only [discreteStochConv_succ]
    have hη : StronglyMeasurable (η j) := (hnoise.adapted_eta j).mono (ℱ.le (j + 1))
    exact (continuous_diegSemigroup τ N).comp_stronglyMeasurable (ih.add hη)

private lemma norm_galerkinSpace_le_sum {N : ℕ} (u : GalerkinSpace N) :
    ‖u‖ ≤ ∑ n : Fin N, ‖u n‖ := by
  have hsum_sq_le : ∀ (s : Finset (Fin N)) (a : Fin N → ℝ),
      (∀ n ∈ s, 0 ≤ a n) → ∑ n ∈ s, (a n) ^ 2 ≤ (∑ n ∈ s, a n) ^ 2 := by
    classical
    intro s a ha
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, add_sq]
      have hx_nn : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
      have hs_nn : 0 ≤ ∑ n ∈ s, a n :=
        Finset.sum_nonneg fun n hn ↦ ha n (Finset.mem_insert_of_mem hn)
      have hih := ih fun n hn ↦ ha n (Finset.mem_insert_of_mem hn)
      nlinarith
  have hsq : ‖u‖ ^ 2 ≤ (∑ n : Fin N, ‖u n‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact hsum_sq_le Finset.univ (fun n ↦ ‖u n‖) fun n _ ↦ norm_nonneg _
  have hrhs : 0 ≤ ∑ n : Fin N, ‖u n‖ := Finset.sum_nonneg fun n _ ↦ norm_nonneg _
  nlinarith [norm_nonneg u]

/-- $L^r(\mu)$ membership for the discrete stochastic convolution $W^N_j \in V_N$ under
`IsCondGaussianNoise` for all $r \ge 0$. -/
theorem memLp_discreteStochConv {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ}
    (hbou : HasBoundedDiffusion g K₆) {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ}
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {X η : ℕ → Ω → GalerkinSpace N} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ) (j : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    MemLp (fun ω ↦ discreteStochConv τ (fun k ↦ η k ω) j) (ENNReal.ofReal r) μ := by
  have hg_mem : MemLp (fun ω ↦ ∑ n : Fin N, ‖discreteStochConv τ (fun k ↦ η k ω) j n‖)
      (ENNReal.ofReal r) μ := by
    refine memLp_finsetSum _ fun n _ ↦ ?_
    have hcoord := memLp_discreteStochConv_coord hg hbou hτ hnoise j n hr
    rw [MemLp, eLpNorm_norm _ hcoord.aestronglyMeasurable]
    exact hcoord
  have h_asm : AEStronglyMeasurable (fun ω ↦ discreteStochConv τ (fun k ↦ η k ω) j) μ :=
    (stronglyMeasurable_discreteStochConv hnoise j).aestronglyMeasurable
  exact hg_mem.mono' h_asm (Eventually.of_forall fun ω ↦ norm_galerkinSpace_le_sum _)

/-- $L^r(\mu)$ membership for each noise increment $\eta_k \in V_N$ under
`IsCondGaussianNoise` for all $r \ge 0$. -/
theorem memLp_eta {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ}
    (hbou : HasBoundedDiffusion g K₆) {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ}
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {X η : ℕ → Ω → GalerkinSpace N} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ) (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    MemLp (η k) (ENNReal.ofReal r) μ := by
  have hg_mem : MemLp (fun ω ↦ ∑ n : Fin N, ‖η k ω n‖) (ENNReal.ofReal r) μ := by
    refine memLp_finsetSum _ fun n _ ↦ ?_
    have hcoord := memLp_eta_coord hg hbou hτ hnoise k n hr
    rw [MemLp, eLpNorm_norm _ hcoord.aestronglyMeasurable]
    exact hcoord
  have h_asm : AEStronglyMeasurable (η k) μ :=
    ((hnoise.adapted_eta k).mono (ℱ.le (k + 1))).aestronglyMeasurable
  exact hg_mem.mono' h_asm (Eventually.of_forall fun ω ↦ norm_galerkinSpace_le_sum _)

/-- $L^2(\mu)$-integrability of $\|W^N_j\|^2$ under `IsCondGaussianNoise`. -/
theorem integrable_norm_sq_discreteStochConv {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ}
    (hbou : HasBoundedDiffusion g K₆) {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ}
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {X η : ℕ → Ω → GalerkinSpace N} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ) (j : ℕ) :
    Integrable (fun ω ↦ ‖discreteStochConv τ (fun k ↦ η k ω) j‖ ^ 2) μ := by
  have hmem2 : MemLp (fun ω ↦ discreteStochConv τ (fun k ↦ η k ω) j) 2 μ := by
    simpa using memLp_discreteStochConv hg hbou hτ hnoise j (by norm_num : (0 : ℝ) ≤ 2)
  exact (memLp_two_iff_integrable_sq_norm hmem2.aestronglyMeasurable).mp hmem2

/-- $L^q(\mu)$-integrability of $\|W^N_j\|_0^q = \|W^N_j\|^q$ for $q > 0$ under
`IsCondGaussianNoise`. -/
theorem integrable_sobolevNorm_zero_rpow_discreteStochConv {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ}
    (hbou : HasBoundedDiffusion g K₆) {τ : ℝ} (hτ : 0 ≤ τ) {q : ℝ} (hq : 0 < q) {N : ℕ}
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {X η : ℕ → Ω → GalerkinSpace N} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ) (j : ℕ) :
    Integrable (fun ω ↦ (sobolevNorm 0 (discreteStochConv τ (fun k ↦ η k ω) j)) ^ q) μ := by
  simp_rw [sobolevNorm_zero_exp]
  have hmem := memLp_discreteStochConv hg hbou hτ hnoise j hq.le
  have hp0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  have hptop : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  simpa [ENNReal.toReal_ofReal hq.le] using hmem.integrable_norm_rpow hp0 hptop

/-- Integrability of the spatial $L^q(0, 1)$ norm $\|W^N_j\|_{L^q(0, 1)}^q$ for $q > 0$ under
`IsCondGaussianNoise`. -/
theorem integrable_spatialLqNormPow_discreteStochConv {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ}
    (hbou : HasBoundedDiffusion g K₆) {τ : ℝ} (hτ : 0 ≤ τ) {q : ℝ} (hq : 0 < q) {N : ℕ}
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {X η : ℕ → Ω → GalerkinSpace N} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ) (j : ℕ) :
    Integrable (fun ω ↦ spatialLqNormPow q (discreteStochConv τ (fun k ↦ η k ω) j)) μ := by
  have hsob := integrable_sobolevNorm_zero_rpow_discreteStochConv hg hbou hτ hq hnoise j
  have hW_asm : AEStronglyMeasurable (fun ω ↦ discreteStochConv τ (fun k ↦ η k ω) j) μ :=
    (memLp_discreteStochConv hg hbou hτ hnoise j hq.le).aestronglyMeasurable
  have h_asm : AEStronglyMeasurable
      (fun ω ↦ spatialLqNormPow q (discreteStochConv τ (fun k ↦ η k ω) j)) μ :=
    (continuous_spatialLqNormPow hq.le N).comp_aestronglyMeasurable hW_asm
  refine (hsob.const_mul ((2 * (N : ℝ)) ^ (q / 2))).mono' h_asm (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (spatialLqNormPow_nonneg q _)]
  exact spatialLqNormPow_le_sobolevNorm_zero_exp_rpow hq.le _

private lemma integral_quadraticVariation_stochConvModeProcess_rpow_le
    {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ} (hbou : HasBoundedDiffusion g K₆)
    {τ : ℝ} (hτ : 0 < τ) {q : ℝ} (hq : 2 ≤ q) {N : ℕ}
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {X η : ℕ → Ω → GalerkinSpace N} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ) (j : ℕ) (n : Fin N) :
    Integrable (fun ω ↦ quadraticVariation (stochConvModeProcess τ η j n) j ω ^ (q / 2)) μ ∧
      ∫ ω, quadraticVariation (stochConvModeProcess τ η j n) j ω ^ (q / 2) ∂μ ≤
        gaussianMomentBoundConst q * (τ * K₆ ^ 2 *
          ∑ k ∈ Finset.range j, ((1 + τ * dirichletEigenvalue n.1)⁻¹) ^ (2 * (j - k))) ^
            (q / 2) := by
  let c : ℕ → ℝ := fun k ↦ ((1 + τ * dirichletEigenvalue n.1)⁻¹) ^ (2 * (j - k))
  let f : ℕ → Ω → ℝ := fun k ω ↦ c k * (η k ω n) ^ 2
  have hc_nn : ∀ k, 0 ≤ c k := fun k ↦
    pow_nonneg (inv_nonneg.mpr (one_add_mul_dirichletEigenvalue_pos hτ.le n.1).le) _
  have hqv_eq : (fun ω ↦ quadraticVariation (stochConvModeProcess τ η j n) j ω) =
      ∑ k ∈ Finset.range j, f k := by
    ext ω
    rw [quadraticVariation_stochConvModeProcess, Finset.sum_apply]
  let p : ℝ≥0∞ := ENNReal.ofReal (q / 2)
  have hq2_pos : 0 < q / 2 := by linarith
  have hq0 : 0 < q := by linarith
  have hp1 : 1 ≤ p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hp0 : p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq2_pos
  have hptop : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : p.toReal = q / 2 := ENNReal.toReal_ofReal hq2_pos.le
  have hterm_mem : ∀ k : ℕ, MemLp (f k) p μ := fun k ↦ by
    have hsm : StronglyMeasurable (f k) :=
      ((stronglyMeasurable_eta_coord hnoise k n).pow 2).const_mul (c k)
    have hmem_sq : MemLp (fun ω ↦ (η k ω n) ^ 2) p μ := by
      have hq_mem := memLp_eta_coord hg hbou hτ.le hnoise k n hq0.le
      have hint_q : Integrable (fun ω ↦ |η k ω n| ^ q) μ := by
        simpa [ENNReal.toReal_ofReal hq0.le, Real.norm_eq_abs] using
          hq_mem.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top
      refine (integrable_norm_rpow_iff
        ((stronglyMeasurable_eta_coord hnoise k n).pow 2).aestronglyMeasurable hp0 hptop).mp ?_
      rw [hp_toReal]
      refine hint_q.congr (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [Pi.pow_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (η k ω n)), ← sq_abs,
        ← Real.rpow_natCast |η k ω n| 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 1
      push_cast
      ring
    exact hmem_sq.const_mul (c k)
  have hqv_mem : MemLp (fun ω ↦ quadraticVariation (stochConvModeProcess τ η j n) j ω) p μ := by
    rw [hqv_eq]
    exact memLp_finsetSum' (Finset.range j) fun k _ ↦ hterm_mem k
  have hqv_int : Integrable
      (fun ω ↦ quadraticVariation (stochConvModeProcess τ η j n) j ω ^ (q / 2)) μ := by
    have h1 := hqv_mem.integrable_norm_rpow hp0 hptop
    rw [hp_toReal] at h1
    refine h1.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (quadraticVariation_nonneg _ _ _)]
  refine ⟨hqv_int, ?_⟩
  let B : ℝ := ((τ * K₆ ^ 2) ^ (q / 2) * gaussianMomentBoundConst q) ^ (1 / (q / 2))
  have hτK_nn : 0 ≤ τ * K₆ ^ 2 := mul_nonneg hτ.le (sq_nonneg K₆)
  have hgm_pos := gaussianMomentBoundConst_pos q
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (by positivity) _
  have hB_pow : B ^ (q / 2) = (τ * K₆ ^ 2) ^ (q / 2) * gaussianMomentBoundConst q := by
    dsimp [B]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq2_pos.ne', Real.rpow_one]
  have hsq_eLp : ∀ k : ℕ, eLpNorm (fun ω ↦ (η k ω n) ^ 2) p μ ≤ ENNReal.ofReal B := fun k ↦ by
    have hsm_sq : AEStronglyMeasurable (fun ω ↦ (η k ω n) ^ 2) μ :=
      ((stronglyMeasurable_eta_coord hnoise k n).pow 2).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hsm_sq, hp_toReal]
    have hlin_rew : (∫⁻ ω, ‖(η k ω n) ^ 2‖ₑ ^ (q / 2) ∂μ) =
        ∫⁻ ω, ENNReal.ofReal (|η k ω n| ^ q) ∂μ := by
      refine lintegral_congr fun ω ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) hq2_pos.le, ← sq_abs,
        ← Real.rpow_natCast |η k ω n| 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 2
      push_cast
      ring
    rw [hlin_rew]
    have hmom_int := integral_eta_coord_abs_rpow_le hg hbou hτ.le hq hnoise k n
    have hq_mem := memLp_eta_coord hg hbou hτ.le hnoise k n hq0.le
    have hint_q : Integrable (fun ω ↦ |η k ω n| ^ q) μ := by
      simpa [ENNReal.toReal_ofReal hq0.le, Real.norm_eq_abs] using
        hq_mem.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top
    rw [← ofReal_integral_eq_lintegral_ofReal hint_q
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (abs_nonneg _) q)]
    have hlin_le : ENNReal.ofReal (∫ ω, |η k ω n| ^ q ∂μ) ≤
        ENNReal.ofReal ((τ * K₆ ^ 2) ^ (q / 2) * gaussianMomentBoundConst q) :=
      ENNReal.ofReal_le_ofReal hmom_int
    calc (ENNReal.ofReal (∫ ω, |η k ω n| ^ q ∂μ)) ^ (1 / (q / 2))
        ≤ (ENNReal.ofReal ((τ * K₆ ^ 2) ^ (q / 2) * gaussianMomentBoundConst q)) ^
            (1 / (q / 2)) :=
          ENNReal.rpow_le_rpow hlin_le (by positivity)
      _ = ENNReal.ofReal B := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  have heLp_sum : eLpNorm (∑ k ∈ Finset.range j, f k) p μ ≤
      ENNReal.ofReal ((∑ k ∈ Finset.range j, c k) * B) := by
    have htri := eLpNorm_sum_le (f := f) (s := Finset.range j) (μ := μ) hp1
    refine htri.trans ?_
    have hterm_le : ∀ k : ℕ, eLpNorm (f k) p μ ≤ ENNReal.ofReal (c k * B) := fun k ↦ by
      have hsmul : f k = c k • fun ω ↦ (η k ω n) ^ 2 := rfl
      rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hc_nn k),
        ENNReal.ofReal_mul (hc_nn k)]
      exact mul_le_mul_of_nonneg_left (hsq_eLp k) (by positivity)
    calc ∑ k ∈ Finset.range j, eLpNorm (f k) p μ
        ≤ ∑ k ∈ Finset.range j, ENNReal.ofReal (c k * B) := Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ = ENNReal.ofReal (∑ k ∈ Finset.range j, c k * B) :=
          (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (hc_nn k) hB_nn).symm
      _ = ENNReal.ofReal ((∑ k ∈ Finset.range j, c k) * B) := by rw [Finset.sum_mul]
  have hrpow_le := ENNReal.rpow_le_rpow heLp_sum hq2_pos.le
  have hlhs_eq : (eLpNorm (∑ k ∈ Finset.range j, f k) p μ) ^ (q / 2) =
      ENNReal.ofReal (∫ ω, quadraticVariation (stochConvModeProcess τ η j n) j ω ^ (q / 2) ∂μ) := by
    rw [← hqv_eq, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
        hqv_mem.aestronglyMeasurable, hp_toReal, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq2_pos.ne', ENNReal.rpow_one,
      ofReal_integral_eq_lintegral_ofReal hqv_int
        (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (quadraticVariation_nonneg _ _ _) _)]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (quadraticVariation_nonneg _ _ _),
      ENNReal.ofReal_rpow_of_nonneg (quadraticVariation_nonneg _ _ _) hq2_pos.le]
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range j, c k := Finset.sum_nonneg fun k _ ↦ hc_nn k
  have hrhs_eq : (ENNReal.ofReal ((∑ k ∈ Finset.range j, c k) * B)) ^ (q / 2) =
      ENNReal.ofReal (gaussianMomentBoundConst q * (τ * K₆ ^ 2 * ∑ k ∈ Finset.range j, c k) ^
        (q / 2)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hsum_nn hB_nn) hq2_pos.le,
      Real.mul_rpow hsum_nn hB_nn, hB_pow, Real.mul_rpow hτK_nn hsum_nn]
    congr 1
    ring
  rw [hlhs_eq, hrhs_eq] at hrpow_le
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hgm_pos.le (Real.rpow_nonneg (mul_nonneg hτK_nn hsum_nn) _))).mp hrpow_le

/-- Mean-square fractional Sobolev bound for the discrete stochastic convolution $W^N_j$ ($q = 2$
case of Lemma 3.1, lines 441–449): under condition (2.11) (`HasBoundedDiffusion g K₆`) and
conditional Gaussian noise (`IsCondGaussianNoise`), for $\beta < 1 / 2$ and $\tau > 0$,
$\mathbb{E}[\|W^N_j\|_\beta^2] \le \frac{1}{2} K_6^2 \sum_{n=0}^\infty \lambda_n^{\beta - 1}$. -/
theorem integral_sobolevNormSq_discreteStochConv_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ}
    (hbou : HasBoundedDiffusion g K₆) {β : ℝ} (hβ : β < 1 / 2) {τ : ℝ} (hτ : 0 < τ)
    {N : ℕ} (X η : ℕ → Ω → GalerkinSpace N) (j : ℕ)
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ) :
    ∫ ω, (sobolevNorm β (discreteStochConv τ (fun k ↦ η k ω) j)) ^ 2 ∂μ ≤
      (1 / 2) * K₆ ^ 2 * ∑' n : ℕ, (dirichletEigenvalue n) ^ (β - 1) := by
  have hint : ∀ n : Fin N,
      Integrable (fun ω ↦ (discreteStochConv τ (fun k ↦ η k ω) j n) ^ 2) μ := fun n ↦ by
    have hmem2 : MemLp (fun ω ↦ discreteStochConv τ (fun k ↦ η k ω) j n) 2 μ := by
      simpa using memLp_discreteStochConv_coord hg hbou hτ.le hnoise j n
        (by norm_num : (0 : ℝ) ≤ 2)
    exact hmem2.integrable_sq
  have hmode : ∀ n : Fin N,
      ∫ ω, (discreteStochConv τ (fun k ↦ η k ω) j n) ^ 2 ∂μ ≤
        τ * K₆ ^ 2 *
          ∑ k ∈ Finset.range j, ((1 + τ * dirichletEigenvalue n.1)⁻¹) ^ (2 * (j - k)) := fun n ↦ by
    have hM := martingale_stochConvModeProcess hg hbou hτ.le hnoise j n
    have hL2 : ∀ m : ℕ, MemLp (stochConvModeProcess τ η j n m) 2 μ := fun m ↦ by
      simpa using memLp_stochConvModeProcess hg hbou hτ.le hnoise j n m
        (by norm_num : (0 : ℝ) ≤ 2)
    have hisom := hM.integral_norm_sub_zero_sq_eq_quadraticVariation hL2 j
    simp only [stochConvModeProcess_self, stochConvModeProcess_zero, sub_zero, Real.norm_eq_abs,
      sq_abs, quadraticVariation_stochConvModeProcess] at hisom
    rw [hisom, integral_finsetSum _ fun k _ ↦ by
      have hmem2 : MemLp (fun ω ↦ η k ω n) 2 μ := by
        simpa using memLp_eta_coord hg hbou hτ.le hnoise k n (by norm_num : (0 : ℝ) ≤ 2)
      exact hmem2.integrable_sq.const_mul _]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [integral_const_mul, mul_comm (τ * K₆ ^ 2)]
    refine mul_le_mul_of_nonneg_left (integral_eta_coord_sq_le hg hbou hτ.le hnoise k n) ?_
    exact pow_nonneg (inv_nonneg.mpr (one_add_mul_dirichletEigenvalue_pos hτ.le n.1).le) _
  simp_rw [sobolevNorm_sq, sobolevNormSq_def]
  rw [integral_finsetSum _ fun n _ ↦ (hint n).const_mul ((dirichletEigenvalue n.1) ^ β)]
  have hle : (∑ n : Fin N,
      ∫ ω, (dirichletEigenvalue n.1) ^ β *
        (discreteStochConv τ (fun k ↦ η k ω) j n) ^ 2 ∂μ) ≤
      K₆ ^ 2 * (τ * ∑ n : Fin N, (dirichletEigenvalue n.1) ^ β *
        ∑ k ∈ Finset.range j, ((1 + τ * dirichletEigenvalue n.1)⁻¹) ^ (2 * (j - k))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [integral_const_mul]
    calc (dirichletEigenvalue n.1) ^ β *
            ∫ ω, (discreteStochConv τ (fun k ↦ η k ω) j n) ^ 2 ∂μ
        ≤ (dirichletEigenvalue n.1) ^ β *
            (τ * K₆ ^ 2 *
              ∑ k ∈ Finset.range j, ((1 + τ * dirichletEigenvalue n.1)⁻¹) ^ (2 * (j - k))) :=
          mul_le_mul_of_nonneg_left (hmode n)
            (Real.rpow_nonneg (dirichletEigenvalue_nonneg n.1) β)
      _ = K₆ ^ 2 * (τ * ((dirichletEigenvalue n.1) ^ β *
            ∑ k ∈ Finset.range j, ((1 + τ * dirichletEigenvalue n.1)⁻¹) ^ (2 * (j - k)))) := by
          ring
  refine hle.trans ?_
  have hsum := sum_rpow_mul_sum_inv_one_add_mul_dirichletEigenvalue_sq_le hβ hτ N j
  calc K₆ ^ 2 * (τ * ∑ n : Fin N, (dirichletEigenvalue n.1) ^ β *
          ∑ k ∈ Finset.range j, ((1 + τ * dirichletEigenvalue n.1)⁻¹) ^ (2 * (j - k)))
      ≤ K₆ ^ 2 * ((1 / 2) * ∑' n : ℕ, (dirichletEigenvalue n) ^ (β - 1)) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg K₆)
    _ = (1 / 2) * K₆ ^ 2 * ∑' n : ℕ, (dirichletEigenvalue n) ^ (β - 1) := by ring

/-- **Lemma 3.1** (eq. (3.2)): uniform $q$-th moment bound for
the discrete stochastic convolution $W^N_j$ in fractional Sobolev space $\dot H^\beta(0, 1)$ for
all $q \ge 2$ and $\beta < 1 / 2$ under condition (2.11) (`HasBoundedDiffusion g K₆`) and
conditional Gaussian noise (`IsCondGaussianNoise`), proved via the discrete-time upper
Burkholder–Davis–Gundy inequality
(`MeasureTheory.Martingale.integral_abs_rpow_le_quadraticVariation`) and the Minkowski $L^{q/2}$
quadratic-variation estimate. -/
theorem uniform_moment_bound_discreteStochConv {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ} (hbou : HasBoundedDiffusion g K₆)
    {q : ℝ} (hq : 2 ≤ q) {β : ℝ} (hβ : β < 1 / 2) {τ : ℝ} (hτ : 0 < τ)
    {N : ℕ} (X η : ℕ → Ω → GalerkinSpace N) (j : ℕ)
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ) :
    (∫ ω, (sobolevNorm β (discreteStochConv τ (fun k ↦ η k ω) j)) ^ q ∂μ ≤
      discreteBdgConst q * gaussianMomentBoundConst q *
        ((1 / 2) * K₆ ^ 2 * ∑' n : ℕ, (dirichletEigenvalue n) ^ (β - 1)) ^ (q / 2)) ∧
    (∫ ω, (sobolevNorm β (discreteStochConv τ (fun k ↦ η k ω) j)) ^ q ∂μ ≤
      stochConvUniformConst q β K₆) := by
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hbdg_pos := (discreteBdgConst_pos q).le
  have hgm_pos := (gaussianMomentBoundConst_pos q).le
  have hmode_int : ∀ n : Fin N,
      Integrable (fun ω ↦ |discreteStochConv τ (fun k ↦ η k ω) j n| ^ q) μ := fun n ↦ by
    have hmem := memLp_discreteStochConv_coord hg hbou hτ.le hnoise j n hq0.le
    simpa [ENNReal.toReal_ofReal hq0.le, Real.norm_eq_abs] using
      hmem.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top
  have hmode_bdg : ∀ n : Fin N,
      ∫ ω, |discreteStochConv τ (fun k ↦ η k ω) j n| ^ q ∂μ ≤
        discreteBdgConst q * gaussianMomentBoundConst q *
          ((1 / 2) * K₆ ^ 2) ^ (q / 2) * (dirichletEigenvalue n.1) ^ (-(q / 2)) := fun n ↦ by
    have hM := martingale_stochConvModeProcess hg hbou hτ.le hnoise j n
    obtain ⟨hqv_int, hqv_le⟩ :=
      integral_quadraticVariation_stochConvModeProcess_rpow_le hg hbou hτ hq hnoise j n
    have h1 := hM.integral_abs_rpow_le_quadraticVariation
      (.of_forall (stochConvModeProcess_zero τ η j n)) hq1 j hqv_int
    simp only [stochConvModeProcess_self] at h1
    have hlam_pos := dirichletEigenvalue_pos n.1
    have hgeom := sum_inv_one_add_mul_dirichletEigenvalue_sq_le hτ n.1 j
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range j,
        ((1 + τ * dirichletEigenvalue n.1)⁻¹) ^ (2 * (j - k)) :=
      Finset.sum_nonneg fun k _ ↦ pow_nonneg (inv_nonneg.mpr
        (one_add_mul_dirichletEigenvalue_pos hτ.le n.1).le) _
    have hqv_step : τ * K₆ ^ 2 *
          ∑ k ∈ Finset.range j, ((1 + τ * dirichletEigenvalue n.1)⁻¹) ^ (2 * (j - k)) ≤
        ((1 / 2) * K₆ ^ 2) * (dirichletEigenvalue n.1)⁻¹ := by
      calc τ * K₆ ^ 2 *
              ∑ k ∈ Finset.range j, ((1 + τ * dirichletEigenvalue n.1)⁻¹) ^ (2 * (j - k))
          ≤ τ * K₆ ^ 2 * (2 * τ * dirichletEigenvalue n.1)⁻¹ :=
            mul_le_mul_of_nonneg_left hgeom (mul_nonneg hτ.le (sq_nonneg K₆))
        _ = ((1 / 2) * K₆ ^ 2) * (dirichletEigenvalue n.1)⁻¹ := by
            have hτ_ne : τ ≠ 0 := hτ.ne'
            have hlam_ne : dirichletEigenvalue n.1 ≠ 0 := hlam_pos.ne'
            field_simp
    have hrpow_le : (τ * K₆ ^ 2 *
          ∑ k ∈ Finset.range j, ((1 + τ * dirichletEigenvalue n.1)⁻¹) ^ (2 * (j - k))) ^ (q / 2) ≤
        ((1 / 2) * K₆ ^ 2) ^ (q / 2) * (dirichletEigenvalue n.1) ^ (-(q / 2)) := by
      refine (Real.rpow_le_rpow (by positivity) hqv_step (by positivity)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (inv_nonneg.mpr hlam_pos.le),
        Real.inv_rpow hlam_pos.le, Real.rpow_neg hlam_pos.le]
    calc ∫ ω, |discreteStochConv τ (fun k ↦ η k ω) j n| ^ q ∂μ
        ≤ discreteBdgConst q *
            ∫ ω, quadraticVariation (stochConvModeProcess τ η j n) j ω ^ (q / 2) ∂μ := h1
      _ ≤ discreteBdgConst q * (gaussianMomentBoundConst q *
            (τ * K₆ ^ 2 * ∑ k ∈ Finset.range j,
              ((1 + τ * dirichletEigenvalue n.1)⁻¹) ^ (2 * (j - k))) ^ (q / 2)) :=
          mul_le_mul_of_nonneg_left hqv_le hbdg_pos
      _ ≤ discreteBdgConst q * (gaussianMomentBoundConst q *
            (((1 / 2) * K₆ ^ 2) ^ (q / 2) * (dirichletEigenvalue n.1) ^ (-(q / 2)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_le hgm_pos) hbdg_pos
      _ = discreteBdgConst q * gaussianMomentBoundConst q *
            ((1 / 2) * K₆ ^ 2) ^ (q / 2) * (dirichletEigenvalue n.1) ^ (-(q / 2)) := by ring
  have hsob_bound : ∫ ω, (sobolevNorm β (discreteStochConv τ (fun k ↦ η k ω) j)) ^ q ∂μ ≤
      discreteBdgConst q * gaussianMomentBoundConst q *
        ((1 / 2) * K₆ ^ 2 * ∑' n : ℕ, (dirichletEigenvalue n) ^ (β - 1)) ^ (q / 2) := by
    set S : ℝ := ∑ n : Fin N, (dirichletEigenvalue n.1) ^ (β - 1)
    have hS_nn : 0 ≤ S :=
      Finset.sum_nonneg fun n _ ↦ Real.rpow_nonneg (dirichletEigenvalue_nonneg n.1) (β - 1)
    have hS_le : S ≤ ∑' n : ℕ, (dirichletEigenvalue n) ^ (β - 1) := by
      dsimp [S]
      rw [Fin.sum_univ_eq_sum_range (fun n ↦ (dirichletEigenvalue n) ^ (β - 1))]
      exact (summable_dirichletEigenvalue_rpow_sub_one hβ).sum_le_tsum (Finset.range N)
        fun n _ ↦ Real.rpow_nonneg (dirichletEigenvalue_nonneg n) (β - 1)
    have hrhs_int : Integrable (fun ω ↦ S ^ (q / 2 - 1) *
        ∑ n : Fin N, (dirichletEigenvalue n.1) ^ (β - 1 + q / 2) *
          |discreteStochConv τ (fun k ↦ η k ω) j n| ^ q) μ :=
      (integrable_finsetSum _ fun n _ ↦
        (hmode_int n).const_mul ((dirichletEigenvalue n.1) ^ (β - 1 + q / 2))).const_mul
        (S ^ (q / 2 - 1))
    have hsob_cont : Continuous (fun u : GalerkinSpace N ↦ (sobolevNorm β u) ^ q) := by
      simp_rw [sobolevNorm_def, sobolevNormSq_def]
      exact (Continuous.sqrt (continuous_finsetSum Finset.univ fun k _ ↦
        continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) k).pow 2))).rpow_const
        fun _ ↦ Or.inr hq0.le
    have hsob_asm : AEStronglyMeasurable
        (fun ω ↦ (sobolevNorm β (discreteStochConv τ (fun k ↦ η k ω) j)) ^ q) μ :=
      hsob_cont.comp_aestronglyMeasurable
        (stronglyMeasurable_discreteStochConv hnoise j).aestronglyMeasurable
    have hsob_int : Integrable
        (fun ω ↦ (sobolevNorm β (discreteStochConv τ (fun k ↦ η k ω) j)) ^ q) μ :=
      hrhs_int.mono' hsob_asm (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (sobolevNorm_nonneg β _) q)]
        exact sobolevNorm_rpow_le_sum hq β (discreteStochConv τ (fun k ↦ η k ω) j))
    have hmono := integral_mono hsob_int hrhs_int fun ω ↦
      sobolevNorm_rpow_le_sum hq β (discreteStochConv τ (fun k ↦ η k ω) j)
    rw [integral_const_mul, integral_finsetSum _ fun n _ ↦
      (hmode_int n).const_mul ((dirichletEigenvalue n.1) ^ (β - 1 + q / 2))] at hmono
    have hsum_le : (∑ n : Fin N,
        ∫ ω, (dirichletEigenvalue n.1) ^ (β - 1 + q / 2) *
          |discreteStochConv τ (fun k ↦ η k ω) j n| ^ q ∂μ) ≤
        discreteBdgConst q * gaussianMomentBoundConst q *
          ((1 / 2) * K₆ ^ 2) ^ (q / 2) * S := by
      dsimp [S]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [integral_const_mul]
      have hlam_pos := dirichletEigenvalue_pos n.1
      calc (dirichletEigenvalue n.1) ^ (β - 1 + q / 2) *
              ∫ ω, |discreteStochConv τ (fun k ↦ η k ω) j n| ^ q ∂μ
          ≤ (dirichletEigenvalue n.1) ^ (β - 1 + q / 2) *
              (discreteBdgConst q * gaussianMomentBoundConst q *
                ((1 / 2) * K₆ ^ 2) ^ (q / 2) * (dirichletEigenvalue n.1) ^ (-(q / 2))) :=
            mul_le_mul_of_nonneg_left (hmode_bdg n)
              (Real.rpow_nonneg hlam_pos.le _)
        _ = discreteBdgConst q * gaussianMomentBoundConst q *
              ((1 / 2) * K₆ ^ 2) ^ (q / 2) *
              ((dirichletEigenvalue n.1) ^ (β - 1 + q / 2) *
                (dirichletEigenvalue n.1) ^ (-(q / 2))) := by ring
        _ = discreteBdgConst q * gaussianMomentBoundConst q *
              ((1 / 2) * K₆ ^ 2) ^ (q / 2) *
              (dirichletEigenvalue n.1) ^ (β - 1) := by
            rw [← Real.rpow_add hlam_pos, add_neg_cancel_right]
    refine hmono.trans ?_
    have hSrpow : S ^ (q / 2 - 1) * S = S ^ (q / 2) := by
      rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
      · rw [← hS0, mul_zero, Real.zero_rpow (by linarith : q / 2 ≠ 0)]
      · rw [← Real.rpow_add_one hS_pos.ne', sub_add_cancel]
    calc S ^ (q / 2 - 1) *
            ∑ n : Fin N, ∫ ω, (dirichletEigenvalue n.1) ^ (β - 1 + q / 2) *
              |discreteStochConv τ (fun k ↦ η k ω) j n| ^ q ∂μ
        ≤ S ^ (q / 2 - 1) * (discreteBdgConst q * gaussianMomentBoundConst q *
            ((1 / 2) * K₆ ^ 2) ^ (q / 2) * S) :=
          mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hS_nn _)
      _ = discreteBdgConst q * gaussianMomentBoundConst q *
            ((1 / 2) * K₆ ^ 2) ^ (q / 2) * (S ^ (q / 2 - 1) * S) := by ring
      _ = discreteBdgConst q * gaussianMomentBoundConst q *
            (((1 / 2) * K₆ ^ 2 * S) ^ (q / 2)) := by
          rw [hSrpow, Real.mul_rpow (by positivity) hS_nn, mul_assoc]
      _ ≤ discreteBdgConst q * gaussianMomentBoundConst q *
            (((1 / 2) * K₆ ^ 2 * ∑' n : ℕ, (dirichletEigenvalue n) ^ (β - 1)) ^ (q / 2)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity)
              (mul_le_mul_of_nonneg_left hS_le (by positivity)) (by positivity))
            (by positivity)
  have htsum_nn : 0 ≤ ∑' n : ℕ, (dirichletEigenvalue n) ^ (β - 1) :=
    (tsum_dirichletEigenvalue_rpow_sub_one_pos hβ).le
  refine ⟨hsob_bound, hsob_bound.trans ?_⟩
  rw [stochConvUniformConst_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.rpow_le_rpow (mul_nonneg (by positivity) htsum_nn)
    (mul_le_mul_of_nonneg_right (by linarith) htsum_nn) (by positivity)

/-- Spatial $L^q(0, 1)$ moment bound for the discrete stochastic convolution $W^N_j$ deduced from
Lemma 3.1 (`uniform_moment_bound_discreteStochConv` at $\beta = 0$) and
`spatialLqNormPow_le_sobolevNorm_zero_exp_rpow`:
$\mathbb{E}[\|W^N_j\|_{L^q(0, 1)}^q] \le (2 N)^{q / 2} C(q, 0, K_6)$. -/
theorem integral_spatialLqNormPow_discreteStochConv_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ} (hbou : HasBoundedDiffusion g K₆)
    {q : ℝ} (hq : 2 ≤ q) {τ : ℝ} (hτ : 0 < τ)
    {N : ℕ} (X η : ℕ → Ω → GalerkinSpace N) (j : ℕ)
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ) :
    ∫ ω, spatialLqNormPow q (discreteStochConv τ (fun k ↦ η k ω) j) ∂μ ≤
      (2 * (N : ℝ)) ^ (q / 2) * stochConvUniformConst q 0 K₆ := by
  have hq0 : 0 ≤ q := by linarith
  have hlhs_int :=
    integrable_spatialLqNormPow_discreteStochConv hg hbou hτ.le (by linarith : 0 < q) hnoise j
  have hsob_int :=
    integrable_sobolevNorm_zero_rpow_discreteStochConv hg hbou hτ.le (by linarith : 0 < q) hnoise j
  have hmono := integral_mono hlhs_int (hsob_int.const_mul ((2 * (N : ℝ)) ^ (q / 2)))
    fun ω ↦ spatialLqNormPow_le_sobolevNorm_zero_exp_rpow hq0 _
  rw [integral_const_mul] at hmono
  have hsob := (uniform_moment_bound_discreteStochConv hg hbou hq
    (by norm_num : (0 : ℝ) < 1 / 2) hτ X η j hnoise).2
  exact hmono.trans (mul_le_mul_of_nonneg_left hsob (by positivity))

end Papers.arxiv_2408_02935
