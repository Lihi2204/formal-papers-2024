module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinian Jin, Liuhong Chen, "Stochastic
   variance reduced gradient method for linear ill-posed inverse problems", arXiv:2403.12460
   (v1), https://arxiv.org/abs/2403.12460, DOI: https://doi.org/10.1088/1361-6420/add04b.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12460.ExactRate

/-!
# Source-Free Mean-Square Convergence under A Priori Stopping Rules

Source-free mean-square convergence of two-step-size SVRG on arbitrary complete real Hilbert spaces
without benchmark source conditions, formalizing Section 4 (`\label{sect4}`, lines 736–918) of
Qinian Jin and Liuhong Chen, *"Stochastic variance reduced gradient method for linear ill-posed
inverse problems"* (`main.tex`, `arXiv:2403.12460v1`), under
standard Lean axioms.

By approximating $x^\dagger - x_0 \in (\ker A)^\perp = \overline{\mathrm{Ran}(A^*)}$ with elements
in $\mathrm{Ran}(A^*)$ and combining perturbed source-condition $O((n + 1)^{-1})$ rates with
non-expansive stability in the initial guess $x_0$, the exact-data outer iterates converge in mean
square to the unique $x_0$-minimal norm solution $x^\dagger$, and the noisy-data outer iterates
converge in mean square as $\delta \to 0^+$ under any a priori stopping rule satisfying
$n_\delta \to \infty$ and $\delta^2 n_\delta \to 0$.

## Main declarations

- **Perturbed source-condition rate**: `exists_lamdag_expect_norm_svrgOuter_sub_sq_le_div_succ`,
  `exists_const_expect_norm_svrgOuter_sub_sq_le_div_succ`.
- **Initial-guess perturbation stability**: `condExp_norm_svrgOuter_init_sub_sq_succ_le`,
  `expect_norm_svrgOuter_init_sub_sq_antitone`, `expect_norm_svrgOuter_init_sub_sq_le`.
- **Source-free exact-data mean-square convergence**: `tendsto_expect_norm_svrgOuter_sub_sq_atTop`.
- **Source-free noisy-data mean-square convergence**:
  `tendsto_expect_norm_svrgOuter_noisy_sub_sq_of_tendsto`,
  `tendsto_expect_norm_svrgOuter_noisy_sub_sq`.

## Source correspondence

- Section 4 (Lemma 4.1, lines 754–763): $O((n + 1)^{-1})$ exact-data
  mean-square error bound from a perturbed initial guess $\hat{x}_0$ satisfying
  $x^\dagger - \hat{x}_0 \in \mathrm{Ran}(A^*)$.
- Section 4 (Lemma 4.2, equation `(4.1)` `\label{svrg.211}`, lines 769–847):
  epoch-conditional decrease, antitonicity, and non-expansive bound
  $\mathbb{E}[\|x_n - \hat{x}_n\|^2] \le \|x_0 - \hat{x}_0\|^2$ with respect to perturbation of
  the initial guess.
- Section 4 (Theorem 4.3, lines 852–886): source-free exact-data convergence
  $\lim_{n \to \infty} \mathbb{E}[\|x_n - x^\dagger\|^2] = 0$ toward the $x_0$-minimal norm
  solution $x^\dagger$.
- Section 4 (Theorem 4.4, lines 891–918): source-free noisy-data convergence
  $\lim_{\delta \to 0^+} \mathbb{E}[\|x_{n_\delta}^\delta - x^\dagger\|^2] = 0$ under a priori
  stopping rules with $n_\delta \to \infty$ and $\delta^2 n_\delta \to 0$.

## Formalization Notes

1. **Component norm parameter (`\label{L}`, equation `(1.6)`, line 279)**: variance bounds use
   `maxSqOpNorm A` ($\max_i \|A_i\|^2$).
2. **Epoch filtration index (`\label{SVRG:lem22}`, lines 831–844)**: epoch-level conditional
   expectations condition on `epochFiltration N m n` ($\mathcal{F}_{n, 0}$).
3. **Noisy data-stability constant (`\label{SVRG.thm4}`, lines 912–916)**: the noisy perturbation
   estimate invokes `svrgStabilityConst` from `Stability.lean`.
-/

public section

open Filter MeasureTheory

namespace Papers.arxiv_2403_12460

section PerturbedSourceRate

variable {N : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {Y : Fin N → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
  [∀ i, CompleteSpace (Y i)]

/-- Exact-data $O((n + 1)^{-1})$ mean-square error bound starting from a perturbed initial guess
$\hat{x}_0$ satisfying $x^\dagger - \hat{x}_0 \in \mathrm{Ran}(A^*)$. -/
theorem exists_lamdag_expect_norm_svrgOuter_sub_sq_le_div_succ [NeZero N]
    {A : ∀ i : Fin N, X →L[ℝ] Y i} {y : PiLp 2 Y} {xHat₀ xdag : X} {m : ℕ} {γ₀ γ₁ : ℝ}
    (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A)
    (hL₀ : 0 < 2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
      2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ))
    (hxdag : piLp2 A xdag = y)
    (hrange : xdag - xHat₀ ∈ Set.range (piLp2 A).adjoint) :
    ∃ lamHat : PiLp 2 Y,
      (piLp2 A).adjoint lamHat = xdag - xHat₀ ∧
        ∀ n : ℕ,
          ∫ ω, ‖svrgOuter A y m γ₀ γ₁ xHat₀ n ω - xdag‖ ^ 2 ∂sampleMeasure N ≤
            (‖xHat₀ - xdag‖ ^ 2 + svrgRateEta A m γ₀ γ₁ * ‖lamHat‖ ^ 2) /
              (2 * γ₀ * svrgRateEta A m γ₀ γ₁ * ((n : ℝ) + 1)) := by
  obtain ⟨lamHat, hlamHat⟩ := hrange
  exact ⟨lamHat, hlamHat, fun n ↦
    expect_norm_svrgOuter_sub_sq_le_div_succ hγ₀ hγ₁ hL₁ hL₀ hxdag hlamHat.symm n⟩

/-- Existence of an epoch-independent constant $C \ge 0$ such that
$\mathbb{E}[\|\hat{x}_n - x^\dagger\|^2] \le C / (n + 1)$ whenever $A x^\dagger = y$ and
$x^\dagger - \hat{x}_0 \in \mathrm{Ran}(A^*)$. -/
theorem exists_const_expect_norm_svrgOuter_sub_sq_le_div_succ [NeZero N]
    {A : ∀ i : Fin N, X →L[ℝ] Y i} {y : PiLp 2 Y} {xHat₀ xdag : X} {m : ℕ} {γ₀ γ₁ : ℝ}
    (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A)
    (hL₀ : 0 < 2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
      2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ))
    (hxdag : piLp2 A xdag = y)
    (hrange : xdag - xHat₀ ∈ Set.range (piLp2 A).adjoint) :
    ∃ C ≥ 0, ∀ n : ℕ,
      ∫ ω, ‖svrgOuter A y m γ₀ γ₁ xHat₀ n ω - xdag‖ ^ 2 ∂sampleMeasure N ≤
        C / ((n : ℝ) + 1) := by
  obtain ⟨lamHat, _, hrate⟩ :=
    exists_lamdag_expect_norm_svrgOuter_sub_sq_le_div_succ hγ₀ hγ₁ hL₁ hL₀ hxdag hrange
  have hη : 0 < svrgRateEta A m γ₀ γ₁ := svrgRateEta_pos hγ₀ hγ₁ hL₁ hL₀
  exact ⟨(‖xHat₀ - xdag‖ ^ 2 + svrgRateEta A m γ₀ γ₁ * ‖lamHat‖ ^ 2) /
      (2 * γ₀ * svrgRateEta A m γ₀ γ₁),
    div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hη.le (sq_nonneg _))) (by positivity),
    fun n ↦ (hrate n).trans_eq (div_div _ _ _).symm⟩

end PerturbedSourceRate

section InitialGuessStability

variable {N : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {Y : Fin N → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
  [∀ i, CompleteSpace (Y i)]

/-- Epoch-conditional initial-guess difference decrease
$\mathbb{E}[\|x_{n+1} - \hat{x}_{n+1}\|^2 \mid \mathcal{F}_n] - \|x_n - \hat{x}_n\|^2 \le
-(2 \gamma_0 - \gamma_0^2 \|A\|^2 - \frac{2 m \gamma_1^2 L}{N}) \|A(x_n - \hat{x}_n)\|^2$
whenever $\gamma_1 > 0$ and $1 - \gamma_1 L > 0$. -/
theorem condExp_norm_svrgOuter_init_sub_sq_succ_le [NeZero N] {A : ∀ i : Fin N, X →L[ℝ] Y i}
    {γ₁ : ℝ} (hγ₁ : 0 < γ₁) (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A)
    (y : PiLp 2 Y) (m : ℕ) (γ₀ : ℝ) (x₀ xHat₀ : X) (n : ℕ) :
    (sampleMeasure N)[fun ω ↦
        ‖svrgOuter A y m γ₀ γ₁ x₀ (n + 1) ω - svrgOuter A y m γ₀ γ₁ xHat₀ (n + 1) ω‖ ^ 2 |
        epochFiltration N m n] -
      (fun ω ↦ ‖svrgOuter A y m γ₀ γ₁ x₀ n ω - svrgOuter A y m γ₀ γ₁ xHat₀ n ω‖ ^ 2)
      ≤ᵐ[sampleMeasure N]
      fun ω ↦ -(2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
          2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ)) *
        ‖piLp2 A (svrgOuter A y m γ₀ γ₁ x₀ n ω - svrgOuter A y m γ₀ γ₁ xHat₀ n ω)‖ ^ 2 := by
  let z₀ : X := x₀ - xHat₀
  have hdiff (l : ℕ) :
      (fun ω ↦ ‖svrgOuter A y m γ₀ γ₁ x₀ l ω - svrgOuter A y m γ₀ γ₁ xHat₀ l ω‖ ^ 2) =
        fun ω ↦ ‖svrgOuter A 0 m γ₀ γ₁ z₀ l ω - 0‖ ^ 2 := by
    ext ω; dsimp only [z₀]; rw [svrgOuter_sub_svrgOuter, sub_self, sub_zero]
  rw [hdiff (n + 1), hdiff n]
  have hcond :=
    condExp_norm_svrgOuter_sub_sol_sq_succ_le (piLp2 A).map_zero m γ₀ γ₁ z₀ n
  have hsum_nn : ∀ j : ℕ, ∀ᵐ ω ∂sampleMeasure N,
      0 ≤ ∑ k ∈ Finset.range j,
        (sampleMeasure N)[fun ω' ↦
          ‖piLp2 A (svrgInner A 0 m γ₀ γ₁ z₀ n k ω') - 0‖ ^ 2 |
          epochFiltration N m n] ω := by
    intro j; induction j with
    | zero => exact Filter.Eventually.of_forall fun _ ↦ by simp
    | succ j ih =>
      have hnn : (0 : SamplePath N → ℝ) ≤ᶠ[ae (sampleMeasure N)] fun ω' ↦
          ‖piLp2 A (svrgInner A 0 m γ₀ γ₁ z₀ n j ω') - 0‖ ^ 2 :=
        Filter.Eventually.of_forall fun _ ↦ sq_nonneg _
      filter_upwards [ih, condExp_nonneg hnn] with ω h₁ h₂
      rw [Finset.sum_range_succ]; dsimp only [Pi.zero_apply] at h₂; linarith
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  filter_upwards [hcond, hsum_nn m] with ω hω hsumω
  dsimp only [Pi.sub_apply] at hω ⊢
  have hdrop := mul_nonneg (by positivity : 0 ≤ 2 * γ₁ * (1 - γ₁ * maxSqOpNorm A) / (N : ℝ)) hsumω
  have hres : ‖piLp2 A (svrgOuter A 0 m γ₀ γ₁ z₀ n ω) - 0‖ ^ 2 =
      ‖piLp2 A (svrgOuter A y m γ₀ γ₁ x₀ n ω - svrgOuter A y m γ₀ γ₁ xHat₀ n ω)‖ ^ 2 := by
    dsimp only [z₀]; rw [svrgOuter_sub_svrgOuter, sub_self, sub_zero]
  rw [hres] at hω
  linarith

/-- Antitonicity of $n \mapsto \mathbb{E}[\|x_n - \hat{x}_n\|^2]$ for two outer SVRG trajectories
sharing data `y` under admissible step sizes. -/
theorem expect_norm_svrgOuter_init_sub_sq_antitone [NeZero N] {A : ∀ i : Fin N, X →L[ℝ] Y i}
    {m : ℕ} {γ₀ γ₁ : ℝ} (hγ₁ : 0 < γ₁)
    (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A)
    (hL₀ : 0 < 2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
      2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ))
    (y : PiLp 2 Y) (x₀ xHat₀ : X) :
    Antitone (fun n : ℕ ↦
      ∫ ω, ‖svrgOuter A y m γ₀ γ₁ x₀ n ω - svrgOuter A y m γ₀ γ₁ xHat₀ n ω‖ ^ 2
        ∂sampleMeasure N) := by
  have heq : (fun n : ℕ ↦
      ∫ ω, ‖svrgOuter A y m γ₀ γ₁ x₀ n ω - svrgOuter A y m γ₀ γ₁ xHat₀ n ω‖ ^ 2
        ∂sampleMeasure N) =
      fun n : ℕ ↦ ∫ ω, ‖svrgOuter A 0 m γ₀ γ₁ (x₀ - xHat₀) n ω - 0‖ ^ 2 ∂sampleMeasure N := by
    ext n; congr 1; ext ω; rw [svrgOuter_sub_svrgOuter, sub_self, sub_zero]
  rw [heq]
  exact expect_norm_svrgOuter_sub_sol_sq_antitone (piLp2 A).map_zero hγ₁ hL₁ hL₀ (x₀ - xHat₀)

/-- Non-expansive stability $\mathbb{E}[\|x_n - \hat{x}_n\|^2] \le \|x_0 - \hat{x}_0\|^2$ of outer
SVRG iterates with respect to perturbation of the initial guess $x_0$. -/
theorem expect_norm_svrgOuter_init_sub_sq_le [NeZero N] {A : ∀ i : Fin N, X →L[ℝ] Y i}
    {m : ℕ} {γ₀ γ₁ : ℝ} (hγ₁ : 0 < γ₁)
    (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A)
    (hL₀ : 0 < 2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
      2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ))
    (y : PiLp 2 Y) (x₀ xHat₀ : X) (n : ℕ) :
    ∫ ω, ‖svrgOuter A y m γ₀ γ₁ x₀ n ω - svrgOuter A y m γ₀ γ₁ xHat₀ n ω‖ ^ 2
      ∂sampleMeasure N ≤ ‖x₀ - xHat₀‖ ^ 2 := by
  simpa using expect_norm_svrgOuter_init_sub_sq_antitone hγ₁ hL₁ hL₀ y x₀ xHat₀ (Nat.zero_le n)

end InitialGuessStability

section SourceFreeConvergence

variable {N : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {Y : Fin N → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
  [∀ i, CompleteSpace (Y i)]

private lemma expect_norm_svrgOuter_sub_sq_le_two_mul_add [NeZero N]
    (A : ∀ i : Fin N, X →L[ℝ] Y i) (y₁ y₂ : PiLp 2 Y) (m : ℕ) (γ₀ γ₁ : ℝ) (x₁ x₂ xdag : X)
    (n : ℕ) :
    ∫ ω, ‖svrgOuter A y₁ m γ₀ γ₁ x₁ n ω - xdag‖ ^ 2 ∂sampleMeasure N ≤
      2 * (∫ ω, ‖svrgOuter A y₁ m γ₀ γ₁ x₁ n ω - svrgOuter A y₂ m γ₀ γ₁ x₂ n ω‖ ^ 2
        ∂sampleMeasure N) +
      2 * ∫ ω, ‖svrgOuter A y₂ m γ₀ γ₁ x₂ n ω - xdag‖ ^ 2 ∂sampleMeasure N := by
  have hint_lhs : Integrable (fun ω ↦ ‖svrgOuter A y₁ m γ₀ γ₁ x₁ n ω - xdag‖ ^ 2)
      (sampleMeasure N) := DependsOnFinset.integrable
    ((dependsOnFinset_svrgOuter A y₁ m γ₀ γ₁ x₁ n).comp fun z ↦ ‖z - xdag‖ ^ 2)
  have hint₁ : Integrable
      (fun ω ↦ 2 * ‖svrgOuter A y₁ m γ₀ γ₁ x₁ n ω - svrgOuter A y₂ m γ₀ γ₁ x₂ n ω‖ ^ 2)
      (sampleMeasure N) := (DependsOnFinset.integrable
    (((dependsOnFinset_svrgOuter A y₁ m γ₀ γ₁ x₁ n).comp₂
      (dependsOnFinset_svrgOuter A y₂ m γ₀ γ₁ x₂ n) (· - ·)).comp fun z ↦ ‖z‖ ^ 2)).const_mul 2
  have hint₂ : Integrable (fun ω ↦ 2 * ‖svrgOuter A y₂ m γ₀ γ₁ x₂ n ω - xdag‖ ^ 2)
      (sampleMeasure N) := (DependsOnFinset.integrable
    ((dependsOnFinset_svrgOuter A y₂ m γ₀ γ₁ x₂ n).comp fun z ↦ ‖z - xdag‖ ^ 2)).const_mul 2
  have hpnt (ω : SamplePath N) :
      ‖svrgOuter A y₁ m γ₀ γ₁ x₁ n ω - xdag‖ ^ 2 ≤
        2 * ‖svrgOuter A y₁ m γ₀ γ₁ x₁ n ω - svrgOuter A y₂ m γ₀ γ₁ x₂ n ω‖ ^ 2 +
          2 * ‖svrgOuter A y₂ m γ₀ γ₁ x₂ n ω - xdag‖ ^ 2 := by
    let a := svrgOuter A y₁ m γ₀ γ₁ x₁ n ω - svrgOuter A y₂ m γ₀ γ₁ x₂ n ω
    let b := svrgOuter A y₂ m γ₀ γ₁ x₂ n ω - xdag
    have hrew : svrgOuter A y₁ m γ₀ γ₁ x₁ n ω - xdag = a + b := by dsimp only [a, b]; abel
    rw [hrew]
    have htri : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have hmono := integral_mono hint_lhs (hint₁.add hint₂) hpnt
  dsimp only [Pi.add_apply] at hmono
  rwa [integral_add hint₁ hint₂, integral_const_mul, integral_const_mul] at hmono

/-- Source-free exact-data mean-square convergence
$\lim_{n \to \infty} \mathbb{E}[\|x_n - x^\dagger\|^2] = 0$ toward the unique $x_0$-minimal norm
solution $x^\dagger$ of $A x = y$. -/
theorem tendsto_expect_norm_svrgOuter_sub_sq_atTop [NeZero N]
    {A : ∀ i : Fin N, X →L[ℝ] Y i} {y : PiLp 2 Y} {x₀ xdag : X} {m : ℕ} {γ₀ γ₁ : ℝ}
    (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A)
    (hL₀ : 0 < 2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
      2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ))
    (hxdag : IsMinimalNormSolution (piLp2 A) y x₀ xdag) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∫ ω, ‖svrgOuter A y m γ₀ γ₁ x₀ n ω - xdag‖ ^ 2 ∂sampleMeasure N)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcl : xdag - x₀ ∈ closure (Set.range (piLp2 A).adjoint) := by
    simpa [Submodule.topologicalClosure_coe, LinearMap.coe_range] using
      SetLike.mem_coe.mpr hxdag.sub_mem_closure_range_adjoint
  let r : ℝ := Real.sqrt (ε / 8)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨u, hu_range, hu_dist⟩ := Metric.mem_closure_iff.mp hcl r hr_pos
  rw [dist_eq_norm] at hu_dist
  let xHat₀ : X := xdag - u
  have hrange : xdag - xHat₀ ∈ Set.range (piLp2 A).adjoint := by
    simpa [xHat₀] using hu_range
  have hx₀_sq : ‖x₀ - xHat₀‖ ^ 2 ≤ ε / 8 := by
    have heq : x₀ - xHat₀ = -((xdag - x₀) - u) := by dsimp only [xHat₀]; abel
    rw [heq, norm_neg]
    exact (pow_le_pow_left₀ (norm_nonneg _) hu_dist.le 2).trans_eq (Real.sq_sqrt (by positivity))
  obtain ⟨C, _, hC_rate⟩ :=
    exists_const_expect_norm_svrgOuter_sub_sq_le_div_succ hγ₀ hγ₁ hL₁ hL₀ hxdag.apply_eq hrange
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * C / ε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hnn : 0 ≤ ∫ ω, ‖svrgOuter A y m γ₀ γ₁ x₀ n ω - xdag‖ ^ 2 ∂sampleMeasure N :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hsplit := expect_norm_svrgOuter_sub_sq_le_two_mul_add A y y m γ₀ γ₁ x₀ xHat₀ xdag n
  have hinit := (expect_norm_svrgOuter_init_sub_sq_le hγ₁ hL₁ hL₀ y x₀ xHat₀ n).trans hx₀_sq
  have hpert := hC_rate n
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hN₀_le : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have htail : 2 * (C / ((n : ℝ) + 1)) < ε / 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ hn_pos]
    have hlt : 4 * C / ε < (n : ℝ) + 1 := by linarith
    have h1 : 4 * C < ε * ((n : ℝ) + 1) := ((div_lt_iff₀ hε).mp hlt).trans_eq (mul_comm _ _)
    linarith
  linarith

/-- Source-free noisy-data mean-square convergence along an arbitrary filter `l` whenever
`‖yδ p - y‖ ≤ δ p` eventually, `nδ → ∞`, and `(δ p)^2 * nδ p → 0`. -/
theorem tendsto_expect_norm_svrgOuter_noisy_sub_sq_of_tendsto [NeZero N]
    {ι : Type*} {l : Filter ι} {A : ∀ i : Fin N, X →L[ℝ] Y i} {y : PiLp 2 Y}
    {yδ : ι → PiLp 2 Y} {x₀ xdag : X} {m : ℕ} {γ₀ γ₁ : ℝ} {δ : ι → ℝ} {nδ : ι → ℕ}
    (hyδ : ∀ᶠ p in l, ‖yδ p - y‖ ≤ δ p) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A)
    (hL₀ : 0 < 2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
      2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ))
    (hxdag : IsMinimalNormSolution (piLp2 A) y x₀ xdag)
    (hnδ_top : Filter.Tendsto nδ l Filter.atTop)
    (hnδ_zero : Filter.Tendsto (fun p ↦ (δ p) ^ 2 * (nδ p : ℝ)) l (nhds 0)) :
    Filter.Tendsto
      (fun p ↦ ∫ ω, ‖svrgOuter A (yδ p) m γ₀ γ₁ x₀ (nδ p) ω - xdag‖ ^ 2 ∂sampleMeasure N)
      l (nhds 0) := by
  let f : ι → ℝ :=
    fun p ↦ ∫ ω, ‖svrgOuter A (yδ p) m γ₀ γ₁ x₀ (nδ p) ω - xdag‖ ^ 2 ∂sampleMeasure N
  let g₁ : ι → ℝ := fun p ↦ 2 * (svrgStabilityConst A m γ₀ γ₁ * ((δ p) ^ 2 * (nδ p : ℝ)))
  let g₂ : ι → ℝ :=
    fun p ↦ 2 * ∫ ω, ‖svrgOuter A y m γ₀ γ₁ x₀ (nδ p) ω - xdag‖ ^ 2 ∂sampleMeasure N
  have hle : ∀ᶠ p in l, f p ≤ g₁ p + g₂ p := by
    filter_upwards [hyδ] with p hp
    dsimp only [f, g₁, g₂]
    have hsplit :=
      expect_norm_svrgOuter_sub_sq_le_two_mul_add A (yδ p) y m γ₀ γ₁ x₀ x₀ xdag (nδ p)
    have hstab := expect_norm_svrgOuter_sub_sq_le hp hγ₀ hγ₁ hL₁ hL₀ x₀ (nδ p)
    have hcomm : svrgStabilityConst A m γ₀ γ₁ * (nδ p : ℝ) * (δ p) ^ 2 =
        svrgStabilityConst A m γ₀ γ₁ * ((δ p) ^ 2 * (nδ p : ℝ)) := by ring
    linarith
  have hg₁ : Filter.Tendsto g₁ l (nhds 0) := by
    simpa [g₁] using (hnδ_zero.const_mul (svrgStabilityConst A m γ₀ γ₁)).const_mul 2
  have hg₂ : Filter.Tendsto g₂ l (nhds 0) := by
    simpa [g₂, Function.comp_def] using
      ((tendsto_expect_norm_svrgOuter_sub_sq_atTop hγ₀ hγ₁ hL₁ hL₀ hxdag).comp hnδ_top).const_mul 2
  have hg : Filter.Tendsto (fun p ↦ g₁ p + g₂ p) l (nhds 0) := by simpa using hg₁.add hg₂
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hle, hg.eventually (Metric.ball_mem_nhds 0 hε)] with p hp hgp
  have hf_nn : 0 ≤ f p := integral_nonneg fun _ ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero] at hgp ⊢
  dsimp only [f] at hf_nn hp
  rw [abs_of_nonneg hf_nn]
  rw [abs_of_nonneg (hf_nn.trans hp)] at hgp
  exact hp.trans_lt hgp

/-- Source-free noisy-data mean-square convergence
$\lim_{\delta \to 0^+} \mathbb{E}[\|x_{n_\delta}^\delta - x^\dagger\|^2] = 0$ toward the
$x_0$-minimal norm solution $x^\dagger$ under any a priori stopping rule satisfying
$n_\delta \to \infty$ and $\delta^2 n_\delta \to 0$. -/
theorem tendsto_expect_norm_svrgOuter_noisy_sub_sq [NeZero N]
    {A : ∀ i : Fin N, X →L[ℝ] Y i} {y : PiLp 2 Y} {yδ : ℝ → PiLp 2 Y} {x₀ xdag : X}
    {m : ℕ} {γ₀ γ₁ : ℝ} {nδ : ℝ → ℕ}
    (hyδ : ∀ δ > 0, ‖yδ δ - y‖ ≤ δ) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A)
    (hL₀ : 0 < 2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
      2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ))
    (hxdag : IsMinimalNormSolution (piLp2 A) y x₀ xdag)
    (hnδ_top : Filter.Tendsto nδ (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
    (hnδ_zero : Filter.Tendsto (fun δ : ℝ ↦ δ ^ 2 * (nδ δ : ℝ)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0)) :
    Filter.Tendsto
      (fun δ : ℝ ↦ ∫ ω, ‖svrgOuter A (yδ δ) m γ₀ γ₁ x₀ (nδ δ) ω - xdag‖ ^ 2 ∂sampleMeasure N)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  exact tendsto_expect_norm_svrgOuter_noisy_sub_sq_of_tendsto
    (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦ hyδ δ hδ)
    hγ₀ hγ₁ hL₁ hL₀ hxdag hnδ_top hnδ_zero

end SourceFreeConvergence

end Papers.arxiv_2403_12460
