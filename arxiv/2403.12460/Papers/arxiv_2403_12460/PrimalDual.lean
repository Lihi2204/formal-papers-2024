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

public import Papers.arxiv_2403_12460.Stability

/-!
# Primal and Dual Epoch Decrease Inequalities under the Source Condition

Conditional and unconditional primal residual decrease and dual iterate decrease inequalities across
outer epochs of two-step-size SVRG on general complete real Hilbert spaces, formalizing the first
half of Section 3 of Qinian Jin and Liuhong Chen, *"Stochastic variance reduced gradient method for
linear ill-posed inverse problems"* (`main.tex`,
`arXiv:2403.12460v1`), under standard Lean axioms.

## Main declarations

- **Epoch-conditional and unconditional primal residual decrease**:
  `condExp_norm_svrgOuter_sub_sol_sq_succ_le`, `expect_norm_svrgOuter_sub_sol_sq_succ_le`,
  `expect_norm_svrgOuter_sub_sol_sq_succ_le_self`, `expect_norm_svrgOuter_sub_sol_sq_antitone`.
- **Dual iterate variance-reduced decrease under the benchmark source condition**:
  `condExp_norm_svrgDualOuter_sub_sq_succ_le`, `expect_norm_svrgDualOuter_sub_sq_succ_le`.

## Source correspondence

- Section 3 (`\label{sc}`, lines 449–451): benchmark source condition
  $x^\dagger - x_0 = A^* \lambda^\dagger$.
- Section 3 (Lemma 3.1, equation `(3.2)` `\label{SVRG.3}`, lines 455–520):
  conditional and full expectation epoch decrease of $\|x_n - x^\dagger\|^2$ and monotonic error
  decay.
- Section 3 (Algorithm 3 `\label{alg:SVRG2}`, Lemma 3.2 `\label{SVRG.lem4}`, equation `(3.3)`
  `\label{SVRG.10}`, lines 523–639): dual sequence decrease estimate for
  $\|\lambda_n - \lambda^\dagger\|^2$.

## Formalization Notes

1. **Component norm parameter (`\label{L}`, equation `(1.6)`, line 279)**: variance bounds use
   `maxSqOpNorm A` ($\max_i \|A_i\|^2$).
2. **Epoch filtration index (Section 1, line 267 & `\label{SVRG.lem1}`, line 459)**: conditional
   expectations at epoch $n$ condition on `epochFiltration N m n` ($\mathcal{F}_{n, 0}$); using
   $\mathcal{F}_{n-1, m-1}$ fails on a set of positive probability (see
   `README.md#formalization-notes` and
   `Counterexamples.lean`).
-/

public section

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_12460

section PrimalDecrease

variable {N : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {Y : Fin N → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
  [∀ i, CompleteSpace (Y i)]

private lemma inner_primal_step_ae [NeZero N] {A : ∀ i : Fin N, X →L[ℝ] Y i} {y : PiLp 2 Y}
    {xdag : X} (hxdag : piLp2 A xdag = y) (m : ℕ) (γ₀ γ₁ : ℝ) (x₀ : X) (n k : ℕ) :
    (sampleMeasure N)[fun ω ↦ ‖svrgInner A y m γ₀ γ₁ x₀ n (k + 1) ω - xdag‖ ^ 2 |
        epochFiltration N m n] ≤ᵐ[sampleMeasure N]
      (sampleMeasure N)[fun ω ↦ ‖svrgInner A y m γ₀ γ₁ x₀ n k ω - xdag‖ ^ 2 |
          epochFiltration N m n] -
        (fun ω ↦ (2 * γ₁ * (1 - γ₁ * maxSqOpNorm A) / (N : ℝ)) *
          (sampleMeasure N)[fun ω' ↦
            ‖piLp2 A (svrgInner A y m γ₀ γ₁ x₀ n k ω') - y‖ ^ 2 |
            epochFiltration N m n] ω) +
        fun ω ↦ (2 * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ)) *
          ‖piLp2 A (svrgOuter A y m γ₀ γ₁ x₀ n ω) - y‖ ^ 2 := by
  let u : SamplePath N → X × X :=
    fun ω ↦ (svrgOuter A y m γ₀ γ₁ x₀ n ω, svrgInner A y m γ₀ γ₁ x₀ n k ω)
  have hu : DependsOnFinset (pastPairs m n k) u :=
    ((dependsOnFinset_svrgOuter A y m γ₀ γ₁ x₀ n).mono
      (fun p hp ↦ by simp only [mem_pastPairs] at hp ⊢; omega)).prodMk
      (dependsOnFinset_svrgInner A y m γ₀ γ₁ x₀ n k)
  let ψ : X × X → Fin N → ℝ := fun p i ↦ ‖p.2 - γ₁ • svrgStochGrad A y p.1 p.2 i - xdag‖ ^ 2
  have hstep_eq : (fun ω ↦ ‖svrgInner A y m γ₀ γ₁ x₀ n (k + 1) ω - xdag‖ ^ 2) =
      fun ω ↦ ψ (u ω) (ω (n, k)) := by ext ω; simp [ψ, u]
  have hcond := DependsOnFinset.condExp_stepFiltration_coord hu ψ
  rw [← hstep_eq] at hcond
  let fk : SamplePath N → ℝ := fun ω ↦ ‖svrgInner A y m γ₀ γ₁ x₀ n k ω - xdag‖ ^ 2
  let rk : SamplePath N → ℝ := fun ω ↦ ‖piLp2 A (svrgInner A y m γ₀ γ₁ x₀ n k ω) - y‖ ^ 2
  let c₁ : ℝ := 2 * γ₁ * (1 - γ₁ * maxSqOpNorm A) / (N : ℝ)
  let fs : SamplePath N → ℝ := fun ω ↦ (2 * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ)) *
    ‖piLp2 A (svrgOuter A y m γ₀ γ₁ x₀ n ω) - y‖ ^ 2
  have hpnt (ω : SamplePath N) : (N : ℝ)⁻¹ • ∑ i : Fin N, ψ (u ω) i ≤ fk ω - c₁ * rk ω + fs ω := by
    rw [smul_eq_mul]; dsimp only [ψ, u, fk, rk, c₁, fs]
    have havg := avg_norm_sub_smul_svrgStochGrad_sub_sq_le A y γ₁
      (svrgOuter A y m γ₀ γ₁ x₀ n ω) (svrgInner A y m γ₀ γ₁ x₀ n k ω) xdag
    have hres : piLp2 A (svrgInner A y m γ₀ γ₁ x₀ n k ω - xdag) =
        piLp2 A (svrgInner A y m γ₀ γ₁ x₀ n k ω) - y := by rw [map_sub, hxdag]
    rw [hres, real_inner_self_eq_norm_sq] at havg
    have hring : -(2 * γ₁ / (N : ℝ) * ‖piLp2 A (svrgInner A y m γ₀ γ₁ x₀ n k ω) - y‖ ^ 2) +
        2 * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ) *
          ‖piLp2 A (svrgInner A y m γ₀ γ₁ x₀ n k ω) - y‖ ^ 2 =
        -(2 * γ₁ * (1 - γ₁ * maxSqOpNorm A) / (N : ℝ)) *
          ‖piLp2 A (svrgInner A y m γ₀ γ₁ x₀ n k ω) - y‖ ^ 2 := by ring
    linarith
  let crk : SamplePath N → ℝ := fun ω ↦ c₁ * rk ω
  have hstep_le :
      (sampleMeasure N)[fun ω ↦ ‖svrgInner A y m γ₀ γ₁ x₀ n (k + 1) ω - xdag‖ ^ 2 |
        stepFiltration N m n k] ≤ᵐ[sampleMeasure N] fk - crk + fs :=
    hcond.trans_le (Filter.Eventually.of_forall hpnt)
  have hdep_fk : DependsOnFinset (pastPairs m n k) fk :=
    (dependsOnFinset_svrgInner A y m γ₀ γ₁ x₀ n k).comp fun x ↦ ‖x - xdag‖ ^ 2
  have hdep_rk : DependsOnFinset (pastPairs m n k) rk :=
    (dependsOnFinset_svrgInner A y m γ₀ γ₁ x₀ n k).comp fun x ↦ ‖piLp2 A x - y‖ ^ 2
  have hdep_crk : DependsOnFinset (pastPairs m n k) crk := hdep_rk.comp (c₁ * ·)
  have hdep_fs : DependsOnFinset (pastPairs m n 0) fs :=
    (dependsOnFinset_svrgOuter A y m γ₀ γ₁ x₀ n).comp fun x ↦
      (2 * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ)) * ‖piLp2 A x - y‖ ^ 2
  have htower := condExp_condExp_of_le
    (f := fun ω ↦ ‖svrgInner A y m γ₀ γ₁ x₀ n (k + 1) ω - xdag‖ ^ 2) (μ := sampleMeasure N)
    (epochFiltration_le_stepFiltration N m n k) (stepFiltration_le N m n k)
  have hint_fk : Integrable fk (sampleMeasure N) := DependsOnFinset.integrable hdep_fk
  have hint_crk : Integrable crk (sampleMeasure N) := DependsOnFinset.integrable hdep_crk
  have hint_fs : Integrable fs (sampleMeasure N) := DependsOnFinset.integrable hdep_fs
  have hint_sub : Integrable (fk - crk) (sampleMeasure N) := hint_fk.sub hint_crk
  have hmono := condExp_mono (m := epochFiltration N m n) integrable_condExp
    (hint_sub.add hint_fs) hstep_le
  have hadd := condExp_add hint_sub hint_fs (epochFiltration N m n)
  have hsub := condExp_sub hint_fk hint_crk (epochFiltration N m n)
  have hcmul : (sampleMeasure N)[crk | epochFiltration N m n] =ᵐ[sampleMeasure N]
      fun ω ↦ c₁ * (sampleMeasure N)[rk | epochFiltration N m n] ω :=
    DependsOnFinset.condExp_epochFiltration_mul
      (DependsOnFinset.const (pastPairs m n 0) c₁) (DependsOnFinset.integrable hdep_rk)
  exact htower.symm.trans_le (hmono.trans_eq
    (hadd.trans ((hsub.trans (Filter.EventuallyEq.rfl.sub hcmul)).add
      (Filter.EventuallyEq.of_eq (DependsOnFinset.condExp_epochFiltration_eq hdep_fs)))))

/-- Epoch-conditional residual decrease inequality
$\mathbb{E}[\|x_{n+1} - x^\dagger\|^2 \mid \mathcal{F}_n] - \|x_n - x^\dagger\|^2 \le
-\frac{2 \gamma_1 (1 - \gamma_1 L)}{N} \sum_{k=0}^{m-1}
\mathbb{E}[\|A x_{n,k} - y\|^2 \mid \mathcal{F}_n] -
(2 \gamma_0 - \gamma_0^2 \|A\|^2 - \frac{2 m \gamma_1^2 L}{N}) \|A x_n - y\|^2$
for any solution $A x^\dagger = y$ and arbitrary step sizes $\gamma_0, \gamma_1 \in \mathbb{R}$. -/
theorem condExp_norm_svrgOuter_sub_sol_sq_succ_le [NeZero N] {A : ∀ i : Fin N, X →L[ℝ] Y i}
    {y : PiLp 2 Y} {xdag : X} (hxdag : piLp2 A xdag = y) (m : ℕ) (γ₀ γ₁ : ℝ) (x₀ : X) (n : ℕ) :
    (sampleMeasure N)[fun ω ↦ ‖svrgOuter A y m γ₀ γ₁ x₀ (n + 1) ω - xdag‖ ^ 2 |
        epochFiltration N m n] -
      (fun ω ↦ ‖svrgOuter A y m γ₀ γ₁ x₀ n ω - xdag‖ ^ 2) ≤ᵐ[sampleMeasure N]
      fun ω ↦ -(2 * γ₁ * (1 - γ₁ * maxSqOpNorm A) / (N : ℝ)) *
          (∑ k ∈ Finset.range m,
            (sampleMeasure N)[fun ω' ↦
              ‖piLp2 A (svrgInner A y m γ₀ γ₁ x₀ n k ω') - y‖ ^ 2 |
              epochFiltration N m n] ω) -
        (2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
          2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ)) *
          ‖piLp2 A (svrgOuter A y m γ₀ γ₁ x₀ n ω) - y‖ ^ 2 := by
  have htele : ∀ j : ℕ,
      (sampleMeasure N)[fun ω ↦ ‖svrgInner A y m γ₀ γ₁ x₀ n j ω - xdag‖ ^ 2 |
          epochFiltration N m n] ≤ᵐ[sampleMeasure N]
        fun ω ↦ ‖svrgInner A y m γ₀ γ₁ x₀ n 0 ω - xdag‖ ^ 2 -
          (2 * γ₁ * (1 - γ₁ * maxSqOpNorm A) / (N : ℝ)) *
            (∑ k ∈ Finset.range j,
              (sampleMeasure N)[fun ω' ↦
                ‖piLp2 A (svrgInner A y m γ₀ γ₁ x₀ n k ω') - y‖ ^ 2 |
                epochFiltration N m n] ω) +
          (j : ℝ) * ((2 * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ)) *
            ‖piLp2 A (svrgOuter A y m γ₀ γ₁ x₀ n ω) - y‖ ^ 2) := by
    intro j; induction j with
    | zero =>
      rw [DependsOnFinset.condExp_epochFiltration_eq
        ((dependsOnFinset_svrgInner A y m γ₀ γ₁ x₀ n 0).comp fun x ↦ ‖x - xdag‖ ^ 2)]
      exact Filter.Eventually.of_forall fun ω ↦ by simp
    | succ j ih =>
      filter_upwards [inner_primal_step_ae hxdag m γ₀ γ₁ x₀ n j, ih] with ω hstepω ihω
      rw [Finset.sum_range_succ]; push_cast [Nat.cast_add, Nat.cast_one]
      dsimp only [Pi.add_apply, Pi.sub_apply] at hstepω ihω ⊢; linarith
  have houter_eq : (fun ω ↦ ‖svrgOuter A y m γ₀ γ₁ x₀ (n + 1) ω - xdag‖ ^ 2) =
      fun ω ↦ ‖svrgInner A y m γ₀ γ₁ x₀ n m ω - xdag‖ ^ 2 := by ext ω; rw [svrgOuter_succ]
  rw [houter_eq]
  filter_upwards [htele m] with ω hω
  dsimp only [Pi.sub_apply] at hω ⊢
  rw [svrgInner_zero] at hω
  have hfull := norm_sub_smul_svrgFullGrad_sub_sq_le A y γ₀ (svrgOuter A y m γ₀ γ₁ x₀ n ω) xdag
  have hres : piLp2 A (svrgOuter A y m γ₀ γ₁ x₀ n ω - xdag) =
      piLp2 A (svrgOuter A y m γ₀ γ₁ x₀ n ω) - y := by rw [map_sub, hxdag]
  rw [hres, real_inner_self_eq_norm_sq] at hfull
  have hring : -(2 * γ₀ * ‖piLp2 A (svrgOuter A y m γ₀ γ₁ x₀ n ω) - y‖ ^ 2) +
      γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 * ‖piLp2 A (svrgOuter A y m γ₀ γ₁ x₀ n ω) - y‖ ^ 2 +
      (m : ℝ) * (2 * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ) *
        ‖piLp2 A (svrgOuter A y m γ₀ γ₁ x₀ n ω) - y‖ ^ 2) =
      -((2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
          2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ)) *
        ‖piLp2 A (svrgOuter A y m γ₀ γ₁ x₀ n ω) - y‖ ^ 2) := by ring
  linarith

/-- Full-expectation residual decrease inequality across epoch $n$ for exact-data SVRG iterates
relative to any solution $A x^\dagger = y$. -/
theorem expect_norm_svrgOuter_sub_sol_sq_succ_le [NeZero N] {A : ∀ i : Fin N, X →L[ℝ] Y i}
    {y : PiLp 2 Y} {xdag : X} (hxdag : piLp2 A xdag = y) (m : ℕ) (γ₀ γ₁ : ℝ) (x₀ : X) (n : ℕ) :
    (∫ ω, ‖svrgOuter A y m γ₀ γ₁ x₀ (n + 1) ω - xdag‖ ^ 2 ∂sampleMeasure N) -
      (∫ ω, ‖svrgOuter A y m γ₀ γ₁ x₀ n ω - xdag‖ ^ 2 ∂sampleMeasure N) ≤
      -(2 * γ₁ * (1 - γ₁ * maxSqOpNorm A) / (N : ℝ)) *
          (∑ k ∈ Finset.range m,
            ∫ ω, ‖piLp2 A (svrgInner A y m γ₀ γ₁ x₀ n k ω) - y‖ ^ 2 ∂sampleMeasure N) -
        (2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
          2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ)) *
          ∫ ω, ‖piLp2 A (svrgOuter A y m γ₀ γ₁ x₀ n ω) - y‖ ^ 2 ∂sampleMeasure N := by
  have hcond := condExp_norm_svrgOuter_sub_sol_sq_succ_le hxdag m γ₀ γ₁ x₀ n
  have hint_n : Integrable (fun ω ↦ ‖svrgOuter A y m γ₀ γ₁ x₀ n ω - xdag‖ ^ 2)
      (sampleMeasure N) := DependsOnFinset.integrable
    ((dependsOnFinset_svrgOuter A y m γ₀ γ₁ x₀ n).comp fun x ↦ ‖x - xdag‖ ^ 2)
  have hint_rn : Integrable (fun ω ↦ ‖piLp2 A (svrgOuter A y m γ₀ γ₁ x₀ n ω) - y‖ ^ 2)
      (sampleMeasure N) := DependsOnFinset.integrable
    ((dependsOnFinset_svrgOuter A y m γ₀ γ₁ x₀ n).comp fun x ↦ ‖piLp2 A x - y‖ ^ 2)
  have hint_sum : Integrable
      (fun ω ↦ ∑ k ∈ Finset.range m,
        (sampleMeasure N)[fun ω' ↦
          ‖piLp2 A (svrgInner A y m γ₀ γ₁ x₀ n k ω') - y‖ ^ 2 |
          epochFiltration N m n] ω) (sampleMeasure N) :=
    integrable_finsetSum _ fun k _ ↦ integrable_condExp
  let c₁ := -(2 * γ₁ * (1 - γ₁ * maxSqOpNorm A) / (N : ℝ))
  let c₀ := 2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 - 2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ)
  have hint_ineq := integral_mono_ae (integrable_condExp.sub hint_n)
    ((hint_sum.const_mul c₁).sub (hint_rn.const_mul c₀)) hcond
  dsimp only [Pi.sub_apply] at hint_ineq
  rw [integral_sub integrable_condExp hint_n, integral_condExp (epochFiltration_le N m n),
    integral_sub (hint_sum.const_mul c₁) (hint_rn.const_mul c₀), integral_const_mul,
    integral_const_mul, integral_finsetSum _ fun k _ ↦ integrable_condExp] at hint_ineq
  have hsum_eq : (∑ k ∈ Finset.range m,
      ∫ ω, (sampleMeasure N)[fun ω' ↦
        ‖piLp2 A (svrgInner A y m γ₀ γ₁ x₀ n k ω') - y‖ ^ 2 |
        epochFiltration N m n] ω ∂sampleMeasure N) =
      ∑ k ∈ Finset.range m,
        ∫ ω, ‖piLp2 A (svrgInner A y m γ₀ γ₁ x₀ n k ω) - y‖ ^ 2 ∂sampleMeasure N :=
    Finset.sum_congr rfl fun k _ ↦ integral_condExp (epochFiltration_le N m n)
  rwa [hsum_eq] at hint_ineq

/-- One-step monotonic decrease $\mathbb{E}[\|x_{n+1} - x^\dagger\|^2] \le
\mathbb{E}[\|x_n - x^\dagger\|^2]$ under admissible step sizes. -/
theorem expect_norm_svrgOuter_sub_sol_sq_succ_le_self [NeZero N] {A : ∀ i : Fin N, X →L[ℝ] Y i}
    {y : PiLp 2 Y} {xdag : X} {m : ℕ} {γ₀ γ₁ : ℝ} (hxdag : piLp2 A xdag = y)
    (hγ₁ : 0 < γ₁) (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A)
    (hL₀ : 0 < 2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
      2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ))
    (x₀ : X) (n : ℕ) :
    ∫ ω, ‖svrgOuter A y m γ₀ γ₁ x₀ (n + 1) ω - xdag‖ ^ 2 ∂sampleMeasure N ≤
      ∫ ω, ‖svrgOuter A y m γ₀ γ₁ x₀ n ω - xdag‖ ^ 2 ∂sampleMeasure N := by
  have hdec := expect_norm_svrgOuter_sub_sol_sq_succ_le hxdag m γ₀ γ₁ x₀ n
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range m,
      ∫ ω, ‖piLp2 A (svrgInner A y m γ₀ γ₁ x₀ n k ω) - y‖ ^ 2 ∂sampleMeasure N :=
    Finset.sum_nonneg fun k _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hrn_nn : 0 ≤ ∫ ω, ‖piLp2 A (svrgOuter A y m γ₀ γ₁ x₀ n ω) - y‖ ^ 2 ∂sampleMeasure N :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have ht₁ := mul_nonneg (by positivity : 0 ≤ 2 * γ₁ * (1 - γ₁ * maxSqOpNorm A) / (N : ℝ)) hsum_nn
  have ht₀ := mul_nonneg hL₀.le hrn_nn
  linarith

/-- Antitonicity of $n \mapsto \mathbb{E}[\|x_n - x^\dagger\|^2]$ under admissible step sizes. -/
theorem expect_norm_svrgOuter_sub_sol_sq_antitone [NeZero N] {A : ∀ i : Fin N, X →L[ℝ] Y i}
    {y : PiLp 2 Y} {xdag : X} {m : ℕ} {γ₀ γ₁ : ℝ} (hxdag : piLp2 A xdag = y)
    (hγ₁ : 0 < γ₁) (hL₁ : 0 < 1 - γ₁ * maxSqOpNorm A)
    (hL₀ : 0 < 2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
      2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ))
    (x₀ : X) :
    Antitone (fun n : ℕ ↦ ∫ ω, ‖svrgOuter A y m γ₀ γ₁ x₀ n ω - xdag‖ ^ 2 ∂sampleMeasure N) := by
  exact antitone_nat_of_succ_le fun n ↦
    expect_norm_svrgOuter_sub_sol_sq_succ_le_self hxdag hγ₁ hL₁ hL₀ x₀ n

end PrimalDecrease

section DualDecrease

variable {N : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {Y : Fin N → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
  [∀ i, CompleteSpace (Y i)]

private lemma inner_dual_step_ae [NeZero N] {A : ∀ i : Fin N, X →L[ℝ] Y i} {y : PiLp 2 Y}
    {x₀ xdag : X} {lamdag : PiLp 2 Y} (hxdag : piLp2 A xdag = y)
    (hsc : xdag - x₀ = (piLp2 A).adjoint lamdag) (m : ℕ) (γ₀ γ₁ : ℝ) (n k : ℕ) :
    (sampleMeasure N)[fun ω ↦ ‖svrgDualInner A y m γ₀ γ₁ x₀ n (k + 1) ω - lamdag‖ ^ 2 |
        epochFiltration N m n] ≤ᵐ[sampleMeasure N]
      (sampleMeasure N)[fun ω ↦ ‖svrgDualInner A y m γ₀ γ₁ x₀ n k ω - lamdag‖ ^ 2 |
          epochFiltration N m n] -
        (fun ω ↦ (2 * γ₁ / (N : ℝ)) *
          (sampleMeasure N)[fun ω' ↦ ‖svrgInner A y m γ₀ γ₁ x₀ n k ω' - xdag‖ ^ 2 |
            epochFiltration N m n] ω) +
        (fun ω ↦ (2 * γ₁ ^ 2 / (N : ℝ)) *
          (sampleMeasure N)[fun ω' ↦
            ‖piLp2 A (svrgInner A y m γ₀ γ₁ x₀ n k ω') - y‖ ^ 2 |
            epochFiltration N m n] ω) +
        fun ω ↦ (2 * γ₁ ^ 2 / (N : ℝ)) *
          ‖piLp2 A (svrgOuter A y m γ₀ γ₁ x₀ n ω) - y‖ ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let u : SamplePath N → (X × X) × PiLp 2 Y := fun ω ↦
    ((svrgOuter A y m γ₀ γ₁ x₀ n ω, svrgInner A y m γ₀ γ₁ x₀ n k ω),
      svrgDualInner A y m γ₀ γ₁ x₀ n k ω)
  have hu : DependsOnFinset (pastPairs m n k) u :=
    (((dependsOnFinset_svrgOuter A y m γ₀ γ₁ x₀ n).mono
      (fun p hp ↦ by simp only [mem_pastPairs] at hp ⊢; omega)).prodMk
      (dependsOnFinset_svrgInner A y m γ₀ γ₁ x₀ n k)).prodMk
      (dependsOnFinset_svrgDualInner A y m γ₀ γ₁ x₀ n k)
  let ψ : (X × X) × PiLp 2 Y → Fin N → ℝ :=
    fun p i ↦ ‖p.2 - γ₁ • svrgDualStochStep A y p.1.1 p.1.2 i - lamdag‖ ^ 2
  have hstep_eq : (fun ω ↦ ‖svrgDualInner A y m γ₀ γ₁ x₀ n (k + 1) ω - lamdag‖ ^ 2) =
      fun ω ↦ ψ (u ω) (ω (n, k)) := by ext ω; simp [ψ, u]
  have hcond := DependsOnFinset.condExp_stepFiltration_coord hu ψ
  rw [← hstep_eq] at hcond
  let lk : SamplePath N → ℝ := fun ω ↦ ‖svrgDualInner A y m γ₀ γ₁ x₀ n k ω - lamdag‖ ^ 2
  let ek : SamplePath N → ℝ := fun ω ↦ ‖svrgInner A y m γ₀ γ₁ x₀ n k ω - xdag‖ ^ 2
  let rk : SamplePath N → ℝ := fun ω ↦ ‖piLp2 A (svrgInner A y m γ₀ γ₁ x₀ n k ω) - y‖ ^ 2
  let rs : SamplePath N → ℝ := fun ω ↦
    (2 * γ₁ ^ 2 / (N : ℝ)) * ‖piLp2 A (svrgOuter A y m γ₀ γ₁ x₀ n ω) - y‖ ^ 2
  have hpnt (ω : SamplePath N) : (N : ℝ)⁻¹ • ∑ i : Fin N, ψ (u ω) i ≤
      lk ω - (2 * γ₁ / (N : ℝ)) * ek ω + (2 * γ₁ ^ 2 / (N : ℝ)) * rk ω + rs ω := by
    rw [smul_eq_mul]; dsimp only [ψ, u, lk, ek, rk, rs]
    let xs := svrgOuter A y m γ₀ γ₁ x₀ n ω
    let xk := svrgInner A y m γ₀ γ₁ x₀ n k ω
    let lamk := svrgDualInner A y m γ₀ γ₁ x₀ n k ω
    have hexp (i : Fin N) : ‖lamk - γ₁ • svrgDualStochStep A y xs xk i - lamdag‖ ^ 2 =
        ‖lamk - lamdag‖ ^ 2 + (-(2 * γ₁ * ⟪lamk - lamdag, svrgDualStochStep A y xs xk i⟫_ℝ) +
          γ₁ ^ 2 * ‖svrgDualStochStep A y xs xk i‖ ^ 2) := by
      have hrew : lamk - γ₁ • svrgDualStochStep A y xs xk i - lamdag =
          (lamk - lamdag) - γ₁ • svrgDualStochStep A y xs xk i := by abel
      rw [hrew, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    dsimp only [lamk, xs, xk] at hexp; simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← inner_sum]
    have hsum_step : ∑ i : Fin N, svrgDualStochStep A y xs xk i = piLp2 A xk - y := by
      simpa [smul_smul, mul_inv_cancel₀ hN] using
        congrArg ((N : ℝ) • ·) (sum_svrgDualStochStep A y xs xk)
    rw [hsum_step]
    have hpd : xk - xdag = (piLp2 A).adjoint (lamk - lamdag) := by
      have h1 : xk = x₀ + (piLp2 A).adjoint lamk :=
        svrgInner_eq_add_adjoint_svrgDualInner A y m γ₀ γ₁ x₀ n k ω
      rw [map_sub, ← hsc, h1]; abel
    have hinner_eq : ⟪lamk - lamdag, piLp2 A xk - y⟫_ℝ = ‖xk - xdag‖ ^ 2 := by
      rw [show piLp2 A xk - y = piLp2 A (xk - xdag) by rw [map_sub, hxdag],
        ← ContinuousLinearMap.adjoint_inner_left, ← hpd, real_inner_self_eq_norm_sq]
    rw [hinner_eq]
    have hvar := mul_le_mul_of_nonneg_left (avg_norm_sq_svrgDualStochStep_le A y xs xk)
      (sq_nonneg γ₁)
    have hident : (N : ℝ)⁻¹ * ((N : ℝ) * ‖lamk - lamdag‖ ^ 2 + (-(2 * γ₁ * ‖xk - xdag‖ ^ 2) +
          γ₁ ^ 2 * ∑ i : Fin N, ‖svrgDualStochStep A y xs xk i‖ ^ 2)) =
        ‖lamk - lamdag‖ ^ 2 - (2 * γ₁ / (N : ℝ)) * ‖xk - xdag‖ ^ 2 +
          γ₁ ^ 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖svrgDualStochStep A y xs xk i‖ ^ 2) := by
      field_simp [hN]; ring
    have hvar' : γ₁ ^ 2 * (2 / (N : ℝ) * ‖piLp2 A xs - y‖ ^ 2 +
          2 / (N : ℝ) * ‖piLp2 A xk - y‖ ^ 2) =
        (2 * γ₁ ^ 2 / (N : ℝ)) * ‖piLp2 A xs - y‖ ^ 2 +
          (2 * γ₁ ^ 2 / (N : ℝ)) * ‖piLp2 A xk - y‖ ^ 2 := by ring
    dsimp only [lamk, xs, xk] at hident hvar hvar'; rw [hident]; rw [hvar'] at hvar; linarith
  let a₁ := 2 * γ₁ / (N : ℝ)
  let a₂ := 2 * γ₁ ^ 2 / (N : ℝ)
  let ek' : SamplePath N → ℝ := fun ω ↦ a₁ * ek ω
  let rk' : SamplePath N → ℝ := fun ω ↦ a₂ * rk ω
  have hstep_le :
      (sampleMeasure N)[fun ω ↦ ‖svrgDualInner A y m γ₀ γ₁ x₀ n (k + 1) ω - lamdag‖ ^ 2 |
        stepFiltration N m n k] ≤ᵐ[sampleMeasure N] lk - ek' + rk' + rs :=
    hcond.trans_le (Filter.Eventually.of_forall hpnt)
  have hdep_lk : DependsOnFinset (pastPairs m n k) lk :=
    (dependsOnFinset_svrgDualInner A y m γ₀ γ₁ x₀ n k).comp fun l ↦ ‖l - lamdag‖ ^ 2
  have hdep_ek : DependsOnFinset (pastPairs m n k) ek :=
    (dependsOnFinset_svrgInner A y m γ₀ γ₁ x₀ n k).comp fun x ↦ ‖x - xdag‖ ^ 2
  have hdep_rk : DependsOnFinset (pastPairs m n k) rk :=
    (dependsOnFinset_svrgInner A y m γ₀ γ₁ x₀ n k).comp fun x ↦ ‖piLp2 A x - y‖ ^ 2
  have hdep_rs : DependsOnFinset (pastPairs m n 0) rs :=
    (dependsOnFinset_svrgOuter A y m γ₀ γ₁ x₀ n).comp fun x ↦
      (2 * γ₁ ^ 2 / (N : ℝ)) * ‖piLp2 A x - y‖ ^ 2
  have hint_lk : Integrable lk (sampleMeasure N) := DependsOnFinset.integrable hdep_lk
  have hint_ek : Integrable ek (sampleMeasure N) := DependsOnFinset.integrable hdep_ek
  have hint_rk : Integrable rk (sampleMeasure N) := DependsOnFinset.integrable hdep_rk
  have hint_rs : Integrable rs (sampleMeasure N) := DependsOnFinset.integrable hdep_rs
  have hint_ek' : Integrable ek' (sampleMeasure N) := hint_ek.const_mul a₁
  have hint_rk' : Integrable rk' (sampleMeasure N) := hint_rk.const_mul a₂
  have htower := condExp_condExp_of_le
    (f := fun ω ↦ ‖svrgDualInner A y m γ₀ γ₁ x₀ n (k + 1) ω - lamdag‖ ^ 2) (μ := sampleMeasure N)
    (epochFiltration_le_stepFiltration N m n k) (stepFiltration_le N m n k)
  have hint_mid₁ : Integrable (lk - ek') (sampleMeasure N) := hint_lk.sub hint_ek'
  have hint_mid₂ : Integrable (lk - ek' + rk') (sampleMeasure N) := hint_mid₁.add hint_rk'
  have hmono := condExp_mono (m := epochFiltration N m n) integrable_condExp
    (hint_mid₂.add hint_rs) hstep_le
  have hmul₁ : (sampleMeasure N)[ek' | epochFiltration N m n] =ᵐ[sampleMeasure N]
      fun ω ↦ a₁ * (sampleMeasure N)[ek | epochFiltration N m n] ω :=
    DependsOnFinset.condExp_epochFiltration_mul (DependsOnFinset.const (pastPairs m n 0) a₁) hint_ek
  have hmul₂ : (sampleMeasure N)[rk' | epochFiltration N m n] =ᵐ[sampleMeasure N]
      fun ω ↦ a₂ * (sampleMeasure N)[rk | epochFiltration N m n] ω :=
    DependsOnFinset.condExp_epochFiltration_mul (DependsOnFinset.const (pastPairs m n 0) a₂) hint_rk
  have heq₁ := (condExp_sub hint_lk hint_ek' (epochFiltration N m n)).trans
    (Filter.EventuallyEq.rfl.sub hmul₁)
  have heq₂ := (condExp_add hint_mid₁ hint_rk' (epochFiltration N m n)).trans (heq₁.add hmul₂)
  exact htower.symm.trans_le (hmono.trans_eq
    ((condExp_add hint_mid₂ hint_rs (epochFiltration N m n)).trans
      (heq₂.add (Filter.EventuallyEq.of_eq (DependsOnFinset.condExp_epochFiltration_eq hdep_rs)))))

/-- Epoch-conditional dual iterate decrease inequality under $A x^\dagger = y$ and the source
condition $x^\dagger - x_0 = A^* \lambda^\dagger$. -/
theorem condExp_norm_svrgDualOuter_sub_sq_succ_le [NeZero N] {A : ∀ i : Fin N, X →L[ℝ] Y i}
    {y : PiLp 2 Y} {x₀ xdag : X} {lamdag : PiLp 2 Y}
    (hxdag : piLp2 A xdag = y)
    (hsc : xdag - x₀ = (piLp2 A).adjoint lamdag) (m : ℕ) (γ₀ γ₁ : ℝ) (n : ℕ) :
    (sampleMeasure N)[fun ω ↦ ‖svrgDualOuter A y m γ₀ γ₁ x₀ (n + 1) ω - lamdag‖ ^ 2 |
        epochFiltration N m n] -
      (fun ω ↦ ‖svrgDualOuter A y m γ₀ γ₁ x₀ n ω - lamdag‖ ^ 2) ≤ᵐ[sampleMeasure N]
      fun ω ↦ -2 * γ₀ * ‖svrgOuter A y m γ₀ γ₁ x₀ n ω - xdag‖ ^ 2 -
        (2 * γ₁ / (N : ℝ)) *
          (∑ k ∈ Finset.range m,
            (sampleMeasure N)[fun ω' ↦ ‖svrgInner A y m γ₀ γ₁ x₀ n k ω' - xdag‖ ^ 2 |
              epochFiltration N m n] ω) +
        (2 * γ₁ ^ 2 / (N : ℝ)) *
          (∑ k ∈ Finset.range m,
            (sampleMeasure N)[fun ω' ↦
              ‖piLp2 A (svrgInner A y m γ₀ γ₁ x₀ n k ω') - y‖ ^ 2 |
              epochFiltration N m n] ω) +
        (γ₀ ^ 2 + 2 * (m : ℝ) * γ₁ ^ 2 / (N : ℝ)) *
          ‖piLp2 A (svrgOuter A y m γ₀ γ₁ x₀ n ω) - y‖ ^ 2 := by
  have htele : ∀ j : ℕ,
      (sampleMeasure N)[fun ω ↦ ‖svrgDualInner A y m γ₀ γ₁ x₀ n j ω - lamdag‖ ^ 2 |
          epochFiltration N m n] ≤ᵐ[sampleMeasure N]
        fun ω ↦ ‖svrgDualInner A y m γ₀ γ₁ x₀ n 0 ω - lamdag‖ ^ 2 -
          (2 * γ₁ / (N : ℝ)) *
            (∑ k ∈ Finset.range j,
              (sampleMeasure N)[fun ω' ↦ ‖svrgInner A y m γ₀ γ₁ x₀ n k ω' - xdag‖ ^ 2 |
                epochFiltration N m n] ω) +
          (2 * γ₁ ^ 2 / (N : ℝ)) *
            (∑ k ∈ Finset.range j,
              (sampleMeasure N)[fun ω' ↦
                ‖piLp2 A (svrgInner A y m γ₀ γ₁ x₀ n k ω') - y‖ ^ 2 |
                epochFiltration N m n] ω) +
          (j : ℝ) * ((2 * γ₁ ^ 2 / (N : ℝ)) *
            ‖piLp2 A (svrgOuter A y m γ₀ γ₁ x₀ n ω) - y‖ ^ 2) := by
    intro j; induction j with
    | zero =>
      rw [DependsOnFinset.condExp_epochFiltration_eq
        ((dependsOnFinset_svrgDualInner A y m γ₀ γ₁ x₀ n 0).comp fun l ↦ ‖l - lamdag‖ ^ 2)]
      exact Filter.Eventually.of_forall fun ω ↦ by simp
    | succ j ih =>
      filter_upwards [inner_dual_step_ae hxdag hsc m γ₀ γ₁ n j, ih] with ω hstepω ihω
      rw [Finset.sum_range_succ, Finset.sum_range_succ]; push_cast [Nat.cast_add, Nat.cast_one]
      dsimp only [Pi.add_apply, Pi.sub_apply] at hstepω ihω ⊢; linarith
  have houter_eq : (fun ω ↦ ‖svrgDualOuter A y m γ₀ γ₁ x₀ (n + 1) ω - lamdag‖ ^ 2) =
      fun ω ↦ ‖svrgDualInner A y m γ₀ γ₁ x₀ n m ω - lamdag‖ ^ 2 := by ext ω; rw [svrgDualOuter_succ]
  rw [houter_eq]
  filter_upwards [htele m] with ω hω
  dsimp only [Pi.sub_apply] at hω ⊢
  have hzero_step : ‖svrgDualInner A y m γ₀ γ₁ x₀ n 0 ω - lamdag‖ ^ 2 =
      ‖svrgDualOuter A y m γ₀ γ₁ x₀ n ω - lamdag‖ ^ 2 -
        2 * γ₀ * ‖svrgOuter A y m γ₀ γ₁ x₀ n ω - xdag‖ ^ 2 +
        γ₀ ^ 2 * ‖piLp2 A (svrgOuter A y m γ₀ γ₁ x₀ n ω) - y‖ ^ 2 := by
    rw [svrgDualInner_zero]
    let lamn := svrgDualOuter A y m γ₀ γ₁ x₀ n ω
    let xn := svrgOuter A y m γ₀ γ₁ x₀ n ω
    have hrew : lamn - γ₀ • (piLp2 A xn - y) - lamdag =
        (lamn - lamdag) - γ₀ • (piLp2 A xn - y) := by abel
    rw [hrew, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hpd : xn - xdag = (piLp2 A).adjoint (lamn - lamdag) := by
      have h1 := svrgOuter_eq_add_adjoint_svrgDualOuter A y m γ₀ γ₁ x₀ n ω
      change xn = x₀ + (piLp2 A).adjoint lamn at h1
      rw [map_sub, ← hsc, h1]; abel
    have hinner_eq : ⟪lamn - lamdag, piLp2 A xn - y⟫_ℝ = ‖xn - xdag‖ ^ 2 := by
      rw [show piLp2 A xn - y = piLp2 A (xn - xdag) by rw [map_sub, hxdag],
        ← ContinuousLinearMap.adjoint_inner_left, ← hpd, real_inner_self_eq_norm_sq]
    rw [hinner_eq]; ring
  rw [hzero_step] at hω
  have hring : γ₀ ^ 2 * ‖piLp2 A (svrgOuter A y m γ₀ γ₁ x₀ n ω) - y‖ ^ 2 +
      (m : ℝ) * (2 * γ₁ ^ 2 / (N : ℝ) * ‖piLp2 A (svrgOuter A y m γ₀ γ₁ x₀ n ω) - y‖ ^ 2) =
      (γ₀ ^ 2 + 2 * (m : ℝ) * γ₁ ^ 2 / (N : ℝ)) *
        ‖piLp2 A (svrgOuter A y m γ₀ γ₁ x₀ n ω) - y‖ ^ 2 := by ring
  linarith

/-- Full-expectation dual iterate decrease inequality
$\mathbb{E}[\|\lambda_{n+1} - \lambda^\dagger\|^2] - \mathbb{E}[\|\lambda_n - \lambda^\dagger\|^2]
\le -2\gamma_0 \mathbb{E}[\|x_n - x^\dagger\|^2] -
\frac{2\gamma_1}{N} \sum_{k=0}^{m-1} \mathbb{E}[\|x_{n,k} - x^\dagger\|^2] +
\frac{2\gamma_1^2}{N} \sum_{k=0}^{m-1} \mathbb{E}[\|A x_{n,k} - y\|^2] +
(\gamma_0^2 + \frac{2 m \gamma_1^2}{N}) \mathbb{E}[\|A x_n - y\|^2]$. -/
theorem expect_norm_svrgDualOuter_sub_sq_succ_le [NeZero N] {A : ∀ i : Fin N, X →L[ℝ] Y i}
    {y : PiLp 2 Y} {x₀ xdag : X} {lamdag : PiLp 2 Y}
    (hxdag : piLp2 A xdag = y)
    (hsc : xdag - x₀ = (piLp2 A).adjoint lamdag) (m : ℕ) (γ₀ γ₁ : ℝ) (n : ℕ) :
    (∫ ω, ‖svrgDualOuter A y m γ₀ γ₁ x₀ (n + 1) ω - lamdag‖ ^ 2 ∂sampleMeasure N) -
      (∫ ω, ‖svrgDualOuter A y m γ₀ γ₁ x₀ n ω - lamdag‖ ^ 2 ∂sampleMeasure N) ≤
      -2 * γ₀ * (∫ ω, ‖svrgOuter A y m γ₀ γ₁ x₀ n ω - xdag‖ ^ 2 ∂sampleMeasure N) -
        (2 * γ₁ / (N : ℝ)) *
          (∑ k ∈ Finset.range m,
            ∫ ω, ‖svrgInner A y m γ₀ γ₁ x₀ n k ω - xdag‖ ^ 2 ∂sampleMeasure N) +
        (2 * γ₁ ^ 2 / (N : ℝ)) *
          (∑ k ∈ Finset.range m,
            ∫ ω, ‖piLp2 A (svrgInner A y m γ₀ γ₁ x₀ n k ω) - y‖ ^ 2 ∂sampleMeasure N) +
        (γ₀ ^ 2 + 2 * (m : ℝ) * γ₁ ^ 2 / (N : ℝ)) *
          ∫ ω, ‖piLp2 A (svrgOuter A y m γ₀ γ₁ x₀ n ω) - y‖ ^ 2 ∂sampleMeasure N := by
  have hcond := condExp_norm_svrgDualOuter_sub_sq_succ_le hxdag hsc m γ₀ γ₁ n
  have hint_lam : Integrable (fun ω ↦ ‖svrgDualOuter A y m γ₀ γ₁ x₀ n ω - lamdag‖ ^ 2)
      (sampleMeasure N) := DependsOnFinset.integrable
    ((dependsOnFinset_svrgDualOuter A y m γ₀ γ₁ x₀ n).comp fun l ↦ ‖l - lamdag‖ ^ 2)
  have hint_en : Integrable (fun ω ↦ ‖svrgOuter A y m γ₀ γ₁ x₀ n ω - xdag‖ ^ 2)
      (sampleMeasure N) := DependsOnFinset.integrable
    ((dependsOnFinset_svrgOuter A y m γ₀ γ₁ x₀ n).comp fun x ↦ ‖x - xdag‖ ^ 2)
  have hint_rn : Integrable (fun ω ↦ ‖piLp2 A (svrgOuter A y m γ₀ γ₁ x₀ n ω) - y‖ ^ 2)
      (sampleMeasure N) := DependsOnFinset.integrable
    ((dependsOnFinset_svrgOuter A y m γ₀ γ₁ x₀ n).comp fun x ↦ ‖piLp2 A x - y‖ ^ 2)
  have hint_sum_e : Integrable
      (fun ω ↦ ∑ k ∈ Finset.range m,
        (sampleMeasure N)[fun ω' ↦ ‖svrgInner A y m γ₀ γ₁ x₀ n k ω' - xdag‖ ^ 2 |
          epochFiltration N m n] ω) (sampleMeasure N) :=
    integrable_finsetSum _ fun k _ ↦ integrable_condExp
  have hint_sum_r : Integrable
      (fun ω ↦ ∑ k ∈ Finset.range m,
        (sampleMeasure N)[fun ω' ↦
          ‖piLp2 A (svrgInner A y m γ₀ γ₁ x₀ n k ω') - y‖ ^ 2 |
          epochFiltration N m n] ω) (sampleMeasure N) :=
    integrable_finsetSum _ fun k _ ↦ integrable_condExp
  let t₁ : SamplePath N → ℝ := fun ω ↦ -2 * γ₀ * ‖svrgOuter A y m γ₀ γ₁ x₀ n ω - xdag‖ ^ 2
  let t₂ : SamplePath N → ℝ := fun ω ↦ (2 * γ₁ / (N : ℝ)) * (∑ k ∈ Finset.range m,
    (sampleMeasure N)[fun ω' ↦ ‖svrgInner A y m γ₀ γ₁ x₀ n k ω' - xdag‖ ^ 2 |
      epochFiltration N m n] ω)
  let t₃ : SamplePath N → ℝ := fun ω ↦ (2 * γ₁ ^ 2 / (N : ℝ)) * (∑ k ∈ Finset.range m,
    (sampleMeasure N)[fun ω' ↦
      ‖piLp2 A (svrgInner A y m γ₀ γ₁ x₀ n k ω') - y‖ ^ 2 |
      epochFiltration N m n] ω)
  let t₄ : SamplePath N → ℝ := fun ω ↦ (γ₀ ^ 2 + 2 * (m : ℝ) * γ₁ ^ 2 / (N : ℝ)) *
    ‖piLp2 A (svrgOuter A y m γ₀ γ₁ x₀ n ω) - y‖ ^ 2
  have ht₁ : Integrable t₁ (sampleMeasure N) := hint_en.const_mul (-2 * γ₀)
  have ht₂ : Integrable t₂ (sampleMeasure N) := hint_sum_e.const_mul (2 * γ₁ / (N : ℝ))
  have ht₃ : Integrable t₃ (sampleMeasure N) := hint_sum_r.const_mul (2 * γ₁ ^ 2 / (N : ℝ))
  have ht₄ : Integrable t₄ (sampleMeasure N) :=
    hint_rn.const_mul (γ₀ ^ 2 + 2 * (m : ℝ) * γ₁ ^ 2 / (N : ℝ))
  have ht12 : Integrable (fun ω ↦ t₁ ω - t₂ ω) (sampleMeasure N) := ht₁.sub ht₂
  have ht123 : Integrable (fun ω ↦ t₁ ω - t₂ ω + t₃ ω) (sampleMeasure N) := ht12.add ht₃
  have hint_ineq := integral_mono_ae (integrable_condExp.sub hint_lam) (ht123.add ht₄) hcond
  dsimp only [Pi.sub_apply, Pi.add_apply] at hint_ineq
  rw [integral_sub integrable_condExp hint_lam, integral_condExp (epochFiltration_le N m n),
    integral_add ht123 ht₄, integral_add ht12 ht₃, integral_sub ht₁ ht₂] at hint_ineq
  dsimp only [t₁, t₂, t₃, t₄] at hint_ineq
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun k _ ↦ integrable_condExp),
    integral_finsetSum _ (fun k _ ↦ integrable_condExp)] at hint_ineq
  have hs₁ : (∑ k ∈ Finset.range m,
      ∫ ω, (sampleMeasure N)[fun ω' ↦ ‖svrgInner A y m γ₀ γ₁ x₀ n k ω' - xdag‖ ^ 2 |
        epochFiltration N m n] ω ∂sampleMeasure N) =
      ∑ k ∈ Finset.range m, ∫ ω, ‖svrgInner A y m γ₀ γ₁ x₀ n k ω - xdag‖ ^ 2 ∂sampleMeasure N :=
    Finset.sum_congr rfl fun k _ ↦ integral_condExp (epochFiltration_le N m n)
  have hs₂ : (∑ k ∈ Finset.range m,
      ∫ ω, (sampleMeasure N)[fun ω' ↦
        ‖piLp2 A (svrgInner A y m γ₀ γ₁ x₀ n k ω') - y‖ ^ 2 |
        epochFiltration N m n] ω ∂sampleMeasure N) =
      ∑ k ∈ Finset.range m,
        ∫ ω, ‖piLp2 A (svrgInner A y m γ₀ γ₁ x₀ n k ω) - y‖ ^ 2 ∂sampleMeasure N :=
    Finset.sum_congr rfl fun k _ ↦ integral_condExp (epochFiltration_le N m n)
  rwa [hs₁, hs₂] at hint_ineq

end DualDecrease

end Papers.arxiv_2403_12460
