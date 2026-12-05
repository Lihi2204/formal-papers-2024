module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aritra Mitra,
   "A Simple Finite-Time Analysis of TD Learning with Linear Function Approximation",
   arXiv:2403.02476 (v1), https://arxiv.org/abs/2403.02476. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02476.Convergence

/-!
# Nonlinear and Perturbed Stochastic Approximation under Markovian Sampling

This module formalizes Section 4 (`\label{sec:applications}`) of Aritra Mitra, *"A Simple
Finite-Time Analysis of TD Learning with Linear Function Approximation"* (`arXiv:2403.02476v1`):

1. **Nonlinear stochastic approximation setup (`\eqref{eqn:SA}`, Assumptions `\ref{ass:lips}` and
   `\ref{ass:diss}`)**:
   - `steadySaDirection`: steady-state mean field $\bar{g}(\theta) = \mathbb{E}_{X \sim \pi}
     [g(\theta; X)]$.
   - `IsUniformLipschitzSA`: uniform Lipschitz and linear growth condition (`\ref{ass:lips}`,
     `\eqref{eqn:gennormgrad}`):
     $\|g(\theta_1; x) - g(\theta_2; x)\| \le L\|\theta_1 - \theta_2\|$ and
     $\|g(\theta; x)\| \le L(\|\theta\| + \sigma)$ with $L, \sigma \ge 1$.
   - `IsStronglyMonotoneSA`: strong monotonicity condition (`\ref{ass:diss}`):
     $\bar{g}(\theta^*) = 0$ and
     $\langle \theta - \theta^*, \bar{g}(\theta) - \bar{g}(\theta^*) \rangle \le
     -\beta\|\theta - \theta^*\|^2$ with $\beta > 0$.
   - `norm_root_le_div_mul`: automatic root bound $\|\theta^*\| \le \frac{L}{\beta}\sigma$ deduced
     from `IsUniformLipschitzSA` and `IsStronglyMonotoneSA`.
2. **Finite-time convergence of nonlinear SA (Theorem `\ref{thm:nonlinearSA}`)**:
   - `saIterate`, `saSqErr`, `saDisturbance`, `saBound`, and `betaBar`
     ($\bar{\beta} = \min\{\beta, 1/\beta\}$).
   - `saSqErr_succ_le`: one-step mean-square recursion.
   - `saSqErr_le_of_le`, `saDrift_sq_le`, `saDisturbance_le`: base case, $\tau$-step drift, and
     Markov disturbance bounds.
   - `saSqErr_le_of_stepSize`, `saSqErr_succ_contract_le`, and `exists_stepSize_factor_nonlinearSA`:
     uniform boundedness $d_t \le B$ for all $t \ge 0$ and linear contraction
     $d_{t+1} \le (1 - \alpha \beta) d_t + O(\alpha^2 L^2 \tau B)$ for $t \ge \tau$.
   - `tdLearning_isNonlinearSA`: instantiation showing that TD(0) with linear function
     approximation satisfies `IsUniformLipschitzSA` and `IsStronglyMonotoneSA`.
3. **Inexact / perturbed stochastic approximation decomposition (`\eqref{eqn:inexactSA}`,
   line 436)**:
   - `inexactSaIterate`, `inexactSaIterate_succ_eq_decomp`, and `delayedSaDirection`.

## Main declarations

- `Papers.«arxiv-2403.02476».steadySaDirection`,
  `Papers.«arxiv-2403.02476».IsUniformLipschitzSA`,
  `Papers.«arxiv-2403.02476».IsStronglyMonotoneSA`,
  `Papers.«arxiv-2403.02476».betaBar`,
  `Papers.«arxiv-2403.02476».saBound`,
  `Papers.«arxiv-2403.02476».saIterate`,
  `Papers.«arxiv-2403.02476».saSqErr`,
  `Papers.«arxiv-2403.02476».saDisturbance`,
  `Papers.«arxiv-2403.02476».saSqErr_le_of_stepSize`,
  `Papers.«arxiv-2403.02476».saSqErr_succ_contract_le`,
  `Papers.«arxiv-2403.02476».exists_stepSize_factor_nonlinearSA`,
  `Papers.«arxiv-2403.02476».tdLearning_isNonlinearSA`,
  `Papers.«arxiv-2403.02476».inexactSaIterate`,
  `Papers.«arxiv-2403.02476».inexactSaIterate_succ_eq_decomp`.

## Source correspondence

- `main.tex` (Section 4, Assumptions `\ref{ass:lips}` and
  `\ref{ass:diss}`, Theorem `\ref{thm:nonlinearSA}`, and `\eqref{eqn:inexactSA}`, lines 389--440).
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology
open Filter Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

namespace Papers.arxiv_2403_02476

/-! ### 1. Assumptions `\ref{ass:lips}` and `\ref{ass:diss}` for Nonlinear SA -/

section NonlinearSAAssumptions

variable {X : Type*} [Fintype X] {d : ℕ}

/-- Steady-state nonlinear SA vector field $\bar{g}(\theta) = \mathbb{E}_{X \sim \pi}[g(\theta; X)]
= \sum_{x \in \mathcal{X}} \pi(x) g(\theta; x)$ (`main.tex` line 393). -/
noncomputable def steadySaDirection (π : X → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ x : X, π x • g θ x

lemma steadySaDirection_def (π : X → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    steadySaDirection π g θ = ∑ x : X, π x • g θ x := rfl

/-- **Assumption `\ref{ass:lips}` (`\eqref{eqn:gennormgrad}`, Uniform Lipschitzness and linear
growth):** there exist $L, \sigma \ge 1$ such that
$\|g(\theta_1; x) - g(\theta_2; x)\| \le L \|\theta_1 - \theta_2\|$ and
$\|g(\theta; x)\| \le L(\|\theta\| + \sigma)$ for all $\theta, \theta_1, \theta_2 \in \mathbb{R}^d$
and all $x \in \mathcal{X}$. -/
structure IsUniformLipschitzSA
    (g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)) (L σ : ℝ) : Prop where
  /-- Lower bound $1 \le L$. -/
  one_le_L : 1 ≤ L
  /-- Lower bound $1 \le \sigma$. -/
  one_le_sigma : 1 ≤ σ
  /-- Uniform Lipschitz continuity in $\theta$. -/
  lipschitz : ∀ θ₁ θ₂ : EuclideanSpace ℝ (Fin d), ∀ x : X, ‖g θ₁ x - g θ₂ x‖ ≤ L * ‖θ₁ - θ₂‖
  /-- Uniform linear growth bound (`\eqref{eqn:gennormgrad}`). -/
  norm_le : ∀ θ : EuclideanSpace ℝ (Fin d), ∀ x : X, ‖g θ x‖ ≤ L * (‖θ‖ + σ)

/-- **Assumption `\ref{ass:diss}` (Strong monotonicity):**
$\theta^*$ satisfies $\bar{g}(\theta^*) = 0$ and there exists $\beta > 0$ such that
$\langle \theta - \theta^*, \bar{g}(\theta) - \bar{g}(\theta^*) \rangle \le
-\beta \|\theta - \theta^*\|^2$ for all $\theta \in \mathbb{R}^d$. -/
structure IsStronglyMonotoneSA (π : X → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (θStar : EuclideanSpace ℝ (Fin d)) (β : ℝ) : Prop where
  /-- Root condition $\bar{g}(\theta^*) = 0$. -/
  root : steadySaDirection π g θStar = 0
  /-- Strict positivity $\beta > 0$. -/
  beta_pos : 0 < β
  /-- Strong monotonicity inequality. -/
  monotone : ∀ θ : EuclideanSpace ℝ (Fin d),
    ⟪θ - θStar, steadySaDirection π g θ - steadySaDirection π g θStar⟫ ≤
      -β * ‖θ - θStar‖ ^ 2

lemma IsUniformLipschitzSA.steady_lipschitz {π : X → ℝ} (hπ : IsProbDist π)
    {g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)} {L σ : ℝ}
    (hLip : IsUniformLipschitzSA g L σ) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    ‖steadySaDirection π g θ₁ - steadySaDirection π g θ₂‖ ≤ L * ‖θ₁ - θ₂‖ := by
  simp only [steadySaDirection_def, ← Finset.sum_sub_distrib, ← smul_sub]
  calc ‖∑ x : X, π x • (g θ₁ x - g θ₂ x)‖
      ≤ ∑ x : X, ‖π x • (g θ₁ x - g θ₂ x)‖ := norm_sum_le _ _
    _ = ∑ x : X, π x * ‖g θ₁ x - g θ₂ x‖ :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hπ.nonneg x)]
    _ ≤ ∑ x : X, π x * (L * ‖θ₁ - θ₂‖) :=
        Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left (hLip.lipschitz θ₁ θ₂ x) (hπ.nonneg x)
    _ = L * ‖θ₁ - θ₂‖ := by rw [← Finset.sum_mul, hπ.sum_eq_one, one_mul]

lemma IsUniformLipschitzSA.steady_norm_le {π : X → ℝ} (hπ : IsProbDist π)
    {g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)} {L σ : ℝ}
    (hLip : IsUniformLipschitzSA g L σ) (θ : EuclideanSpace ℝ (Fin d)) :
    ‖steadySaDirection π g θ‖ ≤ L * (‖θ‖ + σ) := by
  simp only [steadySaDirection_def]
  calc ‖∑ x : X, π x • g θ x‖
      ≤ ∑ x : X, ‖π x • g θ x‖ := norm_sum_le _ _
    _ = ∑ x : X, π x * ‖g θ x‖ :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hπ.nonneg x)]
    _ ≤ ∑ x : X, π x * (L * (‖θ‖ + σ)) :=
        Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left (hLip.norm_le θ x) (hπ.nonneg x)
    _ = L * (‖θ‖ + σ) := by rw [← Finset.sum_mul, hπ.sum_eq_one, one_mul]

/-- Automatic root bound $\|\theta^*\| \le \frac{L}{\beta}\sigma$ deduced from Assumptions
`\ref{ass:lips}` and `\ref{ass:diss}` by evaluating strong monotonicity at $\theta = 0$. -/
theorem norm_root_le_div_mul {π : X → ℝ} (hπ : IsProbDist π)
    {g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    {L σ : ℝ} (hLip : IsUniformLipschitzSA g L σ)
    {θStar : EuclideanSpace ℝ (Fin d)} {β : ℝ} (hMon : IsStronglyMonotoneSA π g θStar β) :
    ‖θStar‖ ≤ (L / β) * σ := by
  have hm0 := hMon.monotone 0
  rw [hMon.root, sub_zero, zero_sub, inner_neg_left, norm_neg] at hm0
  have hcs : ⟪θStar, steadySaDirection π g 0⟫ ≤ ‖θStar‖ * ‖steadySaDirection π g 0‖ :=
    real_inner_le_norm _ _
  have hg0 : ‖steadySaDirection π g 0‖ ≤ L * σ := by
    have h := hLip.steady_norm_le hπ 0
    simpa using h
  have hquad : β * ‖θStar‖ ^ 2 ≤ ‖θStar‖ * (L * σ) := by
    have h1 : ‖θStar‖ * ‖steadySaDirection π g 0‖ ≤ ‖θStar‖ * (L * σ) :=
      mul_le_mul_of_nonneg_left hg0 (norm_nonneg _)
    linarith
  by_cases h0 : ‖θStar‖ = 0
  · rw [h0]
    have hL0 : 0 ≤ L := by linarith [hLip.one_le_L]
    have hσ0 : 0 ≤ σ := by linarith [hLip.one_le_sigma]
    exact mul_nonneg (div_nonneg hL0 hMon.beta_pos.le) hσ0
  · have hpos : 0 < ‖θStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hmul : β * ‖θStar‖ ≤ L * σ := by
      have hdiv : ‖θStar‖ * (β * ‖θStar‖) ≤ ‖θStar‖ * (L * σ) := by linarith [sq ‖θStar‖]
      exact le_of_mul_le_mul_left hdiv hpos
    rw [div_mul_eq_mul_div, le_div_iff₀ hMon.beta_pos]
    linarith

/-- Centered linear growth bound $\|g(\theta; x)\| \le L\big(\|\theta - \theta^*\| +
(1 + L/\beta)\sigma\big)$. -/
lemma IsUniformLipschitzSA.norm_le_centered {π : X → ℝ} (hπ : IsProbDist π)
    {g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    {L σ : ℝ} (hLip : IsUniformLipschitzSA g L σ)
    {θStar : EuclideanSpace ℝ (Fin d)} {β : ℝ} (hMon : IsStronglyMonotoneSA π g θStar β)
    (θ : EuclideanSpace ℝ (Fin d)) (x : X) :
    ‖g θ x‖ ≤ L * (‖θ - θStar‖ + (1 + L / β) * σ) := by
  have hL_nn : 0 ≤ L := by linarith [hLip.one_le_L]
  have hroot := norm_root_le_div_mul hπ hLip hMon
  have htri : ‖θ‖ ≤ ‖θ - θStar‖ + ‖θStar‖ := by
    calc ‖θ‖ = ‖(θ - θStar) + θStar‖ := by rw [sub_add_cancel]
      _ ≤ ‖θ - θStar‖ + ‖θStar‖ := norm_add_le _ _
  calc ‖g θ x‖ ≤ L * (‖θ‖ + σ) := hLip.norm_le θ x
    _ ≤ L * (‖θ - θStar‖ + ‖θStar‖ + σ) := by gcongr
    _ ≤ L * (‖θ - θStar‖ + (L / β) * σ + σ) := by gcongr
    _ = L * (‖θ - θStar‖ + (1 + L / β) * σ) := by ring

end NonlinearSAAssumptions

/-! ### 2. Nonlinear SA Recursion and Theorem `\ref{thm:nonlinearSA}` -/

section NonlinearSAConvergence

variable {X : Type*} [Fintype X] {d : ℕ}

/-- Effective monotonicity parameter $\bar{\beta} \triangleq \min\{\beta, 1/\beta\}$ from
Theorem `\ref{thm:nonlinearSA}` (`main.tex` line 417). -/
noncomputable def betaBar (β : ℝ) : ℝ := min β (1 / β)

lemma betaBar_def (β : ℝ) : betaBar β = min β (1 / β) := rfl

lemma betaBar_pos {β : ℝ} (hβ : 0 < β) : 0 < betaBar β :=
  lt_min hβ (one_div_pos.mpr hβ)

lemma betaBar_le_beta (β : ℝ) : betaBar β ≤ β := min_le_left _ _

lemma betaBar_le_one {β : ℝ} (hβ : 0 < β) : betaBar β ≤ 1 := by
  by_cases h1 : β ≤ 1
  · exact (betaBar_le_beta β).trans h1
  · push Not at h1
    have hdiv : 1 / β ≤ 1 := (div_le_one hβ).mpr h1.le
    exact (min_le_right β (1 / β)).trans hdiv

/-- Uniform iterate bound constant $B \triangleq 10 \max\{\|\theta_0 - \theta^*\|^2, \sigma^2\}$
for nonlinear SA (`main.tex` line 417). -/
noncomputable def saBound (θ₀ θStar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) : ℝ :=
  10 * max (‖θ₀ - θStar‖ ^ 2) (σ ^ 2)

lemma saBound_def (θ₀ θStar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    saBound θ₀ θStar σ = 10 * max (‖θ₀ - θStar‖ ^ 2) (σ ^ 2) := rfl

lemma sigma_sq_le_saBound (θ₀ θStar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    σ ^ 2 ≤ saBound θ₀ θStar σ := by
  rw [saBound_def]
  linarith [le_max_right (‖θ₀ - θStar‖ ^ 2) (σ ^ 2), sq_nonneg σ]

lemma norm_sub_sq_le_saBound (θ₀ θStar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    ‖θ₀ - θStar‖ ^ 2 ≤ saBound θ₀ θStar σ := by
  rw [saBound_def]
  linarith [le_max_left (‖θ₀ - θStar‖ ^ 2) (σ ^ 2), sq_nonneg ‖θ₀ - θStar‖]

lemma saBound_pos (θ₀ θStar : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : 1 ≤ σ) :
    0 < saBound θ₀ θStar σ := by
  have h1 : (1 : ℝ) ≤ σ ^ 2 := by nlinarith
  linarith [sigma_sq_le_saBound θ₀ θStar σ]

/-- Nonlinear stochastic approximation recursion $\theta_{t+1}(\omega) = \theta_t(\omega) +
\alpha g(\theta_t(\omega); \omega_t)$ (`\eqref{eqn:SA}`). -/
noncomputable def saIterate (g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → (ℕ → X) → EuclideanSpace ℝ (Fin d)
  | 0, _ => θ₀
  | t + 1, ω => saIterate g α θ₀ t ω + α • g (saIterate g α θ₀ t ω) (ω t)

omit [Fintype X] in
@[simp]
lemma saIterate_zero (g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → X) :
    saIterate g α θ₀ 0 ω = θ₀ := rfl

omit [Fintype X] in
@[simp]
lemma saIterate_succ (g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → X) :
    saIterate g α θ₀ (t + 1) ω =
      saIterate g α θ₀ t ω + α • g (saIterate g α θ₀ t ω) (ω t) := rfl

omit [Fintype X] in
lemma factorsThroughPrefix_saIterate
    (g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    FactorsThroughPrefix t (saIterate g α θ₀ t) := by
  induction t with
  | zero => exact factorsThroughPrefix_const 0 θ₀
  | succ t ih =>
    intro ω₁ ω₂ h
    dsimp only [saIterate]
    rw [ih ω₁ ω₂ fun i ↦ h ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_succ (t + 1))⟩,
      h ⟨t, Nat.lt_succ_of_le (Nat.le_succ t)⟩]

/-- Mean-squared parameter error $d_t \triangleq \mathbb{E}[\|\theta_t - \theta^*\|^2]$ for
nonlinear SA (`main.tex` line 419). -/
noncomputable def saSqErr [MeasurableSpace X] (P_path : Measure (ℕ → X))
    (g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (θ₀ θStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  ∫ ω : ℕ → X, ‖saIterate g α θ₀ t ω - θStar‖ ^ 2 ∂P_path

omit [Fintype X] in
lemma saSqErr_def [MeasurableSpace X] (P_path : Measure (ℕ → X))
    (g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (θ₀ θStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    saSqErr P_path g α θ₀ θStar t =
      ∫ ω : ℕ → X, ‖saIterate g α θ₀ t ω - θStar‖ ^ 2 ∂P_path := rfl

omit [Fintype X] in
lemma saSqErr_nonneg [MeasurableSpace X] (P_path : Measure (ℕ → X))
    (g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (θ₀ θStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    0 ≤ saSqErr P_path g α θ₀ θStar t :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Markov sampling disturbance $e_t \triangleq \mathbb{E}[\langle \theta_t - \theta^*,
g(\theta_t; X_t) - \bar{g}(\theta_t) \rangle]$ for nonlinear SA. -/
noncomputable def saDisturbance [MeasurableSpace X] (P_path : Measure (ℕ → X)) (π : X → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (θ₀ θStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  ∫ ω : ℕ → X,
    ⟪saIterate g α θ₀ t ω - θStar,
      g (saIterate g α θ₀ t ω) (ω t) - steadySaDirection π g (saIterate g α θ₀ t ω)⟫ ∂P_path

lemma saDisturbance_def [MeasurableSpace X] (P_path : Measure (ℕ → X)) (π : X → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (θ₀ θStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    saDisturbance P_path π g α θ₀ θStar t =
      ∫ ω : ℕ → X,
        ⟪saIterate g α θ₀ t ω - θStar,
          g (saIterate g α θ₀ t ω) (ω t) -
            steadySaDirection π g (saIterate g α θ₀ t ω)⟫ ∂P_path := rfl

private lemma integrable_finset_sum_sa {α E ι : Type*} [NormedAddCommGroup E]
    {m₀ : MeasurableSpace α} {μ : Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfun : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_sa {α E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m₀ : MeasurableSpace α} {μ : Measure α} (s : Finset ι)
    {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfun : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [hfun, integral_add (hf i (Finset.mem_insert_self i s))
        (integrable_finset_sum_sa s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert hi, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma sq_sum_le_card_mul_sum_sq_sa {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) f
  simpa using hcs

private lemma two_mul_le_inv_mul_add_mul_sa {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    2 * a * b ≤ (1 / c) * a ^ 2 + c * b ^ 2 := by
  have hsq : 0 ≤ (a - c * b) ^ 2 := sq_nonneg _
  have hle : (2 * a * b - c * b ^ 2) * c ≤ a ^ 2 := by nlinarith
  have hdiv : 2 * a * b - c * b ^ 2 ≤ a ^ 2 / c := (le_div_iff₀ hc).mpr hle
  linarith [show (1 / c) * a ^ 2 = a ^ 2 / c by ring]

private lemma one_add_mul_pow_lt_two_sa {x : ℝ} (hx0 : 0 ≤ x) {τ : ℕ}
    (hstep : 8 * x * (τ : ℝ) ≤ 1) :
    (1 + x) ^ τ < 2 := by
  have hexp1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hpow_le : (1 + x) ^ τ ≤ Real.exp (x * (τ : ℝ)) := by
    calc (1 + x) ^ τ ≤ (Real.exp x) ^ τ := pow_le_pow_left₀ (by linarith) hexp1 τ
      _ = Real.exp ((τ : ℝ) * x) := (Real.exp_nat_mul x τ).symm
      _ = Real.exp (x * (τ : ℝ)) := by ring_nf
  have hquad : Real.exp (x * (τ : ℝ)) ≤ Real.exp (1 / 4 : ℝ) :=
    Real.exp_le_exp.mpr (by linarith)
  have hpow4 : Real.exp (1 / 4 : ℝ) ^ 4 < (2 : ℝ) ^ 4 := by
    have heq : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [heq]
    have hexp_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    norm_num at hexp_lt ⊢
    linarith
  have hroot : Real.exp (1 / 4 : ℝ) < 2 := by
    by_contra! hle
    have hpow4' : (2 : ℝ) ^ 4 ≤ Real.exp (1 / 4 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hle 4
    linarith
  exact (hpow_le.trans hquad).trans_lt hroot

/-- Key mean-square recursion for nonlinear SA:
$$d_{t+1} \le (1 - 2\alpha\beta + 2\alpha^2 L^2) d_t +
2\alpha^2 L^2 (1 + L/\beta)^2 \sigma^2 + 2\alpha e_t.$$ -/
theorem saSqErr_succ_le [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (ν : Measure X) [IsProbabilityMeasure ν]
    {π : X → ℝ} (hπ : IsProbDist π)
    {g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    {L σ : ℝ} (hLip : IsUniformLipschitzSA g L σ)
    {θStar : EuclideanSpace ℝ (Fin d)} {β : ℝ} (hMon : IsStronglyMonotoneSA π g θStar β)
    {α : ℝ} (hα : 0 ≤ α) (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    saSqErr (markovChainLaw ν (stochasticKernel hP)) g α θ₀ θStar (t + 1) ≤
      (1 - 2 * α * β + 2 * α ^ 2 * L ^ 2) *
          saSqErr (markovChainLaw ν (stochasticKernel hP)) g α θ₀ θStar t +
        2 * α ^ 2 * L ^ 2 * ((1 + L / β) * σ) ^ 2 +
        2 * α * saDisturbance (markovChainLaw ν (stochasticKernel hP)) π g α θ₀ θStar t := by
  set P_path : Measure (ℕ → X) := markovChainLaw ν (stochasticKernel hP)
  set σ' : ℝ := (1 + L / β) * σ
  set c₁ : ℝ := 1 - 2 * α * β + 2 * α ^ 2 * L ^ 2
  set c₂ : ℝ := 2 * α ^ 2 * L ^ 2 * σ' ^ 2
  have hpt : ∀ ω : ℕ → X,
      ‖saIterate g α θ₀ (t + 1) ω - θStar‖ ^ 2 ≤
        c₁ * ‖saIterate g α θ₀ t ω - θStar‖ ^ 2 + c₂ +
          2 * α * ⟪saIterate g α θ₀ t ω - θStar,
            g (saIterate g α θ₀ t ω) (ω t) -
              steadySaDirection π g (saIterate g α θ₀ t ω)⟫ := by
    intro ω
    set θ := saIterate g α θ₀ t ω
    set gx := g θ (ω t)
    set gBar := steadySaDirection π g θ
    have hexp : ‖saIterate g α θ₀ (t + 1) ω - θStar‖ ^ 2 =
        ‖θ - θStar‖ ^ 2 + 2 * α * ⟪θ - θStar, gBar⟫ + α ^ 2 * ‖gx‖ ^ 2 +
          2 * α * ⟪θ - θStar, gx - gBar⟫ := by
      have hsub : saIterate g α θ₀ (t + 1) ω - θStar = (θ - θStar) + α • gx := by
        simp [saIterate_succ, θ, gx]; module
      rw [hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, inner_sub_right]
      ring
    have hconv : ⟪θ - θStar, gBar⟫ ≤ -β * ‖θ - θStar‖ ^ 2 := by
      have h := hMon.monotone θ
      rw [hMon.root, sub_zero] at h
      exact h
    have h2conv : 2 * α * ⟪θ - θStar, gBar⟫ ≤ -2 * α * β * ‖θ - θStar‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hconv (by linarith : 0 ≤ 2 * α)
      linarith
    have hnrm := hLip.norm_le_centered hπ hMon θ (ω t)
    have hgnorm_sq : ‖gx‖ ^ 2 ≤ 2 * L ^ 2 * ‖θ - θStar‖ ^ 2 + 2 * L ^ 2 * σ' ^ 2 := by
      have h1 : ‖gx‖ ^ 2 ≤ (L * (‖θ - θStar‖ + σ')) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg gx) hnrm 2
      have h2 : (‖θ - θStar‖ + σ') ^ 2 ≤ 2 * ‖θ - θStar‖ ^ 2 + 2 * σ' ^ 2 := by
        nlinarith [sq_nonneg (‖θ - θStar‖ - σ')]
      have hLsq : 0 ≤ L ^ 2 := sq_nonneg L
      calc ‖gx‖ ^ 2 ≤ L ^ 2 * (‖θ - θStar‖ + σ') ^ 2 := by
            simpa [mul_pow] using h1
        _ ≤ L ^ 2 * (2 * ‖θ - θStar‖ ^ 2 + 2 * σ' ^ 2) :=
            mul_le_mul_of_nonneg_left h2 hLsq
        _ = 2 * L ^ 2 * ‖θ - θStar‖ ^ 2 + 2 * L ^ 2 * σ' ^ 2 := by ring
    have hagnorm_sq : α ^ 2 * ‖gx‖ ^ 2 ≤
        2 * α ^ 2 * L ^ 2 * ‖θ - θStar‖ ^ 2 + 2 * α ^ 2 * L ^ 2 * σ' ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hgnorm_sq (sq_nonneg α)
      linarith
    dsimp only [c₁, c₂]
    linarith
  have hf_lhs_int : Integrable (fun ω ↦ ‖saIterate g α θ₀ (t + 1) ω - θStar‖ ^ 2) P_path :=
    (factorsThroughPrefix_comp (factorsThroughPrefix_saIterate g α θ₀ (t + 1))
      fun θ ↦ ‖θ - θStar‖ ^ 2).integrable
  have hf_sq_int : Integrable (fun ω ↦ ‖saIterate g α θ₀ t ω - θStar‖ ^ 2) P_path :=
    (factorsThroughPrefix_comp (factorsThroughPrefix_saIterate g α θ₀ t)
      fun θ ↦ ‖θ - θStar‖ ^ 2).integrable
  have hf_dist_int : Integrable (fun ω ↦ ⟪saIterate g α θ₀ t ω - θStar,
      g (saIterate g α θ₀ t ω) (ω t) - steadySaDirection π g (saIterate g α θ₀ t ω)⟫) P_path :=
    (factorsThroughPrefix_comp2 (factorsThroughPrefix_saIterate g α θ₀ t)
      (factorsThroughPrefix_eval le_rfl)
      fun θ x ↦ ⟪θ - θStar, g θ x - steadySaDirection π g θ⟫).integrable
  have hmono := integral_mono hf_lhs_int
    (((hf_sq_int.const_mul c₁).add (integrable_const c₂)).add (hf_dist_int.const_mul (2 * α))) hpt
  have hprob : P_path.real Set.univ = 1 := by
    rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
  have h1 := integral_add ((hf_sq_int.const_mul c₁).add (integrable_const c₂))
    (hf_dist_int.const_mul (2 * α))
  have h2 := integral_add (hf_sq_int.const_mul c₁) (integrable_const c₂)
  simp only [Pi.add_apply, integral_const_mul, integral_const, smul_eq_mul, hprob, one_mul]
    at hmono h1 h2
  rw [saSqErr_def, saSqErr_def, saDisturbance_def]
  linarith

/-- Base case on $[0, \tau]$ for nonlinear SA: if $8 \alpha L (1 + L/\beta) \tau \le 1$, then
$d_k \le B$ for all $k \le \tau$. -/
theorem saSqErr_le_of_le [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (ν : Measure X) [IsProbabilityMeasure ν]
    {π : X → ℝ} (hπ : IsProbDist π)
    {g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    {L σ : ℝ} (hLip : IsUniformLipschitzSA g L σ)
    {θStar : EuclideanSpace ℝ (Fin d)} {β : ℝ} (hMon : IsStronglyMonotoneSA π g θStar β)
    {α : ℝ} (hα : 0 ≤ α) {τ : ℕ}
    (hstep : 8 * α * L * (1 + L / β) * (τ : ℝ) ≤ 1)
    (θ₀ : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k ≤ τ) :
    saSqErr (markovChainLaw ν (stochasticKernel hP)) g α θ₀ θStar k ≤
      saBound θ₀ θStar σ := by
  set P_path : Measure (ℕ → X) := markovChainLaw ν (stochasticKernel hP)
  have hP_prob : IsProbabilityMeasure P_path := inferInstance
  set B : ℝ := saBound θ₀ θStar σ
  set σ' : ℝ := (1 + L / β) * σ
  have hL_pos : 0 < L := by linarith [hLip.one_le_L]
  have hσ_pos : 0 < σ := by linarith [hLip.one_le_sigma]
  have hratio_pos : 0 < 1 + L / β := by have := div_pos hL_pos hMon.beta_pos; linarith
  have hσ'_pos : 0 < σ' := mul_pos hratio_pos hσ_pos
  have hprob : P_path.real Set.univ = 1 := by
    rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
  rcases Nat.eq_zero_or_pos τ with rfl | hτ
  · have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    simp only [saSqErr_def, saIterate_zero, integral_const, smul_eq_mul, hprob, one_mul]
    exact norm_sub_sq_le_saBound θ₀ θStar σ
  · have hτ_real_pos : (0 : ℝ) < (τ : ℝ) := by exact_mod_cast hτ
    have h1_le_ratio : 1 ≤ 1 + L / β := by have := div_pos hL_pos hMon.beta_pos; linarith
    have hstep8 : 8 * (α * L) * (τ : ℝ) ≤ 1 := by nlinarith
    have hlt2 : (1 + α * L) ^ τ < 2 := one_add_mul_pow_lt_two_sa (by positivity) hstep8
    have hpt_sq : ∀ ω : ℕ → X, ‖saIterate g α θ₀ k ω - θStar‖ ^ 2 ≤ B := by
      intro ω
      have hstep_each : ∀ m : ℕ,
          ‖saIterate g α θ₀ (m + 1) ω - θStar‖ ≤
            (1 + α * L) * ‖saIterate g α θ₀ m ω - θStar‖ + α * L * σ' := by
        intro m
        have hsub : saIterate g α θ₀ (m + 1) ω - θStar =
            (saIterate g α θ₀ m ω - θStar) + α • g (saIterate g α θ₀ m ω) (ω m) := by
          simp [saIterate_succ]; module
        have hnrm := hLip.norm_le_centered hπ hMon (saIterate g α θ₀ m ω) (ω m)
        calc ‖saIterate g α θ₀ (m + 1) ω - θStar‖
            ≤ ‖saIterate g α θ₀ m ω - θStar‖ +
                ‖α • g (saIterate g α θ₀ m ω) (ω m)‖ := by rw [hsub]; exact norm_add_le _ _
          _ = ‖saIterate g α θ₀ m ω - θStar‖ +
                α * ‖g (saIterate g α θ₀ m ω) (ω m)‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
          _ ≤ ‖saIterate g α θ₀ m ω - θStar‖ +
                α * (L * (‖saIterate g α θ₀ m ω - θStar‖ + σ')) := by gcongr
          _ = (1 + α * L) * ‖saIterate g α θ₀ m ω - θStar‖ + α * L * σ' := by ring
      have hind : ∀ m : ℕ, ‖saIterate g α θ₀ m ω - θStar‖ ≤
          (1 + α * L) ^ m * ‖θ₀ - θStar‖ +
            α * L * σ' * ∑ j ∈ Finset.range m, (1 + α * L) ^ j := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          calc ‖saIterate g α θ₀ (m + 1) ω - θStar‖
              ≤ (1 + α * L) * ‖saIterate g α θ₀ m ω - θStar‖ + α * L * σ' := hstep_each m
            _ ≤ (1 + α * L) * ((1 + α * L) ^ m * ‖θ₀ - θStar‖ +
                  α * L * σ' * ∑ j ∈ Finset.range m, (1 + α * L) ^ j) + α * L * σ' := by
                gcongr
            _ = (1 + α * L) ^ (m + 1) * ‖θ₀ - θStar‖ +
                  α * L * σ' * ((∑ j ∈ Finset.range m, (1 + α * L) ^ (j + 1)) + 1) := by
                have hsum :
                    (1 + α * L) * ∑ j ∈ Finset.range m, (1 + α * L) ^ j =
                      ∑ j ∈ Finset.range m, (1 + α * L) ^ (j + 1) := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun j _ ↦ (pow_succ' (1 + α * L) j).symm
                rw [mul_add, mul_left_comm (1 + α * L) (α * L * σ'), hsum]
                ring
            _ = (1 + α * L) ^ (m + 1) * ‖θ₀ - θStar‖ +
                  α * L * σ' * ∑ j ∈ Finset.range (m + 1), (1 + α * L) ^ j := by
                rw [Finset.sum_range_succ', pow_zero]
      have h1a_ge : (1 : ℝ) ≤ 1 + α * L := by linarith [mul_nonneg hα hL_pos.le]
      have hpow_le : (1 + α * L) ^ k ≤ (1 + α * L) ^ τ := pow_le_pow_right₀ h1a_ge hk
      have hsum_le : ∑ j ∈ Finset.range k, (1 + α * L) ^ j ≤ (τ : ℝ) * (1 + α * L) ^ τ := by
        calc ∑ j ∈ Finset.range k, (1 + α * L) ^ j
            ≤ ∑ _j ∈ Finset.range k, (1 + α * L) ^ τ :=
              Finset.sum_le_sum fun j hj ↦
                pow_le_pow_right₀ h1a_ge ((Finset.mem_range.mp hj).le.trans hk)
          _ = (k : ℝ) * (1 + α * L) ^ τ := by simp
          _ ≤ (τ : ℝ) * (1 + α * L) ^ τ :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)
      have hnrm_le : ‖saIterate g α θ₀ k ω - θStar‖ ≤ 2 * ‖θ₀ - θStar‖ + σ := by
        have htail : 2 * α * L * (τ : ℝ) * σ' ≤ σ := by
          have h1 : 2 * α * L * (τ : ℝ) * σ' = (2 * α * L * (1 + L / β) * (τ : ℝ)) * σ := by
            dsimp only [σ']; ring
          rw [h1]
          nlinarith
        calc ‖saIterate g α θ₀ k ω - θStar‖
            ≤ (1 + α * L) ^ k * ‖θ₀ - θStar‖ +
                α * L * σ' * ∑ j ∈ Finset.range k, (1 + α * L) ^ j := hind k
          _ ≤ (1 + α * L) ^ τ * ‖θ₀ - θStar‖ +
                α * L * σ' * ((τ : ℝ) * (1 + α * L) ^ τ) := by gcongr
          _ ≤ 2 * ‖θ₀ - θStar‖ + α * L * σ' * ((τ : ℝ) * 2) := by gcongr
          _ = 2 * ‖θ₀ - θStar‖ + 2 * α * L * (τ : ℝ) * σ' := by ring
          _ ≤ 2 * ‖θ₀ - θStar‖ + σ := by linarith
      have hsq : ‖saIterate g α θ₀ k ω - θStar‖ ^ 2 ≤ (2 * ‖θ₀ - θStar‖ + σ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnrm_le 2
      have h1 : (2 * ‖θ₀ - θStar‖ + σ) ^ 2 ≤ 8 * ‖θ₀ - θStar‖ ^ 2 + 2 * σ ^ 2 := by
        nlinarith [sq_nonneg (2 * ‖θ₀ - θStar‖ - σ)]
      have h2 : 8 * ‖θ₀ - θStar‖ ^ 2 + 2 * σ ^ 2 ≤ B := by
        dsimp only [B]
        rw [saBound_def]
        linarith [le_max_left (‖θ₀ - θStar‖ ^ 2) (σ ^ 2), le_max_right (‖θ₀ - θStar‖ ^ 2) (σ ^ 2)]
      exact (hsq.trans h1).trans h2
    have hint : Integrable (fun ω ↦ ‖saIterate g α θ₀ k ω - θStar‖ ^ 2) P_path :=
      (factorsThroughPrefix_comp (factorsThroughPrefix_saIterate g α θ₀ k)
        fun θ ↦ ‖θ - θStar‖ ^ 2).integrable
    have hle := integral_mono hint (integrable_const B) hpt_sq
    rw [integral_const, smul_eq_mul, hprob, one_mul] at hle
    exact hle

/-- $\tau$-step drift bound for nonlinear SA: if $d_k \le B$ for all $k \le t$, then
$\mathbb{E}[\|\theta_t - \theta_{t-\tau}\|^2] \le 4\alpha^2 L^2 (1 + L/\beta)^2 \tau^2 B$. -/
theorem saDrift_sq_le [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (ν : Measure X) [IsProbabilityMeasure ν]
    {π : X → ℝ} (hπ : IsProbDist π)
    {g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    {L σ : ℝ} (hLip : IsUniformLipschitzSA g L σ)
    {θStar : EuclideanSpace ℝ (Fin d)} {β : ℝ} (hMon : IsStronglyMonotoneSA π g θStar β)
    {α : ℝ} (hα : 0 ≤ α) (θ₀ : EuclideanSpace ℝ (Fin d)) {t τ : ℕ} (ht : τ ≤ t)
    (hdk : ∀ k ≤ t, saSqErr (markovChainLaw ν (stochasticKernel hP)) g α θ₀ θStar k ≤
      saBound θ₀ θStar σ) :
    ∫ ω : ℕ → X,
        ‖saIterate g α θ₀ t ω - saIterate g α θ₀ (t - τ) ω‖ ^ 2
        ∂markovChainLaw ν (stochasticKernel hP) ≤
      4 * α ^ 2 * L ^ 2 * (1 + L / β) ^ 2 * (τ : ℝ) ^ 2 * saBound θ₀ θStar σ := by
  set P_path : Measure (ℕ → X) := markovChainLaw ν (stochasticKernel hP)
  have hP_prob : IsProbabilityMeasure P_path := inferInstance
  set B : ℝ := saBound θ₀ θStar σ
  set σ' : ℝ := (1 + L / β) * σ
  have hL_pos : 0 < L := by linarith [hLip.one_le_L]
  have hratio_ge : 1 ≤ 1 + L / β := by have := div_pos hL_pos hMon.beta_pos; linarith
  have hcard : ((Finset.Ico (t - τ) t).card : ℝ) = (τ : ℝ) := by
    rw [Nat.card_Ico]; congr 1; omega
  have hpt : ∀ ω : ℕ → X,
      ‖saIterate g α θ₀ t ω - saIterate g α θ₀ (t - τ) ω‖ ^ 2 ≤
        (τ : ℝ) * ∑ k ∈ Finset.Ico (t - τ) t,
          (2 * α ^ 2 * L ^ 2 * ‖saIterate g α θ₀ k ω - θStar‖ ^ 2 +
            2 * α ^ 2 * L ^ 2 * σ' ^ 2) := by
    intro ω
    have htelescope : saIterate g α θ₀ t ω - saIterate g α θ₀ (t - τ) ω =
        ∑ k ∈ Finset.Ico (t - τ) t,
          (saIterate g α θ₀ (k + 1) ω - saIterate g α θ₀ k ω) :=
      (Finset.sum_Ico_sub (fun k ↦ saIterate g α θ₀ k ω) (Nat.sub_le t τ)).symm
    have hnorm_sum :
        ‖saIterate g α θ₀ t ω - saIterate g α θ₀ (t - τ) ω‖ ≤
          ∑ k ∈ Finset.Ico (t - τ) t,
            (α * L * ‖saIterate g α θ₀ k ω - θStar‖ + α * L * σ') := by
      rw [htelescope]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [saIterate_succ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
      have hnrm := hLip.norm_le_centered hπ hMon (saIterate g α θ₀ k ω) (ω k)
      linarith [mul_le_mul_of_nonneg_left hnrm hα]
    have hsq_sum := pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
    have hcs := sq_sum_le_card_mul_sum_sq_sa (Finset.Ico (t - τ) t)
      fun k ↦ α * L * ‖saIterate g α θ₀ k ω - θStar‖ + α * L * σ'
    rw [hcard] at hcs
    have hsum_le :
        ∑ k ∈ Finset.Ico (t - τ) t,
            (α * L * ‖saIterate g α θ₀ k ω - θStar‖ + α * L * σ') ^ 2 ≤
          ∑ k ∈ Finset.Ico (t - τ) t,
            (2 * α ^ 2 * L ^ 2 * ‖saIterate g α θ₀ k ω - θStar‖ ^ 2 +
              2 * α ^ 2 * L ^ 2 * σ' ^ 2) :=
      Finset.sum_le_sum fun k _ ↦ by
        nlinarith [sq_nonneg (α * L * ‖saIterate g α θ₀ k ω - θStar‖ - α * L * σ')]
    exact (hsq_sum.trans hcs).trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg τ))
  have hlhs_int : Integrable
      (fun ω ↦ ‖saIterate g α θ₀ t ω - saIterate g α θ₀ (t - τ) ω‖ ^ 2) P_path :=
    (factorsThroughPrefix_comp2 (factorsThroughPrefix_saIterate g α θ₀ t)
      (factorsThroughPrefix_mono (Nat.sub_le t τ) (factorsThroughPrefix_saIterate g α θ₀ (t - τ)))
      fun u v ↦ ‖u - v‖ ^ 2).integrable
  have hfk_int : ∀ k : ℕ, Integrable (fun ω ↦ ‖saIterate g α θ₀ k ω - θStar‖ ^ 2) P_path :=
    fun k ↦ (factorsThroughPrefix_comp (factorsThroughPrefix_saIterate g α θ₀ k)
      fun θ ↦ ‖θ - θStar‖ ^ 2).integrable
  have hterm_int : ∀ k ∈ Finset.Ico (t - τ) t, Integrable
      (fun ω ↦ 2 * α ^ 2 * L ^ 2 * ‖saIterate g α θ₀ k ω - θStar‖ ^ 2 +
        2 * α ^ 2 * L ^ 2 * σ' ^ 2) P_path :=
    fun k _ ↦ ((hfk_int k).const_mul (2 * α ^ 2 * L ^ 2)).add
      (integrable_const (2 * α ^ 2 * L ^ 2 * σ' ^ 2))
  have hrhs_int : Integrable
      (fun ω ↦ (τ : ℝ) * ∑ k ∈ Finset.Ico (t - τ) t,
        (2 * α ^ 2 * L ^ 2 * ‖saIterate g α θ₀ k ω - θStar‖ ^ 2 +
          2 * α ^ 2 * L ^ 2 * σ' ^ 2)) P_path :=
    (integrable_finset_sum_sa (Finset.Ico (t - τ) t) hterm_int).const_mul (τ : ℝ)
  have hint_mono := integral_mono hlhs_int hrhs_int hpt
  rw [integral_const_mul, integral_finset_sum_sa (Finset.Ico (t - τ) t) hterm_int] at hint_mono
  have hprob : P_path.real Set.univ = 1 := by
    rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
  have hσ_le : σ ^ 2 ≤ B := sigma_sq_le_saBound θ₀ θStar σ
  have hB_nn : 0 ≤ B := (saBound_pos θ₀ θStar hLip.one_le_sigma).le
  have h1_ratio : 1 ≤ (1 + L / β) ^ 2 := by nlinarith
  have hterm_bd : ∀ k ∈ Finset.Ico (t - τ) t,
      ∫ ω, (2 * α ^ 2 * L ^ 2 * ‖saIterate g α θ₀ k ω - θStar‖ ^ 2 +
        2 * α ^ 2 * L ^ 2 * σ' ^ 2) ∂P_path ≤
        4 * α ^ 2 * L ^ 2 * (1 + L / β) ^ 2 * B := by
    intro k hk
    rw [integral_add ((hfk_int k).const_mul (2 * α ^ 2 * L ^ 2))
        (integrable_const (2 * α ^ 2 * L ^ 2 * σ' ^ 2)),
      integral_const_mul, integral_const, smul_eq_mul, hprob, one_mul]
    have hdk_k : ∫ ω, ‖saIterate g α θ₀ k ω - θStar‖ ^ 2 ∂P_path ≤ B :=
      hdk k (Finset.mem_Ico.mp hk).2.le
    have h2 : σ' ^ 2 ≤ (1 + L / β) ^ 2 * B := by
      have heq : σ' ^ 2 = (1 + L / β) ^ 2 * σ ^ 2 := by dsimp only [σ']; ring
      rw [heq]; exact mul_le_mul_of_nonneg_left hσ_le (sq_nonneg _)
    have h3 : B ≤ (1 + L / β) ^ 2 * B := le_mul_of_one_le_left hB_nn h1_ratio
    have hcoeff_nn : 0 ≤ 2 * α ^ 2 * L ^ 2 := by positivity
    nlinarith
  calc ∫ ω, ‖saIterate g α θ₀ t ω - saIterate g α θ₀ (t - τ) ω‖ ^ 2 ∂P_path
      ≤ (τ : ℝ) * ∑ k ∈ Finset.Ico (t - τ) t,
          ∫ ω,
            (2 * α ^ 2 * L ^ 2 * ‖saIterate g α θ₀ k ω - θStar‖ ^ 2 +
              2 * α ^ 2 * L ^ 2 * σ' ^ 2) ∂P_path := hint_mono
    _ ≤ (τ : ℝ) * ∑ _k ∈ Finset.Ico (t - τ) t,
          (4 * α ^ 2 * L ^ 2 * (1 + L / β) ^ 2 * B) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_bd) (Nat.cast_nonneg τ)
    _ = 4 * α ^ 2 * L ^ 2 * (1 + L / β) ^ 2 * (τ : ℝ) ^ 2 * B := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring

omit [Fintype X] in
private lemma saDisturbance_lip_bound
    [MeasurableSpace X] (P_path : Measure (ℕ → X))
    (θ_t θ_m : (ℕ → X) → EuclideanSpace ℝ (Fin d))
    (θStar : EuclideanSpace ℝ (Fin d))
    {L β α B : ℝ} {τ : ℕ} (hα : 0 < α) (hτ : 1 ≤ τ) (hB : 0 ≤ B)
    (hβ : 0 < β) (hL : 0 < L)
    (hdrift_int : Integrable (fun ω ↦ ‖θ_t ω - θ_m ω‖ ^ 2) P_path)
    (hdm_int : Integrable (fun ω ↦ ‖θ_m ω - θStar‖ ^ 2) P_path)
    (hdrift_bd : ∫ ω, ‖θ_t ω - θ_m ω‖ ^ 2 ∂P_path ≤
      4 * α ^ 2 * L ^ 2 * (1 + L / β) ^ 2 * (τ : ℝ) ^ 2 * B)
    (hdm_bd : ∫ ω, ‖θ_m ω - θStar‖ ^ 2 ∂P_path ≤ B)
    {T : (ℕ → X) → ℝ} (hT_int : Integrable T P_path)
    (hT_lip : ∀ ω, T ω ≤ L * ‖θ_m ω - θStar‖ * ‖θ_t ω - θ_m ω‖) :
    ∫ ω, T ω ∂P_path ≤ 3 * α * L ^ 2 * (1 + L / β) ^ 2 * (τ : ℝ) * B := by
  have hτ_real_pos : (0 : ℝ) < (τ : ℝ) := by exact_mod_cast hτ
  have hατ_pos : 0 < α * (τ : ℝ) := mul_pos hα hτ_real_pos
  have hratio_ge : 1 ≤ 1 + L / β := by have := div_pos hL hβ; linarith
  have hratio_sq_ge : 1 ≤ (1 + L / β) ^ 2 := by nlinarith
  let c₁ : ℝ := 1 / (2 * α * (τ : ℝ))
  let c₂ : ℝ := α * (τ : ℝ) * L ^ 2 / 2
  let R : (ℕ → X) → ℝ := fun ω ↦ c₁ * ‖θ_t ω - θ_m ω‖ ^ 2 + c₂ * ‖θ_m ω - θStar‖ ^ 2
  have hR_int : Integrable R P_path :=
    (hdrift_int.const_mul c₁).add (hdm_int.const_mul c₂)
  have hpt : ∀ ω, T ω ≤ R ω := by
    intro ω
    have hy := two_mul_le_inv_mul_add_mul_sa hατ_pos ‖θ_t ω - θ_m ω‖
      (L * ‖θ_m ω - θStar‖)
    have hhalf :
        (1 / 2 : ℝ) * (1 / (α * (τ : ℝ)) * ‖θ_t ω - θ_m ω‖ ^ 2 +
          α * (τ : ℝ) * (L * ‖θ_m ω - θStar‖) ^ 2) = R ω := by
      dsimp only [R, c₁, c₂]; ring
    have hlip := hT_lip ω
    linarith
  have hmono := integral_mono hT_int hR_int hpt
  have hR_eq : ∫ ω, R ω ∂P_path =
      c₁ * (∫ ω, ‖θ_t ω - θ_m ω‖ ^ 2 ∂P_path) + c₂ * (∫ ω, ‖θ_m ω - θStar‖ ^ 2 ∂P_path) := by
    have hadd := integral_add (hdrift_int.const_mul c₁) (hdm_int.const_mul c₂)
    simp only [integral_const_mul] at hadd
    exact hadd
  have hterm1 : c₁ * (∫ ω, ‖θ_t ω - θ_m ω‖ ^ 2 ∂P_path) ≤
      2 * α * L ^ 2 * (1 + L / β) ^ 2 * (τ : ℝ) * B := by
    have hc₁_nn : 0 ≤ c₁ := by dsimp only [c₁]; positivity
    have hmul := mul_le_mul_of_nonneg_left hdrift_bd hc₁_nn
    have hne0 : α ≠ 0 := hα.ne'
    have hτ0 : (τ : ℝ) ≠ 0 := hτ_real_pos.ne'
    calc c₁ * (∫ ω, ‖θ_t ω - θ_m ω‖ ^ 2 ∂P_path)
        ≤ c₁ * (4 * α ^ 2 * L ^ 2 * (1 + L / β) ^ 2 * (τ : ℝ) ^ 2 * B) := hmul
      _ = 2 * α * L ^ 2 * (1 + L / β) ^ 2 * (τ : ℝ) * B := by
          dsimp only [c₁]; field_simp; ring
  have hterm2 : c₂ * (∫ ω, ‖θ_m ω - θStar‖ ^ 2 ∂P_path) ≤
      α * L ^ 2 * (1 + L / β) ^ 2 * (τ : ℝ) * B := by
    have hc₂_nn : 0 ≤ c₂ := by dsimp only [c₂]; positivity
    have h1 : c₂ * (∫ ω, ‖θ_m ω - θStar‖ ^ 2 ∂P_path) ≤ c₂ * B :=
      mul_le_mul_of_nonneg_left hdm_bd hc₂_nn
    have hc₂_le : c₂ ≤ α * L ^ 2 * (1 + L / β) ^ 2 * (τ : ℝ) := by
      have hle1 : c₂ ≤ α * L ^ 2 * (τ : ℝ) := by
        dsimp only [c₂]; linarith [show (0 : ℝ) ≤ α * (τ : ℝ) * L ^ 2 by positivity]
      have hle2 : α * L ^ 2 * (τ : ℝ) ≤ (α * L ^ 2 * (τ : ℝ)) * (1 + L / β) ^ 2 :=
        le_mul_of_one_le_right (by positivity) hratio_sq_ge
      linarith [show (α * L ^ 2 * (τ : ℝ)) * (1 + L / β) ^ 2 =
        α * L ^ 2 * (1 + L / β) ^ 2 * (τ : ℝ) by ring]
    exact h1.trans (mul_le_mul_of_nonneg_right hc₂_le hB)
  linarith

private lemma saDisturbance_T1_bound
    [MeasurableSpace X] (P_path : Measure (ℕ → X)) [IsProbabilityMeasure P_path]
    {π : X → ℝ} (hπ : IsProbDist π)
    {g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    {L σ : ℝ} (hLip : IsUniformLipschitzSA g L σ)
    {θStar : EuclideanSpace ℝ (Fin d)} {β : ℝ} (hMon : IsStronglyMonotoneSA π g θStar β)
    {α B : ℝ} {τ : ℕ} (hα : 0 < α) (hτ : 1 ≤ τ) (hB : 0 ≤ B)
    (θ_t θ_m : (ℕ → X) → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (hdrift_int : Integrable (fun ω ↦ ‖θ_t ω - θ_m ω‖ ^ 2) P_path)
    (hdt_int : Integrable (fun ω ↦ ‖θ_t ω - θStar‖ ^ 2) P_path)
    (hT₁_int : Integrable
      (fun ω ↦ ⟪θ_t ω - θ_m ω, g (θ_t ω) (ω t) - steadySaDirection π g (θ_t ω)⟫) P_path)
    (hdrift_bd : ∫ ω, ‖θ_t ω - θ_m ω‖ ^ 2 ∂P_path ≤
      4 * α ^ 2 * L ^ 2 * (1 + L / β) ^ 2 * (τ : ℝ) ^ 2 * B)
    (hdt_bd : ∫ ω, ‖θ_t ω - θStar‖ ^ 2 ∂P_path ≤ B)
    (hσ_le : σ ^ 2 ≤ B) :
    ∫ ω, ⟪θ_t ω - θ_m ω, g (θ_t ω) (ω t) - steadySaDirection π g (θ_t ω)⟫ ∂P_path ≤
      7 * α * L ^ 2 * (1 + L / β) ^ 2 * (τ : ℝ) * B := by
  set σ' : ℝ := (1 + L / β) * σ
  have hL_pos : 0 < L := by linarith [hLip.one_le_L]
  have hratio_ge : 1 ≤ 1 + L / β := by have := div_pos hL_pos hMon.beta_pos; linarith
  have hratio_sq_ge : 1 ≤ (1 + L / β) ^ 2 := by nlinarith
  have hτ_real_pos : (0 : ℝ) < (τ : ℝ) := by exact_mod_cast hτ
  have hατ_pos : 0 < α * (τ : ℝ) := mul_pos hα hτ_real_pos
  have hprob : P_path.real Set.univ = 1 := by
    rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
  let c₁ : ℝ := 1 / (2 * α * (τ : ℝ))
  let c₂ : ℝ := α * (τ : ℝ)
  let R₁ : (ℕ → X) → ℝ := fun ω ↦
    c₁ * ‖θ_t ω - θ_m ω‖ ^ 2 +
      c₂ * (3 * L ^ 2 * ‖θ_t ω - θStar‖ ^ 2 + 2 * L ^ 2 * σ' ^ 2)
  have hT₁_pt : ∀ ω : ℕ → X,
      ⟪θ_t ω - θ_m ω, g (θ_t ω) (ω t) - steadySaDirection π g (θ_t ω)⟫ ≤ R₁ ω := by
    intro ω
    have hcs := real_inner_le_norm (θ_t ω - θ_m ω)
      (g (θ_t ω) (ω t) - steadySaDirection π g (θ_t ω))
    have hyoung := two_mul_le_inv_mul_add_mul_sa hατ_pos ‖θ_t ω - θ_m ω‖
      ‖g (θ_t ω) (ω t) - steadySaDirection π g (θ_t ω)‖
    have hdiff_sq :
        ‖g (θ_t ω) (ω t) - steadySaDirection π g (θ_t ω)‖ ^ 2 ≤
          2 * (‖g (θ_t ω) (ω t)‖ ^ 2 + ‖steadySaDirection π g (θ_t ω)‖ ^ 2) := by
      have htri := norm_sub_le (g (θ_t ω) (ω t)) (steadySaDirection π g (θ_t ω))
      have hp := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖g (θ_t ω) (ω t)‖ - ‖steadySaDirection π g (θ_t ω)‖)]
    have hg1 : ‖g (θ_t ω) (ω t)‖ ^ 2 ≤
        2 * L ^ 2 * ‖θ_t ω - θStar‖ ^ 2 + 2 * L ^ 2 * σ' ^ 2 := by
      have hn := hLip.norm_le_centered hπ hMon (θ_t ω) (ω t)
      have hp := pow_le_pow_left₀ (norm_nonneg _) hn 2
      have h2 : (‖θ_t ω - θStar‖ + σ') ^ 2 ≤ 2 * ‖θ_t ω - θStar‖ ^ 2 + 2 * σ' ^ 2 := by
        nlinarith [sq_nonneg (‖θ_t ω - θStar‖ - σ')]
      calc ‖g (θ_t ω) (ω t)‖ ^ 2 ≤ L ^ 2 * (‖θ_t ω - θStar‖ + σ') ^ 2 := by
            simpa [mul_pow] using hp
        _ ≤ L ^ 2 * (2 * ‖θ_t ω - θStar‖ ^ 2 + 2 * σ' ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg L)
        _ = 2 * L ^ 2 * ‖θ_t ω - θStar‖ ^ 2 + 2 * L ^ 2 * σ' ^ 2 := by ring
    have hg2 : ‖steadySaDirection π g (θ_t ω)‖ ^ 2 ≤ L ^ 2 * ‖θ_t ω - θStar‖ ^ 2 := by
      have hn : ‖steadySaDirection π g (θ_t ω)‖ ≤ L * ‖θ_t ω - θStar‖ := by
        simpa [hMon.root] using hLip.steady_lipschitz hπ (θ_t ω) θStar
      have hp := pow_le_pow_left₀ (norm_nonneg _) hn 2
      simpa [mul_pow] using hp
    have hsum_sq :
        ‖g (θ_t ω) (ω t) - steadySaDirection π g (θ_t ω)‖ ^ 2 ≤
          2 * (3 * L ^ 2 * ‖θ_t ω - θStar‖ ^ 2 + 2 * L ^ 2 * σ' ^ 2) := by
      linarith
    have hmul_c₂ := mul_le_mul_of_nonneg_left hsum_sq hατ_pos.le
    have hhalf :
        (1 / 2 : ℝ) * (1 / (α * (τ : ℝ)) * ‖θ_t ω - θ_m ω‖ ^ 2 +
          α * (τ : ℝ) * ‖g (θ_t ω) (ω t) - steadySaDirection π g (θ_t ω)‖ ^ 2) ≤ R₁ ω := by
      dsimp only [R₁, c₁, c₂]
      linarith [show 1 / (2 * α * (τ : ℝ)) * ‖θ_t ω - θ_m ω‖ ^ 2 =
        (1 / 2 : ℝ) * (1 / (α * (τ : ℝ)) * ‖θ_t ω - θ_m ω‖ ^ 2) by ring]
    linarith
  have hinner_int : Integrable
      (fun ω ↦ 3 * L ^ 2 * ‖θ_t ω - θStar‖ ^ 2 + 2 * L ^ 2 * σ' ^ 2) P_path :=
    (hdt_int.const_mul (3 * L ^ 2)).add (integrable_const (2 * L ^ 2 * σ' ^ 2))
  have hR₁_int : Integrable R₁ P_path :=
    (hdrift_int.const_mul c₁).add (hinner_int.const_mul c₂)
  have hmono := integral_mono hT₁_int hR₁_int hT₁_pt
  have hR₁_eq : ∫ ω, R₁ ω ∂P_path =
      c₁ * (∫ ω, ‖θ_t ω - θ_m ω‖ ^ 2 ∂P_path) +
        c₂ * (3 * L ^ 2 * (∫ ω, ‖θ_t ω - θStar‖ ^ 2 ∂P_path) + 2 * L ^ 2 * σ' ^ 2) := by
    have h1 := integral_add (hdrift_int.const_mul c₁) (hinner_int.const_mul c₂)
    have h2 := integral_add (hdt_int.const_mul (3 * L ^ 2))
      (integrable_const (2 * L ^ 2 * σ' ^ 2))
    simp only [integral_const_mul, integral_const, smul_eq_mul, hprob, one_mul] at h1 h2
    rw [h1, h2]
  have hterm1 : c₁ * (∫ ω, ‖θ_t ω - θ_m ω‖ ^ 2 ∂P_path) ≤
      2 * α * L ^ 2 * (1 + L / β) ^ 2 * (τ : ℝ) * B := by
    have hc₁_nn : 0 ≤ c₁ := by dsimp only [c₁]; positivity
    have hmul := mul_le_mul_of_nonneg_left hdrift_bd hc₁_nn
    have hne0 : α ≠ 0 := hα.ne'
    have hτ0 : (τ : ℝ) ≠ 0 := hτ_real_pos.ne'
    calc c₁ * (∫ ω, ‖θ_t ω - θ_m ω‖ ^ 2 ∂P_path)
        ≤ c₁ * (4 * α ^ 2 * L ^ 2 * (1 + L / β) ^ 2 * (τ : ℝ) ^ 2 * B) := hmul
      _ = 2 * α * L ^ 2 * (1 + L / β) ^ 2 * (τ : ℝ) * B := by
          dsimp only [c₁]; field_simp; ring
  have hterm2 : c₂ * (3 * L ^ 2 * (∫ ω, ‖θ_t ω - θStar‖ ^ 2 ∂P_path) + 2 * L ^ 2 * σ' ^ 2) ≤
      5 * α * L ^ 2 * (1 + L / β) ^ 2 * (τ : ℝ) * B := by
    have h3B : 3 * L ^ 2 * (∫ ω, ‖θ_t ω - θStar‖ ^ 2 ∂P_path) ≤
        3 * L ^ 2 * (1 + L / β) ^ 2 * B := by
      have h1 : 3 * L ^ 2 * (∫ ω, ‖θ_t ω - θStar‖ ^ 2 ∂P_path) ≤ 3 * L ^ 2 * B :=
        mul_le_mul_of_nonneg_left hdt_bd (by positivity)
      have h2 : 3 * L ^ 2 * B ≤ (3 * L ^ 2 * B) * (1 + L / β) ^ 2 :=
        le_mul_of_one_le_right (by positivity) hratio_sq_ge
      linarith [show (3 * L ^ 2 * B) * (1 + L / β) ^ 2 =
        3 * L ^ 2 * (1 + L / β) ^ 2 * B by ring]
    have h2B : 2 * L ^ 2 * σ' ^ 2 ≤ 2 * L ^ 2 * (1 + L / β) ^ 2 * B := by
      have hσ'_sq : σ' ^ 2 ≤ (1 + L / β) ^ 2 * B := by
        have heq : σ' ^ 2 = (1 + L / β) ^ 2 * σ ^ 2 := by dsimp only [σ']; ring
        rw [heq]; exact mul_le_mul_of_nonneg_left hσ_le (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left hσ'_sq (by positivity : 0 ≤ 2 * L ^ 2)
      linarith [show 2 * L ^ 2 * ((1 + L / β) ^ 2 * B) =
        2 * L ^ 2 * (1 + L / β) ^ 2 * B by ring]
    have hsum : 3 * L ^ 2 * (∫ ω, ‖θ_t ω - θStar‖ ^ 2 ∂P_path) + 2 * L ^ 2 * σ' ^ 2 ≤
        5 * L ^ 2 * (1 + L / β) ^ 2 * B := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hατ_pos.le
    linarith [show c₂ * (5 * L ^ 2 * (1 + L / β) ^ 2 * B) =
      5 * α * L ^ 2 * (1 + L / β) ^ 2 * (τ : ℝ) * B by dsimp only [c₂]; ring]
  linarith

private lemma saDisturbance_T2_bound [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (ν : Measure X) [IsProbabilityMeasure ν]
    {π : X → ℝ} (hπ : IsProbDist π)
    {g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    {L σ : ℝ} (hLip : IsUniformLipschitzSA g L σ)
    {θStar : EuclideanSpace ℝ (Fin d)} {β : ℝ} (hMon : IsStronglyMonotoneSA π g θStar β)
    {α B : ℝ} (hα : 0 < α) (hB_nn : 0 ≤ B)
    (hne : {m : ℕ | 1 ≤ m ∧ ∀ k ≥ m, ∀ θ : EuclideanSpace ℝ (Fin d), ∀ x₀ : X,
      ‖(∑ x : X, (P ^ k) x₀ x • g θ x) - (∑ x : X, π x • g θ x)‖ ≤ α * (‖θ‖ + 1)}.Nonempty)
    (θ₀ : EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : mixingTimeSA P π g α ≤ t)
    (hdm_int : Integrable (fun ω ↦
      ‖saIterate g α θ₀ (t - mixingTimeSA P π g α) ω - θStar‖ ^ 2)
      (markovChainLaw ν (stochasticKernel hP)))
    (hdm_bd : ∫ ω, ‖saIterate g α θ₀ (t - mixingTimeSA P π g α) ω - θStar‖ ^ 2
      ∂markovChainLaw ν (stochasticKernel hP) ≤ B)
    (hσ_le : σ ^ 2 ≤ B) :
    ∫ ω, ⟪saIterate g α θ₀ (t - mixingTimeSA P π g α) ω - θStar,
        g (saIterate g α θ₀ (t - mixingTimeSA P π g α) ω) (ω t) -
          steadySaDirection π g (saIterate g α θ₀ (t - mixingTimeSA P π g α) ω)⟫
      ∂markovChainLaw ν (stochasticKernel hP) ≤
      2 * α * L ^ 2 * (1 + L / β) ^ 2 * (mixingTimeSA P π g α : ℝ) * B := by
  set P_path : Measure (ℕ → X) := markovChainLaw ν (stochasticKernel hP)
  have hP_prob : IsProbabilityMeasure P_path := inferInstance
  set τ : ℕ := mixingTimeSA P π g α
  set m : ℕ := t - τ
  set θ_m : (ℕ → X) → EuclideanSpace ℝ (Fin d) := saIterate g α θ₀ m
  set σ' : ℝ := (1 + L / β) * σ
  have hL_pos : 0 < L := by linarith [hLip.one_le_L]
  have h1_le_Lsq : 1 ≤ L ^ 2 := by nlinarith [hLip.one_le_L]
  have hratio_ge : 1 ≤ 1 + L / β := by have := div_pos hL_pos hMon.beta_pos; linarith
  have h1_le_ratio_sq : 1 ≤ (1 + L / β) ^ 2 := by nlinarith
  have hτ_pos : 1 ≤ τ := one_le_mixingTimeSA hne
  have h1_le_τ : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ_pos
  have hσ'_sq_le : σ' ^ 2 ≤ (1 + L / β) ^ 2 * B := by
    have heq : σ' ^ 2 = (1 + L / β) ^ 2 * σ ^ 2 := by dsimp only [σ']; ring
    rw [heq]; exact mul_le_mul_of_nonneg_left hσ_le (sq_nonneg _)
  have hprob : P_path.real Set.univ = 1 := by
    rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
  let T₂ : (ℕ → X) → ℝ := fun ω ↦
    ⟪θ_m ω - θStar, g (θ_m ω) (ω t) - steadySaDirection π g (θ_m ω)⟫
  have hmk : m + τ = t := Nat.sub_add_cancel ht
  have hθm_fac : FactorsThroughPrefix m θ_m := factorsThroughPrefix_saIterate g α θ₀ m
  have hu_fac : FactorsThroughPrefix m (fun ω ↦ θ_m ω - θStar) :=
    factorsThroughPrefix_comp hθm_fac (· - θStar)
  have hce := condExp_piLE_saDirection hP π ν m τ hu_fac hθm_fac g
  have hT₂_eq_ce :
      ∫ ω, T₂ ω ∂P_path =
        ∫ ω, ⟪θ_m ω - θStar,
          (∑ x : X, (P ^ τ) (ω m) x • g (θ_m ω) x) -
            steadySaDirection π g (θ_m ω)⟫ ∂P_path := by
    rw [← integral_condExp (Filtration.piLE.le m)]
    refine integral_congr_ae ?_
    filter_upwards [hce] with ω hω
    simpa [T₂, hmk, steadySaDirection_def] using hω
  let R₂ : (ℕ → X) → ℝ := fun ω ↦
    α * ((3 / 2 : ℝ) * ‖θ_m ω - θStar‖ ^ 2 + (1 / 2 : ℝ) * σ' ^ 2)
  have hce_pt : ∀ ω : ℕ → X,
      ⟪θ_m ω - θStar,
        (∑ x : X, (P ^ τ) (ω m) x • g (θ_m ω) x) -
          steadySaDirection π g (θ_m ω)⟫ ≤ R₂ ω := by
    intro ω
    have hcs := real_inner_le_norm (θ_m ω - θStar)
      ((∑ x : X, (P ^ τ) (ω m) x • g (θ_m ω) x) - steadySaDirection π g (θ_m ω))
    have hmix :
        ‖(∑ x : X, (P ^ τ) (ω m) x • g (θ_m ω) x) -
          steadySaDirection π g (θ_m ω)‖ ≤ α * (‖θ_m ω‖ + 1) := by
      simpa [steadySaDirection_def] using norm_condExp_sa_sub_le hne le_rfl (θ_m ω) (ω m)
    have hroot := norm_root_le_div_mul hπ hLip hMon
    have htri : ‖θ_m ω‖ + 1 ≤ ‖θ_m ω - θStar‖ + σ' := by
      have h1 : ‖θ_m ω‖ ≤ ‖θ_m ω - θStar‖ + ‖θStar‖ := by
        calc ‖θ_m ω‖ = ‖(θ_m ω - θStar) + θStar‖ := by rw [sub_add_cancel]
          _ ≤ ‖θ_m ω - θStar‖ + ‖θStar‖ := norm_add_le _ _
      have h1_le_σ : 1 ≤ σ := hLip.one_le_sigma
      have heq : (L / β) * σ + σ = σ' := by dsimp only [σ']; ring
      linarith
    have hprod1 :
        ‖θ_m ω - θStar‖ *
          ‖(∑ x : X, (P ^ τ) (ω m) x • g (θ_m ω) x) -
            steadySaDirection π g (θ_m ω)‖ ≤
          α * (‖θ_m ω - θStar‖ * (‖θ_m ω - θStar‖ + σ')) := by
      calc ‖θ_m ω - θStar‖ *
            ‖(∑ x : X, (P ^ τ) (ω m) x • g (θ_m ω) x) -
              steadySaDirection π g (θ_m ω)‖
          ≤ ‖θ_m ω - θStar‖ * (α * (‖θ_m ω‖ + 1)) :=
            mul_le_mul_of_nonneg_left hmix (norm_nonneg _)
        _ ≤ ‖θ_m ω - θStar‖ * (α * (‖θ_m ω - θStar‖ + σ')) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri hα.le) (norm_nonneg _)
        _ = α * (‖θ_m ω - θStar‖ * (‖θ_m ω - θStar‖ + σ')) := by ring
    have hquad : ‖θ_m ω - θStar‖ * (‖θ_m ω - θStar‖ + σ') ≤
        (3 / 2 : ℝ) * ‖θ_m ω - θStar‖ ^ 2 + (1 / 2 : ℝ) * σ' ^ 2 := by
      nlinarith [sq_nonneg (‖θ_m ω - θStar‖ - σ')]
    dsimp only [R₂]
    exact (hcs.trans hprod1).trans (mul_le_mul_of_nonneg_left hquad hα.le)
  have hce_int : Integrable
      (fun ω ↦ ⟪θ_m ω - θStar,
        (∑ x : X, (P ^ τ) (ω m) x • g (θ_m ω) x) -
          steadySaDirection π g (θ_m ω)⟫) P_path :=
    (factorsThroughPrefix_comp2 hθm_fac (factorsThroughPrefix_eval le_rfl)
      fun v x₀ ↦ ⟪v - θStar,
        (∑ x : X, (P ^ τ) x₀ x • g v x) - steadySaDirection π g v⟫).integrable
  have hR₂_int : Integrable R₂ P_path :=
    ((hdm_int.const_mul (3 / 2 : ℝ)).add
      (integrable_const ((1 / 2 : ℝ) * σ' ^ 2))).const_mul α
  have hmono := integral_mono hce_int hR₂_int hce_pt
  dsimp only [R₂] at hmono
  rw [integral_const_mul,
    integral_add (hdm_int.const_mul (3 / 2 : ℝ)) (integrable_const ((1 / 2 : ℝ) * σ' ^ 2)),
    integral_const_mul, integral_const, smul_eq_mul, hprob, one_mul] at hmono
  have h2αB : ∫ ω, T₂ ω ∂P_path ≤ 2 * α * (1 + L / β) ^ 2 * B := by
    rw [hT₂_eq_ce]
    have h1 : (3 / 2 : ℝ) * (∫ ω, ‖θ_m ω - θStar‖ ^ 2 ∂P_path) + (1 / 2 : ℝ) * σ' ^ 2 ≤
        2 * (1 + L / β) ^ 2 * B := by
      have ha : (3 / 2 : ℝ) * (∫ ω, ‖θ_m ω - θStar‖ ^ 2 ∂P_path) ≤ (3 / 2 : ℝ) * B :=
        mul_le_mul_of_nonneg_left hdm_bd (by norm_num)
      have hb : (3 / 2 : ℝ) * B ≤ (3 / 2 : ℝ) * ((1 + L / β) ^ 2 * B) :=
        mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left hB_nn h1_le_ratio_sq) (by norm_num)
      have hc : (1 / 2 : ℝ) * σ' ^ 2 ≤ (1 / 2 : ℝ) * ((1 + L / β) ^ 2 * B) :=
        mul_le_mul_of_nonneg_left hσ'_sq_le (by norm_num)
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hα.le
    linarith
  have hscale : 1 ≤ L ^ 2 * (τ : ℝ) := one_le_mul_of_one_le_of_one_le h1_le_Lsq h1_le_τ
  calc ∫ ω, T₂ ω ∂P_path ≤ 2 * α * (1 + L / β) ^ 2 * B := h2αB
    _ ≤ (2 * α * (1 + L / β) ^ 2 * B) * (L ^ 2 * (τ : ℝ)) :=
        le_mul_of_one_le_right (by positivity) hscale
    _ = 2 * α * L ^ 2 * (1 + L / β) ^ 2 * (τ : ℝ) * B := by ring

/-- Markov disturbance bound for nonlinear SA: for $t \ge \tau$,
$e_t \le 15 \alpha L^2 (1 + L/\beta)^2 \tau B$. -/
theorem saDisturbance_le [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (ν : Measure X) [IsProbabilityMeasure ν]
    {π : X → ℝ} (hπ : IsProbDist π)
    {g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    {L σ : ℝ} (hLip : IsUniformLipschitzSA g L σ)
    {θStar : EuclideanSpace ℝ (Fin d)} {β : ℝ} (hMon : IsStronglyMonotoneSA π g θStar β)
    {α : ℝ} (hα : 0 < α) (θ₀ : EuclideanSpace ℝ (Fin d)) {t : ℕ}
    (ht : mixingTimeSA P π g α ≤ t)
    (hne : {m : ℕ | 1 ≤ m ∧ ∀ k ≥ m, ∀ θ : EuclideanSpace ℝ (Fin d), ∀ x₀ : X,
      ‖(∑ x : X, (P ^ k) x₀ x • g θ x) - (∑ x : X, π x • g θ x)‖ ≤ α * (‖θ‖ + 1)}.Nonempty)
    (hdk : ∀ k ≤ t, saSqErr (markovChainLaw ν (stochasticKernel hP)) g α θ₀ θStar k ≤
      saBound θ₀ θStar σ) :
    saDisturbance (markovChainLaw ν (stochasticKernel hP)) π g α θ₀ θStar t ≤
      15 * α * L ^ 2 * (1 + L / β) ^ 2 * (mixingTimeSA P π g α : ℝ) *
        saBound θ₀ θStar σ := by
  set P_path : Measure (ℕ → X) := markovChainLaw ν (stochasticKernel hP)
  set τ : ℕ := mixingTimeSA P π g α
  set B : ℝ := saBound θ₀ θStar σ
  have hL_pos : 0 < L := by linarith [hLip.one_le_L]
  have hτ_pos : 1 ≤ τ := one_le_mixingTimeSA hne
  have hB_nn : 0 ≤ B := (saBound_pos θ₀ θStar hLip.one_le_sigma).le
  have hσ_le : σ ^ 2 ≤ B := sigma_sq_le_saBound θ₀ θStar σ
  let θ_t : (ℕ → X) → EuclideanSpace ℝ (Fin d) := saIterate g α θ₀ t
  let θ_m : (ℕ → X) → EuclideanSpace ℝ (Fin d) := saIterate g α θ₀ (t - τ)
  let T₁ : (ℕ → X) → ℝ := fun ω ↦
    ⟪θ_t ω - θ_m ω, g (θ_t ω) (ω t) - steadySaDirection π g (θ_t ω)⟫
  let T₂ : (ℕ → X) → ℝ := fun ω ↦
    ⟪θ_m ω - θStar, g (θ_m ω) (ω t) - steadySaDirection π g (θ_m ω)⟫
  let T₃ : (ℕ → X) → ℝ := fun ω ↦
    ⟪θ_m ω - θStar, g (θ_t ω) (ω t) - g (θ_m ω) (ω t)⟫
  let T₄ : (ℕ → X) → ℝ := fun ω ↦
    ⟪θ_m ω - θStar, steadySaDirection π g (θ_m ω) - steadySaDirection π g (θ_t ω)⟫
  have hdecomp : ∀ ω : ℕ → X,
      ⟪θ_t ω - θStar, g (θ_t ω) (ω t) - steadySaDirection π g (θ_t ω)⟫ =
        T₁ ω + T₂ ω + T₃ ω + T₄ ω := by
    intro ω
    have h1 : θ_t ω - θStar = (θ_t ω - θ_m ω) + (θ_m ω - θStar) := by module
    have h2 : g (θ_t ω) (ω t) - steadySaDirection π g (θ_t ω) =
        (g (θ_m ω) (ω t) - steadySaDirection π g (θ_m ω)) +
        ((g (θ_t ω) (ω t) - g (θ_m ω) (ω t)) +
         (steadySaDirection π g (θ_m ω) - steadySaDirection π g (θ_t ω))) := by module
    calc ⟪θ_t ω - θStar, g (θ_t ω) (ω t) - steadySaDirection π g (θ_t ω)⟫
        = ⟪θ_t ω - θ_m ω, g (θ_t ω) (ω t) - steadySaDirection π g (θ_t ω)⟫ +
          ⟪θ_m ω - θStar, g (θ_t ω) (ω t) - steadySaDirection π g (θ_t ω)⟫ := by
          rw [h1, inner_add_left]
      _ = T₁ ω + (T₂ ω + (T₃ ω + T₄ ω)) := by
          congr 1; rw [h2, inner_add_right, inner_add_right]
      _ = T₁ ω + T₂ ω + T₃ ω + T₄ ω := by ring
  have hθt_fac : FactorsThroughPrefix t θ_t := factorsThroughPrefix_saIterate g α θ₀ t
  have hθm_fac : FactorsThroughPrefix (t - τ) θ_m :=
    factorsThroughPrefix_saIterate g α θ₀ (t - τ)
  have hθm_fac_t : FactorsThroughPrefix t θ_m :=
    factorsThroughPrefix_mono (Nat.sub_le t τ) hθm_fac
  have hx_fac : FactorsThroughPrefix t (fun ω : ℕ → X ↦ ω t) :=
    factorsThroughPrefix_eval le_rfl
  have hT₁_int : Integrable T₁ P_path :=
    (factorsThroughPrefix_comp3 hθt_fac hθm_fac_t hx_fac
      fun u v x ↦ ⟪u - v, g u x - steadySaDirection π g u⟫).integrable
  have hT₂_int : Integrable T₂ P_path :=
    (factorsThroughPrefix_comp2 hθm_fac_t hx_fac
      fun v x ↦ ⟪v - θStar, g v x - steadySaDirection π g v⟫).integrable
  have hT₃_int : Integrable T₃ P_path :=
    (factorsThroughPrefix_comp3 hθt_fac hθm_fac_t hx_fac
      fun u v x ↦ ⟪v - θStar, g u x - g v x⟫).integrable
  have hT₄_int : Integrable T₄ P_path :=
    (factorsThroughPrefix_comp2 hθt_fac hθm_fac_t
      fun u v ↦ ⟪v - θStar, steadySaDirection π g v - steadySaDirection π g u⟫).integrable
  have hdrift_int : Integrable (fun ω ↦ ‖θ_t ω - θ_m ω‖ ^ 2) P_path :=
    (factorsThroughPrefix_comp2 hθt_fac hθm_fac_t fun u v ↦ ‖u - v‖ ^ 2).integrable
  have hdt_int : Integrable (fun ω ↦ ‖θ_t ω - θStar‖ ^ 2) P_path :=
    (factorsThroughPrefix_comp hθt_fac fun u ↦ ‖u - θStar‖ ^ 2).integrable
  have hdm_int : Integrable (fun ω ↦ ‖θ_m ω - θStar‖ ^ 2) P_path :=
    (factorsThroughPrefix_comp hθm_fac_t fun v ↦ ‖v - θStar‖ ^ 2).integrable
  have hdrift_bd := saDrift_sq_le hP ν hπ hLip hMon hα.le θ₀ ht hdk
  have hdt_bd : ∫ ω, ‖θ_t ω - θStar‖ ^ 2 ∂P_path ≤ B := hdk t le_rfl
  have hdm_bd : ∫ ω, ‖θ_m ω - θStar‖ ^ 2 ∂P_path ≤ B := hdk (t - τ) (Nat.sub_le t τ)
  have hT₁_bd : ∫ ω, T₁ ω ∂P_path ≤ 7 * α * L ^ 2 * (1 + L / β) ^ 2 * (τ : ℝ) * B :=
    saDisturbance_T1_bound P_path hπ hLip hMon hα hτ_pos hB_nn θ_t θ_m t
      hdrift_int hdt_int hT₁_int hdrift_bd hdt_bd hσ_le
  have hT₂_bd : ∫ ω, T₂ ω ∂P_path ≤ 2 * α * L ^ 2 * (1 + L / β) ^ 2 * (τ : ℝ) * B :=
    saDisturbance_T2_bound hP ν hπ hLip hMon hα hB_nn hne θ₀ ht hdm_int hdm_bd hσ_le
  have hT₃_bd : ∫ ω, T₃ ω ∂P_path ≤ 3 * α * L ^ 2 * (1 + L / β) ^ 2 * (τ : ℝ) * B :=
    saDisturbance_lip_bound P_path θ_t θ_m θStar hα hτ_pos hB_nn hMon.beta_pos hL_pos
      hdrift_int hdm_int hdrift_bd hdm_bd hT₃_int fun ω ↦ by
        have hcs : T₃ ω ≤ ‖θ_m ω - θStar‖ * ‖g (θ_t ω) (ω t) - g (θ_m ω) (ω t)‖ :=
          real_inner_le_norm _ _
        have hlip := hLip.lipschitz (θ_t ω) (θ_m ω) (ω t)
        calc T₃ ω ≤ ‖θ_m ω - θStar‖ * (L * ‖θ_t ω - θ_m ω‖) :=
              hcs.trans (mul_le_mul_of_nonneg_left hlip (norm_nonneg _))
          _ = L * ‖θ_m ω - θStar‖ * ‖θ_t ω - θ_m ω‖ := by ring
  have hT₄_bd : ∫ ω, T₄ ω ∂P_path ≤ 3 * α * L ^ 2 * (1 + L / β) ^ 2 * (τ : ℝ) * B :=
    saDisturbance_lip_bound P_path θ_t θ_m θStar hα hτ_pos hB_nn hMon.beta_pos hL_pos
      hdrift_int hdm_int hdrift_bd hdm_bd hT₄_int fun ω ↦ by
        have hcs : T₄ ω ≤ ‖θ_m ω - θStar‖ *
            ‖steadySaDirection π g (θ_m ω) - steadySaDirection π g (θ_t ω)‖ :=
          real_inner_le_norm _ _
        have hlip := hLip.steady_lipschitz hπ (θ_m ω) (θ_t ω)
        rw [norm_sub_rev (θ_m ω) (θ_t ω)] at hlip
        calc T₄ ω ≤ ‖θ_m ω - θStar‖ * (L * ‖θ_t ω - θ_m ω‖) :=
              hcs.trans (mul_le_mul_of_nonneg_left hlip (norm_nonneg _))
          _ = L * ‖θ_m ω - θStar‖ * ‖θ_t ω - θ_m ω‖ := by ring
  have hsum_int :
      saDisturbance P_path π g α θ₀ θStar t =
        (∫ ω, T₁ ω ∂P_path) + (∫ ω, T₂ ω ∂P_path) +
          (∫ ω, T₃ ω ∂P_path) + (∫ ω, T₄ ω ∂P_path) := by
    have h1 := integral_add ((hT₁_int.add hT₂_int).add hT₃_int) hT₄_int
    have h2 := integral_add (hT₁_int.add hT₂_int) hT₃_int
    have h3 := integral_add hT₁_int hT₂_int
    simp only [Pi.add_apply] at h1 h2 h3
    rw [saDisturbance_def,
      show (fun ω ↦ ⟪θ_t ω - θStar, g (θ_t ω) (ω t) - steadySaDirection π g (θ_t ω)⟫) =
        fun ω ↦ ((T₁ ω + T₂ ω) + T₃ ω) + T₄ ω from funext hdecomp, h1, h2, h3]
  linarith

private lemma nonlinearSA_stepSize_le_eight {L β α : ℝ} {τ : ℕ}
    (hL : 1 ≤ L) (hβ : 0 < β) (hα : 0 < α) (hτ : 1 ≤ τ)
    (hstep : α ≤ betaBar β / (34 * (1 + L / β) ^ 2 * (τ : ℝ) * L ^ 2)) :
    8 * α * L * (1 + L / β) * (τ : ℝ) ≤ 1 := by
  have hL_pos : 0 < L := by linarith
  have hratio_ge : 1 ≤ 1 + L / β := by have := div_pos hL_pos hβ; linarith
  have hprod : L * (1 + L / β) ≤ L ^ 2 * (1 + L / β) ^ 2 :=
    mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
  have h2 : 8 * L * (1 + L / β) ≤ 34 * (1 + L / β) ^ 2 * L ^ 2 := by
    have h0 : (0 : ℝ) ≤ L ^ 2 * (1 + L / β) ^ 2 := by positivity
    linarith [show 34 * (1 + L / β) ^ 2 * L ^ 2 = 34 * (L ^ 2 * (1 + L / β) ^ 2) by ring,
      show 8 * L * (1 + L / β) = 8 * (L * (1 + L / β)) by ring]
  have h1 : 8 * α * L * (1 + L / β) * (τ : ℝ) ≤
      34 * (1 + L / β) ^ 2 * α * L ^ 2 * (τ : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 hα.le) (Nat.cast_nonneg τ)
    linarith [show 8 * α * L * (1 + L / β) * (τ : ℝ) =
        α * (8 * L * (1 + L / β)) * (τ : ℝ) by ring,
      show 34 * (1 + L / β) ^ 2 * α * L ^ 2 * (τ : ℝ) =
        α * (34 * (1 + L / β) ^ 2 * L ^ 2) * (τ : ℝ) by ring]
  have hmul := (le_div_iff₀ (by positivity : 0 < 34 * (1 + L / β) ^ 2 * (τ : ℝ) * L ^ 2)).mp hstep
  have hstepC : 34 * (1 + L / β) ^ 2 * α * L ^ 2 * (τ : ℝ) ≤ betaBar β := by linarith
  have hbbar1 : betaBar β ≤ 1 := betaBar_le_one hβ
  linarith

private lemma nonlinearSA_step_bounds {d₀ d₁ e α β L σ B : ℝ} {τ : ℕ}
    (hL : 1 ≤ L) (hβ : 0 < β) (hα : 0 < α) (hτ : 1 ≤ τ)
    (hd₀_nn : 0 ≤ d₀) (hd₀_le : d₀ ≤ B) (hσ_le : σ ^ 2 ≤ B) (hB_nn : 0 ≤ B)
    (hstep : α ≤ betaBar β / (34 * (1 + L / β) ^ 2 * (τ : ℝ) * L ^ 2))
    (hrec : d₁ ≤ (1 - 2 * α * β + 2 * α ^ 2 * L ^ 2) * d₀ +
      2 * α ^ 2 * L ^ 2 * ((1 + L / β) * σ) ^ 2 + 2 * α * e)
    (hdist : e ≤ 15 * α * L ^ 2 * (1 + L / β) ^ 2 * (τ : ℝ) * B) :
    d₁ ≤ (1 - α * β) * d₀ + 32 * (1 + L / β) ^ 2 * α ^ 2 * L ^ 2 * (τ : ℝ) * B ∧
      d₁ ≤ B := by
  have hL_pos : 0 < L := by linarith
  have hLsq : 1 ≤ L ^ 2 := by nlinarith
  have hratio_ge : 1 ≤ 1 + L / β := by have := div_pos hL_pos hβ; linarith
  have hratio_sq : 1 ≤ (1 + L / β) ^ 2 := by nlinarith
  have hC_ge : (8 : ℝ) ≤ 34 * (1 + L / β) ^ 2 := by linarith
  have h1_le_τ : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
  have hmul := (le_div_iff₀ (by positivity : 0 < 34 * (1 + L / β) ^ 2 * (τ : ℝ) * L ^ 2)).mp hstep
  have hstepC : 34 * (1 + L / β) ^ 2 * α * L ^ 2 * (τ : ℝ) ≤ betaBar β := by linarith
  have h2αL2_le_bbar : 2 * α * L ^ 2 ≤ betaBar β := by
    have ha : 2 * (α * L ^ 2) ≤ (34 * (1 + L / β) ^ 2) * (α * L ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hb : (34 * (1 + L / β) ^ 2) * (α * L ^ 2) ≤
        ((34 * (1 + L / β) ^ 2) * (α * L ^ 2)) * (τ : ℝ) :=
      le_mul_of_one_le_right (by positivity) h1_le_τ
    linarith [show ((34 * (1 + L / β) ^ 2) * (α * L ^ 2)) * (τ : ℝ) =
      34 * (1 + L / β) ^ 2 * α * L ^ 2 * (τ : ℝ) by ring]
  have h2α2L2_le : 2 * α ^ 2 * L ^ 2 ≤ α * β := by
    have ha := mul_le_mul_of_nonneg_left h2αL2_le_bbar hα.le
    have hb := mul_le_mul_of_nonneg_left (betaBar_le_beta β) hα.le
    linarith [show 2 * α ^ 2 * L ^ 2 = α * (2 * α * L ^ 2) by ring]
  have hlin_le : (1 - 2 * α * β + 2 * α ^ 2 * L ^ 2) * d₀ ≤ (1 - α * β) * d₀ :=
    mul_le_mul_of_nonneg_right (by linarith) hd₀_nn
  have hσ'_bd : 2 * α ^ 2 * L ^ 2 * ((1 + L / β) * σ) ^ 2 ≤
      2 * (1 + L / β) ^ 2 * α ^ 2 * L ^ 2 * (τ : ℝ) * B := by
    have heq : ((1 + L / β) * σ) ^ 2 = (1 + L / β) ^ 2 * σ ^ 2 := by ring
    rw [heq]
    have ha : 2 * α ^ 2 * L ^ 2 * ((1 + L / β) ^ 2 * σ ^ 2) ≤
        2 * α ^ 2 * L ^ 2 * ((1 + L / β) ^ 2 * B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ_le (sq_nonneg _)) (by positivity)
    have hb : 2 * α ^ 2 * L ^ 2 * ((1 + L / β) ^ 2 * B) ≤
        2 * α ^ 2 * L ^ 2 * ((1 + L / β) ^ 2 * B) * (τ : ℝ) :=
      le_mul_of_one_le_right (by positivity) h1_le_τ
    linarith
  have h2dist : 2 * α * e ≤ 30 * (1 + L / β) ^ 2 * α ^ 2 * L ^ 2 * (τ : ℝ) * B := by
    have ha := mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ 2 * α)
    linarith
  have hcontract : d₁ ≤ (1 - α * β) * d₀ +
      32 * (1 + L / β) ^ 2 * α ^ 2 * L ^ 2 * (τ : ℝ) * B := by linarith
  refine ⟨hcontract, ?_⟩
  have hbprod : betaBar β * β ≤ 1 := by
    have ha := mul_le_mul_of_nonneg_right (min_le_right β (1 / β)) hβ.le
    have hb : (1 / β) * β = 1 := one_div_mul_cancel hβ.ne'
    rw [betaBar_def]
    linarith
  have hαβ_le : α * β ≤ 1 / 8 := by
    have hLτ : 1 ≤ L ^ 2 * (τ : ℝ) := one_le_mul_of_one_le_of_one_le hLsq h1_le_τ
    have ha : 8 * (α * β) ≤ (34 * (1 + L / β) ^ 2) * (α * β) :=
      mul_le_mul_of_nonneg_right hC_ge (by positivity)
    have hb : (34 * (1 + L / β) ^ 2) * (α * β) ≤
        ((34 * (1 + L / β) ^ 2) * (α * β)) * (L ^ 2 * (τ : ℝ)) :=
      le_mul_of_one_le_right (by positivity) hLτ
    have hc := mul_le_mul_of_nonneg_right hstepC hβ.le
    linarith [show ((34 * (1 + L / β) ^ 2) * (α * β)) * (L ^ 2 * (τ : ℝ)) =
      (34 * (1 + L / β) ^ 2 * α * L ^ 2 * (τ : ℝ)) * β by ring]
  have hd₀_term : (1 - α * β) * d₀ ≤ (1 - α * β) * B :=
    mul_le_mul_of_nonneg_left hd₀_le (by linarith)
  have htail_le : 32 * (1 + L / β) ^ 2 * α ^ 2 * L ^ 2 * (τ : ℝ) * B ≤
      α * betaBar β * B := by
    have ha : 32 * (1 + L / β) ^ 2 * α ^ 2 * L ^ 2 * (τ : ℝ) * B ≤
        (α * (34 * (1 + L / β) ^ 2 * α * L ^ 2 * (τ : ℝ))) * B := by
      have h0 : 0 ≤ (1 + L / β) ^ 2 * α ^ 2 * L ^ 2 * (τ : ℝ) * B := by positivity
      linarith [show (α * (34 * (1 + L / β) ^ 2 * α * L ^ 2 * (τ : ℝ))) * B =
        34 * (1 + L / β) ^ 2 * α ^ 2 * L ^ 2 * (τ : ℝ) * B by ring]
    have hb : (α * (34 * (1 + L / β) ^ 2 * α * L ^ 2 * (τ : ℝ))) * B ≤
        (α * betaBar β) * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstepC hα.le) hB_nn
    exact ha.trans hb
  have hα_bbar : α * betaBar β ≤ α * β := mul_le_mul_of_nonneg_left (betaBar_le_beta β) hα.le
  calc d₁ ≤ (1 - α * β) * d₀ + 32 * (1 + L / β) ^ 2 * α ^ 2 * L ^ 2 * (τ : ℝ) * B := hcontract
    _ ≤ (1 - α * β) * B + α * betaBar β * B := add_le_add hd₀_term htail_le
    _ = (1 - α * β + α * betaBar β) * B := by ring
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right (by linarith) hB_nn
    _ = B := one_mul B

/-- **Theorem `\ref{thm:nonlinearSA}` (Uniform iterate boundedness for nonlinear SA):**
under Assumptions `\ref{ass:lips}` and `\ref{ass:diss}`, for
$0 < \alpha \le \frac{\bar{\beta}}{C \tau_\alpha L^2}$ with $C = 34 (1 + L/\beta)^2 \ge 8$,
the iterates of `\eqref{eqn:SA}` satisfy $d_t \le B$ for all $t \ge 0$. -/
theorem saSqErr_le_of_stepSize [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (ν : Measure X) [IsProbabilityMeasure ν]
    {π : X → ℝ} (hπ : IsProbDist π)
    {g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    {L σ : ℝ} (hLip : IsUniformLipschitzSA g L σ)
    {θStar : EuclideanSpace ℝ (Fin d)} {β : ℝ} (hMon : IsStronglyMonotoneSA π g θStar β)
    {α : ℝ} (hα : 0 < α)
    (hstep : α ≤ betaBar β / (34 * (1 + L / β) ^ 2 * (mixingTimeSA P π g α : ℝ) * L ^ 2))
    (hne : {m : ℕ | 1 ≤ m ∧ ∀ k ≥ m, ∀ θ : EuclideanSpace ℝ (Fin d), ∀ x₀ : X,
      ‖(∑ x : X, (P ^ k) x₀ x • g θ x) - (∑ x : X, π x • g θ x)‖ ≤ α * (‖θ‖ + 1)}.Nonempty)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    saSqErr (markovChainLaw ν (stochasticKernel hP)) g α θ₀ θStar t ≤
      saBound θ₀ θStar σ := by
  set P_path : Measure (ℕ → X) := markovChainLaw ν (stochasticKernel hP)
  set τ : ℕ := mixingTimeSA P π g α
  set B : ℝ := saBound θ₀ θStar σ
  have hτ_pos : 1 ≤ τ := one_le_mixingTimeSA hne
  have hstep8 : 8 * α * L * (1 + L / β) * (τ : ℝ) ≤ 1 :=
    nonlinearSA_stepSize_le_eight hLip.one_le_L hMon.beta_pos hα hτ_pos hstep
  have hσ_le : σ ^ 2 ≤ B := sigma_sq_le_saBound θ₀ θStar σ
  have hB_nn : 0 ≤ B := (saBound_pos θ₀ θStar hLip.one_le_sigma).le
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t ≤ τ
    · exact saSqErr_le_of_le hP ν hπ hLip hMon hα.le hstep8 θ₀ ht
    · push Not at ht
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      have hm_ge : τ ≤ m := by omega
      have ih_le : ∀ k ≤ m, saSqErr P_path g α θ₀ θStar k ≤ B :=
        fun k hk ↦ ih k (Nat.lt_succ_of_le hk)
      have hrec := saSqErr_succ_le hP ν hπ hLip hMon hα.le θ₀ m
      have hdist := saDisturbance_le hP ν hπ hLip hMon hα θ₀ hm_ge hne ih_le
      exact (nonlinearSA_step_bounds hLip.one_le_L hMon.beta_pos hα hτ_pos
        (saSqErr_nonneg P_path g α θ₀ θStar m) (ih_le m le_rfl) hσ_le hB_nn
        hstep hrec hdist).2

/-- **Theorem `\ref{thm:nonlinearSA}` (One-step linear contraction for $t \ge \tau_\alpha$):**
for all $t \ge \tau_\alpha$,
$$d_{t+1} \le (1 - \alpha \beta) d_t + 32 (1 + L/\beta)^2 \alpha^2 L^2 \tau_\alpha B.$$ -/
theorem saSqErr_succ_contract_le [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (ν : Measure X) [IsProbabilityMeasure ν]
    {π : X → ℝ} (hπ : IsProbDist π)
    {g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    {L σ : ℝ} (hLip : IsUniformLipschitzSA g L σ)
    {θStar : EuclideanSpace ℝ (Fin d)} {β : ℝ} (hMon : IsStronglyMonotoneSA π g θStar β)
    {α : ℝ} (hα : 0 < α)
    (hstep : α ≤ betaBar β / (34 * (1 + L / β) ^ 2 * (mixingTimeSA P π g α : ℝ) * L ^ 2))
    (hne : {m : ℕ | 1 ≤ m ∧ ∀ k ≥ m, ∀ θ : EuclideanSpace ℝ (Fin d), ∀ x₀ : X,
      ‖(∑ x : X, (P ^ k) x₀ x • g θ x) - (∑ x : X, π x • g θ x)‖ ≤ α * (‖θ‖ + 1)}.Nonempty)
    (θ₀ : EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : mixingTimeSA P π g α ≤ t) :
    saSqErr (markovChainLaw ν (stochasticKernel hP)) g α θ₀ θStar (t + 1) ≤
      (1 - α * β) * saSqErr (markovChainLaw ν (stochasticKernel hP)) g α θ₀ θStar t +
        32 * (1 + L / β) ^ 2 * α ^ 2 * L ^ 2 * (mixingTimeSA P π g α : ℝ) *
          saBound θ₀ θStar σ := by
  set P_path : Measure (ℕ → X) := markovChainLaw ν (stochasticKernel hP)
  set τ : ℕ := mixingTimeSA P π g α
  set B : ℝ := saBound θ₀ θStar σ
  have hτ_pos : 1 ≤ τ := one_le_mixingTimeSA hne
  have hdk : ∀ k ≤ t, saSqErr P_path g α θ₀ θStar k ≤ B :=
    fun k _ ↦ saSqErr_le_of_stepSize hP ν hπ hLip hMon hα hstep hne θ₀ k
  have hrec := saSqErr_succ_le hP ν hπ hLip hMon hα.le θ₀ t
  have hdist := saDisturbance_le hP ν hπ hLip hMon hα θ₀ ht hne hdk
  have hσ_le : σ ^ 2 ≤ B := sigma_sq_le_saBound θ₀ θStar σ
  have hB_nn : 0 ≤ B := (saBound_pos θ₀ θStar hLip.one_le_sigma).le
  exact (nonlinearSA_step_bounds hLip.one_le_L hMon.beta_pos hα hτ_pos
    (saSqErr_nonneg P_path g α θ₀ θStar t) (hdk t le_rfl) hσ_le hB_nn
    hstep hrec hdist).1

/-- **Theorem `\ref{thm:nonlinearSA}` (Combined existential-constant form):**
for any problem parameters $L, \sigma \ge 1$ and $\beta > 0$, there exists $C \ge 8$ such that for
$0 < \alpha \le \frac{\bar{\beta}}{C \tau_\alpha L^2}$, both $d_t \le B$ ($\forall t \ge 0$) and
$d_{t+1} \le (1 - \alpha \beta) d_t + C \alpha^2 L^2 \tau_\alpha B$ ($\forall t \ge \tau_\alpha$)
hold. -/
theorem exists_stepSize_factor_nonlinearSA {L β : ℝ} (hL : 1 ≤ L) (hβ : 0 < β) :
    ∃ C : ℝ, 8 ≤ C ∧
      ∀ {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
        [MeasurableSpace X] [MeasurableSingletonClass X]
        {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (ν : Measure X) [IsProbabilityMeasure ν]
        {π : X → ℝ}, IsProbDist π →
        ∀ {g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
          {σ : ℝ}, IsUniformLipschitzSA g L σ →
        ∀ {θStar : EuclideanSpace ℝ (Fin d)}, IsStronglyMonotoneSA π g θStar β →
        ∀ {α : ℝ}, 0 < α →
        α ≤ betaBar β / (C * (mixingTimeSA P π g α : ℝ) * L ^ 2) →
        {m : ℕ | 1 ≤ m ∧ ∀ k ≥ m, ∀ θ : EuclideanSpace ℝ (Fin d), ∀ x₀ : X,
          ‖(∑ x : X, (P ^ k) x₀ x • g θ x) - (∑ x : X, π x • g θ x)‖ ≤ α * (‖θ‖ + 1)}.Nonempty →
        ∀ (θ₀ : EuclideanSpace ℝ (Fin d)),
          (∀ t : ℕ, saSqErr (markovChainLaw ν (stochasticKernel hP)) g α θ₀ θStar t ≤
            saBound θ₀ θStar σ) ∧
          (∀ t : ℕ, mixingTimeSA P π g α ≤ t →
            saSqErr (markovChainLaw ν (stochasticKernel hP)) g α θ₀ θStar (t + 1) ≤
              (1 - α * β) * saSqErr (markovChainLaw ν (stochasticKernel hP)) g α θ₀ θStar t +
                C * α ^ 2 * L ^ 2 * (mixingTimeSA P π g α : ℝ) * saBound θ₀ θStar σ) := by
  have hL_pos : 0 < L := by linarith
  have hratio_ge : 1 ≤ 1 + L / β := by have := div_pos hL_pos hβ; linarith
  refine ⟨34 * (1 + L / β) ^ 2, by nlinarith, ?_⟩
  intro X _ _ d _ _ P hP ν _ π hπ g σ hLip θStar hMon α hα hstep hne θ₀
  refine ⟨fun t ↦ saSqErr_le_of_stepSize hP ν hπ hLip hMon hα hstep hne θ₀ t, fun t ht ↦ ?_⟩
  have hcon := saSqErr_succ_contract_le hP ν hπ hLip hMon hα hstep hne θ₀ ht
  have hB_nn : 0 ≤ saBound θ₀ θStar σ := (saBound_pos θ₀ θStar hLip.one_le_sigma).le
  have hτ_nn : (0 : ℝ) ≤ (mixingTimeSA P π g α : ℝ) := Nat.cast_nonneg _
  have htail : 32 * (1 + L / β) ^ 2 * α ^ 2 * L ^ 2 * (mixingTimeSA P π g α : ℝ) *
      saBound θ₀ θStar σ ≤
      34 * (1 + L / β) ^ 2 * α ^ 2 * L ^ 2 * (mixingTimeSA P π g α : ℝ) *
        saBound θ₀ θStar σ := by
    nlinarith [mul_nonneg (by positivity : 0 ≤ (1 + L / β) ^ 2 * α ^ 2 * L ^ 2 *
      (mixingTimeSA P π g α : ℝ)) hB_nn]
  exact hcon.trans (by gcongr)

end NonlinearSAConvergence

/-! ### 3. Instantiation on TD(0) and Inexact / Perturbed SA Decomposition -/

section InstantiationAndInexactSA

/-- **TD(0) as an instance of Nonlinear SA (`main.tex` line 398, 413):**
under a two-sided reward bound $|R_\mu(s)| \le \bar{r}$, the statewise TD(0) direction
$g_{\mathrm{state}}(\theta; s)$ satisfies `IsUniformLipschitzSA` with $L = 2$ and
$\sigma = \max\{1, \bar{r}\}$, and `IsStronglyMonotoneSA` with $\beta = \omega(1 - \gamma) > 0$.
-/
theorem tdLearning_isNonlinearSA {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (M : FiniteMDP S A) (μ : S → A) {K : ℕ} (F : LinearFeatureMap S K) [NeZero K]
    {π : S → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ s : S, 0 < π s)
    (hstat : IsStationaryMeasure (M.policyMatrix μ) π)
    {rBar : ℝ} (hR : ∀ s : S, |M.policyReward μ s| ≤ rBar)
    {θStar : EuclideanSpace ℝ (Fin K)} (hStar : steadyTdDirection M μ F π θStar = 0) :
    IsUniformLipschitzSA (stateTdDirection M μ F) 2 (max 1 rBar) ∧
      IsStronglyMonotoneSA π (stateTdDirection M μ F) θStar
        (F.minEig π * (1 - M.discount)) := by
  have hzero : steadySaDirection π (stateTdDirection M μ F) θStar = 0 := by
    simpa [steadySaDirection_def, steadyTdDirection_def] using hStar
  refine ⟨⟨by norm_num, le_max_left 1 rBar,
    fun θ₁ θ₂ s ↦ norm_stateTdDirection_sub_le M μ F θ₁ θ₂ s,
    fun θ s ↦ ?_⟩,
    ⟨hzero,
      mul_pos (F.minEig_pos hπ_pos) (sub_pos.mpr M.discount_lt_one),
      fun θ ↦ ?_⟩⟩
  · have hP := M.isStochasticMatrix_policyMatrix μ
    rw [stateTdDirection_def]
    calc ‖∑ s' : S, M.policyMatrix μ s s' • tdDirection M μ F θ s s'‖
        ≤ ∑ s' : S, ‖M.policyMatrix μ s s' • tdDirection M μ F θ s s'‖ := norm_sum_le _ _
      _ = ∑ s' : S, M.policyMatrix μ s s' * ‖tdDirection M μ F θ s s'‖ :=
          Finset.sum_congr rfl fun s' _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hP.nonneg s s')]
      _ ≤ ∑ s' : S, M.policyMatrix μ s s' * (2 * (‖θ‖ + max 1 rBar)) :=
          Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
            ((norm_tdDirection_le_of_abs_le M μ F hR θ s s').trans
              (by linarith [le_max_right (1 : ℝ) rBar]))
            (hP.nonneg s s')
      _ = 2 * (‖θ‖ + max 1 rBar) := by rw [← Finset.sum_mul, hP.row_sum s, one_mul]
  · rw [hzero, sub_zero]
    have hsub := inner_sub_steadyTdDirection_sub_le M μ F hπ.nonneg hstat hStar θ
    simpa [steadySaDirection_def, steadyTdDirection_def, neg_mul] using hsub

/-- Prefix $(\theta_0, \dots, \theta_t)$ of the inexact / perturbed stochastic approximation
recursion $\theta_{k+1} = \theta_k + \alpha \tilde{g}_k(\theta_0, \dots, \theta_k; \omega)$
(`\eqref{eqn:inexactSA}`, line 429). -/
noncomputable def inexactSaPrefix {X : Type*} {d : ℕ}
    (gTilde : (t : ℕ) → (Fin (t + 1) → EuclideanSpace ℝ (Fin d)) → (ℕ → X) →
      EuclideanSpace ℝ (Fin d))
    (α : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    (t : ℕ) → (ℕ → X) → Fin (t + 1) → EuclideanSpace ℝ (Fin d)
  | 0, _ => fun _ ↦ θ₀
  | t + 1, ω =>
    Fin.snoc (inexactSaPrefix gTilde α θ₀ t ω)
      (inexactSaPrefix gTilde α θ₀ t ω (Fin.last t) +
        α • gTilde t (inexactSaPrefix gTilde α θ₀ t ω) ω)

/-- Inexact / perturbed stochastic approximation recursion $\theta_{t+1} = \theta_t + \alpha
\tilde{g}_t$ (`\eqref{eqn:inexactSA}`, line 429). -/
noncomputable def inexactSaIterate {X : Type*} {d : ℕ}
    (gTilde : (t : ℕ) → (Fin (t + 1) → EuclideanSpace ℝ (Fin d)) → (ℕ → X) →
      EuclideanSpace ℝ (Fin d))
    (α : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → X) :
    EuclideanSpace ℝ (Fin d) :=
  inexactSaPrefix gTilde α θ₀ t ω (Fin.last t)

@[simp]
lemma inexactSaIterate_zero {X : Type*} {d : ℕ}
    (gTilde : (t : ℕ) → (Fin (t + 1) → EuclideanSpace ℝ (Fin d)) → (ℕ → X) →
      EuclideanSpace ℝ (Fin d))
    (α : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → X) :
    inexactSaIterate gTilde α θ₀ 0 ω = θ₀ := rfl

@[simp]
lemma inexactSaIterate_succ {X : Type*} {d : ℕ}
    (gTilde : (t : ℕ) → (Fin (t + 1) → EuclideanSpace ℝ (Fin d)) → (ℕ → X) →
      EuclideanSpace ℝ (Fin d))
    (α : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → X) :
    inexactSaIterate gTilde α θ₀ (t + 1) ω =
      inexactSaIterate gTilde α θ₀ t ω +
        α • gTilde t (inexactSaPrefix gTilde α θ₀ t ω) ω := by
  simp only [inexactSaIterate, inexactSaPrefix, Fin.snoc_last]

lemma inexactSaPrefix_apply {X : Type*} {d : ℕ}
    (gTilde : (t : ℕ) → (Fin (t + 1) → EuclideanSpace ℝ (Fin d)) → (ℕ → X) →
      EuclideanSpace ℝ (Fin d))
    (α : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → X) :
    ∀ (t : ℕ) (i : Fin (t + 1)),
      inexactSaPrefix gTilde α θ₀ t ω i = inexactSaIterate gTilde α θ₀ i.1 ω
  | 0, i => by
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
    subst hi; rfl
  | t + 1, i => by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rfl
    · simp only [inexactSaPrefix, Fin.snoc_castSucc, Fin.val_castSucc]
      exact inexactSaPrefix_apply gTilde α θ₀ ω t j

/-- Time-varying delayed stochastic approximation gradient $\tilde{g}_t =
g(\theta_{t - \tau_t}; X_{t - \tau_t})$ with potentially random delay $\tau_t(\omega)$
(`main.tex` line 432). -/
def delayedSaDirection {X : Type*} {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (delay : ℕ → (ℕ → X) → ℕ)
    (t : ℕ) (θHist : Fin (t + 1) → EuclideanSpace ℝ (Fin d)) (ω : ℕ → X) :
    EuclideanSpace ℝ (Fin d) :=
  g (θHist ⟨t - delay t ω, Nat.lt_succ_of_le (Nat.sub_le t (delay t ω))⟩)
    (ω (t - delay t ω))

/-- **Perturbed SA nominal + Markov-noise + perturbation decomposition (`main.tex` line 436):**
$$\theta_{t+1} = \underbrace{(\theta_t + \alpha \bar{g}(\theta_t))}_{\mathcal{A}} +
\underbrace{\alpha(g(\theta_t; X_t) - \bar{g}(\theta_t))}_{e_{1,t}} +
\underbrace{\alpha(\tilde{g}_t - g(\theta_t; X_t))}_{e_{2,t}}.$$ -/
theorem inexactSaIterate_succ_eq_decomp {X : Type*} [Fintype X] {d : ℕ}
    (π : X → ℝ) (g : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (gTilde : (t : ℕ) → (Fin (t + 1) → EuclideanSpace ℝ (Fin d)) → (ℕ → X) →
      EuclideanSpace ℝ (Fin d))
    (α : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (ω : ℕ → X) (t : ℕ) :
    inexactSaIterate gTilde α θ₀ (t + 1) ω =
      (inexactSaIterate gTilde α θ₀ t ω +
          α • steadySaDirection π g (inexactSaIterate gTilde α θ₀ t ω)) +
        α • (g (inexactSaIterate gTilde α θ₀ t ω) (ω t) -
          steadySaDirection π g (inexactSaIterate gTilde α θ₀ t ω)) +
        α • (gTilde t (inexactSaPrefix gTilde α θ₀ t ω) ω -
          g (inexactSaIterate gTilde α θ₀ t ω) (ω t)) := by
  rw [inexactSaIterate_succ]
  module

end InstantiationAndInexactSA

end Papers.arxiv_2403_02476
