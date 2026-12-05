module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Gasnikov, M. S. Alkousa, A. V.
   Lobanov, Y. V. Dorn, F. S. Stonyakin, I. A. Kuruzov, S. R. Singh, "On quasi-convex smooth
   optimization problems by a comparison oracle", arXiv:2411.16745,
   https://arxiv.org/abs/2411.16745. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16745.ApproxAdaptNGD
public import Papers.arxiv_2411_16745.GradientEstimation

/-!
# Comparison-Based Adaptive Normalized Gradient Descent (`Comparison-AdaNGD`)

This module formalizes Problem 4.1 (`main_problem2`), Algorithm 3 (`alg:quasi`,
`Comparison-AdaNGD`), Lemma 4.3 (`lemm3`), and Theorem 4.4 (`theo:rate_quasi`) from Section 4
(`sect:quasicompamethod`) of A. V. Gasnikov, M. S. Alkousa, A. V. Lobanov, Y. V. Dorn,
F. S. Stonyakin, I. A. Kuruzov, and S. R. Singh, *On quasi-convex smooth optimization problems by
a comparison oracle*, `arXiv:2411.16745`. All results are proved under standard Lean axioms.

## Main declarations

- `IsApproxSolution` and `sub_le_nesterovModulus_of_isApproxSolution`: Problem 4.1 optimality
  criterion `v_f(x̂, x_*) ≤ ε` and its consequence `f(x̂) - f(x_*) ≤ ω(ε)`.
- `comparisonAdaNGDNumIters`, `comparisonAdaNGDDelta`, `comparisonAdaNGD`,
  `comparisonAdaNGDQueries`: parameters, iterates, and total comparison-oracle query count of
  Algorithm 3 (`Comparison-AdaNGD`).
- `comparisonAdaNGD_min_nesterovV_le` and `exists_comparisonAdaNGD_isApproxSolution`: repaired
  Lemma 4.3 (`lemm3`), establishing `min_{k < N} v_f(x_k, x_*) ≤ ε` under an iterate-wise diameter
  bound and localized gradient lower bound `γ > 0`.
- `comparisonAdaNGDQueries_le`: explicit `O((n D² / ε²) log(n D / ε))` total query complexity
  bound for Algorithm 3.
- `comparisonAdaNGD_rate` and `exists_gamma_comparisonAdaNGD_rate`: repaired Theorem 4.4
  (`theo:rate_quasi`), combining convergence, suboptimality via `nesterovModulus`, and query
  complexity, and discharging existence of `γ > 0` from strict quasiconvexity and uniqueness of the
  global minimizer via compactness.

## Source correspondence

- `mainFullpaper.tex` (`arXiv:2411.16745`), Section 4 (`sect:quasicompamethod`):
  - Problem 4.1 (`main_problem2`, lines 232–237) → `IsApproxSolution`,
    `sub_le_nesterovModulus_of_isApproxSolution`.
  - Algorithm 3 (`alg:quasi`, lines 241–253) → `comparisonAdaNGDNumIters`,
    `comparisonAdaNGDDelta`, `comparisonAdaNGD`, `comparisonAdaNGDQueries`.
  - Lemma 4.3 (`lemm3`, lines 340–353) → `comparisonAdaNGD_min_nesterovV_le`,
    `exists_comparisonAdaNGD_isApproxSolution`.
  - Theorem 4.4 (`theo:rate_quasi`, lines 358–382) → `comparisonAdaNGDQueries_le`,
    `comparisonAdaNGD_rate`, `exists_gamma_comparisonAdaNGD_rate`.

## Mathematical notes

- Convergence and query complexity of `Comparison-AdaNGD` are formulated with the iterate-wise
  diameter bound `‖x_k - x_*‖ ≤ D` for `k < N`, integer iteration count `N = ⌈18 D² / ε²⌉`, an
  explicit localized gradient lower bound `γ > 0` (discharged via compactness in
  `exists_gamma_comparisonAdaNGD_rate`), and the query bound
  `132 * (n * D² / ε²) * (log₂(2 n D / ε) + 1)`.
-/

public section

noncomputable section

open Finset Metric Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2411_16745

section ProblemFormulation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An `ε`-approximate solution of Problem 4.1 (`main_problem2`, lines 232–237): a point `xHat`
satisfying `nesterovV g xHat xStar ≤ ε`. -/
def IsApproxSolution (g : E → E) (xStar : E) (ε : ℝ) (xHat : E) : Prop :=
  nesterovV g xHat xStar ≤ ε

/-- Defining formula for `IsApproxSolution`. -/
theorem isApproxSolution_def (g : E → E) (xStar : E) (ε : ℝ) (xHat : E) :
    IsApproxSolution g xStar ε xHat = (nesterovV g xHat xStar ≤ ε) := by rfl

/-- Characterization of `IsApproxSolution`. -/
@[simp]
theorem isApproxSolution_iff {g : E → E} {xStar : E} {ε : ℝ} {xHat : E} :
    IsApproxSolution g xStar ε xHat ↔ nesterovV g xHat xStar ≤ ε := by rfl

/-- On a proper real inner product space, every `ε`-approximate solution of a differentiable
strictly quasiconvex objective satisfies the function-value bound
`f xHat - f xStar ≤ nesterovModulus f xStar ε`. -/
theorem sub_le_nesterovModulus_of_isApproxSolution [ProperSpace E]
    {f : E → ℝ} {g : E → E} {xStar xHat : E} {ε : ℝ}
    (hf : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hsq : IsStrictlyQuasiconvex f g xStar)
    (hsol : IsApproxSolution g xStar ε xHat) :
    f xHat - f xStar ≤ nesterovModulus f xStar ε := by
  have hcont : Continuous f :=
    continuous_iff_continuousAt.2 fun z ↦ (hf z).continuousAt
  have hsq' := isStrictlyQuasiconvex_iff.1 hsq
  have hv_nonneg : 0 ≤ nesterovV g xHat xStar :=
    nesterovV_nonneg_of_quasiconvexOn hf hsq'.1 (hsq'.2.1 (mem_univ xHat))
  exact (sub_le_nesterovModulus_nesterovV_of_strictlyQuasiconvex hf hsq xHat).trans
    (nesterovModulus_mono hcont xStar hv_nonneg hsol)

end ProblemFormulation

section AlgorithmParameters

/-- Iteration budget `N = ⌈18 D² / ε²⌉` of Algorithm 3 (`Comparison-AdaNGD`). -/
def comparisonAdaNGDNumIters (D ε : ℝ) : ℕ :=
  Nat.ceil (18 * D ^ 2 / ε ^ 2)

/-- Defining formula for `comparisonAdaNGDNumIters`. -/
theorem comparisonAdaNGDNumIters_def (D ε : ℝ) :
    comparisonAdaNGDNumIters D ε = Nat.ceil (18 * D ^ 2 / ε ^ 2) := by rfl

/-- For `0 < D` and `0 < ε`, the iteration budget `comparisonAdaNGDNumIters D ε` is positive. -/
theorem comparisonAdaNGDNumIters_pos {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    0 < comparisonAdaNGDNumIters D ε := by
  rw [comparisonAdaNGDNumIters_def]
  exact Nat.ceil_pos.2 (by positivity)

/-- Lower bound `18 D² / ε² ≤ comparisonAdaNGDNumIters D ε`. -/
theorem le_comparisonAdaNGDNumIters (D ε : ℝ) :
    18 * D ^ 2 / ε ^ 2 ≤ (comparisonAdaNGDNumIters D ε : ℝ) := by
  rw [comparisonAdaNGDNumIters_def]
  exact Nat.le_ceil _

/-- Upper bound `comparisonAdaNGDNumIters D ε ≤ 18 D² / ε² + 1` for `0 < ε`. -/
theorem comparisonAdaNGDNumIters_le (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (comparisonAdaNGDNumIters D ε : ℝ) ≤ 18 * D ^ 2 / ε ^ 2 + 1 := by
  rw [comparisonAdaNGDNumIters_def]
  exact (Nat.ceil_lt_add_one (by positivity)).le

/-- Gradient-direction precision `δ = ε / (2 D)` used in Algorithm 3 (`Comparison-AdaNGD`). -/
def comparisonAdaNGDDelta (D ε : ℝ) : ℝ :=
  ε / (2 * D)

/-- Defining formula for `comparisonAdaNGDDelta`. -/
theorem comparisonAdaNGDDelta_def (D ε : ℝ) :
    comparisonAdaNGDDelta D ε = ε / (2 * D) := by rfl

/-- Positivity of `comparisonAdaNGDDelta D ε` when `0 < D` and `0 < ε`. -/
theorem comparisonAdaNGDDelta_pos {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    0 < comparisonAdaNGDDelta D ε := by
  rw [comparisonAdaNGDDelta_def]
  positivity

/-- Iterates of Algorithm 3 (`Comparison-AdaNGD`): `ApproxAdapt-NGD` driven at each step by
`Comparison-GDE(x_k, ε / (2 D), γ)`. -/
def comparisonAdaNGD {n : ℕ} (hn : 1 ≤ n)
    (O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (L D ε γ : ℝ) (x₁ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n) :=
  approxAdaptNGD x₁ D (fun _ x ↦ comparisonGDE hn O L (comparisonAdaNGDDelta D ε) γ x)

/-- Defining formula for `comparisonAdaNGD`. -/
theorem comparisonAdaNGD_def {n : ℕ} (hn : 1 ≤ n)
    (O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (L D ε γ : ℝ) (x₁ : EuclideanSpace ℝ (Fin n)) :
    comparisonAdaNGD hn O L D ε γ x₁ =
      approxAdaptNGD x₁ D (fun _ x ↦ comparisonGDE hn O L (comparisonAdaNGDDelta D ε) γ x) := by
  rfl

/-- Initial iterate of `comparisonAdaNGD`. -/
@[simp]
theorem comparisonAdaNGD_zero {n : ℕ} (hn : 1 ≤ n)
    (O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (L D ε γ : ℝ) (x₁ : EuclideanSpace ℝ (Fin n)) :
    comparisonAdaNGD hn O L D ε γ x₁ 0 = x₁ := by
  rw [comparisonAdaNGD_def, approxAdaptNGD_zero]

/-- Step recurrence of `comparisonAdaNGD`. -/
@[simp]
theorem comparisonAdaNGD_succ {n : ℕ} (hn : 1 ≤ n)
    (O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (L D ε γ : ℝ) (x₁ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    comparisonAdaNGD hn O L D ε γ x₁ (k + 1) =
      comparisonAdaNGD hn O L D ε γ x₁ k -
        adaptiveStep D k •
          comparisonGDE hn O L (comparisonAdaNGDDelta D ε) γ
            (comparisonAdaNGD hn O L D ε γ x₁ k) := by
  rw [comparisonAdaNGD_def, approxAdaptNGD_succ]

/-- Total comparison-oracle query count of Algorithm 3 (`Comparison-AdaNGD`): `N` iterations times
`comparisonGDEQueries n (ε / (2 D))` queries per iteration. -/
def comparisonAdaNGDQueries (n : ℕ) (D ε : ℝ) : ℕ :=
  comparisonAdaNGDNumIters D ε * comparisonGDEQueries n (comparisonAdaNGDDelta D ε)

/-- Defining formula for `comparisonAdaNGDQueries`. -/
theorem comparisonAdaNGDQueries_def (n : ℕ) (D ε : ℝ) :
    comparisonAdaNGDQueries n D ε =
      comparisonAdaNGDNumIters D ε * comparisonGDEQueries n (comparisonAdaNGDDelta D ε) := by
  rfl

end AlgorithmParameters

section ConvergenceAndComplexity

/-- Repaired Lemma 4.3 (`lemm3`, lines 340–353): for an `L`-smooth function `f` with gradient `g`,
valid comparison oracle `O`, `D > 0`, `ε > 0`, and localized gradient lower bound `γ > 0` holding
at all iterates outside `{v_f ≤ ε}`, if the first `N = ⌈18 D² / ε²⌉` iterates of
`Comparison-AdaNGD` remain within distance `D` of `xStar`, then
`min_{k < N} v_f(x_k, x_*) ≤ ε`. -/
theorem comparisonAdaNGD_min_nesterovV_le {n : ℕ} (hn : 1 ≤ n) {L D ε γ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L) (hO : IsComparisonOracle f O)
    (hD : 0 < D) (hε : 0 < ε) (hγ : 0 < γ) (x₁ xStar : EuclideanSpace ℝ (Fin n))
    (hbound : ∀ k < comparisonAdaNGDNumIters D ε,
      ‖comparisonAdaNGD hn O L D ε γ x₁ k - xStar‖ ≤ D)
    (hgrad : ∀ k < comparisonAdaNGDNumIters D ε,
      ε < nesterovV g (comparisonAdaNGD hn O L D ε γ x₁ k) xStar →
        γ ≤ ‖g (comparisonAdaNGD hn O L D ε γ x₁ k)‖) :
    (Finset.range (comparisonAdaNGDNumIters D ε)).inf'
        (Finset.nonempty_range_iff.2 (comparisonAdaNGDNumIters_pos hD hε).ne')
        (fun k ↦ nesterovV g (comparisonAdaNGD hn O L D ε γ x₁ k) xStar) ≤ ε := by
  set N : ℕ := comparisonAdaNGDNumIters D ε
  have hN : 1 ≤ N := Nat.succ_le_of_lt (comparisonAdaNGDNumIters_pos hD hε)
  have hne : (Finset.range N).Nonempty := Finset.nonempty_range_iff.2 (by omega)
  by_cases hhit : ∃ k ∈ Finset.range N,
      nesterovV g (comparisonAdaNGD hn O L D ε γ x₁ k) xStar ≤ ε
  · obtain ⟨k, hk, hvk⟩ := hhit
    exact (Finset.inf'_le (f := fun j ↦ nesterovV g (comparisonAdaNGD hn O L D ε γ x₁ j) xStar)
      hk).trans hvk
  · push Not at hhit
    set δ : ℝ := comparisonAdaNGDDelta D ε
    have hδ : 0 < δ := comparisonAdaNGDDelta_pos hD hε
    have hunit : ∀ k < N,
        ‖comparisonGDE hn O L δ γ (comparisonAdaNGD hn O L D ε γ x₁ k)‖ = 1 :=
      fun k _ ↦ norm_comparisonGDE_eq_one hn hO L δ γ _
    have happrox : ∀ k < N,
        g (comparisonAdaNGD hn O L D ε γ x₁ k) ≠ 0 →
          ‖comparisonGDE hn O L δ γ (comparisonAdaNGD hn O L D ε γ x₁ k) -
            ‖g (comparisonAdaNGD hn O L D ε γ x₁ k)‖⁻¹ •
              g (comparisonAdaNGD hn O L D ε γ x₁ k)‖ ≤ δ := by
      intro k hk _
      have hvk : ε < nesterovV g (comparisonAdaNGD hn O L D ε γ x₁ k) xStar :=
        hhit k (Finset.mem_range.2 hk)
      exact comparisonGDE_error_le hn hf hL hO hδ hγ (hgrad k hk hvk)
    have hmain :=
      approxAdaptNGD_min_nesterovV_le g x₁ xStar hD hδ.le
        (fun _ x ↦ comparisonGDE hn O L δ γ x) hN hbound hunit happrox
    have hN_ge : 18 * D ^ 2 / ε ^ 2 ≤ (N : ℝ) := le_comparisonAdaNGDNumIters D ε
    have h2N_ge : (6 * D / ε) ^ 2 ≤ 2 * (N : ℝ) := by
      have hsq : (6 * D / ε) ^ 2 = 2 * (18 * D ^ 2 / ε ^ 2) := by ring
      linarith
    have hsqrt_ge : 6 * D / ε ≤ Real.sqrt (2 * (N : ℝ)) := by
      have h1 := Real.sqrt_le_sqrt h2N_ge
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hfirst : 3 * D / Real.sqrt (2 * (N : ℝ)) ≤ ε / 2 := by
      have hpos : 0 < 6 * D / ε := by positivity
      calc 3 * D / Real.sqrt (2 * (N : ℝ))
          ≤ 3 * D / (6 * D / ε) := div_le_div_of_nonneg_left (by positivity) hpos hsqrt_ge
        _ = ε / 2 := by field_simp [hD.ne', hε.ne']; ring
    have hsecond : δ * D = ε / 2 := by
      dsimp [δ]
      rw [comparisonAdaNGDDelta_def]
      field_simp [hD.ne']
    exact hmain.trans (by linarith)

/-- Existential form of repaired Lemma 4.3 (`lemm3`): Algorithm 3 (`Comparison-AdaNGD`) produces an
`ε`-approximate solution within `comparisonAdaNGDNumIters D ε` iterations. -/
theorem exists_comparisonAdaNGD_isApproxSolution {n : ℕ} (hn : 1 ≤ n) {L D ε γ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L) (hO : IsComparisonOracle f O)
    (hD : 0 < D) (hε : 0 < ε) (hγ : 0 < γ) (x₁ xStar : EuclideanSpace ℝ (Fin n))
    (hbound : ∀ k < comparisonAdaNGDNumIters D ε,
      ‖comparisonAdaNGD hn O L D ε γ x₁ k - xStar‖ ≤ D)
    (hgrad : ∀ k < comparisonAdaNGDNumIters D ε,
      ε < nesterovV g (comparisonAdaNGD hn O L D ε γ x₁ k) xStar →
        γ ≤ ‖g (comparisonAdaNGD hn O L D ε γ x₁ k)‖) :
    ∃ k < comparisonAdaNGDNumIters D ε,
      IsApproxSolution g xStar ε (comparisonAdaNGD hn O L D ε γ x₁ k) := by
  set N : ℕ := comparisonAdaNGDNumIters D ε
  have hne : (Finset.range N).Nonempty :=
    Finset.nonempty_range_iff.2 (comparisonAdaNGDNumIters_pos hD hε).ne'
  obtain ⟨k, hk, hkeq⟩ :=
    Finset.exists_mem_eq_inf' hne
      (fun j ↦ nesterovV g (comparisonAdaNGD hn O L D ε γ x₁ j) xStar)
  have hmin :=
    comparisonAdaNGD_min_nesterovV_le hn hf hL hO hD hε hγ x₁ xStar hbound hgrad
  exact ⟨k, Finset.mem_range.1 hk, isApproxSolution_iff.2 (hkeq ▸ hmin)⟩

/-- Total comparison-oracle query complexity bound for Algorithm 3 (`Comparison-AdaNGD`): for
`1 ≤ n`, `0 < D`, `0 < ε`, and `ε / (2 D) ≤ 1`, the total number of comparison oracle calls is at
most `132 * (n * D² / ε²) * (log₂(2 n D / ε) + 1)`, matching the paper's
`O((n D² / ε²) log(n D / ε))` complexity rate (Theorem 4.4, line 380). -/
theorem comparisonAdaNGDQueries_le {n : ℕ} (hn : 1 ≤ n) {D ε : ℝ}
    (hD : 0 < D) (hε : 0 < ε) (hδ1 : comparisonAdaNGDDelta D ε ≤ 1) :
    (comparisonAdaNGDQueries n D ε : ℝ) ≤
      132 * ((n : ℝ) * D ^ 2 / ε ^ 2) * (Real.logb 2 (2 * (n : ℝ) * D / ε) + 1) := by
  set δ : ℝ := comparisonAdaNGDDelta D ε
  have hδ_pos : 0 < δ := comparisonAdaNGDDelta_pos hD hε
  have hε_le : ε ≤ 2 * D := by
    have h := hδ1
    dsimp [δ] at h
    rw [comparisonAdaNGDDelta_def, div_le_one (by positivity)] at h
    exact h
  have hone_le : (1 : ℝ) ≤ 4 * D ^ 2 / ε ^ 2 := by
    rw [one_le_div (by positivity)]
    nlinarith
  have hN_le : (comparisonAdaNGDNumIters D ε : ℝ) ≤ 22 * D ^ 2 / ε ^ 2 := by
    have h1 := comparisonAdaNGDNumIters_le D hε
    have hsum : 18 * D ^ 2 / ε ^ 2 + 4 * D ^ 2 / ε ^ 2 = 22 * D ^ 2 / ε ^ 2 := by ring
    linarith
  have hratio : (n : ℝ) / δ = 2 * (n : ℝ) * D / ε := by
    dsimp [δ]
    rw [comparisonAdaNGDDelta_def]
    field_simp [hD.ne', hε.ne']
  have hGDE_le : (comparisonGDEQueries n δ : ℝ) ≤
      6 * (n : ℝ) * (Real.logb 2 (2 * (n : ℝ) * D / ε) + 1) := by
    simpa [hratio] using comparisonGDEQueries_le hn hδ_pos hδ1
  have hlog_nonneg : 0 ≤ Real.logb 2 (2 * (n : ℝ) * D / ε) := by
    apply Real.logb_nonneg (by norm_num)
    rw [one_le_div hε]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hGDE_rhs_nonneg : 0 ≤ 6 * (n : ℝ) * (Real.logb 2 (2 * (n : ℝ) * D / ε) + 1) := by
    positivity
  rw [comparisonAdaNGDQueries_def, Nat.cast_mul]
  calc (comparisonAdaNGDNumIters D ε : ℝ) * (comparisonGDEQueries n δ : ℝ)
      ≤ (22 * D ^ 2 / ε ^ 2) * (6 * (n : ℝ) * (Real.logb 2 (2 * (n : ℝ) * D / ε) + 1)) :=
        mul_le_mul hN_le hGDE_le (Nat.cast_nonneg _) (by positivity)
    _ = 132 * ((n : ℝ) * D ^ 2 / ε ^ 2) * (Real.logb 2 (2 * (n : ℝ) * D / ε) + 1) := by
        ring

/-- Repaired Theorem 4.4 (`theo:rate_quasi`, lines 358–382) with explicit localized gradient lower
bound `γ > 0`: for an `L`-smooth strictly quasiconvex function `f` with gradient `g` and valid
comparison oracle `O`, Algorithm 3 (`Comparison-AdaNGD`) finds an iterate `k < N` satisfying both
`v_f(x_k, x_*) ≤ ε` and `f(x_k) - f(x_*) ≤ ω(ε)`, using
`O((n D² / ε²) log(n D / ε))` comparison oracle queries. -/
theorem comparisonAdaNGD_rate {n : ℕ} (hn : 1 ≤ n) {L D ε γ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L)
    (hsq : IsStrictlyQuasiconvex f g xStar) (hO : IsComparisonOracle f O)
    (hD : 0 < D) (hε : 0 < ε) (hδ1 : comparisonAdaNGDDelta D ε ≤ 1) (hγ : 0 < γ)
    (x₁ : EuclideanSpace ℝ (Fin n))
    (hbound : ∀ k < comparisonAdaNGDNumIters D ε,
      ‖comparisonAdaNGD hn O L D ε γ x₁ k - xStar‖ ≤ D)
    (hgrad : ∀ k < comparisonAdaNGDNumIters D ε,
      ε < nesterovV g (comparisonAdaNGD hn O L D ε γ x₁ k) xStar →
        γ ≤ ‖g (comparisonAdaNGD hn O L D ε γ x₁ k)‖) :
    (Finset.range (comparisonAdaNGDNumIters D ε)).inf'
        (Finset.nonempty_range_iff.2 (comparisonAdaNGDNumIters_pos hD hε).ne')
        (fun k ↦ nesterovV g (comparisonAdaNGD hn O L D ε γ x₁ k) xStar) ≤ ε ∧
      (∃ k < comparisonAdaNGDNumIters D ε,
        IsApproxSolution g xStar ε (comparisonAdaNGD hn O L D ε γ x₁ k) ∧
          f (comparisonAdaNGD hn O L D ε γ x₁ k) - f xStar ≤ nesterovModulus f xStar ε) ∧
      (comparisonAdaNGDQueries n D ε : ℝ) ≤
        132 * ((n : ℝ) * D ^ 2 / ε ^ 2) * (Real.logb 2 (2 * (n : ℝ) * D / ε) + 1) := by
  have hmin :=
    comparisonAdaNGD_min_nesterovV_le hn hf hL hO hD hε hγ x₁ xStar hbound hgrad
  obtain ⟨k, hk, hsol⟩ :=
    exists_comparisonAdaNGD_isApproxSolution hn hf hL hO hD hε hγ x₁ xStar hbound hgrad
  have hsub := sub_le_nesterovModulus_of_isApproxSolution hf.hasFDerivAt hsq hsol
  have hq := comparisonAdaNGDQueries_le hn hD hε hδ1
  exact ⟨hmin, ⟨k, hk, hsol, hsub⟩, hq⟩

/-- Repaired Theorem 4.4 (`theo:rate_quasi`, lines 358–382) with compactness discharge of `γ > 0`:
if `f` is `L`-smooth and strictly quasiconvex with unique global minimizer `xStar`, then for every
`D > 0` and `ε > 0` with `ε / (2 D) ≤ 1`, there exists a trajectory-independent `γ > 0` such that
`‖g x‖ ≥ γ` on `Metric.closedBall xStar D ∩ {x | ε < v_f(x, x_*)}` and, for every valid comparison
oracle `O` and starting point `x₁` whose first `N = ⌈18 D² / ε²⌉` iterates stay in
`Metric.closedBall xStar D`, Algorithm 3 (`Comparison-AdaNGD`) attains
`min_{k < N} v_f(x_k, x_*) ≤ ε` and `f(x_k) - f(x_*) ≤ ω(ε)` in at most
`132 * (n D² / ε²) * (log₂(2 n D / ε) + 1)` queries. -/
theorem exists_gamma_comparisonAdaNGD_rate {n : ℕ} (hn : 1 ≤ n) {L D ε : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L)
    (hsq : IsStrictlyQuasiconvex f g xStar)
    (huniq : ∀ y : EuclideanSpace ℝ (Fin n), f y ≤ f xStar → y = xStar)
    (hD : 0 < D) (hε : 0 < ε) (hδ1 : comparisonAdaNGDDelta D ε ≤ 1) :
    ∃ γ > 0,
      (∀ x ∈ Metric.closedBall xStar D, ε < nesterovV g x xStar → γ ≤ ‖g x‖) ∧
      ∀ (O : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
        (x₁ : EuclideanSpace ℝ (Fin n)),
        IsComparisonOracle f O →
        (∀ k < comparisonAdaNGDNumIters D ε,
          ‖comparisonAdaNGD hn O L D ε γ x₁ k - xStar‖ ≤ D) →
        (Finset.range (comparisonAdaNGDNumIters D ε)).inf'
            (Finset.nonempty_range_iff.2 (comparisonAdaNGDNumIters_pos hD hε).ne')
            (fun k ↦ nesterovV g (comparisonAdaNGD hn O L D ε γ x₁ k) xStar) ≤ ε ∧
          (∃ k < comparisonAdaNGDNumIters D ε,
            IsApproxSolution g xStar ε (comparisonAdaNGD hn O L D ε γ x₁ k) ∧
              f (comparisonAdaNGD hn O L D ε γ x₁ k) - f xStar ≤ nesterovModulus f xStar ε) ∧
          (comparisonAdaNGDQueries n D ε : ℝ) ≤
            132 * ((n : ℝ) * D ^ 2 / ε ^ 2) * (Real.logb 2 (2 * (n : ℝ) * D / ε) + 1) := by
  obtain ⟨γ, hγ_pos, hγ_bound⟩ :=
    exists_grad_lower_bound_on_closedBall hf hsq huniq D ε hε
  refine ⟨γ, hγ_pos, hγ_bound, fun O x₁ hO hbound ↦ ?_⟩
  have hgrad : ∀ k < comparisonAdaNGDNumIters D ε,
      ε < nesterovV g (comparisonAdaNGD hn O L D ε γ x₁ k) xStar →
        γ ≤ ‖g (comparisonAdaNGD hn O L D ε γ x₁ k)‖ := by
    intro k hk hv
    have hmem : comparisonAdaNGD hn O L D ε γ x₁ k ∈ Metric.closedBall xStar D := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hbound k hk
    exact hγ_bound _ hmem hv
  exact comparisonAdaNGD_rate hn hf hL hsq hO hD hε hδ1 hγ_pos x₁ hbound hgrad

end ConvergenceAndComplexity

end Papers.arxiv_2411_16745
