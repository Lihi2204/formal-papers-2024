module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Nugent, Susana N. Gomes,
   Marie-Therese Wolfram, "Steering opinion dynamics through control of social networks",
   arXiv:2404.09849 (v1), https://arxiv.org/abs/2404.09849. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Papers.arxiv_2404_09849.ModelFormulation

/-!
# Optimal Control and Pontryagin Maximum Principle (`arXiv:2404.09849v1`)

This module formalizes Section 3.3 (*Optimal Control*, `main.tex` lines 476–569) and Appendix B
(*Maximisation Principle*, `main.tex` lines 760–795) of Andrew Nugent, Susana N. Gomes, and
Marie-Therese Wolfram, *"Steering opinion dynamics through control of social networks"*
(`arXiv:2404.09849v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_09849.IsAdmissibleControl`, `Papers.arxiv_2404_09849.runningCost`, and
  `Papers.arxiv_2404_09849.costFunctional`: admissible controls `\mathcal{U}_{\mathrm{ad}}` on
  `[0, T]` and finite-horizon quadratic cost functional `\mathcal{C}(u)`.
- `Papers.arxiv_2404_09849.controlHamiltonian`, `Papers.arxiv_2404_09849.adjointDriftP`,
  `Papers.arxiv_2404_09849.adjointDriftQ`, and
  `Papers.arxiv_2404_09849.SatisfiesPontryaginConditions`: control theory Hamiltonian, adjoint
  equations, exact state/co-state partial derivative identities
  (`hasDerivAt_controlHamiltonian_{p,q,x,w}`), and full Pontryagin optimality system.
- `Papers.arxiv_2404_09849.pointwiseHamiltonian`,
  `Papers.arxiv_2404_09849.cubicCoeffA`, `Papers.arxiv_2404_09849.cubicCoeffB`,
  `Papers.arxiv_2404_09849.cubicExtremum`,
  `Papers.arxiv_2404_09849.not_interior_maximizer_cubicExtremum`, and
  `Papers.arxiv_2404_09849.pointwiseHamiltonian_le_max_endpoints`: Appendix B cubic
  factorization and exclusion of interior critical points.
- `Papers.arxiv_2404_09849.lowerThreshold`, `Papers.arxiv_2404_09849.upperThreshold`,
  `Papers.arxiv_2404_09849.bangBangOptimalControl`,
  `Papers.arxiv_2404_09849.pointwiseHamiltonian_le_bangBangOptimalControl`,
  `Papers.arxiv_2404_09849.controlHamiltonian_le_bangBangOptimalControl`, and
  `Papers.arxiv_2404_09849.exists_satisfiesPontryaginConditions_witness`: bang-bang optimal
  control law, global Hamiltonian maximization over `[-1, 1]^{N × N}`, and a non-degenerate
  `N = 2` Pontryagin optimality witness with `x ≠ x^*` and nontrivial co-state `p ≠ 0`.

## Source correspondence

- `main.tex` lines 478–483: `IsAdmissibleControl`, `runningCost`,
  `costFunctional`.
- `main.tex` lines 484–503:
  `controlHamiltonian`, `controlHamiltonian_eq_inner_form`, `adjointDriftP`, `adjointDriftQ`,
  `hasDerivAt_controlHamiltonian_p`, `hasDerivAt_controlHamiltonian_q`,
  `hasDerivAt_controlHamiltonian_x`, `hasDerivAt_controlHamiltonian_w`,
  `SatisfiesPontryaginConditions`.
- `main.tex` lines 504–527: `lowerThreshold`,
  `upperThreshold`, `bangBangOptimalControl`, `pointwiseHamiltonian_le_bangBangOptimalControl`,
  `controlHamiltonian_le_bangBangOptimalControl`, `exists_satisfiesPontryaginConditions_witness`.
- `main.tex` lines 760–795 (Appendix B): `pointwiseHamiltonian`,
  `controlHamiltonian_eq_add_sum_pointwiseHamiltonian`, `cubicCoeffA`, `cubicCoeffB`,
  `cubicExtremum`, `pointwiseHamiltonian_eq_cubic`, `pointwiseHamiltonian_cubicExtremum`,
  `hasDerivAt_pointwiseHamiltonian_cubic`, `not_interior_maximizer_cubicExtremum`,
  `pointwiseHamiltonian_le_max_endpoints`.

## Formalization Notes

None in this module.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2404_09849

/-! ### 1. Admissible Controls and Finite-Horizon Cost Functional (`main.tex` lines 478–483) -/

/-- A control trajectory `u : ℝ → Fin N → Fin N → ℝ` belongs to the admissible control set
`\mathcal{U}_{\mathrm{ad}}` on `[0, T]` with bound `M > 0` if `u_{ij}(t) ∈ [-M, M]` for all
`t ∈ [0, T]` and `i, j ∈ Λ` (`main.tex` line 478). -/
def IsAdmissibleControl {N : ℕ} (M T : ℝ) (u : ℝ → Fin N → Fin N → ℝ) : Prop :=
  0 < M ∧ 0 < T ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ i j : Fin N, u t i j ∈ Icc (-M) M

@[simp]
theorem isAdmissibleControl_iff {N : ℕ} {M T : ℝ} {u : ℝ → Fin N → Fin N → ℝ} :
    IsAdmissibleControl M T u ↔
      0 < M ∧ 0 < T ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ i j : Fin N, u t i j ∈ Icc (-M) M := by rfl

/-- Instantaneous running cost integrand
`α ∑_{i=1}^N ∑_{j=1}^N u_{ij}^2 + β ∑_{i=1}^N (x_i - x^*)^2`
of `\label{Eqn: cost functional}` (`main.tex` line 480). -/
def runningCost {N : ℕ} (α β x_star : ℝ) (u : Fin N → Fin N → ℝ) (x : Fin N → ℝ) : ℝ :=
  α * (∑ i : Fin N, ∑ j : Fin N, (u i j) ^ 2) + β * (∑ i : Fin N, (x i - x_star) ^ 2)

theorem runningCost_def {N : ℕ} (α β x_star : ℝ) :
    runningCost α β x_star = fun (u : Fin N → Fin N → ℝ) (x : Fin N → ℝ) ↦
      α * (∑ i : Fin N, ∑ j : Fin N, (u i j) ^ 2) +
        β * (∑ i : Fin N, (x i - x_star) ^ 2) := by rfl

@[simp]
theorem runningCost_apply {N : ℕ} (α β x_star : ℝ) (u : Fin N → Fin N → ℝ) (x : Fin N → ℝ) :
    runningCost α β x_star u x =
      α * (∑ i : Fin N, ∑ j : Fin N, (u i j) ^ 2) +
        β * (∑ i : Fin N, (x i - x_star) ^ 2) := by rfl

theorem runningCost_nonneg {N : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (x_star : ℝ)
    (u : Fin N → Fin N → ℝ) (x : Fin N → ℝ) :
    0 ≤ runningCost α β x_star u x := by
  rw [runningCost_apply]
  exact add_nonneg
    (mul_nonneg hα (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _))
    (mul_nonneg hβ (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))

/-- Finite-horizon optimal control cost functional `\mathcal{C}(u)`
(`\label{Eqn: cost functional}`, `main.tex` line 480):
`\mathcal{C}(u) = ∫_0^T (α ∑_{i,j} u_{ij}(s)^2 + β ∑_i (x_i(s) - x^*)^2) ds`. -/
noncomputable def costFunctional {N : ℕ} (α β x_star T : ℝ)
    (u : ℝ → Fin N → Fin N → ℝ) (x : ℝ → Fin N → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..T, runningCost α β x_star (u s) (x s)

theorem costFunctional_def {N : ℕ} (α β x_star T : ℝ) :
    costFunctional α β x_star T = fun (u : ℝ → Fin N → Fin N → ℝ) (x : ℝ → Fin N → ℝ) ↦
      ∫ s in (0 : ℝ)..T, runningCost α β x_star (u s) (x s) := by rfl

@[simp]
theorem costFunctional_apply {N : ℕ} (α β x_star T : ℝ)
    (u : ℝ → Fin N → Fin N → ℝ) (x : ℝ → Fin N → ℝ) :
    costFunctional α β x_star T u x =
      ∫ s in (0 : ℝ)..T, runningCost α β x_star (u s) (x s) := by rfl

theorem costFunctional_nonneg {N : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (x_star : ℝ)
    {T : ℝ} (hT : 0 ≤ T) (u : ℝ → Fin N → Fin N → ℝ) (x : ℝ → Fin N → ℝ) :
    0 ≤ costFunctional α β x_star T u x :=
  intervalIntegral.integral_nonneg hT fun s _ ↦ runningCost_nonneg hα hβ x_star (u s) (x s)

/-! ### 2. Control Theory Hamiltonian and Adjoint Dynamics (`main.tex` lines 484–503) -/

/-- Control theory Hamiltonian `H(x, w, p, q, u)` (`\label{Eqn: Hamiltonian}`, `main.tex`
lines 485–488), written for a symmetric/even interaction function `φ` (`φ(x_j - x_i)`):
`H(x, w, p, q, u) = ∑_{i,j} ((p_i / k_i) w_{ij} φ(x_j - x_i)(x_j - x_i) +`
`q_{ij} s(u_{ij})(ℓ(u_{ij}) - w_{ij}) - α u_{ij}^2) - β ∑_i (x_i - x^*)^2`. -/
noncomputable def controlHamiltonian {N : ℕ} (φ s ℓ : ℝ → ℝ) (α β x_star : ℝ)
    (x : Fin N → ℝ) (w : Fin N → Fin N → ℝ) (p : Fin N → ℝ) (q : Fin N → Fin N → ℝ)
    (u : Fin N → Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N,
    ((p i / inDegree w i) * w i j * φ (x j - x i) * (x j - x i) +
      q i j * s (u i j) * (ℓ (u i j) - w i j) - α * (u i j) ^ 2)) -
    β * ∑ i : Fin N, (x i - x_star) ^ 2

theorem controlHamiltonian_def {N : ℕ} (φ s ℓ : ℝ → ℝ) (α β x_star : ℝ) :
    controlHamiltonian (N := N) φ s ℓ α β x_star = fun x w p q u ↦
      (∑ i : Fin N, ∑ j : Fin N,
        ((p i / inDegree w i) * w i j * φ (x j - x i) * (x j - x i) +
          q i j * s (u i j) * (ℓ (u i j) - w i j) - α * (u i j) ^ 2)) -
        β * ∑ i : Fin N, (x i - x_star) ^ 2 := by rfl

@[simp]
theorem controlHamiltonian_apply {N : ℕ} (φ s ℓ : ℝ → ℝ) (α β x_star : ℝ)
    (x : Fin N → ℝ) (w : Fin N → Fin N → ℝ) (p : Fin N → ℝ) (q : Fin N → Fin N → ℝ)
    (u : Fin N → Fin N → ℝ) :
    controlHamiltonian φ s ℓ α β x_star x w p q u =
      (∑ i : Fin N, ∑ j : Fin N,
        ((p i / inDegree w i) * w i j * φ (x j - x i) * (x j - x i) +
          q i j * s (u i j) * (ℓ (u i j) - w i j) - α * (u i j) ^ 2)) -
        β * ∑ i : Fin N, (x i - x_star) ^ 2 := by rfl

/-- Equivalence between equations `(25)` and `(26)` (`\label{Eqn: Hamiltonian}`, `main.tex`
lines 486–487) when `φ` is even (`∀ r, φ (-r) = φ r`, so `φ(|x_j - x_i|) = φ(x_j - x_i)`). -/
theorem controlHamiltonian_eq_inner_form {N : ℕ} {φ : ℝ → ℝ}
    (hφ_even : ∀ r : ℝ, φ (-r) = φ r) (s ℓ : ℝ → ℝ) (α β x_star : ℝ)
    (x : Fin N → ℝ) (w : Fin N → Fin N → ℝ) (p : Fin N → ℝ) (q : Fin N → Fin N → ℝ)
    (u : Fin N → Fin N → ℝ) :
    controlHamiltonian φ s ℓ α β x_star x w p q u =
      (∑ i : Fin N, opinionDrift φ w x i * p i) +
        (∑ i : Fin N, ∑ j : Fin N, memoryControl s ℓ (u i j) (w i j) * q i j) -
        α * (∑ i : Fin N, ∑ j : Fin N, (u i j) ^ 2) -
        β * (∑ i : Fin N, (x i - x_star) ^ 2) := by
  have hφ_abs (r : ℝ) : φ |r| = φ r := by
    rcases le_total 0 r with hr | hr <;> [rw [abs_of_nonneg hr]; rw [abs_of_nonpos hr, hφ_even]]
  simp only [controlHamiltonian_apply, opinionDrift_apply, memoryControl_apply]
  have h1 : (∑ i : Fin N, ((1 / inDegree w i) *
        ∑ j : Fin N, w i j * φ |x j - x i| * (x j - x i)) * p i) =
      ∑ i : Fin N, ∑ j : Fin N,
        (p i / inDegree w i) * w i j * φ (x j - x i) * (x j - x i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hφ_abs (x j - x i)]; ring
  rw [h1, Finset.mul_sum]
  have h2 : (∑ i : Fin N, ∑ j : Fin N,
      ((p i / inDegree w i) * w i j * φ (x j - x i) * (x j - x i) +
        q i j * s (u i j) * (ℓ (u i j) - w i j) - α * (u i j) ^ 2)) =
    (∑ i : Fin N, ∑ j : Fin N, (p i / inDegree w i) * w i j * φ (x j - x i) * (x j - x i)) +
      (∑ i : Fin N, ∑ j : Fin N, s (u i j) * (ℓ (u i j) - w i j) * q i j) -
      ∑ i : Fin N, α * ∑ j : Fin N, (u i j) ^ 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [h2, Finset.mul_sum]

/-- Right-hand side of the opinion co-state adjoint equation `\label{Eqn: Adjoint p}` (`main.tex`
line 499):
`dp_i / dt = 2 β (x_i - x^*) - ∑_{j=1}^N (φ'(x_j - x_i)(x_j - x_i) + φ(x_j - x_i))`
`((w_{ji} / k_j) p_j - (w_{ij} / k_i) p_i)`. -/
noncomputable def adjointDriftP {N : ℕ} (φ φ' : ℝ → ℝ) (β x_star : ℝ)
    (x : Fin N → ℝ) (w : Fin N → Fin N → ℝ) (p : Fin N → ℝ) (i : Fin N) : ℝ :=
  2 * β * (x i - x_star) -
    ∑ j : Fin N, (φ' (x j - x i) * (x j - x i) + φ (x j - x i)) *
      ((w j i / inDegree w j) * p j - (w i j / inDegree w i) * p i)

theorem adjointDriftP_def {N : ℕ} (φ φ' : ℝ → ℝ) (β x_star : ℝ) :
    adjointDriftP (N := N) φ φ' β x_star = fun x w p i ↦
      2 * β * (x i - x_star) -
        ∑ j : Fin N, (φ' (x j - x i) * (x j - x i) + φ (x j - x i)) *
          ((w j i / inDegree w j) * p j - (w i j / inDegree w i) * p i) := by rfl

@[simp]
theorem adjointDriftP_apply {N : ℕ} (φ φ' : ℝ → ℝ) (β x_star : ℝ)
    (x : Fin N → ℝ) (w : Fin N → Fin N → ℝ) (p : Fin N → ℝ) (i : Fin N) :
    adjointDriftP φ φ' β x_star x w p i =
      2 * β * (x i - x_star) -
        ∑ j : Fin N, (φ' (x j - x i) * (x j - x i) + φ (x j - x i)) *
          ((w j i / inDegree w j) * p j - (w i j / inDegree w i) * p i) := by rfl

/-- Right-hand side of the network weight co-state adjoint equation `\label{Eqn: Adjoint q }`
(`main.tex` line 500):
`dq_{ij} / dt = q_{ij} s(u_{ij}) - (p_i / k_i) φ(x_j - x_i)(x_j - x_i) +`
`(p_i / k_i^2) ∑_{r=1}^N w_{ir} φ(x_r - x_i)(x_r - x_i)`. -/
noncomputable def adjointDriftQ {N : ℕ} (φ s : ℝ → ℝ)
    (x : Fin N → ℝ) (w : Fin N → Fin N → ℝ) (p : Fin N → ℝ) (q : Fin N → Fin N → ℝ)
    (u : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  q i j * s (u i j) -
    (p i / inDegree w i) * φ (x j - x i) * (x j - x i) +
    (p i / (inDegree w i) ^ 2) * ∑ r : Fin N, w i r * φ (x r - x i) * (x r - x i)

theorem adjointDriftQ_def {N : ℕ} (φ s : ℝ → ℝ) :
    adjointDriftQ (N := N) φ s = fun x w p q u i j ↦
      q i j * s (u i j) -
        (p i / inDegree w i) * φ (x j - x i) * (x j - x i) +
        (p i / (inDegree w i) ^ 2) * ∑ r : Fin N, w i r * φ (x r - x i) * (x r - x i) := by rfl

@[simp]
theorem adjointDriftQ_apply {N : ℕ} (φ s : ℝ → ℝ)
    (x : Fin N → ℝ) (w : Fin N → Fin N → ℝ) (p : Fin N → ℝ) (q : Fin N → Fin N → ℝ)
    (u : Fin N → Fin N → ℝ) (i j : Fin N) :
    adjointDriftQ φ s x w p q u i j =
      q i j * s (u i j) -
        (p i / inDegree w i) * φ (x j - x i) * (x j - x i) +
        (p i / (inDegree w i) ^ 2) * ∑ r : Fin N, w i r * φ (x r - x i) * (x r - x i) := by rfl

private lemma hasDerivAt_update_real {N : ℕ} (v : Fin N → ℝ) (i m : Fin N) :
    HasDerivAt (fun z : ℝ ↦ Function.update v i z m) (if m = i then 1 else 0) (v i) := by
  by_cases hm : m = i
  · subst hm
    convert hasDerivAt_id' (v m) using 1
    · ext z; simp [Function.update_self]
    · simp
  · have hfn : (fun z : ℝ ↦ Function.update v i z m) = fun _ ↦ v m := by
      ext z; exact Function.update_of_ne hm z v
    rw [hfn]; convert hasDerivAt_const (v i) (v m) using 1; simp [hm]

private lemma hasDerivAt_ite_pair {N : ℕ} (mat : Fin N → Fin N → ℝ) (i j m n : Fin N) :
    HasDerivAt (fun z : ℝ ↦ if m = i ∧ n = j then z else mat m n)
      (if m = i ∧ n = j then 1 else 0) (mat i j) := by
  by_cases hmn : m = i ∧ n = j
  · convert hasDerivAt_id' (mat i j) using 1 <;> simp [hmn]
  · convert hasDerivAt_const (mat i j) (mat m n) using 1 <;> simp [hmn]

/-- **Pontryagin condition `(i)` for `p_i` (`main.tex` line 491)**:
`∂H / ∂p_i = opinionDrift φ w x i` when `φ` is even (`φ(-r) = φ(r)`). -/
theorem hasDerivAt_controlHamiltonian_p {N : ℕ} {φ : ℝ → ℝ}
    (hφ_even : ∀ r : ℝ, φ (-r) = φ r) (s ℓ : ℝ → ℝ) (α β x_star : ℝ)
    (x : Fin N → ℝ) (w : Fin N → Fin N → ℝ) (p : Fin N → ℝ) (q : Fin N → Fin N → ℝ)
    (u : Fin N → Fin N → ℝ) (i : Fin N) :
    HasDerivAt (fun p_i : ℝ ↦
        controlHamiltonian φ s ℓ α β x_star x w (Function.update p i p_i) q u)
      (opinionDrift φ w x i) (p i) := by
  have hφ_abs (r : ℝ) : φ |r| = φ r := by
    rcases le_total 0 r with hr | hr <;> [rw [abs_of_nonneg hr]; rw [abs_of_nonpos hr, hφ_even]]
  have hd : HasDerivAt (fun p_i : ℝ ↦
      (∑ m : Fin N, ∑ j : Fin N,
        ((Function.update p i p_i m / inDegree w m) * w m j * φ (x j - x m) * (x j - x m) +
          q m j * s (u m j) * (ℓ (u m j) - w m j) - α * (u m j) ^ 2)) -
        β * ∑ m : Fin N, (x m - x_star) ^ 2)
      (∑ m : Fin N, ∑ j : Fin N,
        (((if m = i then (1 : ℝ) else 0) / inDegree w m) * w m j *
          φ (x j - x m) * (x j - x m) + 0 - 0) - 0) (p i) := by
    refine (HasDerivAt.fun_sum fun m _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_).sub
      (hasDerivAt_const _ _)
    exact (((((hasDerivAt_update_real p i m).div_const (inDegree w m)).mul_const
      (w m j)).mul_const (φ (x j - x m))).mul_const (x j - x m)).add
        (hasDerivAt_const _ _) |>.sub (hasDerivAt_const _ _)
  simp only [controlHamiltonian_apply]
  refine hd.congr_deriv ?_
  simp only [add_zero, sub_zero]
  rw [Finset.sum_eq_single i (fun m _ hm ↦ by simp [hm]) (by simp)]
  simp only [↓reduceIte, opinionDrift_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hφ_abs (x j - x i)]; ring

/-- **Pontryagin condition `(i)` for `q_{ij}` (`main.tex` line 491)**:
`∂H / ∂q_{ij} = memoryControl s ℓ (u_{ij}) (w_{ij})`. -/
theorem hasDerivAt_controlHamiltonian_q {N : ℕ} (φ s ℓ : ℝ → ℝ) (α β x_star : ℝ)
    (x : Fin N → ℝ) (w : Fin N → Fin N → ℝ) (p : Fin N → ℝ) (q : Fin N → Fin N → ℝ)
    (u : Fin N → Fin N → ℝ) (i j : Fin N) :
    HasDerivAt (fun q_ij : ℝ ↦
        controlHamiltonian φ s ℓ α β x_star x w p
          (fun m n ↦ if m = i ∧ n = j then q_ij else q m n) u)
      (memoryControl s ℓ (u i j) (w i j)) (q i j) := by
  have hd : HasDerivAt (fun q_ij : ℝ ↦
      (∑ m : Fin N, ∑ n : Fin N,
        ((p m / inDegree w m) * w m n * φ (x n - x m) * (x n - x m) +
          (if m = i ∧ n = j then q_ij else q m n) * s (u m n) * (ℓ (u m n) - w m n) -
          α * (u m n) ^ 2)) -
        β * ∑ m : Fin N, (x m - x_star) ^ 2)
      (∑ m : Fin N, ∑ n : Fin N,
        (0 + (if m = i ∧ n = j then (1 : ℝ) else 0) * s (u m n) * (ℓ (u m n) - w m n) - 0) - 0)
      (q i j) := by
    refine (HasDerivAt.fun_sum fun m _ ↦ HasDerivAt.fun_sum fun n _ ↦ ?_).sub
      (hasDerivAt_const _ _)
    exact ((hasDerivAt_const _ _).add
      (((hasDerivAt_ite_pair q i j m n).mul_const (s (u m n))).mul_const
        (ℓ (u m n) - w m n))).sub (hasDerivAt_const _ _)
  simp only [controlHamiltonian_apply]
  refine hd.congr_deriv ?_
  simp only [zero_add, sub_zero]
  rw [Finset.sum_eq_single i (fun m _ hm ↦ by simp [hm]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  rw [Finset.sum_eq_single j (fun n _ hn ↦ by simp [hn]) (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp [memoryControl_apply]

/-- **Pontryagin condition `(ii)` for `x_i` (`\label{Eqn: Adjoint p}`, `main.tex` lines 492,
499)**: `-∂H / ∂x_i = adjointDriftP φ φ' β x_star x w p i` whenever `φ` is differentiable with
derivative `φ'`, `φ` is even (`φ(-r) = φ(r)`), and `φ'` is odd (`φ'(-r) = -φ'(r)`). -/
theorem hasDerivAt_controlHamiltonian_x {N : ℕ} {φ φ' : ℝ → ℝ}
    (hφ_deriv : ∀ r : ℝ, HasDerivAt φ (φ' r) r)
    (hφ_even : ∀ r : ℝ, φ (-r) = φ r) (hφ'_odd : ∀ r : ℝ, φ' (-r) = -φ' r)
    (s ℓ : ℝ → ℝ) (α β x_star : ℝ)
    (x : Fin N → ℝ) (w : Fin N → Fin N → ℝ) (p : Fin N → ℝ) (q : Fin N → Fin N → ℝ)
    (u : Fin N → Fin N → ℝ) (i : Fin N) :
    HasDerivAt (fun x_i : ℝ ↦
        controlHamiltonian φ s ℓ α β x_star (Function.update x i x_i) w p q u)
      (-adjointDriftP φ φ' β x_star x w p i) (x i) := by
  let ψ : ℝ → ℝ := fun r ↦ φ' r * r + φ r
  have hΦ_deriv (r : ℝ) : HasDerivAt (fun z ↦ φ z * z) (ψ r) r :=
    ((hφ_deriv r).mul (hasDerivAt_id r)).congr_deriv (by dsimp [ψ]; ring)
  have hψ_even (r : ℝ) : ψ (-r) = ψ r := by dsimp [ψ]; rw [hφ'_odd r, hφ_even r]; ring
  have hd : HasDerivAt (fun x_i : ℝ ↦
      (∑ m : Fin N, ∑ j : Fin N,
        ((p m / inDegree w m) * w m j *
          (φ (Function.update x i x_i j - Function.update x i x_i m) *
            (Function.update x i x_i j - Function.update x i x_i m)) +
          q m j * s (u m j) * (ℓ (u m j) - w m j) - α * (u m j) ^ 2)) -
        β * ∑ m : Fin N, (Function.update x i x_i m - x_star) ^ 2)
      ((∑ m : Fin N, ∑ j : Fin N,
        ((p m / inDegree w m) * w m j *
          (ψ (x j - x m) *
            ((if j = i then (1 : ℝ) else 0) - (if m = i then 1 else 0))) + 0 - 0)) -
        β * ∑ m : Fin N, 2 * (x m - x_star) ^ 1 * (if m = i then 1 else 0)) (x i) := by
    refine (HasDerivAt.fun_sum fun m _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_).sub
      ((HasDerivAt.fun_sum fun m _ ↦ ?_).const_mul β)
    · have hdiff : HasDerivAt
          (fun x_i : ℝ ↦ Function.update x i x_i j - Function.update x i x_i m)
          ((if j = i then (1 : ℝ) else 0) - (if m = i then 1 else 0)) (x i) :=
        (hasDerivAt_update_real x i j).sub (hasDerivAt_update_real x i m)
      have hcomp : HasDerivAt
          (fun x_i : ℝ ↦ φ (Function.update x i x_i j - Function.update x i x_i m) *
            (Function.update x i x_i j - Function.update x i x_i m))
          (ψ (x j - x m) *
            ((if j = i then (1 : ℝ) else 0) - (if m = i then 1 else 0))) (x i) :=
        (((hΦ_deriv _).comp (x i) hdiff).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp [Function.update_eq_self])
      exact ((hcomp.const_mul ((p m / inDegree w m) * w m j)).add
        (hasDerivAt_const _ _)).sub (hasDerivAt_const _ _)
    · have hsub := (hasDerivAt_update_real x i m).sub_const x_star
      refine ((hsub.mul hsub).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
        simp [sq])).congr_deriv ?_
      simp only [Function.update_eq_self, pow_one]; ring
  have hcongr : (fun x_i : ℝ ↦
      controlHamiltonian φ s ℓ α β x_star (Function.update x i x_i) w p q u) =
    (fun x_i : ℝ ↦
      (∑ m : Fin N, ∑ j : Fin N,
        ((p m / inDegree w m) * w m j *
          (φ (Function.update x i x_i j - Function.update x i x_i m) *
            (Function.update x i x_i j - Function.update x i x_i m)) +
          q m j * s (u m j) * (ℓ (u m j) - w m j) - α * (u m j) ^ 2)) -
        β * ∑ m : Fin N, (Function.update x i x_i m - x_star) ^ 2) := by
    ext x_i; simp only [controlHamiltonian_apply, mul_assoc]
  rw [hcongr]
  refine hd.congr_deriv ?_
  simp only [add_zero, sub_zero, pow_one]
  have hβ_sum : (∑ m : Fin N, 2 * (x m - x_star) * (if m = i then (1 : ℝ) else 0)) =
      2 * (x i - x_star) := by
    rw [Finset.sum_eq_single i (fun m _ hm ↦ by simp [hm]) (by simp)]; simp
  rw [hβ_sum]
  have hdouble :
      (∑ m : Fin N, ∑ j : Fin N,
        (p m / inDegree w m) * w m j *
          (ψ (x j - x m) * ((if j = i then (1 : ℝ) else 0) - (if m = i then 1 else 0)))) =
      (∑ m : Fin N, (p m / inDegree w m) * w m i * ψ (x i - x m)) -
        ∑ j : Fin N, (p i / inDegree w i) * w i j * ψ (x j - x i) := by
    have hsplit (m j : Fin N) :
        (p m / inDegree w m) * w m j *
          (ψ (x j - x m) * ((if j = i then (1 : ℝ) else 0) - (if m = i then 1 else 0))) =
        (p m / inDegree w m) * w m j * ψ (x j - x m) * (if j = i then 1 else 0) -
          (p m / inDegree w m) * w m j * ψ (x j - x m) * (if m = i then 1 else 0) := by ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]; simp
    · rw [Finset.sum_eq_single i (fun m _ hm ↦ by simp [hm]) (by simp)]; simp
  rw [hdouble, ← Finset.sum_sub_distrib]
  have hsum_eq :
      (∑ j : Fin N, ((p j / inDegree w j) * w j i * ψ (x i - x j) -
        (p i / inDegree w i) * w i j * ψ (x j - x i))) =
      ∑ j : Fin N, (φ' (x j - x i) * (x j - x i) + φ (x j - x i)) *
        ((w j i / inDegree w j) * p j - (w i j / inDegree w i) * p i) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hev : ψ (x i - x j) = ψ (x j - x i) := by
      rw [show x i - x j = -(x j - x i) by ring, hψ_even]
    rw [hev]; dsimp [ψ]; ring
  rw [hsum_eq, adjointDriftP_apply]; ring

/-- **Pontryagin condition `(ii)` for `w_{ij}` (`\label{Eqn: Adjoint q }`, `main.tex`
lines 492, 500)**:
`-∂H / ∂w_{ij} = adjointDriftQ φ s x w p q u i j` whenever `inDegree w i ≠ 0`. -/
theorem hasDerivAt_controlHamiltonian_w {N : ℕ} (φ s ℓ : ℝ → ℝ) (α β x_star : ℝ)
    (x : Fin N → ℝ) {w : Fin N → Fin N → ℝ} {i j : Fin N} (hw : inDegree w i ≠ 0)
    (p : Fin N → ℝ) (q : Fin N → Fin N → ℝ) (u : Fin N → Fin N → ℝ) :
    HasDerivAt (fun w_ij : ℝ ↦
        controlHamiltonian φ s ℓ α β x_star x
          (fun m n ↦ if m = i ∧ n = j then w_ij else w m n) p q u)
      (-adjointDriftQ φ s x w p q u i j) (w i j) := by
  let W : ℝ → Fin N → Fin N → ℝ := fun w_ij m n ↦ if m = i ∧ n = j then w_ij else w m n
  have hW_self : W (w i j) = w := by
    ext m n; dsimp [W]; split_ifs with h <;> [rw [h.1, h.2]; rfl]
  have hdeg (m : Fin N) : HasDerivAt (fun w_ij : ℝ ↦ inDegree (W w_ij) m)
      (if m = i then 1 else 0) (w i j) := by
    have hd := HasDerivAt.fun_sum fun n (_ : n ∈ Finset.univ) ↦ hasDerivAt_ite_pair w i j m n
    simp_rw [inDegree_apply]
    refine hd.congr_deriv ?_
    by_cases hm : m = i
    · subst hm; rw [Finset.sum_eq_single j (fun n _ hn ↦ by simp [hn]) (by simp)]; simp
    · simp [hm]
  have hd : HasDerivAt (fun w_ij : ℝ ↦
      (∑ m : Fin N, ∑ n : Fin N,
        ((p m / inDegree (W w_ij) m) * W w_ij m n * φ (x n - x m) * (x n - x m) +
          q m n * s (u m n) * (ℓ (u m n) - W w_ij m n) - α * (u m n) ^ 2)) -
        β * ∑ m : Fin N, (x m - x_star) ^ 2)
      ((∑ m : Fin N, ∑ n : Fin N,
        ((((0 * inDegree w m - p m * (if m = i then 1 else 0)) / (inDegree w m) ^ 2) * w m n +
            (p m / inDegree w m) * (if m = i ∧ n = j then 1 else 0)) *
          φ (x n - x m) * (x n - x m) +
          q m n * s (u m n) * (0 - (if m = i ∧ n = j then 1 else 0)) - 0)) - 0) (w i j) := by
    refine (HasDerivAt.fun_sum fun m _ ↦ HasDerivAt.fun_sum fun n _ ↦ ?_).sub
      (hasDerivAt_const _ _)
    have hquot : HasDerivAt (fun w_ij : ℝ ↦ p m / inDegree (W w_ij) m)
        ((0 * inDegree w m - p m * (if m = i then 1 else 0)) / (inDegree w m) ^ 2) (w i j) := by
      by_cases hm : m = i
      · subst hm
        convert (hasDerivAt_const (w m j) (p m)).fun_div (hdeg m)
          (by simpa [hW_self] using hw) using 1
        simp [hW_self]
      · have hconst : (fun w_ij : ℝ ↦ p m / inDegree (W w_ij) m) =
            fun _ ↦ p m / inDegree w m := by ext w_ij; simp [inDegree_apply, W, hm]
        rw [hconst]; simpa [hm] using hasDerivAt_const (w i j) (p m / inDegree w m)
    have hprod : HasDerivAt (fun w_ij : ℝ ↦ (p m / inDegree (W w_ij) m) * W w_ij m n)
        (((0 * inDegree w m - p m * (if m = i then 1 else 0)) / (inDegree w m) ^ 2) * w m n +
          (p m / inDegree w m) * (if m = i ∧ n = j then 1 else 0)) (w i j) := by
      refine (hquot.fun_mul (hasDerivAt_ite_pair w i j m n)).congr_deriv ?_
      have hite : (if m = i ∧ n = j then w i j else w m n) = w m n := by
        split_ifs with h <;> [rw [h.1, h.2]; rfl]
      rw [hW_self, hite]
    have hq_term : HasDerivAt
        (fun w_ij : ℝ ↦ q m n * s (u m n) * (ℓ (u m n) - W w_ij m n))
        (q m n * s (u m n) * (0 - (if m = i ∧ n = j then 1 else 0))) (w i j) :=
      ((hasDerivAt_const (w i j) (ℓ (u m n))).sub
        (hasDerivAt_ite_pair w i j m n)).const_mul (q m n * s (u m n))
    exact (((hprod.mul_const (φ (x n - x m))).mul_const (x n - x m)).add hq_term).sub
      (hasDerivAt_const _ _)
  simp only [controlHamiltonian_apply]
  refine hd.congr_deriv ?_
  simp only [zero_mul, zero_sub, sub_zero]
  rw [Finset.sum_eq_single i (fun m _ hm ↦ by simp [hm]) (by simp)]
  simp only [↓reduceIte, true_and, mul_one]
  have hsplit :
      (∑ n : Fin N,
        (((-p i / (inDegree w i) ^ 2) * w i n +
            (p i / inDegree w i) * (if n = j then (1 : ℝ) else 0)) *
          φ (x n - x i) * (x n - x i) +
          q i n * s (u i n) * -(if n = j then (1 : ℝ) else 0))) =
      (-p i / (inDegree w i) ^ 2) * (∑ n : Fin N, w i n * φ (x n - x i) * (x n - x i)) +
        (∑ n : Fin N, (p i / inDegree w i) * (if n = j then (1 : ℝ) else 0) *
          φ (x n - x i) * (x n - x i)) +
        ∑ n : Fin N, q i n * s (u i n) * -(if n = j then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; ring
  rw [hsplit]
  have hs1 : (∑ n : Fin N, (p i / inDegree w i) * (if n = j then (1 : ℝ) else 0) *
      φ (x n - x i) * (x n - x i)) =
      (p i / inDegree w i) * φ (x j - x i) * (x j - x i) := by
    rw [Finset.sum_eq_single j (fun n _ hn ↦ by simp [hn]) (by simp)]; simp
  have hs2 : (∑ n : Fin N, q i n * s (u i n) * -(if n = j then (1 : ℝ) else 0)) =
      -(q i j * s (u i j)) := by
    rw [Finset.sum_eq_single j (fun n _ hn ↦ by simp [hn]) (by simp)]; simp
  rw [hs1, hs2, adjointDriftQ_apply]; ring

/-- **Pontryagin Maximum Principle optimality system (`main.tex` conditions `(i)`–`(iv)`,
lines 490–495)** on `[0, T]`:
(i) `(x, w)` solves the controlled opinion-network dynamics `\label{eqn: ODE system}` with memory
    control `memoryControl s ℓ`,
(ii) `(p, q)` solves the adjoint dynamics `\label{Eqn: Adjoint p}` and `\label{Eqn: Adjoint q }`
     on `[0, T]`,
(iii) terminal conditions `p(T) = 0` and `q(T) = 0`, and
(iv) maximization principle `H(x(t), w(t), p(t), q(t), u(t)) = \max_{v ∈ [-M, M]^{N × N}}`
     `H(x(t), w(t), p(t), q(t), v)` for all `t ∈ [0, T]`. -/
structure SatisfiesPontryaginConditions {N : ℕ} (φ φ' s ℓ : ℝ → ℝ) (α β x_star M T : ℝ)
    (u : ℝ → Fin N → Fin N → ℝ) (x : ℝ → Fin N → ℝ) (w : ℝ → Fin N → Fin N → ℝ)
    (p : ℝ → Fin N → ℝ) (q : ℝ → Fin N → Fin N → ℝ) : Prop where
  admissible_u : IsAdmissibleControl M T u
  state_sol : IsControlledODESolution φ (memoryControl s ℓ) u x w
  deriv_p : ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin N,
    HasDerivWithinAt (fun r ↦ p r i) (adjointDriftP φ φ' β x_star (x t) (w t) (p t) i) (Icc 0 T) t
  deriv_q : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j : Fin N,
    HasDerivWithinAt (fun r ↦ q r i j)
      (adjointDriftQ φ s (x t) (w t) (p t) (q t) (u t) i j) (Icc 0 T) t
  terminal_p : p T = 0
  terminal_q : q T = 0
  max_H : ∀ t ∈ Icc (0 : ℝ) T, ∀ v : Fin N → Fin N → ℝ,
    (∀ i j : Fin N, v i j ∈ Icc (-M) M) →
    controlHamiltonian φ s ℓ α β x_star (x t) (w t) (p t) (q t) v ≤
      controlHamiltonian φ s ℓ α β x_star (x t) (w t) (p t) (q t) (u t)

/-! ### 3. Appendix B: Cubic Factorization and Interior Extremum Exclusion (L504–528, L760–795) -/

/-- Pointwise edge-control contribution to the Hamiltonian under `s(v) = \mathcal{S} v^2` and
`ℓ(v) = (v + 1) / 2` (`main.tex` equation `(B2)`, line 769):
`h(v; q, w) = q \mathcal{S} v^2 ((v + 1) / 2 - w) - α v^2`. -/
noncomputable def pointwiseHamiltonian (S α q w v : ℝ) : ℝ :=
  q * S * v ^ 2 * ((v + 1) / 2 - w) - α * v ^ 2

theorem pointwiseHamiltonian_def (S α q w : ℝ) :
    pointwiseHamiltonian S α q w = fun v ↦ q * S * v ^ 2 * ((v + 1) / 2 - w) - α * v ^ 2 := by rfl

@[simp]
theorem pointwiseHamiltonian_apply (S α q w v : ℝ) :
    pointwiseHamiltonian S α q w v = q * S * v ^ 2 * ((v + 1) / 2 - w) - α * v ^ 2 := by rfl

theorem pointwiseHamiltonian_zero (S α q w : ℝ) :
    pointwiseHamiltonian S α q w 0 = 0 := by simp [pointwiseHamiltonian_apply]

theorem pointwiseHamiltonian_one (S α q w : ℝ) :
    pointwiseHamiltonian S α q w 1 = q * S * (1 - w) - α := by
  rw [pointwiseHamiltonian_apply]; ring

theorem pointwiseHamiltonian_neg_one (S α q w : ℝ) :
    pointwiseHamiltonian S α q w (-1) = -q * S * w - α := by
  rw [pointwiseHamiltonian_apply]; ring

/-- Under `s = quadRate S` and `ℓ = linearTarget`, the full Hamiltonian separates into its
uncontrolled baseline `H(x, w, p, q, 0)` plus the sum of independent edge objectives
`∑_{i, j} h(u_{ij}; q_{ij}, w_{ij})` (`main.tex` lines 763–774). -/
theorem controlHamiltonian_eq_add_sum_pointwiseHamiltonian {N : ℕ} (φ : ℝ → ℝ)
    (S α β x_star : ℝ) (x : Fin N → ℝ) (w : Fin N → Fin N → ℝ) (p : Fin N → ℝ)
    (q : Fin N → Fin N → ℝ) (u : Fin N → Fin N → ℝ) :
    controlHamiltonian φ (quadRate S) linearTarget α β x_star x w p q u =
      controlHamiltonian φ (quadRate S) linearTarget α β x_star x w p q 0 +
        ∑ i : Fin N, ∑ j : Fin N, pointwiseHamiltonian S α (q i j) (w i j) (u i j) := by
  simp only [controlHamiltonian_apply, quadRate_apply, linearTarget_apply,
    pointwiseHamiltonian_apply, Pi.zero_apply]
  have h1 : (∑ i : Fin N, ∑ j : Fin N,
      ((p i / inDegree w i) * w i j * φ (x j - x i) * (x j - x i) +
        q i j * (S * (u i j) ^ 2) * ((u i j + 1) / 2 - w i j) - α * (u i j) ^ 2)) =
    (∑ i : Fin N, ∑ j : Fin N,
      ((p i / inDegree w i) * w i j * φ (x j - x i) * (x j - x i) +
        q i j * (S * 0 ^ 2) * ((0 + 1) / 2 - w i j) - α * 0 ^ 2)) +
      ∑ i : Fin N, ∑ j : Fin N,
        (q i j * S * (u i j) ^ 2 * ((u i j + 1) / 2 - w i j) - α * (u i j) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  linarith

/-- Cubic leading coefficient `a = \mathcal{S} q / 2` in Appendix B (`main.tex` line 780). -/
noncomputable def cubicCoeffA (S q : ℝ) : ℝ := S * q / 2

theorem cubicCoeffA_def (S : ℝ) : cubicCoeffA S = fun q ↦ S * q / 2 := by rfl

@[simp]
theorem cubicCoeffA_apply (S q : ℝ) : cubicCoeffA S q = S * q / 2 := by rfl

/-- Cubic root shift `b = 1 - 2w - 2α / (\mathcal{S} q)` in Appendix B (`main.tex` line 780). -/
noncomputable def cubicCoeffB (S α q w : ℝ) : ℝ := 1 - 2 * w - 2 * α / (S * q)

theorem cubicCoeffB_def (S α q : ℝ) :
    cubicCoeffB S α q = fun w ↦ 1 - 2 * w - 2 * α / (S * q) := by rfl

@[simp]
theorem cubicCoeffB_apply (S α q w : ℝ) :
    cubicCoeffB S α q w = 1 - 2 * w - 2 * α / (S * q) := by rfl

/-- Nonzero critical point `v^* = -2b / 3` of `h(v) = a v^2 (v + b)` in Appendix B
(`main.tex` line 780). -/
noncomputable def cubicExtremum (S α q w : ℝ) : ℝ := -(2 * cubicCoeffB S α q w) / 3

theorem cubicExtremum_def (S α q : ℝ) :
    cubicExtremum S α q = fun w ↦ -(2 * cubicCoeffB S α q w) / 3 := by rfl

@[simp]
theorem cubicExtremum_apply (S α q w : ℝ) :
    cubicExtremum S α q w = -(2 * cubicCoeffB S α q w) / 3 := by rfl

/-- **Appendix B cubic factorization (`main.tex` lines 776–780)**:
When `\mathcal{S} q ≠ 0`, `h(v; q, w) = a v^2 (v + b)` with `a = \mathcal{S} q / 2` and
`b = 1 - 2w - 2α / (\mathcal{S} q)`. -/
theorem pointwiseHamiltonian_eq_cubic {S α q w : ℝ} (hSq : S * q ≠ 0) (v : ℝ) :
    pointwiseHamiltonian S α q w v =
      cubicCoeffA S q * v ^ 2 * (v + cubicCoeffB S α q w) := by
  rw [pointwiseHamiltonian_apply, cubicCoeffA_apply, cubicCoeffB_apply]
  have hterm : (S * q / 2) * v ^ 2 * (2 * α / (S * q)) = α * v ^ 2 := by
    calc (S * q / 2) * v ^ 2 * (2 * α / (S * q))
      _ = ((S * q) * (2 * α / (S * q)) / 2) * v ^ 2 := by ring
      _ = ((2 * α) / 2) * v ^ 2 := by rw [mul_div_cancel₀ (2 * α) hSq]
      _ = α * v ^ 2 := by ring
  calc q * S * v ^ 2 * ((v + 1) / 2 - w) - α * v ^ 2
    _ = (S * q / 2) * v ^ 2 * (v + 1 - 2 * w) - (S * q / 2) * v ^ 2 * (2 * α / (S * q)) := by
        rw [hterm]; ring
    _ = (S * q / 2) * v ^ 2 * (v + (1 - 2 * w - 2 * α / (S * q))) := by ring

/-- Value of `h` at the nonzero critical point `v^* = -2b/3`: `h(v^*) = 4 a b^3 / 27`
(`main.tex` line 780). -/
theorem pointwiseHamiltonian_cubicExtremum {S α q w : ℝ} (hSq : S * q ≠ 0) :
    pointwiseHamiltonian S α q w (cubicExtremum S α q w) =
      4 * cubicCoeffA S q * (cubicCoeffB S α q w) ^ 3 / 27 := by
  rw [pointwiseHamiltonian_eq_cubic hSq, cubicExtremum_apply]; ring

/-- Derivative of `h(v) = a v^2 (v + b)` vanishes at `v = 0` and `v = v^* = -2b / 3`
(`main.tex` line 780). -/
theorem hasDerivAt_pointwiseHamiltonian_cubic {S α q w : ℝ} (hSq : S * q ≠ 0) (v : ℝ) :
    HasDerivAt (pointwiseHamiltonian S α q w)
      (3 * cubicCoeffA S q * v * (v - cubicExtremum S α q w)) v := by
  have hfun : pointwiseHamiltonian S α q w =
      fun z ↦ cubicCoeffA S q * z ^ 3 + cubicCoeffA S q * cubicCoeffB S α q w * z ^ 2 := by
    ext z; rw [pointwiseHamiltonian_eq_cubic hSq z]; ring
  rw [hfun]
  have hd := (((hasDerivAt_id v).pow 3).const_mul (cubicCoeffA S q)).add
    (((hasDerivAt_id v).pow 2).const_mul (cubicCoeffA S q * cubicCoeffB S α q w))
  refine hd.congr_deriv ?_
  rw [cubicExtremum_apply]; simp only [id_eq]; ring

/-- **Appendix B proof by contradiction (`main.tex` lines 781–794)**:
For `w ∈ [0, 1]`, `α > 0`, `\mathcal{S} > 0`, and `q ≠ 0`, the inequalities
`h(v^*) ≥ h(0) = 0`, `h(v^*) ≥ h(1)`, and `h(v^*) ≥ h(-1)` can never hold simultaneously with a
strict maximum at `v^*` outside `{-1, 0, 1}`; specifically, `h(v^*) ≤ \max(h(-1), h(0), h(1))`
always holds, and `h(v^*) < \max(h(-1), h(1))` whenever `v^* ∉ {-1, 1}`. -/
theorem not_interior_maximizer_cubicExtremum {S α q w : ℝ}
    (hS : 0 < S) (hα : 0 < α) (hw : w ∈ Icc (0 : ℝ) 1) (hq : q ≠ 0) :
    (0 < q → cubicCoeffB S α q w < 3 ∧
      pointwiseHamiltonian S α q w (cubicExtremum S α q w) ≤
        pointwiseHamiltonian S α q w 1) ∧
    (q < 0 → -1 < cubicCoeffB S α q w ∧
      pointwiseHamiltonian S α q w (cubicExtremum S α q w) ≤
        pointwiseHamiltonian S α q w (-1)) := by
  have hSq : S * q ≠ 0 := mul_ne_zero hS.ne' hq
  set a := cubicCoeffA S q
  set b := cubicCoeffB S α q w
  have hdiff_one :
      pointwiseHamiltonian S α q w 1 -
        pointwiseHamiltonian S α q w (cubicExtremum S α q w) =
      (a / 27) * (3 - b) * (2 * b + 3) ^ 2 := by
    rw [pointwiseHamiltonian_eq_cubic hSq 1, pointwiseHamiltonian_cubicExtremum hSq]
    dsimp [a, b]; ring
  have hdiff_neg_one :
      pointwiseHamiltonian S α q w (-1) -
        pointwiseHamiltonian S α q w (cubicExtremum S α q w) =
      (-a / 27) * (b + 3) * (2 * b - 3) ^ 2 := by
    rw [pointwiseHamiltonian_eq_cubic hSq (-1), pointwiseHamiltonian_cubicExtremum hSq]
    dsimp [a, b]; ring
  refine ⟨fun hq_pos ↦ ?_, fun hq_neg ↦ ?_⟩
  · have ha_pos : 0 < a := by simp only [a, cubicCoeffA_apply]; positivity
    have hfrac_pos : 0 < 2 * α / (S * q) := by positivity
    have hb_lt : b < 3 := by simp only [b, cubicCoeffB_apply]; linarith [hw.1]
    have : 0 ≤ (a / 27) * (3 - b) * (2 * b + 3) ^ 2 := by positivity
    exact ⟨hb_lt, by linarith⟩
  · have ha_neg : a < 0 := by
      simp only [a, cubicCoeffA_apply]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hS hq_neg) zero_lt_two
    have hfrac_neg : 2 * α / (S * q) < 0 :=
      div_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg hS hq_neg)
    have hb_gt : -1 < b := by simp only [b, cubicCoeffB_apply]; linarith [hw.2]
    have : 0 ≤ (-a / 27) * (b + 3) * (2 * b - 3) ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    exact ⟨hb_gt, by linarith⟩

/-- **Appendix B conclusion (`main.tex` line 794)**:
For any `w ∈ [0, 1]`, `α ≥ 0`, `\mathcal{S} ≥ 0`, `q ∈ ℝ`, and `v ∈ [-1, 1]`, the value
`h(v; q, w)` never exceeds the maximum of `h` over the three discrete values `{-1, 0, 1}`. -/
theorem pointwiseHamiltonian_le_max_endpoints {S α q w v : ℝ}
    (hS : 0 ≤ S) (hv : v ∈ Icc (-1 : ℝ) 1) :
    pointwiseHamiltonian S α q w v ≤
      max (pointwiseHamiltonian S α q w (-1))
        (max (pointwiseHamiltonian S α q w 0) (pointwiseHamiltonian S α q w 1)) := by
  have hv_sq : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
  have hv_sq_nn : 0 ≤ v ^ 2 := sq_nonneg v
  set L : ℝ → ℝ := fun z ↦ q * S * ((z + 1) / 2 - w) - α
  have hfact (z : ℝ) : pointwiseHamiltonian S α q w z = z ^ 2 * L z := by
    rw [pointwiseHamiltonian_apply]; dsimp [L]; ring
  rcases le_total 0 q with hq | hq
  · have hL_le : L v ≤ L 1 := by
      dsimp [L]; have : 0 ≤ q * S := mul_nonneg hq hS; nlinarith [hv.2]
    rcases le_total (L 1) 0 with hL1 | hL1
    · have hle0 : pointwiseHamiltonian S α q w v ≤ pointwiseHamiltonian S α q w 0 := by
        rw [hfact v, pointwiseHamiltonian_zero]
        exact mul_nonpos_of_nonneg_of_nonpos hv_sq_nn (hL_le.trans hL1)
      exact hle0.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hle1 : pointwiseHamiltonian S α q w v ≤ pointwiseHamiltonian S α q w 1 := by
        rw [hfact v, hfact 1, one_pow, one_mul]
        exact (mul_le_mul_of_nonneg_left hL_le hv_sq_nn).trans
          ((mul_le_mul_of_nonneg_right hv_sq hL1).trans_eq (one_mul _))
      exact hle1.trans ((le_max_right _ _).trans (le_max_right _ _))
  · have hL_le : L v ≤ L (-1) := by
      dsimp [L]; have : q * S ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hq hS; nlinarith [hv.1]
    rcases le_total (L (-1)) 0 with hLm1 | hLm1
    · have hle0 : pointwiseHamiltonian S α q w v ≤ pointwiseHamiltonian S α q w 0 := by
        rw [hfact v, pointwiseHamiltonian_zero]
        exact mul_nonpos_of_nonneg_of_nonpos hv_sq_nn (hL_le.trans hLm1)
      exact hle0.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hlem1 : pointwiseHamiltonian S α q w v ≤ pointwiseHamiltonian S α q w (-1) := by
        rw [hfact v, hfact (-1), neg_one_sq, one_mul]
        exact (mul_le_mul_of_nonneg_left hL_le hv_sq_nn).trans
          ((mul_le_mul_of_nonneg_right hv_sq hLm1).trans_eq (one_mul _))
      exact hlem1.trans (le_max_left _ _)

/-! ### 4. Switching Thresholds `b_l, b_u` and Bang-Bang Optimal Control (`main.tex` L505–527) -/

/-- Lower co-state switching threshold `b_l(w) = -α / (\mathcal{S} w)` for `w > 0` (`main.tex`
lines 506–510). At `w = 0`, Lean's `/ 0 = 0` totalization is guarded in `bangBangOptimalControl`
by the explicit `0 < w` check representing `b_l(0) = -∞`. -/
noncomputable def lowerThreshold (S α w : ℝ) : ℝ := -α / (S * w)

theorem lowerThreshold_def (S α : ℝ) : lowerThreshold S α = fun w ↦ -α / (S * w) := by rfl

@[simp]
theorem lowerThreshold_apply (S α w : ℝ) : lowerThreshold S α w = -α / (S * w) := by rfl

/-- Upper co-state switching threshold `b_u(w) = α / (\mathcal{S} (1 - w))` for `w < 1`
(`main.tex` lines 512–516). At `w = 1`, Lean's `/ 0 = 0` totalization is guarded in
`bangBangOptimalControl` by the explicit `w < 1` check representing `b_u(1) = +∞`. -/
noncomputable def upperThreshold (S α w : ℝ) : ℝ := α / (S * (1 - w))

theorem upperThreshold_def (S α : ℝ) :
    upperThreshold S α = fun w ↦ α / (S * (1 - w)) := by rfl

@[simp]
theorem upperThreshold_apply (S α w : ℝ) :
    upperThreshold S α w = α / (S * (1 - w)) := by rfl

/-- Bang-bang optimal control formula `\tilde{u}_{ij}` (`\label{Eqn: bang bang optimal controls}`,
`main.tex` lines 520–526): `-M` if `w > 0` and `q < b_l(w)` (with `b_l(0) = -∞`), `+M` if
`w < 1` and `q > b_u(w)` (with `b_u(1) = +∞`), and `0` if `b_l(w) ≤ q ≤ b_u(w)`. -/
noncomputable def bangBangOptimalControl (M S α q w : ℝ) : ℝ :=
  if 0 < w ∧ q < lowerThreshold S α w then -M
  else if w < 1 ∧ upperThreshold S α w < q then M
  else 0

theorem bangBangOptimalControl_def (M S α q : ℝ) :
    bangBangOptimalControl M S α q = fun w ↦
      if 0 < w ∧ q < lowerThreshold S α w then -M
      else if w < 1 ∧ upperThreshold S α w < q then M
      else 0 := by rfl

@[simp]
theorem bangBangOptimalControl_apply (M S α q w : ℝ) :
    bangBangOptimalControl M S α q w =
      if 0 < w ∧ q < lowerThreshold S α w then -M
      else if w < 1 ∧ upperThreshold S α w < q then M
      else 0 := by rfl

theorem bangBangOptimalControl_mem_Icc {M : ℝ} (hM : 0 ≤ M) (S α q w : ℝ) :
    bangBangOptimalControl M S α q w ∈ Icc (-M) M := by
  rw [bangBangOptimalControl_apply]; split_ifs <;> constructor <;> linarith

theorem bangBangOptimalControl_of_lt_lowerThreshold (M : ℝ) {S α q w : ℝ}
    (hw : 0 < w) (hq : q < lowerThreshold S α w) :
    bangBangOptimalControl M S α q w = -M := by
  rw [bangBangOptimalControl_apply, ite_eq_left ⟨hw, hq⟩]

theorem bangBangOptimalControl_of_gt_upperThreshold (M : ℝ) {S α q w : ℝ}
    (hS : 0 < S) (hα : 0 < α) (hw₁ : w < 1) (hq : upperThreshold S α w < q) :
    bangBangOptimalControl M S α q w = M := by
  have hbu_pos : 0 < upperThreshold S α w := by
    rw [upperThreshold_apply]; have : 0 < 1 - w := sub_pos.mpr hw₁; positivity
  have hnot_low : ¬ (0 < w ∧ q < lowerThreshold S α w) := by
    rintro ⟨hw_pos, hq_lt⟩
    have hbl_neg : lowerThreshold S α w < 0 := by
      rw [lowerThreshold_apply, neg_div]; exact neg_neg_of_pos (by positivity)
    linarith
  rw [bangBangOptimalControl_apply, ite_eq_right hnot_low, ite_eq_left ⟨hw₁, hq⟩]

theorem bangBangOptimalControl_of_between (M S α q w : ℝ)
    (hlow : 0 < w → lowerThreshold S α w ≤ q)
    (hhigh : w < 1 → q ≤ upperThreshold S α w) :
    bangBangOptimalControl M S α q w = 0 := by
  rw [bangBangOptimalControl_apply, ite_eq_right fun h ↦ not_lt_of_ge (hlow h.1) h.2,
    ite_eq_right fun h ↦ not_lt_of_ge (hhigh h.1) h.2]

/-- Sign of `h(1; q, w) = q \mathcal{S} (1 - w) - α` is determined by `q ≷ b_u(w)`. -/
theorem pointwiseHamiltonian_one_pos_iff {S α q w : ℝ} (hS : 0 < S) (hw₁ : w < 1) :
    0 < pointwiseHamiltonian S α q w 1 ↔ upperThreshold S α w < q := by
  have h1w : 0 < S * (1 - w) := mul_pos hS (sub_pos.mpr hw₁)
  rw [pointwiseHamiltonian_one, upperThreshold_apply, div_lt_iff₀ h1w]
  constructor <;> intro h <;> nlinarith

/-- Sign of `h(-1; q, w) = -q \mathcal{S} w - α` is determined by `q ≷ b_l(w)`. -/
theorem pointwiseHamiltonian_neg_one_pos_iff {S α q w : ℝ} (hS : 0 < S) (hw₀ : 0 < w) :
    0 < pointwiseHamiltonian S α q w (-1) ↔ q < lowerThreshold S α w := by
  have hSw : 0 < S * w := mul_pos hS hw₀
  rw [pointwiseHamiltonian_neg_one, lowerThreshold_apply, lt_div_iff₀ hSw]
  constructor <;> intro h <;> nlinarith

/-- **Global pointwise optimality of `bangBangOptimalControl 1`
(`\label{Eqn: bang bang optimal controls}`, `main.tex` lines 520–527, 773–794)**:
For `M = 1` (the normalization of `\eqref{Eqn: ess and ell}` in `main.tex` line 438 and Appendix B
line 773), `w ∈ [0, 1]`, `α > 0`, `\mathcal{S} > 0`, and any `q ∈ ℝ`,
`bangBangOptimalControl 1 S α q w` maximizes `pointwiseHamiltonian S α q w` over `[-1, 1]`. -/
theorem pointwiseHamiltonian_le_bangBangOptimalControl {S α q w v : ℝ}
    (hS : 0 < S) (hα : 0 < α) (hw : w ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1) :
    pointwiseHamiltonian S α q w v ≤
      pointwiseHamiltonian S α q w (bangBangOptimalControl 1 S α q w) := by
  refine (pointwiseHamiltonian_le_max_endpoints hS.le hv).trans ?_
  have hm1_np : ¬ (0 < w ∧ q < lowerThreshold S α w) →
      pointwiseHamiltonian S α q w (-1) ≤ 0 := fun hnot ↦ by
    rcases eq_or_lt_of_le hw.1 with rfl | hw_pos
    · rw [pointwiseHamiltonian_neg_one]; linarith
    · exact not_lt.mp fun h ↦
        hnot ⟨hw_pos, (pointwiseHamiltonian_neg_one_pos_iff hS hw_pos).mp h⟩
  have h1_np : ¬ (w < 1 ∧ upperThreshold S α w < q) →
      pointwiseHamiltonian S α q w 1 ≤ 0 := fun hnot ↦ by
    rcases eq_or_lt_of_le hw.2 with hEq | hw_lt
    · rw [pointwiseHamiltonian_one, hEq]; ring_nf; linarith
    · exact not_lt.mp fun h ↦
        hnot ⟨hw_lt, (pointwiseHamiltonian_one_pos_iff hS hw_lt).mp h⟩
  by_cases hlow : 0 < w ∧ q < lowerThreshold S α w
  · rw [bangBangOptimalControl_of_lt_lowerThreshold 1 hlow.1 hlow.2, pointwiseHamiltonian_zero]
    have hm1_pos : 0 < pointwiseHamiltonian S α q w (-1) :=
      (pointwiseHamiltonian_neg_one_pos_iff hS hlow.1).mpr hlow.2
    have hnot_high : ¬ (w < 1 ∧ upperThreshold S α w < q) := by
      rintro ⟨hw_lt, hq_gt⟩
      have : 0 < upperThreshold S α w := by
        rw [upperThreshold_apply]; have : 0 < 1 - w := sub_pos.mpr hw_lt; positivity
      have : lowerThreshold S α w < 0 := by
        rw [lowerThreshold_apply, neg_div]
        exact neg_neg_of_pos (by have := hlow.1; positivity)
      linarith [hlow.2]
    exact max_le le_rfl (max_le hm1_pos.le ((h1_np hnot_high).trans hm1_pos.le))
  · by_cases hhigh : w < 1 ∧ upperThreshold S α w < q
    · rw [bangBangOptimalControl_of_gt_upperThreshold 1 hS hα hhigh.1 hhigh.2,
        pointwiseHamiltonian_zero]
      have h1_pos : 0 < pointwiseHamiltonian S α q w 1 :=
        (pointwiseHamiltonian_one_pos_iff hS hhigh.1).mpr hhigh.2
      exact max_le ((hm1_np hlow).trans h1_pos.le) (max_le h1_pos.le le_rfl)
    · rw [bangBangOptimalControl_apply, ite_eq_right hlow, ite_eq_right hhigh,
        pointwiseHamiltonian_zero]
      exact max_le (hm1_np hlow) (max_le le_rfl (h1_np hhigh))

/-- **Global Hamiltonian maximization by `bangBangOptimalControl` (`main.tex` condition `(iv)` and
`\label{Eqn: bang bang optimal controls}`, lines 494, 520–527)**:
For any state `(x, w)` with `IsNetworkWeight w`, co-states `(p, q)`, parameters `α > 0`,
`\mathcal{S} > 0`, and any control matrix `u ∈ [-1, 1]^{N × N}`, the bang-bang control matrix
`(i, j) ↦ bangBangOptimalControl 1 S α (q i j) (w i j)` achieves the global maximum of
`controlHamiltonian φ (quadRate S) linearTarget α β x_star x w p q`. -/
theorem controlHamiltonian_le_bangBangOptimalControl {N : ℕ} (φ : ℝ → ℝ)
    {S α : ℝ} (hS : 0 < S) (hα : 0 < α) (β x_star : ℝ)
    (x : Fin N → ℝ) {w : Fin N → Fin N → ℝ} (hw : IsNetworkWeight w)
    (p : Fin N → ℝ) (q : Fin N → Fin N → ℝ)
    {u : Fin N → Fin N → ℝ} (hu : ∀ i j : Fin N, u i j ∈ Icc (-1 : ℝ) 1) :
    controlHamiltonian φ (quadRate S) linearTarget α β x_star x w p q u ≤
      controlHamiltonian φ (quadRate S) linearTarget α β x_star x w p q
        (fun i j ↦ bangBangOptimalControl 1 S α (q i j) (w i j)) := by
  rw [controlHamiltonian_eq_add_sum_pointwiseHamiltonian φ S α β x_star x w p q u,
    controlHamiltonian_eq_add_sum_pointwiseHamiltonian φ S α β x_star x w p q
      (fun i j ↦ bangBangOptimalControl 1 S α (q i j) (w i j))]
  gcongr with i _ j _
  exact pointwiseHamiltonian_le_bangBangOptimalControl hS hα
    ((isNetworkWeight_iff.mp hw).1 i j) (hu i j)

/-! ### 5. Non-Degenerate Pontryagin Optimality Witness -/

/-- Non-degenerate `N = 2` Pontryagin optimality witness on `[0, 1]`:
taking `φ = expInteraction`, `φ'(r) = -exp(-r)`, `s = quadRate 1`, `ℓ = linearTarget`,
`α = 1`, `β = 1`, `x_star = 0`, `M = 1`, `T = 1`, constant off-target opinions
`x_i(t) = 1 / 2 ≠ 0`, complete network `w_{ij}(t) = 1`, zero control `u = 0`, and nontrivial
co-state `p_i(t) = t - 1` (vanishing at `t = 1` with `p_i(t) ≠ 0 ↔ t < 1` on `[0, 1]`),
together with `q = 0`, satisfies `SatisfiesPontryaginConditions`. -/
theorem exists_satisfiesPontryaginConditions_witness :
    ∃ (u : ℝ → Fin 2 → Fin 2 → ℝ) (x : ℝ → Fin 2 → ℝ) (w : ℝ → Fin 2 → Fin 2 → ℝ)
      (p : ℝ → Fin 2 → ℝ) (q : ℝ → Fin 2 → Fin 2 → ℝ),
      SatisfiesPontryaginConditions expInteraction (fun r ↦ -Real.exp (-r))
        (quadRate 1) linearTarget 1 1 0 1 1 u x w p q ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i : Fin 2, x t i ≠ 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i : Fin 2, p t i ≠ 0 ↔ t < 1) := by
  let u : ℝ → Fin 2 → Fin 2 → ℝ := 0
  let x : ℝ → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let w : ℝ → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 1
  let p : ℝ → Fin 2 → ℝ := fun t _ ↦ t - 1
  let q : ℝ → Fin 2 → Fin 2 → ℝ := 0
  have hw_net : ∀ t : ℝ, IsNetworkWeight (w t) := fun _ ↦
    isNetworkWeight_iff.mpr ⟨fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ ↦ rfl⟩
  refine ⟨u, x, w, p, q, ?_, fun _ _ _ ↦ by norm_num, fun t ht _ ↦ ?_⟩
  · refine ⟨⟨zero_lt_one, zero_lt_one, fun _ _ _ _ ↦ by simp [u]⟩,
      { valid_x := fun _ _ ↦ isBoundedOpinion_iff.mpr fun _ ↦ by
          simp only [x, mem_Icc]; norm_num
        valid_w := fun t _ ↦ hw_net t
        cont_x := fun _ ↦ continuousOn_const
        cont_w := fun _ _ ↦ continuousOn_const
        deriv_x := fun t _ i ↦ by
          rw [show opinionDrift expInteraction (w t) (x t) i = 0 by
            simp [opinionDrift_apply, x]]
          exact hasDerivWithinAt_const t (Ici 0) (1 / 2)
        weight_int := fun t _ i j _ ↦ by
          rw [show (fun s ↦ memoryControl (quadRate 1) linearTarget (u s i j) (w s i j)) =
              fun _ ↦ (0 : ℝ) by ext s; simp [u, memoryControl_apply]]
          exact ⟨intervalIntegrable_const, by simp [w]⟩ }, ?_, ?_, ?_, rfl, ?_⟩
    · intro t _ i
      rw [show adjointDriftP expInteraction (fun r ↦ -Real.exp (-r)) 1 0
          (x t) (w t) (p t) i = 1 by simp [adjointDriftP_apply, x, w, p, inDegree_apply]]
      exact ((hasDerivAt_id t).sub_const 1).hasDerivWithinAt
    · intro t _ i j
      rw [show adjointDriftQ expInteraction (quadRate 1) (x t) (w t) (p t) (q t) (u t) i j = 0 by
          simp [adjointDriftQ_apply, q, u, x]]
      exact hasDerivWithinAt_const t (Icc 0 1) 0
    · ext i; simp [p]
    · intro t _ v hv
      have hu0 : u t = fun i j ↦ bangBangOptimalControl 1 1 1 (q t i j) (w t i j) := by
        ext i j
        rw [bangBangOptimalControl_of_between 1 1 1 (q t i j) (w t i j)
          (fun _ ↦ by simp [q, w, lowerThreshold_apply])
          (fun hw1 ↦ absurd (by simp [w] : w t i j = 1) hw1.ne)]
        simp [u]
      rw [hu0]
      exact controlHamiltonian_le_bangBangOptimalControl expInteraction zero_lt_one zero_lt_one
        1 0 (x t) (hw_net t) (p t) (q t) hv
  · exact ⟨fun hne ↦ lt_of_le_of_ne ht.2 fun hEq ↦ hne (by simp [p, hEq]),
      fun hlt ↦ sub_ne_zero.mpr hlt.ne⟩

end Papers.arxiv_2404_09849
