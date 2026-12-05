module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Liu, Chris Manzie, Peter M. Dower,
   "A Hamilton-Jacobi-Bellman Approach to Ellipsoidal Approximations of Reachable Sets for
   Linear Time-Varying Systems", arXiv:2401.06352 (v2), https://arxiv.org/abs/2401.06352, DOI:
   https://doi.org/10.1109/TAC.2024.3512619. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06352.LTVUnderApprox
public import Papers.arxiv_2401_06352.LTVOverApprox

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 5: n-State Parameterised Scalability LTV System Example

This module formalizes the `n`-state parameterised linear time-varying (LTV) scalability example
from Section 5 (`text/numerical_examples.tex:39-51, 67-75`, equations
`eq: numerical ex: timing analysis system description` and
`eq: numerical ex: timing analysis ellipsoidal sets`) of Vincent Liu, Chris Manzie, and Peter M.
Dower, *A Hamilton-Jacobi-Bellman Approach to Ellipsoidal Approximations of Reachable Sets for
Linear Time-Varying Systems*, `arXiv:2401.06352v2`. All results are proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2401.06352».scalabilityA`, `Papers.«arxiv-2401.06352».scalabilityB`: the
  `n`-state time-varying state matrix `A(s)` and constant input matrix `B(s)` on `(0, 2)`.
* `Papers.«arxiv-2401.06352».ltvField_scalability_apply_lt`,
  `Papers.«arxiv-2401.06352».ltvField_scalability_apply_last`: component-wise verification of the
  coupled ODEs `ẋ_i(s) = -(0.2 cos(γ_i s) + 0.5) x_i(s) + η_i x_{i+1}(s)` for `i < n - 1` and
  `ẋ_{n-1}(s) = u(s)`.
* `Papers.«arxiv-2401.06352».continuous_scalabilityA`,
  `Papers.«arxiv-2401.06352».continuous_scalabilityB`,
  `Papers.«arxiv-2401.06352».scalability_posDef_sets`: continuity, positive definiteness of input
  and terminal ellipsoidal sets `U = E(0, 1)` and `X = E(0, I)`, and standing flow/convexity
  hypotheses on `[0, 2]`.
* `Papers.«arxiv-2401.06352».scalability_overApprox_wellPosed_and_sound`,
  `Papers.«arxiv-2401.06352».scalability_overApprox_concrete_witness`: over-approximation
  well-posedness, soundness, recursive infeasibility, and an explicit `n_q = 20` concrete witness
  with parameters in `[-0.5, 0.5]`.
* `Papers.«arxiv-2401.06352».scalability_underApprox_of_assumption3`: `n_q = 20`
  under-approximation soundness under the unique FVP solution assumption on `[0, 2]`.
* `Papers.«arxiv-2401.06352».scalability_alg_tolerances_spec`: orthogonality of the Algorithm 1
  step and positivity of the Algorithm 2 step for the `n`-state scalability system with tolerances
  `Q_min = 1e-4` and `κ_min = 1e-4`.

## Source correspondence

- `eq: numerical ex: timing analysis system description` (`text/numerical_examples.tex:39-47`):
  `scalabilityA`, `scalabilityB`, `ltvField_scalability_apply_lt`,
  `ltvField_scalability_apply_last`, `continuous_scalabilityA`, `continuous_scalabilityB`.
- `eq: numerical ex: timing analysis ellipsoidal sets` (`text/numerical_examples.tex:47-51`):
  `scalability_posDef_sets`.
- `text/numerical_examples.tex:67-75` (`n_q = 20`, horizon `T = 2`, tolerances `1e-4`):
  `scalability_overApprox_wellPosed_and_sound`, `scalability_overApprox_concrete_witness`,
  `scalability_underApprox_of_assumption3`, `scalability_alg_tolerances_spec`.
-/

public section

namespace Papers.arxiv_2401_06352

open Set

section ScalabilityExample

/-- Time-varying `n × n` state matrix `A(s)` of the `n`-state parameterised scalability LTV system
with diagonal entries `-(0.2 cos(γ_i s) + 0.5)` and superdiagonal entries `η_i` on rows
`i < n - 1`, and a zero last row. -/
noncomputable def scalabilityA {n : ℕ} (γ η : Fin n → ℝ) (s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.1 + 1 < n then
      if j = i then -(0.2 * Real.cos (γ i * s) + 0.5)
      else if j.1 = i.1 + 1 then η i
      else 0
    else 0

/-- Function-level unfolding of `scalabilityA`. -/
theorem scalabilityA_def {n : ℕ} (γ η : Fin n → ℝ) :
    scalabilityA γ η = fun s ↦ Matrix.of fun i j ↦
      if i.1 + 1 < n then
        if j = i then -(0.2 * Real.cos (γ i * s) + 0.5)
        else if j.1 = i.1 + 1 then η i
        else 0
      else 0 := by rfl

/-- Pointwise evaluation of `scalabilityA`. -/
@[simp, grind =]
theorem scalabilityA_apply {n : ℕ} (γ η : Fin n → ℝ) (s : ℝ) (i j : Fin n) :
    scalabilityA γ η s i j =
      if i.1 + 1 < n then
        if j = i then -(0.2 * Real.cos (γ i * s) + 0.5)
        else if j.1 = i.1 + 1 then η i
        else 0
      else 0 := by rfl

/-- Constant `n × 1` input matrix `B(s)` of the `n`-state parameterised scalability LTV system,
equal to `1` in the final coordinate `i = n - 1` and `0` elsewhere. -/
def scalabilityB (n : ℕ) (_s : ℝ) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i.1 + 1 = n then 1 else 0

/-- Function-level unfolding of `scalabilityB`. -/
theorem scalabilityB_def (n : ℕ) :
    scalabilityB n = fun _ ↦ Matrix.of fun i _ ↦ if i.1 + 1 = n then 1 else 0 := by rfl

/-- Pointwise evaluation of `scalabilityB`. -/
@[simp, grind =]
theorem scalabilityB_apply (n : ℕ) (s : ℝ) (i : Fin n) (j : Fin 1) :
    scalabilityB n s i j = if i.1 + 1 = n then 1 else 0 := by rfl

private lemma toEuclideanLin_apply_coord {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (M.toEuclideanLin v) i = ∑ j : Fin n, M i j * v j := rfl

/-- Component-wise ODE verification for coordinates `i < n - 1` of the `n`-state scalability
system: `ẋ_i(s) = -(0.2 cos(γ_i s) + 0.5) x_i(s) + η_i x_{i+1}(s)`. -/
theorem ltvField_scalability_apply_lt {n : ℕ} (γ η : Fin n → ℝ) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin 1)) (i : Fin n)
    (hi : i.1 + 1 < n) :
    ltvField (scalabilityA γ η) (scalabilityB n) s x u i =
      -(0.2 * Real.cos (γ i * s) + 0.5) * x i + η i * x ⟨i.1 + 1, hi⟩ := by
  rw [ltvField_apply]
  have hB : ((scalabilityB n s).toEuclideanLin u) i = 0 := by
    rw [toEuclideanLin_apply_coord]
    simp only [scalabilityB_apply, ne_of_lt hi, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  have hA : ((scalabilityA γ η s).toEuclideanLin x) i =
      -(0.2 * Real.cos (γ i * s) + 0.5) * x i + η i * x ⟨i.1 + 1, hi⟩ := by
    rw [toEuclideanLin_apply_coord]
    let j₁ : Fin n := ⟨i.1 + 1, hi⟩
    have hj₁_ne : j₁ ≠ i := fun h ↦ by
      have hval := congrArg Fin.val h
      simp only [j₁] at hval
      omega
    have hj₁_val : j₁.1 = i.1 + 1 := rfl
    have hterm : ∀ j : Fin n, scalabilityA γ η s i j * x j =
        (if j = i then -(0.2 * Real.cos (γ i * s) + 0.5) * x i else 0) +
          (if j = j₁ then η i * x j₁ else 0) := by
      intro j
      simp only [scalabilityA_apply, hi, ↓reduceIte]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, hj₁_ne.symm, add_zero]
      · by_cases hjj₁ : j = j₁
        · subst hjj₁
          simp only [hji, hj₁_val, ↓reduceIte, zero_add]
        · have hval_ne : j.1 ≠ i.1 + 1 := fun hval ↦ hjj₁ (Fin.ext hval)
          simp only [hji, hval_ne, hjj₁, ↓reduceIte, zero_mul, add_zero]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, j₁]
  simp only [PiLp.add_apply, hA, hB, add_zero]

/-- Component-wise ODE verification for the final coordinate `i = n - 1` of the `n`-state
scalability system: `ẋ_{n-1}(s) = u(s)`. -/
theorem ltvField_scalability_apply_last {n : ℕ} (γ η : Fin n → ℝ) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin 1)) (i : Fin n)
    (hi : i.1 + 1 = n) :
    ltvField (scalabilityA γ η) (scalabilityB n) s x u i = u 0 := by
  rw [ltvField_apply]
  have hnotlt : ¬ (i.1 + 1 < n) := by omega
  have hA : ((scalabilityA γ η s).toEuclideanLin x) i = 0 := by
    rw [toEuclideanLin_apply_coord]
    simp only [scalabilityA_apply, hnotlt, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  have hB : ((scalabilityB n s).toEuclideanLin u) i = u 0 := by
    rw [toEuclideanLin_apply_coord]
    simp only [scalabilityB_apply, hi, ↓reduceIte, one_mul, Fin.sum_univ_one]
  simp only [PiLp.add_apply, hA, hB, zero_add]

/-- Continuity of `scalabilityA` on all of `ℝ`. -/
theorem continuous_scalabilityA {n : ℕ} (γ η : Fin n → ℝ) :
    Continuous (scalabilityA γ η) := by
  refine continuous_matrix fun i j ↦ ?_
  by_cases hlt : i.1 + 1 < n
  · by_cases hji : j = i
    · simp only [scalabilityA_apply, hlt, hji, ↓reduceIte]
      exact ((continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add continuous_const).neg
    · by_cases hj1 : j.1 = i.1 + 1
      · simp only [scalabilityA_apply, hlt, hji, hj1, ↓reduceIte]
        exact continuous_const
      · simp only [scalabilityA_apply, hlt, hji, hj1, ↓reduceIte]
        exact continuous_const
  · simp only [scalabilityA_apply, hlt, ↓reduceIte]
    exact continuous_const

/-- Continuity of `scalabilityB` on all of `ℝ`. -/
theorem continuous_scalabilityB (n : ℕ) : Continuous (scalabilityB n) := continuous_const

/-- Verification of positive definiteness and standing flow-field/convexity assumptions for the
`n`-state scalability LTV system on `[0, 2]` with input set `U = E(0, 1)` and terminal set
`X = E(0, I)`. -/
theorem scalability_posDef_sets {n : ℕ} (γ η : Fin n → ℝ) :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
      (1 : Matrix (Fin n) (Fin n) ℝ).PosDef ∧
      (∃ Lf : ℝ, Dynamics.IsControlFlowFieldOn
        (ltvField (scalabilityA γ η) (scalabilityB n))
        (ellipsoidSet 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 2 Lf) ∧
      Dynamics.HasConvexVelocitySetOn
        (ltvField (scalabilityA γ η) (scalabilityB n))
        (ellipsoidSet 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 2 :=
  ⟨Matrix.PosDef.one, Matrix.PosDef.one,
    isControlFlowFieldOn_ltvField 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) (by norm_num)
      (continuous_scalabilityA γ η).continuousOn (continuous_scalabilityB n).continuousOn,
    hasConvexVelocitySetOn_ltvField (scalabilityA γ η) (scalabilityB n) 0 Matrix.PosDef.one 2⟩

/-- Over-approximation well-posedness, soundness, and recursive infeasibility for the `n`-state
scalability LTV system on `[0, 2]` with any positive continuous scalar functions
`κ : Fin n_q → ℝ → ℝ` and terminal set `X = E(0, I)`. -/
theorem scalability_overApprox_wellPosed_and_sound {n n_q : ℕ} [NeZero n_q]
    (γ η : Fin n → ℝ) (κ : Fin n_q → ℝ → ℝ)
    (hκ_cont : ∀ i : Fin n_q, ContinuousOn (κ i) (Icc 0 2))
    (hκ_pos : ∀ i : Fin n_q, ∀ t ∈ Icc 0 2, 0 < κ i t) :
    let U := ellipsoidSet (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let X := ellipsoidSet (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ)
    let q : EuclideanSpace ℝ (Fin n) := 0
    let Q := fun i : Fin n_q ↦
      overApproxShape (scalabilityA γ η) (scalabilityB n) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin n) (Fin n) ℝ) (κ i) 2
    (∀ i : Fin n_q,
      IsOverApproxFVP (scalabilityA γ η) (scalabilityB n) 0 1 0
        (1 : Matrix (Fin n) (Fin n) ℝ) 2 (κ i)
        (overApproxCenter (scalabilityA γ η) (scalabilityB n) 0 q 2) (Q i)) ∧
      (∀ t ∈ Icc 0 2,
        Dynamics.backwardReachableSet (ltvField (scalabilityA γ η) (scalabilityB n)) U t 2 X ⊆
          ⋂ i : Fin n_q,
            ellipsoidSet
              (overApproxCenter (scalabilityA γ η) (scalabilityB n) 0 q 2 t) (Q i t)) ∧
      (∀ t₁ ∈ Icc 0 2, ∀ t₂ ∈ Icc 0 2, t₁ ≤ t₂ →
        ∀ x_bar ∉ (⋂ i : Fin n_q,
          ellipsoidSet
            (overApproxCenter (scalabilityA γ η) (scalabilityB n) 0 q 2 t₁) (Q i t₁)),
        ∀ u : ℝ → EuclideanSpace ℝ (Fin 1), Dynamics.IsAdmissibleControlOn U t₁ t₂ u →
          Dynamics.controlFlow (ltvField (scalabilityA γ η) (scalabilityB n)) t₂ t₁ x_bar u ∉
            ⋂ i : Fin n_q,
              ellipsoidSet
                (overApproxCenter (scalabilityA γ η) (scalabilityB n) 0 q 2 t₂) (Q i t₂)) := by
  have hP := (scalability_posDef_sets γ η).1
  have hXe := (scalability_posDef_sets γ η).2.1
  have hA := (continuous_scalabilityA γ η).continuousOn (s := Icc 0 2)
  have hB := (continuous_scalabilityB n).continuousOn (s := Icc 0 2)
  have hFVP : ∀ i : Fin n_q,
      IsOverApproxFVP (scalabilityA γ η) (scalabilityB n) 0 1 0
        (1 : Matrix (Fin n) (Fin n) ℝ) 2 (κ i)
        (overApproxCenter (scalabilityA γ η) (scalabilityB n) 0 0 2)
        (overApproxShape (scalabilityA γ η) (scalabilityB n) 1
          (1 : Matrix (Fin n) (Fin n) ℝ) (κ i) 2) :=
    fun i ↦ (existsUnique_overApproxFVP (by norm_num) hA hB hP hXe (hκ_cont i) (hκ_pos i)).1
  exact ⟨hFVP, brs_subset_overApprox_ltv (by norm_num) hA hB hP hXe hκ_cont hκ_pos hFVP,
    fun t₁ ht₁ t₂ ht₂ ht₁₂ x_bar hx_bar u hu ↦
      recursive_infeasibility_overApprox_ltv (by norm_num) hA hB hP hκ_cont hκ_pos hFVP
        ht₁ ht₂ ht₁₂ hx_bar hu⟩

/-- Concrete over-approximation witness for the `n`-state scalability LTV system with `n_q = 20`,
constant parameters `γ_i = 0.5`, `η_i = -0.5` in `[-0.5, 0.5]`, and constant positive weight
`κ _ _ = 1` on `[0, 2]`. -/
theorem scalability_overApprox_concrete_witness (n : ℕ) :
    let γ : Fin n → ℝ := fun _ ↦ (0.5 : ℝ)
    let η : Fin n → ℝ := fun _ ↦ (-0.5 : ℝ)
    let U := ellipsoidSet (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let X := ellipsoidSet (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ)
    let q_c := overApproxCenter (scalabilityA γ η) (scalabilityB n)
      (0 : EuclideanSpace ℝ (Fin 1)) (0 : EuclideanSpace ℝ (Fin n)) 2
    let Q_c := overApproxShape (scalabilityA γ η) (scalabilityB n)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) (fun _ ↦ 1) 2
    (∀ i : Fin n, γ i ∈ Icc (-0.5 : ℝ) 0.5 ∧ η i ∈ Icc (-0.5 : ℝ) 0.5) ∧
      IsOverApproxFVP (scalabilityA γ η) (scalabilityB n) 0 1 0
        (1 : Matrix (Fin n) (Fin n) ℝ) 2 (fun _ ↦ 1) q_c Q_c ∧
      (∀ t ∈ Icc 0 2,
        Dynamics.backwardReachableSet (ltvField (scalabilityA γ η) (scalabilityB n)) U t 2 X ⊆
          ⋂ _ : Fin 20, ellipsoidSet (q_c t) (Q_c t)) ∧
      (Dynamics.backwardReachableSet (ltvField (scalabilityA γ η) (scalabilityB n)) U 0 2 X ⊆
        ⋂ _ : Fin 20, ellipsoidSet (q_c 0) (Q_c 0)) := by
  have h := scalability_overApprox_wellPosed_and_sound (n_q := 20)
    (fun _ : Fin n ↦ (0.5 : ℝ)) (fun _ : Fin n ↦ (-0.5 : ℝ))
    (fun _ _ ↦ 1) (fun _ ↦ continuousOn_const) (fun _ _ _ ↦ zero_lt_one)
  refine ⟨fun _ ↦ ⟨⟨by norm_num, le_rfl⟩, ⟨le_rfl, by norm_num⟩⟩,
    h.1 0, h.2.1, h.2.1 0 ⟨le_rfl, by norm_num⟩⟩

/-- Under-approximation soundness (`n_q = 20`) for the `n`-state scalability LTV system on `[0, 2]`
under the unique FVP solution assumption (`HasUniqueUnderApproxFVPSol`). -/
theorem scalability_underApprox_of_assumption3 {n : ℕ} (γ η : Fin n → ℝ)
    {S : Fin 20 → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hAssump : ∀ i : Fin 20,
      HasUniqueUnderApproxFVPSol (scalabilityA γ η) (scalabilityB n) 0 1 0
        (1 : Matrix (Fin n) (Fin n) ℝ) 2 (S i)) :
    ∃ (q : Fin 20 → ℝ → EuclideanSpace ℝ (Fin n))
      (Q : Fin 20 → ℝ → Matrix (Fin n) (Fin n) ℝ),
      (∀ i : Fin 20,
        IsUnderApproxFVP (scalabilityA γ η) (scalabilityB n) 0 1 0
          (1 : Matrix (Fin n) (Fin n) ℝ) 2 (S i) (q i) (Q i)) ∧
      ∀ t ∈ Icc 0 2,
        (⋃ i : Fin 20, ellipsoidSet (q i t) (Q i t)) ⊆
          Dynamics.backwardReachableSet (ltvField (scalabilityA γ η) (scalabilityB n))
            (ellipsoidSet 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) t 2
            (ellipsoidSet 0 (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  underApprox_brs_ltv_of_assumption3 (by norm_num) (continuous_scalabilityA γ η).continuousOn
    (continuous_scalabilityB n).continuousOn (scalability_posDef_sets γ η).1
    (scalability_posDef_sets γ η).2.1 hAssump

/-- Algorithm tolerance specification for the `n`-state scalability LTV system with
`Q_min = 1e-4` and `κ_min = 1e-4`: `alg1StepOrthog` always returns an orthogonal matrix and
`alg2StepKappa` always returns a strictly positive scalar. -/
theorem scalability_alg_tolerances_spec {n : ℕ} (s : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (w_hat : EuclideanSpace ℝ (Fin n)) :
    let Q_star := qStarOp (scalabilityB n) 1 s Q
    (alg1StepOrthog (scalabilityB n) 1 s Q w_hat (1e-4) ∈ Matrix.orthogonalGroup (Fin n) ℝ) ∧
      0 < alg2StepKappa Q_star w_hat (1e-4) := by
  intro Q_star
  exact ⟨(alg1StepOrthog_spec (scalabilityB n) 1 s Q w_hat (1e-4)).1,
    (alg2StepKappa_spec Q_star w_hat (by norm_num : (0 : ℝ) < 1e-4)).1⟩

end ScalabilityExample

end Papers.arxiv_2401_06352
