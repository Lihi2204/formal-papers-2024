module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thamer Hmidhi, Radhouane Fekih-Salem, and
   Jérôme Harmand, "Analysis of anaerobic digestion model with two serial interconnected
   chemostats", arXiv:2408.04984 (v1, HFH-24-08-09.tex), https://arxiv.org/abs/2408.04984v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Papers.arxiv_2408_04984.Defs
public import Papers.arxiv_2408_04984.Dynamics
public import Papers.arxiv_2408_04984.Equilibria

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Jacobian Linearization, Cascade Reduction, and Local Stability/Instability Criteria

Formalizes the 4D reduced Jacobian and 8D cascade Jacobian (`\label{SecRedModel}`,
`\label{propstab}` proof skeleton in `HFH-24-08-09.tex`, `arXiv:2408.04984v1`), lower-triangular
characteristic polynomials and Hurwitz equivalence, local exponential and asymptotic stability
(`isLES_of_diag_neg`), and nonlinear Lyapunov instability on `reducedDomainM`, `omegaSet`,
`ODE.nonnegOrthant (Fin 8)`, `State4`, and `State8`
(`not_isLyapunovStableOn_reducedDomainM_of_diag_pos`, `instability_of_diag_pos`), under
standard Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04984

open Filter Matrix Metric Polynomial Set Topology

/-! ## 1. Reduced 4D Jacobian, Fréchet Derivative, and Equilibrium Specializations -/

/-- The `4 × 4` lower-triangular Jacobian matrix of `am2ReducedField_ext` at `x : State4`,
matching `J = [[J₁, 0], [J₂, J₃]]` in `\label{propstab}`. -/
noncomputable def jacobian4D (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let μ₁e := c1ExtendIci μ₁
  let μ₂e := c1ExtendIci μ₂
  let s11 := op.s1In - sc.k₁ * x11R x
  let s21 := op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x
  let s12 := op.s1In - sc.k₁ * x12R x
  let s22 := op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x
  Matrix.of fun i j : Fin 4 ↦
    match i, j with
    | 0, 0 => μ₁e s11 - op.D₁ - sc.k₁ * deriv μ₁e s11 * x11R x
    | 1, 0 => sc.k₂ * deriv μ₂e s21 * x21R x
    | 1, 1 => μ₂e s21 - op.D₁ - sc.k₃ * deriv μ₂e s21 * x21R x
    | 2, 0 => op.D₂
    | 2, 2 => μ₁e s12 - op.D₂ - sc.k₁ * deriv μ₁e s12 * x12R x
    | 3, 1 => op.D₂
    | 3, 2 => sc.k₂ * deriv μ₂e s22 * x22R x
    | 3, 3 => μ₂e s22 - op.D₂ - sc.k₃ * deriv μ₂e s22 * x22R x
    | _, _ => 0

/-- Defining equality for `jacobian4D`. -/
theorem jacobian4D_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) (x : State4) :
    jacobian4D sc op μ₁ μ₂ x = Matrix.of fun i j : Fin 4 ↦
      match i, j with
      | 0, 0 => c1ExtendIci μ₁ (op.s1In - sc.k₁ * x11R x) - op.D₁ -
          sc.k₁ * deriv (c1ExtendIci μ₁) (op.s1In - sc.k₁ * x11R x) * x11R x
      | 1, 0 => sc.k₂ * deriv (c1ExtendIci μ₂) (op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x) *
          x21R x
      | 1, 1 => c1ExtendIci μ₂ (op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x) - op.D₁ -
          sc.k₃ * deriv (c1ExtendIci μ₂) (op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x) * x21R x
      | 2, 0 => op.D₂
      | 2, 2 => c1ExtendIci μ₁ (op.s1In - sc.k₁ * x12R x) - op.D₂ -
          sc.k₁ * deriv (c1ExtendIci μ₁) (op.s1In - sc.k₁ * x12R x) * x12R x
      | 3, 1 => op.D₂
      | 3, 2 => sc.k₂ * deriv (c1ExtendIci μ₂) (op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x) *
          x22R x
      | 3, 3 => c1ExtendIci μ₂ (op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x) - op.D₂ -
          sc.k₃ * deriv (c1ExtendIci μ₂) (op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x) * x22R x
      | _, _ => 0 := rfl

@[simp] theorem jacobian4D_apply_diag (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) (i : Fin 4) :
    jacobian4D sc op μ₁ μ₂ x i i = match i with
      | 0 => c1ExtendIci μ₁ (op.s1In - sc.k₁ * x11R x) - op.D₁ -
          sc.k₁ * deriv (c1ExtendIci μ₁) (op.s1In - sc.k₁ * x11R x) * x11R x
      | 1 => c1ExtendIci μ₂ (op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x) - op.D₁ -
          sc.k₃ * deriv (c1ExtendIci μ₂) (op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x) * x21R x
      | 2 => c1ExtendIci μ₁ (op.s1In - sc.k₁ * x12R x) - op.D₂ -
          sc.k₁ * deriv (c1ExtendIci μ₁) (op.s1In - sc.k₁ * x12R x) * x12R x
      | 3 => c1ExtendIci μ₂ (op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x) - op.D₂ -
          sc.k₃ * deriv (c1ExtendIci μ₂) (op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x) * x22R x := by
  fin_cases i <;> rfl

@[simp] theorem jacobian4D_of_lt (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) {i j : Fin 4} (hij : i < j) :
    jacobian4D sc op μ₁ μ₂ x i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [jacobian4D_def]

/-- `jacobian4D` is lower triangular. -/
theorem isLowerTriangular_jacobian4D (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) : (jacobian4D sc op μ₁ μ₂ x).IsLowerTriangular :=
  fun _ _ hij ↦ jacobian4D_of_lt sc op μ₁ μ₂ x hij

@[simp] theorem jacobian4D_one_zero (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (x : State4) :
    jacobian4D sc op μ₁ μ₂ x 1 0 =
      sc.k₂ * deriv (c1ExtendIci μ₂) (op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x) * x21R x := rfl
@[simp] theorem jacobian4D_two_zero (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (x : State4) : jacobian4D sc op μ₁ μ₂ x 2 0 = op.D₂ := rfl
@[simp] theorem jacobian4D_two_one (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (x : State4) : jacobian4D sc op μ₁ μ₂ x 2 1 = 0 := rfl
@[simp] theorem jacobian4D_three_zero (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (x : State4) : jacobian4D sc op μ₁ μ₂ x 3 0 = 0 := rfl
@[simp] theorem jacobian4D_three_one (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (x : State4) : jacobian4D sc op μ₁ μ₂ x 3 1 = op.D₂ := rfl
@[simp] theorem jacobian4D_three_two (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (x : State4) :
    jacobian4D sc op μ₁ μ₂ x 3 2 =
      sc.k₂ * deriv (c1ExtendIci μ₂) (op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x) * x22R x := rfl

private lemma hasFDerivAt_of_coords {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {M : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i : Fin n, HasFDerivAt (fun y ↦ (f y).ofLp i)
      (∑ j : Fin n, M i j • EuclideanSpace.proj (𝕜 := ℝ) j) x) :
    HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) M) x := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  rw [← e.comp_hasFDerivAt_iff]
  have hpi : HasFDerivAt (e ∘ f)
      (ContinuousLinearMap.pi fun i ↦ ∑ j : Fin n, M i j • EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    hasFDerivAt_pi.mpr h
  refine hpi.congr_fderiv ?_
  ext v i
  simp [e, Matrix.mulVec, dotProduct]

private lemma hasFDerivAt_c1Extend_comp {n : ℕ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0))
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {g' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ c1ExtendIci f (g y)) (deriv (c1ExtendIci f) (g x) • g') x := by
  have hd : HasDerivAt (c1ExtendIci f) (deriv (c1ExtendIci f) (g x)) (g x) :=
    ((contDiff_c1ExtendIci hf).differentiable one_ne_zero (g x)).hasDerivAt
  refine (hd.hasFDerivAt.comp x hg).congr_fderiv ?_
  ext v; simp [mul_comm]

/-- Global Fréchet differentiability of `am2ReducedField_ext` at every `x : State4`, with
derivative `Matrix.toEuclideanCLM (jacobian4D sc op μ₁ μ₂ x)`. -/
theorem hasFDerivAt_am2ReducedField_ext (sc : StoichCoeffs) (op : SerialOpParams)
    {μ₁ μ₂ : ℝ → ℝ} (hμ₁ : ContDiffOn ℝ 1 μ₁ (Ici 0)) (hμ₂ : ContDiffOn ℝ 1 μ₂ (Ici 0))
    (x : State4) :
    HasFDerivAt (am2ReducedField_ext sc op μ₁ μ₂)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobian4D sc op μ₁ μ₂ x)) x := by
  refine hasFDerivAt_of_coords fun i ↦ ?_
  let p (j : Fin 4) : State4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) j
  have hp (j : Fin 4) : HasFDerivAt (fun y : State4 ↦ y.ofLp j) (p j) x := (p j).hasFDerivAt
  fin_cases i
  · have h1 := hasFDerivAt_c1Extend_comp hμ₁ ((hasFDerivAt_const op.s1In x).sub
      ((hp 0).const_mul sc.k₁))
    refine ((h1.sub_const op.D₁).mul (hp 0)).congr_fderiv ?_
    ext v; simp [p, Fin.sum_univ_four, x11R_def]; ring
  · have h2 := hasFDerivAt_c1Extend_comp hμ₂ (((hasFDerivAt_const op.s2In x).add
      ((hp 0).const_mul sc.k₂)).sub ((hp 1).const_mul sc.k₃))
    refine ((h2.sub_const op.D₁).mul (hp 1)).congr_fderiv ?_
    ext v; simp [p, Fin.sum_univ_four, x11R_def, x21R_def]; ring
  · have h1 := hasFDerivAt_c1Extend_comp hμ₁ ((hasFDerivAt_const op.s1In x).sub
      ((hp 2).const_mul sc.k₁))
    refine ((((hp 0).sub (hp 2)).const_mul op.D₂).add (h1.mul (hp 2))).congr_fderiv ?_
    ext v; simp [p, Fin.sum_univ_four, x12R_def]; ring
  · have h2 := hasFDerivAt_c1Extend_comp hμ₂ (((hasFDerivAt_const op.s2In x).add
      ((hp 2).const_mul sc.k₂)).sub ((hp 3).const_mul sc.k₃))
    refine ((((hp 1).sub (hp 3)).const_mul op.D₂).add (h2.mul (hp 3))).congr_fderiv ?_
    ext v; simp [p, Fin.sum_univ_four, x12R_def, x22R_def]; ring

/-- On `(0, ∞)`, `deriv (c1ExtendIci f) s = deriv f s`. -/
theorem deriv_c1ExtendIci_of_pos (f : ℝ → ℝ) {s : ℝ} (hs : 0 < s) :
    deriv (c1ExtendIci f) s = deriv f s :=
  EventuallyEq.deriv_eq (Eventually.mono (Ioi_mem_nhds hs) fun _ hy ↦ c1ExtendIci_of_nonneg f hy.le)

section EqSpecializations
variable {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}

/-- At any reduced equilibrium, `X₁¹* ≤ X₁²*`. -/
theorem x11R_le_x12R_of_isReducedEq (h₁ : IsMonoGrowth μ₁ m₁) {x : State4}
    (hx : IsReducedEq sc op μ₁ μ₂ x) : x11R x ≤ x12R x := by
  obtain ⟨hnn, -, hk12, -, -⟩ := mem_reducedDomainM_iff'.mp hx.1
  have he2 : op.D₂ * (x11R x - x12R x) + μ₁ (op.s1In - sc.k₁ * x12R x) * x12R x = 0 := by
    have := congrArg x12R hx.2; simpa using this
  have hmul : 0 ≤ μ₁ (op.s1In - sc.k₁ * x12R x) * x12R x :=
    mul_nonneg (h₁.nonneg_of_nonneg (sub_nonneg.mpr hk12)) (hnn 2)
  nlinarith [op.D₂_pos]

/-- At any reduced equilibrium, `X₂¹* ≤ X₂²*`. -/
theorem x21R_le_x22R_of_isReducedEq (h₂ : IsInhibitedGrowth μ₂ s₂m) {x : State4}
    (hx : IsReducedEq sc op μ₁ μ₂ x) : x21R x ≤ x22R x := by
  obtain ⟨hnn, -, -, -, hk22⟩ := mem_reducedDomainM_iff'.mp hx.1
  have he3 : op.D₂ * (x21R x - x22R x) +
      μ₂ (op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x) * x22R x = 0 := by
    have := congrArg x22R hx.2; simpa using this
  have hmul : 0 ≤ μ₂ (op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x) * x22R x :=
    mul_nonneg (h₂.nonneg_of_nonneg (sub_nonneg.mpr hk22)) (hnn 3)
  nlinarith [op.D₂_pos]

/-- At a reduced equilibrium with `X₁¹* > 0`, `S₁¹* = S₁^{in} - k₁ X₁¹* > 0`. -/
theorem s11_pos_of_isReducedEq_pos (h₁ : IsMonoGrowth μ₁ m₁) {x : State4}
    (hx : IsReducedEq sc op μ₁ μ₂ x) (hx11 : 0 < x11R x) : 0 < op.s1In - sc.k₁ * x11R x := by
  have hs0 : 0 ≤ op.s1In - sc.k₁ * x11R x :=
    sub_nonneg.mpr (mem_reducedDomainM_iff'.mp hx.1).2.1
  have he0 : (μ₁ (op.s1In - sc.k₁ * x11R x) - op.D₁) * x11R x = 0 := by
    have := congrArg x11R hx.2; simpa using this
  have hμ : μ₁ (op.s1In - sc.k₁ * x11R x) = op.D₁ :=
    sub_eq_zero.mp ((mul_eq_zero.mp he0).resolve_right hx11.ne')
  exact lt_of_le_of_ne hs0 fun h0 ↦ by
    rw [← h0, h₁.apply_zero] at hμ; exact op.D₁_pos.ne hμ

/-- At a reduced equilibrium with `X₂¹* > 0`, `S₂¹* = S₂^{in} + k₂ X₁¹* - k₃ X₂¹* > 0`. -/
theorem s21_pos_of_isReducedEq_pos (h₂ : IsInhibitedGrowth μ₂ s₂m) {x : State4}
    (hx : IsReducedEq sc op μ₁ μ₂ x) (hx21 : 0 < x21R x) :
    0 < op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x := by
  have hs0 : 0 ≤ op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x :=
    sub_nonneg.mpr (mem_reducedDomainM_iff'.mp hx.1).2.2.2.1
  have he1 : (μ₂ (op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x) - op.D₁) * x21R x = 0 := by
    have := congrArg x21R hx.2; simpa using this
  have hμ : μ₂ (op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x) = op.D₁ :=
    sub_eq_zero.mp ((mul_eq_zero.mp he1).resolve_right hx21.ne')
  exact lt_of_le_of_ne hs0 fun h0 ↦ by
    rw [← h0, h₂.apply_zero] at hμ; exact op.D₁_pos.ne hμ

/-- At a reduced equilibrium with `X₁²* > 0`, `S₁²* = S₁^{in} - k₁ X₁²* > 0`. -/
theorem s12_pos_of_isReducedEq_pos (h₁ : IsMonoGrowth μ₁ m₁) {x : State4}
    (hx : IsReducedEq sc op μ₁ μ₂ x) (hx12 : 0 < x12R x) : 0 < op.s1In - sc.k₁ * x12R x := by
  have hs0 : 0 ≤ op.s1In - sc.k₁ * x12R x :=
    sub_nonneg.mpr (mem_reducedDomainM_iff'.mp hx.1).2.2.1
  refine lt_of_le_of_ne hs0 fun h0 ↦ ?_
  have he2 : op.D₂ * (x11R x - x12R x) + μ₁ (op.s1In - sc.k₁ * x12R x) * x12R x = 0 := by
    have := congrArg x12R hx.2; simpa using this
  rw [← h0, h₁.apply_zero, zero_mul, add_zero] at he2
  have heq : x11R x = x12R x := by linarith [(mul_eq_zero.mp he2).resolve_left op.D₂_ne_zero]
  have hs11 := s11_pos_of_isReducedEq_pos h₁ hx (heq ▸ hx12)
  rw [heq, ← h0] at hs11
  exact lt_irrefl 0 hs11

/-- At a reduced equilibrium with `X₂²* > 0`, `S₂²* = S₂^{in} + k₂ X₁²* - k₃ X₂²* > 0`. -/
theorem s22_pos_of_isReducedEq_pos (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {x : State4} (hx : IsReducedEq sc op μ₁ μ₂ x) (hx22 : 0 < x22R x) :
    0 < op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x := by
  have hs0 : 0 ≤ op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x :=
    sub_nonneg.mpr (mem_reducedDomainM_iff'.mp hx.1).2.2.2.2
  refine lt_of_le_of_ne hs0 fun h0 ↦ ?_
  have he3 : op.D₂ * (x21R x - x22R x) +
      μ₂ (op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x) * x22R x = 0 := by
    have := congrArg x22R hx.2; simpa using this
  rw [← h0, h₂.apply_zero, zero_mul, add_zero] at he3
  have heq : x21R x = x22R x := by linarith [(mul_eq_zero.mp he3).resolve_left op.D₂_ne_zero]
  have hs21 := s21_pos_of_isReducedEq_pos h₂ hx (heq ▸ hx22)
  rw [heq] at hs21
  linarith [mul_le_mul_of_nonneg_left (x11R_le_x12R_of_isReducedEq h₁ hx) sc.k₂_nonneg]

theorem jacobian4D_zero_zero_of_eq_zero {x : State4} (hx0 : x11R x = 0) :
    jacobian4D sc op μ₁ μ₂ x 0 0 = μ₁ op.s1In - op.D₁ := by
  simp [jacobian4D_apply_diag, hx0, c1ExtendIci_of_nonneg _ op.s1In_nonneg]

theorem jacobian4D_zero_zero_of_isReducedEq_pos (h₁ : IsMonoGrowth μ₁ m₁) {x : State4}
    (hx : IsReducedEq sc op μ₁ μ₂ x) (hx11 : 0 < x11R x) :
    jacobian4D sc op μ₁ μ₂ x 0 0 = -sc.k₁ * deriv μ₁ (op.s1In - sc.k₁ * x11R x) * x11R x := by
  have hs := s11_pos_of_isReducedEq_pos h₁ hx hx11
  have he0 : (μ₁ (op.s1In - sc.k₁ * x11R x) - op.D₁) * x11R x = 0 := by
    have := congrArg x11R hx.2; simpa using this
  have hμ := sub_eq_zero.mp ((mul_eq_zero.mp he0).resolve_right hx11.ne')
  simp only [jacobian4D_apply_diag, c1ExtendIci_of_nonneg _ hs.le,
    deriv_c1ExtendIci_of_pos _ hs, hμ, sub_self, zero_sub]
  ring

theorem jacobian4D_one_zero_of_eq_zero {x : State4} (hx1 : x21R x = 0) :
    jacobian4D sc op μ₁ μ₂ x 1 0 = 0 := by simp [hx1]

theorem jacobian4D_one_zero_of_isReducedEq_pos (h₂ : IsInhibitedGrowth μ₂ s₂m) {x : State4}
    (hx : IsReducedEq sc op μ₁ μ₂ x) (hx21 : 0 < x21R x) :
    jacobian4D sc op μ₁ μ₂ x 1 0 =
      sc.k₂ * deriv μ₂ (op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x) * x21R x := by
  simp [deriv_c1ExtendIci_of_pos _ (s21_pos_of_isReducedEq_pos h₂ hx hx21)]

theorem jacobian4D_one_one_of_eq_zero {x : State4} (hx1 : x21R x = 0) (hx0 : 0 ≤ x11R x) :
    jacobian4D sc op μ₁ μ₂ x 1 1 = μ₂ (op.s2In + sc.k₂ * x11R x) - op.D₁ := by
  have hs : 0 ≤ op.s2In + sc.k₂ * x11R x :=
    add_nonneg op.s2In_nonneg (mul_nonneg sc.k₂_nonneg hx0)
  simp [jacobian4D_apply_diag, hx1, c1ExtendIci_of_nonneg _ hs]

theorem jacobian4D_one_one_of_isReducedEq_pos (h₂ : IsInhibitedGrowth μ₂ s₂m) {x : State4}
    (hx : IsReducedEq sc op μ₁ μ₂ x) (hx21 : 0 < x21R x) :
    jacobian4D sc op μ₁ μ₂ x 1 1 =
      -sc.k₃ * deriv μ₂ (op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x) * x21R x := by
  have hs := s21_pos_of_isReducedEq_pos h₂ hx hx21
  have he1 : (μ₂ (op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x) - op.D₁) * x21R x = 0 := by
    have := congrArg x21R hx.2; simpa using this
  have hμ := sub_eq_zero.mp ((mul_eq_zero.mp he1).resolve_right hx21.ne')
  simp only [jacobian4D_apply_diag, c1ExtendIci_of_nonneg _ hs.le,
    deriv_c1ExtendIci_of_pos _ hs, hμ, sub_self, zero_sub]
  ring

theorem jacobian4D_two_two_of_eq_zero {x : State4} (hx2 : x12R x = 0) :
    jacobian4D sc op μ₁ μ₂ x 2 2 = μ₁ op.s1In - op.D₂ := by
  simp [jacobian4D_apply_diag, hx2, c1ExtendIci_of_nonneg _ op.s1In_nonneg]

theorem jacobian4D_two_two_of_isReducedEq_pos (h₁ : IsMonoGrowth μ₁ m₁) {x : State4}
    (hx : IsReducedEq sc op μ₁ μ₂ x) (hx12 : 0 < x12R x) :
    jacobian4D sc op μ₁ μ₂ x 2 2 =
      μ₁ (op.s1In - sc.k₁ * x12R x) - op.D₂ -
        sc.k₁ * deriv μ₁ (op.s1In - sc.k₁ * x12R x) * x12R x := by
  have hs := s12_pos_of_isReducedEq_pos h₁ hx hx12
  simp [jacobian4D_apply_diag, c1ExtendIci_of_nonneg _ hs.le, deriv_c1ExtendIci_of_pos _ hs]

/-- Whenever `X₁²* > 0` at a reduced equilibrium, `a₃₃ < 0` automatically. -/
theorem jacobian4D_two_two_neg_of_isReducedEq_pos (h₁ : IsMonoGrowth μ₁ m₁) {x : State4}
    (hx : IsReducedEq sc op μ₁ μ₂ x) (hx12 : 0 < x12R x) :
    jacobian4D sc op μ₁ μ₂ x 2 2 < 0 := by
  rw [jacobian4D_two_two_of_isReducedEq_pos h₁ hx hx12]
  have hs := s12_pos_of_isReducedEq_pos h₁ hx hx12
  have hnn : 0 ≤ x11R x := (mem_reducedDomainM_iff.mp hx.1).1 0
  have he2 : op.D₂ * (x11R x - x12R x) + μ₁ (op.s1In - sc.k₁ * x12R x) * x12R x = 0 := by
    have := congrArg x12R hx.2; simpa using this
  have hμ_le := nonpos_of_mul_nonpos_left (by nlinarith [op.D₂_pos] :
    (μ₁ (op.s1In - sc.k₁ * x12R x) - op.D₂) * x12R x ≤ 0) hx12
  linarith [mul_pos (mul_pos sc.k₁_pos (h₁.deriv_pos hs)) hx12]

theorem jacobian4D_three_two_of_eq_zero {x : State4} (hx3 : x22R x = 0) :
    jacobian4D sc op μ₁ μ₂ x 3 2 = 0 := by simp [hx3]

theorem jacobian4D_three_two_of_isReducedEq_pos (h₁ : IsMonoGrowth μ₁ m₁)
    (h₂ : IsInhibitedGrowth μ₂ s₂m) {x : State4} (hx : IsReducedEq sc op μ₁ μ₂ x)
    (hx22 : 0 < x22R x) :
    jacobian4D sc op μ₁ μ₂ x 3 2 =
      sc.k₂ * deriv μ₂ (op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x) * x22R x := by
  simp [deriv_c1ExtendIci_of_pos _ (s22_pos_of_isReducedEq_pos h₁ h₂ hx hx22)]

theorem jacobian4D_three_three_of_eq_zero {x : State4} (hx3 : x22R x = 0) (hx2 : 0 ≤ x12R x) :
    jacobian4D sc op μ₁ μ₂ x 3 3 = μ₂ (op.s2In + sc.k₂ * x12R x) - op.D₂ := by
  have hs : 0 ≤ op.s2In + sc.k₂ * x12R x :=
    add_nonneg op.s2In_nonneg (mul_nonneg sc.k₂_nonneg hx2)
  simp [jacobian4D_apply_diag, hx3, c1ExtendIci_of_nonneg _ hs]

theorem jacobian4D_three_three_of_isReducedEq_pos (h₁ : IsMonoGrowth μ₁ m₁)
    (h₂ : IsInhibitedGrowth μ₂ s₂m) {x : State4} (hx : IsReducedEq sc op μ₁ μ₂ x)
    (hx22 : 0 < x22R x) :
    jacobian4D sc op μ₁ μ₂ x 3 3 =
      μ₂ (op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x) - op.D₂ -
        sc.k₃ * deriv μ₂ (op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x) * x22R x := by
  have hs := s22_pos_of_isReducedEq_pos h₁ h₂ hx hx22
  simp [jacobian4D_apply_diag, c1ExtendIci_of_nonneg _ hs.le, deriv_c1ExtendIci_of_pos _ hs]

end EqSpecializations

/-! ## 2. 8D Cascade Jacobian and Serial Fréchet Derivative -/

/-- Globally `C¹`-extended 8D cascade AM2 vector field via `c1ExtendIci`. -/
noncomputable def am2CascadeField_ext (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) : State8 → State8 :=
  am2CascadeField sc op (c1ExtendIci μ₁) (c1ExtendIci μ₂)

/-- Defining equality for `am2CascadeField_ext`. -/
theorem am2CascadeField_ext_def (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (η : State8) :
    am2CascadeField_ext sc op μ₁ μ₂ η =
      am2CascadeField sc op (c1ExtendIci μ₁) (c1ExtendIci μ₂) η := rfl

/-- The `8 × 8` lower-triangular cascade Jacobian of `am2CascadeField_ext` at
`cascadeTransformCLE sc (liftToOmega sc op x)` in `(Z₁¹, Z₂¹, Z₁², Z₂², X₁¹, X₂¹, X₁², X₂²)`
coordinates, with upper `4 × 4` diagonal `(-D₁, -D₁, -D₂, -D₂)` and lower `4 × 4` block
`jacobian4D sc op μ₁ μ₂ x`. -/
noncomputable def cascadeJacobian8D (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) : Matrix (Fin 8) (Fin 8) ℝ :=
  let J4 := jacobian4D sc op μ₁ μ₂ x
  Matrix.of fun i j : Fin 8 ↦
    match i, j with
    | 0, 0 => -op.D₁
    | 1, 1 => -op.D₁
    | 2, 0 => op.D₂
    | 2, 2 => -op.D₂
    | 3, 1 => op.D₂
    | 3, 3 => -op.D₂
    | 4, 0 => deriv (c1ExtendIci μ₁) (op.s1In - sc.k₁ * x11R x) * x11R x
    | 5, 1 => deriv (c1ExtendIci μ₂) (op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x) * x21R x
    | 6, 2 => deriv (c1ExtendIci μ₁) (op.s1In - sc.k₁ * x12R x) * x12R x
    | 7, 3 => deriv (c1ExtendIci μ₂) (op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x) * x22R x
    | 4, 4 => J4 0 0
    | 5, 4 => J4 1 0
    | 5, 5 => J4 1 1
    | 6, 4 => J4 2 0
    | 6, 6 => J4 2 2
    | 7, 5 => J4 3 1
    | 7, 6 => J4 3 2
    | 7, 7 => J4 3 3
    | _, _ => 0

/-- Defining equality for `cascadeJacobian8D`. -/
theorem cascadeJacobian8D_def (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) :
    cascadeJacobian8D sc op μ₁ μ₂ x =
      let J4 := jacobian4D sc op μ₁ μ₂ x
      Matrix.of fun i j : Fin 8 ↦
        match i, j with
        | 0, 0 => -op.D₁
        | 1, 1 => -op.D₁
        | 2, 0 => op.D₂
        | 2, 2 => -op.D₂
        | 3, 1 => op.D₂
        | 3, 3 => -op.D₂
        | 4, 0 => deriv (c1ExtendIci μ₁) (op.s1In - sc.k₁ * x11R x) * x11R x
        | 5, 1 => deriv (c1ExtendIci μ₂) (op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x) * x21R x
        | 6, 2 => deriv (c1ExtendIci μ₁) (op.s1In - sc.k₁ * x12R x) * x12R x
        | 7, 3 => deriv (c1ExtendIci μ₂) (op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x) * x22R x
        | 4, 4 => J4 0 0 | 5, 4 => J4 1 0 | 5, 5 => J4 1 1
        | 6, 4 => J4 2 0 | 6, 6 => J4 2 2
        | 7, 5 => J4 3 1 | 7, 6 => J4 3 2 | 7, 7 => J4 3 3
        | _, _ => 0 := rfl

@[simp] theorem cascadeJacobian8D_apply_diag (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) (i : Fin 8) :
    cascadeJacobian8D sc op μ₁ μ₂ x i i = match i with
      | 0 => -op.D₁ | 1 => -op.D₁ | 2 => -op.D₂ | 3 => -op.D₂
      | 4 => jacobian4D sc op μ₁ μ₂ x 0 0 | 5 => jacobian4D sc op μ₁ μ₂ x 1 1
      | 6 => jacobian4D sc op μ₁ μ₂ x 2 2 | 7 => jacobian4D sc op μ₁ μ₂ x 3 3 := by
  fin_cases i <;> rfl

@[simp] theorem cascadeJacobian8D_of_lt (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) {i j : Fin 8} (hij : i < j) :
    cascadeJacobian8D sc op μ₁ μ₂ x i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [cascadeJacobian8D_def]

/-- `cascadeJacobian8D` is lower triangular. -/
theorem isLowerTriangular_cascadeJacobian8D (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) : (cascadeJacobian8D sc op μ₁ μ₂ x).IsLowerTriangular :=
  fun _ _ hij ↦ cascadeJacobian8D_of_lt sc op μ₁ μ₂ x hij

/-- Fréchet derivative of `am2CascadeField_ext` at
`cascadeTransformCLE sc (liftToOmega sc op x)`. -/
theorem hasFDerivAt_am2CascadeField_ext (sc : StoichCoeffs) (op : SerialOpParams)
    {μ₁ μ₂ : ℝ → ℝ} (hμ₁ : ContDiffOn ℝ 1 μ₁ (Ici 0)) (hμ₂ : ContDiffOn ℝ 1 μ₂ (Ici 0))
    (x : State4) :
    HasFDerivAt (am2CascadeField_ext sc op μ₁ μ₂)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (cascadeJacobian8D sc op μ₁ μ₂ x))
      (cascadeTransformCLE sc (liftToOmega sc op x)) := by
  let η₀ := cascadeTransformCLE sc (liftToOmega sc op x)
  have h0 : s11 η₀ = op.s1In := by simp [η₀]
  have h1 : x11 η₀ = op.s2In := by simp [η₀]
  have h2 : s21 η₀ = op.s1In := by simp [η₀]
  have h3 : x21 η₀ = op.s2In := by simp [η₀]
  have h4 : s12 η₀ = x11R x := by simp [η₀]
  have h5 : x12 η₀ = x21R x := by simp [η₀]
  have h6 : s22 η₀ = x12R x := by simp [η₀]
  have h7 : x22 η₀ = x22R x := by simp [η₀]
  refine hasFDerivAt_of_coords fun i ↦ ?_
  let p (j : Fin 8) : State8 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) j
  have hp (j : Fin 8) : HasFDerivAt (fun y : State8 ↦ y.ofLp j) (p j) η₀ := (p j).hasFDerivAt
  fin_cases i
  · refine (((hasFDerivAt_const op.s1In η₀).sub (hp 0)).const_mul op.D₁).congr_fderiv ?_
    ext v; simp [p, Fin.sum_univ_eight, cascadeJacobian8D]
  · refine (((hasFDerivAt_const op.s2In η₀).sub (hp 1)).const_mul op.D₁).congr_fderiv ?_
    ext v; simp [p, Fin.sum_univ_eight, cascadeJacobian8D]
  · refine (((hp 0).sub (hp 2)).const_mul op.D₂).congr_fderiv ?_
    ext v; simp [p, Fin.sum_univ_eight, cascadeJacobian8D]; ring
  · refine (((hp 1).sub (hp 3)).const_mul op.D₂).congr_fderiv ?_
    ext v; simp [p, Fin.sum_univ_eight, cascadeJacobian8D]; ring
  · have hd := hasFDerivAt_c1Extend_comp hμ₁ ((hp 0).sub ((hp 4).const_mul sc.k₁))
    refine ((hd.sub_const op.D₁).mul (hp 4)).congr_fderiv ?_
    ext v
    simp [p, Fin.sum_univ_eight, cascadeJacobian8D, jacobian4D, ← s11_def, h0, ← s12_def, h4]
    ring
  · have hd := hasFDerivAt_c1Extend_comp hμ₂ (((hp 1).add ((hp 4).const_mul sc.k₂)).sub
      ((hp 5).const_mul sc.k₃))
    refine ((hd.sub_const op.D₁).mul (hp 5)).congr_fderiv ?_
    ext v
    simp [p, Fin.sum_univ_eight, cascadeJacobian8D, jacobian4D, ← x11_def, h1, ← s12_def, h4,
      ← x12_def, h5]
    ring
  · have hd := hasFDerivAt_c1Extend_comp hμ₁ ((hp 2).sub ((hp 6).const_mul sc.k₁))
    refine ((((hp 4).sub (hp 6)).const_mul op.D₂).add (hd.mul (hp 6))).congr_fderiv ?_
    ext v
    simp [p, Fin.sum_univ_eight, cascadeJacobian8D, jacobian4D, ← s21_def, h2, ← s22_def, h6]
    ring
  · have hd := hasFDerivAt_c1Extend_comp hμ₂ (((hp 3).add ((hp 6).const_mul sc.k₂)).sub
      ((hp 7).const_mul sc.k₃))
    refine ((((hp 5).sub (hp 7)).const_mul op.D₂).add (hd.mul (hp 7))).congr_fderiv ?_
    ext v
    simp [p, Fin.sum_univ_eight, cascadeJacobian8D, jacobian4D, ← x21_def, h3, ← s22_def, h6,
      ← x22_def, h7]
    ring

/-- Fréchet derivative of `am2SerialField_ext` at `liftToOmega sc op x`, obtained by conjugating
`hasFDerivAt_am2CascadeField_ext` by `cascadeTransformCLE sc`. -/
theorem hasFDerivAt_am2SerialField_ext (sc : StoichCoeffs) (op : SerialOpParams)
    {μ₁ μ₂ : ℝ → ℝ} (hμ₁ : ContDiffOn ℝ 1 μ₁ (Ici 0)) (hμ₂ : ContDiffOn ℝ 1 μ₂ (Ici 0))
    (x : State4) :
    HasFDerivAt (am2SerialField_ext sc op μ₁ μ₂)
      (((cascadeTransformCLE sc).symm : State8 →L[ℝ] State8).comp
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (cascadeJacobian8D sc op μ₁ μ₂ x)).comp
          (cascadeTransformCLE sc : State8 →L[ℝ] State8)))
      (liftToOmega sc op x) := by
  have hc := (cascadeTransformCLE sc).symm.hasFDerivAt.comp (liftToOmega sc op x)
    ((hasFDerivAt_am2CascadeField_ext sc op hμ₁ hμ₂ x).comp (liftToOmega sc op x)
      (cascadeTransformCLE sc).hasFDerivAt)
  have heq : (⇑(cascadeTransformCLE sc).symm ∘ am2CascadeField_ext sc op μ₁ μ₂ ∘
      ⇑(cascadeTransformCLE sc)) = am2SerialField_ext sc op μ₁ μ₂ := by
    funext ξ
    simp only [Function.comp_def, am2CascadeField_ext_def, am2SerialField_ext_def,
      cascadeTransformCLE_conjugates_am2SerialField, ContinuousLinearEquiv.symm_apply_apply]
  rwa [heq] at hc

/-! ## 3. Lower-Triangular Characteristic Polynomial and Hurwitz Equivalence -/

/-- Characteristic polynomial of a lower-triangular matrix over a commutative ring. -/
theorem charpoly_of_isLowerTriangular {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (hM : M.IsLowerTriangular) :
    M.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (M i i)) := by
  rw [← Matrix.charpoly_transpose]
  exact Matrix.charpoly_of_isUpperTriangular Mᵀ hM.transpose

/-- A lower-triangular real matrix is Hurwitz stable iff every diagonal entry is strictly
negative. -/
theorem isHurwitzStable_iff_diag_neg_of_lowerTriangular {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsLowerTriangular) :
    M.IsHurwitzStable ↔ ∀ i : Fin n, M i i < 0 := by
  rw [Matrix.isHurwitzStable_iff, charpoly_of_isLowerTriangular M hM]
  simp only [map_prod, map_sub, aeval_X, aeval_C, Finset.prod_eq_zero_iff, Finset.mem_univ,
    true_and, sub_eq_zero]
  constructor
  · intro h i; simpa only [Complex.coe_algebraMap, Complex.ofReal_re] using h (M i i : ℂ) ⟨i, rfl⟩
  · rintro h z ⟨i, rfl⟩; simpa only [Complex.coe_algebraMap, Complex.ofReal_re] using h i

/-- `jacobian4D` is Hurwitz stable iff all four diagonal entries are strictly negative. -/
theorem jacobian4D_isHurwitzStable_iff (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) :
    (jacobian4D sc op μ₁ μ₂ x).IsHurwitzStable ↔ ∀ i : Fin 4, jacobian4D sc op μ₁ μ₂ x i i < 0 :=
  isHurwitzStable_iff_diag_neg_of_lowerTriangular _ (isLowerTriangular_jacobian4D sc op μ₁ μ₂ x)

/-- `cascadeJacobian8D` is Hurwitz stable iff `jacobian4D` is Hurwitz stable. -/
theorem cascadeJacobian8D_isHurwitzStable_iff (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) :
    (cascadeJacobian8D sc op μ₁ μ₂ x).IsHurwitzStable ↔
      (jacobian4D sc op μ₁ μ₂ x).IsHurwitzStable := by
  rw [isHurwitzStable_iff_diag_neg_of_lowerTriangular _
      (isLowerTriangular_cascadeJacobian8D sc op μ₁ μ₂ x), jacobian4D_isHurwitzStable_iff]
  constructor
  · intro h i; fin_cases i <;> [simpa using h 4; simpa using h 5; simpa using h 6; simpa using h 7]
  · intro h i; fin_cases i <;>
      first | simpa using neg_neg_of_pos op.D₁_pos | simpa using neg_neg_of_pos op.D₂_pos |
        simpa using h 0 | simpa using h 1 | simpa using h 2 | simpa using h 3

/-- If any diagonal entry of `jacobian4D` is nonnegative, neither `jacobian4D` nor
`cascadeJacobian8D` is Hurwitz stable. -/
theorem not_isHurwitzStable_of_diag_nonneg (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) (hdiag : ∃ i : Fin 4, 0 ≤ jacobian4D sc op μ₁ μ₂ x i i) :
    ¬ (jacobian4D sc op μ₁ μ₂ x).IsHurwitzStable ∧
      ¬ (cascadeJacobian8D sc op μ₁ μ₂ x).IsHurwitzStable := by
  obtain ⟨i, hi⟩ := hdiag
  have hnot : ¬ (jacobian4D sc op μ₁ μ₂ x).IsHurwitzStable := fun h ↦
    not_lt_of_ge hi ((jacobian4D_isHurwitzStable_iff sc op μ₁ μ₂ x).mp h i)
  exact ⟨hnot, fun h ↦ hnot ((cascadeJacobian8D_isHurwitzStable_iff sc op μ₁ μ₂ x).mp h)⟩

/-! ## 4. Local Exponential and Asymptotic Stability Criterion -/

/-- **LES & LAS criterion**: if `xStar` is a reduced steady state and all
four diagonal entries of `jacobian4D sc op μ₁ μ₂ xStar` are strictly negative, then `xStar` is
locally exponentially and asymptotically stable for `am2ReducedField_ext`, and
`liftToOmega sc op xStar` is locally exponentially and asymptotically stable for
`am2SerialField_ext`. -/
theorem isLES_of_diag_neg (sc : StoichCoeffs) (op : SerialOpParams) {μ₁ μ₂ : ℝ → ℝ}
    {m₁ s₂m : ℝ} (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) {xStar : State4}
    (hx : IsReducedEq sc op μ₁ μ₂ xStar)
    (hdiag : ∀ i : Fin 4, jacobian4D sc op μ₁ μ₂ xStar i i < 0) :
    IsLocallyExponentiallyStable (am2ReducedField_ext sc op μ₁ μ₂) xStar ∧
    ODE.IsLocallyAsymptoticallyStable (am2ReducedField_ext sc op μ₁ μ₂) xStar ∧
    IsLocallyExponentiallyStable (am2SerialField_ext sc op μ₁ μ₂) (liftToOmega sc op xStar) ∧
    ODE.IsLocallyAsymptoticallyStable (am2SerialField_ext sc op μ₁ μ₂)
      (liftToOmega sc op xStar) := by
  have h4_eq : am2ReducedField_ext sc op μ₁ μ₂ xStar = 0 := by
    rw [am2ReducedField_ext_eq_on_reducedDomainM sc op μ₁ μ₂ hx.1, hx.2]
  have h4_der := hasFDerivAt_am2ReducedField_ext sc op h₁.contDiffOn h₂.contDiffOn xStar
  have hJ4_hur := (jacobian4D_isHurwitzStable_iff sc op μ₁ μ₂ xStar).mpr hdiag
  have h4_hur := (Matrix.isHurwitzStable_toEuclideanCLM_iff _).mpr hJ4_hur
  have h8_der := hasFDerivAt_am2SerialField_ext sc op h₁.contDiffOn h₂.contDiffOn xStar
  have h8_hur :
      (((cascadeTransformCLE sc).symm : State8 →L[ℝ] State8).comp
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (cascadeJacobian8D sc op μ₁ μ₂ xStar)).comp
          (cascadeTransformCLE sc : State8 →L[ℝ] State8))).IsHurwitzStable := by
    simpa only [ContinuousLinearEquiv.symm_symm] using
      (ContinuousLinearMap.isHurwitzStable_conj_iff (cascadeTransformCLE sc).symm
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (cascadeJacobian8D sc op μ₁ μ₂ xStar))).mpr
        ((Matrix.isHurwitzStable_toEuclideanCLM_iff _).mpr
          ((cascadeJacobian8D_isHurwitzStable_iff sc op μ₁ μ₂ xStar).mpr hJ4_hur))
  have h8 := isLocallyExponentiallyStable_am2SerialField_of_hurwitz sc op μ₁ μ₂ hx.1 hx.2
    h8_der h8_hur
  exact ⟨isLocallyExponentiallyStable_of_hasFDerivAt_isHurwitzStable h4_eq h4_der h4_hur,
    isLocallyAsymptoticallyStable_of_hasFDerivAt_isHurwitzStable h4_eq h4_der h4_hur,
    h8.1, h8.2⟩

/-! ## 5. Nonlinear Instability Criterion on `M`, `Ω`, `ℝ₊⁸`, `State4`, and `State8` -/

private lemma const_eq_of_isGlobalForwardODESol_1D {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {yStar : ℝ} (hψ0 : ψ yStar = 0) {y : ℝ → ℝ} (hy0 : y 0 = yStar)
    (hyd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (ψ (y t)) (Ici 0) t) :
    ∀ t ≥ (0 : ℝ), y t = yStar := by
  have hlip : LocallyLipschitzOn univ ψ := fun z _ ↦
    let ⟨K, s, hs, hK⟩ := (hψ.contDiffAt (x := z)).exists_lipschitzOnWith
    ⟨K, s, nhdsWithin_le_nhds hs, hK⟩
  exact fun t ht ↦ ODE.eqOn_Ici_of_locallyLipschitzOn hlip
    ⟨hy0, fun _ _ ↦ mem_univ _, hyd⟩
    ⟨rfl, fun _ _ ↦ mem_univ _, fun s _ ↦ by
      rw [hψ0]; exact hasDerivWithinAt_const s (Ici 0) yStar⟩ ht

private lemma exists_pos_not_stay_near_1D {ψ : ℝ → ℝ} {yStar a : ℝ}
    (hψ0 : ψ yStar = 0) (hψd : HasDerivAt ψ a yStar) (ha : 0 < a) :
    ∃ ε₀ > (0 : ℝ), ∀ c ∈ Ioo (0 : ℝ) ε₀, ∀ y : ℝ → ℝ,
      ContinuousOn y (Ici 0) → y 0 = yStar + c →
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (ψ (y t)) (Ici 0) t) →
      ¬ (∀ t ≥ (0 : ℝ), |y t - yStar| < ε₀) := by
  obtain ⟨ε₀, hε₀, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hψd.isLittleO (by positivity : 0 < a / 2))
  refine ⟨ε₀, hε₀, fun c hc y hy_cont hy0 hyd hstay ↦ ?_⟩
  have hψ_ge : ∀ u : ℝ, yStar ≤ u → u < yStar + ε₀ → (a / 2) * (u - yStar) ≤ ψ u := by
    intro u hu1 hu2
    have hb := hrem (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu1)]; linarith :
      dist u yStar < ε₀)
    rw [hψ0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul,
      abs_of_nonneg (sub_nonneg.mpr hu1)] at hb
    linarith [(abs_le.mp hb).1]
  let lam : ℝ := a / 2
  let g : ℝ → ℝ := fun t ↦ (y t - yStar) * Real.exp (-lam * t)
  have hg_cont : ContinuousOn g (Ici 0) :=
    (hy_cont.sub continuousOn_const).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hg_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt g ((ψ (y t) - lam * (y t - yStar)) * Real.exp (-lam * t)) (Ici 0) t :=
    fun t ht ↦ (((hyd t ht).sub_const yStar).mul
      (((hasDerivAt_id' t).const_mul (-lam)).exp.hasDerivWithinAt)).congr_deriv (by ring)
  have hg_ge_half : ∀ t ≥ (0 : ℝ), c / 2 < g t := fun T hT ↦ by
    by_contra hle; push Not at hle
    let S : Set ℝ := {t ∈ Icc 0 T | g t ≤ c / 2}
    have hS_closed : IsClosed S :=
      (hg_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let tstar : ℝ := sInf S
    have htstar_mem : tstar ∈ S := hS_closed.csInf_mem ⟨T, ⟨hT, le_rfl⟩, hle⟩ ⟨0, fun _ h ↦ h.1.1⟩
    have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_mem.1.1 fun h0 ↦ by
      have hg0 : g 0 = c := by simp [g, hy0]
      linarith [htstar_mem.2, h0 ▸ hg0, hc.1]
    have hg_nonneg : ∀ s ∈ Icc 0 tstar, 0 ≤ y s - yStar := fun s hs ↦ by
      have hgs : c / 2 ≤ g s := by
        rcases hs.2.lt_or_eq with hlt | rfl
        · by_contra hle'; push Not at hle'
          exact not_le_of_gt hlt (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
            ⟨⟨hs.1, hs.2.trans htstar_mem.1.2⟩, hle'.le⟩)
        · by_contra hlt; push Not at hlt
          have hne : (𝓝[Ioo 0 tstar] tstar).NeBot := by
            rw [nhdsWithin_Ioo_eq_nhdsLT htstar_pos]; infer_instance
          have hmem : ∀ᶠ u in 𝓝[Ioo 0 tstar] tstar, c / 2 ≤ g u :=
            mem_of_superset (self_mem_nhdsWithin (s := Ioo 0 tstar))
              fun u (hu : u ∈ Ioo 0 tstar) ↦ show c / 2 ≤ g u from by
                by_contra hlt'
                exact not_le_of_gt hu.2 (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
                  ⟨⟨hu.1.le, hu.2.le.trans htstar_mem.1.2⟩, (not_le.mp hlt').le⟩)
          have hge_lim : c / 2 ≤ g tstar := ge_of_tendsto
            ((hg_cont tstar htstar_mem.1.1).mono_left
              (nhdsWithin_mono tstar (Ioo_subset_Icc_self.trans Icc_subset_Ici_self))) hmem
          linarith
      exact nonneg_of_mul_nonneg_left (by linarith [hc.1]) (Real.exp_pos _)
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 tstar)
      (hg_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ (hg_deriv s (interior_subset hs).1).mono
        (interior_subset.trans Icc_subset_Ici_self))
      fun s hs ↦ mul_nonneg (sub_nonneg.mpr (hψ_ge (y s)
        (by linarith [hg_nonneg s (interior_subset hs)])
        (by linarith [(abs_lt.mp (hstay s (interior_subset hs).1)).2]))) (Real.exp_pos _).le
    have h0_le := hmono ⟨le_rfl, htstar_pos.le⟩ ⟨htstar_pos.le, le_rfl⟩ htstar_pos.le
    have hg0 : g 0 = c := by simp [g, hy0]
    linarith [htstar_mem.2, hc.1]
  have hmono_Ici := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hg_cont
    (fun s hs ↦ (hg_deriv s (interior_subset hs)).mono interior_subset)
    fun s hs ↦ by
      have hs0 : 0 ≤ s := interior_subset hs
      have hgs : 0 ≤ g s := by linarith [hg_ge_half s hs0, hc.1]
      have hys : yStar ≤ y s := by linarith [nonneg_of_mul_nonneg_left hgs (Real.exp_pos _)]
      exact mul_nonneg (sub_nonneg.mpr (hψ_ge (y s) hys
        (by linarith [(abs_lt.mp (hstay s hs0)).2]))) (Real.exp_pos _).le
  have hlt_exp : ∀ t ≥ (0 : ℝ), c * Real.exp (lam * t) < ε₀ := fun t ht ↦ by
    have hg0 : g 0 = c := by simp [g, hy0]
    have hmul := mul_le_mul_of_nonneg_right (hg0 ▸ hmono_Ici le_rfl ht ht)
      (Real.exp_pos (lam * t)).le
    have hsimp : (y t - yStar) * Real.exp (-lam * t) * Real.exp (lam * t) = y t - yStar := by
      rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    rw [hsimp] at hmul
    exact hmul.trans_lt (abs_lt.mp (hstay t ht)).2
  have htend := (Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (half_pos ha))).const_mul_atTop hc.1
  obtain ⟨T, hT0, hT⟩ := (eventually_ge_atTop (0 : ℝ) |>.and
    (htend.eventually_ge_atTop ε₀)).exists
  change ε₀ ≤ c * Real.exp (lam * T) at hT
  linarith [hlt_exp T hT0]

private lemma reducedCoord_lt_upper_of_diag_pos {sc : StoichCoeffs} {op : SerialOpParams}
    {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ} (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {xStar : State4} (hx : IsReducedEq sc op μ₁ μ₂ xStar) {i : Fin 4}
    (hpos : 0 < jacobian4D sc op μ₁ μ₂ xStar i i) :
    match i with
    | 0 => x11R xStar < op.s1In / sc.k₁
    | 1 => x21R xStar < (op.s2In + sc.k₂ * x11R xStar) / sc.k₃
    | 2 => x12R xStar < op.s1In / sc.k₁
    | 3 => x22R xStar < (op.s2In + sc.k₂ * x12R xStar) / sc.k₃ := by
  obtain ⟨hnn, h11, h12, h21, h22⟩ := mem_reducedDomainM_iff.mp hx.1
  fin_cases i
  · change 0 < jacobian4D sc op μ₁ μ₂ xStar 0 0 at hpos
    refine lt_of_le_of_ne h11 fun heq ↦ ?_
    have hx0 : x11R xStar = 0 := by_contra fun hne ↦
      absurd (s11_pos_of_isReducedEq_pos h₁ hx (lt_of_le_of_ne (hnn 0) (Ne.symm hne)))
        (by rw [heq, mul_div_cancel₀ _ sc.k₁_ne_zero, sub_self]; exact lt_irrefl 0)
    rw [jacobian4D_zero_zero_of_eq_zero hx0] at hpos
    have hs0 : op.s1In = 0 := by rw [← mul_div_cancel₀ op.s1In sc.k₁_ne_zero, ← heq, hx0, mul_zero]
    rw [hs0, h₁.apply_zero, zero_sub] at hpos; linarith [op.D₁_pos]
  · change 0 < jacobian4D sc op μ₁ μ₂ xStar 1 1 at hpos
    refine lt_of_le_of_ne h21 fun heq ↦ ?_
    have hx1 : x21R xStar = 0 := by_contra fun hne ↦
      absurd (s21_pos_of_isReducedEq_pos h₂ hx (lt_of_le_of_ne (hnn 1) (Ne.symm hne)))
        (by rw [heq, mul_div_cancel₀ _ sc.k₃_ne_zero, sub_self]; exact lt_irrefl 0)
    rw [jacobian4D_one_one_of_eq_zero hx1 (hnn 0)] at hpos
    have hs0 : op.s2In + sc.k₂ * x11R xStar = 0 := by
      rw [← mul_div_cancel₀ (op.s2In + sc.k₂ * x11R xStar) sc.k₃_ne_zero, ← heq, hx1, mul_zero]
    rw [hs0, h₂.apply_zero, zero_sub] at hpos; linarith [op.D₁_pos]
  · change 0 < jacobian4D sc op μ₁ μ₂ xStar 2 2 at hpos
    refine lt_of_le_of_ne h12 fun heq ↦ ?_
    have hx2 : x12R xStar = 0 := by_contra fun hne ↦
      absurd (s12_pos_of_isReducedEq_pos h₁ hx (lt_of_le_of_ne (hnn 2) (Ne.symm hne)))
        (by rw [heq, mul_div_cancel₀ _ sc.k₁_ne_zero, sub_self]; exact lt_irrefl 0)
    rw [jacobian4D_two_two_of_eq_zero hx2] at hpos
    have hs0 : op.s1In = 0 := by rw [← mul_div_cancel₀ op.s1In sc.k₁_ne_zero, ← heq, hx2, mul_zero]
    rw [hs0, h₁.apply_zero, zero_sub] at hpos; linarith [op.D₂_pos]
  · change 0 < jacobian4D sc op μ₁ μ₂ xStar 3 3 at hpos
    refine lt_of_le_of_ne h22 fun heq ↦ ?_
    have hx3 : x22R xStar = 0 := by_contra fun hne ↦
      absurd (s22_pos_of_isReducedEq_pos h₁ h₂ hx (lt_of_le_of_ne (hnn 3) (Ne.symm hne)))
        (by rw [heq, mul_div_cancel₀ _ sc.k₃_ne_zero, sub_self]; exact lt_irrefl 0)
    rw [jacobian4D_three_three_of_eq_zero hx3 (hnn 2)] at hpos
    have hs0 : op.s2In + sc.k₂ * x12R xStar = 0 := by
      rw [← mul_div_cancel₀ (op.s2In + sc.k₂ * x12R xStar) sc.k₃_ne_zero, ← heq, hx3, mul_zero]
    rw [hs0, h₂.apply_zero, zero_sub] at hpos; linarith [op.D₂_pos]

private lemma coord_hd_of_sol {v : State4 → State4} {x₀ : State4} {x : ℝ → State4}
    (hx : ODE.IsGlobalForwardODESol v univ x₀ x) (i : Fin 4) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ (x s).ofLp i) ((v (x t)).ofLp i) (Ici 0) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t (hx.hasDerivWithinAt ht)

private lemma x11R_hd_of_sol {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ}
    {x₀ : State4} {x : ℝ → State4}
    (hx : ODE.IsGlobalForwardODESol (am2ReducedField_ext sc op μ₁ μ₂) univ x₀ x)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ x11R (x s))
      ((c1ExtendIci μ₁ (op.s1In - sc.k₁ * x11R (x t)) - op.D₁) * x11R (x t)) (Ici 0) t := by
  have h := coord_hd_of_sol hx 0 ht
  change HasDerivWithinAt (fun s ↦ x11R (x s)) (x11R (am2ReducedField_ext sc op μ₁ μ₂ (x t)))
    (Ici 0) t at h
  rwa [am2ReducedField_ext_def, x11R_am2ReducedField] at h

private lemma x21R_hd_of_sol {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ}
    {x₀ : State4} {x : ℝ → State4}
    (hx : ODE.IsGlobalForwardODESol (am2ReducedField_ext sc op μ₁ μ₂) univ x₀ x)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ x21R (x s))
      ((c1ExtendIci μ₂ (op.s2In + sc.k₂ * x11R (x t) - sc.k₃ * x21R (x t)) - op.D₁) *
        x21R (x t)) (Ici 0) t := by
  have h := coord_hd_of_sol hx 1 ht
  change HasDerivWithinAt (fun s ↦ x21R (x s)) (x21R (am2ReducedField_ext sc op μ₁ μ₂ (x t)))
    (Ici 0) t at h
  rwa [am2ReducedField_ext_def, x21R_am2ReducedField] at h

private lemma x12R_hd_of_sol {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ}
    {x₀ : State4} {x : ℝ → State4}
    (hx : ODE.IsGlobalForwardODESol (am2ReducedField_ext sc op μ₁ μ₂) univ x₀ x)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ x12R (x s))
      (op.D₂ * (x11R (x t) - x12R (x t)) +
        c1ExtendIci μ₁ (op.s1In - sc.k₁ * x12R (x t)) * x12R (x t)) (Ici 0) t := by
  have h := coord_hd_of_sol hx 2 ht
  change HasDerivWithinAt (fun s ↦ x12R (x s)) (x12R (am2ReducedField_ext sc op μ₁ μ₂ (x t)))
    (Ici 0) t at h
  rwa [am2ReducedField_ext_def, x12R_am2ReducedField] at h

private lemma x22R_hd_of_sol {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ}
    {x₀ : State4} {x : ℝ → State4}
    (hx : ODE.IsGlobalForwardODESol (am2ReducedField_ext sc op μ₁ μ₂) univ x₀ x)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ x22R (x s))
      (op.D₂ * (x21R (x t) - x22R (x t)) +
        c1ExtendIci μ₂ (op.s2In + sc.k₂ * x12R (x t) - sc.k₃ * x22R (x t)) * x22R (x t))
      (Ici 0) t := by
  have h := coord_hd_of_sol hx 3 ht
  change HasDerivWithinAt (fun s ↦ x22R (x s)) (x22R (am2ReducedField_ext sc op μ₁ μ₂ (x t)))
    (Ici 0) t at h
  rwa [am2ReducedField_ext_def, x22R_am2ReducedField] at h

/-- **Nonlinear instability criterion on `M`**: if `xStar` is a reduced
steady state and some diagonal entry `jacobian4D sc op μ₁ μ₂ xStar i i` is strictly positive, then
`xStar` is not Lyapunov stable for `am2ReducedField` on `reducedDomainM sc op`. -/
theorem not_isLyapunovStableOn_reducedDomainM_of_diag_pos (sc : StoichCoeffs)
    (op : SerialOpParams) {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ} (h₁ : IsMonoGrowth μ₁ m₁)
    (h₂ : IsInhibitedGrowth μ₂ s₂m) {xStar : State4} (hx : IsReducedEq sc op μ₁ μ₂ xStar)
    (hdiag : ∃ i : Fin 4, 0 < jacobian4D sc op μ₁ μ₂ xStar i i) :
    ¬ ODE.IsLyapunovStableOn (am2ReducedField sc op μ₁ μ₂) (reducedDomainM sc op) xStar := by
  intro hstab
  obtain ⟨i, hi⟩ := hdiag
  obtain ⟨hnn, h11, h12, h21, h22⟩ := mem_reducedDomainM_iff.mp hx.1
  have hmargin := reducedCoord_lt_upper_of_diag_pos h₁ h₂ hx hi
  have hc1 := contDiff_c1ExtendIci h₁.contDiffOn; have hc2 := contDiff_c1ExtendIci h₂.contDiffOn
  let ψ0 : ℝ → ℝ := fun u ↦ (c1ExtendIci μ₁ (op.s1In - sc.k₁ * u) - op.D₁) * u
  let ψ1 : ℝ → ℝ := fun u ↦
    (c1ExtendIci μ₂ (op.s2In + sc.k₂ * x11R xStar - sc.k₃ * u) - op.D₁) * u
  let ψ2 : ℝ → ℝ := fun u ↦ op.D₂ * (x11R xStar - u) + c1ExtendIci μ₁ (op.s1In - sc.k₁ * u) * u
  let ψ3 : ℝ → ℝ := fun u ↦
    op.D₂ * (x21R xStar - u) + c1ExtendIci μ₂ (op.s2In + sc.k₂ * x12R xStar - sc.k₃ * u) * u
  have hcd_c1 (a b : ℝ) : ContDiff ℝ 1 fun u : ℝ ↦ c1ExtendIci μ₁ (a - b * u) :=
    hc1.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have hcd_c2 (a b : ℝ) : ContDiff ℝ 1 fun u : ℝ ↦ c1ExtendIci μ₂ (a - b * u) :=
    hc2.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have hcd0 : ContDiff ℝ 1 ψ0 := ((hcd_c1 _ _).sub contDiff_const).mul contDiff_id
  have hcd1 : ContDiff ℝ 1 ψ1 := ((hcd_c2 _ _).sub contDiff_const).mul contDiff_id
  have hcd2 : ContDiff ℝ 1 ψ2 :=
    (contDiff_const.mul (contDiff_const.sub contDiff_id)).add ((hcd_c1 _ _).mul contDiff_id)
  have hψ0_eq : ψ0 (x11R xStar) = 0 := by
    have := congrArg x11R hx.2
    simpa [ψ0, c1ExtendIci_of_nonneg _ (sub_nonneg.mpr ((le_div_iff₀' sc.k₁_pos).mp h11))]
      using this
  have hψ1_eq : ψ1 (x21R xStar) = 0 := by
    have := congrArg x21R hx.2
    simpa [ψ1, c1ExtendIci_of_nonneg _ (sub_nonneg.mpr ((le_div_iff₀' sc.k₃_pos).mp h21))]
      using this
  have hψ2_eq : ψ2 (x12R xStar) = 0 := by
    have := congrArg x12R hx.2
    simpa [ψ2, c1ExtendIci_of_nonneg _ (sub_nonneg.mpr ((le_div_iff₀' sc.k₁_pos).mp h12))]
      using this
  have hψ3_eq : ψ3 (x22R xStar) = 0 := by
    have := congrArg x22R hx.2
    simpa [ψ3, c1ExtendIci_of_nonneg _ (sub_nonneg.mpr ((le_div_iff₀' sc.k₃_pos).mp h22))]
      using this
  have hd_aff (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (a b u : ℝ) :
      HasDerivAt (fun t ↦ f (a - b * t)) (-b * deriv f (a - b * u)) u := by
    have haff : HasDerivAt (fun t ↦ a - b * t) (-b) u := by
      simpa using (hasDerivAt_const u a).fun_sub ((hasDerivAt_id' u).const_mul b)
    exact (((hf.differentiable one_ne_zero (a - b * u)).hasDerivAt).comp u haff).congr_deriv
      (by ring)
  let ψ : ℝ → ℝ := match i with | 0 => ψ0 | 1 => ψ1 | 2 => ψ2 | 3 => ψ3
  have hψ_0 : ψ (xStar.ofLp i) = 0 := by
    fin_cases i <;> [exact hψ0_eq; exact hψ1_eq; exact hψ2_eq; exact hψ3_eq]
  have hψ_d : HasDerivAt ψ (jacobian4D sc op μ₁ μ₂ xStar i i) (xStar.ofLp i) := by
    fin_cases i
    · refine (((hd_aff _ hc1 op.s1In sc.k₁ (x11R xStar)).sub_const op.D₁).mul
        (hasDerivAt_id' _)).congr_deriv ?_
      simp [jacobian4D_apply_diag, x11R_def]; ring
    · refine (((hd_aff _ hc2 (op.s2In + sc.k₂ * x11R xStar) sc.k₃ (x21R xStar)).sub_const
        op.D₁).mul (hasDerivAt_id' _)).congr_deriv ?_
      simp [jacobian4D_apply_diag, x21R_def]; ring
    · have hlin : HasDerivAt (fun u ↦ op.D₂ * (x11R xStar - u)) (-op.D₂) (x12R xStar) := by
        simpa using ((hasDerivAt_const (x12R xStar) (x11R xStar)).fun_sub
          (hasDerivAt_id' _)).const_mul op.D₂
      refine (hlin.add ((hd_aff _ hc1 op.s1In sc.k₁ (x12R xStar)).mul
        (hasDerivAt_id' _))).congr_deriv ?_
      simp [jacobian4D_apply_diag, x12R_def]; ring
    · have hlin : HasDerivAt (fun u ↦ op.D₂ * (x21R xStar - u)) (-op.D₂) (x22R xStar) := by
        simpa using ((hasDerivAt_const (x22R xStar) (x21R xStar)).fun_sub
          (hasDerivAt_id' _)).const_mul op.D₂
      refine (hlin.add ((hd_aff _ hc2 (op.s2In + sc.k₂ * x12R xStar) sc.k₃ (x22R xStar)).mul
        (hasDerivAt_id' _))).congr_deriv ?_
      simp [jacobian4D_apply_diag, x22R_def]; ring
  obtain ⟨ε₀, hε₀, hblow⟩ := exists_pos_not_stay_near_1D hψ_0 hψ_d hi
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab ε₀ hε₀
  let gap : ℝ := match i with
    | 0 => op.s1In / sc.k₁ - x11R xStar
    | 1 => (op.s2In + sc.k₂ * x11R xStar) / sc.k₃ - x21R xStar
    | 2 => op.s1In / sc.k₁ - x12R xStar
    | 3 => (op.s2In + sc.k₂ * x12R xStar) / sc.k₃ - x22R xStar
  have hgap_pos : 0 < gap := by fin_cases i <;> dsimp only [gap] <;> linarith [hmargin]
  let c : ℝ := min (ε₀ / 2) (min (δ / 2) (gap / 2))
  have hc_pos : 0 < c := lt_min (half_pos hε₀) (lt_min (half_pos hδ) (half_pos hgap_pos))
  have hc_eps : c < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have hc_del : c < δ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have hc_gap : c ≤ gap :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (half_le_self hgap_pos.le))
  let x₀ : State4 := xStar + c • EuclideanSpace.single i 1
  have hx₀_apply (j : Fin 4) : x₀.ofLp j = xStar.ofLp j + if j = i then c else 0 := by
    simp [x₀, EuclideanSpace.single, PiLp.single_apply]
  have hx₀_self : x₀.ofLp i = xStar.ofLp i + c := by rw [hx₀_apply, ite_eq_left rfl]
  have hx₀_ne {j : Fin 4} (hji : j ≠ i) : x₀.ofLp j = xStar.ofLp j := by
    rw [hx₀_apply, ite_eq_right hji, add_zero]
  have hx₀_dist : dist x₀ xStar < δ := by
    rw [dist_eq_norm, show x₀ - xStar = c • EuclideanSpace.single i (1 : ℝ) by simp [x₀],
      norm_smul, Real.norm_of_nonneg hc_pos.le]
    dsimp only [EuclideanSpace.single]
    rw [PiLp.norm_single, norm_one, mul_one]
    exact hc_del
  have hx₀_M : x₀ ∈ reducedDomainM sc op := by
    rw [mem_reducedDomainM_iff]
    refine ⟨fun j ↦ ?_, ?_, ?_, ?_, ?_⟩
    · rw [hx₀_apply j]; split_ifs <;> linarith [hnn j]
    · by_cases hi0 : i = 0
      · subst hi0; change x₀.ofLp 0 ≤ _; rw [hx₀_self, ← x11R_def]
        dsimp [gap] at hc_gap; linarith
      · change x₀.ofLp 0 ≤ _; rw [hx₀_ne (Ne.symm hi0)]; exact h11
    · by_cases hi2 : i = 2
      · subst hi2; change x₀.ofLp 2 ≤ _; rw [hx₀_self, ← x12R_def]
        dsimp [gap] at hc_gap; linarith
      · change x₀.ofLp 2 ≤ _; rw [hx₀_ne (Ne.symm hi2)]; exact h12
    · change x₀.ofLp 1 ≤ (op.s2In + sc.k₂ * x₀.ofLp 0) / sc.k₃
      by_cases hi1 : i = 1
      · subst hi1; rw [hx₀_self, hx₀_ne (by decide : (0 : Fin 4) ≠ 1), ← x11R_def, ← x21R_def]
        dsimp [gap] at hc_gap; linarith
      · rw [hx₀_ne (Ne.symm hi1)]
        by_cases hi0 : i = 0
        · subst hi0; rw [hx₀_self, ← x11R_def, ← x21R_def]
          exact h21.trans (div_le_div_of_nonneg_right (by nlinarith [sc.k₂_nonneg]) sc.k₃_nonneg)
        · rw [hx₀_ne (Ne.symm hi0)]; exact h21
    · change x₀.ofLp 3 ≤ (op.s2In + sc.k₂ * x₀.ofLp 2) / sc.k₃
      by_cases hi3 : i = 3
      · subst hi3; rw [hx₀_self, hx₀_ne (by decide : (2 : Fin 4) ≠ 3), ← x12R_def, ← x22R_def]
        dsimp [gap] at hc_gap; linarith
      · rw [hx₀_ne (Ne.symm hi3)]
        by_cases hi2 : i = 2
        · subst hi2; rw [hx₀_self, ← x12R_def, ← x22R_def]
          exact h22.trans (div_le_div_of_nonneg_right (by nlinarith [sc.k₂_nonneg]) sc.k₃_nonneg)
        · rw [hx₀_ne (Ne.symm hi2)]; exact h22
  obtain ⟨x, hx_M, hx_ext, -, -⟩ :=
    existsUnique_globalForwardODESol_am2ReducedField sc op h₁ h₂ hx₀_M
  have hx_stay : ∀ t ≥ (0 : ℝ), |(x t).ofLp i - xStar.ofLp i| < ε₀ := fun t ht ↦ by
    have hd := hδ_stab x₀ hx₀_M hx₀_dist x hx_M t ht
    rw [dist_eq_norm] at hd
    have hcoord : |(x t - xStar).ofLp i| ≤ ‖x t - xStar‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ((x t - xStar).ofLp j)) (Finset.mem_univ i)
    exact hcoord.trans_lt hd
  have hy_cont : ContinuousOn (fun t ↦ (x t).ofLp i) (Ici 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hx_ext.continuousOn
  have hy0 : (x 0).ofLp i = xStar.ofLp i + c := by rw [hx_ext.apply_zero, hx₀_self]
  have hy_hd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ (x s).ofLp i) (ψ ((x t).ofLp i)) (Ici 0) t := by
    have h0_const (hi0 : i ≠ 0) : ∀ t ≥ (0 : ℝ), x11R (x t) = x11R xStar :=
      const_eq_of_isGlobalForwardODESol_1D hcd0 hψ0_eq
        (by rw [x11R_def, hx_ext.apply_zero, hx₀_ne hi0.symm, ← x11R_def])
        fun t ht ↦ x11R_hd_of_sol hx_ext ht
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with
      hi_eq | hi_eq | hi_eq | hi_eq
    · intro t ht; subst hi_eq; exact x11R_hd_of_sol hx_ext ht
    · intro t ht; have h0t := h0_const (hi_eq ▸ by decide) t ht
      subst hi_eq
      have h := x21R_hd_of_sol hx_ext ht; rwa [h0t] at h
    · intro t ht; have h0t := h0_const (hi_eq ▸ by decide) t ht
      subst hi_eq
      have h := x12R_hd_of_sol hx_ext ht; rwa [h0t] at h
    · have h0t := h0_const (hi_eq ▸ by decide)
      have h1t : ∀ t ≥ (0 : ℝ), x21R (x t) = x21R xStar :=
        const_eq_of_isGlobalForwardODESol_1D hcd1 hψ1_eq
          (by rw [x21R_def, hx_ext.apply_zero, hx₀_ne (hi_eq ▸ by decide), ← x21R_def])
          fun t ht ↦ by have h := x21R_hd_of_sol hx_ext ht; rwa [h0t t ht] at h
      have h2t : ∀ t ≥ (0 : ℝ), x12R (x t) = x12R xStar :=
        const_eq_of_isGlobalForwardODESol_1D hcd2 hψ2_eq
          (by rw [x12R_def, hx_ext.apply_zero, hx₀_ne (hi_eq ▸ by decide), ← x12R_def])
          fun t ht ↦ by have h := x12R_hd_of_sol hx_ext ht; rwa [h0t t ht] at h
      intro t ht; subst hi_eq
      have h := x22R_hd_of_sol hx_ext ht; rwa [h1t t ht, h2t t ht] at h
  exact hblow c ⟨hc_pos, hc_eps⟩ (fun t ↦ (x t).ofLp i) hy_cont hy0 hy_hd hx_stay

/-- **Full nonlinear instability criterion**: whenever some diagonal entry of
`jacobian4D sc op μ₁ μ₂ xStar` at a reduced steady state `xStar` is strictly positive, `xStar` is
Lyapunov unstable on `reducedDomainM` and on `State4`, and `liftToOmega sc op xStar` is
Lyapunov unstable on `omegaSet`, `ODE.nonnegOrthant (Fin 8)`, and `State8`. -/
theorem instability_of_diag_pos (sc : StoichCoeffs) (op : SerialOpParams) {μ₁ μ₂ : ℝ → ℝ}
    {m₁ s₂m : ℝ} (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) {xStar : State4}
    (hx : IsReducedEq sc op μ₁ μ₂ xStar)
    (hdiag : ∃ i : Fin 4, 0 < jacobian4D sc op μ₁ μ₂ xStar i i) :
    ¬ ODE.IsLyapunovStableOn (am2ReducedField sc op μ₁ μ₂) (reducedDomainM sc op) xStar ∧
    ¬ ODE.IsLyapunovStable (am2ReducedField_ext sc op μ₁ μ₂) xStar ∧
    ¬ ODE.IsLyapunovStableOn (am2SerialField sc op μ₁ μ₂) (omegaSet sc op)
        (liftToOmega sc op xStar) ∧
    ¬ ODE.IsLyapunovStableOn (am2SerialField sc op μ₁ μ₂) (ODE.nonnegOrthant (Fin 8))
        (liftToOmega sc op xStar) ∧
    ¬ ODE.IsLyapunovStable (am2SerialField_ext sc op μ₁ μ₂) (liftToOmega sc op xStar) := by
  have hM := not_isLyapunovStableOn_reducedDomainM_of_diag_pos sc op h₁ h₂ hx hdiag
  have h8 := instability_liftToOmega_of_restricted_M sc op μ₁ μ₂ xStar hM
  refine ⟨hM, fun h4 ↦ hM ?_, h8.1, h8.2.1, h8.2.2⟩
  rw [ODE.isLyapunovStableOn_iff]; intro ε hε
  obtain ⟨δ, hδ, hs⟩ := h4.norm_lt_of_global hε
  refine ⟨δ, hδ, fun x₀ _ h0 x hx_sol t ht ↦ ?_⟩
  have hsol := (((isGlobalForwardODESol_am2ReducedField_iff sc op μ₁ μ₂ _ _).mpr hx_sol).mono_domain
    (subset_univ _))
  simpa only [dist_eq_norm, hsol.apply_zero] using
    hs x (hsol.apply_zero.symm ▸ hsol) (by simpa [dist_eq_norm, hsol.apply_zero] using h0) t ht

end Papers.arxiv_2408_04984
