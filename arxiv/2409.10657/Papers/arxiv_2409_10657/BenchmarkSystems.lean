module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Jun Liu, "Underapproximating
   Safe Domains of Attraction for Discrete-Time Systems Using Implicit Representations of
   Backward Reachable Sets", arXiv:2409.10657, https://arxiv.org/abs/2409.10657. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2409_10657.MatrixPrelims
public import Papers.arxiv_2409_10657.SafeDOA
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Closed-Loop Constraint Reduction and Benchmark Discrete-Time Systems

This module formalizes under standard Lean axioms the closed-loop state-and-input constraint
sublevel reduction for linear state-feedback controlled systems and the two nonlinear benchmark
examples — the Euler-discretized two-machine power system and the four-dimensional controlled
cart-pole system — from Mohamed Serry and Jun Liu, *"Underapproximating Safe Domains of Attraction
for Discrete-Time Systems Using Implicit Representations of Backward Reachable Sets"*
(`arXiv:2409.10657`).

## Main declarations

- **Closed-loop state-and-input sublevel reduction**:
  `onesVec`, `stackedConstraintMat`, `closedLoopTheta`, `sublevelSet_closedLoopTheta_eq`,
  `isCompact_sublevelSet_closedLoopTheta`, `zero_mem_interior_sublevelSet_closedLoopTheta`,
  `continuous_closedLoopTheta`, `closedLoopTheta_zero`, `closedLoopTheta_pos_of_ne_zero`,
  `tendsto_zero_of_closedLoopTheta_tendsto_zero`,
  `linftyOpNorm_box_subset_sublevelSet_closedLoopTheta`,
  `mem_safeDOA_closedLoop_imp_state_and_input_constraints`.
- **Two-machine power system (`n = 2`)**:
  `twoMachineStep`, `twoMachineRadius`, `twoMachineSafeSet`, `twoMachineTheta`,
  `twoMachineJacobian`, `twoMachineP`, `twoMachineC`, `twoMachineV`,
  `twoMachineInit1`, `twoMachineInit2`, `twoMachineInit3`,
  `twoMachineSafeSet_eq_sublevelSet`, `twoMachineStep_zero`,
  `zero_mem_interior_twoMachineSafeSet`, `contDiff_twoMachineStep`,
  `hasFDerivAt_twoMachineStep_zero`, `posDef_twoMachineP`, `posDef_twoMachineStein`,
  `hasUnitDiskSpectrum_twoMachineJacobian`, `sublevelSet_twoMachineV_subset_safeSet`,
  `twoMachineInit1_mem`, `twoMachineInit2_mem`, `twoMachineInit3_mem`.
- **Four-dimensional controlled cart-pole system (`n = 4`)**:
  `cartPoleOpenLoop`, `cartPoleRadius`, `cartPoleGain`, `cartPoleClosedLoop`, `cartPoleTheta`,
  `cartPoleSafeSet`, `cartPoleJacobian`, `cartPoleP`, `cartPoleC`, `cartPoleV`,
  `cartPoleInit1`, `cartPoleInit2`, `cartPoleClosedLoop_zero`, `isCompact_cartPoleSafeSet`,
  `zero_mem_interior_cartPoleSafeSet`, `tendsto_zero_of_cartPoleTheta_tendsto_zero`,
  `contDiff_cartPoleClosedLoop`, `hasFDerivAt_cartPoleClosedLoop_zero`,
  `posDef_cartPoleP`, `posDef_cartPoleStein`, `hasUnitDiskSpectrum_cartPoleJacobian`,
  `cartPoleInit1_mem_safeSet`, `cartPoleInit2_mem_safeSet`,
  `cartPoleTheta_trajectory_init2_two_gt_one`, `trajectory_cartPoleInit2_two_notMem_safeSet`,
  `cartPoleInit2_notMem_safeDOA`, `evalVkAlgo_cartPoleInit2_60_gt_one`,
  `cartPoleInit2_notMem_iterativeSafeROA_60`.

## Source correspondence

- Controlled systems remark (`main.tex`, lines 405–407) and
  closed-loop constraint encoding (`main.tex`, lines 552–562, Footnote 4 on line 583):
  `onesVec`, `stackedConstraintMat`, `closedLoopTheta`, `sublevelSet_closedLoopTheta_eq`,
  `isCompact_sublevelSet_closedLoopTheta`, `zero_mem_interior_sublevelSet_closedLoopTheta`,
  `continuous_closedLoopTheta`, `closedLoopTheta_zero`, `closedLoopTheta_pos_of_ne_zero`,
  `tendsto_zero_of_closedLoopTheta_tendsto_zero`,
  `linftyOpNorm_box_subset_sublevelSet_closedLoopTheta`,
  `mem_safeDOA_closedLoop_imp_state_and_input_constraints`.
- Section VII.A, Two-machine system (`main.tex`, lines 491–522):
  `twoMachineStep`, `twoMachineRadius`, `twoMachineSafeSet`, `twoMachineTheta`,
  `twoMachineJacobian`, `twoMachineP`, `twoMachineC`, `twoMachineV`, `twoMachineInit1`,
  `twoMachineInit2`, `twoMachineInit3`, and associated smoothness, Jacobian, Lyapunov, and
  safe-set theorems.
- Section VII.B, Cart-pole system (`main.tex`, lines 523–590):
  `cartPoleOpenLoop`, `cartPoleRadius`, `cartPoleGain`, `cartPoleClosedLoop`, `cartPoleTheta`,
  `cartPoleSafeSet`, `cartPoleJacobian`, `cartPoleP`, `cartPoleC`, `cartPoleV`, `cartPoleInit1`,
  `cartPoleInit2`, Footnote 4 convergence, smoothness and Jacobian linearization, Lyapunov
  stability, and exact trajectory exit and `k = 60` safe-ROA exclusion of `cartPoleInit2`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2409_10657

/-! ### Private Calculus and Positive-Definiteness Helpers -/

private lemma contDiff_euclidean_of_coords {n : ℕ} {k : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : ∀ i : Fin n, ContDiff ℝ k (fun x ↦ (f x).ofLp i)) :
    ContDiff ℝ k f := by
  have hpi : ContDiff ℝ k (fun x ↦ (f x).ofLp) := contDiff_pi.mpr h
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp hpi

private lemma hasFDerivAt_euclidean_of_coords {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {A : Matrix (Fin n) (Fin n) ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : ∀ i : Fin n, HasFDerivAt (fun x ↦ (f x).ofLp i)
      (∑ j : Fin n, A i j • EuclideanSpace.proj (𝕜 := ℝ) j) x₀) :
    HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A) x₀ := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hpi : HasFDerivAt (fun x i ↦ (f x).ofLp i)
      (ContinuousLinearMap.pi fun i ↦ ∑ j : Fin n, A i j • EuclideanSpace.proj (𝕜 := ℝ) j) x₀ :=
    hasFDerivAt_pi.mpr h
  have hcomp : HasFDerivAt (e.symm.toContinuousLinearMap ∘ fun x i ↦ (f x).ofLp i)
      (e.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦ ∑ j : Fin n, A i j • EuclideanSpace.proj (𝕜 := ℝ) j))
      x₀ :=
    e.symm.toContinuousLinearMap.hasFDerivAt.comp x₀ hpi
  have hf_eq : (e.symm.toContinuousLinearMap ∘ fun x i ↦ (f x).ofLp i) = f := rfl
  rw [hf_eq] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v i
  simp [e, Matrix.toEuclideanCLM, ← Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma posDef_of_ldl_two {M : Matrix (Fin 2) (Fin 2) ℝ} (hSymm : M.IsSymm)
    (d₀ d₁ l₁₀ : ℝ) (hd₀ : 0 < d₀) (hd₁ : 0 < d₁)
    (hquad : ∀ x₀ x₁ : ℝ,
      x₀ * (M 0 0 * x₀ + M 0 1 * x₁) + x₁ * (M 1 0 * x₀ + M 1 1 * x₁) =
        d₀ * (x₀ + l₁₀ * x₁) ^ 2 + d₁ * x₁ ^ 2) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm) ?_
  intro x hx
  have hdot : star x ⬝ᵥ (M *ᵥ x) = d₀ * (x 0 + l₁₀ * x 1) ^ 2 + d₁ * (x 1) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    exact hquad (x 0) (x 1)
  rw [hdot]
  have hnonneg₀ : 0 ≤ d₀ * (x 0 + l₁₀ * x 1) ^ 2 := mul_nonneg hd₀.le (sq_nonneg _)
  have hnonneg₁ : 0 ≤ d₁ * (x 1) ^ 2 := mul_nonneg hd₁.le (sq_nonneg _)
  by_contra hle
  push Not at hle
  have hsq₁ : (x 1) ^ 2 = 0 := by nlinarith
  have hx₁ : x 1 = 0 := sq_eq_zero_iff.mp hsq₁
  have hsq₀ : (x 0 + l₁₀ * x 1) ^ 2 = 0 := by nlinarith
  have hx₀ : x 0 = 0 := by
    have hlin : x 0 + l₁₀ * x 1 = 0 := sq_eq_zero_iff.mp hsq₀
    rw [hx₁, mul_zero, add_zero] at hlin
    exact hlin
  apply hx
  ext i
  fin_cases i
  · exact hx₀
  · exact hx₁

private lemma posDef_of_ldl_four {M : Matrix (Fin 4) (Fin 4) ℝ} (hSymm : M.IsSymm)
    (d₀ d₁ d₂ d₃ l₁₀ l₂₀ l₃₀ l₂₁ l₃₁ l₃₂ : ℝ)
    (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (hquad : ∀ x₀ x₁ x₂ x₃ : ℝ,
      x₀ * (M 0 0 * x₀ + M 0 1 * x₁ + M 0 2 * x₂ + M 0 3 * x₃) +
      x₁ * (M 1 0 * x₀ + M 1 1 * x₁ + M 1 2 * x₂ + M 1 3 * x₃) +
      x₂ * (M 2 0 * x₀ + M 2 1 * x₁ + M 2 2 * x₂ + M 2 3 * x₃) +
      x₃ * (M 3 0 * x₀ + M 3 1 * x₁ + M 3 2 * x₂ + M 3 3 * x₃) =
        d₀ * (x₀ + l₁₀ * x₁ + l₂₀ * x₂ + l₃₀ * x₃) ^ 2 +
        d₁ * (x₁ + l₂₁ * x₂ + l₃₁ * x₃) ^ 2 +
        d₂ * (x₂ + l₃₂ * x₃) ^ 2 +
        d₃ * x₃ ^ 2) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm) ?_
  intro x hx
  have hdot : star x ⬝ᵥ (M *ᵥ x) =
      d₀ * (x 0 + l₁₀ * x 1 + l₂₀ * x 2 + l₃₀ * x 3) ^ 2 +
      d₁ * (x 1 + l₂₁ * x 2 + l₃₁ * x 3) ^ 2 +
      d₂ * (x 2 + l₃₂ * x 3) ^ 2 +
      d₃ * (x 3) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    exact hquad (x 0) (x 1) (x 2) (x 3)
  rw [hdot]
  have hn₀ : 0 ≤ d₀ * (x 0 + l₁₀ * x 1 + l₂₀ * x 2 + l₃₀ * x 3) ^ 2 :=
    mul_nonneg hd₀.le (sq_nonneg _)
  have hn₁ : 0 ≤ d₁ * (x 1 + l₂₁ * x 2 + l₃₁ * x 3) ^ 2 := mul_nonneg hd₁.le (sq_nonneg _)
  have hn₂ : 0 ≤ d₂ * (x 2 + l₃₂ * x 3) ^ 2 := mul_nonneg hd₂.le (sq_nonneg _)
  have hn₃ : 0 ≤ d₃ * (x 3) ^ 2 := mul_nonneg hd₃.le (sq_nonneg _)
  by_contra hle
  push Not at hle
  have hx₃ : x 3 = 0 := sq_eq_zero_iff.mp (by nlinarith : (x 3) ^ 2 = 0)
  have hx₂ : x 2 = 0 := by
    have hlin : x 2 + l₃₂ * x 3 = 0 :=
      sq_eq_zero_iff.mp (by nlinarith : (x 2 + l₃₂ * x 3) ^ 2 = 0)
    rw [hx₃, mul_zero, add_zero] at hlin
    exact hlin
  have hx₁ : x 1 = 0 := by
    have hlin : x 1 + l₂₁ * x 2 + l₃₁ * x 3 = 0 :=
      sq_eq_zero_iff.mp (by nlinarith : (x 1 + l₂₁ * x 2 + l₃₁ * x 3) ^ 2 = 0)
    rw [hx₂, hx₃, mul_zero, mul_zero, add_zero, add_zero] at hlin
    exact hlin
  have hx₀ : x 0 = 0 := by
    have hlin : x 0 + l₁₀ * x 1 + l₂₀ * x 2 + l₃₀ * x 3 = 0 :=
      sq_eq_zero_iff.mp (by nlinarith : (x 0 + l₁₀ * x 1 + l₂₀ * x 2 + l₃₀ * x 3) ^ 2 = 0)
    rw [hx₁, hx₂, hx₃, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero] at hlin
    exact hlin
  apply hx
  ext i
  fin_cases i
  · exact hx₀
  · exact hx₁
  · exact hx₂
  · exact hx₃

/-! ### Closed-Loop State-and-Input Sublevel Reduction -/

/-- All-ones vector $\mathbf{1}_m \in \mathbb{R}^m$ in `EuclideanSpace ℝ (Fin m)`, representing the
unit $\ell_\infty$ input constraint radius. -/
def onesVec (m : ℕ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

/-- Definitional unfolding of `onesVec`. -/
theorem onesVec_def (m : ℕ) :
    onesVec m = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by
  rfl

/-- Underlying coordinate tuple of `onesVec m`. -/
@[simp, grind =]
theorem ofLp_onesVec (m : ℕ) :
    (onesVec m).ofLp = fun _ ↦ (1 : ℝ) := by
  rfl

/-- Coordinatewise evaluation of `onesVec m`. -/
@[simp, grind =]
theorem onesVec_apply (m : ℕ) (i : Fin m) :
    (onesVec m).ofLp i = 1 := by
  rfl

/-- Membership in a symmetric closed hyper-rectangle $[-r, r]$ is equivalent to the componentwise
magnitude bound $|x_i| \le r_i$. -/
theorem mem_hyperRect_symm_iff_abs_le {n : ℕ} {r x : EuclideanSpace ℝ (Fin n)} :
    x ∈ hyperRect (-r) r ↔ ∀ i, |x.ofLp i| ≤ r.ofLp i := by
  rw [mem_hyperRect_iff, vecLe_iff, vecLe_iff, ← forall_and]
  refine forall_congr' fun i ↦ ?_
  simp [abs_le]

/-- Membership in the unit hyper-cube $[-\mathbf{1}_m, \mathbf{1}_m]$ is equivalent to
$\|u\|_\infty \le 1$. -/
theorem mem_hyperRect_onesVec_iff {m : ℕ} {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ hyperRect (-onesVec m) (onesVec m) ↔ linftyVecNorm u ≤ 1 := by
  rw [mem_hyperRect_symm_iff_abs_le, linftyVecNorm_le_iff zero_le_one]
  simp

/-- Stacked $(m + n) \times n$ constraint matrix $\begin{pmatrix} K \\ E \end{pmatrix}$ with
$E = \mathrm{diag}(r_X)^{-1}$ encoding both linear feedback input bounds $|(K x)_i| \le 1$ and
symmetric state box bounds $|x_j| \le r_{X,j}$. -/
noncomputable def stackedConstraintMat {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (rX : EuclideanSpace ℝ (Fin n)) : Matrix (Fin (m + n)) (Fin n) ℝ :=
  Matrix.of (Fin.addCases (fun i j ↦ K i j)
    (fun i j ↦ Matrix.diagonal (fun k ↦ (rX.ofLp k)⁻¹) i j))

/-- Definitional unfolding of `stackedConstraintMat`. -/
theorem stackedConstraintMat_def {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (rX : EuclideanSpace ℝ (Fin n)) :
    stackedConstraintMat K rX =
      Matrix.of (Fin.addCases (fun i j ↦ K i j)
        (fun i j ↦ Matrix.diagonal (fun k ↦ (rX.ofLp k)⁻¹) i j)) := by
  rfl

/-- Top $m$ rows of `stackedConstraintMat K rX` coincide with the feedback gain matrix `K`. -/
@[simp, grind =]
theorem stackedConstraintMat_castAdd {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (rX : EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    stackedConstraintMat K rX (Fin.castAdd n i) j = K i j := by
  simp [stackedConstraintMat]

/-- Bottom $n$ rows of `stackedConstraintMat K rX` coincide with $\mathrm{diag}(r_X)^{-1}$. -/
@[simp, grind =]
theorem stackedConstraintMat_natAdd {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (rX : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    stackedConstraintMat K rX (Fin.natAdd m i) j =
      Matrix.diagonal (fun k ↦ (rX.ofLp k)⁻¹) i j := by
  simp [stackedConstraintMat]

/-- Action of `stackedConstraintMat K rX` on top-block row indices `Fin.castAdd n i`. -/
@[simp, grind =]
theorem matVec_stackedConstraintMat_castAdd {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (rX : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (matVec (stackedConstraintMat K rX) x).ofLp (Fin.castAdd n i) = (matVec K x).ofLp i := by
  simp [ofLp_matVec, Matrix.mulVec, dotProduct]

/-- Action of `stackedConstraintMat K rX` on bottom-block row indices `Fin.natAdd m i`. -/
@[simp, grind =]
theorem matVec_stackedConstraintMat_natAdd {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (rX : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (matVec (stackedConstraintMat K rX) x).ofLp (Fin.natAdd m i) =
      (rX.ofLp i)⁻¹ * x.ofLp i := by
  simp [ofLp_matVec, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

/-- Closed-loop safe-set gauge function
$\theta(x) = \left\|\begin{pmatrix} K \\ \mathrm{diag}(r_X)^{-1} \end{pmatrix} x\right\|_\infty$
encoding joint state and linear-feedback input constraints as a $1$-sublevel set. -/
noncomputable def closedLoopTheta {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (rX : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  linftyVecNorm (matVec (stackedConstraintMat K rX) x)

/-- Definitional unfolding of `closedLoopTheta`. -/
theorem closedLoopTheta_def {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (rX : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    closedLoopTheta K rX x = linftyVecNorm (matVec (stackedConstraintMat K rX) x) := by
  rfl

/-- `closedLoopTheta` vanishes at the origin. -/
@[simp, grind =]
theorem closedLoopTheta_zero {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (rX : EuclideanSpace ℝ (Fin n)) :
    closedLoopTheta K rX 0 = 0 := by
  simp [closedLoopTheta_def]

/-- `closedLoopTheta` is non-negative everywhere. -/
theorem closedLoopTheta_nonneg {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (rX : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ closedLoopTheta K rX x :=
  linftyVecNorm_nonneg _

/-- `closedLoopTheta` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop]
theorem continuous_closedLoopTheta {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (rX : EuclideanSpace ℝ (Fin n)) :
    Continuous (closedLoopTheta K rX) := by
  have heq : closedLoopTheta K rX = fun x ↦
      ‖(EuclideanSpace.equiv (Fin (m + n)) ℝ) (matVec (stackedConstraintMat K rX) x)‖ := by
    ext x
    rw [closedLoopTheta_def, linftyVecNorm_def]
    rfl
  rw [heq]
  exact continuous_norm.comp
    ((EuclideanSpace.equiv (Fin (m + n)) ℝ).continuous.comp
      (continuous_matVec (stackedConstraintMat K rX)))

/-- **Closed-loop state-and-input sublevel set identity**: when $r_{X,i} > 0$ for all $i$, the
$1$-sublevel set of `closedLoopTheta K rX` coincides with the set of states in $[-r_X, r_X]$ whose
linear feedback control input $K x$ lies in $[-\mathbf{1}_m, \mathbf{1}_m]$. -/
theorem sublevelSet_closedLoopTheta_eq {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    {rX : EuclideanSpace ℝ (Fin n)} (hrX : ∀ i, 0 < rX.ofLp i) :
    sublevelSet (closedLoopTheta K rX) 1 =
      {x ∈ hyperRect (-rX) rX | matVec K x ∈ hyperRect (-onesVec m) (onesVec m)} := by
  ext x
  rw [mem_sublevelSet_iff, closedLoopTheta_def, linftyVecNorm_le_iff zero_le_one,
    Fin.forall_fin_add]
  simp only [matVec_stackedConstraintMat_castAdd, matVec_stackedConstraintMat_natAdd,
    mem_hyperRect_symm_iff_abs_le, onesVec_apply]
  rw [Set.mem_ofPred_eq, and_comm]
  refine and_congr ?_ Iff.rfl
  refine forall_congr' fun i ↦ ?_
  have hinv_pos : 0 < (rX.ofLp i)⁻¹ := inv_pos.mpr (hrX i)
  rw [abs_mul, abs_of_pos hinv_pos, inv_mul_le_iff₀ (hrX i), mul_one]

/-- Compactness of the closed-loop safe set `sublevelSet (closedLoopTheta K rX) 1` when
$r_{X,i} > 0$ for all coordinates $i$. -/
theorem isCompact_sublevelSet_closedLoopTheta {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    {rX : EuclideanSpace ℝ (Fin n)} (hrX : ∀ i, 0 < rX.ofLp i) :
    IsCompact (sublevelSet (closedLoopTheta K rX) 1) := by
  refine (isCompact_hyperRect (-rX) rX).of_isClosed_subset
    (isClosed_sublevelSet (continuous_closedLoopTheta K rX) 1) ?_
  rw [sublevelSet_closedLoopTheta_eq K hrX]
  exact fun _ hx ↦ hx.1

/-- The origin belongs to the topological interior of `sublevelSet (closedLoopTheta K rX) 1`. -/
theorem zero_mem_interior_sublevelSet_closedLoopTheta {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (rX : EuclideanSpace ℝ (Fin n)) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (sublevelSet (closedLoopTheta K rX) 1) := by
  refine mem_interior.mpr ⟨{x | closedLoopTheta K rX x < 1},
    fun _ hx ↦ mem_sublevelSet_iff.mpr (le_of_lt hx),
    isOpen_lt (continuous_closedLoopTheta K rX) continuous_const, ?_⟩
  simp

/-- Strict positivity of `closedLoopTheta K rX x` away from the origin when $r_{X,i} > 0$ for all
coordinates $i$. -/
theorem closedLoopTheta_pos_of_ne_zero {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    {rX : EuclideanSpace ℝ (Fin n)} (hrX : ∀ i, 0 < rX.ofLp i)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < closedLoopTheta K rX x := by
  have hx_ofLp : x.ofLp ≠ 0 := fun h0 ↦ hx (WithLp.ofLp_injective 2 h0)
  rcases Function.ne_iff.mp hx_ofLp with ⟨i, hxi⟩
  have hcoord_ne : (rX.ofLp i)⁻¹ * x.ofLp i ≠ 0 :=
    mul_ne_zero (inv_ne_zero (hrX i).ne') hxi
  calc 0 < |(rX.ofLp i)⁻¹ * x.ofLp i| := abs_pos.mpr hcoord_ne
    _ = |(matVec (stackedConstraintMat K rX) x).ofLp (Fin.natAdd m i)| := by
        rw [matVec_stackedConstraintMat_natAdd]
    _ ≤ closedLoopTheta K rX x :=
        abs_coord_le_linftyVecNorm (matVec (stackedConstraintMat K rX) x) (Fin.natAdd m i)

/-- Any sequence $y_k$ in `sublevelSet (closedLoopTheta K rX) 1` along which
`closedLoopTheta K rX (y k)` tends to $0$ converges to the origin. -/
theorem tendsto_zero_of_closedLoopTheta_tendsto_zero {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    {rX : EuclideanSpace ℝ (Fin n)} (hrX : ∀ i, 0 < rX.ofLp i)
    {y : ℕ → EuclideanSpace ℝ (Fin n)}
    (hy : ∀ k, y k ∈ sublevelSet (closedLoopTheta K rX) 1)
    (hlim : Filter.Tendsto (fun k ↦ closedLoopTheta K rX (y k)) Filter.atTop (nhds 0)) :
    Filter.Tendsto y Filter.atTop (nhds 0) :=
  tendsto_zero_of_tendsto_level_zero (isCompact_sublevelSet_closedLoopTheta K hrX)
    (continuous_closedLoopTheta K rX) (fun _ hx ↦ closedLoopTheta_pos_of_ne_zero K hrX hx) hy hlim

/-- Operator-norm bounding hyper-rectangle inclusion: every vector $x \in \mathbb{R}^n$ satisfying
$$\left\|\begin{pmatrix} K \\ \mathrm{diag}(r_X)^{-1} \end{pmatrix}\right\|_\infty
  \|x\|_\infty \le 1$$
belongs to `sublevelSet (closedLoopTheta K rX) 1`. -/
theorem linftyOpNorm_box_subset_sublevelSet_closedLoopTheta {m n : ℕ}
    (K : Matrix (Fin m) (Fin n) ℝ) (rX : EuclideanSpace ℝ (Fin n)) :
    {x : EuclideanSpace ℝ (Fin n) |
      linftyOpNorm (stackedConstraintMat K rX) * linftyVecNorm x ≤ 1} ⊆
      sublevelSet (closedLoopTheta K rX) 1 := by
  intro x hx
  rw [Set.mem_ofPred_eq, linftyVecNorm_def] at hx
  rw [mem_sublevelSet_iff, closedLoopTheta_def, linftyVecNorm_def, ofLp_matVec]
  exact (norm_mulVec_le_linftyOpNorm (stackedConstraintMat K rX) x.ofLp).trans hx

/-- **Closed-loop safe null-controllability certificate**: for any controlled discrete-time system
$x_{k+1} = \tilde{f}(x_k, u_k)$ integrated with linear state feedback $u_k = K x_k$, every initial
state in `safeDOA (fun x ↦ fOpen x (matVec K x)) (sublevelSet (closedLoopTheta K rX) 1)` generates
a closed-loop trajectory that satisfies both $x_k \in [-r_X, r_X]$ and
$K x_k \in [-\mathbf{1}_m, \mathbf{1}_m]$ for all $k \in \mathbb{N}$ and converges to the origin. -/
theorem mem_safeDOA_closedLoop_imp_state_and_input_constraints {m n : ℕ}
    (fOpen : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (K : Matrix (Fin m) (Fin n) ℝ) {rX : EuclideanSpace ℝ (Fin n)} (hrX : ∀ i, 0 < rX.ofLp i)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ safeDOA (fun z ↦ fOpen z (matVec K z)) (sublevelSet (closedLoopTheta K rX) 1)) :
    (∀ k, trajectory (fun z ↦ fOpen z (matVec K z)) x k ∈ hyperRect (-rX) rX) ∧
      (∀ k, matVec K (trajectory (fun z ↦ fOpen z (matVec K z)) x k) ∈
        hyperRect (-onesVec m) (onesVec m)) ∧
      Filter.Tendsto (trajectory (fun z ↦ fOpen z (matVec K z)) x) Filter.atTop (nhds 0) := by
  rcases mem_safeDOA_iff.mp hx with ⟨hsafe, hlim⟩
  have hmem : ∀ k, trajectory (fun z ↦ fOpen z (matVec K z)) x k ∈
      {z ∈ hyperRect (-rX) rX | matVec K z ∈ hyperRect (-onesVec m) (onesVec m)} := by
    intro k
    rw [← sublevelSet_closedLoopTheta_eq K hrX]
    exact hsafe k
  exact ⟨fun k ↦ (hmem k).1, fun k ↦ (hmem k).2, hlim⟩

/-! ### Section VII.A: Two-Machine Power System (`n = 2`) -/

/-- Euler-discretized state transition map $f \colon \mathbb{R}^2 \to \mathbb{R}^2$ of the
two-machine power system with sampling step $\Delta_t = 1 / 10$:
$$f(x) = \begin{pmatrix} x_1 + \frac{1}{10} x_2 \\
  x_2 - \frac{1}{10}\bigl(\frac{x_2}{2} + \sin(x_1 + \frac{\pi}{3}) - \sin(\frac{\pi}{3})\bigr)
\end{pmatrix}.$$ -/
noncomputable def twoMachineStep (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x.ofLp 0 + (1 / 10 : ℝ) * x.ofLp 1,
    x.ofLp 1 - (1 / 10 : ℝ) *
      (x.ofLp 1 / 2 + Real.sin (x.ofLp 0 + Real.pi / 3) - Real.sin (Real.pi / 3))]

/-- Definitional unfolding of `twoMachineStep`. -/
theorem twoMachineStep_def (x : EuclideanSpace ℝ (Fin 2)) :
    twoMachineStep x =
      WithLp.toLp 2 ![x.ofLp 0 + (1 / 10 : ℝ) * x.ofLp 1,
        x.ofLp 1 - (1 / 10 : ℝ) *
          (x.ofLp 1 / 2 + Real.sin (x.ofLp 0 + Real.pi / 3) - Real.sin (Real.pi / 3))] := by
  rfl

/-- First coordinate of `twoMachineStep x`. -/
@[simp, grind =]
theorem twoMachineStep_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (twoMachineStep x).ofLp 0 = x.ofLp 0 + (1 / 10 : ℝ) * x.ofLp 1 := by
  rfl

/-- Second coordinate of `twoMachineStep x`. -/
@[simp, grind =]
theorem twoMachineStep_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    (twoMachineStep x).ofLp 1 =
      x.ofLp 1 - (1 / 10 : ℝ) *
        (x.ofLp 1 / 2 + Real.sin (x.ofLp 0 + Real.pi / 3) - Real.sin (Real.pi / 3)) := by
  rfl

/-- State constraint vector radius $[1, 1/2]^\intercal$ of the two-machine power system. -/
noncomputable def twoMachineRadius : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1 / 2]

/-- Definitional unfolding of `twoMachineRadius`. -/
theorem twoMachineRadius_def :
    twoMachineRadius = WithLp.toLp 2 ![1, 1 / 2] := by
  rfl

/-- Every coordinate of `twoMachineRadius` is strictly positive. -/
theorem twoMachineRadius_pos (i : Fin 2) : 0 < twoMachineRadius.ofLp i := by
  fin_cases i <;> simp [twoMachineRadius_def]

/-- Safe state set $\mathcal{X} = [-[1, 1/2]^\intercal, [1, 1/2]^\intercal]$ of the two-machine
power system. -/
noncomputable def twoMachineSafeSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  hyperRect (-twoMachineRadius) twoMachineRadius

/-- Definitional unfolding of `twoMachineSafeSet`. -/
theorem twoMachineSafeSet_def :
    twoMachineSafeSet = hyperRect (-twoMachineRadius) twoMachineRadius := by
  rfl

/-- Sublevel gauge function $\theta(x) = \|\mathrm{diag}(1, 2) x\|_\infty$ representing the safe
set of the two-machine power system. -/
noncomputable def twoMachineTheta (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  linftyVecNorm (matVec (Matrix.diagonal ![1, 2]) x)

/-- Definitional unfolding of `twoMachineTheta`. -/
theorem twoMachineTheta_def (x : EuclideanSpace ℝ (Fin 2)) :
    twoMachineTheta x = linftyVecNorm (matVec (Matrix.diagonal ![1, 2]) x) := by
  rfl

/-- Exact Jacobian matrix $Df(0) = \begin{pmatrix} 1 & 1/10 \\ -1/20 & 19/20 \end{pmatrix}$ of
`twoMachineStep` at the origin. -/
noncomputable def twoMachineJacobian : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1 / 10], ![-1 / 20, 19 / 20]]

/-- Definitional unfolding of `twoMachineJacobian`. -/
theorem twoMachineJacobian_def :
    twoMachineJacobian = Matrix.of ![![1, 1 / 10], ![-1 / 20, 19 / 20]] := by
  rfl

/-- Numerical Lyapunov matrix
$P = \begin{pmatrix} 21.9377 & 10.8408 \\ 10.8408 & 33.6321 \end{pmatrix}$ for the two-machine
power system. -/
noncomputable def twoMachineP : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![219377 / 10000, 108408 / 10000], ![108408 / 10000, 336321 / 10000]]

/-- Definitional unfolding of `twoMachineP`. -/
theorem twoMachineP_def :
    twoMachineP =
      Matrix.of ![![219377 / 10000, 108408 / 10000], ![108408 / 10000, 336321 / 10000]] := by
  rfl

/-- Quadratic Lyapunov level threshold $c = 2.9345$ for the two-machine power system. -/
noncomputable def twoMachineC : ℝ := 29345 / 10000

/-- Definitional unfolding of `twoMachineC`. -/
theorem twoMachineC_def : twoMachineC = 29345 / 10000 := by
  rfl

/-- Normalized quadratic Lyapunov function $v(x) = (x^\intercal P x) / c$ defining the initial
ellipsoidal safe region-of-attraction candidate $\mathcal{V} = \{x \mid v(x) \le 1\}$ for the
two-machine power system. -/
noncomputable def twoMachineV (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  quadForm twoMachineP x / twoMachineC

/-- Definitional unfolding of `twoMachineV`. -/
theorem twoMachineV_def (x : EuclideanSpace ℝ (Fin 2)) :
    twoMachineV x = quadForm twoMachineP x / twoMachineC := by
  rfl

/-- First benchmark initial state $x_0^{(1)} = [1, -1/5]^\intercal$ of the two-machine system. -/
noncomputable def twoMachineInit1 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, -1 / 5]

/-- Definitional unfolding of `twoMachineInit1`. -/
theorem twoMachineInit1_def :
    twoMachineInit1 = WithLp.toLp 2 ![1, -1 / 5] := by
  rfl

/-- Second benchmark initial state $x_0^{(2)} = [-1/5, 1/2]^\intercal$ of the two-machine
system. -/
noncomputable def twoMachineInit2 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-1 / 5, 1 / 2]

/-- Definitional unfolding of `twoMachineInit2`. -/
theorem twoMachineInit2_def :
    twoMachineInit2 = WithLp.toLp 2 ![-1 / 5, 1 / 2] := by
  rfl

/-- Third benchmark initial state $x_0^{(3)} = [-1, 0]^\intercal$ of the two-machine system. -/
def twoMachineInit3 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-1, 0]

/-- Definitional unfolding of `twoMachineInit3`. -/
theorem twoMachineInit3_def :
    twoMachineInit3 = WithLp.toLp 2 ![-1, 0] := by
  rfl

/-- Exact $1$-sublevel set representation $\mathcal{X} = \Psi(\theta, 1)$ for the two-machine
power system. -/
theorem twoMachineSafeSet_eq_sublevelSet :
    twoMachineSafeSet = sublevelSet twoMachineTheta 1 := by
  ext x
  rw [twoMachineSafeSet_def, mem_hyperRect_symm_iff_abs_le, mem_sublevelSet_iff,
    twoMachineTheta_def, linftyVecNorm_le_iff zero_le_one, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [twoMachineRadius_def, ofLp_matVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.diagonal_apply]
  constructor <;> rintro ⟨h0, h1⟩
  · refine ⟨by simpa using h0, ?_⟩
    have h1' : |2 * x.ofLp 1| ≤ 1 := by
      rw [abs_mul, abs_of_pos zero_lt_two]
      linarith [show |x.ofLp 1| ≤ 1 / 2 from by simpa using h1]
    simpa using h1'
  · refine ⟨by simpa using h0, ?_⟩
    have h1' : |2 * x.ofLp 1| ≤ 1 := by simpa using h1
    rw [abs_mul, abs_of_pos zero_lt_two] at h1'
    change |x.ofLp 1| ≤ 1 / 2
    linarith

/-- The origin is an equilibrium point of `twoMachineStep`. -/
@[simp]
theorem twoMachineStep_zero : twoMachineStep 0 = 0 := by
  ext i
  fin_cases i <;> simp [twoMachineStep_def]

/-- Compactness of `twoMachineSafeSet`. -/
theorem isCompact_twoMachineSafeSet : IsCompact twoMachineSafeSet :=
  isCompact_hyperRect _ _

/-- The origin lies in the topological interior of `twoMachineSafeSet`. -/
theorem zero_mem_interior_twoMachineSafeSet :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior twoMachineSafeSet :=
  zero_mem_interior_hyperRect_symm twoMachineRadius_pos

/-- `twoMachineStep` is twice continuously differentiable on $\mathbb{R}^2$. -/
theorem contDiff_twoMachineStep : ContDiff ℝ 2 twoMachineStep := by
  refine contDiff_euclidean_of_coords fun i ↦ ?_
  have hc0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hc1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  fin_cases i
  · exact hc0.add (contDiff_const.mul hc1)
  · exact hc1.sub (contDiff_const.mul
      (((hc1.div_const 2).add (Real.contDiff_sin.comp (hc0.add contDiff_const))).sub
        contDiff_const))

/-- Fréchet derivative of `twoMachineStep` at the origin is given by `twoMachineJacobian`
(using $\cos(\pi / 3) = 1 / 2$). -/
theorem hasFDerivAt_twoMachineStep_zero :
    HasFDerivAt twoMachineStep (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) twoMachineJacobian)
      0 := by
  refine hasFDerivAt_euclidean_of_coords ?_
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hp0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) p0 0 := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) p1 0 := p1.hasFDerivAt
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · refine (hp0.add (hp1.const_mul (1 / 10 : ℝ))).congr_fderiv ?_
    ext v
    simp [Fin.sum_univ_two, twoMachineJacobian_def, p0, p1]
  · have hsin : HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (x.ofLp 0 + Real.pi / 3))
        ((Real.cos ((0 : ℝ) + Real.pi / 3)) • p0) 0 := by
      simpa using! (hp0.add_const (Real.pi / 3)).sin
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (twoMachineStep x).ofLp 1) =
        fun x ↦ x.ofLp 1 - (1 / 10 : ℝ) *
          ((1 / 2 : ℝ) * x.ofLp 1 + Real.sin (x.ofLp 0 + Real.pi / 3) -
            Real.sin (Real.pi / 3)) := by
      ext x
      simp [twoMachineStep_def]
      ring
    rw [hfun]
    have hinner :=
      ((((hp1.const_mul (1 / 2 : ℝ)).add hsin).sub_const (Real.sin (Real.pi / 3)))).const_mul
        (1 / 10 : ℝ)
    refine (hp1.sub hinner).congr_fderiv ?_
    ext v
    simp [Fin.sum_univ_two, twoMachineJacobian_def, Real.cos_pi_div_three, p0, p1]
    ring

/-- Symmetry of `twoMachineP`. -/
theorem isSymm_twoMachineP : twoMachineP.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoMachineP_def]

/-- Positive definiteness of `twoMachineP` via exact rational $\mathrm{LDL}^\intercal$ completion
of squares. -/
theorem posDef_twoMachineP : twoMachineP.PosDef := by
  refine posDef_of_ldl_two isSymm_twoMachineP
    (219377 / 10000) (62028797553 / 2193770000) (108408 / 219377)
    (by norm_num) (by norm_num) (fun x₀ x₁ ↦ ?_)
  dsimp [twoMachineP]
  ring

/-- Positive definiteness of the discrete-time Stein residual
$P - Df(0)^\intercal P Df(0)$ for the two-machine power system. -/
theorem posDef_twoMachineStein :
    (twoMachineP - twoMachineJacobianᵀ * twoMachineP * twoMachineJacobian).PosDef := by
  have hSymm : (twoMachineP - twoMachineJacobianᵀ * twoMachineP * twoMachineJacobian).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, isSymm_twoMachineP.eq, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, isSymm_twoMachineP.eq, Matrix.mul_assoc]
  refine posDef_of_ldl_two hSymm
    (3999999 / 4000000) (4000001999993 / 3999999000000) (-5 / 3999999)
    (by norm_num) (by norm_num) (fun x₀ x₁ ↦ ?_)
  simp only [twoMachineP_def, twoMachineJacobian_def, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Every complex eigenvalue of `twoMachineJacobian` lies strictly inside the open unit disk. -/
theorem hasUnitDiskSpectrum_twoMachineJacobian : HasUnitDiskSpectrum twoMachineJacobian :=
  hasUnitDiskSpectrum_of_posDef_discreteLyapunov posDef_twoMachineP posDef_twoMachineStein

/-- Inclusion $\mathcal{V} = \{x \mid v(x) \le 1\} \subseteq \mathcal{X}$ of the ellipsoidal
sublevel set inside the safe box of the two-machine power system. -/
theorem sublevelSet_twoMachineV_subset_safeSet :
    sublevelSet twoMachineV 1 ⊆ twoMachineSafeSet := by
  intro x hx
  rw [mem_sublevelSet_iff, twoMachineV_def, twoMachineC_def,
    div_le_one (by norm_num : (0 : ℝ) < 29345 / 10000), quadForm_eq_dotProduct] at hx
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, twoMachineP_def, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx
  rw [twoMachineSafeSet_def, mem_hyperRect_symm_iff_abs_le, Fin.forall_fin_two]
  simp only [twoMachineRadius_def]
  have hx0_sq : (x.ofLp 0) ^ 2 ≤ 1 ^ 2 := by
    have hdecomp :
        x.ofLp 0 * (219377 / 10000 * x.ofLp 0 + 108408 / 10000 * x.ofLp 1) +
          x.ofLp 1 * (108408 / 10000 * x.ofLp 0 + 336321 / 10000 * x.ofLp 1) =
        (62028797553 / 3363210000) * (x.ofLp 0) ^ 2 +
          (336321 / 10000) * (x.ofLp 1 + 108408 / 336321 * x.ofLp 0) ^ 2 := by ring
    have hsq_nonneg : 0 ≤ (x.ofLp 1 + 108408 / 336321 * x.ofLp 0) ^ 2 := sq_nonneg _
    nlinarith
  have hx1_sq : (x.ofLp 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have hdecomp :
        x.ofLp 0 * (219377 / 10000 * x.ofLp 0 + 108408 / 10000 * x.ofLp 1) +
          x.ofLp 1 * (108408 / 10000 * x.ofLp 0 + 336321 / 10000 * x.ofLp 1) =
        (219377 / 10000) * (x.ofLp 0 + 108408 / 219377 * x.ofLp 1) ^ 2 +
          (62028797553 / 2193770000) * (x.ofLp 1) ^ 2 := by ring
    have hsq_nonneg : 0 ≤ (x.ofLp 0 + 108408 / 219377 * x.ofLp 1) ^ 2 := sq_nonneg _
    nlinarith
  refine ⟨?_, ?_⟩
  · change |x.ofLp 0| ≤ 1
    exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rwa [sq_abs])
  · change |x.ofLp 1| ≤ 1 / 2
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by rwa [sq_abs])

/-- Membership $x_0^{(1)} \in \mathcal{X}$ for the two-machine power system. -/
theorem twoMachineInit1_mem : twoMachineInit1 ∈ twoMachineSafeSet := by
  rw [twoMachineSafeSet_def, mem_hyperRect_symm_iff_abs_le, Fin.forall_fin_two]
  simp only [twoMachineInit1, twoMachineRadius_def]
  constructor <;> norm_num

/-- Membership $x_0^{(2)} \in \mathcal{X}$ for the two-machine power system. -/
theorem twoMachineInit2_mem : twoMachineInit2 ∈ twoMachineSafeSet := by
  rw [twoMachineSafeSet_def, mem_hyperRect_symm_iff_abs_le, Fin.forall_fin_two]
  simp only [twoMachineInit2, twoMachineRadius_def]
  constructor <;> norm_num

/-- Membership $x_0^{(3)} \in \mathcal{X}$ for the two-machine power system. -/
theorem twoMachineInit3_mem : twoMachineInit3 ∈ twoMachineSafeSet := by
  rw [twoMachineSafeSet_def, mem_hyperRect_symm_iff_abs_le, Fin.forall_fin_two]
  simp only [twoMachineInit3, twoMachineRadius_def]
  constructor <;> norm_num

/-! ### Section VII.B: Four-Dimensional Controlled Cart-Pole System (`n = 4`) -/

/-- Open-loop Euler-discretized dynamics $\tilde{f}(x, u)$ of the four-dimensional controlled
cart-pole system with sampling step $\Delta_t = 1 / 10$:
$$\tilde{f}(x, u) = \begin{pmatrix}
  x_1 + \frac{1}{10} x_2 \\
  x_2 + \frac{1}{10} u \\
  x_3 + \frac{1}{10} x_4 \\
  x_4 + \frac{1}{10}(\sin(x_3) - \cos(x_3) u)
\end{pmatrix}.$$ -/
noncomputable def cartPoleOpenLoop (x : EuclideanSpace ℝ (Fin 4)) (u : ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x.ofLp 0 + (1 / 10 : ℝ) * x.ofLp 1,
    x.ofLp 1 + (1 / 10 : ℝ) * u,
    x.ofLp 2 + (1 / 10 : ℝ) * x.ofLp 3,
    x.ofLp 3 + (1 / 10 : ℝ) * (Real.sin (x.ofLp 2) - Real.cos (x.ofLp 2) * u)]

/-- Definitional unfolding of `cartPoleOpenLoop`. -/
theorem cartPoleOpenLoop_def (x : EuclideanSpace ℝ (Fin 4)) (u : ℝ) :
    cartPoleOpenLoop x u =
      WithLp.toLp 2 ![x.ofLp 0 + (1 / 10 : ℝ) * x.ofLp 1,
        x.ofLp 1 + (1 / 10 : ℝ) * u,
        x.ofLp 2 + (1 / 10 : ℝ) * x.ofLp 3,
        x.ofLp 3 + (1 / 10 : ℝ) * (Real.sin (x.ofLp 2) - Real.cos (x.ofLp 2) * u)] := by
  rfl

/-- State constraint vector radius $R_{\tilde{\mathcal{X}}} = [1/10, 1/10, \pi/4, 1/10]^\intercal$
of the controlled cart-pole system. -/
noncomputable def cartPoleRadius : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![1 / 10, 1 / 10, Real.pi / 4, 1 / 10]

/-- Definitional unfolding of `cartPoleRadius`. -/
theorem cartPoleRadius_def :
    cartPoleRadius = WithLp.toLp 2 ![1 / 10, 1 / 10, Real.pi / 4, 1 / 10] := by
  rfl

/-- Every coordinate of `cartPoleRadius` is strictly positive. -/
theorem cartPoleRadius_pos (i : Fin 4) : 0 < cartPoleRadius.ofLp i := by
  fin_cases i
  · norm_num [cartPoleRadius_def]
  · norm_num [cartPoleRadius_def]
  · simp only [cartPoleRadius_def]
    exact div_pos Real.pi_pos (by norm_num)
  · norm_num [cartPoleRadius_def]

/-- Linear state-feedback gain matrix
$K = [1.6897, 6.2464, 11.3886, 11.4026] \in \mathbb{R}^{1 \times 4}$ obtained from the
discrete-time algebraic Riccati equation for the cart-pole system. -/
noncomputable def cartPoleGain : Matrix (Fin 1) (Fin 4) ℝ :=
  Matrix.of ![![16897 / 10000, 62464 / 10000, 113886 / 10000, 114026 / 10000]]

/-- Definitional unfolding of `cartPoleGain`. -/
theorem cartPoleGain_def :
    cartPoleGain =
      Matrix.of ![![16897 / 10000, 62464 / 10000, 113886 / 10000, 114026 / 10000]] := by
  rfl

/-- Closed-loop autonomous transition map $f(x) = \tilde{f}(x, K x)$ of the feedback-stabilized
cart-pole system. -/
noncomputable def cartPoleClosedLoop (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  cartPoleOpenLoop x ((cartPoleGain *ᵥ x.ofLp) 0)

/-- Definitional unfolding of `cartPoleClosedLoop`. -/
theorem cartPoleClosedLoop_def (x : EuclideanSpace ℝ (Fin 4)) :
    cartPoleClosedLoop x = cartPoleOpenLoop x ((cartPoleGain *ᵥ x.ofLp) 0) := by
  rfl

/-- Closed-loop safe-set gauge function
$\theta(x) = \mathrm{closedLoopTheta}(K, R_{\tilde{\mathcal{X}}}, x)$ of the controlled cart-pole
system. -/
noncomputable def cartPoleTheta (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  closedLoopTheta cartPoleGain cartPoleRadius x

/-- Definitional unfolding of `cartPoleTheta`. -/
theorem cartPoleTheta_def (x : EuclideanSpace ℝ (Fin 4)) :
    cartPoleTheta x = closedLoopTheta cartPoleGain cartPoleRadius x := by
  rfl

/-- Closed-loop safe state-and-input constraint set $\mathcal{X} = \Psi(\theta, 1)$ of the
cart-pole system. -/
noncomputable def cartPoleSafeSet : Set (EuclideanSpace ℝ (Fin 4)) :=
  sublevelSet cartPoleTheta 1

/-- Definitional unfolding of `cartPoleSafeSet`. -/
theorem cartPoleSafeSet_def :
    cartPoleSafeSet = sublevelSet cartPoleTheta 1 := by
  rfl

/-- Exact Jacobian matrix $Df(0)$ of `cartPoleClosedLoop` at the origin. -/
noncomputable def cartPoleJacobian : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 1 / 10, 0, 0],
    ![16897 / 100000, 162464 / 100000, 113886 / 100000, 114026 / 100000],
    ![0, 0, 1, 1 / 10],
    ![-16897 / 100000, -62464 / 100000, -103886 / 100000, -14026 / 100000]]

/-- Definitional unfolding of `cartPoleJacobian`. -/
theorem cartPoleJacobian_def :
    cartPoleJacobian =
      Matrix.of ![![1, 1 / 10, 0, 0],
        ![16897 / 100000, 162464 / 100000, 113886 / 100000, 114026 / 100000],
        ![0, 0, 1, 1 / 10],
        ![-16897 / 100000, -62464 / 100000, -103886 / 100000, -14026 / 100000]] := by
  rfl

/-- Numerical $4 \times 4$ Lyapunov matrix $P$ for the closed-loop cart-pole system. -/
noncomputable def cartPoleP : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![356188 / 10000, 565630 / 10000, 600805 / 10000, 599877 / 10000],
    ![565630 / 10000, 1350700 / 10000, 1470047 / 10000, 1465897 / 10000],
    ![600805 / 10000, 1470047 / 10000, 1749002 / 10000, 1639973 / 10000],
    ![599877 / 10000, 1465897 / 10000, 1639973 / 10000, 1636202 / 10000]]

/-- Definitional unfolding of `cartPoleP`. -/
theorem cartPoleP_def :
    cartPoleP =
      Matrix.of ![![356188 / 10000, 565630 / 10000, 600805 / 10000, 599877 / 10000],
        ![565630 / 10000, 1350700 / 10000, 1470047 / 10000, 1465897 / 10000],
        ![600805 / 10000, 1470047 / 10000, 1749002 / 10000, 1639973 / 10000],
        ![599877 / 10000, 1465897 / 10000, 1639973 / 10000, 1636202 / 10000]] := by
  rfl

/-- Quadratic Lyapunov level threshold $c = 0.0312$ for the closed-loop cart-pole system. -/
noncomputable def cartPoleC : ℝ := 312 / 10000

/-- Definitional unfolding of `cartPoleC`. -/
theorem cartPoleC_def : cartPoleC = 312 / 10000 := by
  rfl

/-- Normalized quadratic Lyapunov function $v(x) = (x^\intercal P x) / c$ defining the initial
ellipsoidal safe region-of-attraction candidate $\mathcal{V} = \{x \mid v(x) \le 1\}$ for the
closed-loop cart-pole system. -/
noncomputable def cartPoleV (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  quadForm cartPoleP x / cartPoleC

/-- Definitional unfolding of `cartPoleV`. -/
theorem cartPoleV_def (x : EuclideanSpace ℝ (Fin 4)) :
    cartPoleV x = quadForm cartPoleP x / cartPoleC := by
  rfl

/-- First benchmark initial state $x_0^{(1)} = [1/10, -1/50, 0, 0]^\intercal$ of the cart-pole
system. -/
noncomputable def cartPoleInit1 : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![1 / 10, -1 / 50, 0, 0]

/-- Definitional unfolding of `cartPoleInit1`. -/
theorem cartPoleInit1_def :
    cartPoleInit1 = WithLp.toLp 2 ![1 / 10, -1 / 50, 0, 0] := by
  rfl

/-- Second benchmark initial state $x_0^{(2)} = [-1/20, -1/20, 0, 0]^\intercal$ of the cart-pole
system. -/
noncomputable def cartPoleInit2 : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![-1 / 20, -1 / 20, 0, 0]

/-- Definitional unfolding of `cartPoleInit2`. -/
theorem cartPoleInit2_def :
    cartPoleInit2 = WithLp.toLp 2 ![-1 / 20, -1 / 20, 0, 0] := by
  rfl

/-- The origin is an equilibrium point of `cartPoleClosedLoop`. -/
@[simp]
theorem cartPoleClosedLoop_zero : cartPoleClosedLoop 0 = 0 := by
  ext i
  fin_cases i <;> simp [cartPoleClosedLoop_def, cartPoleOpenLoop_def]

/-- Exact characterization of `cartPoleSafeSet` as the joint state-and-input constraint set
$\{x \in [-R_{\tilde{\mathcal{X}}}, R_{\tilde{\mathcal{X}}}] \mid K x \in [-1, 1]\}$. -/
theorem cartPoleSafeSet_eq_stateInputConstraints :
    cartPoleSafeSet =
      {x ∈ hyperRect (-cartPoleRadius) cartPoleRadius |
        matVec cartPoleGain x ∈ hyperRect (-onesVec 1) (onesVec 1)} :=
  sublevelSet_closedLoopTheta_eq cartPoleGain cartPoleRadius_pos

/-- Compactness of `cartPoleSafeSet`. -/
theorem isCompact_cartPoleSafeSet : IsCompact cartPoleSafeSet :=
  isCompact_sublevelSet_closedLoopTheta cartPoleGain cartPoleRadius_pos

/-- The origin lies in the topological interior of `cartPoleSafeSet`. -/
theorem zero_mem_interior_cartPoleSafeSet :
    (0 : EuclideanSpace ℝ (Fin 4)) ∈ interior cartPoleSafeSet :=
  zero_mem_interior_sublevelSet_closedLoopTheta cartPoleGain cartPoleRadius

/-- Trajectory convergence criterion for the closed-loop cart-pole system: any sequence
$y_k \in \mathcal{X}$ satisfying $\lim_{k \to \infty} \theta(y_k) = 0$ converges to the origin
$0_4$. -/
theorem tendsto_zero_of_cartPoleTheta_tendsto_zero {y : ℕ → EuclideanSpace ℝ (Fin 4)}
    (hy : ∀ k, y k ∈ cartPoleSafeSet)
    (hlim : Filter.Tendsto (fun k ↦ cartPoleTheta (y k)) Filter.atTop (nhds 0)) :
    Filter.Tendsto y Filter.atTop (nhds 0) :=
  tendsto_zero_of_closedLoopTheta_tendsto_zero cartPoleGain cartPoleRadius_pos hy hlim

/-- `cartPoleClosedLoop` is twice continuously differentiable on $\mathbb{R}^4$. -/
theorem contDiff_cartPoleClosedLoop : ContDiff ℝ 2 cartPoleClosedLoop := by
  refine contDiff_euclidean_of_coords fun i ↦ ?_
  have hc : ∀ j : Fin 4, ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 4) ↦ x.ofLp j) :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hu : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 4) ↦ (cartPoleGain *ᵥ x.ofLp) 0) := by
    have hlin : (fun x : EuclideanSpace ℝ (Fin 4) ↦ (cartPoleGain *ᵥ x.ofLp) 0) =
        fun x ↦ ∑ j : Fin 4, cartPoleGain 0 j * x.ofLp j := by
      ext x
      simp [Matrix.mulVec, dotProduct]
    rw [hlin]
    exact ContDiff.sum fun j _ ↦ contDiff_const.mul (hc j)
  fin_cases i
  · exact (hc 0).add (contDiff_const.mul (hc 1))
  · exact (hc 1).add (contDiff_const.mul hu)
  · exact (hc 2).add (contDiff_const.mul (hc 3))
  · exact (hc 3).add (contDiff_const.mul
      ((Real.contDiff_sin.comp (hc 2)).sub ((Real.contDiff_cos.comp (hc 2)).mul hu)))

/-- Fréchet derivative of `cartPoleClosedLoop` at the origin is given by `cartPoleJacobian`. -/
theorem hasFDerivAt_cartPoleClosedLoop_zero :
    HasFDerivAt cartPoleClosedLoop
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 4) cartPoleJacobian) 0 := by
  refine hasFDerivAt_euclidean_of_coords fun i ↦ ?_
  let p : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := fun j ↦ EuclideanSpace.proj (𝕜 := ℝ) j
  have hp : ∀ j : Fin 4, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ x.ofLp j) (p j) 0 :=
    fun j ↦ (p j).hasFDerivAt
  let uCLM : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := ∑ j : Fin 4, cartPoleGain 0 j • p j
  have hu : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ (cartPoleGain *ᵥ x.ofLp) 0)
      uCLM 0 := by
    have hlin : (fun x : EuclideanSpace ℝ (Fin 4) ↦ (cartPoleGain *ᵥ x.ofLp) 0) =
        fun x ↦ cartPoleGain 0 0 * x.ofLp 0 + cartPoleGain 0 1 * x.ofLp 1 +
          cartPoleGain 0 2 * x.ofLp 2 + cartPoleGain 0 3 * x.ofLp 3 := by
      ext x
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [hlin]
    refine (((((hp 0).const_mul (cartPoleGain 0 0)).add
      ((hp 1).const_mul (cartPoleGain 0 1))).add
      ((hp 2).const_mul (cartPoleGain 0 2))).add
      ((hp 3).const_mul (cartPoleGain 0 3))).congr_fderiv ?_
    ext v
    simp [Fin.sum_univ_four, uCLM]
  fin_cases i
  · refine ((hp 0).add ((hp 1).const_mul (1 / 10 : ℝ))).congr_fderiv ?_
    ext v
    simp [Fin.sum_univ_four, cartPoleJacobian_def, p]
  · refine ((hp 1).add (hu.const_mul (1 / 10 : ℝ))).congr_fderiv ?_
    ext v
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, Fin.sum_univ_four,
      cartPoleJacobian_def, cartPoleGain_def, uCLM, p, smul_eq_mul]
    norm_num
    ring
  · refine ((hp 2).add ((hp 3).const_mul (1 / 10 : ℝ))).congr_fderiv ?_
    ext v
    simp [Fin.sum_univ_four, cartPoleJacobian_def, p]
  · have hsin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.sin (x.ofLp 2))
        ((Real.cos 0) • p 2) 0 := by
      simpa using! (hp 2).sin
    have hcos : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.cos (x.ofLp 2))
        ((-Real.sin 0) • p 2) 0 := by
      simpa using! (hp 2).cos
    have hmul := hcos.fun_mul hu
    refine ((hp 3).add ((hsin.sub hmul).const_mul (1 / 10 : ℝ))).congr_fderiv ?_
    ext v
    simp only [add_apply, sub_apply, FunLike.coe_smul, Pi.smul_apply, Fin.sum_univ_four,
      cartPoleJacobian_def, cartPoleGain_def, Real.cos_zero, Real.sin_zero, uCLM, p, smul_eq_mul]
    norm_num
    ring

/-- Symmetry of `cartPoleP`. -/
theorem isSymm_cartPoleP : cartPoleP.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cartPoleP_def]

/-- Positive definiteness of `cartPoleP` via exact rational $\mathrm{LDL}^\intercal$ completion of
squares. -/
theorem posDef_cartPoleP : cartPoleP.PosDef := by
  refine posDef_of_ldl_four isSymm_cartPoleP
    (89047 / 2500)
    (1611658347 / 35618800)
    (5931947136041177 / 402914586750000)
    (18502601776633668697 / 5931947136041177000)
    (282815 / 178094)
    (600805 / 356188)
    (599877 / 356188)
    (91889884343 / 80582917350)
    (91413246563 / 80582917350)
    (1725042272078807 / 5931947136041177)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun x₀ x₁ x₂ x₃ ↦ ?_)
  norm_num [cartPoleP_def]
  ring

/-- Positive definiteness of the discrete-time Stein residual
$P - Df(0)^\intercal P Df(0)$ for the closed-loop cart-pole system via exact rational
$\mathrm{LDL}^\intercal$ completion of squares. -/
theorem posDef_cartPoleStein :
    (cartPoleP - cartPoleJacobianᵀ * cartPoleP * cartPoleJacobian).PosDef := by
  have hSymm : (cartPoleP - cartPoleJacobianᵀ * cartPoleP * cartPoleJacobian).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, isSymm_cartPoleP.eq, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, isSymm_cartPoleP.eq, Matrix.mul_assoc]
  refine posDef_of_ldl_four hSymm
    (25000125843807 / 25000000000000)
    (20004233338267894387 / 20000100675045600000)
    (3573165755572720727579501 / 3572184524690695426250000)
    (357326351293751475218379360519 / 357316575557272072757950100000)
    (894198884 / 25000125843807)
    (677152966 / 25000125843807)
    (40224806 / 25000125843807)
    (3507973642035637 / 14288738098762781705)
    (2741351989644896 / 14288738098762781705)
    (563274224336758005768 / 3573165755572720727579501)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun x₀ x₁ x₂ x₃ ↦ ?_)
  simp only [cartPoleP_def, cartPoleJacobian_def, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_four, Matrix.of_apply]
  norm_num
  ring

/-- Every complex eigenvalue of `cartPoleJacobian` lies strictly inside the open unit disk. -/
theorem hasUnitDiskSpectrum_cartPoleJacobian : HasUnitDiskSpectrum cartPoleJacobian :=
  hasUnitDiskSpectrum_of_posDef_discreteLyapunov posDef_cartPoleP posDef_cartPoleStein

/-- Membership $x_0^{(1)} \in \mathcal{X}$ for the closed-loop cart-pole system. -/
theorem cartPoleInit1_mem_safeSet : cartPoleInit1 ∈ cartPoleSafeSet := by
  rw [cartPoleSafeSet_eq_stateInputConstraints, Set.mem_sep_iff, mem_hyperRect_symm_iff_abs_le,
    mem_hyperRect_symm_iff_abs_le, Fin.forall_fin_one]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · norm_num [cartPoleInit1, cartPoleRadius_def]
    · norm_num [cartPoleInit1, cartPoleRadius_def]
    · simp only [cartPoleInit1, cartPoleRadius_def]
      have hpi : 0 ≤ Real.pi / 4 := div_nonneg Real.pi_pos.le (by norm_num)
      simpa using hpi
    · norm_num [cartPoleInit1, cartPoleRadius_def]
  · simp only [ofLp_matVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four, cartPoleGain_def,
      cartPoleInit1, onesVec_apply]
    norm_num

/-- Membership $x_0^{(2)} \in \mathcal{X}$ for the closed-loop cart-pole system. -/
theorem cartPoleInit2_mem_safeSet : cartPoleInit2 ∈ cartPoleSafeSet := by
  rw [cartPoleSafeSet_eq_stateInputConstraints, Set.mem_sep_iff, mem_hyperRect_symm_iff_abs_le,
    mem_hyperRect_symm_iff_abs_le, Fin.forall_fin_one]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · norm_num [cartPoleInit2, cartPoleRadius_def]
    · norm_num [cartPoleInit2, cartPoleRadius_def]
    · simp only [cartPoleInit2, cartPoleRadius_def]
      have hpi : 0 ≤ Real.pi / 4 := div_nonneg Real.pi_pos.le (by norm_num)
      simpa using hpi
    · norm_num [cartPoleInit2, cartPoleRadius_def]
  · simp only [ofLp_matVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four, cartPoleGain_def,
      cartPoleInit2, onesVec_apply]
    norm_num

/-! ### Exact Trajectory Exit and `k = 60` Exclusion of `cartPoleInit2` -/

private theorem trajectory_cartPoleInit2_one :
    trajectory cartPoleClosedLoop cartPoleInit2 1 =
      WithLp.toLp 2 ![-11 / 200, -179361 / 2000000, 0, 79361 / 2000000] := by
  ext i
  fin_cases i <;>
    simp only [trajectory_succ, trajectory_zero, cartPoleClosedLoop_def, cartPoleOpenLoop_def,
      cartPoleGain_def, cartPoleInit2, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Fin.isValue] <;>
    norm_num

private theorem trajectory_cartPoleInit2_two_coord_one :
    (trajectory cartPoleClosedLoop cartPoleInit2 2).ofLp 1 = -10974579059 / 100000000000 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, trajectory_succ, trajectory_cartPoleInit2_one]
  simp only [cartPoleClosedLoop_def, cartPoleOpenLoop_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, cartPoleGain_def]
  norm_num

/-- At discrete time step $k = 2$, the closed-loop cart-pole trajectory starting from
`cartPoleInit2` satisfies $\theta(\varphi_{x_0^{(2)}}(2)) > 1$ because its cart velocity coordinate
exceeds the $1/10$ safe bound in magnitude ($|-0.10974579059| > 0.1$). -/
theorem cartPoleTheta_trajectory_init2_two_gt_one :
    1 < cartPoleTheta (trajectory cartPoleClosedLoop cartPoleInit2 2) := by
  let y := trajectory cartPoleClosedLoop cartPoleInit2 2
  have hy1 : y.ofLp 1 = -10974579059 / 100000000000 := trajectory_cartPoleInit2_two_coord_one
  have hr1 : cartPoleRadius.ofLp 1 = 1 / 10 := by simp [cartPoleRadius_def]
  calc (1 : ℝ)
      < |(cartPoleRadius.ofLp 1)⁻¹ * y.ofLp 1| := by
        rw [hr1, hy1]
        norm_num
    _ = |(matVec (stackedConstraintMat cartPoleGain cartPoleRadius) y).ofLp (Fin.natAdd 1 1)| := by
        rw [matVec_stackedConstraintMat_natAdd]
    _ ≤ cartPoleTheta y :=
        abs_coord_le_linftyVecNorm
          (matVec (stackedConstraintMat cartPoleGain cartPoleRadius) y) (Fin.natAdd 1 1)

/-- At step $k = 2$, the closed-loop trajectory starting from `cartPoleInit2` exits
`cartPoleSafeSet`. -/
theorem trajectory_cartPoleInit2_two_notMem_safeSet :
    trajectory cartPoleClosedLoop cartPoleInit2 2 ∉ cartPoleSafeSet := by
  rw [cartPoleSafeSet_def, mem_sublevelSet_iff]
  exact not_le_of_gt cartPoleTheta_trajectory_init2_two_gt_one

/-- `cartPoleInit2` does not belong to the safe domain of attraction
`safeDOA cartPoleClosedLoop cartPoleSafeSet`. -/
theorem cartPoleInit2_notMem_safeDOA :
    cartPoleInit2 ∉ safeDOA cartPoleClosedLoop cartPoleSafeSet := by
  intro hmem
  exact trajectory_cartPoleInit2_two_notMem_safeSet ((mem_safeDOA_iff.mp hmem).1 2)

/-- Forward rollout evaluation `evalVkAlgo` at $k = 60$ strictly exceeds $1$ on `cartPoleInit2`. -/
theorem evalVkAlgo_cartPoleInit2_60_gt_one :
    1 < evalVkAlgo cartPoleTheta cartPoleV cartPoleClosedLoop 60 cartPoleInit2 := by
  rw [evalVkAlgo_eq_implicitLevel]
  exact cartPoleTheta_trajectory_init2_two_gt_one.trans_le
    (theta_trajectory_le_implicitLevel (by norm_num : 2 < 60))

/-- Exclusion $x_0^{(2)} \notin \mathcal{V}_{60}$ certified by the $60$-step safe region of
attraction `iterativeSafeROA`. -/
theorem cartPoleInit2_notMem_iterativeSafeROA_60 :
    cartPoleInit2 ∉
      iterativeSafeROA cartPoleClosedLoop cartPoleSafeSet (sublevelSet cartPoleV 1) 60 := by
  rw [iterativeSafeROA_eq_sublevelSet cartPoleSafeSet_def rfl 60, mem_sublevelSet_iff,
    ← evalVkAlgo_eq_implicitLevel]
  exact not_le_of_gt evalVkAlgo_cartPoleInit2_60_gt_one

end Papers.arxiv_2409_10657
