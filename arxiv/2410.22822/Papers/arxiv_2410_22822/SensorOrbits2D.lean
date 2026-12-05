module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangting Yu, Shiwei Lan, Kookjin Lee, Alex
   Mahalov, "The Reconstruction of the Space-Dependent Thermal Conductivity from Sparse
   Temperature Measurements", arXiv:2410.22822, https://arxiv.org/abs/2410.22822. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.AddCircle.Defs
public import Papers.arxiv_2410_22822.SemiDiscrete1D

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# 2D Torus Semi-Discretization, Curve Obstruction, and Four-Sensor Orbits

This module formalizes the two-dimensional periodic heat equation spatial semi-discretization
from Section 2.3 and the sensor trajectory design and geometric obstructions from Section 3.1 of
Yu, Lan, Lee, and Mahalov (`arXiv:2410.22822v1`):

* The 5-point periodic finite-difference stiffness matrix $A(a)$ on $\mathbb{T}^2 =
  \mathbb{R}^2 / \mathbb{Z}^2$ (`stiffnessMatrix2D`), its exact stencil action
  (`stiffnessMatrix2D_mulVec`), symmetry (`stiffnessMatrix2D_isHermitian`), zero row-sum
  (`stiffnessMatrix2D_mulVec_ones`), and discrete integration by parts / negative
  semi-definiteness (`stiffnessMatrix2D_dotProduct_mulVec`,
  `stiffnessMatrix2D_dotProduct_mulVec_nonpos`).
* The 2D Duhamel ODE solver (`duhamelSolver2D`, `duhamelSolver2D_zero`,
  `duhamelSolver2D_hasDerivAt`), 2D Manhattan circle-distance nearest-neighbor extraction
  (`nearestGridIndex2D`, `extract2D`), and 2D least-squares data-misfit functional
  (`leastSquaresLoss2D`).
* Constant-speed ergodic 1D sensor motion on $\mathbb{T}$ (`sensor1D`, `sensor1D_periodic`,
  `sensor1D_surj_Icc`).
* The Lebesgue measure-zero obstruction for Lipschitz trajectories in $\mathbb{R}^2$
  (`lipschitz_curve_volume_zero`) and non-surjectivity onto $[0, 1]^2$
  (`lipschitz_curve_not_surj_unitSquare`).
* The four concentric counterclockwise square sensor orbits on $[0, 1]^2$ (`squareOrbit`,
  `orbitSideLength`, `orbitCycles`, `fourSensorOrbit`), their continuity, initial corners,
  exact periodicity at $t = 1$, confinement to $[0, 1]^2$, and pairwise disjointness.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_22822

open scoped Matrix NNReal

/-! ### 2D Periodic Stiffness Matrix and Duhamel Solver -/

/-- The $J^2 \times J^2$ periodic 5-point finite-difference stiffness matrix $A(a)$ discretizing
$\nabla \cdot (a(x, y) \nabla u)$ on the uniform $J \times J$ torus grid `Fin J × Fin J`. -/
def stiffnessMatrix2D {J : ℕ} [NeZero J] (a : Fin J × Fin J → ℝ) :
    Matrix (Fin J × Fin J) (Fin J × Fin J) ℝ :=
  Matrix.of fun p q ↦
    (1 / (gridStep J) ^ 2) *
      ((if q = (p.1 + 1, p.2) then a p else 0) +
        (if q = (p.1 - 1, p.2) then a (p.1 - 1, p.2) else 0) +
        (if q = (p.1, p.2 + 1) then a p else 0) +
        (if q = (p.1, p.2 - 1) then a (p.1, p.2 - 1) else 0) -
        (if q = p then 2 * a p + a (p.1 - 1, p.2) + a (p.1, p.2 - 1) else 0))

/-- Entrywise evaluation of `stiffnessMatrix2D`. -/
@[simp]
theorem stiffnessMatrix2D_apply {J : ℕ} [NeZero J] (a : Fin J × Fin J → ℝ)
    (p q : Fin J × Fin J) :
    stiffnessMatrix2D a p q =
      (1 / (gridStep J) ^ 2) *
        ((if q = (p.1 + 1, p.2) then a p else 0) +
          (if q = (p.1 - 1, p.2) then a (p.1 - 1, p.2) else 0) +
          (if q = (p.1, p.2 + 1) then a p else 0) +
          (if q = (p.1, p.2 - 1) then a (p.1, p.2 - 1) else 0) -
          (if q = p then 2 * a p + a (p.1 - 1, p.2) + a (p.1, p.2 - 1) else 0)) := by rfl

/-- Unapplied definitional equation for `stiffnessMatrix2D`. -/
theorem stiffnessMatrix2D_def {J : ℕ} [NeZero J] (a : Fin J × Fin J → ℝ) :
    stiffnessMatrix2D a =
      Matrix.of fun p q ↦
        (1 / (gridStep J) ^ 2) *
          ((if q = (p.1 + 1, p.2) then a p else 0) +
            (if q = (p.1 - 1, p.2) then a (p.1 - 1, p.2) else 0) +
            (if q = (p.1, p.2 + 1) then a p else 0) +
            (if q = (p.1, p.2 - 1) then a (p.1, p.2 - 1) else 0) -
            (if q = p then 2 * a p + a (p.1 - 1, p.2) + a (p.1, p.2 - 1) else 0)) := by rfl

/-- Action of the 2D periodic stiffness matrix on a grid vector `U : Fin J × Fin J → ℝ`. -/
theorem stiffnessMatrix2D_mulVec {J : ℕ} [NeZero J] (a U : Fin J × Fin J → ℝ) (i j : Fin J) :
    ((stiffnessMatrix2D a).mulVec U) (i, j) =
      (1 / (gridStep J) ^ 2) *
        (a (i, j) * U (i + 1, j) + a (i - 1, j) * U (i - 1, j) +
          a (i, j) * U (i, j + 1) + a (i, j - 1) * U (i, j - 1) -
          (2 * a (i, j) + a (i - 1, j) + a (i, j - 1)) * U (i, j)) := by
  simp only [Matrix.mulVec, dotProduct, stiffnessMatrix2D_apply, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  have h1 : ∀ q : Fin J × Fin J,
      ((if q = (i + 1, j) then a (i, j) else 0) +
          (if q = (i - 1, j) then a (i - 1, j) else 0) +
          (if q = (i, j + 1) then a (i, j) else 0) +
          (if q = (i, j - 1) then a (i, j - 1) else 0) -
          (if q = (i, j) then 2 * a (i, j) + a (i - 1, j) + a (i, j - 1) else 0)) * U q =
        (if q = (i + 1, j) then a (i, j) * U q else 0) +
          (if q = (i - 1, j) then a (i - 1, j) * U q else 0) +
          (if q = (i, j + 1) then a (i, j) * U q else 0) +
          (if q = (i, j - 1) then a (i, j - 1) * U q else 0) -
          (if q = (i, j) then
            (2 * a (i, j) + a (i - 1, j) + a (i, j - 1)) * U q else 0) := by
    intro q
    split_ifs <;> ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ]
  simp only [ite_true]

/-- Symmetry (Hermitian property over $\mathbb{R}$) of the 2D periodic stiffness matrix $A(a)$. -/
theorem stiffnessMatrix2D_isHermitian {J : ℕ} [NeZero J] (a : Fin J × Fin J → ℝ) :
    (stiffnessMatrix2D a).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, star_trivial, stiffnessMatrix2D_apply]
  congr 1
  have h1 : (if p = (q.1 + 1, q.2) then a q else 0) =
      if q = (p.1 - 1, p.2) then a (p.1 - 1, p.2) else 0 := by
    by_cases hpq : p = (q.1 + 1, q.2)
    · have hqp : q = (p.1 - 1, p.2) := by
        rcases p with ⟨p₁, p₂⟩
        rcases q with ⟨q₁, q₂⟩
        cases hpq
        ext <;> simp
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpq h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hqp h), hqp]
    · have hqp : q ≠ (p.1 - 1, p.2) := by
        intro h
        apply hpq
        rcases p with ⟨p₁, p₂⟩
        rcases q with ⟨q₁, q₂⟩
        cases h
        ext <;> simp
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpq),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hqp)]
  have h2 : (if p = (q.1 - 1, q.2) then a (q.1 - 1, q.2) else 0) =
      if q = (p.1 + 1, p.2) then a p else 0 := by
    by_cases hqp : q = (p.1 + 1, p.2)
    · have hpq : p = (q.1 - 1, q.2) := by
        rcases p with ⟨p₁, p₂⟩
        rcases q with ⟨q₁, q₂⟩
        cases hqp
        ext <;> simp
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpq h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hqp h), hpq]
    · have hpq : p ≠ (q.1 - 1, q.2) := by
        intro h
        apply hqp
        rcases p with ⟨p₁, p₂⟩
        rcases q with ⟨q₁, q₂⟩
        cases h
        ext <;> simp
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpq),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hqp)]
  have h3 : (if p = (q.1, q.2 + 1) then a q else 0) =
      if q = (p.1, p.2 - 1) then a (p.1, p.2 - 1) else 0 := by
    by_cases hpq : p = (q.1, q.2 + 1)
    · have hqp : q = (p.1, p.2 - 1) := by
        rcases p with ⟨p₁, p₂⟩
        rcases q with ⟨q₁, q₂⟩
        cases hpq
        ext <;> simp
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpq h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hqp h), hqp]
    · have hqp : q ≠ (p.1, p.2 - 1) := by
        intro h
        apply hpq
        rcases p with ⟨p₁, p₂⟩
        rcases q with ⟨q₁, q₂⟩
        cases h
        ext <;> simp
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpq),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hqp)]
  have h4 : (if p = (q.1, q.2 - 1) then a (q.1, q.2 - 1) else 0) =
      if q = (p.1, p.2 + 1) then a p else 0 := by
    by_cases hqp : q = (p.1, p.2 + 1)
    · have hpq : p = (q.1, q.2 - 1) := by
        rcases p with ⟨p₁, p₂⟩
        rcases q with ⟨q₁, q₂⟩
        cases hqp
        ext <;> simp
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpq h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hqp h), hpq]
    · have hpq : p ≠ (q.1, q.2 - 1) := by
        intro h
        apply hqp
        rcases p with ⟨p₁, p₂⟩
        rcases q with ⟨q₁, q₂⟩
        cases h
        ext <;> simp
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpq),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hqp)]
  have h5 : (if p = q then 2 * a q + a (q.1 - 1, q.2) + a (q.1, q.2 - 1) else 0) =
      if q = p then 2 * a p + a (p.1 - 1, p.2) + a (p.1, p.2 - 1) else 0 := by
    by_cases hpq : p = q
    · subst hpq
      rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpq),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hpq))]
  linarith

/-- Every row of the 2D stiffness matrix sums to zero: $A(a)\mathbf{1} = 0$. -/
theorem stiffnessMatrix2D_mulVec_ones {J : ℕ} [NeZero J] (a : Fin J × Fin J → ℝ) :
    (stiffnessMatrix2D a).mulVec (fun _ ↦ 1) = 0 := by
  ext ⟨i, j⟩
  rw [stiffnessMatrix2D_mulVec]
  simp only [Pi.zero_apply, mul_one]
  ring

/-- Discrete integration by parts on the 2D periodic grid:
$U^\top A(a) U = -\Delta x^{-2} \sum_{p} \bigl(a_p (U_{p_1+1, p_2} - U_p)^2 +
a_p (U_{p_1, p_2+1} - U_p)^2\bigr)$. -/
theorem stiffnessMatrix2D_dotProduct_mulVec {J : ℕ} [NeZero J]
    (a U : Fin J × Fin J → ℝ) :
    dotProduct U ((stiffnessMatrix2D a).mulVec U) =
      -(1 / (gridStep J) ^ 2) *
        ∑ p : Fin J × Fin J,
          (a p * (U (p.1 + 1, p.2) - U p) ^ 2 + a p * (U (p.1, p.2 + 1) - U p) ^ 2) := by
  have hmul : ∀ p : Fin J × Fin J,
      ((stiffnessMatrix2D a).mulVec U) p =
        (1 / (gridStep J) ^ 2) *
          (a p * (U (p.1 + 1, p.2) - U p) -
              a (p.1 - 1, p.2) * (U p - U (p.1 - 1, p.2)) +
            (a p * (U (p.1, p.2 + 1) - U p) -
              a (p.1, p.2 - 1) * (U p - U (p.1, p.2 - 1)))) := by
    intro ⟨i, j⟩
    rw [stiffnessMatrix2D_mulVec]
    ring
  simp only [dotProduct]
  simp_rw [hmul, mul_left_comm (U _) (1 / (gridStep J) ^ 2)]
  rw [← Finset.mul_sum]
  have hsplit :
      ∑ p : Fin J × Fin J,
        U p *
          (a p * (U (p.1 + 1, p.2) - U p) -
              a (p.1 - 1, p.2) * (U p - U (p.1 - 1, p.2)) +
            (a p * (U (p.1, p.2 + 1) - U p) -
              a (p.1, p.2 - 1) * (U p - U (p.1, p.2 - 1)))) =
      ((∑ p : Fin J × Fin J, U p * (a p * (U (p.1 + 1, p.2) - U p))) -
        (∑ p : Fin J × Fin J, U p * (a (p.1 - 1, p.2) * (U p - U (p.1 - 1, p.2))))) +
      ((∑ p : Fin J × Fin J, U p * (a p * (U (p.1, p.2 + 1) - U p))) -
        (∑ p : Fin J × Fin J, U p * (a (p.1, p.2 - 1) * (U p - U (p.1, p.2 - 1))))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [hsplit]
  have hshift1 :
      (∑ p : Fin J × Fin J, U p * (a (p.1 - 1, p.2) * (U p - U (p.1 - 1, p.2)))) =
        ∑ p : Fin J × Fin J, U (p.1 + 1, p.2) * (a p * (U (p.1 + 1, p.2) - U p)) := by
    refine (Fintype.sum_bijective (fun p : Fin J × Fin J ↦ (p.1 + 1, p.2))
      ((Equiv.addRight (1 : Fin J)).prodCongr (Equiv.refl (Fin J))).bijective
      (fun p ↦ U (p.1 + 1, p.2) * (a p * (U (p.1 + 1, p.2) - U p)))
      (fun p ↦ U p * (a (p.1 - 1, p.2) * (U p - U (p.1 - 1, p.2)))) fun ⟨i, j⟩ ↦ ?_).symm
    simp
  have hshift2 :
      (∑ p : Fin J × Fin J, U p * (a (p.1, p.2 - 1) * (U p - U (p.1, p.2 - 1)))) =
        ∑ p : Fin J × Fin J, U (p.1, p.2 + 1) * (a p * (U (p.1, p.2 + 1) - U p)) := by
    refine (Fintype.sum_bijective (fun p : Fin J × Fin J ↦ (p.1, p.2 + 1))
      ((Equiv.refl (Fin J)).prodCongr (Equiv.addRight (1 : Fin J))).bijective
      (fun p ↦ U (p.1, p.2 + 1) * (a p * (U (p.1, p.2 + 1) - U p)))
      (fun p ↦ U p * (a (p.1, p.2 - 1) * (U p - U (p.1, p.2 - 1)))) fun ⟨i, j⟩ ↦ ?_).symm
    simp
  rw [hshift1, hshift2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  have hterm :
      ∑ p : Fin J × Fin J,
        ((U p * (a p * (U (p.1 + 1, p.2) - U p)) -
            U (p.1 + 1, p.2) * (a p * (U (p.1 + 1, p.2) - U p))) +
          (U p * (a p * (U (p.1, p.2 + 1) - U p)) -
            U (p.1, p.2 + 1) * (a p * (U (p.1, p.2 + 1) - U p)))) =
      -∑ p : Fin J × Fin J,
        (a p * (U (p.1 + 1, p.2) - U p) ^ 2 + a p * (U (p.1, p.2 + 1) - U p) ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [hterm]
  ring

/-- Negative semi-definiteness of $A(a)$ for non-negative conductivity $a \ge 0$. -/
theorem stiffnessMatrix2D_dotProduct_mulVec_nonpos {J : ℕ} [NeZero J]
    {a : Fin J × Fin J → ℝ} (ha : ∀ p, 0 ≤ a p) (U : Fin J × Fin J → ℝ) :
    dotProduct U ((stiffnessMatrix2D a).mulVec U) ≤ 0 := by
  rw [stiffnessMatrix2D_dotProduct_mulVec]
  have hsum :
      0 ≤ ∑ p : Fin J × Fin J,
        (a p * (U (p.1 + 1, p.2) - U p) ^ 2 + a p * (U (p.1, p.2 + 1) - U p) ^ 2) :=
    Finset.sum_nonneg fun p _ ↦
      add_nonneg (mul_nonneg (ha p) (sq_nonneg _)) (mul_nonneg (ha p) (sq_nonneg _))
  have hcoeff : 0 ≤ 1 / (gridStep J) ^ 2 := by positivity
  nlinarith

/-- Duhamel's solution formula for the 2D semi-discrete forward ODE system
$\dot{\mathbf{U}}(t) = A(a)\mathbf{U}(t) + \mathbf{F}(t)$ with initial data $\mathbf{U}(0) =
\mathbf{U}_0$. -/
def duhamelSolver2D {J : ℕ} [NeZero J] (a U₀ : Fin J × Fin J → ℝ)
    (f : ℝ → Fin J × Fin J → ℝ) (t : ℝ) : Fin J × Fin J → ℝ :=
  (NormedSpace.exp (t • stiffnessMatrix2D a)).mulVec U₀ +
    ∫ τ in (0 : ℝ)..t, (NormedSpace.exp ((t - τ) • stiffnessMatrix2D a)).mulVec (f τ)

/-- Pointwise evaluation of `duhamelSolver2D`. -/
@[simp]
theorem duhamelSolver2D_apply {J : ℕ} [NeZero J] (a U₀ : Fin J × Fin J → ℝ)
    (f : ℝ → Fin J × Fin J → ℝ) (t : ℝ) :
    duhamelSolver2D a U₀ f t =
      (NormedSpace.exp (t • stiffnessMatrix2D a)).mulVec U₀ +
        ∫ τ in (0 : ℝ)..t, (NormedSpace.exp ((t - τ) • stiffnessMatrix2D a)).mulVec (f τ) := by
  rfl

/-- Unapplied definitional equation for `duhamelSolver2D`. -/
theorem duhamelSolver2D_def {J : ℕ} [NeZero J] (a U₀ : Fin J × Fin J → ℝ)
    (f : ℝ → Fin J × Fin J → ℝ) :
    duhamelSolver2D a U₀ f = fun t ↦
      (NormedSpace.exp (t • stiffnessMatrix2D a)).mulVec U₀ +
        ∫ τ in (0 : ℝ)..t, (NormedSpace.exp ((t - τ) • stiffnessMatrix2D a)).mulVec (f τ) := by
  rfl

/-- Initial condition at $t = 0$ for `duhamelSolver2D`. -/
theorem duhamelSolver2D_zero {J : ℕ} [NeZero J] (a U₀ : Fin J × Fin J → ℝ)
    (f : ℝ → Fin J × Fin J → ℝ) :
    duhamelSolver2D a U₀ f 0 = U₀ := by
  simp [duhamelSolver2D_apply]

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra in
/-- Helper: entrywise derivative of `s ↦ NormedSpace.exp (s • A) p q` on a finite index type. -/
private theorem hasDerivAt_matrix_exp_smul_entry_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (t : ℝ) (p q : ι) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) p q)
      ((A * NormedSpace.exp (t • A)) p q) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (A * NormedSpace.exp (t • A)) t :=
    hasDerivAt_exp_smul_const' A t
  let proj : Matrix ι ι ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M p q
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun M ↦ by
        rw [one_mul]
        exact Matrix.norm_apply_le_linfty_opNorm M p q
  exact proj.hasFDerivAt.comp_hasDerivAt t hd

/-- Helper: entrywise continuity of `s ↦ NormedSpace.exp (s • A) p q`. -/
private theorem continuous_matrix_exp_smul_entry_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (p q : ι) :
    Continuous (fun s : ℝ ↦ NormedSpace.exp (s • A) p q) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_matrix_exp_smul_entry_gen A t p q).continuousAt

/-- Helper: differentiating `s ↦ (NormedSpace.exp (s • A)).mulVec (v s)`. -/
private theorem hasDerivAt_exp_smul_mulVec_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {v : ℝ → ι → ℝ} {v' : ι → ℝ} {t : ℝ} (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ (NormedSpace.exp (s • A)).mulVec (v s))
      ((A * NormedSpace.exp (t • A)).mulVec (v t) +
        (NormedSpace.exp (t • A)).mulVec v') t := by
  rw [hasDerivAt_pi]
  intro p
  have hcoord :
      (fun s ↦ ((NormedSpace.exp (s • A)).mulVec (v s)) p) =
        fun s ↦ ∑ q : ι, NormedSpace.exp (s • A) p q * v s q := rfl
  rw [hcoord]
  have hsum :
      HasDerivAt (fun s ↦ ∑ q : ι, NormedSpace.exp (s • A) p q * v s q)
        (∑ q : ι,
          ((A * NormedSpace.exp (t • A)) p q * v t q +
            NormedSpace.exp (t • A) p q * v' q)) t := by
    refine HasDerivAt.fun_sum fun q _ ↦ ?_
    exact (hasDerivAt_matrix_exp_smul_entry_gen A t p q).mul ((hasDerivAt_pi.mp hv) q)
  convert hsum using 1
  simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

/-- Helper: continuity of `s ↦ (NormedSpace.exp (s • A)).mulVec (v s)`. -/
private theorem continuous_exp_smul_mulVec_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {v : ℝ → ι → ℝ} (hv : Continuous v) :
    Continuous (fun s ↦ (NormedSpace.exp (s • A)).mulVec (v s)) := by
  rw [continuous_pi_iff]
  intro p
  have hterm : ∀ q : ι, Continuous (fun s : ℝ ↦ NormedSpace.exp (s • A) p q * v s q) :=
    fun q ↦ (continuous_matrix_exp_smul_entry_gen A p q).mul ((continuous_apply q).comp hv)
  have hfinset : ∀ s : Finset ι,
      Continuous (fun r : ℝ ↦ ∑ q ∈ s, NormedSpace.exp (r • A) p q * v r q) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
    | @insert b s hb ih =>
      simp only [Finset.sum_insert hb]
      exact (hterm b).add ih
  exact hfinset Finset.univ

/-- Duhamel's formula solves the 2D semi-discrete forward ODE system
$\dot{\mathbf{U}}(t) = A(a)\mathbf{U}(t) + \mathbf{F}(t)$ for every continuous source
$\mathbf{F}$. -/
theorem duhamelSolver2D_hasDerivAt {J : ℕ} [NeZero J] (a U₀ : Fin J × Fin J → ℝ)
    {f : ℝ → Fin J × Fin J → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (duhamelSolver2D a U₀ f)
      ((stiffnessMatrix2D a).mulVec (duhamelSolver2D a U₀ f t) + f t) t := by
  let A := stiffnessMatrix2D a
  have hhom :
      HasDerivAt (fun s ↦ (NormedSpace.exp (s • A)).mulVec U₀)
        ((A * NormedSpace.exp (t • A)).mulVec U₀) t := by
    simpa using hasDerivAt_exp_smul_mulVec_gen A (hasDerivAt_const t U₀)
  let g : ℝ → Fin J × Fin J → ℝ := fun τ ↦ (NormedSpace.exp ((-τ) • A)).mulVec (f τ)
  have hg_cont : Continuous g := by
    have hneg : ∀ τ : ℝ, (-τ) • A = τ • (-A) := fun τ ↦ by rw [neg_smul, smul_neg]
    have hgeq : g = fun τ ↦ (NormedSpace.exp (τ • (-A))).mulVec (f τ) := by
      ext τ p
      simp [g, hneg]
    rw [hgeq]
    exact continuous_exp_smul_mulVec_gen (-A) hf
  let G : ℝ → Fin J × Fin J → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, g τ
  have hG_deriv : HasDerivAt G (g t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable 0 t)
      hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter
      hg_cont.continuousAt
  have hfactor : ∀ s : ℝ,
      (∫ τ in (0 : ℝ)..s, (NormedSpace.exp ((s - τ) • A)).mulVec (f τ)) =
        (NormedSpace.exp (s • A)).mulVec (G s) := by
    intro s
    have hcomm : ∀ τ : ℝ, Commute (s • A) ((-τ) • A) := fun τ ↦
      ((Commute.refl A).smul_left s).smul_right (-τ)
    have hint : ∀ τ : ℝ,
        (NormedSpace.exp ((s - τ) • A)).mulVec (f τ) =
          (NormedSpace.exp (s • A)).mulVecLin.toContinuousLinearMap (g τ) := by
      intro τ
      have hsub : (s - τ) • A = s • A + (-τ) • A := by
        rw [sub_eq_add_neg, add_smul]
      rw [hsub, Matrix.exp_add_of_commute _ _ (hcomm τ)]
      exact (Matrix.mulVec_mulVec (f τ) (NormedSpace.exp (s • A))
        (NormedSpace.exp ((-τ) • A))).symm
    simp_rw [hint]
    have hg_int : IntervalIntegrable g MeasureTheory.volume 0 s :=
      hg_cont.intervalIntegrable 0 s
    dsimp [G]
    simpa [Matrix.mulVecLin_apply] using
      (NormedSpace.exp (s • A)).mulVecLin.toContinuousLinearMap.intervalIntegral_comp_comm hg_int
  have hinhom :
      HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, (NormedSpace.exp ((s - τ) • A)).mulVec (f τ))
        ((A * NormedSpace.exp (t • A)).mulVec (G t) +
          (NormedSpace.exp (t • A)).mulVec (g t)) t := by
    have heq :
        (fun s ↦ ∫ τ in (0 : ℝ)..s, (NormedSpace.exp ((s - τ) • A)).mulVec (f τ)) =
          fun s ↦ (NormedSpace.exp (s • A)).mulVec (G s) := funext hfactor
    rw [heq]
    exact hasDerivAt_exp_smul_mulVec_gen A hG_deriv
  have hgt : (NormedSpace.exp (t • A)).mulVec (g t) = f t := by
    dsimp [g]
    rw [Matrix.mulVec_mulVec,
      ← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left t).smul_right (-t)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
  have hsum :
      HasDerivAt (duhamelSolver2D a U₀ f)
        ((A * NormedSpace.exp (t • A)).mulVec U₀ +
          ((A * NormedSpace.exp (t • A)).mulVec (G t) +
            (NormedSpace.exp (t • A)).mulVec (g t))) t := by
    rw [duhamelSolver2D_def]
    exact hhom.add hinhom
  convert hsum using 1
  rw [hgt, duhamelSolver2D_apply, hfactor t, Matrix.mulVec_add,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  abel

/-! ### 2D Nearest-Neighbor Grid Extraction and Least-Squares Loss -/

/-- Existence of a nearest grid point on $\mathbb{T}^2$ minimizing Manhattan circle distance. -/
theorem exists_nearestGridIndex2D (J : ℕ) [NeZero J] (pos : ℝ × ℝ) :
    ∃ p : Fin J × Fin J, ∀ p' : Fin J × Fin J,
      circleDist (gridPoint1D J p.1) pos.1 + circleDist (gridPoint1D J p.2) pos.2 ≤
        circleDist (gridPoint1D J p'.1) pos.1 + circleDist (gridPoint1D J p'.2) pos.2 := by
  have hne : (Finset.univ : Finset (Fin J × Fin J)).Nonempty :=
    ⟨(⟨0, NeZero.pos J⟩, ⟨0, NeZero.pos J⟩), Finset.mem_univ _⟩
  obtain ⟨p, _, hp⟩ := Finset.exists_min_image Finset.univ
    (fun p : Fin J × Fin J ↦
      circleDist (gridPoint1D J p.1) pos.1 + circleDist (gridPoint1D J p.2) pos.2) hne
  exact ⟨p, fun p' ↦ hp p' (Finset.mem_univ p')⟩

/-- Nearest-neighbor grid index $(i_m, j_m) \in \arg\min_{(i, j)}
\bigl(d_{\mathbb{T}}(x_i, s_1) + d_{\mathbb{T}}(y_j, s_2)\bigr)$ on the 2D periodic grid. -/
def nearestGridIndex2D (J : ℕ) [NeZero J] (pos : ℝ × ℝ) : Fin J × Fin J :=
  Classical.choose (exists_nearestGridIndex2D J pos)

/-- Unapplied definitional equation for `nearestGridIndex2D`. -/
theorem nearestGridIndex2D_def (J : ℕ) [NeZero J] (pos : ℝ × ℝ) :
    nearestGridIndex2D J pos = Classical.choose (exists_nearestGridIndex2D J pos) := by rfl

/-- Optimality of `nearestGridIndex2D`: it minimizes Manhattan torus distance to `pos`. -/
theorem nearestGridIndex2D_min (J : ℕ) [NeZero J] (pos : ℝ × ℝ) (p : Fin J × Fin J) :
    circleDist (gridPoint1D J (nearestGridIndex2D J pos).1) pos.1 +
        circleDist (gridPoint1D J (nearestGridIndex2D J pos).2) pos.2 ≤
      circleDist (gridPoint1D J p.1) pos.1 + circleDist (gridPoint1D J p.2) pos.2 :=
  Classical.choose_spec (exists_nearestGridIndex2D J pos) p

/-- Nearest-neighbor 2D grid extraction operator evaluating `V` at `nearestGridIndex2D J pos`. -/
def extract2D (J : ℕ) [NeZero J] (pos : ℝ × ℝ) (V : Fin J × Fin J → ℝ) : ℝ :=
  V (nearestGridIndex2D J pos)

/-- Pointwise evaluation of `extract2D`. -/
@[simp]
theorem extract2D_apply (J : ℕ) [NeZero J] (pos : ℝ × ℝ) (V : Fin J × Fin J → ℝ) :
    extract2D J pos V = V (nearestGridIndex2D J pos) := by rfl

/-- Unapplied definitional equation for `extract2D`. -/
theorem extract2D_def (J : ℕ) [NeZero J] (pos : ℝ × ℝ) (V : Fin J × Fin J → ℝ) :
    extract2D J pos V = V (nearestGridIndex2D J pos) := by rfl

/-- Inner-product representation of `extract2D` against `Pi.single (nearestGridIndex2D J pos) 1`. -/
theorem extract2D_eq_dotProduct (J : ℕ) [NeZero J] (pos : ℝ × ℝ) (V : Fin J × Fin J → ℝ) :
    extract2D J pos V = dotProduct (Pi.single (nearestGridIndex2D J pos) 1) V := by
  simp [extract2D_apply, dotProduct, Pi.single_apply]

/-- Pointwise least-squares data-misfit loss functional over $M$ 2D sensor observation times
$t_1, \dots, t_M$:
$$\mathcal{L}(a) = \sum_{m=1}^{M} \bigl(u_{\mathrm{obs}}(t_m) -
\mathtt{Extract}_{t_m, s(t_m)}(\mathbf{U}(t_m; a))\bigr)^2.$$ -/
def leastSquaresLoss2D {J M : ℕ} [NeZero J] (a U₀ : Fin J × Fin J → ℝ)
    (f : ℝ → Fin J × Fin J → ℝ) (times : Fin M → ℝ) (sensor : ℝ → ℝ × ℝ)
    (obs : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M,
    (obs m - extract2D J (sensor (times m)) (duhamelSolver2D a U₀ f (times m))) ^ 2

/-- Pointwise evaluation of `leastSquaresLoss2D`. -/
@[simp]
theorem leastSquaresLoss2D_apply {J M : ℕ} [NeZero J] (a U₀ : Fin J × Fin J → ℝ)
    (f : ℝ → Fin J × Fin J → ℝ) (times : Fin M → ℝ) (sensor : ℝ → ℝ × ℝ)
    (obs : Fin M → ℝ) :
    leastSquaresLoss2D a U₀ f times sensor obs =
      ∑ m : Fin M,
        (obs m - extract2D J (sensor (times m)) (duhamelSolver2D a U₀ f (times m))) ^ 2 := by rfl

/-- Unapplied definitional equation for `leastSquaresLoss2D`. -/
theorem leastSquaresLoss2D_def {J M : ℕ} [NeZero J] (a U₀ : Fin J × Fin J → ℝ)
    (f : ℝ → Fin J × Fin J → ℝ) (times : Fin M → ℝ) (sensor : ℝ → ℝ × ℝ)
    (obs : Fin M → ℝ) :
    leastSquaresLoss2D a U₀ f times sensor obs =
      ∑ m : Fin M,
        (obs m - extract2D J (sensor (times m)) (duhamelSolver2D a U₀ f (times m))) ^ 2 := by rfl

/-- Non-negativity of the 2D least-squares loss `leastSquaresLoss2D`. -/
theorem leastSquaresLoss2D_nonneg {J M : ℕ} [NeZero J] (a U₀ : Fin J × Fin J → ℝ)
    (f : ℝ → Fin J × Fin J → ℝ) (times : Fin M → ℝ) (sensor : ℝ → ℝ × ℝ)
    (obs : Fin M → ℝ) :
    0 ≤ leastSquaresLoss2D a U₀ f times sensor obs :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact vanishing of `leastSquaresLoss2D` when simulated extracted temperatures match the
observations at all measurement times. -/
theorem leastSquaresLoss2D_eq_zero_of_exact {J M : ℕ} [NeZero J] (a U₀ : Fin J × Fin J → ℝ)
    (f : ℝ → Fin J × Fin J → ℝ) (times : Fin M → ℝ) (sensor : ℝ → ℝ × ℝ)
    (obs : Fin M → ℝ)
    (hexact : ∀ m : Fin M,
      obs m = extract2D J (sensor (times m)) (duhamelSolver2D a U₀ f (times m))) :
    leastSquaresLoss2D a U₀ f times sensor obs = 0 := by
  rw [leastSquaresLoss2D_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [hexact m, sub_self, sq, zero_mul]

/-! ### 1D Constant-Speed Ergodic Sensor Motion -/

/-- Constant-speed sensor trajectory $s(t) = s_0 + t \bmod 1$ on $\mathbb{T} =
\mathbb{R}/\mathbb{Z}$ over $t \in [0, 1]$ (Section 3.1.1). -/
def sensor1D (s₀ t : ℝ) : AddCircle (1 : ℝ) :=
  ((s₀ + t : ℝ) : AddCircle (1 : ℝ))

/-- Pointwise evaluation of `sensor1D`. -/
@[simp]
theorem sensor1D_apply (s₀ t : ℝ) :
    sensor1D s₀ t = ((s₀ + t : ℝ) : AddCircle (1 : ℝ)) := by rfl

/-- Unapplied definitional equation for `sensor1D`. -/
theorem sensor1D_def (s₀ : ℝ) :
    sensor1D s₀ = fun t ↦ ((s₀ + t : ℝ) : AddCircle (1 : ℝ)) := by rfl

/-- Exact return to the initial position at $t = 1$: `sensor1D s₀ 1 = sensor1D s₀ 0`. -/
theorem sensor1D_periodic (s₀ : ℝ) : sensor1D s₀ 1 = sensor1D s₀ 0 := by
  simp only [sensor1D_apply, add_zero]
  exact AddCircle.coe_add_period (1 : ℝ) s₀

/-- Full coverage of $\mathbb{T}$ on $[0, 1]$ by `sensor1D s₀`. -/
theorem sensor1D_surj_Icc (s₀ : ℝ) (z : AddCircle (1 : ℝ)) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, sensor1D s₀ t = z := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective z
  refine ⟨Int.fract (r - s₀), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  rw [sensor1D_apply]
  have heq : s₀ + Int.fract (r - s₀) = r + (-⌊r - s₀⌋ : ℤ) • (1 : ℝ) := by
    rw [Int.fract, zsmul_eq_mul, mul_one, Int.cast_neg]
    ring
  rw [heq]
  exact QuotientAddGroup.eq_iff_sub_mem.mpr ⟨-⌊r - s₀⌋, by simp⟩

/-! ### 2D Lipschitz Curve Volume-Zero Obstruction -/

/-- The image of $[0, 1]$ under any Lipschitz curve $\gamma : \mathbb{R} \to \mathbb{R}^2$ has
two-dimensional Lebesgue measure zero (Section 3.1.2). -/
theorem lipschitz_curve_volume_zero {K : ℝ≥0} {γ : ℝ → ℝ × ℝ} (hγ : LipschitzWith K γ) :
    MeasureTheory.volume (γ '' Set.Icc (0 : ℝ) 1) = 0 := by
  refine le_antisymm ?_ bot_le
  have hbound : ∀ N : ℕ, 1 ≤ N →
      MeasureTheory.volume (γ '' Set.Icc (0 : ℝ) 1) ≤
        ENNReal.ofReal ((K : ℝ) ^ 2 / (N : ℝ)) := by
    intro N hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN1)
    let r : ℝ := (K : ℝ) / (2 * (N : ℝ))
    let center : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1 / 2) / (N : ℝ)
    let box : ℕ → Set (ℝ × ℝ) := fun k ↦
      Set.Icc ((γ (center k)).1 - r) ((γ (center k)).1 + r) ×ˢ
        Set.Icc ((γ (center k)).2 - r) ((γ (center k)).2 + r)
    have hcover : γ '' Set.Icc (0 : ℝ) 1 ⊆ ⋃ k ∈ Finset.range N, box k := by
      rintro _ ⟨t, ht, rfl⟩
      let k := min ⌊t * (N : ℝ)⌋₊ (N - 1)
      have hk_mem : k ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      refine Set.mem_iUnion₂.mpr ⟨k, hk_mem, ?_⟩
      have hk_lower : (k : ℝ) ≤ t * (N : ℝ) := by
        have hle : k ≤ ⌊t * (N : ℝ)⌋₊ := min_le_left _ _
        exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (mul_nonneg ht.1 hNpos.le))
      have hk_upper : t * (N : ℝ) ≤ (k : ℝ) + 1 := by
        by_cases hmin : ⌊t * (N : ℝ)⌋₊ ≤ N - 1
        · have hkeq : k = ⌊t * (N : ℝ)⌋₊ := min_eq_left hmin
          rw [hkeq]
          exact (Nat.lt_floor_add_one (t * (N : ℝ))).le
        · have hkeq : k = N - 1 := min_eq_right (by omega)
          rw [hkeq, Nat.cast_sub hN1, Nat.cast_one]
          nlinarith [ht.2]
      have hdist_t : dist t (center k) ≤ 1 / (2 * (N : ℝ)) := by
        rw [Real.dist_eq, abs_le]
        dsimp [center]
        have hk_div_le : (k : ℝ) / (N : ℝ) ≤ t := (div_le_iff₀ hNpos).mpr hk_lower
        have ht_le_div : t ≤ ((k : ℝ) + 1) / (N : ℝ) := (le_div_iff₀ hNpos).mpr hk_upper
        have h1 : -(1 / (2 * (N : ℝ))) ≤ t - ((k : ℝ) + 1 / 2) / (N : ℝ) := by
          have hmid : -(1 / (2 * (N : ℝ))) + ((k : ℝ) + 1 / 2) / (N : ℝ) = (k : ℝ) / (N : ℝ) := by
            field_simp
            ring
          linarith
        have h2 : t - ((k : ℝ) + 1 / 2) / (N : ℝ) ≤ 1 / (2 * (N : ℝ)) := by
          have hmid : ((k : ℝ) + 1 / 2) / (N : ℝ) + 1 / (2 * (N : ℝ)) =
              ((k : ℝ) + 1) / (N : ℝ) := by
            field_simp
            ring
          linarith
        exact ⟨h1, h2⟩
      have hdist_γ : dist (γ t) (γ (center k)) ≤ r := by
        have hlip := hγ.dist_le_mul t (center k)
        calc
          dist (γ t) (γ (center k)) ≤ (K : ℝ) * dist t (center k) := hlip
          _ ≤ (K : ℝ) * (1 / (2 * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hdist_t K.coe_nonneg
          _ = r := by dsimp [r]; ring
      rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le] at hdist_γ
      exact ⟨⟨by linarith [hdist_γ.1.1], by linarith [hdist_γ.1.2]⟩,
        ⟨by linarith [hdist_γ.2.1], by linarith [hdist_γ.2.2]⟩⟩
    have hbox_vol : ∀ k : ℕ, MeasureTheory.volume (box k) =
        ENNReal.ofReal ((K : ℝ) ^ 2 / ((N : ℝ) ^ 2)) := by
      intro k
      dsimp [box]
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
        Real.volume_Icc, Real.volume_Icc]
      have hr : 0 ≤ r := div_nonneg K.coe_nonneg (by positivity)
      have hside : ∀ x : ℝ, (x + r) - (x - r) = 2 * r := fun x ↦ by ring
      rw [hside, hside, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [r]
      field_simp
    calc
      MeasureTheory.volume (γ '' Set.Icc (0 : ℝ) 1)
          ≤ MeasureTheory.volume (⋃ k ∈ Finset.range N, box k) :=
        MeasureTheory.measure_mono hcover
      _ ≤ ∑ k ∈ Finset.range N, MeasureTheory.volume (box k) :=
        MeasureTheory.measure_biUnion_finset_le (Finset.range N) box
      _ = (N : ENNReal) * ENNReal.ofReal ((K : ℝ) ^ 2 / ((N : ℝ) ^ 2)) := by
        simp [hbox_vol]
      _ = ENNReal.ofReal ((N : ℝ) * ((K : ℝ) ^ 2 / ((N : ℝ) ^ 2))) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
      _ = ENNReal.ofReal ((K : ℝ) ^ 2 / (N : ℝ)) := by
        congr 1
        field_simp
  have htend :
      Filter.Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((K : ℝ) ^ 2 / (N : ℝ)))
        Filter.atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  exact ge_of_tendsto htend
    (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ hbound N hN⟩)

/-- No Lipschitz curve $\gamma : \mathbb{R} \to \mathbb{R}^2$ maps $[0, 1]$ surjectively onto
the unit square $[0, 1]^2$. -/
theorem lipschitz_curve_not_surj_unitSquare {K : ℝ≥0} {γ : ℝ → ℝ × ℝ} (hγ : LipschitzWith K γ) :
    ¬ Set.SurjOn γ (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  intro hsurj
  have hle : MeasureTheory.volume (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ≤
      MeasureTheory.volume (γ '' Set.Icc (0 : ℝ) 1) :=
    MeasureTheory.measure_mono hsurj
  rw [lipschitz_curve_volume_zero hγ, MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.Measure.prod_prod, Real.volume_Icc] at hle
  simp at hle

/-- On a discretized $J \times J$ torus grid, any single sensor trajectory taking $M$ discrete
time steps with $M + 1 < J^2$ visits at most $M + 1$ grid cells and therefore cannot cover the
entire $J \times J$ grid (Section 3.1.2). -/
theorem discrete_sensor_not_surj_of_steps_lt {J M : ℕ} (hM : M + 1 < J ^ 2)
    (path : Fin (M + 1) → Fin J × Fin J) :
    ¬ Function.Surjective path := by
  intro hsurj
  have hcard : Fintype.card (Fin J × Fin J) ≤ Fintype.card (Fin (M + 1)) :=
    Fintype.card_le_of_surjective path hsurj
  simp only [Fintype.card_prod, Fintype.card_fin, ← sq] at hcard
  omega

/-! ### Four Concentric Square Sensor Orbits on $[0, 1]^2$ -/

/-- Auxiliary unreduced piecewise-linear square perimeter parameterization on $[0, 1]$. -/
private def squareOrbitUnit (c L τ : ℝ) : ℝ × ℝ :=
  if τ < 1 / 4 then (c - L / 2, c + L / 2 - 4 * L * τ)
  else if τ < 1 / 2 then (c - L / 2 + 4 * L * (τ - 1 / 4), c - L / 2)
  else if τ < 3 / 4 then (c + L / 2, c - L / 2 + 4 * L * (τ - 1 / 2))
  else (c + L / 2 - 4 * L * (τ - 3 / 4), c + L / 2)

private theorem squareOrbitUnit_continuous (c L : ℝ) : Continuous (squareOrbitUnit c L) := by
  have h1 : Continuous (fun τ : ℝ ↦ (c - L / 2, c + L / 2 - 4 * L * τ)) := by fun_prop
  have h2 : Continuous (fun τ : ℝ ↦ (c - L / 2 + 4 * L * (τ - 1 / 4), c - L / 2)) := by fun_prop
  have h3 : Continuous (fun τ : ℝ ↦ (c + L / 2, c - L / 2 + 4 * L * (τ - 1 / 2))) := by fun_prop
  have h4 : Continuous (fun τ : ℝ ↦ (c + L / 2 - 4 * L * (τ - 3 / 4), c + L / 2)) := by fun_prop
  have h34 : Continuous (fun τ : ℝ ↦
      if τ ≤ 3 / 4 then (c + L / 2, c - L / 2 + 4 * L * (τ - 1 / 2))
      else (c + L / 2 - 4 * L * (τ - 3 / 4), c + L / 2)) :=
    h3.if_le h4 continuous_id continuous_const fun τ hτ ↦ by
      rw [hτ]
      exact Prod.ext (by ring) (by ring)
  have h234 : Continuous (fun τ : ℝ ↦
      if τ ≤ 1 / 2 then (c - L / 2 + 4 * L * (τ - 1 / 4), c - L / 2)
      else if τ ≤ 3 / 4 then (c + L / 2, c - L / 2 + 4 * L * (τ - 1 / 2))
      else (c + L / 2 - 4 * L * (τ - 3 / 4), c + L / 2)) :=
    h2.if_le h34 continuous_id continuous_const fun τ hτ ↦ by
      rw [hτ]
      have hle : (1 / 2 : ℝ) ≤ 3 / 4 := by norm_num
      simp only [hle, ↓reduceIte]
      exact Prod.ext (by ring) (by ring)
  have h1234 : Continuous (fun τ : ℝ ↦
      if τ ≤ 1 / 4 then (c - L / 2, c + L / 2 - 4 * L * τ)
      else if τ ≤ 1 / 2 then (c - L / 2 + 4 * L * (τ - 1 / 4), c - L / 2)
      else if τ ≤ 3 / 4 then (c + L / 2, c - L / 2 + 4 * L * (τ - 1 / 2))
      else (c + L / 2 - 4 * L * (τ - 3 / 4), c + L / 2)) :=
    h1.if_le h234 continuous_id continuous_const fun τ hτ ↦ by
      rw [hτ]
      have hle : (1 / 4 : ℝ) ≤ 1 / 2 := by norm_num
      simp only [hle, ↓reduceIte]
      exact Prod.ext (by ring) (by ring)
  have h1234' : squareOrbitUnit c L = fun τ : ℝ ↦
      if τ ≤ 1 / 4 then (c - L / 2, c + L / 2 - 4 * L * τ)
      else if τ ≤ 1 / 2 then (c - L / 2 + 4 * L * (τ - 1 / 4), c - L / 2)
      else if τ ≤ 3 / 4 then (c + L / 2, c - L / 2 + 4 * L * (τ - 1 / 2))
      else (c + L / 2 - 4 * L * (τ - 3 / 4), c + L / 2) := by
    funext τ
    dsimp [squareOrbitUnit]
    rcases lt_or_ge τ (1 / 4) with h1 | h1
    · have h1' : τ ≤ 1 / 4 := h1.le
      simp only [h1, h1', ↓reduceIte]
    · rcases eq_or_lt_of_le h1 with rfl | h1gt
      · have h1' : ¬((1 / 4 : ℝ) < 1 / 4) := lt_irrefl _
        have h2' : (1 / 4 : ℝ) ≤ 1 / 4 := le_rfl
        have h3' : (1 / 4 : ℝ) < 1 / 2 := by norm_num
        simp only [h1', h2', h3', ↓reduceIte]
        exact Prod.ext (by dsimp; ring) (by dsimp; ring)
      · rcases lt_or_ge τ (1 / 2) with h2 | h2
        · have h1a : ¬(τ < 1 / 4) := not_lt.mpr h1
          have h1b : ¬(τ ≤ 1 / 4) := not_le.mpr h1gt
          have h2b : τ ≤ 1 / 2 := h2.le
          simp only [h1a, h1b, h2, h2b, ↓reduceIte]
        · rcases eq_or_lt_of_le h2 with rfl | h2gt
          · have h1a : ¬((1 / 2 : ℝ) < 1 / 4) := by norm_num
            have h1b : ¬((1 / 2 : ℝ) ≤ 1 / 4) := by norm_num
            have h2a : ¬((1 / 2 : ℝ) < 1 / 2) := lt_irrefl _
            have h2b : (1 / 2 : ℝ) ≤ 1 / 2 := le_rfl
            have h3a : (1 / 2 : ℝ) < 3 / 4 := by norm_num
            simp only [h1a, h1b, h2a, h2b, h3a, ↓reduceIte]
            exact Prod.ext (by dsimp; ring) (by dsimp; ring)
          · rcases lt_or_ge τ (3 / 4) with h3 | h3
            · have h1a : ¬(τ < 1 / 4) := by linarith
              have h1b : ¬(τ ≤ 1 / 4) := by linarith
              have h2a : ¬(τ < 1 / 2) := not_lt.mpr h2
              have h2b : ¬(τ ≤ 1 / 2) := not_le.mpr h2gt
              have h3b : τ ≤ 3 / 4 := h3.le
              simp only [h1a, h1b, h2a, h2b, h3, h3b, ↓reduceIte]
            · rcases eq_or_lt_of_le h3 with rfl | h3gt
              · have h1a : ¬((3 / 4 : ℝ) < 1 / 4) := by norm_num
                have h1b : ¬((3 / 4 : ℝ) ≤ 1 / 4) := by norm_num
                have h2a : ¬((3 / 4 : ℝ) < 1 / 2) := by norm_num
                have h2b : ¬((3 / 4 : ℝ) ≤ 1 / 2) := by norm_num
                have h3a : ¬((3 / 4 : ℝ) < 3 / 4) := lt_irrefl _
                have h3b : (3 / 4 : ℝ) ≤ 3 / 4 := le_rfl
                simp only [h1a, h1b, h2a, h2b, h3a, h3b, ↓reduceIte]
                exact Prod.ext (by dsimp; ring) (by dsimp; ring)
              · have h1a : ¬(τ < 1 / 4) := by linarith
                have h1b : ¬(τ ≤ 1 / 4) := by linarith
                have h2a : ¬(τ < 1 / 2) := by linarith
                have h2b : ¬(τ ≤ 1 / 2) := by linarith
                have h3a : ¬(τ < 3 / 4) := not_lt.mpr h3
                have h3b : ¬(τ ≤ 3 / 4) := not_le.mpr h3gt
                simp only [h1a, h1b, h2a, h2b, h3a, h3b, ↓reduceIte]
  rw [h1234']
  exact h1234

private theorem squareOrbitUnit_zero_eq_one (c L : ℝ) :
    squareOrbitUnit c L 1 = squareOrbitUnit c L 0 := by
  dsimp [squareOrbitUnit]
  split_ifs <;> first | linarith | exact Prod.ext (by ring) (by ring)

/-- Constant-speed counterclockwise parameterization of the perimeter of the square
$[c - L/2, c + L/2]^2$ starting at the top-left corner $(c - L/2, c + L/2)$ with period $1$ in
$t$ (Section 3.1.2, Figure `fig:sensor-init_positions`). -/
def squareOrbit (c L t : ℝ) : ℝ × ℝ :=
  let τ := Int.fract t
  if τ < 1 / 4 then (c - L / 2, c + L / 2 - 4 * L * τ)
  else if τ < 1 / 2 then (c - L / 2 + 4 * L * (τ - 1 / 4), c - L / 2)
  else if τ < 3 / 4 then (c + L / 2, c - L / 2 + 4 * L * (τ - 1 / 2))
  else (c + L / 2 - 4 * L * (τ - 3 / 4), c + L / 2)

/-- Unapplied definitional equation for `squareOrbit`. -/
theorem squareOrbit_def (c L : ℝ) :
    squareOrbit c L = fun t ↦
      let τ := Int.fract t
      if τ < 1 / 4 then (c - L / 2, c + L / 2 - 4 * L * τ)
      else if τ < 1 / 2 then (c - L / 2 + 4 * L * (τ - 1 / 4), c - L / 2)
      else if τ < 3 / 4 then (c + L / 2, c - L / 2 + 4 * L * (τ - 1 / 2))
      else (c + L / 2 - 4 * L * (τ - 3 / 4), c + L / 2) := by rfl

private theorem squareOrbit_eq_unit_fract (c L t : ℝ) :
    squareOrbit c L t = squareOrbitUnit c L (Int.fract t) := rfl

private theorem squareOrbit_add_int (c L t : ℝ) (n : ℤ) :
    squareOrbit c L (t + (n : ℝ)) = squareOrbit c L t := by
  simp only [squareOrbit_eq_unit_fract, Int.fract_add_intCast]

private theorem squareOrbit_eqOn_Icc (c L : ℝ) :
    Set.EqOn (squareOrbit c L) (squareOrbitUnit c L) (Set.Icc (0 : ℝ) 1) := by
  intro t ht
  by_cases ht1 : t = 1
  · subst ht1
    rw [squareOrbit_eq_unit_fract, Int.fract_one, squareOrbitUnit_zero_eq_one]
  · have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
    rw [squareOrbit_eq_unit_fract, Int.fract_eq_self.mpr ⟨ht.1, ht_lt1⟩]

/-- Continuity of `squareOrbit c L` on $\mathbb{R}$. -/
theorem squareOrbit_continuous (c L : ℝ) : Continuous (squareOrbit c L) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hunit_Icc : ContinuousOn (squareOrbit c L) (Set.Icc (0 : ℝ) 1) :=
    (squareOrbitUnit_continuous c L).continuousOn.congr (squareOrbit_eqOn_Icc c L)
  by_cases hint : ∃ n : ℤ, t = (n : ℝ)
  · obtain ⟨n, rfl⟩ := hint
    have hleft : ContinuousOn (squareOrbit c L) (Set.Icc ((n : ℝ) - 1) (n : ℝ)) := by
      have hshift : Set.EqOn (squareOrbit c L)
          (fun x ↦ squareOrbit c L (x - ((n - 1 : ℤ) : ℝ)))
          (Set.Icc ((n : ℝ) - 1) (n : ℝ)) := by
        intro x _
        have : x = (x - ((n - 1 : ℤ) : ℝ)) + ((n - 1 : ℤ) : ℝ) := by ring
        conv_lhs => rw [this]
        rw [squareOrbit_add_int]
      refine (hunit_Icc.comp (continuous_sub_right _).continuousOn
        (fun x hx ↦ ?_)).congr hshift
      rw [Int.cast_sub, Int.cast_one]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hright : ContinuousOn (squareOrbit c L) (Set.Icc (n : ℝ) ((n : ℝ) + 1)) := by
      have hshift : Set.EqOn (squareOrbit c L)
          (fun x ↦ squareOrbit c L (x - (n : ℝ)))
          (Set.Icc (n : ℝ) ((n : ℝ) + 1)) := by
        intro x _
        have : x = (x - (n : ℝ)) + (n : ℝ) := by ring
        conv_lhs => rw [this]
        rw [squareOrbit_add_int]
      refine (hunit_Icc.comp (continuous_sub_right _).continuousOn
        (fun x hx ↦ ?_)).congr hshift
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hunion : ContinuousOn (squareOrbit c L)
        (Set.Icc ((n : ℝ) - 1) (n : ℝ) ∪ Set.Icc (n : ℝ) ((n : ℝ) + 1)) :=
      hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
    have hIcc : Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1) =
        Set.Icc ((n : ℝ) - 1) (n : ℝ) ∪ Set.Icc (n : ℝ) ((n : ℝ) + 1) :=
      (Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)).symm
    rw [← hIcc] at hunion
    exact hunion.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  · let n : ℤ := ⌊t⌋
    have hn_lt : (n : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) fun h ↦ hint ⟨n, h.symm⟩
    have ht_lt : t < (n : ℝ) + 1 := Int.lt_floor_add_one t
    have hopen : ContinuousOn (squareOrbit c L) (Set.Icc (n : ℝ) ((n : ℝ) + 1)) := by
      have hshift : Set.EqOn (squareOrbit c L)
          (fun x ↦ squareOrbit c L (x - (n : ℝ)))
          (Set.Icc (n : ℝ) ((n : ℝ) + 1)) := by
        intro x _
        have : x = (x - (n : ℝ)) + (n : ℝ) := by ring
        conv_lhs => rw [this]
        rw [squareOrbit_add_int]
      refine (hunit_Icc.comp (continuous_sub_right _).continuousOn
        (fun x hx ↦ ?_)).congr hshift
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact hopen.continuousAt (Icc_mem_nhds hn_lt ht_lt)

/-- Exact $\ell^\infty$-radius invariant of `squareOrbit c L t` around the center `(c, c)`. -/
private theorem squareOrbit_linfty_radius {c L : ℝ} (hL : 0 ≤ L) (t : ℝ) :
    max |(squareOrbit c L t).1 - c| |(squareOrbit c L t).2 - c| = L / 2 := by
  dsimp [squareOrbit]
  set τ := Int.fract t
  have hτ0 : 0 ≤ τ := Int.fract_nonneg t
  have hτ1 : τ < 1 := Int.fract_lt_one t
  split_ifs with h1 h2 h3
  · simp only
    have hx : |(c - L / 2) - c| = L / 2 := by
      rw [show (c - L / 2) - c = -(L / 2) by ring, abs_neg, abs_of_nonneg (by linarith)]
    have hy : |(c + L / 2 - 4 * L * τ) - c| ≤ L / 2 := by
      rw [show (c + L / 2 - 4 * L * τ) - c = L / 2 - 4 * L * τ by ring, abs_le]
      constructor <;> nlinarith
    exact (max_eq_left (hy.trans hx.ge)).trans hx
  · simp only
    have hx : |(c - L / 2 + 4 * L * (τ - 1 / 4)) - c| ≤ L / 2 := by
      rw [show (c - L / 2 + 4 * L * (τ - 1 / 4)) - c = 4 * L * τ - 3 * L / 2 by ring, abs_le]
      constructor <;> nlinarith
    have hy : |(c - L / 2) - c| = L / 2 := by
      rw [show (c - L / 2) - c = -(L / 2) by ring, abs_neg, abs_of_nonneg (by linarith)]
    exact (max_eq_right (hx.trans hy.ge)).trans hy
  · simp only
    have hx : |(c + L / 2) - c| = L / 2 := by
      rw [show (c + L / 2) - c = L / 2 by ring, abs_of_nonneg (by linarith)]
    have hy : |(c - L / 2 + 4 * L * (τ - 1 / 2)) - c| ≤ L / 2 := by
      rw [show (c - L / 2 + 4 * L * (τ - 1 / 2)) - c = 4 * L * τ - 5 * L / 2 by ring, abs_le]
      constructor <;> nlinarith
    exact (max_eq_left (hy.trans hx.ge)).trans hx
  · simp only
    have hx : |(c + L / 2 - 4 * L * (τ - 3 / 4)) - c| ≤ L / 2 := by
      rw [show (c + L / 2 - 4 * L * (τ - 3 / 4)) - c = 7 * L / 2 - 4 * L * τ by ring, abs_le]
      constructor <;> nlinarith
    have hy : |(c + L / 2) - c| = L / 2 := by
      rw [show (c + L / 2) - c = L / 2 by ring, abs_of_nonneg (by linarith)]
    exact (max_eq_right (hx.trans hy.ge)).trans hy

/-- Side length $(r + 1) / 5 \in \{1/5, 2/5, 3/5, 4/5\}$ of the $r$-th concentric square orbit
(`r = 0` innermost to `r = 3` outermost). -/
def orbitSideLength (r : Fin 4) : ℝ :=
  (r.val + 1 : ℝ) / 5

/-- Pointwise evaluation of `orbitSideLength`. -/
@[simp]
theorem orbitSideLength_apply (r : Fin 4) :
    orbitSideLength r = (r.val + 1 : ℝ) / 5 := by rfl

/-- Unapplied definitional equation for `orbitSideLength`. -/
theorem orbitSideLength_def :
    orbitSideLength = fun r : Fin 4 ↦ (r.val + 1 : ℝ) / 5 := by rfl

/-- Number of cycles $2^{3 - r} \in \{8, 4, 2, 1\}$ completed on $t \in [0, 1]$ by the $r$-th
concentric square sensor (`r = 0` innermost to `r = 3` outermost). -/
def orbitCycles (r : Fin 4) : ℕ :=
  2 ^ (3 - r.val)

/-- Pointwise evaluation of `orbitCycles`. -/
@[simp]
theorem orbitCycles_apply (r : Fin 4) :
    orbitCycles r = 2 ^ (3 - r.val) := by rfl

/-- Unapplied definitional equation for `orbitCycles`. -/
theorem orbitCycles_def :
    orbitCycles = fun r : Fin 4 ↦ 2 ^ (3 - r.val) := by rfl

/-- Trajectory of the $r$-th concentric square sensor (`r : Fin 4`) centered at `(1/2, 1/2)`. -/
def fourSensorOrbit (r : Fin 4) (t : ℝ) : ℝ × ℝ :=
  squareOrbit (1 / 2) (orbitSideLength r) ((orbitCycles r : ℝ) * t)

/-- Pointwise evaluation of `fourSensorOrbit`. -/
@[simp]
theorem fourSensorOrbit_apply (r : Fin 4) (t : ℝ) :
    fourSensorOrbit r t =
      squareOrbit (1 / 2) (orbitSideLength r) ((orbitCycles r : ℝ) * t) := by rfl

/-- Unapplied definitional equation for `fourSensorOrbit`. -/
theorem fourSensorOrbit_def (r : Fin 4) :
    fourSensorOrbit r = fun t ↦
      squareOrbit (1 / 2) (orbitSideLength r) ((orbitCycles r : ℝ) * t) := by rfl

/-- Continuity of each of the four concentric sensor trajectories. -/
theorem fourSensorOrbit_continuous (r : Fin 4) : Continuous (fourSensorOrbit r) :=
  (squareOrbit_continuous (1 / 2) (orbitSideLength r)).comp
    (continuous_const.mul continuous_id)

/-- Initial top-left corner positions $(4/10, 6/10)$, $(3/10, 7/10)$, $(2/10, 8/10)$,
$(1/10, 9/10)$ of the four concentric square sensors at $t = 0$. -/
theorem fourSensorOrbit_zero (r : Fin 4) :
    fourSensorOrbit r 0 =
      (1 / 2 - orbitSideLength r / 2, 1 / 2 + orbitSideLength r / 2) := by
  simp only [fourSensorOrbit_apply, mul_zero]
  dsimp [squareOrbit]
  rw [Int.fract_zero]
  norm_num

/-- Exact return to the initial corner at $t = 1$ after $8, 4, 2, 1$ cycles. -/
theorem fourSensorOrbit_one (r : Fin 4) :
    fourSensorOrbit r 1 = fourSensorOrbit r 0 := by
  simp only [fourSensorOrbit_apply, mul_one, mul_zero]
  dsimp [squareOrbit]
  have hfract : Int.fract ((orbitCycles r : ℝ)) = 0 := by
    rw [← Int.cast_natCast]
    exact Int.fract_intCast _
  rw [hfract, Int.fract_zero]

/-- All four concentric square sensor orbits remain inside $[0, 1]^2$ for all $t \in \mathbb{R}$. -/
theorem fourSensorOrbit_mem_unitSquare (r : Fin 4) (t : ℝ) :
    fourSensorOrbit r t ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  have hL_nonneg : 0 ≤ orbitSideLength r := by
    rw [orbitSideLength_apply]
    positivity
  have hL_le : orbitSideLength r ≤ 4 / 5 := by
    rw [orbitSideLength_apply]
    have hr : (r.val : ℝ) ≤ 3 := Nat.cast_le.mpr (Nat.lt_succ_iff.mp r.isLt)
    linarith
  have hrad := squareOrbit_linfty_radius (c := (1 / 2 : ℝ)) hL_nonneg ((orbitCycles r : ℝ) * t)
  rw [← fourSensorOrbit_apply, max_eq_iff] at hrad
  have hx_abs : |(fourSensorOrbit r t).1 - 1 / 2| ≤ 1 / 2 := by
    rcases hrad with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  have hy_abs : |(fourSensorOrbit r t).2 - 1 / 2| ≤ 1 / 2 := by
    rcases hrad with ⟨h1, h2⟩ | ⟨_, h2⟩ <;> linarith
  rw [abs_le] at hx_abs hy_abs
  exact ⟨⟨by linarith [hx_abs.1], by linarith [hx_abs.2]⟩,
    ⟨by linarith [hy_abs.1], by linarith [hy_abs.2]⟩⟩

/-- Pairwise disjointness of the four concentric square sensor orbits across all times. -/
theorem fourSensorOrbit_disjoint {r₁ r₂ : Fin 4} (hr : r₁ ≠ r₂) (t₁ t₂ : ℝ) :
    fourSensorOrbit r₁ t₁ ≠ fourSensorOrbit r₂ t₂ := by
  intro heq
  have hL1 : 0 ≤ orbitSideLength r₁ := by
    rw [orbitSideLength_apply]
    positivity
  have hL2 : 0 ≤ orbitSideLength r₂ := by
    rw [orbitSideLength_apply]
    positivity
  have h1 := squareOrbit_linfty_radius (c := (1 / 2 : ℝ)) hL1 ((orbitCycles r₁ : ℝ) * t₁)
  have h2 := squareOrbit_linfty_radius (c := (1 / 2 : ℝ)) hL2 ((orbitCycles r₂ : ℝ) * t₂)
  rw [← fourSensorOrbit_apply] at h1 h2
  rw [heq, h2] at h1
  have hside : orbitSideLength r₁ = orbitSideLength r₂ := by linarith
  rw [orbitSideLength_apply, orbitSideLength_apply] at hside
  have hval : (r₁.val : ℝ) = (r₂.val : ℝ) := by linarith
  exact hr (Fin.ext (Nat.cast_injective hval))

end Papers.arxiv_2410_22822
