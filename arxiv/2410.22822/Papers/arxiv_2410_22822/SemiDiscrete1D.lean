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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D Spatial Semi-Discretization, Duhamel Solver, and Spectral Gap

This module formalizes the one-dimensional spatial finite-difference semi-discretization of the
periodic heat equation $u_t - \partial_x(a(x)\partial_x u) = f(t, x)$ on $\mathbb{T} =
\mathbb{R}/\mathbb{Z}$ from Section 2.2 of Yu, Lan, Lee, and Mahalov (`arXiv:2410.22822v1`):

* Uniform periodic grid step $\Delta x = 1 / J$ (`gridStep`) and grid points $x_j = (j - 1)\Delta x$
  indexed by `j : Fin J` (`gridPoint1D`), together with the energy-conservative periodic
  finite-difference stiffness matrix $A(a)$ (`stiffnessMatrix1D`).
* Symmetry (`stiffnessMatrix1D_isHermitian`), zero row-sum (`stiffnessMatrix1D_mulVec_ones`),
  discrete integration by parts and negative semi-definiteness
  (`stiffnessMatrix1D_dotProduct_mulVec`, `stiffnessMatrix1D_eigenvalues_nonpos`), one-dimensional
  constant kernel (`stiffnessMatrix1D_ker_eq_const`), and the spectral gap with a unique zero
  eigenvalue and $J - 1$ strictly negative eigenvalues (`stiffnessMatrix1D_zero_eigenvalue`,
  `stiffnessMatrix1D_strictly_neg_eigenvalues`).
* The Duhamel mild/classical ODE solution formula `duhamelSolver1D` using `NormedSpace.exp`, its
  initial condition (`duhamelSolver1D_zero`), differential equation (`duhamelSolver1D_hasDerivAt`),
  and simplification for spatially constant sources (`duhamelSolver1D_const_source`).
* Circle-distance nearest-neighbor grid extraction (`circleDist`, `nearestGridIndex1D`,
  `extract1D`) and the pointwise least-squares data-misfit objective (`leastSquaresLoss1D`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_22822

open scoped Matrix

/-! ### 1D Periodic Grid and Stiffness Matrix -/

/-- Uniform spatial mesh size $\Delta x = 1 / J$ on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$. -/
def gridStep (J : ℕ) : ℝ := 1 / (J : ℝ)

/-- Unapplied definitional equation for `gridStep`. -/
theorem gridStep_def (J : ℕ) : gridStep J = 1 / (J : ℝ) := by rfl

/-- Positivity of the mesh size $\Delta x$ for $J \ge 1$. -/
theorem gridStep_pos {J : ℕ} [NeZero J] : 0 < gridStep J := by
  rw [gridStep_def]
  exact div_pos zero_lt_one (Nat.cast_pos.mpr (NeZero.pos J))

/-- Non-vanishing of the mesh size $\Delta x$ for $J \ge 1$. -/
theorem gridStep_ne_zero {J : ℕ} [NeZero J] : gridStep J ≠ 0 :=
  gridStep_pos.ne'

/-- The $j$-th uniform grid point $(j : \mathbb{R}) / J \in [0, 1)$ for $j \in \mathrm{Fin}\, J$. -/
def gridPoint1D (J : ℕ) (j : Fin J) : ℝ := (j : ℝ) / (J : ℝ)

/-- Unapplied definitional equation for `gridPoint1D`. -/
theorem gridPoint1D_def (J : ℕ) (j : Fin J) : gridPoint1D J j = (j : ℝ) / (J : ℝ) := by rfl

/-- Every grid point lies in $[0, \infty)$. -/
theorem gridPoint1D_nonneg (J : ℕ) (j : Fin J) : 0 ≤ gridPoint1D J j := by
  rw [gridPoint1D_def]
  positivity

/-- Every grid point lies strictly below $1$. -/
theorem gridPoint1D_lt_one {J : ℕ} [NeZero J] (j : Fin J) : gridPoint1D J j < 1 := by
  rw [gridPoint1D_def, div_lt_one (Nat.cast_pos.mpr (NeZero.pos J))]
  exact Nat.cast_lt.mpr j.isLt

/-- The $J \times J$ periodic finite-difference stiffness matrix $A(a)$ discretizing
$\partial_x(a(x)\partial_x u)$ in energy-conservative form, where modular addition and subtraction
on `Fin J` wrap boundary indices periodically. -/
def stiffnessMatrix1D {J : ℕ} [NeZero J] (a : Fin J → ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun i j ↦
    (1 / (gridStep J) ^ 2) *
      ((if j = i + 1 then a i else 0) + (if j = i - 1 then a (i - 1) else 0) -
        (if j = i then a i + a (i - 1) else 0))

/-- Entrywise evaluation of `stiffnessMatrix1D`. -/
@[simp]
theorem stiffnessMatrix1D_apply {J : ℕ} [NeZero J] (a : Fin J → ℝ) (i j : Fin J) :
    stiffnessMatrix1D a i j =
      (1 / (gridStep J) ^ 2) *
        ((if j = i + 1 then a i else 0) + (if j = i - 1 then a (i - 1) else 0) -
          (if j = i then a i + a (i - 1) else 0)) := by rfl

/-- Unapplied definitional equation for `stiffnessMatrix1D`. -/
theorem stiffnessMatrix1D_def {J : ℕ} [NeZero J] (a : Fin J → ℝ) :
    stiffnessMatrix1D a =
      Matrix.of fun i j ↦
        (1 / (gridStep J) ^ 2) *
          ((if j = i + 1 then a i else 0) + (if j = i - 1 then a (i - 1) else 0) -
            (if j = i then a i + a (i - 1) else 0)) := by rfl

/-- Action of the 1D periodic stiffness matrix on a grid vector:
$(A(a)v)_i = \Delta x^{-2}(a_i(v_{i+1} - v_i) - a_{i-1}(v_i - v_{i-1}))$. -/
theorem stiffnessMatrix1D_mulVec {J : ℕ} [NeZero J] (a v : Fin J → ℝ) (i : Fin J) :
    ((stiffnessMatrix1D a).mulVec v) i =
      (1 / (gridStep J) ^ 2) *
        (a i * (v (i + 1) - v i) - a (i - 1) * (v i - v (i - 1))) := by
  simp only [Matrix.mulVec, dotProduct, stiffnessMatrix1D_apply, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  have h1 : ∀ j : Fin J,
      ((if j = i + 1 then a i else 0) + (if j = i - 1 then a (i - 1) else 0) -
          (if j = i then a i + a (i - 1) else 0)) * v j =
        (if j = i + 1 then a i * v j else 0) +
          (if j = i - 1 then a (i - 1) * v j else 0) -
          (if j = i then (a i + a (i - 1)) * v j else 0) := by
    intro j
    split_ifs <;> ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ]
  simp only [ite_true]
  ring

/-- Symmetry (Hermitian property over $\mathbb{R}$) of the 1D periodic stiffness matrix $A(a)$. -/
theorem stiffnessMatrix1D_isHermitian {J : ℕ} [NeZero J] (a : Fin J → ℝ) :
    (stiffnessMatrix1D a).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, stiffnessMatrix1D_apply]
  congr 1
  have h1 : (if i = j + 1 then a j else 0) = if j = i - 1 then a (i - 1) else 0 := by
    by_cases hij : i = j + 1
    · have hji : j = i - 1 := eq_sub_of_add_eq hij.symm
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hji h), hji]
    · have hji : j ≠ i - 1 := fun h ↦ hij (eq_add_of_sub_eq h.symm)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hji)]
  have h2 : (if i = j - 1 then a (j - 1) else 0) = if j = i + 1 then a i else 0 := by
    by_cases hij : j = i + 1
    · have hji : i = j - 1 := eq_sub_of_add_eq hij.symm
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hji h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hij h), hji]
    · have hji : i ≠ j - 1 := fun h ↦ hij (eq_add_of_sub_eq h.symm)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hji),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
  have h3 : (if i = j then a j + a (j - 1) else 0) =
      if j = i then a i + a (i - 1) else 0 := by
    by_cases hij : i = j
    · subst hij
      rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hij))]
  linarith

/-- Every row of $A(a)$ sums to zero: $A(a)\mathbf{1}_J = 0$. -/
theorem stiffnessMatrix1D_mulVec_ones {J : ℕ} [NeZero J] (a : Fin J → ℝ) :
    (stiffnessMatrix1D a).mulVec (fun _ ↦ 1) = 0 := by
  ext i
  rw [stiffnessMatrix1D_mulVec]
  simp

/-- Discrete integration by parts for $A(a)$:
$v^\top A(a) v = -\Delta x^{-2} \sum_{i \in \mathrm{Fin}\, J} a_i (v_{i+1} - v_i)^2$. -/
theorem stiffnessMatrix1D_dotProduct_mulVec {J : ℕ} [NeZero J] (a v : Fin J → ℝ) :
    dotProduct v ((stiffnessMatrix1D a).mulVec v) =
      -(1 / (gridStep J) ^ 2) * ∑ i : Fin J, a i * (v (i + 1) - v i) ^ 2 := by
  simp only [dotProduct, stiffnessMatrix1D_mulVec]
  simp_rw [mul_left_comm (v _) (1 / (gridStep J) ^ 2)]
  rw [← Finset.mul_sum]
  have hsplit :
      ∑ i : Fin J,
        v i * (a i * (v (i + 1) - v i) - a (i - 1) * (v i - v (i - 1))) =
      (∑ i : Fin J, v i * (a i * (v (i + 1) - v i))) -
        (∑ i : Fin J, v i * (a (i - 1) * (v i - v (i - 1)))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsplit]
  have hshift :
      (∑ i : Fin J, v i * (a (i - 1) * (v i - v (i - 1)))) =
        ∑ i : Fin J, v (i + 1) * (a i * (v (i + 1) - v i)) := by
    refine (Fintype.sum_bijective (fun i : Fin J ↦ i + 1)
      (Equiv.addRight (1 : Fin J)).bijective
      (fun i : Fin J ↦ v (i + 1) * (a i * (v (i + 1) - v i)))
      (fun i : Fin J ↦ v i * (a (i - 1) * (v i - v (i - 1)))) fun i ↦ ?_).symm
    rw [add_sub_cancel_right]
  rw [hshift, ← Finset.sum_sub_distrib]
  have hterm :
      ∑ i : Fin J,
        (v i * (a i * (v (i + 1) - v i)) - v (i + 1) * (a i * (v (i + 1) - v i))) =
      -∑ i : Fin J, a i * (v (i + 1) - v i) ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hterm]
  ring

/-- For strictly positive conductivity $a_i > 0$, the kernel of $A(a)$ consists precisely of the
spatially constant grid vectors. -/
theorem stiffnessMatrix1D_ker_eq_const {J : ℕ} [NeZero J] {a : Fin J → ℝ}
    (ha : ∀ i, 0 < a i) (v : Fin J → ℝ) :
    (stiffnessMatrix1D a).mulVec v = 0 ↔ ∀ i j, v i = v j := by
  constructor
  · intro hmul
    have hdot : dotProduct v ((stiffnessMatrix1D a).mulVec v) = 0 := by
      rw [hmul, dotProduct_zero]
    rw [stiffnessMatrix1D_dotProduct_mulVec] at hdot
    have hcoeff : -(1 / (gridStep J) ^ 2) ≠ 0 := by
      simp [gridStep_ne_zero]
    have hsum : ∑ i : Fin J, a i * (v (i + 1) - v i) ^ 2 = 0 :=
      (mul_eq_zero.mp hdot).resolve_left hcoeff
    have hstep : ∀ i : Fin J, v (i + 1) = v i := by
      intro i
      have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin J)),
          0 ≤ a k * (v (k + 1) - v k) ^ 2 := fun k _ ↦
        mul_nonneg (ha k).le (sq_nonneg _)
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
      have hsq : (v (i + 1) - v i) ^ 2 = 0 :=
        (mul_eq_zero.mp hterm).resolve_left (ha i).ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hnat : ∀ (n : ℕ) (hn : n < J), v ⟨n, hn⟩ = v ⟨0, NeZero.pos J⟩ := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        have hn' : n < J := Nat.lt_of_succ_lt hn
        have hsucc : (⟨n + 1, hn⟩ : Fin J) = ⟨n, hn'⟩ + 1 := by
          ext
          simp [Fin.val_add, Nat.mod_eq_of_lt hn]
        rw [hsucc, hstep, ih hn']
    intro i j
    exact (hnat i.val i.isLt).trans (hnat j.val j.isLt).symm
  · intro hv
    ext i
    rw [stiffnessMatrix1D_mulVec, hv (i + 1) i, hv i (i - 1)]
    simp

/-- For strictly positive conductivity $a_i > 0$, the stiffness matrix $A(a)$ is negative
semi-definite: every Hermitian eigenvalue satisfies $\lambda_k \le 0$. -/
theorem stiffnessMatrix1D_eigenvalues_nonpos {J : ℕ} [NeZero J] {a : Fin J → ℝ}
    (ha : ∀ i, 0 < a i) (k : Fin J) :
    (stiffnessMatrix1D_isHermitian a).eigenvalues k ≤ 0 := by
  let hA := stiffnessMatrix1D_isHermitian a
  let v : Fin J → ℝ := hA.eigenvectorBasis k
  have hv : (stiffnessMatrix1D a).mulVec v = (hA.eigenvalues k) • v :=
    hA.mulVec_eigenvectorBasis k
  have hnorm : dotProduct v v = 1 := by
    have h1 : inner ℝ (hA.eigenvectorBasis k) (hA.eigenvectorBasis k) = 1 := by
      rw [real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 k, one_pow]
    rw [PiLp.inner_apply] at h1
    dsimp [v]
    simpa [dotProduct, sq] using h1
  have hdot : dotProduct v ((stiffnessMatrix1D a).mulVec v) = hA.eigenvalues k := by
    rw [hv, dotProduct_smul, smul_eq_mul, hnorm, mul_one]
  rw [← hdot, stiffnessMatrix1D_dotProduct_mulVec]
  have hnonneg :
      0 ≤ (1 / (gridStep J) ^ 2) * ∑ i : Fin J, a i * (v (i + 1) - v i) ^ 2 := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    exact mul_nonneg (ha i).le (sq_nonneg _)
  linarith

/-- Helper: any two eigenvectors of $A(a)$ with eigenvalue $0$ have identical indices when
$a > 0$. -/
private theorem stiffnessMatrix1D_zero_eigenvector_unique {J : ℕ} [NeZero J] {a : Fin J → ℝ}
    (ha : ∀ i, 0 < a i) {k₁ k₂ : Fin J}
    (hk₁ : (stiffnessMatrix1D_isHermitian a).eigenvalues k₁ = 0)
    (hk₂ : (stiffnessMatrix1D_isHermitian a).eigenvalues k₂ = 0) :
    k₁ = k₂ := by
  by_contra hne
  let hA := stiffnessMatrix1D_isHermitian a
  have hker₁ : (stiffnessMatrix1D a).mulVec (hA.eigenvectorBasis k₁) = 0 := by
    rw [hA.mulVec_eigenvectorBasis k₁, hk₁, zero_smul]
  have hker₂ : (stiffnessMatrix1D a).mulVec (hA.eigenvectorBasis k₂) = 0 := by
    rw [hA.mulVec_eigenvectorBasis k₂, hk₂, zero_smul]
  have hconst₁ := (stiffnessMatrix1D_ker_eq_const ha _).mp hker₁
  have hconst₂ := (stiffnessMatrix1D_ker_eq_const ha _).mp hker₂
  set c₁ : ℝ := hA.eigenvectorBasis k₁ 0
  set c₂ : ℝ := hA.eigenvectorBasis k₂ 0
  have horth : inner ℝ (hA.eigenvectorBasis k₁) (hA.eigenvectorBasis k₂) = 0 :=
    hA.eigenvectorBasis.orthonormal.2 hne
  have hnorm₁ : ‖hA.eigenvectorBasis k₁‖ = 1 := hA.eigenvectorBasis.orthonormal.1 k₁
  have hnorm₂ : ‖hA.eigenvectorBasis k₂‖ = 1 := hA.eigenvectorBasis.orthonormal.1 k₂
  have hc₁ : c₁ ≠ 0 := by
    intro hc
    have hzero : hA.eigenvectorBasis k₁ = 0 := by
      ext i
      rw [hconst₁ i 0]
      exact hc
    rw [hzero, norm_zero] at hnorm₁
    exact zero_ne_one hnorm₁
  have hc₂ : c₂ ≠ 0 := by
    intro hc
    have hzero : hA.eigenvectorBasis k₂ = 0 := by
      ext i
      rw [hconst₂ i 0]
      exact hc
    rw [hzero, norm_zero] at hnorm₂
    exact zero_ne_one hnorm₂
  have hinner :
      inner ℝ (hA.eigenvectorBasis k₁) (hA.eigenvectorBasis k₂) = (J : ℝ) * (c₁ * c₂) := by
    rw [PiLp.inner_apply]
    simp_rw [hconst₁ _ 0, hconst₂ _ 0]
    simp [c₁, c₂, mul_comm]
  rw [hinner] at horth
  have hJ : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
  exact mul_ne_zero hJ (mul_ne_zero hc₁ hc₂) horth

/-- Zero is an eigenvalue of $A(a)$ (corresponding to the constant eigenvector $\mathbf{1}_J$). -/
theorem stiffnessMatrix1D_zero_eigenvalue {J : ℕ} [NeZero J] (a : Fin J → ℝ) :
    ∃ k : Fin J, (stiffnessMatrix1D_isHermitian a).eigenvalues k = 0 := by
  by_contra hno
  push Not at hno
  let hA := stiffnessMatrix1D_isHermitian a
  let ones : EuclideanSpace ℝ (Fin J) := WithLp.toLp 2 (fun _ : Fin J ↦ (1 : ℝ))
  have hmul : (stiffnessMatrix1D a).mulVec (ones : Fin J → ℝ) = 0 :=
    stiffnessMatrix1D_mulVec_ones a
  have hcoeff : ∀ k : Fin J, inner ℝ (hA.eigenvectorBasis k) ones = 0 := by
    intro k
    have hsym :
        inner ℝ (hA.eigenvectorBasis k) (WithLp.toLp 2 ((stiffnessMatrix1D a).mulVec ones)) =
          (hA.eigenvalues k) * inner ℝ (hA.eigenvectorBasis k) ones := by
      have h1 :
          inner ℝ (WithLp.toLp 2 ((stiffnessMatrix1D a).mulVec (hA.eigenvectorBasis k))) ones =
            inner ℝ (hA.eigenvectorBasis k)
              (WithLp.toLp 2 ((stiffnessMatrix1D a).mulVec ones)) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hEntry : stiffnessMatrix1D a j i = stiffnessMatrix1D a i j := by
          simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA.eq i) j
        rw [hEntry]
        ring
      rw [← h1]
      have hvec :
          WithLp.toLp 2 ((stiffnessMatrix1D a).mulVec (hA.eigenvectorBasis k)) =
            (hA.eigenvalues k) • hA.eigenvectorBasis k := by
        ext i
        exact congr_fun (hA.mulVec_eigenvectorBasis k) i
      rw [hvec, inner_smul_left, conj_trivial]
    rw [hmul] at hsym
    have hzero : (0 : ℝ) = (hA.eigenvalues k) * inner ℝ (hA.eigenvectorBasis k) ones := by
      simpa using hsym
    exact (mul_eq_zero.mp hzero.symm).resolve_left (hno k)
  have hnorm_zero : ‖ones‖ ^ 2 = 0 := by
    rw [← hA.eigenvectorBasis.sum_sq_inner_right ones]
    simp [hcoeff]
  have hones_zero : ones = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_zero)
  have h10 : (1 : ℝ) = 0 := congr_fun (congr_arg WithLp.ofLp hones_zero) 0
  exact one_ne_zero h10

/-- Multiplicity $1$ of the zero eigenvalue of $A(a)$ when $a_i > 0$. -/
theorem stiffnessMatrix1D_card_zero_eigenvalue {J : ℕ} [NeZero J] {a : Fin J → ℝ}
    (ha : ∀ i, 0 < a i) :
    Fintype.card {k : Fin J // (stiffnessMatrix1D_isHermitian a).eigenvalues k = 0} = 1 := by
  obtain ⟨k₀, hk₀⟩ := stiffnessMatrix1D_zero_eigenvalue a
  refine Fintype.card_eq_one_iff.mpr ⟨⟨k₀, hk₀⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  exact Subtype.ext (stiffnessMatrix1D_zero_eigenvector_unique ha hk hk₀)

/-- Spectral gap of $A(a)$: when $a_i > 0$, exactly $J - 1$ eigenvalues are strictly negative
($\lambda_1 \le \cdots \le \lambda_{J-1} < \lambda_J = 0$). -/
theorem stiffnessMatrix1D_strictly_neg_eigenvalues {J : ℕ} [NeZero J] {a : Fin J → ℝ}
    (ha : ∀ i, 0 < a i) :
    Fintype.card {k : Fin J // (stiffnessMatrix1D_isHermitian a).eigenvalues k < 0} = J - 1 := by
  let hA := stiffnessMatrix1D_isHermitian a
  have hcompl :
      Fintype.card {k : Fin J // ¬ hA.eigenvalues k < 0} =
        Fintype.card (Fin J) - Fintype.card {k : Fin J // hA.eigenvalues k < 0} :=
    Fintype.card_subtype_compl (fun k : Fin J ↦ hA.eigenvalues k < 0)
  have hle : Fintype.card {k : Fin J // hA.eigenvalues k < 0} ≤ Fintype.card (Fin J) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have heq_sub :
      Fintype.card {k : Fin J // ¬ hA.eigenvalues k < 0} =
        Fintype.card {k : Fin J // hA.eigenvalues k = 0} := by
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun k ↦ ?_)
    constructor
    · intro hnot
      exact le_antisymm (stiffnessMatrix1D_eigenvalues_nonpos ha k) (not_lt.mp hnot)
    · intro heq
      rw [heq]
      exact lt_irrefl 0
  rw [heq_sub, stiffnessMatrix1D_card_zero_eigenvalue ha, Fintype.card_fin] at hcompl
  rw [Fintype.card_fin] at hle
  omega

/-! ### Duhamel Formula and Forward ODE Solver -/

/-- Duhamel solution formula for the semi-discrete linear ODE system
$\dot{\mathbf{u}}(t) = A(a)\mathbf{u}(t) + \mathbf{f}(t)$:
$$\mathbf{u}(t; a) = \exp(t A(a))\mathbf{u}_0 +
\int_0^t \exp((t - \tau)A(a))\mathbf{f}(\tau)\,d\tau.$$
-/
def duhamelSolver1D {J : ℕ} [NeZero J] (a u₀ : Fin J → ℝ)
    (f : ℝ → Fin J → ℝ) (t : ℝ) : Fin J → ℝ :=
  (NormedSpace.exp (t • stiffnessMatrix1D a)).mulVec u₀ +
    ∫ τ in (0 : ℝ)..t, (NormedSpace.exp ((t - τ) • stiffnessMatrix1D a)).mulVec (f τ)

/-- Pointwise evaluation of `duhamelSolver1D`. -/
@[simp]
theorem duhamelSolver1D_apply {J : ℕ} [NeZero J] (a u₀ : Fin J → ℝ)
    (f : ℝ → Fin J → ℝ) (t : ℝ) :
    duhamelSolver1D a u₀ f t =
      (NormedSpace.exp (t • stiffnessMatrix1D a)).mulVec u₀ +
        ∫ τ in (0 : ℝ)..t,
          (NormedSpace.exp ((t - τ) • stiffnessMatrix1D a)).mulVec (f τ) := by
  rfl

/-- Unapplied definitional equation for `duhamelSolver1D`. -/
theorem duhamelSolver1D_def {J : ℕ} [NeZero J] (a u₀ : Fin J → ℝ) (f : ℝ → Fin J → ℝ) :
    duhamelSolver1D a u₀ f = fun t ↦
      (NormedSpace.exp (t • stiffnessMatrix1D a)).mulVec u₀ +
        ∫ τ in (0 : ℝ)..t,
          (NormedSpace.exp ((t - τ) • stiffnessMatrix1D a)).mulVec (f τ) := by
  rfl

/-- Initial condition at $t = 0$: $\mathbf{u}(0; a) = \mathbf{u}_0$. -/
theorem duhamelSolver1D_zero {J : ℕ} [NeZero J] (a u₀ : Fin J → ℝ) (f : ℝ → Fin J → ℝ) :
    duhamelSolver1D a u₀ f 0 = u₀ := by
  simp [duhamelSolver1D_apply, NormedSpace.exp_zero, Matrix.one_mulVec]

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra in
/-- Helper: entrywise derivative of `s ↦ NormedSpace.exp (s • A) i j`. -/
private theorem hasDerivAt_matrix_exp_smul_entry {J : ℕ} (A : Matrix (Fin J) (Fin J) ℝ)
    (t : ℝ) (i j : Fin J) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) i j)
      ((A * NormedSpace.exp (t • A)) i j) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
      (A * NormedSpace.exp (t • A)) t :=
    hasDerivAt_exp_smul_const' A t
  let proj : Matrix (Fin J) (Fin J) ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun M ↦ by
        rw [one_mul]
        exact Matrix.norm_apply_le_linfty_opNorm M i j
  exact proj.hasFDerivAt.comp_hasDerivAt t hd

/-- Helper: entrywise continuity of `s ↦ NormedSpace.exp (s • A) i j`. -/
private theorem continuous_matrix_exp_smul_entry {J : ℕ} (A : Matrix (Fin J) (Fin J) ℝ)
    (i j : Fin J) :
    Continuous (fun s : ℝ ↦ NormedSpace.exp (s • A) i j) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_matrix_exp_smul_entry A t i j).continuousAt

/-- Helper: differentiating `s ↦ (NormedSpace.exp (s • A)).mulVec (v s)`. -/
private theorem hasDerivAt_exp_smul_mulVec {J : ℕ} (A : Matrix (Fin J) (Fin J) ℝ)
    {v : ℝ → Fin J → ℝ} {v' : Fin J → ℝ} {t : ℝ} (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ (NormedSpace.exp (s • A)).mulVec (v s))
      ((A * NormedSpace.exp (t • A)).mulVec (v t) +
        (NormedSpace.exp (t • A)).mulVec v') t := by
  rw [hasDerivAt_pi]
  intro i
  have hcoord :
      (fun s ↦ ((NormedSpace.exp (s • A)).mulVec (v s)) i) =
        fun s ↦ ∑ j : Fin J, NormedSpace.exp (s • A) i j * v s j := rfl
  rw [hcoord]
  have hsum :
      HasDerivAt (fun s ↦ ∑ j : Fin J, NormedSpace.exp (s • A) i j * v s j)
        (∑ j : Fin J,
          ((A * NormedSpace.exp (t • A)) i j * v t j +
            NormedSpace.exp (t • A) i j * v' j)) t := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    exact (hasDerivAt_matrix_exp_smul_entry A t i j).mul ((hasDerivAt_pi.mp hv) j)
  convert hsum using 1
  simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

/-- Helper: continuity of `s ↦ (NormedSpace.exp (s • A)).mulVec (v s)`. -/
private theorem continuous_exp_smul_mulVec {J : ℕ} (A : Matrix (Fin J) (Fin J) ℝ)
    {v : ℝ → Fin J → ℝ} (hv : Continuous v) :
    Continuous (fun s ↦ (NormedSpace.exp (s • A)).mulVec (v s)) := by
  rw [continuous_pi_iff]
  intro i
  have hterm : ∀ j : Fin J, Continuous (fun s : ℝ ↦ NormedSpace.exp (s • A) i j * v s j) :=
    fun j ↦ (continuous_matrix_exp_smul_entry A i j).mul ((continuous_apply j).comp hv)
  have hfinset : ∀ s : Finset (Fin J),
      Continuous (fun r : ℝ ↦ ∑ j ∈ s, NormedSpace.exp (r • A) i j * v r j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hterm a).add ih
  exact hfinset Finset.univ

/-- Duhamel's formula solves the semi-discrete forward ODE system
$\dot{\mathbf{u}}(t) = A(a)\mathbf{u}(t) + \mathbf{f}(t)$ for every continuous source
$\mathbf{f}$. -/
theorem duhamelSolver1D_hasDerivAt {J : ℕ} [NeZero J] (a u₀ : Fin J → ℝ)
    {f : ℝ → Fin J → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (duhamelSolver1D a u₀ f)
      ((stiffnessMatrix1D a).mulVec (duhamelSolver1D a u₀ f t) + f t) t := by
  let A := stiffnessMatrix1D a
  have hhom :
      HasDerivAt (fun s ↦ (NormedSpace.exp (s • A)).mulVec u₀)
        ((A * NormedSpace.exp (t • A)).mulVec u₀) t := by
    simpa using hasDerivAt_exp_smul_mulVec A (hasDerivAt_const t u₀)
  let g : ℝ → Fin J → ℝ := fun τ ↦ (NormedSpace.exp ((-τ) • A)).mulVec (f τ)
  have hg_cont : Continuous g := by
    have hneg : ∀ τ : ℝ, (-τ) • A = τ • (-A) := fun τ ↦ by rw [neg_smul, smul_neg]
    have hgeq : g = fun τ ↦ (NormedSpace.exp (τ • (-A))).mulVec (f τ) := by
      ext τ i
      simp [g, hneg]
    rw [hgeq]
    exact continuous_exp_smul_mulVec (-A) hf
  let G : ℝ → Fin J → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, g τ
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
    exact hasDerivAt_exp_smul_mulVec A hG_deriv
  have hgt : (NormedSpace.exp (t • A)).mulVec (g t) = f t := by
    dsimp [g]
    rw [Matrix.mulVec_mulVec,
      ← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left t).smul_right (-t)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
  have hsum :
      HasDerivAt (duhamelSolver1D a u₀ f)
        ((A * NormedSpace.exp (t • A)).mulVec u₀ +
          ((A * NormedSpace.exp (t • A)).mulVec (G t) +
            (NormedSpace.exp (t • A)).mulVec (g t))) t := by
    rw [duhamelSolver1D_def]
    exact hhom.add hinhom
  convert hsum using 1
  rw [hgt, duhamelSolver1D_apply, hfactor t, Matrix.mulVec_add,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  abel

/-- Invariance of the spatially constant vector $\mathbf{1}_J$ under $\exp(s A(a))$:
$\exp(s A(a)) \mathbf{1}_J = \mathbf{1}_J$ for all $s \in \mathbb{R}$. -/
theorem matrix_exp_stiffnessMatrix1D_mulVec_ones {J : ℕ} [NeZero J] (a : Fin J → ℝ) (s : ℝ) :
    (NormedSpace.exp (s • stiffnessMatrix1D a)).mulVec (fun _ ↦ 1) = fun _ ↦ 1 := by
  let A := stiffnessMatrix1D a
  have hderiv : ∀ r : ℝ,
      HasDerivAt (fun u : ℝ ↦ (NormedSpace.exp (u • A)).mulVec (fun _ ↦ 1)) 0 r := by
    intro r
    have hd := hasDerivAt_exp_smul_mulVec A (hasDerivAt_const r (fun _ : Fin J ↦ (1 : ℝ)))
    have hcomm : A * NormedSpace.exp (r • A) = NormedSpace.exp (r • A) * A :=
      (((Commute.refl A).smul_right r).exp_right).eq
    have hzero :
        (A * NormedSpace.exp (r • A)).mulVec (fun _ ↦ 1) +
          (NormedSpace.exp (r • A)).mulVec 0 = 0 := by
      rw [hcomm, ← Matrix.mulVec_mulVec, stiffnessMatrix1D_mulVec_ones]
      simp [Matrix.mulVec_zero]
    rwa [hzero] at hd
  have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hderiv r).differentiableAt)
    (fun r ↦ (hderiv r).deriv) s 0
  simpa [NormedSpace.exp_zero, Matrix.one_mulVec] using hconst

/-- Simplification of Duhamel's formula for a spatially constant heat source
$f(t, x) = \varphi(t)$:
$$\mathbf{u}(t; a) = \exp(t A(a))\mathbf{u}_0 +
\left(\int_0^t \varphi(\tau)\,d\tau\right)\mathbf{1}_J.$$
-/
theorem duhamelSolver1D_const_source {J : ℕ} [NeZero J] (a u₀ : Fin J → ℝ)
    (φ : ℝ → ℝ) (t : ℝ) :
    duhamelSolver1D a u₀ (fun τ _ ↦ φ τ) t =
      (NormedSpace.exp (t • stiffnessMatrix1D a)).mulVec u₀ +
        (∫ τ in (0 : ℝ)..t, φ τ) • (fun _ ↦ (1 : ℝ)) := by
  rw [duhamelSolver1D_apply]
  congr 1
  have hint : ∀ τ : ℝ,
      (NormedSpace.exp ((t - τ) • stiffnessMatrix1D a)).mulVec (fun _ ↦ φ τ) =
        φ τ • (fun _ : Fin J ↦ (1 : ℝ)) := by
    intro τ
    have hvec : (fun _ : Fin J ↦ φ τ) = φ τ • (fun _ : Fin J ↦ (1 : ℝ)) := by
      ext i
      simp
    rw [hvec, Matrix.mulVec_smul, matrix_exp_stiffnessMatrix1D_mulVec_ones]
  simp_rw [hint]
  exact intervalIntegral.integral_smul_const φ (fun _ : Fin J ↦ (1 : ℝ))

/-- Semi-discrete non-recoverability corollary: when both $\mathbf{u}_0 = c_0 \mathbf{1}_J$ and
$f(t, x) = \varphi(t)$ are spatially constant, $\mathbf{u}(t; a)$ is completely independent of
the conductivity $a$. -/
theorem duhamelSolver1D_nonrecoverable_const {J : ℕ} [NeZero J] (a : Fin J → ℝ) (c₀ : ℝ)
    (φ : ℝ → ℝ) (t : ℝ) :
    duhamelSolver1D a (fun _ ↦ c₀) (fun τ _ ↦ φ τ) t =
      (c₀ + ∫ τ in (0 : ℝ)..t, φ τ) • (fun _ ↦ (1 : ℝ)) := by
  rw [duhamelSolver1D_const_source a (fun _ ↦ c₀) φ t]
  have hu₀ : (fun _ : Fin J ↦ c₀) = c₀ • (fun _ : Fin J ↦ (1 : ℝ)) := by
    ext i
    simp
  rw [hu₀, Matrix.mulVec_smul, matrix_exp_stiffnessMatrix1D_mulVec_ones, ← add_smul]

/-! ### Nearest-Neighbor Grid Extraction and Least-Squares Loss -/

/-- Geodesic distance on the unit circle $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ between
representatives $x, y \in \mathbb{R}$, given by $\min(\{x - y\}, 1 - \{x - y\})$. -/
def circleDist (x y : ℝ) : ℝ :=
  min (Int.fract (x - y)) (1 - Int.fract (x - y))

/-- Unapplied definitional equation for `circleDist`. -/
theorem circleDist_def (x y : ℝ) :
    circleDist x y = min (Int.fract (x - y)) (1 - Int.fract (x - y)) := by rfl

/-- Non-negativity of `circleDist`. -/
theorem circleDist_nonneg (x y : ℝ) : 0 ≤ circleDist x y := by
  rw [circleDist_def]
  exact le_min (Int.fract_nonneg _) (by linarith [Int.fract_lt_one (x - y)])

/-- Upper bound `circleDist x y ≤ 1 / 2`. -/
theorem circleDist_le_half (x y : ℝ) : circleDist x y ≤ 1 / 2 := by
  rw [circleDist_def]
  rcases le_total (Int.fract (x - y)) (1 / 2) with h | h
  · exact min_le_of_left_le h
  · exact min_le_of_right_le (by linarith)

/-- Self-distance vanishes: `circleDist x x = 0`. -/
@[simp]
theorem circleDist_self (x : ℝ) : circleDist x x = 0 := by
  simp [circleDist_def]

/-- Existence of a nearest grid point on $\mathbb{T}$ to any sensor location `pos : ℝ`. -/
private theorem exists_nearestGridIndex1D (J : ℕ) [NeZero J] (pos : ℝ) :
    ∃ j : Fin J, ∀ j' : Fin J,
      circleDist (gridPoint1D J j) pos ≤ circleDist (gridPoint1D J j') pos := by
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin J ↦ circleDist (gridPoint1D J j) pos) Finset.univ_nonempty
  exact ⟨j, fun j' ↦ hj j' (Finset.mem_univ j')⟩

/-- Nearest-neighbor grid index $j_m \in \arg\min_{j \in \mathrm{Fin}\, J} d_{\mathbb{T}}(x_j, s)$
on the 1D periodic grid. -/
def nearestGridIndex1D (J : ℕ) [NeZero J] (pos : ℝ) : Fin J :=
  Classical.choose (exists_nearestGridIndex1D J pos)

/-- Optimality of `nearestGridIndex1D`: it minimizes circle distance to `pos` over all grid
indices $j \in \mathrm{Fin}\, J$. -/
theorem nearestGridIndex1D_min (J : ℕ) [NeZero J] (pos : ℝ) (j : Fin J) :
    circleDist (gridPoint1D J (nearestGridIndex1D J pos)) pos ≤
      circleDist (gridPoint1D J j) pos :=
  Classical.choose_spec (exists_nearestGridIndex1D J pos) j

/-- Nearest-neighbor grid extraction operator $\mathtt{Extract}_{t_m, s(t_m)}(\mathbf{v}) =
\mathbf{e}_{j_m}^\top \mathbf{v}$ evaluating a grid vector at `nearestGridIndex1D J pos`. -/
def extract1D (J : ℕ) [NeZero J] (pos : ℝ) (v : Fin J → ℝ) : ℝ :=
  v (nearestGridIndex1D J pos)

/-- Pointwise evaluation of `extract1D`. -/
@[simp]
theorem extract1D_apply (J : ℕ) [NeZero J] (pos : ℝ) (v : Fin J → ℝ) :
    extract1D J pos v = v (nearestGridIndex1D J pos) := by rfl

/-- Unapplied definitional equation for `extract1D`. -/
theorem extract1D_def (J : ℕ) [NeZero J] (pos : ℝ) (v : Fin J → ℝ) :
    extract1D J pos v = v (nearestGridIndex1D J pos) := by rfl

/-- Inner-product representation $\mathtt{Extract}_{s}(\mathbf{v}) = \mathbf{e}_{j_m}^\top
\mathbf{v}$ with the standard basis vector `Pi.single (nearestGridIndex1D J pos) 1`. -/
theorem extract1D_eq_dotProduct (J : ℕ) [NeZero J] (pos : ℝ) (v : Fin J → ℝ) :
    extract1D J pos v = dotProduct (Pi.single (nearestGridIndex1D J pos) 1) v := by
  simp [extract1D_apply, dotProduct, Pi.single_apply]

/-- Pointwise least-squares data-misfit loss functional over $M$ sensor observation times
$t_1, \dots, t_M$:
$$\mathcal{L}(a) = \sum_{m=1}^{M} \bigl(u_{\mathrm{obs}}(t_m) -
\mathtt{Extract}_{t_m, s(t_m)}(\mathbf{u}(t_m; a))\bigr)^2.$$ -/
def leastSquaresLoss1D {J M : ℕ} [NeZero J] (a u₀ : Fin J → ℝ)
    (f : ℝ → Fin J → ℝ) (times : Fin M → ℝ) (sensor : ℝ → ℝ) (obs : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M,
    (obs m - extract1D J (sensor (times m)) (duhamelSolver1D a u₀ f (times m))) ^ 2

/-- Pointwise evaluation of `leastSquaresLoss1D`. -/
@[simp]
theorem leastSquaresLoss1D_apply {J M : ℕ} [NeZero J] (a u₀ : Fin J → ℝ)
    (f : ℝ → Fin J → ℝ) (times : Fin M → ℝ) (sensor : ℝ → ℝ) (obs : Fin M → ℝ) :
    leastSquaresLoss1D a u₀ f times sensor obs =
      ∑ m : Fin M,
        (obs m - extract1D J (sensor (times m)) (duhamelSolver1D a u₀ f (times m))) ^ 2 := by rfl

/-- Unapplied definitional equation for `leastSquaresLoss1D`. -/
theorem leastSquaresLoss1D_def {J M : ℕ} [NeZero J] (a u₀ : Fin J → ℝ)
    (f : ℝ → Fin J → ℝ) (times : Fin M → ℝ) (sensor : ℝ → ℝ) (obs : Fin M → ℝ) :
    leastSquaresLoss1D a u₀ f times sensor obs =
      ∑ m : Fin M,
        (obs m - extract1D J (sensor (times m)) (duhamelSolver1D a u₀ f (times m))) ^ 2 := by rfl

/-- Non-negativity of the least-squares loss `leastSquaresLoss1D`. -/
theorem leastSquaresLoss1D_nonneg {J M : ℕ} [NeZero J] (a u₀ : Fin J → ℝ)
    (f : ℝ → Fin J → ℝ) (times : Fin M → ℝ) (sensor : ℝ → ℝ) (obs : Fin M → ℝ) :
    0 ≤ leastSquaresLoss1D a u₀ f times sensor obs :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact vanishing of the least-squares loss when simulated extracted temperatures match the
observations at all measurement times. -/
theorem leastSquaresLoss1D_eq_zero_of_exact {J M : ℕ} [NeZero J] (a u₀ : Fin J → ℝ)
    (f : ℝ → Fin J → ℝ) (times : Fin M → ℝ) (sensor : ℝ → ℝ) (obs : Fin M → ℝ)
    (hexact : ∀ m : Fin M,
      obs m = extract1D J (sensor (times m)) (duhamelSolver1D a u₀ f (times m))) :
    leastSquaresLoss1D a u₀ f times sensor obs = 0 := by
  rw [leastSquaresLoss1D_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [hexact m, sub_self, sq, zero_mul]

end Papers.arxiv_2410_22822
