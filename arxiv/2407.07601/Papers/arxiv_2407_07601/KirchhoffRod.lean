module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siva Prasad Chakri Dhanakoti, "Stability of
   Cantilever-like Structures with Applications to Soft Robot Arms", arXiv:2407.07601 (v1),
   https://arxiv.org/abs/2407.07601, DOI: https://doi.org/10.1098/rspa.2024.0561. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07601.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Kirchhoff Elastic Rod Kinematics, Legendre Transform, and Hamiltonian Equilibria

Quaternion kinematics, special-orthogonal director frames, Darboux angular-velocity transport,
linearly elastic constitutive laws, Legendre transformation to the Dichmann–Li–Maddocks
Hamiltonian system, conservation laws, and natural free-tip boundary conditions for S. P. C.
Dhanakoti, *Stability of Cantilever-like Structures with Applications to Soft Robot Arms*,
`arXiv:2407.07601v1` (*Proc. R. Soc. A* **481**, 20240561, 2025).

## Main declarations

* Euler parameters and quaternion generator matrices:
  `eulerParam_dot_self`, `clampQuat_eq_eulerParam`, `clampQuat_dot_self`, `quatGen_transpose`,
  `quatGen_transpose_mul_self`, `quatGen_mul_transpose_self`, `quatGen_sq`,
  `quatGen_zero_mul_one`, `quatGen_one_mul_zero`, `quatGen_one_mul_two`,
  `quatGen_two_mul_one`, `quatGen_two_mul_zero`, `quatGen_zero_mul_two`, `dot_quatGen_self`,
  `quatGen_mulVec_dot_quatGen_mulVec`, `orthogonal_decomp_quat`, `orthogonal_decomp_unit_quat`,
  `tangentBasisMatrix_transpose_mul_self`, `tangentBasisMatrix_transpose_mul_self_of_unit`.
* Director frame in `SO(3)` and Darboux kinematics:
  `director_eq_directorPoly_of_unit`, `director_smul`, `director_neg`, `director_dot_director`,
  `director_zero_cross_one`, `director_one_cross_two`, `director_two_cross_zero`,
  `directorFrameMatrix_mem_specialOrthogonalGroup`, `darbouxVector_dot_director`,
  `hasDerivWithinAt_director_eq_darboux_cross`, `unit_quat_iff_initial_and_orthog_deriv`.
* Constitutive laws, augmented Lagrangian, Legendre transform, and canonical Hamiltonian system:
  `linearStrainEnergy_nonneg`, `linearStrainEnergy_self_eq_zero`, `linearMoment_self_eq_zero`,
  `dotCLM`, `hasFDerivAt_linearStrainEnergy`, `transverselyIsotropic_stiffness_pos`,
  `augmentedMomentumQ`, `hasFDerivAt_augmentedLagrangian_qPrime`,
  `hasFDerivAt_augmentedLagrangian_rPrime`, `hamiltonianMoment_augmentedMomentumQ`,
  `augmentedMomentumQ_dot_self_of_unit`, `legendre_transform_eq_rodHamiltonian`,
  `hasFDerivAt_directorPoly_two`, `fderiv_directorPoly_two_apply`, `hasFDerivAt_director_two`,
  `fderiv_director_two_apply`, `fderiv_director_two_eq_of_unit_orthog`,
  `fderiv_director_two_ne_director3JacobianMatrix_at_e4`, `hasFDerivAt_rodHamiltonian_n`,
  `hasFDerivAt_rodHamiltonian_r`, `hasFDerivAt_rodHamiltonian_mu`, `hasFDerivAt_rodHamiltonian_q`,
  `quat_norm_sq_eq_of_isRodHamiltonianEquilibriumOn`, `internalForce_eq_tipLoad_of_equilibrium`,
  `gauge_firstIntegral_eq_of_isRodHamiltonianEquilibriumOn`,
  `directional_deriv_tipPotential_along_quatGen`, `natural_bc_moment_iff`.

## Source correspondence

Read against `Arxiv.tex` (`arXiv:2407.07601v1`), Section 3.1
(`\label{sec:s3}`, lines 282–469):
* Euler parameters and generator matrices `B₁, B₂, B₃` (lines 300–358):
  `eulerParam_dot_self`, `clampQuat_eq_eulerParam`, `clampQuat_dot_self`, `quatGen_transpose`,
  `quatGen_transpose_mul_self`, `quatGen_mul_transpose_self`, `quatGen_sq`,
  `quatGen_zero_mul_one`, `quatGen_one_mul_zero`, `quatGen_one_mul_two`,
  `quatGen_two_mul_one`, `quatGen_two_mul_zero`, `quatGen_zero_mul_two`, `dot_quatGen_self`,
  `quatGen_mulVec_dot_quatGen_mulVec`, `orthogonal_decomp_quat`, `orthogonal_decomp_unit_quat`,
  `tangentBasisMatrix_transpose_mul_self`.
* Director frame `d₁, d₂, d₃ ∈ SO(3)`, Darboux frame ODE, and unit-norm derivative constraint
  (lines 288–358, 396–398):
  `director_eq_directorPoly_of_unit`, `director_smul`, `director_neg`, `director_dot_director`,
  `director_zero_cross_one`, `director_one_cross_two`, `director_two_cross_zero`,
  `directorFrameMatrix_mem_specialOrthogonalGroup`, `darbouxVector_dot_director`,
  `hasDerivWithinAt_director_eq_darboux_cross`, `unit_quat_iff_initial_and_orthog_deriv`.
* Linearly elastic constitutive law, augmented Lagrangian, conjugate momenta, Legendre transform,
  `∂d₃/∂q` matrix, canonical Hamiltonian ODEs, conservation laws, and natural tip BCs
  (lines 359–469, `\label{eqn:strinenergy}`–`\label{eqn:Rod_bcs_Nat}`):
  `linearStrainEnergy_nonneg`, `linearStrainEnergy_self_eq_zero`, `linearMoment_self_eq_zero`,
  `hasFDerivAt_linearStrainEnergy`, `transverselyIsotropic_stiffness_pos`, `augmentedMomentumQ`,
  `hasFDerivAt_augmentedLagrangian_qPrime`, `hasFDerivAt_augmentedLagrangian_rPrime`,
  `hamiltonianMoment_augmentedMomentumQ`, `augmentedMomentumQ_dot_self_of_unit`,
  `legendre_transform_eq_rodHamiltonian`, `hasFDerivAt_directorPoly_two`,
  `hasFDerivAt_director_two`, `fderiv_director_two_ne_director3JacobianMatrix_at_e4`,
  `hasFDerivAt_rodHamiltonian_n`, `hasFDerivAt_rodHamiltonian_r`, `hasFDerivAt_rodHamiltonian_mu`,
  `hasFDerivAt_rodHamiltonian_q`, `quat_norm_sq_eq_of_isRodHamiltonianEquilibriumOn`,
  `internalForce_eq_tipLoad_of_equilibrium`,
  `gauge_firstIntegral_eq_of_isRodHamiltonianEquilibriumOn`,
  `directional_deriv_tipPotential_along_quatGen`, `natural_bc_moment_iff`.

## Formalization Notes

See `README.md#formalization-notes`: `director3JacobianMatrix` matches the derivative of the
polynomial numerator `directorPoly 2` rather than the normalized quotient `director 2` along
radial directions (`fderiv_director_two_ne_director3JacobianMatrix_at_e4`), while agreeing on
unit-norm tangent perturbations (`fderiv_director_two_eq_of_unit_orthog`).
-/

public section

noncomputable section

open Matrix MeasureTheory Set
open scoped ContDiff Interval

namespace Papers.arxiv_2407_07601

/-! ### 1. Euler Parameters and Quaternion Generator Matrices -/

section QuatGenerators

private lemma dot_self_ne_zero {q : Fin 4 → ℝ} (hq : q ≠ 0) : q ⬝ᵥ q ≠ 0 := by
  intro h
  have hsum : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_four, sq] using h
  have hs0 := sq_nonneg (q 0); have hs1 := sq_nonneg (q 1)
  have hs2 := sq_nonneg (q 2); have hs3 := sq_nonneg (q 3)
  have h0 : q 0 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h1 : q 1 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h2 : q 2 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h3 : q 3 = 0 := sq_eq_zero_iff.mp (by linarith)
  apply hq; ext i; fin_cases i <;> simp [h0, h1, h2, h3]

private lemma ne_zero_of_dot_self_eq_one {q : Fin 4 → ℝ} (hq : q ⬝ᵥ q = 1) : q ≠ 0 := by
  intro h0; simp [h0] at hq

private lemma eq_of_hasDerivWithinAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : ℝ} (hl : 0 < l) {f : ℝ → E}
    (hf : ∀ t ∈ Icc (0 : ℝ) l, HasDerivWithinAt f 0 (Icc 0 l) t)
    {s t₀ : ℝ} (hs : s ∈ Icc 0 l) (ht₀ : t₀ ∈ Icc 0 l) : f s = f t₀ := by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) l) := uniqueDiffOn_Icc hl
  have hdiff : DifferentiableOn ℝ f (Icc 0 l) := fun t ht ↦ (hf t ht).differentiableWithinAt
  exact (convex_Icc (0 : ℝ) l).is_const_of_fderivWithin_eq_zero hdiff
    (fun t ht ↦ ContinuousLinearMap.ext fun x ↦ by
      have h1 : fderivWithin ℝ f (Icc 0 l) t 1 = 0 := by
        rw [fderivWithin_derivWithin]
        exact (hf t ht).derivWithin (hud t ht)
      rw [zero_apply, ← mul_one x, ← smul_eq_mul, map_smul, h1, smul_zero])
    hs ht₀

private lemma hasDerivWithinAt_coord {n : ℕ} {q : ℝ → Fin n → ℝ} {q' : Fin n → ℝ}
    {S : Set ℝ} {s : ℝ} (hq : HasDerivWithinAt q q' S s) (j : Fin n) :
    HasDerivWithinAt (fun τ ↦ q τ j) (q' j) S s :=
  HasFDerivAt.comp_hasDerivWithinAt s
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt hq

private lemma hasDerivWithinAt_fin3 {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {S : Set ℝ} {s : ℝ}
    (h0 : HasDerivWithinAt (fun τ ↦ f τ 0) (f' 0) S s)
    (h1 : HasDerivWithinAt (fun τ ↦ f τ 1) (f' 1) S s)
    (h2 : HasDerivWithinAt (fun τ ↦ f τ 2) (f' 2) S s) :
    HasDerivWithinAt f f' S s := by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  refine (hasFDerivWithinAt_pi (φ := fun k τ ↦ f τ k)
    (φ' := fun k ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' k)).mpr fun k ↦ by
      fin_cases k
      · simpa [hasDerivWithinAt_iff_hasFDerivWithinAt] using h0
      · simpa [hasDerivWithinAt_iff_hasFDerivWithinAt] using h1
      · simpa [hasDerivWithinAt_iff_hasFDerivWithinAt] using h2).congr_fderiv (by ext k; simp)

private lemma hasDerivWithinAt_dot_three {a b : ℝ → Fin 3 → ℝ} {a' b' : Fin 3 → ℝ}
    {S : Set ℝ} {s : ℝ} (ha : HasDerivWithinAt a a' S s) (hb : HasDerivWithinAt b b' S s) :
    HasDerivWithinAt (fun τ ↦ a τ ⬝ᵥ b τ) (a' ⬝ᵥ b s + a s ⬝ᵥ b') S s := by
  have hc : ∀ j : Fin 3,
      HasDerivWithinAt (fun τ ↦ a τ j * b τ j) (a' j * b s j + a s j * b' j) S s := fun j ↦
    (hasDerivWithinAt_coord ha j).mul (hasDerivWithinAt_coord hb j)
  convert ((hc 0).add ((hc 1).add (hc 2))) using 1
  · ext τ; simp [dotProduct, Fin.sum_univ_three, add_assoc]
  · simp [dotProduct, Fin.sum_univ_three]; ring

private lemma hasDerivWithinAt_dot_four {a b : ℝ → Fin 4 → ℝ} {a' b' : Fin 4 → ℝ}
    {S : Set ℝ} {s : ℝ} (ha : HasDerivWithinAt a a' S s) (hb : HasDerivWithinAt b b' S s) :
    HasDerivWithinAt (fun τ ↦ a τ ⬝ᵥ b τ) (a' ⬝ᵥ b s + a s ⬝ᵥ b') S s := by
  have hc : ∀ j : Fin 4,
      HasDerivWithinAt (fun τ ↦ a τ j * b τ j) (a' j * b s j + a s j * b' j) S s := fun j ↦
    (hasDerivWithinAt_coord ha j).mul (hasDerivWithinAt_coord hb j)
  convert ((hc 0).add ((hc 1).add ((hc 2).add (hc 3)))) using 1
  · ext τ; simp [dotProduct, Fin.sum_univ_four, add_assoc]
  · simp [dotProduct, Fin.sum_univ_four]; ring

/-- Euler parameters associated with a unit rotation axis `a ∈ ℝ³` (`a · a = 1`) and rotation
angle `α` have unit Euclidean norm squared `q · q = 1`. -/
theorem eulerParam_dot_self {a : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) (α : ℝ) :
    eulerParam a α ⬝ᵥ eulerParam a α = 1 := by
  have ha' : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using ha
  have hcalc : eulerParam a α ⬝ᵥ eulerParam a α =
      (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * Real.sin (α / 2) ^ 2 + Real.cos (α / 2) ^ 2 := by
    rw [eulerParam_def]
    simp only [dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hcalc, ha', one_mul, Real.sin_sq_add_cos_sq]

/-- Clamped-end Euler parameter `clampQuat θ` coincides with `eulerParam ![0, 0, 1] θ`. -/
theorem clampQuat_eq_eulerParam (θ : ℝ) : clampQuat θ = eulerParam ![0, 0, 1] θ := by
  ext i; fin_cases i <;> simp [clampQuat_def, eulerParam_def]

/-- Clamped-end Euler parameter `clampQuat θ` has unit Euclidean norm squared. -/
@[simp]
theorem clampQuat_dot_self (θ : ℝ) : clampQuat θ ⬝ᵥ clampQuat θ = 1 := by
  rw [clampQuat_eq_eulerParam]
  exact eulerParam_dot_self (by simp [dotProduct, Fin.sum_univ_three]) θ

/-- Each quaternion generator matrix `Bⱼ` is skew-symmetric: `Bⱼᵀ = -Bⱼ`. -/
theorem quatGen_transpose (j : Fin 3) : (quatGen j)ᵀ = -quatGen j := by
  fin_cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [quatGen_zero_def, quatGen_one_def, quatGen_two_def]

/-- Each quaternion generator matrix `Bⱼ` is orthogonal: `Bⱼᵀ Bⱼ = I₄`. -/
theorem quatGen_transpose_mul_self (j : Fin 3) : (quatGen j)ᵀ * quatGen j = 1 := by
  fin_cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [quatGen_zero_def, quatGen_one_def, quatGen_two_def, Matrix.mul_apply,
      Fin.sum_univ_four]

/-- Each quaternion generator matrix `Bⱼ` satisfies `Bⱼ Bⱼᵀ = I₄`. -/
theorem quatGen_mul_transpose_self (j : Fin 3) : quatGen j * (quatGen j)ᵀ = 1 := by
  fin_cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [quatGen_zero_def, quatGen_one_def, quatGen_two_def, Matrix.mul_apply,
      Fin.sum_univ_four]

/-- Each quaternion generator matrix `Bⱼ` squares to `-I₄`: `Bⱼ² = -I₄`. -/
theorem quatGen_sq (j : Fin 3) : quatGen j * quatGen j = -1 := by
  have h := quatGen_transpose_mul_self j
  rwa [quatGen_transpose, neg_mul, neg_eq_iff_eq_neg] at h

/-- Product of quaternion generators `B₁ B₂ = -B₃`. -/
@[simp]
theorem quatGen_zero_mul_one : quatGen 0 * quatGen 1 = -quatGen 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatGen_zero_def, quatGen_one_def,
    quatGen_two_def, Matrix.mul_apply, Fin.sum_univ_four]

/-- Product of quaternion generators `B₂ B₁ = B₃`. -/
@[simp]
theorem quatGen_one_mul_zero : quatGen 1 * quatGen 0 = quatGen 2 := by
  simpa [-quatGen_zero_mul_one, transpose_mul, quatGen_transpose] using
    congrArg (·ᵀ) quatGen_zero_mul_one

/-- Product of quaternion generators `B₂ B₃ = -B₁`. -/
@[simp]
theorem quatGen_one_mul_two : quatGen 1 * quatGen 2 = -quatGen 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatGen_zero_def, quatGen_one_def,
    quatGen_two_def, Matrix.mul_apply, Fin.sum_univ_four]

/-- Product of quaternion generators `B₃ B₂ = B₁`. -/
@[simp]
theorem quatGen_two_mul_one : quatGen 2 * quatGen 1 = quatGen 0 := by
  simpa [-quatGen_one_mul_two, transpose_mul, quatGen_transpose] using
    congrArg (·ᵀ) quatGen_one_mul_two

/-- Product of quaternion generators `B₃ B₁ = -B₂`. -/
@[simp]
theorem quatGen_two_mul_zero : quatGen 2 * quatGen 0 = -quatGen 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatGen_zero_def, quatGen_one_def,
    quatGen_two_def, Matrix.mul_apply, Fin.sum_univ_four]

/-- Product of quaternion generators `B₁ B₃ = B₂`. -/
@[simp]
theorem quatGen_zero_mul_two : quatGen 0 * quatGen 2 = quatGen 1 := by
  simpa [-quatGen_two_mul_zero, transpose_mul, quatGen_transpose] using
    congrArg (·ᵀ) quatGen_two_mul_zero

/-- For every `q ∈ ℝ⁴` and `j ∈ {0, 1, 2}`, `Bⱼ q` is orthogonal to `q`. -/
@[simp]
theorem dot_quatGen_self (j : Fin 3) (q : Fin 4 → ℝ) : q ⬝ᵥ (quatGen j *ᵥ q) = 0 := by
  fin_cases j <;>
    simp [quatGen_zero_def, quatGen_one_def, quatGen_two_def, dotProduct, mulVec,
      Fin.sum_univ_four] <;> ring

/-- The vectors `B₁ q, B₂ q, B₃ q` are pairwise orthogonal in `ℝ⁴`, each of squared norm `q · q`. -/
theorem quatGen_mulVec_dot_quatGen_mulVec (i j : Fin 3) (q : Fin 4 → ℝ) :
    (quatGen i *ᵥ q) ⬝ᵥ (quatGen j *ᵥ q) = if i = j then q ⬝ᵥ q else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [quatGen_zero_def, quatGen_one_def, quatGen_two_def, dotProduct, mulVec,
      Fin.sum_univ_four] <;> ring

private lemma orthogonal_decomp_poly (q v : Fin 4 → ℝ) :
    (q ⬝ᵥ v) • q + ∑ j : Fin 3, ((quatGen j *ᵥ q) ⬝ᵥ v) • (quatGen j *ᵥ q) = (q ⬝ᵥ q) • v := by
  ext k
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Fin.sum_univ_three]
  fin_cases k <;>
    simp only [Pi.smul_apply, smul_eq_mul, quatGen_zero_def, quatGen_one_def, quatGen_two_def,
      dotProduct, mulVec, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

/-- Orthogonal decomposition of any `v ∈ ℝ⁴` in the frame `{q, B₁ q, B₂ q, B₃ q}` for `q ≠ 0`. -/
theorem orthogonal_decomp_quat {q : Fin 4 → ℝ} (hq : q ≠ 0) (v : Fin 4 → ℝ) :
    v = ((q ⬝ᵥ v) / (q ⬝ᵥ q)) • q +
      ∑ j : Fin 3, (((quatGen j *ᵥ q) ⬝ᵥ v) / (q ⬝ᵥ q)) • (quatGen j *ᵥ q) := by
  have hpoly := congrArg ((q ⬝ᵥ q)⁻¹ • ·) (orthogonal_decomp_poly q v)
  rw [inv_smul_smul₀ (dot_self_ne_zero hq), smul_add, Finset.smul_sum] at hpoly
  conv_lhs => rw [← hpoly]
  ext k; simp [div_eq_inv_mul, mul_assoc]

/-- Orthonormal frame expansion `(q · v) q + ∑ⱼ ((Bⱼ q) · v) (Bⱼ q) = v` on the unit sphere
`q · q = 1`. -/
@[simp]
theorem orthogonal_decomp_unit_quat {q : Fin 4 → ℝ} (hq : q ⬝ᵥ q = 1) (v : Fin 4 → ℝ) :
    (q ⬝ᵥ v) • q + ∑ j : Fin 3, ((quatGen j *ᵥ q) ⬝ᵥ v) • (quatGen j *ᵥ q) = v := by
  simpa [hq] using orthogonal_decomp_poly q v

/-- The `4 × 3` tangent frame matrix `Π(q) = [B₁ q | B₂ q | B₃ q]` satisfies
`Π(q)ᵀ Π(q) = (q · q) I₃`. -/
theorem tangentBasisMatrix_transpose_mul_self (q : Fin 4 → ℝ) :
    (tangentBasisMatrix q)ᵀ * tangentBasisMatrix q = (q ⬝ᵥ q) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  have hdot : ((tangentBasisMatrix q)ᵀ * tangentBasisMatrix q) i j =
      (quatGen i *ᵥ q) ⬝ᵥ (quatGen j *ᵥ q) := by
    simp [tangentBasisMatrix_apply, Matrix.mul_apply, dotProduct]
  rw [hdot, quatGen_mulVec_dot_quatGen_mulVec]
  by_cases hij : i = j <;> simp [hij]

/-- For unit quaternions `q · q = 1`, `Π(q)ᵀ Π(q) = I₃`. -/
@[simp]
theorem tangentBasisMatrix_transpose_mul_self_of_unit {q : Fin 4 → ℝ} (hq : q ⬝ᵥ q = 1) :
    (tangentBasisMatrix q)ᵀ * tangentBasisMatrix q = 1 := by
  simp [tangentBasisMatrix_transpose_mul_self, hq]

end QuatGenerators

/-! ### 2. Director Frame in SO(3) and Darboux Kinematics -/

section DirectorKinematics

/-- On the unit sphere `q · q = 1`, `director i q` equals its quadratic numerator
`directorPoly i q`. -/
theorem director_eq_directorPoly_of_unit (i : Fin 3) {q : Fin 4 → ℝ} (hq : q ⬝ᵥ q = 1) :
    director i q = directorPoly i q := by
  simp [director_def, hq]

private lemma directorPoly_smul (i : Fin 3) (c : ℝ) (q : Fin 4 → ℝ) :
    directorPoly i (c • q) = c ^ 2 • directorPoly i q := by
  fin_cases i <;> ext k <;> fin_cases k <;>
    simp [directorPoly_zero_def, directorPoly_one_def, directorPoly_two_def] <;> ring

/-- The normalized director `director i q` is invariant under nonzero radial rescaling `c • q`. -/
theorem director_smul (i : Fin 3) {c : ℝ} (hc : c ≠ 0) (q : Fin 4 → ℝ) :
    director i (c • q) = director i q := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hdot : (c • q) ⬝ᵥ (c • q) = c ^ 2 * (q ⬝ᵥ q) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
  rw [director_def, director_def, hdot, directorPoly_smul, smul_smul, mul_inv,
    mul_comm ((c ^ 2)⁻¹), mul_assoc, inv_mul_cancel₀ hc2, mul_one]

/-- Antipodal quaternions `q` and `-q` represent the same spatial director frame (`SU(2) → SO(3)`
double cover). -/
@[simp]
theorem director_neg (i : Fin 3) (q : Fin 4 → ℝ) : director i (-q) = director i q := by
  have h := director_smul i (by norm_num : (-1 : ℝ) ≠ 0) q
  rwa [neg_one_smul] at h

private lemma directorPoly_dot_directorPoly (q : Fin 4 → ℝ) (i j : Fin 3) :
    directorPoly i q ⬝ᵥ directorPoly j q = if i = j then (q ⬝ᵥ q) ^ 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [directorPoly_zero_def, directorPoly_one_def, directorPoly_two_def, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_four] <;> ring

/-- For every nonzero `q ∈ ℝ⁴`, `{d₁(q), d₂(q), d₃(q)}` is an orthonormal triad in `ℝ³`. -/
theorem director_dot_director {q : Fin 4 → ℝ} (hq : q ≠ 0) (i j : Fin 3) :
    director i q ⬝ᵥ director j q = if i = j then 1 else 0 := by
  have hq2 : q ⬝ᵥ q ≠ 0 := dot_self_ne_zero hq
  rw [director_def, director_def, smul_dotProduct, dotProduct_smul,
    directorPoly_dot_directorPoly]
  by_cases hij : i = j <;> simp [hij]
  field_simp [hq2]

private lemma directorPoly_zero_cross_one (q : Fin 4 → ℝ) :
    crossProduct (directorPoly 0 q) (directorPoly 1 q) = (q ⬝ᵥ q) • directorPoly 2 q := by
  ext k; fin_cases k <;>
    simp [crossProduct, directorPoly_zero_def, directorPoly_one_def, directorPoly_two_def,
      dotProduct, Fin.sum_univ_four] <;> ring

private lemma directorPoly_one_cross_two (q : Fin 4 → ℝ) :
    crossProduct (directorPoly 1 q) (directorPoly 2 q) = (q ⬝ᵥ q) • directorPoly 0 q := by
  ext k; fin_cases k <;>
    simp [crossProduct, directorPoly_zero_def, directorPoly_one_def, directorPoly_two_def,
      dotProduct, Fin.sum_univ_four] <;> ring

private lemma directorPoly_two_cross_zero (q : Fin 4 → ℝ) :
    crossProduct (directorPoly 2 q) (directorPoly 0 q) = (q ⬝ᵥ q) • directorPoly 1 q := by
  ext k; fin_cases k <;>
    simp [crossProduct, directorPoly_zero_def, directorPoly_one_def, directorPoly_two_def,
      dotProduct, Fin.sum_univ_four] <;> ring

/-- Right-handed cross product `d₁(q) × d₂(q) = d₃(q)` for nonzero `q ∈ ℝ⁴`. -/
theorem director_zero_cross_one {q : Fin 4 → ℝ} (hq : q ≠ 0) :
    crossProduct (director 0 q) (director 1 q) = director 2 q := by
  have hq2 : q ⬝ᵥ q ≠ 0 := dot_self_ne_zero hq
  simp only [director_def, map_smul, LinearMap.smul_apply, smul_smul, directorPoly_zero_cross_one]
  congr 1; field_simp [hq2]

/-- Cyclic cross product `d₂(q) × d₃(q) = d₁(q)` for nonzero `q ∈ ℝ⁴`. -/
theorem director_one_cross_two {q : Fin 4 → ℝ} (hq : q ≠ 0) :
    crossProduct (director 1 q) (director 2 q) = director 0 q := by
  have hq2 : q ⬝ᵥ q ≠ 0 := dot_self_ne_zero hq
  simp only [director_def, map_smul, LinearMap.smul_apply, smul_smul, directorPoly_one_cross_two]
  congr 1; field_simp [hq2]

/-- Cyclic cross product `d₃(q) × d₁(q) = d₂(q)` for nonzero `q ∈ ℝ⁴`. -/
theorem director_two_cross_zero {q : Fin 4 → ℝ} (hq : q ≠ 0) :
    crossProduct (director 2 q) (director 0 q) = director 1 q := by
  have hq2 : q ⬝ᵥ q ≠ 0 := dot_self_ne_zero hq
  simp only [director_def, map_smul, LinearMap.smul_apply, smul_smul, directorPoly_two_cross_zero]
  congr 1; field_simp [hq2]

/-- For every nonzero `q ∈ ℝ⁴`, the `3 × 3` director matrix `[d₁(q) | d₂(q) | d₃(q)]` lies in
`SO(3)`. -/
theorem directorFrameMatrix_mem_specialOrthogonalGroup {q : Fin 4 → ℝ} (hq : q ≠ 0) :
    directorFrameMatrix q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have horth : (directorFrameMatrix q)ᵀ * directorFrameMatrix q = 1 := by
    ext i j
    have hdot : ((directorFrameMatrix q)ᵀ * directorFrameMatrix q) i j =
        director i q ⬝ᵥ director j q := by
      simp [directorFrameMatrix_apply, Matrix.mul_apply, dotProduct]
    rw [hdot, director_dot_director hq]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    exact mul_eq_one_comm.mp horth
  · have hdet : (directorFrameMatrix q).det =
        crossProduct (director 0 q) (director 1 q) ⬝ᵥ director 2 q := by
      rw [Matrix.det_fin_three]
      simp [directorFrameMatrix_apply, crossProduct, dotProduct, Fin.sum_univ_three]; ring
    rw [hdet, director_zero_cross_one hq, director_dot_director hq]; simp

/-- The `j`-th component of the Darboux angular velocity vector `u = ∑ₖ uₖ dₖ(q)` along `dⱼ(q)`
recovers `quatStrain j q q'` when `q ≠ 0`. -/
theorem darbouxVector_dot_director {q : Fin 4 → ℝ} (hq : q ≠ 0) (q' : Fin 4 → ℝ) (j : Fin 3) :
    darbouxVector q q' ⬝ᵥ director j q = quatStrain j q q' := by
  simp [darbouxVector_def, sum_dotProduct, smul_dotProduct, director_dot_director hq]

private def directorPolyDeriv (i : Fin 3) (q dq : Fin 4 → ℝ) : Fin 3 → ℝ :=
  match i with
  | 0 => ![2 * q 0 * dq 0 - 2 * q 1 * dq 1 - 2 * q 2 * dq 2 + 2 * q 3 * dq 3,
      2 * (dq 0 * q 1 + q 0 * dq 1 + dq 2 * q 3 + q 2 * dq 3),
      2 * (dq 0 * q 2 + q 0 * dq 2 - dq 1 * q 3 - q 1 * dq 3)]
  | 1 => ![2 * (dq 0 * q 1 + q 0 * dq 1 - dq 2 * q 3 - q 2 * dq 3),
      -(2 * q 0 * dq 0) + 2 * q 1 * dq 1 - 2 * q 2 * dq 2 + 2 * q 3 * dq 3,
      2 * (dq 1 * q 2 + q 1 * dq 2 + dq 0 * q 3 + q 0 * dq 3)]
  | 2 => ![2 * (dq 0 * q 2 + q 0 * dq 2 + dq 1 * q 3 + q 1 * dq 3),
      2 * (dq 1 * q 2 + q 1 * dq 2 - dq 0 * q 3 - q 0 * dq 3),
      -(2 * q 0 * dq 0) - 2 * q 1 * dq 1 + 2 * q 2 * dq 2 + 2 * q 3 * dq 3]

private lemma hasDerivWithinAt_directorPoly (i : Fin 3) {q : ℝ → Fin 4 → ℝ} {q' : Fin 4 → ℝ}
    {S : Set ℝ} {s : ℝ} (hq : HasDerivWithinAt q q' S s) :
    HasDerivWithinAt (fun τ ↦ directorPoly i (q τ)) (directorPolyDeriv i (q s) q') S s := by
  have hc0 := hasDerivWithinAt_coord hq 0; have hc1 := hasDerivWithinAt_coord hq 1
  have hc2 := hasDerivWithinAt_coord hq 2; have hc3 := hasDerivWithinAt_coord hq 3
  fin_cases i <;> apply hasDerivWithinAt_fin3
  · convert (((hc0.mul hc0).sub (hc1.mul hc1)).sub (hc2.mul hc2)).add (hc3.mul hc3) using 1
    · ext τ; simp [directorPoly_zero_def]; ring
    · simp [directorPolyDeriv]; ring
  · convert (((hc0.mul hc1).add (hc2.mul hc3)).const_mul 2) using 1
    · ext τ; simp [directorPoly_zero_def]
    · simp [directorPolyDeriv]; ring
  · convert (((hc0.mul hc2).sub (hc1.mul hc3)).const_mul 2) using 1
    · ext τ; simp [directorPoly_zero_def]
    · simp [directorPolyDeriv]; ring
  · convert (((hc0.mul hc1).sub (hc2.mul hc3)).const_mul 2) using 1
    · ext τ; simp [directorPoly_one_def]
    · simp [directorPolyDeriv]; ring
  · convert ((((hc0.mul hc0).neg.add (hc1.mul hc1)).sub (hc2.mul hc2)).add (hc3.mul hc3))
      using 1
    · ext τ; simp [directorPoly_one_def]; ring
    · simp [directorPolyDeriv]; ring
  · convert (((hc1.mul hc2).add (hc0.mul hc3)).const_mul 2) using 1
    · ext τ; simp [directorPoly_one_def]
    · simp [directorPolyDeriv]; ring
  · convert (((hc0.mul hc2).add (hc1.mul hc3)).const_mul 2) using 1
    · ext τ; simp [directorPoly_two_def]
    · simp [directorPolyDeriv]; ring
  · convert (((hc1.mul hc2).sub (hc0.mul hc3)).const_mul 2) using 1
    · ext τ; simp [directorPoly_two_def]
    · simp [directorPolyDeriv]; ring
  · convert ((((hc0.mul hc0).neg.sub (hc1.mul hc1)).add (hc2.mul hc2)).add (hc3.mul hc3))
      using 1
    · ext τ; simp [directorPoly_two_def]; ring
    · simp [directorPolyDeriv]; ring

private lemma directorPolyDeriv_poly_identity (i : Fin 3) (q q' : Fin 4 → ℝ) :
    (q ⬝ᵥ q) • ((q ⬝ᵥ q) • directorPolyDeriv i q q' - (2 * (q ⬝ᵥ q')) • directorPoly i q) =
      crossProduct (∑ j : Fin 3, (2 * ((quatGen j *ᵥ q) ⬝ᵥ q')) • directorPoly j q)
        (directorPoly i q) := by
  fin_cases i <;> ext k <;> fin_cases k <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      directorPoly_zero_def, directorPoly_one_def, directorPoly_two_def, directorPolyDeriv,
      cross_apply, Fin.sum_univ_three, Fin.sum_univ_four, dotProduct, mulVec, quatGen_zero_def,
      quatGen_one_def, quatGen_two_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

private lemma directorDeriv_eq_darboux_cross (i : Fin 3) {q : Fin 4 → ℝ} (hq : q ≠ 0)
    (q' : Fin 4 → ℝ) :
    (q ⬝ᵥ q)⁻¹ • directorPolyDeriv i q q' -
        ((2 * (q ⬝ᵥ q')) / (q ⬝ᵥ q) ^ 2) • directorPoly i q =
      crossProduct (darbouxVector q q') (director i q) := by
  have hq2 : q ⬝ᵥ q ≠ 0 := dot_self_ne_zero hq
  have hpoly := congrArg (((q ⬝ᵥ q) ^ 3)⁻¹ • ·) (directorPolyDeriv_poly_identity i q q')
  have hsimp : ((q ⬝ᵥ q) ^ 3)⁻¹ •
      ((q ⬝ᵥ q) • ((q ⬝ᵥ q) • directorPolyDeriv i q q' -
        (2 * (q ⬝ᵥ q')) • directorPoly i q)) =
      (q ⬝ᵥ q)⁻¹ • directorPolyDeriv i q q' -
        ((2 * (q ⬝ᵥ q')) / (q ⬝ᵥ q) ^ 2) • directorPoly i q := by
    rw [smul_smul, smul_sub, smul_smul, smul_smul]
    congr 1
    · congr 1; field_simp [hq2]
    · congr 1; field_simp [hq2]
  rw [hsimp] at hpoly
  rw [hpoly, darbouxVector_def, director_def, map_sum, LinearMap.sum_apply, map_sum,
    LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [quatStrain_apply, director_def, map_smul, LinearMap.smul_apply, smul_smul]
  congr 1; field_simp [hq2]

/-- Darboux frame transport ODE: along any differentiable quaternion path `q(τ)` with `q(s) ≠ 0`,
each director satisfies `dᵢ'(s) = u(q(s), q'(s)) × dᵢ(q(s))`. -/
theorem hasDerivWithinAt_director_eq_darboux_cross (i : Fin 3) {q : ℝ → Fin 4 → ℝ}
    {q' : Fin 4 → ℝ} {S : Set ℝ} {s : ℝ} (hq : HasDerivWithinAt q q' S s) (hqs : q s ≠ 0) :
    HasDerivWithinAt (fun τ ↦ director i (q τ))
      (crossProduct (darbouxVector (q s) q') (director i (q s))) S s := by
  have hdot : HasDerivWithinAt (fun τ ↦ q τ ⬝ᵥ q τ) (2 * (q s ⬝ᵥ q')) S s := by
    convert hasDerivWithinAt_dot_four hq hq using 1; rw [dotProduct_comm q' (q s)]; ring
  have hinv : HasDerivWithinAt (fun τ ↦ (q τ ⬝ᵥ q τ)⁻¹)
      (-((2 * (q s ⬝ᵥ q')) / (q s ⬝ᵥ q s) ^ 2)) S s := by
    convert hdot.inv (dot_self_ne_zero hqs) using 1; ring
  have hpoly := hasDerivWithinAt_directorPoly i hq
  have hprod : HasDerivWithinAt (fun τ ↦ (q τ ⬝ᵥ q τ)⁻¹ • directorPoly i (q τ))
      ((q s ⬝ᵥ q s)⁻¹ • directorPolyDeriv i (q s) q' -
        ((2 * (q s ⬝ᵥ q')) / (q s ⬝ᵥ q s) ^ 2) • directorPoly i (q s)) S s := by
    convert hinv.smul hpoly using 1; ext k; simp [sub_eq_add_neg, add_comm]
  rw [directorDeriv_eq_darboux_cross i hqs q'] at hprod
  simpa only [director_def] using hprod

/-- On `[0, l]` (`0 < l`), a `C¹` quaternion curve has unit length everywhere if and only if
`q(0) · q(0) = 1` and `q(s) · q'(s) = 0` for all `s ∈ [0, l]`. -/
theorem unit_quat_iff_initial_and_orthog_deriv {l : ℝ} (hl : 0 < l) {q : ℝ → Fin 4 → ℝ}
    (hq : ContDiffOn ℝ 1 q (Icc 0 l)) :
    (∀ s ∈ Icc 0 l, q s ⬝ᵥ q s = 1) ↔
      (q 0 ⬝ᵥ q 0 = 1 ∧ ∀ s ∈ Icc 0 l, q s ⬝ᵥ derivWithin q (Icc 0 l) s = 0) := by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) l) := uniqueDiffOn_Icc hl
  have hdiff : ∀ s ∈ Icc (0 : ℝ) l,
      HasDerivWithinAt q (derivWithin q (Icc 0 l) s) (Icc 0 l) s := fun s hs ↦
    (hq.differentiableOn one_ne_zero s hs).hasDerivWithinAt
  have hdot_deriv : ∀ s ∈ Icc (0 : ℝ) l,
      HasDerivWithinAt (fun τ ↦ q τ ⬝ᵥ q τ)
        (2 * (q s ⬝ᵥ derivWithin q (Icc 0 l) s)) (Icc 0 l) s := by
    intro s hs
    convert hasDerivWithinAt_dot_four (hdiff s hs) (hdiff s hs) using 1
    rw [dotProduct_comm (derivWithin q (Icc 0 l) s) (q s)]; ring
  constructor
  · intro hunit
    refine ⟨hunit 0 (left_mem_Icc.mpr hl.le), fun s hs ↦ ?_⟩
    have hcongr : HasDerivWithinAt (fun τ ↦ q τ ⬝ᵥ q τ) 0 (Icc 0 l) s :=
      (hasDerivWithinAt_const s (Icc 0 l) 1).congr (fun τ hτ ↦ hunit τ hτ) (hunit s hs)
    have heq0 : 2 * (q s ⬝ᵥ derivWithin q (Icc 0 l) s) = 0 := by
      rw [← (hdot_deriv s hs).derivWithin (hud s hs), hcongr.derivWithin (hud s hs)]
    linarith
  · rintro ⟨h0, horth⟩ s hs
    have hconst := eq_of_hasDerivWithinAt_zero (E := ℝ) (f := fun τ ↦ q τ ⬝ᵥ q τ) hl
      (fun t ht ↦ by simpa [horth t ht] using hdot_deriv t ht)
      hs (left_mem_Icc.mpr hl.le)
    rw [hconst, h0]

end DirectorKinematics

/-! ### 3. Constitutive Law, Augmented Lagrangian, Legendre Transform, and Hamiltonian System -/

section HamiltonianMechanics

/-- Continuous linear functional `w ↦ v ⬝ᵥ w` on `Fin n → ℝ`. -/
def dotCLM {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i

/-- Evaluation of `dotCLM v` on `w` equals the dot product `v ⬝ᵥ w`. -/
@[simp]
theorem dotCLM_apply {n : ℕ} (v w : Fin n → ℝ) : dotCLM v w = v ⬝ᵥ w := by
  simp [dotCLM, dotProduct]

private lemma hasFDerivAt_dot_right {n : ℕ} (v x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ v ⬝ᵥ y) (dotCLM v) x := by
  have h : (fun y : Fin n → ℝ ↦ v ⬝ᵥ y) = dotCLM v := by ext y; simp
  rw [h]; exact (dotCLM v).hasFDerivAt

/-- Linearly elastic strain energy density is nonnegative whenever all stiffnesses `Kᵢ(s) ≥ 0`. -/
theorem linearStrainEnergy_nonneg (K uHat : ℝ → Fin 3 → ℝ) (u : Fin 3 → ℝ) (s : ℝ)
    (hK : ∀ i, 0 ≤ K s i) : 0 ≤ linearStrainEnergy K uHat u s := by
  rw [linearStrainEnergy_apply]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (by positivity) (hK i)) (sq_nonneg _)

/-- At the unstressed intrinsic curvature `u = û(s)`, the strain energy vanishes. -/
theorem linearStrainEnergy_self_eq_zero (K uHat : ℝ → Fin 3 → ℝ) (s : ℝ) :
    linearStrainEnergy K uHat (uHat s) s = 0 := by
  simp [linearStrainEnergy_apply]

/-- At the unstressed intrinsic curvature `u = û(s)`, all internal moments vanish. -/
theorem linearMoment_self_eq_zero (K uHat : ℝ → Fin 3 → ℝ) (s : ℝ) (i : Fin 3) :
    linearMoment K uHat (uHat s) s i = 0 := by
  simp [linearMoment_apply]

/-- Fréchet derivative of the linearly elastic strain energy `u ↦ W(u - û(s); s)` is the
linear functional `du ↦ m(s) · du`. -/
theorem hasFDerivAt_linearStrainEnergy (K uHat : ℝ → Fin 3 → ℝ) (u : Fin 3 → ℝ) (s : ℝ) :
    HasFDerivAt (fun w ↦ linearStrainEnergy K uHat w s)
      (dotCLM (linearMoment K uHat u s)) u := by
  have hterm : ∀ i : Fin 3,
      HasFDerivAt (fun w : Fin 3 → ℝ ↦ (1 / 2 : ℝ) * K s i * (w i - uHat s i) ^ 2)
        ((linearMoment K uHat u s i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) u := by
    intro i
    have hp : HasFDerivAt (fun w : Fin 3 → ℝ ↦ w i - uHat s i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) u :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.sub_const
        (uHat s i)
    have hsq : HasFDerivAt (fun w : Fin 3 → ℝ ↦ (w i - uHat s i) ^ 2)
        ((2 * (u i - uHat s i)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) u := by
      simpa [pow_one] using hp.pow 2
    convert hsq.const_mul ((1 / 2 : ℝ) * K s i) using 1
    ext dw; simp [linearMoment_apply]; ring
  convert ((hterm 0).add ((hterm 1).add (hterm 2))) using 1
  · ext w; simp [linearStrainEnergy_apply, Fin.sum_univ_three, add_assoc]
  · simp [dotCLM, Fin.sum_univ_three, add_assoc]

/-- Transversely isotropic bending rigidity `E I` and torsional rigidity `E I / (1 + ν)` are
strictly positive for `0 < E`, `0 < I`, and `0 ≤ ν`. -/
theorem transverselyIsotropic_stiffness_pos {E I ν : ℝ} (hE : 0 < E) (hI : 0 < I) (hν : 0 ≤ ν) :
    0 < E * I ∧ 0 < E * I / (1 + ν) :=
  ⟨mul_pos hE hI, div_pos (mul_pos hE hI) (by linarith)⟩

/-- Conjugate quaternion momentum `μ = ∑ᵢ (2 / |q|²) mᵢ Bᵢ q + η q` associated with the
augmented Kirchhoff rod Lagrangian. -/
def augmentedMomentumQ (K uHat : ℝ → Fin 3 → ℝ) (q q' : Fin 4 → ℝ) (η s : ℝ) : Fin 4 → ℝ :=
  (∑ i : Fin 3,
    ((2 / (q ⬝ᵥ q)) * linearMoment K uHat (fun j ↦ quatStrain j q q') s i) •
      (quatGen i *ᵥ q)) + η • q

/-- Unfolding lemma for `augmentedMomentumQ`. -/
theorem augmentedMomentumQ_def (K uHat : ℝ → Fin 3 → ℝ) (q q' : Fin 4 → ℝ) (η s : ℝ) :
    augmentedMomentumQ K uHat q q' η s =
      (∑ i : Fin 3,
        ((2 / (q ⬝ᵥ q)) * linearMoment K uHat (fun j ↦ quatStrain j q q') s i) •
          (quatGen i *ᵥ q)) + η • q := by rfl

/-- Partial Fréchet derivative of `augmentedLagrangian` with respect to `q'` equals
`dotCLM (augmentedMomentumQ K uHat q q' η s)`. -/
theorem hasFDerivAt_augmentedLagrangian_qPrime (K uHat : ℝ → Fin 3 → ℝ)
    (r' : Fin 3 → ℝ) (q q' : Fin 4 → ℝ) (lam : Fin 3 → ℝ) (η s : ℝ) :
    HasFDerivAt (fun w' ↦ augmentedLagrangian K uHat r' q w' lam η s)
      (dotCLM (augmentedMomentumQ K uHat q q' η s)) q' := by
  have hu : HasFDerivAt (fun w' : Fin 4 → ℝ ↦ fun j : Fin 3 ↦ quatStrain j q w')
      (ContinuousLinearMap.pi fun j : Fin 3 ↦
        dotCLM ((2 / (q ⬝ᵥ q)) • (quatGen j *ᵥ q))) q' := by
    rw [hasFDerivAt_pi]
    intro j
    have heq : quatStrain j q =
        fun w' : Fin 4 → ℝ ↦ ((2 / (q ⬝ᵥ q)) • (quatGen j *ᵥ q)) ⬝ᵥ w' := by
      ext w'; simp [quatStrain_apply, smul_dotProduct]
    rw [heq]; exact hasFDerivAt_dot_right _ q'
  have hW := (hasFDerivAt_linearStrainEnergy K uHat (fun j ↦ quatStrain j q q') s).comp q' hu
  have hlam : HasFDerivAt (fun _ : Fin 4 → ℝ ↦ lam ⬝ᵥ (r' - director 2 q))
      (0 : (Fin 4 → ℝ) →L[ℝ] ℝ) q' :=
    hasFDerivAt_const _ q'
  have heta : HasFDerivAt (fun w' : Fin 4 → ℝ ↦ η * (q ⬝ᵥ w')) (dotCLM (η • q)) q' := by
    have heq : (fun w' : Fin 4 → ℝ ↦ η * (q ⬝ᵥ w')) = fun w' ↦ (η • q) ⬝ᵥ w' := by
      ext w'; simp [smul_dotProduct]
    rw [heq]; exact hasFDerivAt_dot_right _ q'
  have heq_fn : (fun w' ↦ augmentedLagrangian K uHat r' q w' lam η s) =
      ((fun w ↦ linearStrainEnergy K uHat w s) ∘ fun w' j ↦ quatStrain j q w') +
        (fun _ ↦ lam ⬝ᵥ (r' - director 2 q)) + fun w' ↦ η * (q ⬝ᵥ w') := by
    ext w'; simp [augmentedLagrangian_apply]
  rw [heq_fn]
  exact ((hW.add hlam).add heta).congr_fderiv (by
    ext dq'
    simp [augmentedMomentumQ_def, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four]; ring)

/-- Partial Fréchet derivative of `augmentedLagrangian` with respect to `r'` equals
`dotCLM lam`. -/
theorem hasFDerivAt_augmentedLagrangian_rPrime (K uHat : ℝ → Fin 3 → ℝ)
    (r' : Fin 3 → ℝ) (q q' : Fin 4 → ℝ) (lam : Fin 3 → ℝ) (η s : ℝ) :
    HasFDerivAt (fun w' ↦ augmentedLagrangian K uHat w' q q' lam η s) (dotCLM lam) r' := by
  have hc1 : HasFDerivAt
      (fun _ : Fin 3 → ℝ ↦ linearStrainEnergy K uHat (fun j ↦ quatStrain j q q') s)
      (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) r' :=
    hasFDerivAt_const _ r'
  have hlam : HasFDerivAt (fun w' : Fin 3 → ℝ ↦ lam ⬝ᵥ (w' - director 2 q)) (dotCLM lam) r' := by
    have heq : (fun w' : Fin 3 → ℝ ↦ lam ⬝ᵥ (w' - director 2 q)) =
        fun w' ↦ lam ⬝ᵥ w' - lam ⬝ᵥ director 2 q := by ext w'; simp [dotProduct_sub]
    rw [heq]; simpa using (hasFDerivAt_dot_right lam r').sub_const (lam ⬝ᵥ director 2 q)
  have heq_fn : (fun w' ↦ augmentedLagrangian K uHat w' q q' lam η s) =
      (fun _ ↦ linearStrainEnergy K uHat (fun j ↦ quatStrain j q q') s) +
        (fun w' ↦ lam ⬝ᵥ (w' - director 2 q)) +
        fun _ ↦ η * (q ⬝ᵥ q') := by
    ext w'; simp [augmentedLagrangian_apply]
  rw [heq_fn]
  exact ((hc1.add hlam).add (hasFDerivAt_const (𝕜 := ℝ) _ r')).congr_fderiv (by simp)

/-- Projecting `μ = augmentedMomentumQ K uHat q q' η s` onto `(1 / 2) Bⱼ q` recovers the
constitutive internal moment `mⱼ(s) = Kⱼ(s) (uⱼ - ûⱼ(s))` whenever `q ≠ 0`. -/
theorem hamiltonianMoment_augmentedMomentumQ {q : Fin 4 → ℝ} (hq : q ≠ 0)
    (K uHat : ℝ → Fin 3 → ℝ) (q' : Fin 4 → ℝ) (η s : ℝ) (j : Fin 3) :
    hamiltonianMoment j q (augmentedMomentumQ K uHat q q' η s) =
      linearMoment K uHat (fun k ↦ quatStrain k q q') s j := by
  have hq2 : q ⬝ᵥ q ≠ 0 := dot_self_ne_zero hq
  rw [hamiltonianMoment_apply, augmentedMomentumQ_def, add_dotProduct, sum_dotProduct,
    smul_dotProduct, dot_quatGen_self, smul_zero, add_zero, Finset.sum_eq_single j]
  · rw [smul_dotProduct, quatGen_mulVec_dot_quatGen_mulVec]; simp; field_simp [hq2]
  · intro i _ hij; rw [smul_dotProduct, quatGen_mulVec_dot_quatGen_mulVec]; simp [hij]
  · intro hmem; exact absurd (Finset.mem_univ j) hmem

/-- On the unit sphere `q · q = 1`, pairing `augmentedMomentumQ` with `q` recovers the
Lagrange multiplier `η`. -/
theorem augmentedMomentumQ_dot_self_of_unit {q : Fin 4 → ℝ} (hq : q ⬝ᵥ q = 1)
    (K uHat : ℝ → Fin 3 → ℝ) (q' : Fin 4 → ℝ) (η s : ℝ) :
    augmentedMomentumQ K uHat q q' η s ⬝ᵥ q = η := by
  rw [augmentedMomentumQ_def, add_dotProduct, sum_dotProduct]
  have hsum : ∑ i : Fin 3,
      (((2 / (q ⬝ᵥ q)) * linearMoment K uHat (fun j ↦ quatStrain j q q') s i) •
        (quatGen i *ᵥ q)) ⬝ᵥ q = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [smul_dotProduct, dotProduct_comm (quatGen i *ᵥ q) q, dot_quatGen_self, smul_zero]
  rw [hsum, zero_add, smul_dotProduct, hq, smul_eq_mul, mul_one]

/-- Legendre transformation of `augmentedLagrangian` along `|q| = 1`, `r' = d₃(q)`, `q · q' = 0`
yields `rodHamiltonian`. -/
theorem legendre_transform_eq_rodHamiltonian {q : Fin 4 → ℝ} (hq : q ⬝ᵥ q = 1)
    {r' : Fin 3 → ℝ} (hr' : r' = director 2 q) {q' : Fin 4 → ℝ} (hq' : q ⬝ᵥ q' = 0)
    {K uHat : ℝ → Fin 3 → ℝ} {s : ℝ} (hK : ∀ i, K s i ≠ 0)
    (r n : Fin 3 → ℝ) (η : ℝ) :
    let μ := augmentedMomentumQ K uHat q q' η s
    (n ⬝ᵥ r') + (μ ⬝ᵥ q') - augmentedLagrangian K uHat r' q q' n η s =
      rodHamiltonian K uHat r n q μ s := by
  intro μ
  have hm : ∀ i : Fin 3,
      hamiltonianMoment i q μ = linearMoment K uHat (fun k ↦ quatStrain k q q') s i :=
    hamiltonianMoment_augmentedMomentumQ (ne_zero_of_dot_self_eq_one hq) K uHat q' η s
  have hμq' : μ ⬝ᵥ q' =
      ∑ i : Fin 3, linearMoment K uHat (fun k ↦ quatStrain k q q') s i * quatStrain i q q' := by
    dsimp [μ]
    rw [augmentedMomentumQ_def, add_dotProduct, sum_dotProduct, smul_dotProduct, hq', smul_zero,
      add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_dotProduct, quatStrain_apply]; ring
  rw [augmentedLagrangian_apply, rodHamiltonian_apply, hr', sub_self, dotProduct_zero, add_zero,
    hq', mul_zero, add_zero, director_eq_directorPoly_of_unit 2 hq, hμq', linearStrainEnergy_apply]
  have hsum :
      (∑ i : Fin 3, linearMoment K uHat (fun k ↦ quatStrain k q q') s i * quatStrain i q q') -
        (∑ i : Fin 3, (1 / 2 : ℝ) * K s i * (quatStrain i q q' - uHat s i) ^ 2) =
      ∑ i : Fin 3,
        (hamiltonianMoment i q μ * uHat s i + hamiltonianMoment i q μ ^ 2 / (2 * K s i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hm i, linearMoment_apply]; have hKi : K s i ≠ 0 := hK i; field_simp [hKi]; ring
  linarith

/-- Fréchet derivative of `directorPoly 2` at `q` is the linear map given by
`director3JacobianMatrix q`. -/
theorem hasFDerivAt_directorPoly_two (q : Fin 4 → ℝ) :
    HasFDerivAt (directorPoly 2)
      (Matrix.toLin' (director3JacobianMatrix q)).toContinuousLinearMap q := by
  have hc : ∀ j : Fin 4,
      HasFDerivAt (fun x : Fin 4 → ℝ ↦ x j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j) q := fun _ ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) _).hasFDerivAt
  have hpi : HasFDerivAt (fun x (k : Fin 3) ↦ directorPoly 2 x k)
      (ContinuousLinearMap.pi fun k : Fin 3 ↦ dotCLM (director3JacobianMatrix q k)) q := by
    rw [hasFDerivAt_pi]
    intro k
    fin_cases k
    · convert (((hc 0).mul (hc 2)).add ((hc 1).mul (hc 3))).const_mul 2 using 1
      · ext x; simp [directorPoly_two_def]
      · ext dq; simp [director3JacobianMatrix_def, dotProduct, Fin.sum_univ_four]; ring
    · convert (((hc 1).mul (hc 2)).sub ((hc 0).mul (hc 3))).const_mul 2 using 1
      · ext x; simp [directorPoly_two_def]
      · ext dq; simp [director3JacobianMatrix_def, dotProduct, Fin.sum_univ_four]; ring
    · convert ((((hc 0).mul (hc 0)).neg.sub ((hc 1).mul (hc 1))).add ((hc 2).mul (hc 2))).add
        ((hc 3).mul (hc 3)) using 1
      · ext x; simp [directorPoly_two_def, sq]
      · ext dq; simp [director3JacobianMatrix_def, dotProduct, Fin.sum_univ_four]; ring
  exact hpi.congr_fderiv (by ext dq k; simp [mulVec])

/-- Evaluating `fderiv ℝ (directorPoly 2) q` on `dq` yields `director3JacobianMatrix q *ᵥ dq`. -/
theorem fderiv_directorPoly_two_apply (q dq : Fin 4 → ℝ) :
    fderiv ℝ (directorPoly 2) q dq = director3JacobianMatrix q *ᵥ dq := by
  rw [(hasFDerivAt_directorPoly_two q).fderiv]; rfl

/-- Exact Fréchet derivative of normalized `director 2` at `q ≠ 0` along `dq`, exhibiting the
radial correction term `-(2 (q · dq) / |q|⁴) directorPoly 2 q`. -/
theorem hasFDerivAt_director_two {q : Fin 4 → ℝ} (hq : q ≠ 0) :
    HasFDerivAt (director 2)
      ((q ⬝ᵥ q)⁻¹ • (Matrix.toLin' (director3JacobianMatrix q)).toContinuousLinearMap -
        ((2 / (q ⬝ᵥ q) ^ 2) •
          (dotCLM q).smulRight (directorPoly 2 q))) q := by
  have hc : ∀ j : Fin 4,
      HasFDerivAt (fun x : Fin 4 → ℝ ↦ x j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j) q := fun _ ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) _).hasFDerivAt
  have hdot : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x ⬝ᵥ x) ((2 : ℝ) • dotCLM q) q := by
    have hp : ∀ j : Fin 4, HasFDerivAt (fun x : Fin 4 → ℝ ↦ x j * x j)
        ((2 * q j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j) q := by
      intro j; convert (hc j).mul (hc j) using 1; ext dq; simp; ring
    convert ((hp 0).add ((hp 1).add ((hp 2).add (hp 3)))) using 1
    · ext x; simp [dotProduct, Fin.sum_univ_four, add_assoc]
    · ext dq; simp [dotCLM, Fin.sum_univ_four]; ring
  have hinv : HasFDerivAt (fun x : Fin 4 → ℝ ↦ (x ⬝ᵥ x)⁻¹)
      (-(((q ⬝ᵥ q) ^ 2)⁻¹ • ((2 : ℝ) • dotCLM q))) q := by
    have hcomp := (hasFDerivAt_inv (dot_self_ne_zero hq)).comp
      (f := fun x : Fin 4 → ℝ ↦ x ⬝ᵥ x) q hdot
    exact hcomp.congr_fderiv (by ext dq; simp [ContinuousLinearMap.toSpanSingleton_apply]; ring)
  have hprod := hinv.smul (hasFDerivAt_directorPoly_two q)
  have hdir : director 2 = (fun x : Fin 4 → ℝ ↦ (x ⬝ᵥ x)⁻¹) • directorPoly 2 := by
    ext x k; simp [director_def]
  rw [hdir]
  exact hprod.congr_fderiv (by
    ext dq k
    simp only [add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, dotCLM_apply]
    ring)

/-- Evaluating `fderiv ℝ (director 2) q` on `dq` for `q ≠ 0`. -/
theorem fderiv_director_two_apply {q : Fin 4 → ℝ} (hq : q ≠ 0) (dq : Fin 4 → ℝ) :
    fderiv ℝ (director 2) q dq =
      (q ⬝ᵥ q)⁻¹ • (director3JacobianMatrix q *ᵥ dq) -
        (2 * (q ⬝ᵥ dq) / (q ⬝ᵥ q) ^ 2) • directorPoly 2 q := by
  rw [(hasFDerivAt_director_two hq).fderiv]
  ext k
  simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, dotCLM_apply]; ring

/-- On the unit sphere `q · q = 1` and tangent subspace `q · dq = 0`, `fderiv ℝ (director 2) q dq`
coincides with `director3JacobianMatrix q *ᵥ dq`. -/
theorem fderiv_director_two_eq_of_unit_orthog {q dq : Fin 4 → ℝ}
    (hq : q ⬝ᵥ q = 1) (hdq : q ⬝ᵥ dq = 0) :
    fderiv ℝ (director 2) q dq = director3JacobianMatrix q *ᵥ dq := by
  rw [fderiv_director_two_apply (ne_zero_of_dot_self_eq_one hq) dq, hq, hdq]; simp

/-- Along the radial direction `dq = ![0, 0, 0, 1]` at the unit quaternion `q = ![0, 0, 0, 1]`,
`fderiv ℝ (director 2) q dq` differs from `director3JacobianMatrix q *ᵥ dq`. -/
theorem fderiv_director_two_ne_director3JacobianMatrix_at_e4 :
    let e4 : Fin 4 → ℝ := ![0, 0, 0, 1]
    e4 ⬝ᵥ e4 = 1 ∧ fderiv ℝ (director 2) e4 e4 ≠ director3JacobianMatrix e4 *ᵥ e4 := by
  intro e4
  have hunit : e4 ⬝ᵥ e4 = 1 := by simp [e4, dotProduct, Fin.sum_univ_four]
  refine ⟨hunit, ?_⟩
  rw [fderiv_director_two_apply (ne_zero_of_dot_self_eq_one hunit) e4, hunit]
  intro heq
  have h2 := congrFun heq 2
  simp [e4, director3JacobianMatrix_def, directorPoly_two_def, mulVec, dotProduct,
    Fin.sum_univ_four] at h2

/-- Partial Fréchet derivative of `rodHamiltonian` with respect to internal force `n` equals
`dotCLM (directorPoly 2 q)`. -/
theorem hasFDerivAt_rodHamiltonian_n (K uHat : ℝ → Fin 3 → ℝ)
    (r n : Fin 3 → ℝ) (q μ : Fin 4 → ℝ) (s : ℝ) :
    HasFDerivAt (fun w ↦ rodHamiltonian K uHat r w q μ s) (dotCLM (directorPoly 2 q)) n := by
  let c : ℝ := ∑ i : Fin 3,
    (hamiltonianMoment i q μ * uHat s i + hamiltonianMoment i q μ ^ 2 / (2 * K s i))
  have heq : (fun w ↦ rodHamiltonian K uHat r w q μ s) =
      fun w ↦ directorPoly 2 q ⬝ᵥ w + c := by
    ext w; simp [rodHamiltonian_apply, c, dotProduct_comm]
  rw [heq]; exact (hasFDerivAt_dot_right (directorPoly 2 q) n).add_const c

/-- Partial Fréchet derivative of `rodHamiltonian` with respect to position `r` is zero. -/
theorem hasFDerivAt_rodHamiltonian_r (K uHat : ℝ → Fin 3 → ℝ)
    (r n : Fin 3 → ℝ) (q μ : Fin 4 → ℝ) (s : ℝ) :
    HasFDerivAt (fun w ↦ rodHamiltonian K uHat w n q μ s) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) r := by
  have heq : (fun w ↦ rodHamiltonian K uHat w n q μ s) =
      fun _ ↦ rodHamiltonian K uHat r n q μ s := by
    ext w; simp [rodHamiltonian_apply]
  rw [heq]
  exact hasFDerivAt_const _ r

/-- Partial Fréchet derivative of `rodHamiltonian` with respect to impetus `μ` matches the
right-hand side of the quaternion Hamiltonian ODE. -/
theorem hasFDerivAt_rodHamiltonian_mu (K uHat : ℝ → Fin 3 → ℝ)
    (r n : Fin 3 → ℝ) (q μ : Fin 4 → ℝ) (s : ℝ) :
    HasFDerivAt (fun w ↦ rodHamiltonian K uHat r n q w s)
      (dotCLM (∑ j : Fin 3,
        (((K s j)⁻¹ * hamiltonianMoment j q μ + uHat s j) * (1 / 2 : ℝ)) •
          (quatGen j *ᵥ q))) μ := by
  have hm : ∀ j : Fin 3,
      HasFDerivAt (fun w : Fin 4 → ℝ ↦ hamiltonianMoment j q w)
        (dotCLM ((1 / 2 : ℝ) • (quatGen j *ᵥ q))) μ := by
    intro j
    have heq : (fun w : Fin 4 → ℝ ↦ hamiltonianMoment j q w) =
        fun w ↦ ((1 / 2 : ℝ) • (quatGen j *ᵥ q)) ⬝ᵥ w := by
      ext w; simp [hamiltonianMoment_apply, dotProduct_comm]
    rw [heq]; exact hasFDerivAt_dot_right _ μ
  have hterm : ∀ j : Fin 3,
      HasFDerivAt
        (fun w : Fin 4 → ℝ ↦
          hamiltonianMoment j q w * uHat s j + hamiltonianMoment j q w ^ 2 / (2 * K s j))
        (dotCLM ((((K s j)⁻¹ * hamiltonianMoment j q μ + uHat s j) * (1 / 2 : ℝ)) •
          (quatGen j *ᵥ q))) μ := by
    intro j
    convert ((hm j).const_mul (uHat s j)).add (((hm j).pow 2).const_mul (2 * K s j)⁻¹) using 1
    · ext w; simp [div_eq_mul_inv]; ring
    · refine ContinuousLinearMap.ext fun dμ ↦ ?_
      simp only [add_apply, smul_apply, smul_eq_mul, dotCLM_apply, smul_dotProduct]; ring
  let c0 : ℝ := n ⬝ᵥ directorPoly 2 q
  convert ((hterm 0).add ((hterm 1).add (hterm 2))).const_add c0 using 1
  · ext w; simp [rodHamiltonian_apply, c0, Fin.sum_univ_three, add_assoc]
  · refine ContinuousLinearMap.ext fun dμ ↦ ?_
    simp [dotCLM_apply, Fin.sum_univ_three, add_assoc]

/-- Partial Fréchet derivative of `rodHamiltonian` with respect to `q` equals the negative of
the right-hand side of the impetus Hamiltonian ODE. -/
theorem hasFDerivAt_rodHamiltonian_q (K uHat : ℝ → Fin 3 → ℝ)
    (r n : Fin 3 → ℝ) (q μ : Fin 4 → ℝ) (s : ℝ) :
    HasFDerivAt (fun w ↦ rodHamiltonian K uHat r n w μ s)
      (dotCLM ((director3JacobianMatrix q)ᵀ *ᵥ n -
        ∑ j : Fin 3,
          (((K s j)⁻¹ * hamiltonianMoment j q μ + uHat s j) * (1 / 2 : ℝ)) •
            (quatGen j *ᵥ μ))) q := by
  have hd3 : HasFDerivAt (fun w : Fin 4 → ℝ ↦ n ⬝ᵥ directorPoly 2 w)
      (dotCLM ((director3JacobianMatrix q)ᵀ *ᵥ n)) q := by
    have hcomp := (hasFDerivAt_dot_right n (directorPoly 2 q)).comp q
      (hasFDerivAt_directorPoly_two q)
    exact hcomp.congr_fderiv (by ext dq; simp [dotProduct_mulVec, mulVec_transpose])
  have hm : ∀ j : Fin 3,
      HasFDerivAt (fun w : Fin 4 → ℝ ↦ hamiltonianMoment j w μ)
        (dotCLM (-((1 / 2 : ℝ) • (quatGen j *ᵥ μ)))) q := by
    intro j
    have heq : (fun w : Fin 4 → ℝ ↦ hamiltonianMoment j w μ) =
        fun w ↦ (-((1 / 2 : ℝ) • (quatGen j *ᵥ μ))) ⬝ᵥ w := by
      ext w
      have hskew : μ ⬝ᵥ (quatGen j *ᵥ w) = -((quatGen j *ᵥ μ) ⬝ᵥ w) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, quatGen_transpose, neg_mulVec, neg_dotProduct]
      simp [hamiltonianMoment_apply, hskew, smul_dotProduct]
    rw [heq]; exact hasFDerivAt_dot_right _ q
  have hterm : ∀ j : Fin 3,
      HasFDerivAt
        (fun w : Fin 4 → ℝ ↦
          hamiltonianMoment j w μ * uHat s j + hamiltonianMoment j w μ ^ 2 / (2 * K s j))
        (dotCLM (-((((K s j)⁻¹ * hamiltonianMoment j q μ + uHat s j) * (1 / 2 : ℝ)) •
          (quatGen j *ᵥ μ)))) q := by
    intro j
    convert ((hm j).const_mul (uHat s j)).add (((hm j).pow 2).const_mul (2 * K s j)⁻¹) using 1
    · ext w; simp [div_eq_mul_inv]; ring
    · refine ContinuousLinearMap.ext fun dq ↦ ?_
      simp only [add_apply, smul_apply, smul_eq_mul, dotCLM_apply, smul_dotProduct,
        neg_dotProduct]; ring
  let f : Fin 3 → (Fin 4 → ℝ) → ℝ := fun j w ↦
    hamiltonianMoment j w μ * uHat s j + hamiltonianMoment j w μ ^ 2 / (2 * K s j)
  have heq_fn : (fun w ↦ rodHamiltonian K uHat r n w μ s) =
      (fun w ↦ n ⬝ᵥ directorPoly 2 w) + (f 0 + (f 1 + f 2)) := by
    ext w; simp [f, rodHamiltonian_apply, Fin.sum_univ_three, add_assoc]
  rw [heq_fn]
  refine (hd3.add ((hterm 0).add ((hterm 1).add (hterm 2)))).congr_fderiv ?_
  ext dq
  simp only [add_apply, dotCLM_apply, sub_dotProduct, add_dotProduct,
    neg_dotProduct, Fin.sum_univ_three]
  ring

/-- Along any Hamiltonian rod equilibrium on `[0, l]` (`0 < l`), `q(s) · q(s)` is conserved:
`q(s) · q(s) = q(0) · q(0)`. -/
theorem quat_norm_sq_eq_of_isRodHamiltonianEquilibriumOn {l : ℝ} (hl : 0 < l)
    {K uHat : ℝ → Fin 3 → ℝ} {r n : ℝ → Fin 3 → ℝ} {q μ : ℝ → Fin 4 → ℝ}
    (heq : IsRodHamiltonianEquilibriumOn K uHat l r n q μ) {s : ℝ} (hs : s ∈ Icc 0 l) :
    q s ⬝ᵥ q s = q 0 ⬝ᵥ q 0 := by
  rw [isRodHamiltonianEquilibriumOn_def] at heq
  obtain ⟨_, _, hqt, _⟩ := heq
  refine eq_of_hasDerivWithinAt_zero (E := ℝ) (f := fun τ ↦ q τ ⬝ᵥ q τ) hl (fun t ht ↦ ?_)
    hs (left_mem_Icc.mpr hl.le)
  have horth : q t ⬝ᵥ (∑ j : Fin 3,
      (((K t j)⁻¹ * hamiltonianMoment j (q t) (μ t) + uHat t j) * (1 / 2 : ℝ)) •
        (quatGen j *ᵥ q t)) = 0 := by
    rw [dotProduct_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [dotProduct_smul, dot_quatGen_self, smul_zero]
  convert hasDerivWithinAt_dot_four (hqt t ht) (hqt t ht) using 1
  rw [dotProduct_comm, horth]; ring

/-- Along any Hamiltonian rod equilibrium on `[0, l]` (`0 < l`) satisfying the natural tip
boundary condition, the internal force is constant and equal to the dead tip load: `n(s) = F`. -/
theorem internalForce_eq_tipLoad_of_equilibrium {l : ℝ} (hl : 0 < l)
    {K uHat : ℝ → Fin 3 → ℝ} {F Δ : Fin 3 → ℝ} {r n : ℝ → Fin 3 → ℝ} {q μ : ℝ → Fin 4 → ℝ}
    (heq : IsRodHamiltonianEquilibriumOn K uHat l r n q μ)
    (hbc : SatisfiesRodNaturalBC F Δ l r n q μ) {s : ℝ} (hs : s ∈ Icc 0 l) :
    n s = F := by
  rw [isRodHamiltonianEquilibriumOn_def] at heq
  rw [satisfiesRodNaturalBC_def] at hbc
  obtain ⟨_, hnt, _, _⟩ := heq
  rw [eq_of_hasDerivWithinAt_zero hl hnt hs (right_mem_Icc.mpr hl.le), sub_eq_zero.mp hbc.1]

private lemma director3JacobianMatrix_mulVec_self (q : Fin 4 → ℝ) :
    director3JacobianMatrix q *ᵥ q = (2 : ℝ) • directorPoly 2 q := by
  ext k; fin_cases k <;>
    simp [director3JacobianMatrix_def, directorPoly_two_def, mulVec, dotProduct,
      Fin.sum_univ_four] <;> ring

/-- Along any Hamiltonian rod equilibrium on `[0, l]` (`0 < l`), the gauge invariant
`μ(s) · q(s) + 2 r(s) · n(s)` is conserved and equals `μ(l) · q(l) + 2 r(l) · n(l)`. -/
theorem gauge_firstIntegral_eq_of_isRodHamiltonianEquilibriumOn {l : ℝ} (hl : 0 < l)
    {K uHat : ℝ → Fin 3 → ℝ} {r n : ℝ → Fin 3 → ℝ} {q μ : ℝ → Fin 4 → ℝ}
    (heq : IsRodHamiltonianEquilibriumOn K uHat l r n q μ) {s : ℝ} (hs : s ∈ Icc 0 l) :
    (μ s ⬝ᵥ q s) + 2 * (r s ⬝ᵥ n s) = (μ l ⬝ᵥ q l) + 2 * (r l ⬝ᵥ n l) := by
  rw [isRodHamiltonianEquilibriumOn_def] at heq
  obtain ⟨hrt, hnt, hqt, hμt⟩ := heq
  refine eq_of_hasDerivWithinAt_zero (E := ℝ)
    (f := fun τ ↦ (μ τ ⬝ᵥ q τ) + 2 * (r τ ⬝ᵥ n τ)) hl (fun t ht ↦ ?_)
    hs (right_mem_Icc.mpr hl.le)
  have hskew :
      ((∑ j : Fin 3,
        (((K t j)⁻¹ * hamiltonianMoment j (q t) (μ t) + uHat t j) * (1 / 2 : ℝ)) •
          (quatGen j *ᵥ μ t)) ⬝ᵥ q t) +
      (μ t ⬝ᵥ (∑ j : Fin 3,
        (((K t j)⁻¹ * hamiltonianMoment j (q t) (μ t) + uHat t j) * (1 / 2 : ℝ)) •
          (quatGen j *ᵥ q t))) = 0 := by
    rw [sum_dotProduct, dotProduct_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hsq : (quatGen j *ᵥ μ t) ⬝ᵥ q t = -(μ t ⬝ᵥ (quatGen j *ᵥ q t)) := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, quatGen_transpose,
        neg_mulVec, neg_dotProduct, dotProduct_comm]
    rw [smul_dotProduct, dotProduct_smul, hsq]; ring
  have heuler : ((director3JacobianMatrix (q t))ᵀ *ᵥ n t) ⬝ᵥ q t =
      2 * (directorPoly 2 (q t) ⬝ᵥ n t) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
      director3JacobianMatrix_mulVec_self, smul_dotProduct, dotProduct_comm]; ring
  convert (hasDerivWithinAt_dot_four (hμt t ht) (hqt t ht)).add
    ((hasDerivWithinAt_dot_three (hrt t ht) (hnt t ht)).const_mul 2) using 1
  rw [sub_dotProduct, dotProduct_zero, add_zero]; linarith

private lemma hasDerivAt_director_along_quatGen {q : Fin 4 → ℝ} (hq : q ⬝ᵥ q = 1)
    (i k : Fin 3) :
    HasDerivAt (fun τ : ℝ ↦ director k (q + τ • ((1 / 2 : ℝ) • (quatGen i *ᵥ q))))
      (crossProduct (director i q) (director k q)) 0 := by
  have hline : HasDerivAt (fun τ : ℝ ↦ q + τ • ((1 / 2 : ℝ) • (quatGen i *ᵥ q)))
      ((1 / 2 : ℝ) • (quatGen i *ᵥ q)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((1 / 2 : ℝ) • (quatGen i *ᵥ q))).const_add q
  have h0 : q + (0 : ℝ) • ((1 / 2 : ℝ) • (quatGen i *ᵥ q)) ≠ 0 := by
    simpa using ne_zero_of_dot_self_eq_one hq
  have hd : HasDerivWithinAt (fun τ : ℝ ↦ director k (q + τ • ((1 / 2 : ℝ) • (quatGen i *ᵥ q))))
      (crossProduct (darbouxVector (q + (0 : ℝ) • ((1 / 2 : ℝ) • (quatGen i *ᵥ q)))
        ((1 / 2 : ℝ) • (quatGen i *ᵥ q)))
        (director k (q + (0 : ℝ) • ((1 / 2 : ℝ) • (quatGen i *ᵥ q))))) univ 0 :=
    hasDerivWithinAt_director_eq_darboux_cross k hline.hasDerivWithinAt h0
  rw [hasDerivWithinAt_univ] at hd
  have hdarb : darbouxVector (q + (0 : ℝ) • ((1 / 2 : ℝ) • (quatGen i *ᵥ q)))
      ((1 / 2 : ℝ) • (quatGen i *ᵥ q)) = director i q := by
    simp only [zero_smul, add_zero, darbouxVector_def, quatStrain_apply, hq, div_one,
      dotProduct_smul, quatGen_mulVec_dot_quatGen_mulVec, smul_eq_mul, mul_ite, mul_zero]
    rw [Fin.sum_univ_three]; fin_cases i <;> simp
  rw [hdarb] at hd
  simpa only [zero_smul, add_zero] using hd

private lemma crossProduct_dot_cyclic (a b c : Fin 3 → ℝ) :
    a ⬝ᵥ crossProduct b c = crossProduct c a ⬝ᵥ b := by
  simp [crossProduct, dotProduct, Fin.sum_univ_three]; ring

/-- Directional derivative of the tip potential `E_l(r_l, q_l) = -F · (r_l + Υ(q_l))` along
`(1 / 2) Bᵢ q_l` at a unit quaternion `q_l` equals `-(Υ(q_l) × F) · dᵢ(q_l)`. -/
theorem directional_deriv_tipPotential_along_quatGen (F Δ r_l : Fin 3 → ℝ)
    {q_l : Fin 4 → ℝ} (hq : q_l ⬝ᵥ q_l = 1) (i : Fin 3) :
    HasDerivAt (fun τ : ℝ ↦ tipPotential F Δ r_l (q_l + τ • ((1 / 2 : ℝ) • (quatGen i *ᵥ q_l))))
      (-(crossProduct (leverArm Δ q_l) F ⬝ᵥ director i q_l)) 0 := by
  have hc : ∀ k : Fin 3, HasDerivAt
      (fun τ : ℝ ↦ Δ k • director k (q_l + τ • ((1 / 2 : ℝ) • (quatGen i *ᵥ q_l))))
      (Δ k • crossProduct (director i q_l) (director k q_l)) 0 := fun k ↦
    (hasDerivAt_director_along_quatGen hq i k).const_smul (Δ k)
  have hlever : HasDerivAt
      (fun τ : ℝ ↦ leverArm Δ (q_l + τ • ((1 / 2 : ℝ) • (quatGen i *ᵥ q_l))))
      (crossProduct (director i q_l) (leverArm Δ q_l)) 0 := by
    convert ((hc 0).add ((hc 1).add (hc 2))) using 1
    · ext τ; simp [leverArm_def, Fin.sum_univ_three, add_assoc]
    · simp [leverArm_def, map_add, map_smul, Fin.sum_univ_three, add_assoc]
  have hpot : HasDerivAt
      (fun τ : ℝ ↦ -(F ⬝ᵥ (r_l + leverArm Δ (q_l + τ • ((1 / 2 : ℝ) • (quatGen i *ᵥ q_l))))))
      (-(F ⬝ᵥ crossProduct (director i q_l) (leverArm Δ q_l))) 0 := by
    have hdot := HasFDerivAt.comp_hasDerivAt 0
      (hasFDerivAt_dot_right F _) (hlever.const_add r_l)
    convert hdot.neg using 1
    · ext τ; simp [dotProduct_add, add_comm]
    · simp
  simpa [tipPotential_apply, crossProduct_dot_cyclic] using hpot

/-- Equivalence between the projected transversality condition
`μ_l · ((1 / 2) Bᵢ q_l) + d/dτ|_{τ=0} E_l(r_l, q_l + τ (1 / 2) Bᵢ q_l) = 0` and the natural tip
moment boundary condition `mᵢ(l) - (Υ(q_l) × F) · dᵢ(q_l) = 0` at `q_l · q_l = 1`. -/
theorem natural_bc_moment_iff (F Δ r_l : Fin 3 → ℝ) {q_l : Fin 4 → ℝ} (hq : q_l ⬝ᵥ q_l = 1)
    (μ_l : Fin 4 → ℝ) (i : Fin 3) :
    (μ_l ⬝ᵥ ((1 / 2 : ℝ) • (quatGen i *ᵥ q_l))) +
        deriv (fun τ : ℝ ↦ tipPotential F Δ r_l (q_l + τ • ((1 / 2 : ℝ) • (quatGen i *ᵥ q_l))))
          0 = 0 ↔
      hamiltonianMoment i q_l μ_l - (crossProduct (leverArm Δ q_l) F ⬝ᵥ director i q_l) = 0 := by
  rw [(directional_deriv_tipPotential_along_quatGen F Δ r_l hq i).deriv, hamiltonianMoment_apply,
    dotProduct_smul, smul_eq_mul, ← sub_eq_add_neg]

end HamiltonianMechanics

end Papers.arxiv_2407_07601
