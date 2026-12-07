module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Calvetti, Erkki Somersalo,
   "Distributed Tikhonov regularization for ill-posed inverse problems from a Bayesian
   perspective", arXiv:2404.05956, https://arxiv.org/abs/2404.05956v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_05956.HierarchicalModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Iterative Alternating Sequential (IAS) Algorithm: Phase I, Phase II, and Monotone Descent

Formalization of Section 3 of D. Calvetti and E. Somersalo,
"Distributed Tikhonov regularization for ill-posed inverse problems from a Bayesian perspective"
(`arXiv:2404.05956`):

1. **Phase I — Updating `z` (`Section 3.1`, `Eq. (9)`)**:
   - Block-diagonal variance scaling `blockDiagScale`, inverse square root `blockDiagInvSqrt`,
     and whitened regularization operator `scaledRegMatrix M p θ = D_θ⁻¹/² M`.
   - Quadratic penalty equivalence `∑ ℓ, ‖z_ℓ‖₂² / θ_ℓ = ‖D_θ⁻¹/² z‖₂²`, full-column-rank
     preservation, variable change `ξ = L_θ x`, range-subspace orthogonality proving that any
     unconstrained minimizer `ξ*` of `phaseOneObj` automatically lies in `range(L_θ)`, and
     equivalence with the augmented least-squares objective (`Eq. (9)`).
   - Unique `x`-space Phase I update `phaseOneXUpdate` via `Matrix.genTikhonovSol`.
2. **Phase II — Updating the variances (`Eq. (10)`)**:
   - Non-dimensionalized scalar objective `phaseTwoScalarObj t η r lam`, derivative identity
     (`Eq. (10)`), closed-form unique global minimizers `gammaPhaseTwoSol` (`r = 1`, `η > 0`)
     and `invGammaPhaseTwoSol` (`r = -1`, `η < 0`), and implicit differentiation ODE (`line 365`)
     for general `r ≠ 0`.
3. **IAS Sequence and Monotone Objective Descent**:
   - Iterative Alternating Sequential sequence `iasGammaSeq` for the gamma hyperprior (`r = 1`),
     positivity preservation of variance iterates, and two-stage monotone decrease of the joint
     MAP functional `reducedMapObjective`.

## Main declarations

- `blockDiagScale`, `blockDiagInvSqrt`, `scaledRegMatrix`,
  `sum_vecL2NormSq_blockRestrict_div_eq`, `injective_scaledRegMatrix_mulVec`,
  `phaseOneObj`, `phaseOneObj_eq_proj_add_orth`, `mem_range_of_isMinOn_phaseOneObj`,
  `phaseOneObj_eq_augmented_leastSquares`, `phaseOneXUpdate`,
  `isMinOn_reducedMapObjective_left_iff_eq_phaseOneXUpdate`: Phase I variable change, range
  projection, augmented least squares, and unique variational characterization.
- `phaseTwoScalarObj`, `hasDerivAt_phaseTwoScalarObj`, `gammaPhaseTwoSol`,
  `isMinOn_phaseTwoScalarObj_gamma`, `invGammaPhaseTwoSol`,
  `isMinOn_phaseTwoScalarObj_invGamma`, `deriv_implicit_phaseTwo_ode`: Phase II optimality
  conditions, closed-form minimizers for `r = ±1`, and implicit ODE for general `r`.
- `iasGammaSeq`, `iasGammaSeq_theta_pos`, `reducedMapObjective_iasGammaSeq_step_le`:
  IAS iteration and monotone descent.

## Source correspondence

- `Napoli_2024_Article_4.tex`, Section 3 (`Section 3.1`,
  `Eqs. (9)–(10)`, lines 277–368).

## Formalization Notes

- In Section 3.1 (line 317), the bottom-right block dimension of `D_θ` is printed as `I_{k_ℓ}`
  rather than `I_{k_L}`; in line 325, `\theta = \theta^{t+1}` stands for the current iterate
  `\theta = \theta^t` being held fixed during Phase I.
-/

public section

open Filter MeasureTheory PaperLib Real Set
open scoped Matrix Topology

namespace Papers.arxiv_2404_05956

/-! ### 1. Phase I: Variance Scaling, Range Projection, and Augmented Least Squares (Section 3.1) -/

section PhaseOne

variable {m k L n : Type*}

/-- Block-diagonal covariance matrix `D_θ` with diagonal entries `θ (p i)` (`line 317`). -/
@[expose] def blockDiagScale [DecidableEq k] (p : k → L) (θ : L → ℝ) : Matrix k k ℝ :=
  Matrix.diagonal fun i ↦ θ (p i)

/-- Definitional expansion of `blockDiagScale`. -/
theorem blockDiagScale_def [DecidableEq k] (p : k → L) (θ : L → ℝ) :
    blockDiagScale p θ = Matrix.diagonal fun i ↦ θ (p i) := rfl

/-- Inverse square root `D_θ⁻¹/²` of the block-diagonal covariance matrix (`line 321`). -/
@[expose] noncomputable def blockDiagInvSqrt [DecidableEq k] (p : k → L) (θ : L → ℝ) :
    Matrix k k ℝ :=
  Matrix.diagonal fun i ↦ (Real.sqrt (θ (p i)))⁻¹

/-- Definitional expansion of `blockDiagInvSqrt`. -/
theorem blockDiagInvSqrt_def [DecidableEq k] (p : k → L) (θ : L → ℝ) :
    blockDiagInvSqrt p θ = Matrix.diagonal fun i ↦ (Real.sqrt (θ (p i)))⁻¹ := rfl

/-- Variance-whitened regularization operator `L_θ = D_θ⁻¹/² M` (`line 325`). -/
@[expose] noncomputable def scaledRegMatrix [Fintype k] [DecidableEq k] (M : Matrix k n ℝ)
    (p : k → L) (θ : L → ℝ) : Matrix k n ℝ :=
  blockDiagInvSqrt p θ * M

/-- Definitional expansion of `scaledRegMatrix`. -/
theorem scaledRegMatrix_def [Fintype k] [DecidableEq k] (M : Matrix k n ℝ) (p : k → L)
    (θ : L → ℝ) :
    scaledRegMatrix M p θ = blockDiagInvSqrt p θ * M := rfl

/-- Quadratic penalty identity `∑ ℓ, ‖z_ℓ‖₂² / θ_ℓ = ‖D_θ⁻¹/² z‖₂²` (`line 321`) for `θ > 0`. -/
theorem sum_vecL2NormSq_blockRestrict_div_eq [Fintype k] [Fintype L] [DecidableEq L] [DecidableEq k]
    (p : k → L) {θ : L → ℝ} (hθ : ∀ ℓ, 0 < θ ℓ) (z : k → ℝ) :
    ∑ ℓ : L, Matrix.vecL2NormSq (blockRestrict p ℓ z) / θ ℓ =
      Matrix.vecL2NormSq (blockDiagInvSqrt p θ *ᵥ z) := by
  simp only [Matrix.vecL2NormSq_def, blockRestrict_apply, blockDiagInvSqrt_def,
    Matrix.mulVec_diagonal]
  have hfib : (∑ ℓ : L, (∑ i : {i : k // p i = ℓ}, (z i.1) ^ 2) / θ ℓ) =
      ∑ s : Σ ℓ : L, {i : k // p i = ℓ}, (z s.2.1) ^ 2 / θ s.1 := by
    simp_rw [Finset.sum_div]
    exact (Fintype.sum_sigma fun s : Σ ℓ : L, {i : k // p i = ℓ} ↦ (z s.2.1) ^ 2 / θ s.1).symm
  rw [hfib]
  refine Fintype.sum_equiv (Equiv.sigmaFiberEquiv p) _
    (fun i ↦ ((Real.sqrt (θ (p i)))⁻¹ * z i) ^ 2) fun s ↦ ?_
  have hp : p s.2.1 = s.1 := s.2.2
  have hsq : Real.sqrt (θ s.1) ^ 2 = θ s.1 := Real.sq_sqrt (hθ s.1).le
  simp only [Equiv.sigmaFiberEquiv_apply, hp, mul_pow, inv_pow, hsq, div_eq_mul_inv, mul_comm]

/-- If `M` has full column rank (`Function.Injective M.mulVec`) and `θ > 0`, then `L_θ = D_θ⁻¹/² M`
also has full column rank. -/
theorem injective_scaledRegMatrix_mulVec [Fintype k] [Fintype n] [DecidableEq k] {M : Matrix k n ℝ}
    (hM : Function.Injective M.mulVec) (p : k → L) {θ : L → ℝ} (hθ : ∀ ℓ, 0 < θ ℓ) :
    Function.Injective (scaledRegMatrix M p θ).mulVec := by
  intro x y hxy
  apply hM
  ext i
  have hi := congr_fun hxy i
  simp only [scaledRegMatrix_def, ← Matrix.mulVec_mulVec, blockDiagInvSqrt_def,
    Matrix.mulVec_diagonal] at hi
  have hne : (Real.sqrt (θ (p i)))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (hθ (p i))).ne'
  exact mul_left_cancel₀ hne hi

/-- Transformed Phase I objective `G̃_θ(ξ) = (1/2) ‖b - A L_θ† ξ‖₂² + (1/2) ‖ξ‖₂²` (`line 329`). -/
@[expose] noncomputable def phaseOneObj [Fintype m] [Fintype k] [Fintype n] [DecidableEq k]
    (A : Matrix m n ℝ) (b : m → ℝ) (M : Matrix k n ℝ) (p : k → L) (θ : L → ℝ) (ξ : k → ℝ) : ℝ :=
  (1 / 2) * Matrix.vecL2NormSq (b - (A * (scaledRegMatrix M p θ).pinv) *ᵥ ξ) +
    (1 / 2) * Matrix.vecL2NormSq ξ

/-- Definitional expansion of `phaseOneObj`. -/
theorem phaseOneObj_def [Fintype m] [Fintype k] [Fintype n] [DecidableEq k]
    (A : Matrix m n ℝ) (b : m → ℝ) (M : Matrix k n ℝ) (p : k → L) (θ : L → ℝ) (ξ : k → ℝ) :
    phaseOneObj A b M p θ ξ =
      (1 / 2) * Matrix.vecL2NormSq (b - (A * (scaledRegMatrix M p θ).pinv) *ᵥ ξ) +
        (1 / 2) * Matrix.vecL2NormSq ξ := rfl

/-- Orthogonal decomposition of `phaseOneObj` along `P = L_θ L_θ†`: projecting `ξ` onto
`range(L_θ)` leaves the data misfit unchanged and drops `(1/2) ‖(1 - P) ξ‖₂²` (`line 331`). -/
theorem phaseOneObj_eq_proj_add_orth [Fintype m] [Fintype k] [Fintype n] [DecidableEq k]
    (A : Matrix m n ℝ) (b : m → ℝ) (M : Matrix k n ℝ) (p : k → L) (θ : L → ℝ) (ξ : k → ℝ) :
    let Lθ := scaledRegMatrix M p θ
    let P := Lθ * Lθ.pinv
    phaseOneObj A b M p θ ξ =
      phaseOneObj A b M p θ (P *ᵥ ξ) + (1 / 2) * Matrix.vecL2NormSq ((1 - P) *ᵥ ξ) := by
  intro Lθ P
  have hmisfit : (A * Lθ.pinv) *ᵥ (P *ᵥ ξ) = (A * Lθ.pinv) *ᵥ ξ := by
    rw [Matrix.mulVec_mulVec ξ (A * Lθ.pinv) P]
    congr 1
    calc (A * Lθ.pinv) * P = A * (Lθ.pinv * Lθ * Lθ.pinv) := by simp [P, Matrix.mul_assoc]
      _ = A * Lθ.pinv := by rw [Matrix.pinv_mul_self_mul_pinv]
  have hPsymm : Pᵀ = P := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.isHermitian_mul_pinv Lθ).eq
  have hPidem : P * P = P := by
    calc P * P = (Lθ * Lθ.pinv * Lθ) * Lθ.pinv := by simp [P, Matrix.mul_assoc]
      _ = P := by rw [Matrix.mul_pinv_mul_self]
  have horth : dotProduct (P *ᵥ ξ) ((1 - P) *ᵥ ξ) = 0 := by
    rw [← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, hPsymm,
      Matrix.vecMul_vecMul ξ P (1 - P), Matrix.mul_sub, Matrix.mul_one, hPidem, sub_self,
      Matrix.vecMul_zero, zero_dotProduct]
  have hsplit : ξ = P *ᵥ ξ + (1 - P) *ᵥ ξ := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_cancel]
  have hnorm : Matrix.vecL2NormSq ξ =
      Matrix.vecL2NormSq (P *ᵥ ξ) + Matrix.vecL2NormSq ((1 - P) *ᵥ ξ) := by
    conv_lhs => rw [hsplit]
    rw [Matrix.vecL2NormSq_add, horth, mul_zero, add_zero]
  rw [phaseOneObj_def, phaseOneObj_def]
  change (1 / 2) * Matrix.vecL2NormSq (b - (A * Lθ.pinv) *ᵥ ξ) + (1 / 2) * Matrix.vecL2NormSq ξ =
    (1 / 2) * Matrix.vecL2NormSq (b - (A * Lθ.pinv) *ᵥ (P *ᵥ ξ)) +
      (1 / 2) * Matrix.vecL2NormSq (P *ᵥ ξ) + (1 / 2) * Matrix.vecL2NormSq ((1 - P) *ᵥ ξ)
  rw [hmisfit, hnorm]
  ring

/-- Any unconstrained minimizer `ξ` of `phaseOneObj` automatically lies in `range(L_θ)`
(`line 331`). -/
theorem mem_range_of_isMinOn_phaseOneObj [Fintype m] [Fintype k] [Fintype n] [DecidableEq k]
    (A : Matrix m n ℝ) (b : m → ℝ) (M : Matrix k n ℝ) (p : k → L) (θ : L → ℝ)
    {ξ : k → ℝ} (hmin : IsMinOn (phaseOneObj A b M p θ) Set.univ ξ) :
    ξ ∈ Set.range (scaledRegMatrix M p θ).mulVec := by
  let Lθ := scaledRegMatrix M p θ
  let P := Lθ * Lθ.pinv
  have hle : phaseOneObj A b M p θ ξ ≤ phaseOneObj A b M p θ (P *ᵥ ξ) :=
    isMinOn_univ_iff.mp hmin (P *ᵥ ξ)
  have heq := phaseOneObj_eq_proj_add_orth A b M p θ ξ
  dsimp only [Lθ, P] at heq hle
  have horth_zero : (1 - P) *ᵥ ξ = 0 := by
    rw [← Matrix.vecL2NormSq_eq_zero_iff]
    have hnn := Matrix.vecL2NormSq_nonneg ((1 - P) *ᵥ ξ)
    linarith
  refine ⟨Lθ.pinv *ᵥ ξ, ?_⟩
  have hPξ : P *ᵥ ξ = ξ := by
    have hsub : ξ - P *ᵥ ξ = 0 := by
      simpa only [Matrix.sub_mulVec, Matrix.one_mulVec] using horth_zero
    exact (sub_eq_zero.mp hsub).symm
  rw [Matrix.mulVec_mulVec]
  exact hPξ

/-- Augmented least-squares equivalence (`Eq. (9)`, line 332):
`‖b - A L_θ† ξ‖₂² + ‖ξ‖₂² = ‖[A L_θ†; I] ξ - [b; 0]‖₂²`. -/
theorem phaseOneObj_eq_augmented_leastSquares [Fintype m] [Fintype k] [Fintype n] [DecidableEq k]
    (A : Matrix m n ℝ) (b : m → ℝ) (M : Matrix k n ℝ) (p : k → L) (θ : L → ℝ) (ξ : k → ℝ) :
    2 * phaseOneObj A b M p θ ξ =
      Matrix.vecL2NormSq
        (Matrix.of (Sum.elim (A * (scaledRegMatrix M p θ).pinv) (1 : Matrix k k ℝ)) *ᵥ ξ -
          Sum.elim b 0) := by
  rw [phaseOneObj_def]
  have hsum : Matrix.vecL2NormSq
      (Matrix.of (Sum.elim (A * (scaledRegMatrix M p θ).pinv) (1 : Matrix k k ℝ)) *ᵥ ξ -
        Sum.elim b 0) =
      Matrix.vecL2NormSq (b - (A * (scaledRegMatrix M p θ).pinv) *ᵥ ξ) +
        Matrix.vecL2NormSq ξ := by
    rw [Matrix.vecL2NormSq_def, Fintype.sum_sum_type, Matrix.vecL2NormSq_def,
      Matrix.vecL2NormSq_def]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
      change ((∑ x, (A * (scaledRegMatrix M p θ).pinv) i x * ξ x) - b i) ^ 2 =
        (b i - ∑ x, (A * (scaledRegMatrix M p θ).pinv) i x * ξ x) ^ 2
      ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
      change ((∑ j, (1 : Matrix k k ℝ) i j * ξ j) - 0) ^ 2 = ξ i ^ 2
      simp [Matrix.one_apply]
  rw [hsum]
  ring

/-- Exact `x`-space Phase I update `x^{t+1}` minimizing `x ↦ reducedMapObjective A b M p r β ϑ x θ`
via `Matrix.genTikhonovSol`. -/
@[expose] noncomputable def phaseOneXUpdate [Fintype m] [Fintype k] [Fintype n] [DecidableEq k]
    [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (M : Matrix k n ℝ) (p : k → L) (θ : L → ℝ) :
    n → ℝ :=
  Matrix.genTikhonovSol A (scaledRegMatrix M p θ) b 0 1

/-- Definitional expansion of `phaseOneXUpdate`. -/
theorem phaseOneXUpdate_def [Fintype m] [Fintype k] [Fintype n] [DecidableEq k] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (M : Matrix k n ℝ) (p : k → L) (θ : L → ℝ) :
    phaseOneXUpdate A b M p θ =
      Matrix.genTikhonovSol A (scaledRegMatrix M p θ) b 0 1 := rfl

/-- Decomposition of `reducedMapObjective` into `Matrix.genTikhonovObj` plus `priorPenalty`. -/
theorem reducedMapObjective_eq_genTikhonovObj_add [Fintype m] [Fintype k] [Fintype L] [Fintype n]
    [DecidableEq L] [DecidableEq k] (A : Matrix m n ℝ) (b : m → ℝ) (M : Matrix k n ℝ) (p : k → L)
    (r : ℝ) (β ϑ : L → ℝ) {θ : L → ℝ} (hθ : ∀ ℓ, 0 < θ ℓ) (x : n → ℝ) :
    reducedMapObjective A b M p r β ϑ x θ =
      Matrix.genTikhonovObj A (scaledRegMatrix M p θ) b 0 1 x + priorPenalty p r β ϑ θ := by
  have hcomm : Matrix.vecL2NormSq (b - A *ᵥ x) = Matrix.vecL2NormSq (A *ᵥ x - b) := by
    simp only [Matrix.vecL2NormSq_def, Pi.sub_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [reducedMapObjective_def, Matrix.genTikhonovObj_def, sub_zero,
    sum_vecL2NormSq_blockRestrict_div_eq p hθ (M *ᵥ x), scaledRegMatrix_def,
    ← Matrix.mulVec_mulVec, hcomm]

/-- When `ker(A) ∩ ker(M) = {0}` and `θ > 0`, `phaseOneXUpdate A b M p θ` is the unique global
minimizer of `x ↦ reducedMapObjective A b M p r β ϑ x θ`. -/
theorem isMinOn_reducedMapObjective_left_iff_eq_phaseOneXUpdate [Fintype m] [Fintype k] [Fintype L]
    [Fintype n] [DecidableEq L] [DecidableEq k] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ)
    {M : Matrix k n ℝ} (hker : Matrix.HasJointTrivialKernel A M) (p : k → L) (r : ℝ)
    (β ϑ : L → ℝ) {θ : L → ℝ} (hθ : ∀ ℓ, 0 < θ ℓ) (x : n → ℝ) :
    IsMinOn (fun y ↦ reducedMapObjective A b M p r β ϑ y θ) Set.univ x ↔
      x = phaseOneXUpdate A b M p θ := by
  have hkerθ : Matrix.HasJointTrivialKernel A (scaledRegMatrix M p θ) := by
    intro u hAu hLu
    apply hker u hAu
    ext i
    have hi := congr_fun hLu i
    simp only [scaledRegMatrix_def, ← Matrix.mulVec_mulVec, blockDiagInvSqrt_def,
      Matrix.mulVec_diagonal, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr (hθ (p i))).ne')
  have hiff : IsMinOn (fun y ↦ reducedMapObjective A b M p r β ϑ y θ) Set.univ x ↔
      IsMinOn (Matrix.genTikhonovObj A (scaledRegMatrix M p θ) b 0 1) Set.univ x := by
    simp only [isMinOn_univ_iff, reducedMapObjective_eq_genTikhonovObj_add A b M p r β ϑ hθ,
      add_le_add_iff_right]
  exact hiff.trans (Matrix.isMinOn_genTikhonovObj_iff_eq_sol (A := A)
    (L := scaledRegMatrix M p θ) (b := b) (v := 0) hkerθ zero_lt_one x)

end PhaseOne

/-! ### 2. Phase II: Non-Dimensionalized Scalar Objective, Closed Forms, and ODE (Section 3.2) -/

section PhaseTwo

/-- Non-dimensionalized scalar objective `g̃(λ) = t² / (2λ) + λ^r - η log λ` (`line 349`). -/
@[expose] noncomputable def phaseTwoScalarObj (t η r lam : ℝ) : ℝ :=
  t ^ 2 / (2 * lam) + lam ^ r - η * Real.log lam

/-- Definitional expansion of `phaseTwoScalarObj`. -/
theorem phaseTwoScalarObj_def (t η r lam : ℝ) :
    phaseTwoScalarObj t η r lam = t ^ 2 / (2 * lam) + lam ^ r - η * Real.log lam := rfl

/-- First-order derivative identity (`Eq. (10)`, line 353):
`g̃'(λ) = -t² / (2λ²) + r λ^(r - 1) - η / λ` for `λ > 0`. -/
theorem hasDerivAt_phaseTwoScalarObj (t η r : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (phaseTwoScalarObj t η r)
      (-t ^ 2 / (2 * lam ^ 2) + r * lam ^ (r - 1) - η / lam) lam := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (t ^ 2 / 2) * x⁻¹)
      ((t ^ 2 / 2) * (-(lam ^ 2)⁻¹)) lam :=
    (hasDerivAt_inv hlam.ne').const_mul (t ^ 2 / 2)
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ r) (r * lam ^ (r - 1)) lam :=
    Real.hasDerivAt_rpow_const (Or.inl hlam.ne')
  have h3 : HasDerivAt (fun x : ℝ ↦ η * Real.log x) (η * lam⁻¹) lam :=
    (Real.hasDerivAt_log hlam.ne').const_mul η
  have hcomb := (h1.add h2).sub h3
  convert hcomb using 1
  · ext x
    simp [phaseTwoScalarObj_def]
    ring
  · field_simp [hlam.ne']

/-- Closed-form Phase II minimizer for the gamma hyperprior (`r = 1`, `η > 0`, `line 357`):
`λ* = (1/2) (η + √(η² + 2t²))`. -/
@[expose] noncomputable def gammaPhaseTwoSol (t η : ℝ) : ℝ :=
  (1 / 2) * (η + Real.sqrt (η ^ 2 + 2 * t ^ 2))

/-- Definitional expansion of `gammaPhaseTwoSol`. -/
theorem gammaPhaseTwoSol_def (t η : ℝ) :
    gammaPhaseTwoSol t η = (1 / 2) * (η + Real.sqrt (η ^ 2 + 2 * t ^ 2)) := rfl

/-- Strict positivity of `gammaPhaseTwoSol t η` whenever `η > 0`. -/
theorem gammaPhaseTwoSol_pos (t : ℝ) {η : ℝ} (hη : 0 < η) :
    0 < gammaPhaseTwoSol t η := by
  rw [gammaPhaseTwoSol_def]
  have hsqrt : 0 ≤ Real.sqrt (η ^ 2 + 2 * t ^ 2) := Real.sqrt_nonneg _
  linarith

/-- Quadratic identity `(λ*)² - η λ* = t² / 2` satisfied by `λ* = gammaPhaseTwoSol t η`. -/
theorem gammaPhaseTwoSol_sq_sub (t η : ℝ) :
    gammaPhaseTwoSol t η ^ 2 - η * gammaPhaseTwoSol t η = t ^ 2 / 2 := by
  rw [gammaPhaseTwoSol_def]
  have hsq : Real.sqrt (η ^ 2 + 2 * t ^ 2) ^ 2 = η ^ 2 + 2 * t ^ 2 :=
    Real.sq_sqrt (by positivity)
  linear_combination (1 / 4) * hsq

/-- Global optimality and uniqueness of `gammaPhaseTwoSol t η` on `(0, ∞)` when `r = 1` and
`η > 0`. -/
theorem isMinOn_phaseTwoScalarObj_gamma (t : ℝ) {η : ℝ} (hη : 0 < η) {lam : ℝ} (hlam : 0 < lam) :
    phaseTwoScalarObj t η 1 (gammaPhaseTwoSol t η) ≤ phaseTwoScalarObj t η 1 lam ∧
      (phaseTwoScalarObj t η 1 (gammaPhaseTwoSol t η) = phaseTwoScalarObj t η 1 lam →
        lam = gammaPhaseTwoSol t η) := by
  set lamStar := gammaPhaseTwoSol t η
  have hlamStar : 0 < lamStar := gammaPhaseTwoSol_pos t hη
  have hquad : t ^ 2 / 2 = lamStar ^ 2 - η * lamStar := (gammaPhaseTwoSol_sq_sub t η).symm
  have hge : 0 ≤ lamStar - η := by
    have hsq : η ≤ Real.sqrt (η ^ 2 + 2 * t ^ 2) := by
      have : Real.sqrt (η ^ 2) ≤ Real.sqrt (η ^ 2 + 2 * t ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg t])
      rwa [Real.sqrt_sq hη.le] at this
    dsimp only [lamStar, gammaPhaseTwoSol]
    linarith
  have hlog : Real.log (lam / lamStar) ≤ lam / lamStar - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hlam hlamStar)
  have hdiff : phaseTwoScalarObj t η 1 lam - phaseTwoScalarObj t η 1 lamStar =
      (lamStar - η) * (lam - lamStar) ^ 2 / (lam * lamStar) +
        η * (lam / lamStar - 1 - Real.log (lam / lamStar)) := by
    simp only [phaseTwoScalarObj_def, rpow_one]
    rw [Real.log_div hlam.ne' hlamStar.ne', div_mul_eq_div_div, div_mul_eq_div_div, hquad]
    field_simp [hlam.ne', hlamStar.ne']
    ring
  have hterm1 : 0 ≤ (lamStar - η) * (lam - lamStar) ^ 2 / (lam * lamStar) :=
    div_nonneg (mul_nonneg hge (sq_nonneg _)) (mul_pos hlam hlamStar).le
  have hterm2 : 0 ≤ η * (lam / lamStar - 1 - Real.log (lam / lamStar)) :=
    mul_nonneg hη.le (sub_nonneg.mpr hlog)
  refine ⟨by linarith, fun heq ↦ ?_⟩
  have hzero2 : η * (lam / lamStar - 1 - Real.log (lam / lamStar)) = 0 := by linarith
  have hlog_eq : Real.log (lam / lamStar) = lam / lamStar - 1 := by
    have := (mul_eq_zero.mp hzero2).resolve_left hη.ne'
    linarith
  have hratio : lam / lamStar = 1 := by
    by_contra hne
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hlam hlamStar) hne
    linarith
  exact (div_eq_one_iff_eq hlamStar.ne').mp hratio

/-- Closed-form Phase II minimizer for the inverse gamma hyperprior (`r = -1`, `η < 0`, `line 361`):
`λ* = (1 / |η|) (t² / 2 + 1)`. -/
@[expose] noncomputable def invGammaPhaseTwoSol (t η : ℝ) : ℝ :=
  (1 / |η|) * (t ^ 2 / 2 + 1)

/-- Definitional expansion of `invGammaPhaseTwoSol`. -/
theorem invGammaPhaseTwoSol_def (t η : ℝ) :
    invGammaPhaseTwoSol t η = (1 / |η|) * (t ^ 2 / 2 + 1) := rfl

/-- Strict positivity of `invGammaPhaseTwoSol t η` whenever `η < 0`. -/
theorem invGammaPhaseTwoSol_pos (t : ℝ) {η : ℝ} (hη : η < 0) :
    0 < invGammaPhaseTwoSol t η := by
  rw [invGammaPhaseTwoSol_def]
  have habs : 0 < |η| := abs_pos.mpr hη.ne
  positivity

/-- Global optimality and uniqueness of `invGammaPhaseTwoSol t η` on `(0, ∞)` when `r = -1` and
`η < 0`. -/
theorem isMinOn_phaseTwoScalarObj_invGamma (t : ℝ) {η : ℝ} (hη : η < 0) {lam : ℝ}
    (hlam : 0 < lam) :
    phaseTwoScalarObj t η (-1) (invGammaPhaseTwoSol t η) ≤
      phaseTwoScalarObj t η (-1) lam ∧
      (phaseTwoScalarObj t η (-1) (invGammaPhaseTwoSol t η) =
        phaseTwoScalarObj t η (-1) lam → lam = invGammaPhaseTwoSol t η) := by
  set lamStar := invGammaPhaseTwoSol t η
  have hlamStar : 0 < lamStar := invGammaPhaseTwoSol_pos t hη
  have habs : |η| = -η := abs_of_neg hη
  have hprod : t ^ 2 / 2 + 1 = |η| * lamStar := by
    simp only [lamStar, invGammaPhaseTwoSol_def]
    field_simp [(abs_pos.mpr hη.ne).ne']
  have hlog : Real.log (lamStar / lam) ≤ lamStar / lam - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hlamStar hlam)
  have hdiff : phaseTwoScalarObj t η (-1) lam - phaseTwoScalarObj t η (-1) lamStar =
      |η| * (lamStar / lam - 1 - Real.log (lamStar / lam)) := by
    simp only [phaseTwoScalarObj_def, rpow_neg_one]
    have hsplit : t ^ 2 / (2 * lam) + lam⁻¹ = (t ^ 2 / 2 + 1) / lam := by ring
    have hsplitStar : t ^ 2 / (2 * lamStar) + lamStar⁻¹ = (t ^ 2 / 2 + 1) / lamStar := by ring
    rw [hsplit, hsplitStar, hprod, Real.log_div hlamStar.ne' hlam.ne', habs]
    field_simp [hlam.ne', hlamStar.ne']
    ring
  refine ⟨by nlinarith [abs_pos.mpr hη.ne], fun heq ↦ ?_⟩
  have hzero : lamStar / lam - 1 - Real.log (lamStar / lam) = 0 := by
    have : |η| * (lamStar / lam - 1 - Real.log (lamStar / lam)) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (abs_pos.mpr hη.ne).ne'
  have hlog_eq : Real.log (lamStar / lam) = lamStar / lam - 1 := by linarith
  have hratio : lamStar / lam = 1 := by
    by_contra hne
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hlamStar hlam) hne
    linarith
  exact ((div_eq_one_iff_eq hlam.ne').mp hratio).symm

/-- Initial condition at `t = 0` (`line 365`): for `r ≠ 0` and `β - (k_ℓ + 2) / (2r) > 0`,
`φ(0) = (β - (k_ℓ + 2) / (2r)) ^ (1 / r)` solves the stationarity equation `Eq. (10)`. -/
theorem phaseTwo_initial_stationarity {r β kReal : ℝ} (hr : r ≠ 0)
    (hpos : 0 < β - (kReal + 2) / (2 * r)) :
    let φ₀ := (β - (kReal + 2) / (2 * r)) ^ (1 / r)
    let η := r * β - (kReal + 2) / 2
    (-((0 : ℝ) ^ 2)) / (2 * φ₀ ^ 2) + r * φ₀ ^ (r - 1) - η / φ₀ = 0 := by
  intro φ₀ η
  have hφ₀_pos : 0 < φ₀ := Real.rpow_pos_of_pos hpos _
  have hφ₀_r : φ₀ ^ r = β - (kReal + 2) / (2 * r) := by
    simp only [φ₀, ← Real.rpow_mul hpos.le, one_div_mul_cancel hr, Real.rpow_one]
  have hφ₀_sub : φ₀ ^ (r - 1) = φ₀ ^ r / φ₀ := Real.rpow_sub_one hφ₀_pos.ne' r
  rw [hφ₀_sub, hφ₀_r]
  dsimp only [η]
  field_simp [hφ₀_pos.ne', hr]
  ring

/-- Implicit differentiation ODE for general `r ≠ 0` (`line 365`): if `φ : ℝ → ℝ` is
differentiable at `t` with `φ t > 0` and satisfies the first-order optimality condition
`-t² / (2 φ(t)²) + r φ(t)^(r - 1) - η / φ(t) = 0`, then
`φ'(t) = 2 t φ(t) / (2 r² φ(t)^(r + 1) + t²)`. -/
theorem deriv_implicit_phaseTwo_ode {r η t : ℝ} (hr : r ≠ 0) {φ : ℝ → ℝ}
    (hdiff : DifferentiableAt ℝ φ t) (hφ_pos : 0 < φ t)
    (hstat : ∀ s, -s ^ 2 / (2 * (φ s) ^ 2) + r * (φ s) ^ (r - 1) - η / φ s = 0) :
    deriv φ t = (2 * t * φ t) / (2 * r ^ 2 * (φ t) ^ (r + 1) + t ^ 2) := by
  have hpoly : ∀ s, 0 < φ s → -s ^ 2 + 2 * r * (φ s) ^ (r + 1) - 2 * η * φ s = 0 := by
    intro s hs
    have hs0 := hstat s
    have hr1 : (φ s) ^ (r + 1) = (φ s) ^ (r - 1) * (φ s) ^ 2 := by
      rw [← Real.rpow_two (φ s), ← Real.rpow_add hs]
      congr 1
      ring
    rw [hr1]
    field_simp [hs.ne'] at hs0
    linarith
  have hF : HasDerivAt (fun s ↦ -s ^ 2 + 2 * r * (φ s) ^ (r + 1) - 2 * η * φ s)
      (-2 * t + 2 * r * ((r + 1) * (φ t) ^ r * deriv φ t) - 2 * η * deriv φ t) t := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ -s ^ 2) (-2 * t) t := by
      convert (hasDerivAt_pow 2 t).neg using 1
      ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ 2 * r * (φ s) ^ (r + 1))
        (2 * r * ((r + 1) * (φ t) ^ r * deriv φ t)) t := by
      convert ((Real.hasDerivAt_rpow_const (p := r + 1) (Or.inl hφ_pos.ne')).comp t
        hdiff.hasDerivAt).const_mul (2 * r) using 1
      · ext s
        simp [Function.comp]
      · rw [add_sub_cancel_right]
    have hd3 : HasDerivAt (fun s : ℝ ↦ 2 * η * φ s) (2 * η * deriv φ t) t :=
      hdiff.hasDerivAt.const_mul (2 * η)
    exact (hd1.add hd2).sub hd3
  have hF_const : (fun s ↦ -s ^ 2 + 2 * r * (φ s) ^ (r + 1) - 2 * η * φ s) =ᶠ[𝓝 t] 0 := by
    filter_upwards [hdiff.continuousAt.eventually (lt_mem_nhds hφ_pos)] with s hs
    exact hpoly s hs
  have hd0 : -2 * t + 2 * r * ((r + 1) * (φ t) ^ r * deriv φ t) - 2 * η * deriv φ t = 0 := by
    have h0 := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hF_const
    exact hF.unique h0
  have hη : 2 * η * φ t = -t ^ 2 + 2 * r * (φ t) ^ (r + 1) := by
    linarith [hpoly t hφ_pos]
  have hr_add : (φ t) ^ (r + 1) = (φ t) ^ r * φ t := Real.rpow_add_one hφ_pos.ne' r
  have hden_pos : 0 < 2 * r ^ 2 * (φ t) ^ (r + 1) + t ^ 2 := by
    have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    have hpow : 0 < (φ t) ^ (r + 1) := Real.rpow_pos_of_pos hφ_pos _
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    positivity
  have hlin : (2 * r ^ 2 * (φ t) ^ (r + 1) + t ^ 2) * deriv φ t = 2 * t * φ t := by
    have h1 := congrArg (fun u ↦ φ t * u) hd0
    rw [mul_zero] at h1
    linear_combination h1 + deriv φ t * hη + 2 * r * (r + 1) * deriv φ t * hr_add
  exact eq_div_of_mul_eq hden_pos.ne' (by linarith)

end PhaseTwo

/-! ### 3. IAS Algorithm Iterates and Monotone Objective Descent (Section 3) -/

section IASSequence

variable {m k L n : Type*}

/-- Phase II block variance update for the gamma hyperprior (`r = 1`) given `z : k → ℝ`. -/
@[expose]
noncomputable def phaseTwoGammaUpdate [Fintype k] [DecidableEq L] (p : k → L) (β ϑ : L → ℝ)
    (z : k → ℝ) (ℓ : L) : ℝ :=
  ϑ ℓ * gammaPhaseTwoSol
    (Real.sqrt (Matrix.vecL2NormSq (blockRestrict p ℓ z) / ϑ ℓ))
    (β ℓ - ((blockCard p ℓ : ℝ) + 2) / 2)

/-- Definitional expansion of `phaseTwoGammaUpdate`. -/
theorem phaseTwoGammaUpdate_def [Fintype k] [DecidableEq L] (p : k → L) (β ϑ : L → ℝ) (z : k → ℝ)
    (ℓ : L) :
    phaseTwoGammaUpdate p β ϑ z ℓ =
      ϑ ℓ * gammaPhaseTwoSol
        (Real.sqrt (Matrix.vecL2NormSq (blockRestrict p ℓ z) / ϑ ℓ))
        (β ℓ - ((blockCard p ℓ : ℝ) + 2) / 2) := rfl

/-- Positivity of `phaseTwoGammaUpdate` when `ϑ ℓ > 0` and `η_ℓ = β ℓ - (k_ℓ + 2)/2 > 0`. -/
theorem phaseTwoGammaUpdate_pos [Fintype k] [DecidableEq L] (p : k → L) {β ϑ : L → ℝ}
    (hϑ : ∀ ℓ, 0 < ϑ ℓ) (hη : ∀ ℓ, 0 < β ℓ - ((blockCard p ℓ : ℝ) + 2) / 2) (z : k → ℝ) (ℓ : L) :
    0 < phaseTwoGammaUpdate p β ϑ z ℓ :=
  mul_pos (hϑ ℓ) (gammaPhaseTwoSol_pos _ (hη ℓ))

/-- `phaseTwoGammaUpdate` globally minimizes `θ ↦ reducedMapObjective A b M p 1 β ϑ x θ` over
`(0, ∞)^L`. -/
theorem isMinOn_reducedMapObjective_right_gamma [Fintype m] [Fintype k] [Fintype L] [Fintype n]
    [DecidableEq L] (A : Matrix m n ℝ) (b : m → ℝ) (M : Matrix k n ℝ) (p : k → L)
    {β ϑ : L → ℝ} (hϑ : ∀ ℓ, 0 < ϑ ℓ) (hη : ∀ ℓ, 0 < β ℓ - ((blockCard p ℓ : ℝ) + 2) / 2)
    (x : n → ℝ) {θ : L → ℝ} (hθ : ∀ ℓ, 0 < θ ℓ) :
    reducedMapObjective A b M p 1 β ϑ x (phaseTwoGammaUpdate p β ϑ (M *ᵥ x)) ≤
      reducedMapObjective A b M p 1 β ϑ x θ := by
  rw [reducedMapObjective_def, reducedMapObjective_def, priorPenalty_def, priorPenalty_def,
    add_assoc, add_assoc]
  refine add_le_add le_rfl ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  set t := Real.sqrt (Matrix.vecL2NormSq (blockRestrict p ℓ (M *ᵥ x)) / ϑ ℓ)
  set η := β ℓ - ((blockCard p ℓ : ℝ) + 2) / 2
  have ht2 : t ^ 2 = Matrix.vecL2NormSq (blockRestrict p ℓ (M *ᵥ x)) / ϑ ℓ :=
    Real.sq_sqrt (div_nonneg (Matrix.vecL2NormSq_nonneg _) (hϑ ℓ).le)
  have hrel : ∀ θval : ℝ, 0 < θval →
      (1 / 2) * (Matrix.vecL2NormSq (blockRestrict p ℓ (M *ᵥ x)) / θval) +
        ((θval / ϑ ℓ) ^ (1 : ℝ) - (1 * β ℓ - ((blockCard p ℓ : ℝ) + 2) / 2) *
          Real.log (θval / ϑ ℓ)) =
      phaseTwoScalarObj t η 1 (θval / ϑ ℓ) := by
    intro θval hθval
    simp only [phaseTwoScalarObj_def, ht2, η]
    field_simp [(hϑ ℓ).ne', hθval.ne']
    ring
  have hθstar : 0 < phaseTwoGammaUpdate p β ϑ (M *ᵥ x) ℓ :=
    phaseTwoGammaUpdate_pos p hϑ hη (M *ᵥ x) ℓ
  rw [hrel _ hθstar, hrel _ (hθ ℓ)]
  have hdiv : phaseTwoGammaUpdate p β ϑ (M *ᵥ x) ℓ / ϑ ℓ = gammaPhaseTwoSol t η := by
    rw [phaseTwoGammaUpdate_def]
    exact mul_div_cancel_left₀ _ (hϑ ℓ).ne'
  rw [hdiv]
  exact (isMinOn_phaseTwoScalarObj_gamma t (hη ℓ) (div_pos (hθ ℓ) (hϑ ℓ))).1

/-- Iterative Alternating Sequential (IAS) sequence `(x^t, θ^t)` for the gamma hyperprior (`r = 1`),
initialized at `θ^0 = ϑ` and `x^0 = phaseOneXUpdate A b M p ϑ` (`lines 290–305`). -/
@[expose]
noncomputable def iasGammaSeq [Fintype m] [Fintype k] [Fintype n] [DecidableEq k] [DecidableEq L]
    [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (M : Matrix k n ℝ) (p : k → L)
    (β ϑ : L → ℝ) : ℕ → (n → ℝ) × (L → ℝ)
  | 0 => (phaseOneXUpdate A b M p ϑ, ϑ)
  | t + 1 =>
    let θPrev := (iasGammaSeq A b M p β ϑ t).2
    let xNext := phaseOneXUpdate A b M p θPrev
    let θNext := phaseTwoGammaUpdate p β ϑ (M *ᵥ xNext)
    (xNext, θNext)

/-- Positivity of variance iterates `(iasGammaSeq ... t).2` for all `t ≥ 0`. -/
theorem iasGammaSeq_theta_pos [Fintype m] [Fintype k] [Fintype n] [DecidableEq k] [DecidableEq L]
    [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (M : Matrix k n ℝ) (p : k → L)
    {β ϑ : L → ℝ} (hϑ : ∀ ℓ, 0 < ϑ ℓ)
    (hη : ∀ ℓ, 0 < β ℓ - ((blockCard p ℓ : ℝ) + 2) / 2) (t : ℕ) (ℓ : L) :
    0 < (iasGammaSeq A b M p β ϑ t).2 ℓ := by
  induction t with
  | zero => exact hϑ ℓ
  | succ t _ => exact phaseTwoGammaUpdate_pos p hϑ hη _ ℓ

/-- Two-stage monotone objective descent along `iasGammaSeq`:
`G(x^{t+1}, θ^{t+1}) ≤ G(x^{t+1}, θ^t) ≤ G(x^t, θ^t)`. -/
theorem reducedMapObjective_iasGammaSeq_step_le [Fintype m] [Fintype k] [Fintype L] [Fintype n]
    [DecidableEq k] [DecidableEq L] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ)
    {M : Matrix k n ℝ} (hker : Matrix.HasJointTrivialKernel A M) (p : k → L)
    {β ϑ : L → ℝ} (hϑ : ∀ ℓ, 0 < ϑ ℓ)
    (hη : ∀ ℓ, 0 < β ℓ - ((blockCard p ℓ : ℝ) + 2) / 2) (t : ℕ) :
    let cur := iasGammaSeq A b M p β ϑ t
    let nxt := iasGammaSeq A b M p β ϑ (t + 1)
    reducedMapObjective A b M p 1 β ϑ nxt.1 nxt.2 ≤
      reducedMapObjective A b M p 1 β ϑ nxt.1 cur.2 ∧
    reducedMapObjective A b M p 1 β ϑ nxt.1 cur.2 ≤
      reducedMapObjective A b M p 1 β ϑ cur.1 cur.2 := by
  intro cur nxt
  have hθ_pos : ∀ ℓ, 0 < cur.2 ℓ := iasGammaSeq_theta_pos A b M p hϑ hη t
  have hphase2 : reducedMapObjective A b M p 1 β ϑ nxt.1 nxt.2 ≤
      reducedMapObjective A b M p 1 β ϑ nxt.1 cur.2 :=
    isMinOn_reducedMapObjective_right_gamma A b M p hϑ hη nxt.1 hθ_pos
  have hphase1 : reducedMapObjective A b M p 1 β ϑ nxt.1 cur.2 ≤
      reducedMapObjective A b M p 1 β ϑ cur.1 cur.2 :=
    isMinOn_univ_iff.mp
      ((isMinOn_reducedMapObjective_left_iff_eq_phaseOneXUpdate A b hker p 1 β ϑ hθ_pos nxt.1).mpr
        rfl) cur.1
  exact ⟨hphase2, hphase1⟩

end IASSequence

end Papers.arxiv_2404_05956
