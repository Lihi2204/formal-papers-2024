module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Carson, Ieva Daužickaitė,
   "A Comparison of Mixed Precision Iterative Refinement Approaches for Least-Squares Problems",
   arXiv:2405.18363 (v2), https://arxiv.org/abs/2405.18363v2
   (DOI: https://doi.org/10.1137/24m1664927, SIAM J. Matrix Anal. Appl., 2025). Original paper
   copyright (c) 2024-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2405_18363.LeastSquaresSystem
public import PaperLib.NumericalAnalysis.LinearAlgebra.IterativeRefinement.AugmentedSaddle

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Augmented System Iterative Refinement, QR Forward Bounds, and Scaling

Formalization of Section 4 and the split-preconditioned augmented system
of Section 7.2 of Carson and Daužickaitė, *A Comparison of Mixed Precision Iterative Refinement
Approaches for Least-Squares Problems* (`arXiv:2405.18363v2`):

1. **Augmented system & Algorithm 4.1 (`augmentedMatrix_mulVec_sumElim_ofLp_eq_iff`,
   `augmentedMatrix_mulVec_sumElim_ofLp_eq_iff_eq_trueSol`,
   `augmentedResidual`, `augmentedExactCorrection`, `augmentedExactStep`)**: equivalence of
   $\widetilde{A} [r;\, x] = [b;\, 0]$ with $(r, x) = (r^*, x^*)$ under full column rank, exact
   correction $(\delta r_i, \delta x_i) = (r^* - r_i, x^* - x_i)$ for arbitrary $(r_i, x_i)$, and
   one-step exact convergence.
2. **QR factorization & Lemma 4.1 (`augmentedSystem_qr_ldlt`, `augmentedQRSolve`,
   `augmentedSystem_qr_forward_error`, `augmentedSystem_qr_forward_error_of_frobenius_le`)**:
   block $L D L^T$ decomposition of $\widetilde{A}$, closed-form update Eq. (39),
   Björck's four-step QR solver, and forward error bounds for $\delta\hat{x}$ and $\delta\hat{r}$
   under Householder-QR perturbations.
3. **Correction at the true solution & Björck's recognition (`augmentedQRSolve_trueSol`,
   `BjorckRecognitionCond`, `one_le_rectCondNumber_le_chi`,
   `augmentedSystem_recognition_of_bjorckCond`)**: vanishing update $\delta x_i = 0$ at
   $x_i = x^*$, $1 \le \kappa_2(A) \le \chi$, and $\mathcal{O}(u)$ relative update bound under
   Eq. (49).
4. **Convergence conditions & Björck's dichotomy (`AugmentedXConvCond`,
   `AugmentedXConvCondSimplified`, `AugmentedRConvCond`, `bjorck_dichotomy_always_holds`,
   `bjorck_dichotomy_simplified_always_holds`, `bjorck_dichotomy_counterexamples`)**:
   sufficiency conditions for $\hat{x}_i \to x^*$ and $\hat{r}_i \to r^*$ (see
   `AugmentedConvergence.lean` for the coupled geometric convergence proofs), comparison with
   `GolubWilkinsonCond`, universal guarantee when $\chi^2 c_1 \le c_2$, and arbitrary-$m \times n$
   ($0 < n < m$) violation witnesses.
5. **Scaling & split preconditioning (`augmentedSystem_diagonal_scaling`,
   `l2CondNumber_scaledAugmentedMatrix_of_lt`, `optimal_scaling_l2CondNumber_scaledAugmentedMatrix`,
   `unscaled_l2CondNumber_augmentedMatrix`, `splitPrecond_augmented_eq_iff`)**: diagonal scaling
   to $\widetilde{A}_\alpha$, exact condition number $\kappa_2(\widetilde{A}_\alpha)$ and global
   optimality of $\alpha = 2^{-1/2}\sigma_{\min}(A)$ (for $n < m$), two-sided bound
   $\kappa_2(A) \le \kappa_2(\widetilde{A}_{\alpha_{\mathrm{opt}}}) \le 2\kappa_2(A)$
   (for all $m \ge n$), unscaled $\alpha = 1$ formula, and Section 7.2 QR split preconditioning.

## Source correspondence

- `main_final.tex`: Section 4 (`lines 462–742`, Eqs. (28)–(52), Algorithm 4.1, Lemma 4.1, `NB`)
  and Section 7.2 (`lines 1064–1086`).

## Formalization Notes

- In Section 4.4 (`main_final.tex:733, 735, 737`), both the exact formulas for `‖Ã_α⁻¹‖₂` and
  `κ₂(Ã_α)` and the global optimality of `α_opt = 2^{-1/2} σ_min(A)` over all `0 < α`
  require strict overdetermination `n < m` (when `m = n`, `null(Aᵀ) = {0}` so the `2α` branch is
  absent and `κ₂(Ã_α) → κ₂(A)` as `α → 0⁺`; see `scaledAugmentedMatrix_square_counterexamples` for
  explicit `2 × 2` counterexamples at `A₁ = I₂`, `α = 1/4` and `A₂ = 2 I₂`, `α = 1`). For all
  `m ≥ n` (`[Nonempty n]`), the upper bound `l2CondNumber_scaledAugmentedMatrix_le`, the exact
  evaluation `κ₂(Ã_{α_opt}) = (1 + √(1 + 8 κ₂(A)^2)) / 2`, and
  `κ₂(A) ≤ κ₂(Ã_{α_opt}) ≤ 2 κ₂(A)` hold.
-/

public section

open PaperLib PaperLib.Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2405_18363

/-! ### 1. Augmented system (Eq. (28)) and Algorithm 4.1 -/

section AugmentedSystemIR

private lemma toEuclideanLin_mul_apply {m n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] (A : Matrix m n ℝ) (B : Matrix n p ℝ)
    (x : EuclideanSpace ℝ p) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec])

private lemma norm_toEuclideanLin_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (v : EuclideanSpace ℝ n) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  simpa only [show (EuclideanSpace.equiv m ℝ).symm (M *ᵥ v.ofLp) = M.toEuclideanLin v from rfl]
    using M.l2_opNorm_mulVec v

private lemma opNorm_transpose_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (M : Matrix m n ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

/-- **Euclidean least-squares equivalence for the augmented system**: `(r, x)` solves
`augmentedMatrix A *ᵥ Sum.elim r.ofLp x.ofLp = Sum.elim b.ofLp 0` iff `r = b - A.toEuclideanLin x`
and `A.IsLeastSquaresSol b x`. -/
theorem augmentedMatrix_mulVec_sumElim_ofLp_eq_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b r : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    augmentedMatrix A *ᵥ Sum.elim r.ofLp x.ofLp = Sum.elim b.ofLp 0 ↔
      r = b - A.toEuclideanLin x ∧ A.IsLeastSquaresSol b x :=
  Matrix.augmentedMatrix_mulVec_sumElim_ofLp_eq_iff_isLeastSquaresSol A b r x

/-- **Unique solution equivalence for the augmented system under full column rank**:
when `Function.Injective A.mulVec`, `(r, x)` solves the augmented system iff `x = trueSol A b` and
`r = trueResidual A b`. -/
theorem augmentedMatrix_mulVec_sumElim_ofLp_eq_iff_eq_trueSol {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    (b r : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    augmentedMatrix A *ᵥ Sum.elim r.ofLp x.ofLp = Sum.elim b.ofLp 0 ↔
      x = trueSol A b ∧ r = trueResidual A b := by
  rw [augmentedMatrix_mulVec_sumElim_ofLp_eq_iff, isLeastSquaresSol_iff_eq_trueSol hA, and_comm]
  exact and_congr_right fun hx ↦ by rw [hx, trueResidual_def]

/-- Exact augmented residual pair `(f_i, g_i) = (b - r_i - A x_i, -Aᵀ r_i)` for the
$(m + n) \times (m + n)$ saddle-point system. -/
@[expose] noncomputable def augmentedResidual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (rx : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
  (b - rx.1 - A.toEuclideanLin rx.2, -(Aᵀ.toEuclideanLin rx.1))

theorem augmentedResidual_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (rx : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    augmentedResidual A b rx =
      (b - rx.1 - A.toEuclideanLin rx.2, -(Aᵀ.toEuclideanLin rx.1)) := rfl

@[simp, grind =] theorem augmentedResidual_fst {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (rx : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    (augmentedResidual A b rx).1 = b - rx.1 - A.toEuclideanLin rx.2 := rfl

@[simp, grind =] theorem augmentedResidual_snd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (rx : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    (augmentedResidual A b rx).2 = -(Aᵀ.toEuclideanLin rx.1) := rfl

/-- Block vector identity `[f_i; g_i] = [b; 0] - Ã [r_i; x_i]` for `augmentedResidual`. -/
theorem augmentedResidual_sumElim_ofLp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (rx : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    Sum.elim (augmentedResidual A b rx).1.ofLp (augmentedResidual A b rx).2.ofLp =
      Sum.elim b.ofLp 0 - augmentedMatrix A *ᵥ Sum.elim rx.1.ofLp rx.2.ofLp := by
  rw [Matrix.augmentedMatrix_mulVec_sumElim]
  ext (i | j) <;> simp [augmentedResidual_def, Matrix.toEuclideanLin, sub_sub]

@[simp, grind =] theorem augmentedResidual_lsSystemResidual {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n)) :
    augmentedResidual A b (lsSystemResidual A b x_i, x_i) =
      (0, -(Aᵀ.toEuclideanLin (lsSystemResidual A b x_i))) := by
  ext : 1 <;> simp [augmentedResidual_def, lsSystemResidual_def, sub_sub_cancel]

@[simp, grind =] theorem augmentedResidual_trueSol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b r_i : EuclideanSpace ℝ (Fin m)) :
    augmentedResidual A b (r_i, trueSol A b) =
      (trueResidual A b - r_i, -(Aᵀ.toEuclideanLin r_i)) := by
  ext : 1
  · simp only [augmentedResidual_fst, trueResidual_def]; abel
  · rfl

theorem augmentedResidual_truePair {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    augmentedResidual A b (trueResidual A b, trueSol A b) = (0, 0) := by simp

/-- Exact augmented correction `(δr_i, δx_i) = Ã⁻¹ [f_i; g_i]` solving the augmented
correction equation. -/
@[expose] noncomputable def augmentedExactCorrection {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (rx : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
  let fg := augmentedResidual A b rx
  (A.complRangeProjector.toEuclideanLin fg.1 + A.pinvᵀ.toEuclideanLin fg.2,
    A.pinv.toEuclideanLin fg.1 - (Aᵀ * A)⁻¹.toEuclideanLin fg.2)

theorem augmentedExactCorrection_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (rx : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    augmentedExactCorrection A b rx =
      (A.complRangeProjector.toEuclideanLin (augmentedResidual A b rx).1 +
          A.pinvᵀ.toEuclideanLin (augmentedResidual A b rx).2,
        A.pinv.toEuclideanLin (augmentedResidual A b rx).1 -
          (Aᵀ * A)⁻¹.toEuclideanLin (augmentedResidual A b rx).2) := rfl

theorem augmentedMatrix_mulVec_augmentedExactCorrection {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    (b : EuclideanSpace ℝ (Fin m)) (rx : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    augmentedMatrix A *ᵥ
        Sum.elim (augmentedExactCorrection A b rx).1.ofLp
          (augmentedExactCorrection A b rx).2.ofLp =
      Sum.elim (augmentedResidual A b rx).1.ofLp (augmentedResidual A b rx).2.ofLp :=
  (Matrix.augmentedMatrix_mulVec_sumElim_eq_iff_of_mulVec_injective hA _ _ _ _).mpr ⟨rfl, rfl⟩

theorem augmentedMatrix_mulVec_eq_augmentedResidual_iff {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    (b : EuclideanSpace ℝ (Fin m)) (rx : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))
    (δr : EuclideanSpace ℝ (Fin m)) (δx : EuclideanSpace ℝ (Fin n)) :
    augmentedMatrix A *ᵥ Sum.elim δr.ofLp δx.ofLp =
        Sum.elim (augmentedResidual A b rx).1.ofLp (augmentedResidual A b rx).2.ofLp ↔
      (δr, δx) = augmentedExactCorrection A b rx := by
  rw [Matrix.augmentedMatrix_mulVec_sumElim_eq_iff_of_mulVec_injective hA, Prod.ext_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨WithLp.ofLp_injective 2 h1, WithLp.ofLp_injective 2 h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨congrArg WithLp.ofLp h1, congrArg WithLp.ofLp h2⟩⟩

/-- **Exact correction identity for arbitrary `(r_i, x_i)`**: under full column rank,
`augmentedExactCorrection A b (r_i, x_i) = (r* - r_i, x* - x_i)` even when `r_i ≠ b - A x_i`. -/
theorem augmentedExactCorrection_eq_sub {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) (b : EuclideanSpace ℝ (Fin m))
    (rx : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    augmentedExactCorrection A b rx = (trueResidual A b - rx.1, trueSol A b - rx.2) := by
  symm
  rw [← augmentedMatrix_mulVec_eq_augmentedResidual_iff hA b rx,
    augmentedResidual_sumElim_ofLp, Matrix.augmentedMatrix_mulVec_sumElim,
    Matrix.augmentedMatrix_mulVec_sumElim]
  have hsol : augmentedMatrix A *ᵥ
      Sum.elim (trueResidual A b).ofLp (trueSol A b).ofLp = Sum.elim b.ofLp 0 :=
    (augmentedMatrix_mulVec_sumElim_ofLp_eq_iff_eq_trueSol hA b _ _).mpr ⟨rfl, rfl⟩
  rw [Matrix.augmentedMatrix_mulVec_sumElim] at hsol
  have h1 : (trueResidual A b).ofLp + A *ᵥ (trueSol A b).ofLp = b.ofLp :=
    funext fun i ↦ congrFun hsol (Sum.inl i)
  have h2 : Aᵀ *ᵥ (trueResidual A b).ofLp = 0 := funext fun j ↦ congrFun hsol (Sum.inr j)
  ext (i | j)
  · simp only [Sum.elim_inl, WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply]
    have h1i : (trueResidual A b).ofLp i + (A *ᵥ (trueSol A b).ofLp) i = b.ofLp i := congrFun h1 i
    linarith
  · simp [Matrix.mulVec_sub, h2]

@[simp, grind =] theorem augmentedExactCorrection_trueSol {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    (b r_i : EuclideanSpace ℝ (Fin m)) :
    augmentedExactCorrection A b (r_i, trueSol A b) = (trueResidual A b - r_i, 0) := by
  rw [augmentedExactCorrection_eq_sub hA, sub_self]

@[simp, grind =] theorem augmentedExactCorrection_truePair {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    augmentedExactCorrection A b (trueResidual A b, trueSol A b) = (0, 0) := by
  simp [augmentedExactCorrection_def]

/-- Exact one-step augmented refinement iterate `(r_{i+1}, x_{i+1}) = (r_i + δr_i, x_i + δx_i)`
for the augmented system approach. -/
@[expose] noncomputable def augmentedExactStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (rx : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
  let d := augmentedExactCorrection A b rx
  (rx.1 + d.1, rx.2 + d.2)

theorem augmentedExactStep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (rx : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    augmentedExactStep A b rx =
      (rx.1 + (augmentedExactCorrection A b rx).1, rx.2 + (augmentedExactCorrection A b rx).2) :=
  rfl

/-- **Exact one-step convergence of the augmented system approach**: under full column rank,
`augmentedExactStep A b (r_i, x_i) = (trueResidual A b, trueSol A b)` for every `(r_i, x_i)`. -/
theorem augmentedExactStep_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) (b : EuclideanSpace ℝ (Fin m))
    (rx : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    augmentedExactStep A b rx = (trueResidual A b, trueSol A b) := by
  rw [augmentedExactStep_def, augmentedExactCorrection_eq_sub hA]
  ext : 1 <;> simp

end AugmentedSystemIR

/-! ### 2. Solving via QR decomposition (Section 4.1) and Lemma 4.1 -/

section AugmentedQRSolverAndForwardError

private lemma padRows_eq_padRows_one_mul {m n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.padRows m R = Matrix.padRows m (1 : Matrix (Fin n) (Fin n) ℝ) * R := by
  ext i j; rw [Matrix.padRows_apply, Matrix.mul_apply]
  by_cases hi : i.val < n <;> simp [Matrix.padRows_apply, hi, Matrix.one_apply]

private lemma isUnitaryCols_mul_padRows_one {m n : ℕ} (hnm : n ≤ m)
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q ∈ Matrix.unitaryGroup (Fin m) ℝ) :
    (Q * Matrix.padRows m (1 : Matrix (Fin n) (Fin n) ℝ)).IsUnitaryCols :=
  (Matrix.IsUnitaryCols.of_mem_unitaryGroup hQ).mul <| by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_padRows_mul_padRows hnm, Matrix.transpose_one, Matrix.one_mul]

/-- **Block `L D Lᵀ` factorization of `Ã`** from a full QR factorization `A = Q * padRows m R`. -/
theorem augmentedSystem_qr_ldlt {m n : ℕ} (hnm : n ≤ m) {A : Matrix (Fin m) (Fin n) ℝ}
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q ∈ Matrix.unitaryGroup (Fin m) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hA : A = Q * Matrix.padRows m R) :
    let L := Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0
      ((Matrix.padRows m R)ᵀ * Qᵀ) (1 : Matrix (Fin n) (Fin n) ℝ)
    let D := Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0 (-(Rᵀ * R))
    augmentedMatrix A = L * D * Lᵀ :=
  Matrix.augmentedMatrix_eq_ldl_of_qr hnm hQ hA

/-- Björck's four-step QR solver for the augmented correction system on `EuclideanSpace`. -/
@[expose] noncomputable def augmentedQRSolve {m n : ℕ} (hnm : n ≤ m)
    (Q : Matrix (Fin m) (Fin m) ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m)) (g : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
  let sol := Matrix.augmentedQRExactSolve hnm Q R f.ofLp g.ofLp
  (WithLp.toLp 2 sol.1, WithLp.toLp 2 sol.2)

theorem augmentedQRSolve_def {m n : ℕ} (hnm : n ≤ m) (Q : Matrix (Fin m) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin m)) (g : EuclideanSpace ℝ (Fin n)) :
    augmentedQRSolve hnm Q R f g =
      (WithLp.toLp 2 (Matrix.augmentedQRExactSolve hnm Q R f.ofLp g.ofLp).1,
        WithLp.toLp 2 (Matrix.augmentedQRExactSolve hnm Q R f.ofLp g.ofLp).2) := rfl

/-- Explicit four-step evaluation of `augmentedQRSolve`. -/
theorem augmentedQRSolve_four_step_eq {m n : ℕ} (hnm : n ≤ m) (Q : Matrix (Fin m) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n)) :
    let h := (Rᵀ)⁻¹.toEuclideanLin g
    let k := Qᵀ *ᵥ f.ofLp
    let k₁ := Matrix.vecTop hnm k
    let k₂ := Matrix.vecBot hnm k
    augmentedQRSolve hnm Q R f g =
      (Q.toEuclideanLin (WithLp.toLp 2 (Matrix.vecJoin hnm h.ofLp k₂)),
        R⁻¹.toEuclideanLin (WithLp.toLp 2 k₁ - h)) := by
  ext : 1 <;> exact WithLp.ofLp_injective 2 (by
    simp [augmentedQRSolve_def, Matrix.augmentedQRExactSolve_def, Matrix.toEuclideanLin,
      Matrix.mulVec_sub, Matrix.mulVec_mulVec])

/-- **Closed-form block QR update identity** equating `augmentedQRSolve` with the exact
augmented inverse action. -/
theorem augmentedQRSolve_eq_closedForm {m n : ℕ} (hnm : n ≤ m)
    {A : Matrix (Fin m) (Fin n) ℝ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin m) ℝ) {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R)
    (hA : A = Q * Matrix.padRows m R) (f : EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n)) :
    augmentedQRSolve hnm Q R f g =
      ((Q * Matrix.padDiagBot m n * Qᵀ).toEuclideanLin f +
          (Q * Matrix.padRows m (Rᵀ)⁻¹).toEuclideanLin g,
        (Matrix.padRows m (R⁻¹)ᵀ)ᵀ.toEuclideanLin (Qᵀ.toEuclideanLin f) -
          (R⁻¹ * (Rᵀ)⁻¹).toEuclideanLin g) := by
  have hQ₁ := isUnitaryCols_mul_padRows_one hnm hQ
  have hpinv : A.pinv = R⁻¹ * (Q * Matrix.padRows m 1)ᵀ :=
    hQ₁.pinv_eq_inv_mul_transpose hR (by rw [hA, padRows_eq_padRows_one_mul, ← Matrix.mul_assoc])
  have hpinvT : A.pinvᵀ = Q * Matrix.padRows m (Rᵀ)⁻¹ := by
    rw [hpinv, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
      Matrix.mul_assoc]
    congr 1; ext i j
    by_cases hi : i.val < n <;> simp [Matrix.padRows_apply, Matrix.mul_apply, Matrix.one_apply, hi]
  have hpinv_eq : A.pinv = (Matrix.padRows m (R⁻¹)ᵀ)ᵀ * Qᵀ := by
    rw [hpinv, Matrix.transpose_mul, ← Matrix.mul_assoc]; congr 1
    rw [padRows_eq_padRows_one_mul (R⁻¹)ᵀ, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hgram_inv : (Aᵀ * A)⁻¹ = R⁻¹ * (Rᵀ)⁻¹ := by
    have hQTQ : Qᵀ * Q = 1 := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff'.mp hQ
    have hgram : Aᵀ * A = Rᵀ * R := by
      calc Aᵀ * A = (Matrix.padRows m R)ᵀ * (Qᵀ * Q) * Matrix.padRows m R := by
              rw [hA]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Rᵀ * R := by rw [hQTQ, Matrix.mul_one, Matrix.transpose_padRows_mul_padRows hnm]
    rw [hgram, Matrix.mul_inv_rev]
  have hspec := (Matrix.augmentedQRExactSolve_spec hnm hQ hR hA f.ofLp g.ofLp).2.2
  rw [augmentedQRSolve_def, hspec, ← Matrix.complRangeProjector_eq_of_qr hnm hQ hR hA, hpinvT,
    hpinv_eq, hgram_inv]
  ext : 1 <;> exact WithLp.ofLp_injective 2 (by simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec])

/-- **Exactness, uniqueness, and closed-form equivalence of `augmentedQRSolve`**. -/
theorem augmentedQRSolve_spec {m n : ℕ} (hnm : n ≤ m) {A : Matrix (Fin m) (Fin n) ℝ}
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q ∈ Matrix.unitaryGroup (Fin m) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R) (hA : A = Q * Matrix.padRows m R)
    (f : EuclideanSpace ℝ (Fin m)) (g : EuclideanSpace ℝ (Fin n)) :
    let sol := augmentedQRSolve hnm Q R f g
    augmentedMatrix A *ᵥ Sum.elim sol.1.ofLp sol.2.ofLp = Sum.elim f.ofLp g.ofLp ∧
      (∀ (r' : EuclideanSpace ℝ (Fin m)) (x' : EuclideanSpace ℝ (Fin n)),
        augmentedMatrix A *ᵥ Sum.elim r'.ofLp x'.ofLp = Sum.elim f.ofLp g.ofLp ↔
          r' = sol.1 ∧ x' = sol.2) ∧
      sol = (A.complRangeProjector.toEuclideanLin f + A.pinvᵀ.toEuclideanLin g,
        A.pinv.toEuclideanLin f - (Aᵀ * A)⁻¹.toEuclideanLin g) := by
  obtain ⟨h1, h2, h3⟩ := Matrix.augmentedQRExactSolve_spec hnm hQ hR hA f.ofLp g.ofLp
  refine ⟨h1, fun r' x' ↦ ?_, ?_⟩
  · rw [h2 r'.ofLp x'.ofLp]
    exact ⟨fun ⟨hr, hx⟩ ↦ ⟨WithLp.ofLp_injective 2 hr, WithLp.ofLp_injective 2 hx⟩,
      fun ⟨hr, hx⟩ ↦ ⟨congrArg WithLp.ofLp hr, congrArg WithLp.ofLp hx⟩⟩
  · rw [augmentedQRSolve_def, h3]
    ext : 1 <;> exact WithLp.ofLp_injective 2 (by simp [Matrix.toEuclideanLin])

theorem augmentedQRSolve_augmentedResidual_eq_augmentedExactCorrection {m n : ℕ} (hnm : n ≤ m)
    {A : Matrix (Fin m) (Fin n) ℝ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin m) ℝ) {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R)
    (hA : A = Q * Matrix.padRows m R) (b : EuclideanSpace ℝ (Fin m))
    (rx : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    augmentedQRSolve hnm Q R (augmentedResidual A b rx).1 (augmentedResidual A b rx).2 =
      augmentedExactCorrection A b rx :=
  (augmentedQRSolve_spec hnm hQ hR hA _ _).2.2

private lemma nat_rpow_three_halves_eq_mul_sqrt (n : ℕ) [NeZero n] :
    (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hn, Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- **Björck's forward error bounds for QR-based augmented refinement**:
forward error bounds for both the solution update `δx̂` and the residual update `δr̂` when solving
the augmented correction equation via Householder QR factorization of `A`. -/
theorem augmentedSystem_qr_forward_error {m n : ℕ} [NeZero n]
    {A E : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (hlt : c * (m : ℝ) * u < 1)
    (hE : ‖E‖ ≤ (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde c m u * ‖A‖)
    (hβ : (Real.sqrt 2 + 1) *
      ((m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde c m u) *
      rectCondNumber A < 1)
    {δr δr_hat f f_hat : EuclideanSpace ℝ (Fin m)}
    {δx δx_hat g g_hat : EuclideanSpace ℝ (Fin n)}
    (hunpert : augmentedMatrix A *ᵥ Sum.elim δr.ofLp δx.ofLp = Sum.elim f.ofLp g.ofLp)
    (hpert : augmentedMatrix (A + E) *ᵥ Sum.elim δr_hat.ofLp δx_hat.ofLp =
      Sum.elim f_hat.ofLp g_hat.ofLp)
    (hf_hat : ‖f_hat - f‖ ≤
      (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde c m u * (‖f_hat‖ + ‖δr_hat‖))
    (hg_hat : ‖g_hat - g‖ ≤
      (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde c m u * ‖A‖ * ‖δr_hat‖) :
    let γ := FloatingPoint.gammaTilde c m u
    let β := (Real.sqrt 2 + 1) * ((m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * γ) * rectCondNumber A
    let χ := rectCondNumber A / Real.sqrt (1 - β)
    ‖A‖ * ‖δx_hat - δx‖ ≤ (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * γ * χ *
        (χ * (‖δr‖ + ‖δr_hat‖) + ‖A‖ * ‖δx‖ + ‖f_hat‖ + ‖δr_hat‖) ∧
      ‖δr_hat - δr‖ ≤ (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * γ *
        (χ * (‖δr‖ + ‖δr_hat‖) + ‖A‖ * ‖δx‖ + ‖f_hat‖ + ‖δr_hat‖) := by
  intro γ β χ
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  have hA_pos : 0 < ‖A‖ :=
    (A.minSingularValue_pos_of_mulVec_injective hA).trans_le A.minSingularValue_le_opNorm
  have hA_ne : ‖A‖ ≠ 0 := hA_pos.ne'
  have hγ_nn : 0 ≤ γ := FloatingPoint.gammaTilde_nonneg hc hu hlt
  set ε : ℝ := (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * γ
  have hε_nn : 0 ≤ ε := by positivity
  have hχ_nn : 0 ≤ χ := div_nonneg (rectCondNumber_nonneg A) (Real.sqrt_nonneg _)
  have hpert' : augmentedMatrix (A + E) *ᵥ Sum.elim δr_hat.ofLp δx_hat.ofLp =
      Sum.elim (f + (f_hat - f)).ofLp (g + (g_hat - g)).ofLp := by
    simpa only [add_sub_cancel] using hpert
  obtain ⟨hbx, hbr⟩ := Matrix.bjorck_symmSaddle_perturbation hA hε_nn hE hβ hunpert hpert'
  have hp : ‖f_hat - f‖ + ε * ‖A‖ * ‖δx‖ ≤ ε * (‖A‖ * ‖δx‖ + ‖f_hat‖ + ‖δr_hat‖) := by
    nlinarith [hf_hat]
  have hq : ‖g_hat - g‖ / ‖A‖ + ε * ‖δr‖ ≤ ε * (‖δr‖ + ‖δr_hat‖) := by
    have hdiv : ‖g_hat - g‖ / ‖A‖ ≤ ε * ‖δr_hat‖ :=
      (div_le_div_of_nonneg_right hg_hat hA_pos.le).trans_eq (by field_simp)
    nlinarith
  refine ⟨?_, ?_⟩
  · calc ‖A‖ * ‖δx_hat - δx‖
        ≤ χ * (‖f_hat - f‖ + ε * ‖A‖ * ‖δx‖) + χ ^ 2 * (‖g_hat - g‖ / ‖A‖ + ε * ‖δr‖) := hbx
      _ ≤ χ * (ε * (‖A‖ * ‖δx‖ + ‖f_hat‖ + ‖δr_hat‖)) + χ ^ 2 * (ε * (‖δr‖ + ‖δr_hat‖)) :=
          add_le_add (mul_le_mul_of_nonneg_left hp hχ_nn)
            (mul_le_mul_of_nonneg_left hq (sq_nonneg χ))
      _ = ε * χ * (χ * (‖δr‖ + ‖δr_hat‖) + ‖A‖ * ‖δx‖ + ‖f_hat‖ + ‖δr_hat‖) := by ring
  · calc ‖δr_hat - δr‖
        ≤ (‖f_hat - f‖ + ε * ‖A‖ * ‖δx‖) + χ * (‖g_hat - g‖ / ‖A‖ + ε * ‖δr‖) := hbr
      _ ≤ ε * (‖A‖ * ‖δx‖ + ‖f_hat‖ + ‖δr_hat‖) + χ * (ε * (‖δr‖ + ‖δr_hat‖)) :=
          add_le_add hp (mul_le_mul_of_nonneg_left hq hχ_nn)
      _ = ε * (χ * (‖δr‖ + ‖δr_hat‖) + ‖A‖ * ‖δx‖ + ‖f_hat‖ + ‖δr_hat‖) := by ring

/-- **Frobenius-norm specialization of Björck's augmented QR forward error bound**:
when `‖E‖_F ≤ m * n * γ̃_m * ‖A‖_F`, transferring to spectral norm gives
`‖E‖ ≤ m * n^(3/2) * γ̃_m * ‖A‖` and yields the explicit Householder QR error bounds. -/
theorem augmentedSystem_qr_forward_error_of_frobenius_le {m n : ℕ} [NeZero n]
    {A E : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (hlt : c * (m : ℝ) * u < 1)
    (hE : Real.sqrt (∑ p : Fin m, ∑ q : Fin n, (E p q) ^ 2) ≤
      (m : ℝ) * (n : ℝ) * FloatingPoint.gammaTilde c m u *
        Real.sqrt (∑ p : Fin m, ∑ q : Fin n, (A p q) ^ 2))
    (hβ : (Real.sqrt 2 + 1) *
      ((m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde c m u) *
      rectCondNumber A < 1)
    {δr δr_hat f f_hat : EuclideanSpace ℝ (Fin m)}
    {δx δx_hat g g_hat : EuclideanSpace ℝ (Fin n)}
    (hunpert : augmentedMatrix A *ᵥ Sum.elim δr.ofLp δx.ofLp = Sum.elim f.ofLp g.ofLp)
    (hpert : augmentedMatrix (A + E) *ᵥ Sum.elim δr_hat.ofLp δx_hat.ofLp =
      Sum.elim f_hat.ofLp g_hat.ofLp)
    (hf_hat : ‖f_hat - f‖ ≤
      (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde c m u * (‖f_hat‖ + ‖δr_hat‖))
    (hg_hat : ‖g_hat - g‖ ≤
      (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde c m u * ‖A‖ * ‖δr_hat‖) :
    let γ := FloatingPoint.gammaTilde c m u
    let β := (Real.sqrt 2 + 1) * ((m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * γ) * rectCondNumber A
    let χ := rectCondNumber A / Real.sqrt (1 - β)
    ‖A‖ * ‖δx_hat - δx‖ ≤ (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * γ * χ *
        (χ * (‖δr‖ + ‖δr_hat‖) + ‖A‖ * ‖δx‖ + ‖f_hat‖ + ‖δr_hat‖) ∧
      ‖δr_hat - δr‖ ≤ (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * γ *
        (χ * (‖δr‖ + ‖δr_hat‖) + ‖A‖ * ‖δx‖ + ‖f_hat‖ + ‖δr_hat‖) := by
  have hγ_nn : 0 ≤ FloatingPoint.gammaTilde c m u := FloatingPoint.gammaTilde_nonneg hc hu hlt
  have hmn_nn : 0 ≤ (m : ℝ) * (n : ℝ) * FloatingPoint.gammaTilde c m u := by positivity
  have hE_op : ‖E‖ ≤
      (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde c m u * ‖A‖ := by
    have h1 : ‖E‖ ≤
        Real.sqrt n * ((m : ℝ) * (n : ℝ) * FloatingPoint.gammaTilde c m u) * ‖A‖ := by
      simpa only [Fintype.card_fin] using
        Matrix.l2_opNorm_le_sqrt_card_mul_of_frobenius_le hmn_nn hE
    exact h1.trans_eq (by rw [nat_rpow_three_halves_eq_mul_sqrt]; ring)
  exact augmentedSystem_qr_forward_error hA hc hu hlt hE_op hβ hunpert hpert hf_hat hg_hat

end AugmentedQRSolverAndForwardError

/-! ### 3. Correction to the true solution and Björck's recognition condition (Section 4.2) -/

section BjorckRecognition

/-- **Exact QR update formula at `x_i = x*`**:
evaluating `augmentedQRSolve` on `(r* - r_i, -Aᵀ r_i)` yields `(r* - r_i, 0)`. -/
theorem augmentedQRSolve_trueSol {m n : ℕ} (hnm : n ≤ m) {A : Matrix (Fin m) (Fin n) ℝ}
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q ∈ Matrix.unitaryGroup (Fin m) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R) (hA : A = Q * Matrix.padRows m R)
    (b r_i : EuclideanSpace ℝ (Fin m)) :
    augmentedQRSolve hnm Q R (trueResidual A b - r_i) (-(Aᵀ.toEuclideanLin r_i)) =
      (trueResidual A b - r_i, 0) := by
  have hinj : Function.Injective A.mulVec :=
    (isUnitaryCols_mul_padRows_one hnm hQ).mulVec_injective_of_eq_mul_of_isUnit hR
      (by rw [hA, padRows_eq_padRows_one_mul, ← Matrix.mul_assoc])
  have hres := augmentedResidual_trueSol A b r_i
  have hres₁ : (augmentedResidual A b (r_i, trueSol A b)).1 = trueResidual A b - r_i :=
    congrArg Prod.fst hres
  have hres₂ : (augmentedResidual A b (r_i, trueSol A b)).2 = -(Aᵀ.toEuclideanLin r_i) :=
    congrArg Prod.snd hres
  rw [← hres₁, ← hres₂, augmentedQRSolve_augmentedResidual_eq_augmentedExactCorrection hnm hQ hR hA,
    augmentedExactCorrection_trueSol hinj, hres₁]

/-- **Björck's solution recognition condition**:
$\chi^2 \frac{\|\delta r_i\|_2 + 2\|\delta\hat{r}_i\|_2 + \|\hat{f}_i\|_2}{\|A\|_2 \|x^*\|_2} < 1$.
-/
@[expose] def BjorckRecognitionCond {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (χ : ℝ)
    (δr_i δr_hat_i f_hat_i : EuclideanSpace ℝ (Fin m)) : Prop :=
  χ ^ 2 * ((‖δr_i‖ + 2 * ‖δr_hat_i‖ + ‖f_hat_i‖) / (‖A‖ * ‖trueSol A b‖)) < 1

theorem bjorckRecognitionCond_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (χ : ℝ) (δr_i δr_hat_i f_hat_i : EuclideanSpace ℝ (Fin m)) :
    BjorckRecognitionCond A b χ δr_i δr_hat_i f_hat_i =
      (χ ^ 2 * ((‖δr_i‖ + 2 * ‖δr_hat_i‖ + ‖f_hat_i‖) / (‖A‖ * ‖trueSol A b‖)) < 1) := rfl

@[simp, grind =] theorem bjorckRecognitionCond_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {χ : ℝ} {δr_i δr_hat_i f_hat_i : EuclideanSpace ℝ (Fin m)} :
    BjorckRecognitionCond A b χ δr_i δr_hat_i f_hat_i ↔
      χ ^ 2 * ((‖δr_i‖ + 2 * ‖δr_hat_i‖ + ‖f_hat_i‖) / (‖A‖ * ‖trueSol A b‖)) < 1 := Iff.rfl

/-- For every nonzero matrix `A` and `0 ≤ β < 1`, `1 ≤ κ₂(A) ≤ χ = κ₂(A) / √(1 - β)`. -/
theorem one_le_rectCondNumber_le_chi {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    {β : ℝ} (hβ_nn : 0 ≤ β) (hβ_lt : β < 1) :
    1 ≤ rectCondNumber A ∧ rectCondNumber A ≤ rectCondNumber A / Real.sqrt (1 - β) := by
  have hsq_pos : 0 < Real.sqrt (1 - β) := Real.sqrt_pos.mpr (sub_pos.mpr hβ_lt)
  have hsq_le : Real.sqrt (1 - β) ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
  refine ⟨Matrix.one_le_rectCondNumber_of_ne_zero hA, ?_⟩
  rw [le_div_iff₀ hsq_pos]
  exact mul_le_of_le_one_right (rectCondNumber_nonneg A) hsq_le

/-- **Sufficiency of `BjorckRecognitionCond` for working-precision recognition at `x_i = x*`**:
under `BjorckRecognitionCond`, the computed solution update `δx̂_i` at `x_i = trueSol A b` satisfies
`‖δx̂_i‖ / ‖x*‖ ≤ m * n^(3/2) * γ̃_m = O(u)`. -/
theorem augmentedSystem_recognition_of_bjorckCond {m n : ℕ} [NeZero n]
    {A E : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    {b : EuclideanSpace ℝ (Fin m)} (hx : trueSol A b ≠ 0) (r_i : EuclideanSpace ℝ (Fin m))
    {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (hlt : c * (m : ℝ) * u < 1)
    (hE : ‖E‖ ≤ (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde c m u * ‖A‖)
    (hβ : (Real.sqrt 2 + 1) *
      ((m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde c m u) *
      rectCondNumber A < 1)
    {δr_hat_i f_hat_i : EuclideanSpace ℝ (Fin m)} {δx_hat_i g_hat_i : EuclideanSpace ℝ (Fin n)}
    (hpert : augmentedMatrix (A + E) *ᵥ Sum.elim δr_hat_i.ofLp δx_hat_i.ofLp =
      Sum.elim f_hat_i.ofLp g_hat_i.ofLp)
    (hf_hat : ‖f_hat_i - (trueResidual A b - r_i)‖ ≤
      (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde c m u *
        (‖f_hat_i‖ + ‖δr_hat_i‖))
    (hg_hat : ‖g_hat_i - (-(Aᵀ.toEuclideanLin r_i))‖ ≤
      (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde c m u * ‖A‖ * ‖δr_hat_i‖)
    (hrec : BjorckRecognitionCond A b
      (rectCondNumber A / Real.sqrt (1 - (Real.sqrt 2 + 1) *
        ((m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde c m u) * rectCondNumber A))
      (trueResidual A b - r_i) δr_hat_i f_hat_i) :
    ‖δx_hat_i‖ / ‖trueSol A b‖ ≤
      (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde c m u := by
  have hAne : A ≠ 0 := fun h0 ↦ hx (by simp [h0])
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hAne
  have hx_pos : 0 < ‖trueSol A b‖ := norm_pos_iff.mpr hx
  have hγ_nn : 0 ≤ FloatingPoint.gammaTilde c m u := FloatingPoint.gammaTilde_nonneg hc hu hlt
  set ε : ℝ := (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde c m u
  have hε_nn : 0 ≤ ε := by positivity
  set β : ℝ := (Real.sqrt 2 + 1) * ε * rectCondNumber A
  have hβ_nn : 0 ≤ β := mul_nonneg (mul_nonneg (by positivity) hε_nn) (rectCondNumber_nonneg A)
  set χ : ℝ := rectCondNumber A / Real.sqrt (1 - β)
  have hχ_ge : 1 ≤ χ :=
    (one_le_rectCondNumber_le_chi hAne hβ_nn hβ).1.trans
      (one_le_rectCondNumber_le_chi hAne hβ_nn hβ).2
  have hunpert : augmentedMatrix A *ᵥ
      Sum.elim (trueResidual A b - r_i).ofLp (0 : EuclideanSpace ℝ (Fin n)).ofLp =
      Sum.elim (trueResidual A b - r_i).ofLp (-(Aᵀ.toEuclideanLin r_i)).ofLp := by
    have h := augmentedMatrix_mulVec_augmentedExactCorrection hA b (r_i, trueSol A b)
    rwa [augmentedResidual_trueSol, augmentedExactCorrection_trueSol hA] at h
  have hfe := (augmentedSystem_qr_forward_error hA hc hu hlt hE hβ hunpert hpert hf_hat hg_hat).1
  simp only [sub_zero, norm_zero, mul_zero, add_zero] at hfe
  set δr_i := trueResidual A b - r_i
  have hinner : χ * (‖δr_i‖ + ‖δr_hat_i‖) + ‖f_hat_i‖ + ‖δr_hat_i‖ ≤
      χ * (‖δr_i‖ + 2 * ‖δr_hat_i‖ + ‖f_hat_i‖) := by
    nlinarith [norm_nonneg f_hat_i, norm_nonneg δr_hat_i]
  have hrec_mul : χ ^ 2 * (‖δr_i‖ + 2 * ‖δr_hat_i‖ + ‖f_hat_i‖) ≤ ‖A‖ * ‖trueSol A b‖ := by
    have hlt1 : χ ^ 2 * ((‖δr_i‖ + 2 * ‖δr_hat_i‖ + ‖f_hat_i‖) / (‖A‖ * ‖trueSol A b‖)) < 1 :=
      hrec
    rw [← mul_div_assoc, div_lt_one (mul_pos hA_pos hx_pos)] at hlt1; exact hlt1.le
  rw [div_le_iff₀ hx_pos, ← mul_le_mul_iff_right₀ hA_pos]
  calc ‖A‖ * ‖δx_hat_i‖
      ≤ ε * χ * (χ * (‖δr_i‖ + ‖δr_hat_i‖) + ‖f_hat_i‖ + ‖δr_hat_i‖) := hfe
    _ ≤ ε * χ * (χ * (‖δr_i‖ + 2 * ‖δr_hat_i‖ + ‖f_hat_i‖)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = ε * (χ ^ 2 * (‖δr_i‖ + 2 * ‖δr_hat_i‖ + ‖f_hat_i‖)) := by ring
    _ ≤ ε * (‖A‖ * ‖trueSol A b‖) := mul_le_mul_of_nonneg_left hrec_mul hε_nn
    _ = ‖A‖ * (ε * ‖trueSol A b‖) := by ring

end BjorckRecognition

/-! ### 4. Convergence conditions and Björck's dichotomy (Section 4.3) -/

section BjorckDichotomy

/-- **Augmented solution convergence condition**:
$\chi^2 \frac{\|r^*\|_2}{\|A\|_2 \|x^*\|_2} \le c_1^{-1}$. -/
@[expose] def AugmentedXConvCond {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (χ c₁ : ℝ) : Prop :=
  χ ^ 2 * (‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)) ≤ c₁⁻¹

theorem augmentedXConvCond_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (χ c₁ : ℝ) :
    AugmentedXConvCond A b χ c₁ =
      (χ ^ 2 * (‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)) ≤ c₁⁻¹) := rfl

@[simp, grind =] theorem augmentedXConvCond_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {χ c₁ : ℝ} :
    AugmentedXConvCond A b χ c₁ ↔
      χ ^ 2 * (‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)) ≤ c₁⁻¹ := Iff.rfl

/-- **Simplified augmented solution convergence condition**:
$\kappa_2(A)^2 \frac{\|r^*\|_2}{\|A\|_2 \|x^*\|_2} \le u^{-1}$. -/
@[expose] def AugmentedXConvCondSimplified {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (u : ℝ) : Prop :=
  rectCondNumber A ^ 2 * (‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)) ≤ u⁻¹

theorem augmentedXConvCondSimplified_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (u : ℝ) :
    AugmentedXConvCondSimplified A b u =
      (rectCondNumber A ^ 2 * (‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)) ≤ u⁻¹) := rfl

@[simp, grind =] theorem augmentedXConvCondSimplified_iff {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {u : ℝ} :
    AugmentedXConvCondSimplified A b u ↔
      rectCondNumber A ^ 2 * (‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)) ≤ u⁻¹ := Iff.rfl

/-- **Augmented residual convergence condition**:
$\frac{\|A\|_2 \|x^*\|_2}{\|r^*\|_2} \le c_2$. -/
@[expose] def AugmentedRConvCond {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c₂ : ℝ) : Prop :=
  (‖A‖ * ‖trueSol A b‖) / ‖trueResidual A b‖ ≤ c₂

theorem augmentedRConvCond_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c₂ : ℝ) :
    AugmentedRConvCond A b c₂ = ((‖A‖ * ‖trueSol A b‖) / ‖trueResidual A b‖ ≤ c₂) := rfl

@[simp, grind =] theorem augmentedRConvCond_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c₂ : ℝ} :
    AugmentedRConvCond A b c₂ ↔ (‖A‖ * ‖trueSol A b‖) / ‖trueResidual A b‖ ≤ c₂ := Iff.rfl

theorem augmentedXConvCond_of_golubWilkinsonCond {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c₁ : ℝ} (hc₁_pos : 0 < c₁) (hc₁_le : c₁ ≤ 1)
    (hgw : GolubWilkinsonCond A b) : AugmentedXConvCond A b (rectCondNumber A) c₁ :=
  (golubWilkinsonCond_iff.mp hgw).le.trans ((one_le_inv₀ hc₁_pos).mpr hc₁_le)

/-- **Björck's dichotomy — universal guarantee**: whenever `χ^2 * c₁ ≤ c₂` (`0 < c₁, c₂`),
for every full-column-rank `A` and `b` with `trueSol A b ≠ 0` and `trueResidual A b ≠ 0`, at least
one of `AugmentedXConvCond` or `AugmentedRConvCond` holds. -/
theorem bjorck_dichotomy_always_holds {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) {b : EuclideanSpace ℝ (Fin m)}
    (hx : trueSol A b ≠ 0) (hr : trueResidual A b ≠ 0) {χ c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hχ : χ ^ 2 * c₁ ≤ c₂) :
    AugmentedXConvCond A b χ c₁ ∨ AugmentedRConvCond A b c₂ := by
  by_contra hneither; push Not at hneither
  obtain ⟨hx_fail, hr_fail⟩ := hneither
  rw [augmentedXConvCond_iff, not_le] at hx_fail
  rw [augmentedRConvCond_iff, not_le] at hr_fail
  have hA_ne : ‖A‖ ≠ 0 :=
    ((A.minSingularValue_pos_of_mulVec_injective hA).trans_le A.minSingularValue_le_opNorm).ne'
  have hx_ne : ‖trueSol A b‖ ≠ 0 := (norm_pos_iff.mpr hx).ne'
  have hr_ne : ‖trueResidual A b‖ ≠ 0 := (norm_pos_iff.mpr hr).ne'
  have hmul := mul_lt_mul'' hx_fail hr_fail (inv_pos.mpr hc₁).le hc₂.le
  rw [show (χ ^ 2 * (‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖))) *
    ((‖A‖ * ‖trueSol A b‖) / ‖trueResidual A b‖) = χ ^ 2 by field_simp] at hmul
  have hlt2 : c₂ < χ ^ 2 * c₁ :=
    (mul_lt_mul_of_pos_right hmul hc₁).trans_eq' (by field_simp)
  linarith

/-- **Simplified Björck dichotomy**: whenever `κ₂(A)^2 * u ≤ c₂` (`0 < u, c₂`),
at least one of `AugmentedXConvCondSimplified A b u` or `AugmentedRConvCond A b c₂` holds. -/
theorem bjorck_dichotomy_simplified_always_holds {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    {b : EuclideanSpace ℝ (Fin m)} (hx : trueSol A b ≠ 0) (hr : trueResidual A b ≠ 0)
    {u c₂ : ℝ} (hu : 0 < u) (hc₂ : 0 < c₂) (hκ : rectCondNumber A ^ 2 * u ≤ c₂) :
    AugmentedXConvCondSimplified A b u ∨ AugmentedRConvCond A b c₂ :=
  bjorck_dichotomy_always_holds hA hx hr hu hc₂ hκ

/-- **Björck's dichotomy — individual violation witnesses**: for every full-column-rank matrix
`A : Matrix (Fin m) (Fin n) ℝ` with `0 < n < m` and positive parameters `χ, c₁, c₂`, there exist
`b₁` violating `AugmentedXConvCond` and `b₂` violating `AugmentedRConvCond`. -/
theorem bjorck_dichotomy_counterexamples {m n : ℕ} [NeZero n] (hnm : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec) {χ c₁ c₂ : ℝ}
    (hχ : 0 < χ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (∃ b₁ : EuclideanSpace ℝ (Fin m),
      trueSol A b₁ ≠ 0 ∧ trueResidual A b₁ ≠ 0 ∧ ¬ AugmentedXConvCond A b₁ χ c₁) ∧
    (∃ b₂ : EuclideanSpace ℝ (Fin m),
      trueSol A b₂ ≠ 0 ∧ trueResidual A b₂ ≠ 0 ∧ ¬ AugmentedRConvCond A b₂ c₂) := by
  have hAne : A ≠ 0 := fun h0 ↦ by
    simpa using congrFun (hA (by rw [h0, Matrix.zero_mulVec, Matrix.zero_mulVec] :
      A *ᵥ (Pi.single 0 1 : Fin n → ℝ) = A *ᵥ 0)) 0
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hAne
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Aᵀ.toEuclideanLin) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker Aᵀ.toEuclideanLin
    rw [finrank_euclideanSpace, Fintype.card_fin] at hrk
    have hrng : Module.finrank ℝ (LinearMap.range Aᵀ.toEuclideanLin) ≤ n :=
      (Submodule.finrank_le _).trans (by simp [finrank_euclideanSpace])
    omega
  obtain ⟨⟨r₀, hr₀_ker⟩, hr₀_ne_sub⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  have hr₀_ne : r₀ ≠ 0 := fun h ↦ hr₀_ne_sub (Subtype.ext h)
  have hr₀_pos : 0 < ‖r₀‖ := norm_pos_iff.mpr hr₀_ne
  have hATr₀ : Aᵀ *ᵥ r₀.ofLp = 0 := congrArg WithLp.ofLp (LinearMap.mem_ker.mp hr₀_ker)
  let x₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single (0 : Fin n) (1 : ℝ))
  have hx₀_norm : ‖x₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Finset.sum_eq_single 0]
    · simp [x₀]
    · intro j _ hj; simp [x₀, Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ by norm_num [h] at hx₀_norm
  have hfamily (t : ℝ) (ht : 0 < t) :
      let b := A.toEuclideanLin x₀ + t • r₀
      trueSol A b = x₀ ∧ trueResidual A b = t • r₀ ∧
        ‖trueResidual A b‖ = t * ‖r₀‖ ∧ ‖A‖ * ‖trueSol A b‖ = ‖A‖ := by
    intro b
    have hsol : trueSol A b = x₀ := by
      dsimp [b]; rw [trueSol_add, trueSol_toEuclideanLin_of_injective hA, trueSol_smul,
        (trueSol_eq_zero_iff_transpose_mulVec_eq_zero A r₀).mpr hATr₀, smul_zero, add_zero]
    have hres : trueResidual A b = t • r₀ := by rw [trueResidual_def, hsol]; dsimp [b]; abel
    refine ⟨hsol, hres, ?_, by rw [hsol, hx₀_norm, mul_one]⟩
    rw [hres, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have h1 : ‖A‖ ≠ 0 := hA_pos.ne'; have h2 : ‖r₀‖ ≠ 0 := hr₀_pos.ne'
  refine ⟨?_, ?_⟩
  · let t₁ : ℝ := (2 * ‖A‖) / (c₁ * χ ^ 2 * ‖r₀‖)
    obtain ⟨hsol₁, hres₁, hnr₁, hden₁⟩ := hfamily t₁ (by positivity)
    refine ⟨A.toEuclideanLin x₀ + t₁ • r₀, by rw [hsol₁]; exact hx₀_ne,
      by rw [hres₁]; exact smul_ne_zero (by positivity) hr₀_ne, ?_⟩
    rw [augmentedXConvCond_iff, hnr₁, hden₁, not_le]
    have h3 : c₁ ≠ 0 := hc₁.ne'; have h4 : χ ≠ 0 := hχ.ne'
    rw [show χ ^ 2 * ((t₁ * ‖r₀‖) / ‖A‖) = 2 * c₁⁻¹ by dsimp [t₁]; field_simp]
    linarith [inv_pos.mpr hc₁]
  · let t₂ : ℝ := ‖A‖ / (2 * c₂ * ‖r₀‖)
    obtain ⟨hsol₂, hres₂, hnr₂, hden₂⟩ := hfamily t₂ (by positivity)
    refine ⟨A.toEuclideanLin x₀ + t₂ • r₀, by rw [hsol₂]; exact hx₀_ne,
      by rw [hres₂]; exact smul_ne_zero (by positivity) hr₀_ne, ?_⟩
    rw [augmentedRConvCond_iff, hnr₂, hden₂, not_le]
    have h3 : c₂ ≠ 0 := hc₂.ne'
    rw [show ‖A‖ / (t₂ * ‖r₀‖) = 2 * c₂ by dsimp [t₂]; field_simp]; linarith

/-- Specialization of `bjorck_dichotomy_counterexamples` to `3 × 2` matrices. -/
theorem bjorck_dichotomy_counterexamples_fin_three_two {A : Matrix (Fin 3) (Fin 2) ℝ}
    (hA : Function.Injective A.mulVec) {χ c₁ c₂ : ℝ}
    (hχ : 0 < χ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (∃ b₁ : EuclideanSpace ℝ (Fin 3),
      trueSol A b₁ ≠ 0 ∧ trueResidual A b₁ ≠ 0 ∧ ¬ AugmentedXConvCond A b₁ χ c₁) ∧
    (∃ b₂ : EuclideanSpace ℝ (Fin 3),
      trueSol A b₂ ≠ 0 ∧ trueResidual A b₂ ≠ 0 ∧ ¬ AugmentedRConvCond A b₂ c₂) :=
  bjorck_dichotomy_counterexamples (by omega) hA hχ hc₁ hc₂

end BjorckDichotomy

/-! ### 5. Scaling of the augmented system (Section 4.4) and split preconditioning (Section 7.2) -/

section ScalingAndSplitPreconditioning

/-- **Diagonal scaling congruence**:
`diag(I, α⁻¹ I) * Ã * diag(α I, I) = Ã_α`. -/
theorem augmentedSystem_diagonal_scaling {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {α : ℝ} (hα : α ≠ 0) :
    Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0
          (α⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) *
        augmentedMatrix A *
        Matrix.fromBlocks (α • (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0
          (1 : Matrix (Fin n) (Fin n) ℝ) =
      scaledAugmentedMatrix A α :=
  Matrix.diagonal_scaling_augmentedMatrix A hα

private lemma sum_euclideanSpace_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (r : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    ‖(WithLp.toLp 2 (Sum.elim r.ofLp x.ofLp) : EuclideanSpace ℝ (m ⊕ n))‖ ^ 2 =
      ‖r‖ ^ 2 + ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sum_type]; rfl

private lemma quad_2x2_upper_bound {α σ lam a b : ℝ} (hα : 0 < α) (hlam_pos : 0 < lam)
    (hlam_eq : lam ^ 2 = α * lam + σ ^ 2) :
    (α * a + σ * b) ^ 2 + (σ * a) ^ 2 ≤ lam ^ 2 * (a ^ 2 + b ^ 2) := by
  have hid :
      lam * (lam ^ 2 * (a ^ 2 + b ^ 2) - ((α * a + σ * b) ^ 2 + (σ * a) ^ 2)) =
        α * (σ * a - lam * b) ^ 2 := by
    linear_combination (lam * (a ^ 2 + b ^ 2) + α * a ^ 2) * hlam_eq
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (hid.symm ▸ mul_nonneg hα.le (sq_nonneg _)) hlam_pos)

private lemma inv_branch2_props {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    let d := Real.sqrt (α ^ 2 + 4 * σ ^ 2) - α
    0 < d ∧ 0 < 2 / d ∧ σ ^ 2 * (2 / d) ^ 2 = α * (2 / d) + 1 := by
  intro d
  have hd_pos : 0 < d := sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by nlinarith))
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hsq : (d + α) ^ 2 = α ^ 2 + 4 * σ ^ 2 := by
    dsimp [d]; rw [sub_add_cancel]; exact Real.sq_sqrt (by positivity)
  refine ⟨hd_pos, div_pos zero_lt_two hd_pos, ?_⟩
  rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero 2 hd_ne)]
  have hrhs : (α * (2 / d) + 1) * d ^ 2 = (2 * α + d) * d := by field_simp
  rw [hrhs]; nlinarith [hsq]

private lemma inv_2x2_upper_bound {α σ μ₂ p q : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hμ₂_pos : 0 < μ₂) (hμ₂_eq : σ ^ 2 * μ₂ ^ 2 = α * μ₂ + 1) :
    q ^ 2 + σ⁻¹ ^ 2 * (p + α * q) ^ 2 ≤ μ₂ ^ 2 * (p ^ 2 + σ ^ 2 * q ^ 2) := by
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hid :
      μ₂ * (σ ^ 2 * μ₂ ^ 2 * (p ^ 2 + σ ^ 2 * q ^ 2) - (σ ^ 2 * q ^ 2 + (p + α * q) ^ 2)) =
        α * (μ₂ * p - q) ^ 2 := by
    linear_combination (μ₂ * (p ^ 2 + σ ^ 2 * q ^ 2) + α * q ^ 2) * hμ₂_eq
  have hsub_nn : 0 ≤ σ ^ 2 * μ₂ ^ 2 * (p ^ 2 + σ ^ 2 * q ^ 2) -
      (σ ^ 2 * q ^ 2 + (p + α * q) ^ 2) :=
    nonneg_of_mul_nonneg_right (hid.symm ▸ mul_nonneg hα.le (sq_nonneg _)) hμ₂_pos
  calc q ^ 2 + σ⁻¹ ^ 2 * (p + α * q) ^ 2
      = (σ ^ 2 * q ^ 2 + (p + α * q) ^ 2) / σ ^ 2 := by field_simp
    _ ≤ (σ ^ 2 * μ₂ ^ 2 * (p ^ 2 + σ ^ 2 * q ^ 2)) / σ ^ 2 :=
        div_le_div_of_nonneg_right (sub_nonneg.mp hsub_nn) (sq_nonneg σ)
    _ = μ₂ ^ 2 * (p ^ 2 + σ ^ 2 * q ^ 2) := by field_simp

private lemma adjoint_self_rightSingularBasis {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ)
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n))) :
    Aᵀ.toEuclideanLin (A.toEuclideanLin (A.toEuclideanLin.rightSingularBasis i)) =
      (A.toEuclideanLin.singularValues i ^ 2) • A.toEuclideanLin.rightSingularBasis i := by
  have h := A.toEuclideanLin.adjoint_comp_self_rightSingularBasis i
  rwa [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, LinearMap.comp_apply] at h

private lemma inv_opNorm_ge_of_eig {k : Type*} [Fintype k] [DecidableEq k] {M : Matrix k k ℝ}
    (hdet : IsUnit M.det) {w : EuclideanSpace ℝ k} (hw : w ≠ 0) {c : ℝ} (hc : c ≠ 0)
    (hMw : M.toEuclideanLin w = c • w) : |c|⁻¹ ≤ ‖M⁻¹‖ := by
  have hMinv : M⁻¹.toEuclideanLin w = c⁻¹ • w := by
    have h1 := congrArg M⁻¹.toEuclideanLin hMw
    rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul _ hdet, map_smul] at h1
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply] at h1
    have h2 := congrArg (c⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2; exact h2.symm
  have hle := norm_toEuclideanLin_le M⁻¹ w
  rw [hMinv, norm_smul, Real.norm_eq_abs, abs_inv] at hle
  exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hw)

/-- **Exact spectral norm of Björck's scaled augmented matrix `Ã_α`** (`0 < α`, full column rank):
`‖scaledAugmentedMatrix A α‖ = (α + √(α^2 + 4‖A‖^2)) / 2`. -/
theorem l2_opNorm_scaledAugmentedMatrix {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n] {A : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) {α : ℝ} (hα : 0 < α) :
    ‖scaledAugmentedMatrix A α‖ = (α + Real.sqrt (α ^ 2 + 4 * ‖A‖ ^ 2)) / 2 := by
  let σ : ℝ := ‖A‖
  let lam : ℝ := (α + Real.sqrt (α ^ 2 + 4 * σ ^ 2)) / 2
  have hσ_pos : 0 < σ :=
    (A.minSingularValue_pos_of_mulVec_injective hA).trans_le A.minSingularValue_le_opNorm
  have hlam_pos : 0 < lam := by positivity
  have hlam_eq : lam ^ 2 = α * lam + σ ^ 2 := by
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ α ^ 2 + 4 * σ ^ 2); dsimp [lam]; nlinarith
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hlam_pos.le fun v ↦ ?_
    change ‖(scaledAugmentedMatrix A α).toEuclideanLin v‖ ≤ lam * ‖v‖
    let r : EuclideanSpace ℝ m := WithLp.toLp 2 (fun i ↦ v.ofLp (Sum.inl i))
    let x : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ v.ofLp (Sum.inr j))
    have hv_eq : v = WithLp.toLp 2 (Sum.elim r.ofLp x.ofLp) := by ext (i | j) <;> rfl
    have hMv_eq : (scaledAugmentedMatrix A α).toEuclideanLin v =
        WithLp.toLp 2 (Sum.elim (α • r + A.toEuclideanLin x).ofLp (Aᵀ.toEuclideanLin r).ofLp) := by
      rw [hv_eq]; exact WithLp.ofLp_injective 2 (by simp [Matrix.toEuclideanLin,
        Matrix.scaledAugmentedMatrix_mulVec_sumElim])
    have h1 : ‖α • r + A.toEuclideanLin x‖ ≤ α * ‖r‖ + σ * ‖x‖ :=
      (norm_add_le _ _).trans (add_le_add (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα])
        (norm_toEuclideanLin_le A x))
    have h2 : ‖Aᵀ.toEuclideanLin r‖ ≤ σ * ‖r‖ := by
      simpa only [opNorm_transpose_eq A] using norm_toEuclideanLin_le Aᵀ r
    have hsq_le : ‖(scaledAugmentedMatrix A α).toEuclideanLin v‖ ^ 2 ≤ (lam * ‖v‖) ^ 2 := by
      rw [hMv_eq, sum_euclideanSpace_norm_sq, mul_pow, hv_eq, sum_euclideanSpace_norm_sq]
      exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2)
        (pow_le_pow_left₀ (norm_nonneg _) h2 2)).trans (quad_2x2_upper_bound hα hlam_pos hlam_eq)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hlam_pos.le (norm_nonneg v))).mp hsq_le
  · let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) :=
      ⟨0, by rw [finrank_euclideanSpace]; exact Fintype.card_pos⟩
    let v₀ : EuclideanSpace ℝ n := A.toEuclideanLin.rightSingularBasis i₀
    have hv₀_norm : ‖v₀‖ = 1 := A.toEuclideanLin.rightSingularBasis.orthonormal.norm_eq_one i₀
    have hadj : Aᵀ.toEuclideanLin (A.toEuclideanLin v₀) = (σ ^ 2) • v₀ := by
      have hi₀ : A.toEuclideanLin.singularValues i₀ = σ := by
        dsimp [i₀, σ]; rw [Matrix.l2_opNorm_eq_singularValues_zero]
      simpa only [hi₀] using adjoint_self_rightSingularBasis A i₀
    let u₀ : EuclideanSpace ℝ m := σ⁻¹ • A.toEuclideanLin v₀
    let w : EuclideanSpace ℝ (m ⊕ n) := WithLp.toLp 2 (Sum.elim (lam • u₀).ofLp (σ • v₀).ofLp)
    have hσ_ne : σ ≠ 0 := hσ_pos.ne'
    have hATu₀ : Aᵀ.toEuclideanLin u₀ = σ • v₀ := by
      dsimp [u₀]; rw [map_smul, hadj, smul_smul]; congr 1; field_simp
    have hMw : (scaledAugmentedMatrix A α).toEuclideanLin w = lam • w := by
      apply WithLp.ofLp_injective 2
      simp only [w, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.scaledAugmentedMatrix_mulVec_sumElim, WithLp.ofLp_smul]
      ext (i | j)
      · change α * (lam * (σ⁻¹ * (A.toEuclideanLin v₀).ofLp i)) +
          (A.toEuclideanLin (σ • v₀)).ofLp i = lam * (lam * (σ⁻¹ * (A.toEuclideanLin v₀).ofLp i))
        rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        calc α * (lam * (σ⁻¹ * (A.toEuclideanLin v₀).ofLp i)) + σ * (A.toEuclideanLin v₀).ofLp i
            = (α * lam + σ ^ 2) * (σ⁻¹ * (A.toEuclideanLin v₀).ofLp i) := by field_simp
          _ = lam ^ 2 * (σ⁻¹ * (A.toEuclideanLin v₀).ofLp i) := by rw [hlam_eq]
          _ = lam * (lam * (σ⁻¹ * (A.toEuclideanLin v₀).ofLp i)) := by ring
      · change (Aᵀ *ᵥ lam • u₀.ofLp) j = lam * (σ * v₀.ofLp j)
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        exact congrArg (lam * ·) (congrFun (congrArg WithLp.ofLp hATu₀) j)
    have hw_ne : w ≠ 0 := fun hw0 ↦ by
      have hx0 : σ • v₀ = 0 := WithLp.ofLp_injective 2 (funext fun j ↦
        congrFun (congrArg WithLp.ofLp hw0) (Sum.inr j))
      have h0 := congrArg norm hx0
      rw [norm_smul, hv₀_norm, mul_one, norm_zero, Real.norm_eq_abs, abs_of_pos hσ_pos] at h0
      exact hσ_ne h0
    have hle := norm_toEuclideanLin_le (scaledAugmentedMatrix A α) w
    rw [hMw, norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos] at hle
    exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hw_ne)

private lemma l2_opNorm_inv_scaledAugmentedMatrix_bound {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n] {A : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) {α μ : ℝ} (hα : 0 < α)
    (hμ₂ : 2 / (Real.sqrt (α ^ 2 + 4 * A.minSingularValue ^ 2) - α) ≤ μ)
    (hμ₁ : A.complRangeProjector = 0 ∨ α⁻¹ ≤ μ) :
    ‖(scaledAugmentedMatrix A α)⁻¹‖ ≤ μ := by
  let σ : ℝ := A.minSingularValue
  have hσ_pos : 0 < σ := A.minSingularValue_pos_of_mulVec_injective hA
  let μ₁ : ℝ := α⁻¹
  let μ₂ : ℝ := 2 / (Real.sqrt (α ^ 2 + 4 * σ ^ 2) - α)
  obtain ⟨_, hμ₂_pos, hμ₂_eq⟩ := inv_branch2_props hα hσ_pos
  have hμ_nn : 0 ≤ μ := hμ₂_pos.le.trans hμ₂
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hμ_nn fun w ↦ ?_
  change ‖(scaledAugmentedMatrix A α)⁻¹.toEuclideanLin w‖ ≤ μ * ‖w‖
  let f : EuclideanSpace ℝ m := WithLp.toLp 2 (fun i ↦ w.ofLp (Sum.inl i))
  let g : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ w.ofLp (Sum.inr j))
  have hw_eq : w = WithLp.toLp 2 (Sum.elim f.ofLp g.ofLp) := by ext (i | j) <;> rfl
  let f_perp : EuclideanSpace ℝ m := A.complRangeProjector.toEuclideanLin f
  let y : EuclideanSpace ℝ n := A.pinv.toEuclideanLin f
  let z : EuclideanSpace ℝ n := (Aᵀ * A)⁻¹.toEuclideanLin g
  have hpinvT : A.pinvᵀ = A * (Aᵀ * A)⁻¹ := by
    have hpinv : A.pinv = (Aᵀ * A)⁻¹ * Aᵀ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.pinv_eq_of_mulVec_injective hA
    rw [hpinv, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have hMinv_w : (scaledAugmentedMatrix A α)⁻¹.toEuclideanLin w =
      WithLp.toLp 2 (Sum.elim (α⁻¹ • f_perp + A.toEuclideanLin z).ofLp (y - α • z).ofLp) := by
    rw [hw_eq, Matrix.scaledAugmentedMatrix_inv hA hα.ne']
    apply WithLp.ofLp_injective 2
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec,
      Sum.elim_comp_inl, Sum.elim_comp_inr, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Matrix.smul_mulVec, hpinvT, Matrix.mulVec_mulVec, f_perp, y, z]
    ext (i | j) <;> simp [sub_eq_add_neg]
  have hf_orth : ‖f‖ ^ 2 = ‖A.toEuclideanLin y‖ ^ 2 + ‖f_perp‖ ^ 2 := by
    simpa only [map_zero, zero_sub, map_neg, norm_neg, y, f_perp, Matrix.complRangeProjector_def,
      map_sub, LinearMap.sub_apply, toEuclideanLin_mul_apply] using
      Matrix.norm_toEuclideanLin_sub_sq_eq_pinv A f 0
  have htop_orth : inner ℝ (α⁻¹ • f_perp) (A.toEuclideanLin z) = 0 := by
    rw [inner_smul_left, RCLike.conj_to_real, ← LinearMap.adjoint_inner_left,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    have h0 : Aᵀ.toEuclideanLin f_perp = 0 := by
      dsimp [f_perp]; rw [← toEuclideanLin_mul_apply, Matrix.transpose_mul_complRangeProjector,
        map_zero, LinearMap.zero_apply]
    rw [h0, inner_zero_left, mul_zero]
  have htop_sq : ‖α⁻¹ • f_perp + A.toEuclideanLin z‖ ^ 2 =
      μ₁ ^ 2 * ‖f_perp‖ ^ 2 + ‖A.toEuclideanLin z‖ ^ 2 := by
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ htop_orth, ← sq, ← sq,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα)]; ring
  have hbot_le : ‖y - α • z‖ ≤ σ⁻¹ * (‖A.toEuclideanLin y‖ + α * ‖A.toEuclideanLin z‖) := by
    have hcoerc := A.minSingularValue_mul_norm_le (y - α • z)
    rw [map_sub, map_smul] at hcoerc
    have htri : ‖A.toEuclideanLin y - α • A.toEuclideanLin z‖ ≤
        ‖A.toEuclideanLin y‖ + α * ‖A.toEuclideanLin z‖ :=
      (norm_sub_le _ _).trans (add_le_add le_rfl (by rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos hα]))
    rw [inv_mul_eq_div, le_div_iff₀' hσ_pos]; exact hcoerc.trans htri
  have hAz_le_g : σ * ‖A.toEuclideanLin z‖ ≤ ‖g‖ := by
    have hdet : IsUnit (Aᵀ * A).det := (Aᵀ * A).isUnit_iff_isUnit_det.mp
      (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hA)
    have hATAz : Aᵀ.toEuclideanLin (A.toEuclideanLin z) = g := by
      dsimp [z]; rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
        Matrix.mul_nonsing_inv (Aᵀ * A) hdet]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    have hinner : ‖A.toEuclideanLin z‖ ^ 2 = inner ℝ z g := by
      rw [← real_inner_self_eq_norm_sq, ← hATAz, ← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    by_cases hz0 : ‖A.toEuclideanLin z‖ = 0
    · rw [hz0, mul_zero]; exact norm_nonneg g
    · have hAz_pos : 0 < ‖A.toEuclideanLin z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)
      have h1 : σ * ‖A.toEuclideanLin z‖ ^ 2 ≤ ‖A.toEuclideanLin z‖ * ‖g‖ :=
        (mul_le_mul_of_nonneg_left (hinner ▸ real_inner_le_norm z g) hσ_pos.le).trans
          (by nlinarith [A.minSingularValue_mul_norm_le z, norm_nonneg g])
      nlinarith
  have hsq_tot : ‖(scaledAugmentedMatrix A α)⁻¹.toEuclideanLin w‖ ^ 2 ≤ (μ * ‖w‖) ^ 2 := by
    rw [hMinv_w, sum_euclideanSpace_norm_sq, htop_sq, mul_pow, hw_eq, sum_euclideanSpace_norm_sq,
      hf_orth]
    have hbot_sq := pow_le_pow_left₀ (norm_nonneg _) hbot_le 2
    have hquad := inv_2x2_upper_bound (p := ‖A.toEuclideanLin y‖) (q := ‖A.toEuclideanLin z‖)
      hα hσ_pos hμ₂_pos hμ₂_eq
    have hg_sq : σ ^ 2 * ‖A.toEuclideanLin z‖ ^ 2 ≤ ‖g‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hAz_le_g 2
    have hfperp_sq : μ₁ ^ 2 * ‖f_perp‖ ^ 2 ≤ μ ^ 2 * ‖f_perp‖ ^ 2 := by
      rcases hμ₁ with hc0 | hle
      · have : f_perp = 0 := by simp [f_perp, hc0]
        simp [this]
      · exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (inv_nonneg.mpr hα.le) hle 2) (sq_nonneg _)
    have hμ₂_le : μ₂ ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ hμ₂_pos.le hμ₂ 2
    nlinarith [sq_nonneg ‖A.toEuclideanLin y‖, sq_nonneg ‖g‖, sq_nonneg μ₂]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hμ_nn (norm_nonneg w))).mp hsq_tot

/-- **Upper bound on `‖(Ã_α)⁻¹‖`** (`0 < α`, full column rank):
`‖(scaledAugmentedMatrix A α)⁻¹‖ ≤ 2 / min (2 * α) (√(α^2 + 4 * A.minSingularValue^2) - α)`. -/
theorem l2_opNorm_inv_scaledAugmentedMatrix_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n] {A : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) {α : ℝ} (hα : 0 < α) :
    ‖(scaledAugmentedMatrix A α)⁻¹‖ ≤
      2 / min (2 * α) (Real.sqrt (α ^ 2 + 4 * A.minSingularValue ^ 2) - α) := by
  let σ : ℝ := A.minSingularValue
  have hσ_pos : 0 < σ := A.minSingularValue_pos_of_mulVec_injective hA
  obtain ⟨hdiff_pos, _, _⟩ := inv_branch2_props hα hσ_pos
  let μ₁ : ℝ := α⁻¹
  let μ₂ : ℝ := 2 / (Real.sqrt (α ^ 2 + 4 * σ ^ 2) - α)
  have hμ_eq : max μ₁ μ₂ = 2 / min (2 * α) (Real.sqrt (α ^ 2 + 4 * σ ^ 2) - α) := by
    dsimp [μ₁, μ₂]
    by_cases hle : 2 * α ≤ Real.sqrt (α ^ 2 + 4 * σ ^ 2) - α
    · rw [min_eq_left hle, max_eq_left]
      · have hα_ne : α ≠ 0 := hα.ne'; field_simp
      · rw [div_le_iff₀ hdiff_pos, inv_mul_eq_div, le_div_iff₀ hα]; linarith
    · push Not at hle; rw [min_eq_right hle.le, max_eq_right]
      rw [le_div_iff₀ hdiff_pos, inv_mul_eq_div, div_le_iff₀ hα]; linarith
  rw [← hμ_eq]
  exact l2_opNorm_inv_scaledAugmentedMatrix_bound hA hα (le_max_right _ _)
    (Or.inr (le_max_left _ _))

private lemma inv_scaledAugmentedMatrix_ge_branch2 {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n] {A : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) {α : ℝ} (hα : 0 < α) :
    2 / (Real.sqrt (α ^ 2 + 4 * A.minSingularValue ^ 2) - α) ≤
      ‖(scaledAugmentedMatrix A α)⁻¹‖ := by
  let σ : ℝ := A.minSingularValue
  have hσ_pos : 0 < σ := A.minSingularValue_pos_of_mulVec_injective hA
  have hσ_ne : σ ≠ 0 := hσ_pos.ne'
  let μ₂ : ℝ := 2 / (Real.sqrt (α ^ 2 + 4 * σ ^ 2) - α)
  obtain ⟨_, hμ₂_pos, hμ₂_eq⟩ := inv_branch2_props hα hσ_pos
  have hμ₂_ne : μ₂ ≠ 0 := hμ₂_pos.ne'
  let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) :=
    ⟨Fintype.card n - 1, by rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos one_pos⟩
  let v₀ : EuclideanSpace ℝ n := A.toEuclideanLin.rightSingularBasis i₀
  have hv₀_norm : ‖v₀‖ = 1 := A.toEuclideanLin.rightSingularBasis.orthonormal.norm_eq_one i₀
  have hadj : Aᵀ.toEuclideanLin (A.toEuclideanLin v₀) = (σ ^ 2) • v₀ := by
    dsimp [σ]; rw [A.minSingularValue_def]; exact adjoint_self_rightSingularBasis A i₀
  let u₀ : EuclideanSpace ℝ m := σ⁻¹ • A.toEuclideanLin v₀
  let w : EuclideanSpace ℝ (m ⊕ n) :=
    WithLp.toLp 2 (Sum.elim u₀.ofLp ((-σ * μ₂) • v₀).ofLp)
  have hATu₀ : Aᵀ.toEuclideanLin u₀ = σ • v₀ := by
    dsimp [u₀]; rw [map_smul, hadj, smul_smul]; congr 1; field_simp
  have hMw : (scaledAugmentedMatrix A α).toEuclideanLin w = (-μ₂⁻¹) • w := by
    apply WithLp.ofLp_injective 2
    simp only [w, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.scaledAugmentedMatrix_mulVec_sumElim, WithLp.ofLp_smul]
    ext (i | j)
    · change α * (σ⁻¹ * (A.toEuclideanLin v₀).ofLp i) +
        (A.toEuclideanLin ((-σ * μ₂) • v₀)).ofLp i =
        (-μ₂⁻¹) * (σ⁻¹ * (A.toEuclideanLin v₀).ofLp i)
      rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      have hid : α - σ ^ 2 * μ₂ = -μ₂⁻¹ := by
        have h1 : (α - σ ^ 2 * μ₂) * μ₂ = α * μ₂ - σ ^ 2 * μ₂ ^ 2 := by ring
        rw [hμ₂_eq] at h1; field_simp; linarith
      calc α * (σ⁻¹ * (A.toEuclideanLin v₀).ofLp i) + -σ * μ₂ * (A.toEuclideanLin v₀).ofLp i
          = (α - σ ^ 2 * μ₂) * (σ⁻¹ * (A.toEuclideanLin v₀).ofLp i) := by field_simp; ring
        _ = (-μ₂⁻¹) * (σ⁻¹ * (A.toEuclideanLin v₀).ofLp i) := by rw [hid]
    · change (Aᵀ.toEuclideanLin u₀).ofLp j = (-μ₂⁻¹) * (-σ * μ₂ * v₀.ofLp j)
      rw [hATu₀, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; field_simp
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have hx0 : (-σ * μ₂) • v₀ = 0 := WithLp.ofLp_injective 2 (funext fun j ↦
      congrFun (congrArg WithLp.ofLp hw0) (Sum.inr j))
    have h0 := congrArg norm hx0
    rw [norm_smul, hv₀_norm, mul_one, norm_zero, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos hσ_pos, abs_of_pos hμ₂_pos] at h0
    exact (mul_pos hσ_pos hμ₂_pos).ne' h0
  have hdet := (scaledAugmentedMatrix A α).isUnit_iff_isUnit_det.mp
    (Matrix.isUnit_scaledAugmentedMatrix_of_mulVec_injective hA hα.ne')
  have hge := inv_opNorm_ge_of_eig hdet hw_ne (neg_ne_zero.mpr (inv_ne_zero hμ₂_ne)) hMw
  rwa [abs_neg, abs_inv, abs_of_pos hμ₂_pos, inv_inv] at hge

/-- **Exact spectral norm of `(Ã_α)⁻¹` in the strictly overdetermined regime `n < m`** (`0 < α`).
-/
theorem l2_opNorm_inv_scaledAugmentedMatrix_of_lt {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n] (hnm : Fintype.card n < Fintype.card m)
    {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec) {α : ℝ} (hα : 0 < α) :
    ‖(scaledAugmentedMatrix A α)⁻¹‖ =
      2 / min (2 * α) (Real.sqrt (α ^ 2 + 4 * A.minSingularValue ^ 2) - α) := by
  refine le_antisymm (l2_opNorm_inv_scaledAugmentedMatrix_le hA hα) ?_
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Aᵀ.toEuclideanLin) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker Aᵀ.toEuclideanLin
    rw [finrank_euclideanSpace] at hrk
    have hrng : Module.finrank ℝ (LinearMap.range Aᵀ.toEuclideanLin) ≤ Fintype.card n :=
      (Submodule.finrank_le _).trans (by simp [finrank_euclideanSpace])
    omega
  obtain ⟨⟨f₀, hf₀_ker⟩, hf₀_ne_sub⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  have hf₀_ne : f₀ ≠ 0 := fun h ↦ hf₀_ne_sub (Subtype.ext h)
  have hATf₀ : Aᵀ *ᵥ f₀.ofLp = 0 := congrArg WithLp.ofLp (LinearMap.mem_ker.mp hf₀_ker)
  let w : EuclideanSpace ℝ (m ⊕ n) := WithLp.toLp 2 (Sum.elim f₀.ofLp 0)
  have hMw : (scaledAugmentedMatrix A α).toEuclideanLin w = α • w := by
    apply WithLp.ofLp_injective 2
    simp only [w, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.scaledAugmentedMatrix_mulVec_sumElim, Matrix.mulVec_zero, add_zero, hATf₀,
      WithLp.ofLp_smul]
    ext (i | j) <;> simp
  have hw_ne : w ≠ 0 := fun hw0 ↦ hf₀_ne (WithLp.ofLp_injective 2 (funext fun i ↦
    congrFun (congrArg WithLp.ofLp hw0) (Sum.inl i)))
  have hdet := (scaledAugmentedMatrix A α).isUnit_iff_isUnit_det.mp
    (Matrix.isUnit_scaledAugmentedMatrix_of_mulVec_injective hA hα.ne')
  have hbr1 : α⁻¹ ≤ ‖(scaledAugmentedMatrix A α)⁻¹‖ := by
    simpa only [abs_of_pos hα] using inv_opNorm_ge_of_eig hdet hw_ne hα.ne' hMw
  have hbr2 := inv_scaledAugmentedMatrix_ge_branch2 hA hα
  by_cases hle : 2 * α ≤ Real.sqrt (α ^ 2 + 4 * A.minSingularValue ^ 2) - α
  · rw [min_eq_left hle]; convert hbr1 using 1; have hα_ne : α ≠ 0 := hα.ne'; field_simp
  · push Not at hle; rw [min_eq_right hle.le]; exact hbr2

/-- **Condition number upper bound for `Ã_α`** (`0 < α`, full column rank). -/
theorem l2CondNumber_scaledAugmentedMatrix_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n] {A : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) {α : ℝ} (hα : 0 < α) :
    (scaledAugmentedMatrix A α).l2CondNumber ≤
      (α + Real.sqrt (α ^ 2 + 4 * ‖A‖ ^ 2)) /
        min (2 * α) (Real.sqrt (α ^ 2 + 4 * A.minSingularValue ^ 2) - α) := by
  rw [Matrix.l2CondNumber_def, l2_opNorm_scaledAugmentedMatrix hA hα]
  exact (mul_le_mul_of_nonneg_left (l2_opNorm_inv_scaledAugmentedMatrix_le hA hα)
    (by positivity)).trans_eq (by ring)

/-- **Exact condition number formula for `Ã_α`** in the strictly overdetermined regime `n < m`:
`κ₂(Ã_α) = (α + √(α^2 + 4‖A‖^2)) / min(2α, √(α^2 + 4σ_min(A)^2) - α)`. -/
theorem l2CondNumber_scaledAugmentedMatrix_of_lt {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n] (hnm : Fintype.card n < Fintype.card m)
    {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec) {α : ℝ} (hα : 0 < α) :
    (scaledAugmentedMatrix A α).l2CondNumber =
      (α + Real.sqrt (α ^ 2 + 4 * ‖A‖ ^ 2)) /
        min (2 * α) (Real.sqrt (α ^ 2 + 4 * A.minSingularValue ^ 2) - α) := by
  rw [Matrix.l2CondNumber_def, l2_opNorm_scaledAugmentedMatrix hA hα,
    l2_opNorm_inv_scaledAugmentedMatrix_of_lt hnm hA hα]; ring

private lemma optimal_alpha_props {σ : ℝ} (hσ : 0 < σ) :
    let α_opt := 2 ^ (-(1 : ℝ) / 2) * σ
    α_opt = σ / Real.sqrt 2 ∧ 0 < α_opt ∧
      Real.sqrt (α_opt ^ 2 + 4 * σ ^ 2) = 3 * α_opt ∧
      min (2 * α_opt) (Real.sqrt (α_opt ^ 2 + 4 * σ ^ 2) - α_opt) = 2 * α_opt := by
  intro α_opt
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2_ne : Real.sqrt 2 ≠ 0 := hsq2_pos.ne'
  have heq : α_opt = σ / Real.sqrt 2 := by
    dsimp [α_opt]; rw [neg_div, Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow, inv_mul_eq_div]
  have hpos : 0 < α_opt := by rw [heq]; positivity
  have hsqrt : Real.sqrt (α_opt ^ 2 + 4 * σ ^ 2) = 3 * α_opt := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * α_opt)]; congr 1
    rw [heq]; field_simp; nlinarith [Real.sq_sqrt zero_le_two]
  exact ⟨heq, hpos, hsqrt, min_eq_left (by linarith)⟩

private lemma scaledCondFormula_min_at_optimal {σ_min σ_max α : ℝ}
    (hσ_min : 0 < σ_min) (hα : 0 < α) :
    let α_opt := 2 ^ (-(1 : ℝ) / 2) * σ_min
    (α_opt + Real.sqrt (α_opt ^ 2 + 4 * σ_max ^ 2)) /
        min (2 * α_opt) (Real.sqrt (α_opt ^ 2 + 4 * σ_min ^ 2) - α_opt) ≤
      (α + Real.sqrt (α ^ 2 + 4 * σ_max ^ 2)) /
        min (2 * α) (Real.sqrt (α ^ 2 + 4 * σ_min ^ 2) - α) := by
  intro α_opt
  obtain ⟨hα_opt_eq, hα_opt_pos, hsqrt_opt, hopt_min⟩ := optimal_alpha_props hσ_min
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hdiff_pos : 0 < Real.sqrt (α ^ 2 + 4 * σ_min ^ 2) - α :=
    sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by nlinarith))
  have hmin_pos : 0 < min (2 * α) (Real.sqrt (α ^ 2 + 4 * σ_min ^ 2) - α) :=
    lt_min (by positivity) hdiff_pos
  by_cases hle : α ≤ α_opt
  · refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) hmin_pos (min_le_left _ _))
    rw [hopt_min, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : Real.sqrt (α ^ 2 * (α_opt ^ 2 + 4 * σ_max ^ 2)) ≤
        Real.sqrt (α_opt ^ 2 * (α ^ 2 + 4 * σ_max ^ 2)) := by
      refine Real.sqrt_le_sqrt ?_
      have hsq_le : α ^ 2 ≤ α_opt ^ 2 := pow_le_pow_left₀ hα.le hle 2
      nlinarith [sq_nonneg σ_max]
    rw [Real.sqrt_mul (sq_nonneg α), Real.sqrt_mul (sq_nonneg α_opt), Real.sqrt_sq hα.le,
      Real.sqrt_sq hα_opt_pos.le] at h1
    dsimp [α_opt] at h1 ⊢; nlinarith
  · push Not at hle
    refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) hmin_pos (min_le_right _ _))
    rw [hopt_min, div_le_div_iff₀ (by positivity) hdiff_pos]
    have hopt_id : (α_opt + Real.sqrt (α_opt ^ 2 + 4 * σ_min ^ 2)) * (2 * α_opt) =
        4 * σ_min ^ 2 := by
      rw [hsqrt_opt]; dsimp [α_opt]; rw [hα_opt_eq]; field_simp; nlinarith [hsq2_sq]
    have hrhs_id : (α + Real.sqrt (α ^ 2 + 4 * σ_min ^ 2)) *
        (Real.sqrt (α ^ 2 + 4 * σ_min ^ 2) - α) = 4 * σ_min ^ 2 := by
      have hsq := Real.sq_sqrt (by positivity : 0 ≤ α ^ 2 + 4 * σ_min ^ 2); nlinarith
    have hsq_lt : α_opt ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ hα_opt_pos.le hle.le 2
    have hprod := mul_le_mul
      (add_le_add hle.le (Real.sqrt_le_sqrt (by linarith :
        α_opt ^ 2 + 4 * σ_max ^ 2 ≤ α ^ 2 + 4 * σ_max ^ 2)))
      (add_le_add hle.le (Real.sqrt_le_sqrt (by linarith :
        α_opt ^ 2 + 4 * σ_min ^ 2 ≤ α ^ 2 + 4 * σ_min ^ 2)))
      (by positivity) (by positivity)
    set c := (Real.sqrt (α ^ 2 + 4 * σ_min ^ 2) - α) * (2 * α_opt)
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 4 * σ_min ^ 2)
    calc (α_opt + Real.sqrt (α_opt ^ 2 + 4 * σ_max ^ 2)) *
            (Real.sqrt (α ^ 2 + 4 * σ_min ^ 2) - α) * (4 * σ_min ^ 2)
        = ((α_opt + Real.sqrt (α_opt ^ 2 + 4 * σ_max ^ 2)) *
            (α_opt + Real.sqrt (α_opt ^ 2 + 4 * σ_min ^ 2))) * c := by
          dsimp [c]; linear_combination
            (α_opt + Real.sqrt (α_opt ^ 2 + 4 * σ_max ^ 2)) *
              (Real.sqrt (α ^ 2 + 4 * σ_min ^ 2) - α) * hopt_id.symm
      _ ≤ ((α + Real.sqrt (α ^ 2 + 4 * σ_max ^ 2)) *
            (α + Real.sqrt (α ^ 2 + 4 * σ_min ^ 2))) * c :=
          mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = (α + Real.sqrt (α ^ 2 + 4 * σ_max ^ 2)) * (2 * α_opt) * (4 * σ_min ^ 2) := by
          dsimp [c]; linear_combination
            (α + Real.sqrt (α ^ 2 + 4 * σ_max ^ 2)) * (2 * α_opt) * hrhs_id

/-- **Optimal scaling of the augmented system**: setting
`α_opt = 2 ^ (-1 / 2) * A.minSingularValue` yields
`κ₂(Ã_{α_opt}) = (1 + √(1 + 8 κ₂(A)^2)) / 2` and satisfies `κ₂(A) ≤ κ₂(Ã_{α_opt}) ≤ 2 κ₂(A)`
for all `m ≥ n` (`[Nonempty n]`), and minimizes `κ₂(Ã_α)` over all `0 < α` under strict
overdetermination `n < m`. -/
theorem optimal_scaling_l2CondNumber_scaledAugmentedMatrix {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n] {A : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) :
    let α_opt := 2 ^ (-(1 : ℝ) / 2) * A.minSingularValue
    (scaledAugmentedMatrix A α_opt).l2CondNumber =
        (1 + Real.sqrt (1 + 8 * rectCondNumber A ^ 2)) / 2 ∧
      rectCondNumber A ≤ (scaledAugmentedMatrix A α_opt).l2CondNumber ∧
      (scaledAugmentedMatrix A α_opt).l2CondNumber ≤ 2 * rectCondNumber A ∧
      (Fintype.card n < Fintype.card m →
        ∀ ⦃α : ℝ⦄, 0 < α →
          (scaledAugmentedMatrix A α_opt).l2CondNumber ≤
            (scaledAugmentedMatrix A α).l2CondNumber) := by
  intro α_opt
  have hσ_pos : 0 < A.minSingularValue := A.minSingularValue_pos_of_mulVec_injective hA
  have hσ_ne : A.minSingularValue ≠ 0 := hσ_pos.ne'
  obtain ⟨hα_opt_eq, hα_opt_pos, hsqrt_opt, hopt_min⟩ := optimal_alpha_props hσ_pos
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hκ_eq : rectCondNumber A = ‖A‖ / A.minSingularValue :=
    rectCondNumber_eq_div_minSingularValue_of_mulVec_injective hA
  have hformula :
      (α_opt + Real.sqrt (α_opt ^ 2 + 4 * ‖A‖ ^ 2)) /
          min (2 * α_opt) (Real.sqrt (α_opt ^ 2 + 4 * A.minSingularValue ^ 2) - α_opt) =
        (1 + Real.sqrt (1 + 8 * rectCondNumber A ^ 2)) / 2 := by
    rw [hopt_min, hκ_eq]; dsimp [α_opt]; rw [hα_opt_eq]
    have hsqrt_factor :
        Real.sqrt ((A.minSingularValue / Real.sqrt 2) ^ 2 + 4 * ‖A‖ ^ 2) =
          (A.minSingularValue / Real.sqrt 2) *
            Real.sqrt (1 + 8 * (‖A‖ / A.minSingularValue) ^ 2) := by
      have harg : (A.minSingularValue / Real.sqrt 2) ^ 2 + 4 * ‖A‖ ^ 2 =
          (A.minSingularValue / Real.sqrt 2) ^ 2 *
            (1 + 8 * (‖A‖ / A.minSingularValue) ^ 2) := by field_simp; nlinarith [hsq2_sq]
      rw [harg, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity : 0 ≤ A.minSingularValue / Real.sqrt 2)]
    rw [hsqrt_factor]; field_simp
  have hexact : (scaledAugmentedMatrix A α_opt).l2CondNumber =
      (1 + Real.sqrt (1 + 8 * rectCondNumber A ^ 2)) / 2 := by
    refine le_antisymm ((l2CondNumber_scaledAugmentedMatrix_le hA hα_opt_pos).trans_eq hformula) ?_
    rw [Matrix.l2CondNumber_def, l2_opNorm_scaledAugmentedMatrix hA hα_opt_pos,
      ← hformula, hopt_min]
    have hbr2 := inv_scaledAugmentedMatrix_ge_branch2 hA hα_opt_pos
    rw [hsqrt_opt, show 3 * α_opt - α_opt = 2 * α_opt by ring] at hbr2
    have hα_ne : α_opt ≠ 0 := hα_opt_pos.ne'
    exact (mul_le_mul_of_nonneg_left hbr2 (by positivity)).trans_eq' (by dsimp [α_opt]; field_simp)
  have hAne : A ≠ 0 := fun h0 ↦ by simp [h0] at hσ_pos
  have hκ_ge1 : 1 ≤ rectCondNumber A := Matrix.one_le_rectCondNumber_of_ne_zero hAne
  have hlo : rectCondNumber A ≤ (1 + Real.sqrt (1 + 8 * rectCondNumber A ^ 2)) / 2 := by
    linarith [Real.le_sqrt_of_sq_le
      (by nlinarith : (2 * rectCondNumber A - 1) ^ 2 ≤ 1 + 8 * rectCondNumber A ^ 2)]
  have hhi : (1 + Real.sqrt (1 + 8 * rectCondNumber A ^ 2)) / 2 ≤ 2 * rectCondNumber A := by
    have hsq : Real.sqrt (1 + 8 * rectCondNumber A ^ 2) ≤ 4 * rectCondNumber A - 1 :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    linarith
  refine ⟨hexact, hexact ▸ hlo, hexact ▸ hhi, fun hlt α hα ↦ ?_⟩
  rw [l2CondNumber_scaledAugmentedMatrix_of_lt hlt hA hα, hexact, ← hformula]
  exact scaledCondFormula_min_at_optimal hσ_pos hα

/-- **Unscaled augmented condition number formula (`α = 1`)**:
`κ₂(Ã) = (1 + √(1 + 4‖A‖^2)) / min(2, √(1 + 4σ_min(A)^2) - 1)` when `n < m`, simplifying to
`((1 + √(1 + 4‖A‖^2))(1 + √(1 + 4σ_min(A)^2))) / (4σ_min(A)^2)` whenever `σ_min(A) ≤ √2`. -/
theorem unscaled_l2CondNumber_augmentedMatrix {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n] (hnm : Fintype.card n < Fintype.card m)
    {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec) :
    (augmentedMatrix A).l2CondNumber =
        (1 + Real.sqrt (1 + 4 * ‖A‖ ^ 2)) /
          min 2 (Real.sqrt (1 + 4 * A.minSingularValue ^ 2) - 1) ∧
      (A.minSingularValue ≤ Real.sqrt 2 →
        (augmentedMatrix A).l2CondNumber =
          ((1 + Real.sqrt (1 + 4 * ‖A‖ ^ 2)) *
              (1 + Real.sqrt (1 + 4 * A.minSingularValue ^ 2))) /
            (4 * A.minSingularValue ^ 2)) := by
  have hmain : (augmentedMatrix A).l2CondNumber =
      (1 + Real.sqrt (1 + 4 * ‖A‖ ^ 2)) /
        min 2 (Real.sqrt (1 + 4 * A.minSingularValue ^ 2) - 1) := by
    simpa [Matrix.augmentedMatrix_def] using
      l2CondNumber_scaledAugmentedMatrix_of_lt hnm hA zero_lt_one
  refine ⟨hmain, fun hle ↦ ?_⟩
  rw [hmain]
  have hσ_pos : 0 < A.minSingularValue := A.minSingularValue_pos_of_mulVec_injective hA
  have hσ_ne : A.minSingularValue ≠ 0 := hσ_pos.ne'
  have hsq_le : Real.sqrt (1 + 4 * A.minSingularValue ^ 2) ≤ 3 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have hpow := pow_le_pow_left₀ hσ_pos.le hle 2; rw [Real.sq_sqrt zero_le_two] at hpow; linarith
  rw [min_eq_right (by linarith)]
  have hdiff_ne : Real.sqrt (1 + 4 * A.minSingularValue ^ 2) - 1 ≠ 0 := by
    have := Real.lt_sqrt_of_sq_lt (by nlinarith : 1 ^ 2 < 1 + 4 * A.minSingularValue ^ 2); linarith
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ 1 + 4 * A.minSingularValue ^ 2)
  rw [div_eq_div_iff hdiff_ne (by positivity)]
  linear_combination -(1 + Real.sqrt (1 + 4 * ‖A‖ ^ 2)) * hsq

private lemma l2_opNorm_inv_scaledAugmentedMatrix_square {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hAu : IsUnit A) {α : ℝ} (hα : 0 < α) :
    ‖(scaledAugmentedMatrix A α)⁻¹‖ ≤
      2 / (Real.sqrt (α ^ 2 + 4 * A.minSingularValue ^ 2) - α) := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hAu
  have hA : Function.Injective A.mulVec := fun x y hxy ↦ by
    have h := congrArg (A⁻¹ *ᵥ ·) hxy
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec] using h
  have hcompl : A.complRangeProjector = 0 := by
    rw [Matrix.complRangeProjector_def, Matrix.IsUnit.pinv_eq_inv hAu,
      Matrix.mul_nonsing_inv A hdet, sub_self]
  exact l2_opNorm_inv_scaledAugmentedMatrix_bound hA hα le_rfl (Or.inl hcompl)

/-- **Counterexample to Section 4.4 formulas and optimality when `n = m`**:
on the square invertible `2 × 2` matrices `A₁ = I₂` and `A₂ = 2 I₂` (`m = n = 2`):
1. at `A₁ = I₂`, `κ₂(Ã_{α_opt}) = 2` whereas `κ₂(Ã_{1/4}) ≤ 25 / 16 < 2` (disproving global
   optimality over `0 < α`) and strictly below the literal `min(2α, ...)` formula;
2. at `A₂ = 2 I₂`, `κ₂(Ã) ≤ 7 / 4`, strictly below the literal unscaled `α = 1` formula. -/
theorem scaledAugmentedMatrix_square_counterexamples :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let α_opt := 2 ^ (-(1 : ℝ) / 2) * A₁.minSingularValue
    Function.Injective A₁.mulVec ∧ Function.Injective A₂.mulVec ∧
      (scaledAugmentedMatrix A₁ α_opt).l2CondNumber = 2 ∧
      (scaledAugmentedMatrix A₁ (1 / 4)).l2CondNumber ≤ 25 / 16 ∧
      (scaledAugmentedMatrix A₁ (1 / 4)).l2CondNumber <
        (scaledAugmentedMatrix A₁ α_opt).l2CondNumber ∧
      (scaledAugmentedMatrix A₁ (1 / 4)).l2CondNumber <
        ((1 / 4 : ℝ) + Real.sqrt ((1 / 4 : ℝ) ^ 2 + 4 * ‖A₁‖ ^ 2)) /
          min (2 * (1 / 4 : ℝ))
            (Real.sqrt ((1 / 4 : ℝ) ^ 2 + 4 * A₁.minSingularValue ^ 2) - 1 / 4) ∧
      (augmentedMatrix A₂).l2CondNumber ≤ 7 / 4 ∧
      (augmentedMatrix A₂).l2CondNumber <
        (1 + Real.sqrt (1 + 4 * ‖A₂‖ ^ 2)) /
          min 2 (Real.sqrt (1 + 4 * A₂.minSingularValue ^ 2) - 1) := by
  intro A₁ A₂ α_opt
  have h1u : IsUnit A₁ := isUnit_one
  have h2u : IsUnit A₂ := (Matrix.isUnit_iff_isUnit_det A₂).mpr (by simp [A₂])
  have h1inj : Function.Injective A₁.mulVec := fun x y hxy ↦ by
    simpa only [A₁, Matrix.one_mulVec] using hxy
  have h2inj : Function.Injective A₂.mulVec := fun x y hxy ↦ by
    simpa only [A₂, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul,
      inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul] using congrArg ((2⁻¹ : ℝ) • ·) hxy
  have hA₁_norm : ‖A₁‖ = 1 := by simp [A₁]
  have hA₁_sig : A₁.minSingularValue = 1 := by
    have h := Matrix.l2_opNorm_pinv_eq_inv_minSingularValue_of_mulVec_injective h1inj
    rw [Matrix.IsUnit.pinv_eq_inv h1u, inv_one, hA₁_norm] at h
    exact inv_eq_one.mp h.symm
  have hA₂_norm : ‖A₂‖ = 2 := by
    simp only [A₂, norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
      show ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 from hA₁_norm, mul_one]
  have hA₂_sig : A₂.minSingularValue = 2 := by
    have hrc : rectCondNumber A₂ = 1 := by
      simpa only [A₂] using (rectCondNumber_smul_of_ne_zero A₁ two_ne_zero).trans
        (rectCondNumber_one (n := Fin 2) (𝕜 := ℝ))
    have h := rectCondNumber_eq_div_minSingularValue_of_mulVec_injective h2inj
    rw [hrc, hA₂_norm] at h
    exact ((div_eq_one_iff_eq (A₂.minSingularValue_pos_of_mulVec_injective h2inj).ne').mp
      h.symm).symm
  have hopt_eq : (scaledAugmentedMatrix A₁ α_opt).l2CondNumber = 2 := by
    have h := (optimal_scaling_l2CondNumber_scaledAugmentedMatrix h1inj).1
    rw [rectCondNumber_one] at h
    have hval : (1 + Real.sqrt (1 + 8 * (1 : ℝ) ^ 2)) / 2 = 2 := by
      rw [show (1 : ℝ) + 8 * 1 ^ 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    exact h.trans hval
  have hcond1_le : (scaledAugmentedMatrix A₁ (1 / 4)).l2CondNumber ≤ 25 / 16 := by
    rw [Matrix.l2CondNumber_def, l2_opNorm_scaledAugmentedMatrix h1inj (by norm_num), hA₁_norm]
    have hinv := l2_opNorm_inv_scaledAugmentedMatrix_square h1u (by norm_num : (0 : ℝ) < 1 / 4)
    rw [hA₁_sig] at hinv
    set s := Real.sqrt ((1 / 4 : ℝ) ^ 2 + 4 * 1 ^ 2)
    have hdiff_pos : 0 < s - 1 / 4 := sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by norm_num))
    have hs_sq : s ^ 2 = 65 / 16 := by dsimp [s]; rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hs_lt : s < 9 / 4 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have h4s_ne : 4 * s - 1 ≠ 0 := by linarith
    have hid : ((1 / 4 : ℝ) + s) / 2 * (2 / (s - 1 / 4)) = ((1 / 4 + s) / 2) ^ 2 := by
      field_simp [hdiff_pos.ne', h4s_ne]; nlinarith [hs_sq]
    exact ((mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq hid).trans (by nlinarith)
  have hlit1 : (2 : ℝ) <
      ((1 / 4 : ℝ) + Real.sqrt ((1 / 4 : ℝ) ^ 2 + 4 * ‖A₁‖ ^ 2)) /
        min (2 * (1 / 4 : ℝ))
          (Real.sqrt ((1 / 4 : ℝ) ^ 2 + 4 * A₁.minSingularValue ^ 2) - 1 / 4) := by
    rw [hA₁_norm, hA₁_sig]
    set s := Real.sqrt ((1 / 4 : ℝ) ^ 2 + 4 * 1 ^ 2)
    have hs_ge2 : 2 ≤ s := Real.le_sqrt_of_sq_le (by norm_num)
    calc (2 : ℝ) < (1 / 4 + 2) / (1 / 2) := by norm_num
      _ ≤ _ := div_le_div₀ (by positivity) (by linarith)
          (lt_min (by norm_num) (by linarith)) ((min_le_left _ _).trans_eq (by norm_num))
  have hcond2_le : (augmentedMatrix A₂).l2CondNumber ≤ 7 / 4 := by
    rw [Matrix.augmentedMatrix_def, Matrix.l2CondNumber_def,
      l2_opNorm_scaledAugmentedMatrix h2inj zero_lt_one, hA₂_norm]
    have hinv := l2_opNorm_inv_scaledAugmentedMatrix_square h2u zero_lt_one
    rw [hA₂_sig] at hinv
    set s := Real.sqrt ((1 : ℝ) ^ 2 + 4 * 2 ^ 2)
    have hs_gt4 : 4 < s := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hs_lt5 : s < 5 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have hdiff_pos : 0 < s - 1 := by linarith
    have hid : (1 + s) / 2 * (2 / (s - 1)) = (1 + s) / (s - 1) := by field_simp [hdiff_pos.ne']
    exact ((mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq hid).trans
      (by rw [div_le_iff₀ hdiff_pos]; linarith)
  have hlit2 : (7 / 4 : ℝ) < (1 + Real.sqrt (1 + 4 * ‖A₂‖ ^ 2)) /
      min 2 (Real.sqrt (1 + 4 * A₂.minSingularValue ^ 2) - 1) := by
    rw [hA₂_norm, hA₂_sig]
    set r := Real.sqrt (1 + 4 * 2 ^ 2)
    have hr : 4 < r := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [min_eq_left (by linarith)]; linarith
  exact ⟨h1inj, h2inj, hopt_eq, hcond1_le, by linarith,
    lt_of_le_of_lt (hcond1_le.trans (by norm_num : (25 / 16 : ℝ) ≤ 2)) hlit1,
    hcond2_le, hcond2_le.trans_lt hlit2⟩

/-- **QR split-preconditioning congruence**:
for any nonsingular right preconditioner `R : Matrix (Fin n) (Fin n) ℝ`,
`diag(I, R⁻ᵀ) * Ã * diag(I, R⁻¹) = augmentedMatrix (A * R⁻¹)`. -/
theorem splitPrecond_augmentedMatrix_congruence {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R) :
    Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0 (Rᵀ)⁻¹ *
        augmentedMatrix A *
        Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0 R⁻¹ =
      augmentedMatrix (A * R⁻¹) := by
  have hRT : IsUnit Rᵀ :=
    Rᵀ.isUnit_iff_isUnit_det.mpr (Matrix.det_transpose R ▸ R.isUnit_iff_isUnit_det.mp hR)
  have hPinv : (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0 Rᵀ)⁻¹ =
      Matrix.fromBlocks 1 0 0 (Rᵀ)⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.mul_nonsing_inv Rᵀ (Rᵀ.isUnit_iff_isUnit_det.mp hRT)]
  have hPinvT : ((Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0 Rᵀ)⁻¹)ᵀ =
      Matrix.fromBlocks 1 0 0 R⁻¹ := by
    simp [hPinv, Matrix.fromBlocks_transpose, Matrix.transpose_nonsing_inv]
  have hcong := A.splitPrecond_qr_congruence_augmentedMatrix hR
  dsimp only at hcong; rwa [hPinvT, hPinv] at hcong

/-- **Split-preconditioned augmented system equivalence**: with `δx̃ = R δx`, solving
`diag(I, R⁻ᵀ) * Ã * diag(I, R⁻¹) * [δr; δx̃] = diag(I, R⁻ᵀ) * [f; g]` (equivalently,
`augmentedMatrix (A * R⁻¹) * [δr; δx̃] = [f; R⁻ᵀ g]`) is equivalent to solving the original
augmented system `Ã * [δr; δx] = [f; g]`. -/
theorem splitPrecond_augmented_eq_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R)
    (δr f : EuclideanSpace ℝ (Fin m)) (δx g : EuclideanSpace ℝ (Fin n)) :
    let δx_tilde := R.toEuclideanLin δx
    let g_tilde := (Rᵀ)⁻¹.toEuclideanLin g
    ((Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0 (Rᵀ)⁻¹ *
          augmentedMatrix A *
          Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0 R⁻¹) *ᵥ
        Sum.elim δr.ofLp δx_tilde.ofLp =
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0 (Rᵀ)⁻¹ *ᵥ
        Sum.elim f.ofLp g.ofLp ↔
      augmentedMatrix A *ᵥ Sum.elim δr.ofLp δx.ofLp = Sum.elim f.ofLp g.ofLp) ∧
    (augmentedMatrix (A * R⁻¹) *ᵥ Sum.elim δr.ofLp δx_tilde.ofLp =
        Sum.elim f.ofLp g_tilde.ofLp ↔
      augmentedMatrix A *ᵥ Sum.elim δr.ofLp δx.ofLp = Sum.elim f.ofLp g.ofLp) := by
  intro δx_tilde g_tilde
  have hdetR : IsUnit R.det := R.isUnit_iff_isUnit_det.mp hR
  have hdetRT : IsUnit Rᵀ.det := Matrix.det_transpose R ▸ hdetR
  have hrhs : Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0 (Rᵀ)⁻¹ *ᵥ
      Sum.elim f.ofLp g.ofLp = Sum.elim f.ofLp g_tilde.ofLp := by
    rw [Matrix.fromBlocks_mulVec]
    simp [Matrix.one_mulVec, Matrix.zero_mulVec, g_tilde, Matrix.toEuclideanLin]
  have hcore : augmentedMatrix (A * R⁻¹) *ᵥ Sum.elim δr.ofLp δx_tilde.ofLp =
      Sum.elim f.ofLp g_tilde.ofLp ↔
      augmentedMatrix A *ᵥ Sum.elim δr.ofLp δx.ofLp = Sum.elim f.ofLp g.ofLp := by
    rw [Matrix.augmentedMatrix_mulVec_sumElim, Matrix.augmentedMatrix_mulVec_sumElim]
    have htop : (A * R⁻¹) *ᵥ δx_tilde.ofLp = A *ᵥ δx.ofLp := by
      change (A * R⁻¹) *ᵥ (R *ᵥ δx.ofLp) = A *ᵥ δx.ofLp
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul R hdetR, Matrix.mul_one]
    have hbot : (A * R⁻¹)ᵀ *ᵥ δr.ofLp = g_tilde.ofLp ↔ Aᵀ *ᵥ δr.ofLp = g.ofLp := by
      rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
      change ((Rᵀ)⁻¹ * Aᵀ) *ᵥ δr.ofLp = (Rᵀ)⁻¹ *ᵥ g.ofLp ↔ Aᵀ *ᵥ δr.ofLp = g.ofLp
      rw [← Matrix.mulVec_mulVec]
      refine ⟨fun h ↦ ?_, fun h ↦ congrArg ((Rᵀ)⁻¹ *ᵥ ·) h⟩
      have h' := congrArg (Rᵀ *ᵥ ·) h
      rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Rᵀ hdetRT, Matrix.one_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Rᵀ hdetRT, Matrix.one_mulVec] at h'
    rw [htop]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> ext (i | j)
    · exact congrFun h (Sum.inl i)
    · exact congrFun (hbot.mp (funext fun k ↦ congrFun h (Sum.inr k))) j
    · exact congrFun h (Sum.inl i)
    · exact congrFun (hbot.mpr (funext fun k ↦ congrFun h (Sum.inr k))) j
  rw [splitPrecond_augmentedMatrix_congruence A hR, hrhs]; exact ⟨hcore, hcore⟩

end ScalingAndSplitPreconditioning

end Papers.arxiv_2405_18363
