module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuelei Lin, Jiamei Dong, Sean Hon, "A
   single-sided all-at-once preconditioning for linear system from a non-local evolutionary
   equation with weakly singular kernels", arXiv:2404.13974 (v1),
   https://arxiv.org/abs/2404.13974. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13974.ResidualBound
public import Papers.arxiv_2404_13974.SpatialSpectral

/-!
# Uniform Condition Number Bound $\nu(\eta)$ and Minimum $3$ at $\eta = \sqrt{3}/2$

This module formalizes Theorem 7 of Xuelei Lin, Jiamei Dong, and Sean Hon, *A single-sided
all-at-once preconditioning for linear system from a non-local evolutionary equation with weakly
singular kernels*, `arXiv:2404.13974v1`, under standard Lean axioms: the uniform condition-number
bound and unique minimization at $\eta = \sqrt{3}/2$ for the auxiliary two-sided preconditioned
system, together with a genuine-carrier counterexample at $\eta = 1/2$ for the printed intermediate
upper Loewner bound in Equation (3.22).

## Main declarations

- **Condition-number bounds and optimal $\eta = \sqrt{3}/2$ (Theorem 7)**:
  `Papers.arxiv_2404_13974.tauSpatialMatrixEta_eq_smul`,
  `Papers.arxiv_2404_13974.correctedCondBoundNu`,
  `Papers.arxiv_2404_13974.correctedCondBoundNu_eq_condBoundNu_of_ge`,
  `Papers.arxiv_2404_13974.twoSidedMatrixEta_mul_transpose_sandwich`,
  `Papers.arxiv_2404_13974.l2CondNumber_twoSidedMatrixEta_le_correctedCondBoundNu`,
  `Papers.arxiv_2404_13974.sSup_l2CondNumber_twoSidedMatrixEta_le_correctedCondBoundNu`,
  `Papers.arxiv_2404_13974.l2CondNumber_twoSidedMatrixEta_le_condBoundNu_of_ge`,
  `Papers.arxiv_2404_13974.sSup_l2CondNumber_twoSidedMatrixEta_le_condBoundNu_of_ge`,
  `Papers.arxiv_2404_13974.condBoundNu_sqrt_three_div_two`,
  `Papers.arxiv_2404_13974.three_le_condBoundNu`,
  `Papers.arxiv_2404_13974.isLeast_condBoundNu`,
  `Papers.arxiv_2404_13974.correctedCondBoundNu_sqrt_three_div_two`,
  `Papers.arxiv_2404_13974.three_le_correctedCondBoundNu`,
  `Papers.arxiv_2404_13974.isLeast_correctedCondBoundNu`,
  `Papers.arxiv_2404_13974.correctedCondBoundNu_eq_three_iff`,
  `Papers.arxiv_2404_13974.l2CondNumber_twoSidedMatrix_le_three`,
  `Papers.arxiv_2404_13974.bddAbove_l2CondNumber_twoSidedMatrix`,
  `Papers.arxiv_2404_13974.sSup_l2CondNumber_twoSidedMatrix_le_three`,
  `Papers.arxiv_2404_13974.not_twoSidedMatrixEta_mul_transpose_le_printed_at_half`.

## Source correspondence & formalization notes

- `main.tex` (`arXiv:2404.13974v1`):
  Section 3.1 (Equation (3.16) and Theorem 7).
- In the proof of Theorem 7 (the Rayleigh quotient bound and Equation (3.22)) and in Theorem 7
  itself, applying Proposition 3 to Equation (3.20) ($1/(2\eta) \le \xi_1/\zeta_1 \le 3/(2\eta)$)
  and Equation (3.21) ($2\eta/3 \le \xi_3/\zeta_3 \le 2\eta$) gives $\max\{3/(2\eta), 2\eta, 1\}$
  rather than $\max\{1/(2\eta), 2\eta, 1\}$. At $\eta = 1/2$, the printed Loewner upper bound in
  Equation (3.22) fails on a genuine $1 \times 1$ discretization
  (`not_twoSidedMatrixEta_mul_transpose_le_printed_at_half`). For $\eta \ge \sqrt{3}/2$, both
  bounds coincide (`correctedCondBoundNu_eq_condBoundNu_of_ge`), so $\sup_{N, J}
  \kappa_2(\mathbf{P}_l^{-1} \mathbf{A} \mathbf{P}_r^{-1}) \le 3$ at $\eta = \sqrt{3}/2$ holds
  verbatim, while for all $\eta > 0$ `correctedCondBoundNu` holds uniformly and has unique
  minimizer $\eta = \sqrt{3}/2$ (`correctedCondBoundNu_eq_three_iff`); see
  `Papers/arxiv_2404_13974/README.md` (`## Formalization Notes`).
-/

public section

open scoped Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2404_13974

/-! ### Uniform Condition Number Bound $\nu(\eta)$ and Minimum $3$ at $\eta = \sqrt{3}/2$ -/

section ConditionNumberBound

private lemma posDef_spatialMatrix_local {d : ℕ} [NeZero d] (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i) (m : Fin d → ℕ) :
    (spatialMatrix c a_lo a_hi β w m).PosDef :=
  posDef_spatialMatrix β w m hc ha hw

private lemma posDef_tauSpatialMatrixEta_local {d : ℕ} [NeZero d] {η : ℝ} (hη : 0 < η)
    (c a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ)
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i) (m : Fin d → ℕ) :
    (tauSpatialMatrixEta η c a_lo a_hi β w m).PosDef :=
  posDef_tauSpatialMatrixEta hη β w m hc ha hw

private lemma posDef_tauSpatialMatrix_local {d : ℕ} [NeZero d] (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i) (m : Fin d → ℕ) :
    (tauSpatialMatrix c a_lo a_hi β w m).PosDef :=
  posDef_tauSpatialMatrix β w m hc ha hw

private lemma loewner_smul_mono {ι : Type*} {A B : Matrix ι ι ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hAB : A ≤ B) : r • A ≤ r • B := by
  rw [Matrix.le_iff, ← smul_sub]; exact (Matrix.le_iff.mp hAB).smul hr

private lemma mul_le_mul_transpose_same {ι κ : Type*} [Fintype ι] [Finite κ]
    {A B : Matrix ι ι ℝ} (hAB : A ≤ B) (C : Matrix κ ι ℝ) :
    C * A * Cᵀ ≤ C * B * Cᵀ := by
  rw [Matrix.le_iff]
  have hsub : C * B * Cᵀ - C * A * Cᵀ = (Cᵀ)ᴴ * (B - A) * Cᵀ := by
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]; exact (Matrix.le_iff.mp hAB).conjTranspose_mul_mul_same Cᵀ

private lemma cfcSqrt_transpose {ι : Type*} [Fintype ι]
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint]
    (P : Matrix ι ι ℝ) : (CFC.sqrt P)ᵀ = CFC.sqrt P := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq

private lemma cfcSqrt_inv_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) :
    ((CFC.sqrt P)⁻¹)ᵀ = (CFC.sqrt P)⁻¹ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_nonsing_inv,
    Matrix.conjTranspose_eq_transpose_of_trivial, cfcSqrt_transpose P]

private lemma cfcSqrt_mul_self {ι : Type*} [Fintype ι]
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) : CFC.sqrt P * CFC.sqrt P = P :=
  CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg

private lemma cfcSqrt_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P.PosDef) : CFC.sqrt P * (CFC.sqrt P)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (hP.isStrictlyPositive.isUnit_cfcSqrt P))

private lemma inv_cfcSqrt_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P.PosDef) : (CFC.sqrt P)⁻¹ * CFC.sqrt P = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (hP.isStrictlyPositive.isUnit_cfcSqrt P))

private lemma cfcSqrt_inv_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P.PosDef) : (CFC.sqrt P)⁻¹ * (CFC.sqrt P)⁻¹ = P⁻¹ := by
  rw [← Matrix.mul_inv_rev, cfcSqrt_mul_self hP]

private lemma smul_inv_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : IsUnit P) {r : ℝ} (hr : r ≠ 0) : (r • P)⁻¹ = r⁻¹ • P⁻¹ :=
  Matrix.inv_eq_right_inv <| by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hr,
      Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP), one_smul]

/-- Scaling relation $\mathbf{B}_{\tau, \eta} = \frac{2 \eta \sqrt{3}}{3} \mathbf{B}_\tau$. -/
theorem tauSpatialMatrixEta_eq_smul {d : ℕ} (η : ℝ) (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    tauSpatialMatrixEta η c a_lo a_hi β w m =
      (2 * η * Real.sqrt 3 / 3) • tauSpatialMatrix c a_lo a_hi β w m := by
  rw [tauSpatialMatrix_def, tauSpatialMatrixEta_def, tauSpatialMatrixEta_def, smul_smul]
  congr 1
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  calc η = η * (Real.sqrt 3 * Real.sqrt 3) / 3 := by rw [hsq3]; ring
    _ = 2 * η * Real.sqrt 3 / 3 * (Real.sqrt 3 / 2) := by ring

/-- Specialization $\mathbf{B}_{\tau, \sqrt{3}/2} = \mathbf{B}_\tau$. -/
@[simp, grind =]
theorem tauSpatialMatrixEta_sqrt_three_div_two {d : ℕ} (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    tauSpatialMatrixEta (Real.sqrt 3 / 2) c a_lo a_hi β w m =
      tauSpatialMatrix c a_lo a_hi β w m :=
  (tauSpatialMatrix_def c a_lo a_hi β w m).symm

/-- Specialization $\mathbf{P}_{\sqrt{3}/2} = \mathbf{P}$. -/
@[simp, grind =]
theorem tauPreconditionerEta_sqrt_three_div_two {d : ℕ} (α T : ℝ) (N : ℕ)
    (c a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    tauPreconditionerEta (Real.sqrt 3 / 2) α T N c a_lo a_hi β w m =
      tauPreconditioner α T N c a_lo a_hi β w m :=
  (tauPreconditioner_def α T N c a_lo a_hi β w m).symm

/-- Specialization $\mathbf{P}_{l, \sqrt{3}/2} = \mathbf{P}_l$. -/
@[simp, grind =]
theorem leftPreconditionerEta_sqrt_three_div_two {d : ℕ} (α T : ℝ) (N : ℕ)
    (c a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    leftPreconditionerEta (Real.sqrt 3 / 2) α T N c a_lo a_hi β w m =
      leftPreconditioner α T N c a_lo a_hi β w m :=
  (leftPreconditioner_def α T N c a_lo a_hi β w m).symm

/-- Specialization $\mathbf{P}_{r, \sqrt{3}/2} = \mathbf{P}_r$. -/
@[simp, grind =]
theorem rightPreconditionerEta_sqrt_three_div_two {d : ℕ} (N : ℕ)
    (c a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    rightPreconditionerEta (Real.sqrt 3 / 2) N c a_lo a_hi β w m =
      rightPreconditioner N c a_lo a_hi β w m :=
  (rightPreconditioner_def N c a_lo a_hi β w m).symm

/-- Specialization $\mathbf{P}_{l, \sqrt{3}/2}^{-1} \mathbf{A} \mathbf{P}_{r, \sqrt{3}/2}^{-1} =
\mathbf{P}_l^{-1} \mathbf{A} \mathbf{P}_r^{-1}$. -/
@[simp, grind =]
theorem twoSidedMatrixEta_sqrt_three_div_two {d : ℕ} (α T : ℝ) (N : ℕ)
    (c a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    twoSidedMatrixEta (Real.sqrt 3 / 2) α T N c a_lo a_hi β w m =
      twoSidedMatrix α T N c a_lo a_hi β w m :=
  (twoSidedMatrix_def α T N c a_lo a_hi β w m).symm

/-- Repaired condition-number upper-bound function
$\nu_{\mathrm{corr}}(\eta) = \sqrt{\frac{3 \max\{3/(2\eta), 2\eta, 1\}}{\min\{1/(2\eta), 2\eta/3,
1\}}}$, retaining the upper bound $3/(2\eta)$ from the spatial Rayleigh quotient enclosure. -/
noncomputable def correctedCondBoundNu (η : ℝ) : ℝ :=
  Real.sqrt ((3 * max (max (3 / (2 * η)) (2 * η)) 1) / (min (min (1 / (2 * η)) (2 * η / 3)) 1))

theorem correctedCondBoundNu_def (η : ℝ) :
    correctedCondBoundNu η =
      Real.sqrt ((3 * max (max (3 / (2 * η)) (2 * η)) 1) /
        (min (min (1 / (2 * η)) (2 * η / 3)) 1)) := by rfl

/-- For all $\eta \ge \sqrt{3}/2$, $3/(2\eta) \le 2\eta$ and therefore `correctedCondBoundNu η`
coincides with `condBoundNu η`. -/
theorem correctedCondBoundNu_eq_condBoundNu_of_ge {η : ℝ} (hη : Real.sqrt 3 / 2 ≤ η) :
    correctedCondBoundNu η = condBoundNu η := by
  have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hprod : 0 ≤ (η - Real.sqrt 3 / 2) * (η + Real.sqrt 3 / 2) :=
    mul_nonneg (sub_nonneg.mpr hη) (by positivity)
  have h4 : 3 ≤ 4 * η ^ 2 := by linarith
  have h3_le : 3 / (2 * η) ≤ 2 * η := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h1_le : 1 / (2 * η) ≤ 2 * η := (div_le_iff₀ (by positivity)).mpr (by linarith)
  rw [correctedCondBoundNu_def, condBoundNu_def, max_eq_right h3_le, max_eq_right h1_le]

private lemma kronecker_transpose_eq {ι κ : Type*} (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl

private lemma kronecker_one_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ)
    {S : Matrix ι ι ℝ} (hS : IsUnit S) :
    (S ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ = S⁻¹ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) :=
  Matrix.inv_eq_right_inv <| by
    rw [← Matrix.mul_kronecker_mul,
      Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS), Matrix.mul_one,
      Matrix.one_kronecker_one]

private lemma sqrt_kronecker_pencil_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {P : Matrix ι ι ℝ} (hP : P.PosDef) (T_mat : Matrix (Fin N) (Fin N) ℝ) :
    (CFC.sqrt P ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) + (CFC.sqrt P)⁻¹ ⊗ₖ T_mat) *
      (CFC.sqrt P ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) + (CFC.sqrt P)⁻¹ ⊗ₖ T_mat)ᵀ =
      P ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) +
        (1 : Matrix ι ι ℝ) ⊗ₖ (T_mat + T_matᵀ) + P⁻¹ ⊗ₖ (T_mat * T_matᵀ) := by
  rw [Matrix.transpose_add, kronecker_transpose_eq, kronecker_transpose_eq,
    Matrix.transpose_one, cfcSqrt_transpose P, cfcSqrt_inv_transpose P]
  simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, cfcSqrt_mul_self hP,
    cfcSqrt_mul_inv hP, inv_cfcSqrt_mul hP, cfcSqrt_inv_mul_self hP, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.kronecker_add]; abel

private lemma isUnit_of_mul_transpose_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (h : (M * Mᵀ).PosDef) : IsUnit M := by
  have hdet : IsUnit (M * Mᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit
  rw [Matrix.det_mul] at hdet
  exact (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_of_mul_isUnit_left hdet)

private lemma isUnit_leftPreconditionerEta_local {d : ℕ} [NeZero d] {η α T : ℝ} {N : ℕ}
    (hη : 0 < η) (hα : α ∈ Set.Ioo 0 1) (hT : 0 < T) (hN : 0 < N)
    (c a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ)
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i) (m : Fin d → ℕ) :
    IsUnit (leftPreconditionerEta η α T N c a_lo a_hi β w m) := by
  have hB_eta := posDef_tauSpatialMatrixEta_local hη c a_lo a_hi β w hw hc ha m
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  refine isUnit_of_mul_transpose_posDef ?_
  rw [leftPreconditionerEta_def, add_comm, sqrt_kronecker_pencil_mul_transpose hB_eta]
  exact ((hB_eta.kronecker Matrix.PosDef.one).add
    (Matrix.PosDef.one.kronecker (temporalToeplitz_posDef_add_transpose hα hT hN).2)).add
    (hB_eta.inv.kronecker (posDef_temporalToeplitz_mul_transpose hα hT hN))

private lemma isUnit_kronecker_one {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ)
    {S : Matrix ι ι ℝ} (hS : IsUnit S) :
    IsUnit (S ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) := by
  have hm : (S ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *
      (S⁻¹ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul,
      Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS), Matrix.mul_one,
      Matrix.one_kronecker_one]
  have hdet : IsUnit ((S ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *
      (S⁻¹ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))).det := by rw [hm, Matrix.det_one]; exact isUnit_one
  rw [Matrix.det_mul] at hdet
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hdet)

private lemma isUnit_twoSidedMatrixEta_local {d : ℕ} [NeZero d] {η α T : ℝ} {N : ℕ}
    (hη : 0 < η) (hα : α ∈ Set.Ioo 0 1) (hT : 0 < T) (hN : 0 < N)
    (c a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ)
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i) (m : Fin d → ℕ) :
    IsUnit (twoSidedMatrixEta η α T N c a_lo a_hi β w m) := by
  have hB := posDef_spatialMatrix_local c a_lo a_hi β w hw hc ha m
  have hB_eta := posDef_tauSpatialMatrixEta_local hη c a_lo a_hi β w hw hc ha m
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let hatA := CFC.sqrt (spatialMatrix c a_lo a_hi β w m) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) +
    (CFC.sqrt (spatialMatrix c a_lo a_hi β w m))⁻¹ ⊗ₖ temporalToeplitz α T N
  have hhatA_unit : IsUnit hatA := isUnit_of_mul_transpose_posDef <| by
    rw [sqrt_kronecker_pencil_mul_transpose hB]
    exact ((hB.kronecker Matrix.PosDef.one).add
      (Matrix.PosDef.one.kronecker (temporalToeplitz_posDef_add_transpose hα hT hN).2)).add
      (hB.inv.kronecker (posDef_temporalToeplitz_mul_transpose hα hT hN))
  have hA_eq : allAtOnceMatrix α T N c a_lo a_hi β w m =
      hatA * (CFC.sqrt (spatialMatrix c a_lo a_hi β w m) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) := by
    rw [allAtOnceMatrix_def, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, cfcSqrt_mul_self hB, inv_cfcSqrt_mul hB, Matrix.mul_one,
      Matrix.mul_one]
  have hSB_unit := isUnit_kronecker_one N (hB.isStrictlyPositive.isUnit_cfcSqrt _)
  have hPr_unit : IsUnit (rightPreconditionerEta η N c a_lo a_hi β w m) := by
    rw [rightPreconditionerEta_def]
    exact isUnit_kronecker_one N (hB_eta.isStrictlyPositive.isUnit_cfcSqrt _)
  rw [twoSidedMatrixEta_def, hA_eq]
  exact (((Matrix.isUnit_nonsing_inv_iff.mpr
    (isUnit_leftPreconditionerEta_local hη hα hT hN c a_lo a_hi β w hw hc ha m)).mul
      (hhatA_unit.mul hSB_unit)).mul (Matrix.isUnit_nonsing_inv_iff.mpr hPr_unit))

private lemma dotProduct_le_of_loewner {κ : Type*} [Fintype κ] {A B : Matrix κ κ ℝ}
    (h : A ≤ B) (y : κ → ℝ) : y ⬝ᵥ A *ᵥ y ≤ y ⬝ᵥ B *ᵥ y := by
  have hq := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg y
  rwa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hq

private lemma isHermitian_real_smul_one_local {κ : Type*} [DecidableEq κ] (r : ℝ) :
    (r • (1 : Matrix κ κ ℝ)).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  exact Matrix.IsSymm.ext fun i j ↦ by by_cases hij : i = j <;> simp [hij, eq_comm]

/-- Loewner sandwich for $(\mathbf{P}_{l, \eta}^{-1} \mathbf{A} \mathbf{P}_{r, \eta}^{-1})
(\mathbf{P}_{l, \eta}^{-1} \mathbf{A} \mathbf{P}_{r, \eta}^{-1})^{\mathrm{T}}$ valid for all
$\eta > 0$. -/
theorem twoSidedMatrixEta_mul_transpose_sandwich {d : ℕ} [NeZero d] {η α T : ℝ} {N : ℕ}
    (hη : 0 < η) (hα : α ∈ Set.Ioo 0 1) (hT : 0 < T) (hN : 0 < N)
    {c a_lo a_hi β : Fin d → ℝ} {w : Fin d → ℕ → ℝ}
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i) (m : Fin d → ℕ) :
    ((1 / (2 * η)) * min (min (1 / (2 * η)) (2 * η / 3)) 1) •
        (1 : Matrix (GridIndex m × Fin N) (GridIndex m × Fin N) ℝ) ≤
      twoSidedMatrixEta η α T N c a_lo a_hi β w m *
        (twoSidedMatrixEta η α T N c a_lo a_hi β w m)ᵀ ∧
    twoSidedMatrixEta η α T N c a_lo a_hi β w m *
        (twoSidedMatrixEta η α T N c a_lo a_hi β w m)ᵀ ≤
      ((3 / (2 * η)) * max (max (3 / (2 * η)) (2 * η)) 1) •
        (1 : Matrix (GridIndex m × Fin N) (GridIndex m × Fin N) ℝ) := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  let B := spatialMatrix c a_lo a_hi β w m
  let Btau := tauSpatialMatrix c a_lo a_hi β w m
  let Beta := tauSpatialMatrixEta η c a_lo a_hi β w m
  let Tmat := temporalToeplitz α T N
  let Pl := leftPreconditionerEta η α T N c a_lo a_hi β w m
  let Pr := rightPreconditionerEta η N c a_lo a_hi β w m
  let M := twoSidedMatrixEta η α T N c a_lo a_hi β w m
  let hatA := CFC.sqrt B ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) + (CFC.sqrt B)⁻¹ ⊗ₖ Tmat
  have hB := posDef_spatialMatrix_local c a_lo a_hi β w hw hc ha m
  have hBtau := posDef_tauSpatialMatrix_local c a_lo a_hi β w hw hc ha m
  have hBeta := posDef_tauSpatialMatrixEta_local hη c a_lo a_hi β w hw hc ha m
  have hT_sym := (temporalToeplitz_posDef_add_transpose hα hT hN).2
  have hTT := posDef_temporalToeplitz_mul_transpose hα hT hN
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hA_eq : allAtOnceMatrix α T N c a_lo a_hi β w m =
      hatA * (CFC.sqrt B ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) := by
    rw [allAtOnceMatrix_def, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, cfcSqrt_mul_self hB, inv_cfcSqrt_mul hB, Matrix.mul_one,
      Matrix.mul_one]
  have hMMT : M * Mᵀ = Pl⁻¹ * hatA *
      ((CFC.sqrt B * Beta⁻¹ * CFC.sqrt B) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *
      hatAᵀ * (Pl⁻¹)ᵀ := by
    have hPr_inv : Pr⁻¹ = (CFC.sqrt Beta)⁻¹ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) := by
      rw [show Pr = _ from rightPreconditionerEta_def η N c a_lo a_hi β w m]
      exact kronecker_one_inv N (hBeta.isStrictlyPositive.isUnit_cfcSqrt Beta)
    have hM_eq : M = (Pl⁻¹ * hatA) *
        ((CFC.sqrt B * (CFC.sqrt Beta)⁻¹) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) := by
      rw [show M = Pl⁻¹ * allAtOnceMatrix α T N c a_lo a_hi β w m * Pr⁻¹ from
        twoSidedMatrixEta_def η α T N c a_lo a_hi β w m, hA_eq, hPr_inv]
      simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hmid_tr : (((CFC.sqrt B * (CFC.sqrt Beta)⁻¹) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *
        ((CFC.sqrt B * (CFC.sqrt Beta)⁻¹) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))ᵀ) =
        (CFC.sqrt B * Beta⁻¹ * CFC.sqrt B) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) := by
      rw [kronecker_transpose_eq, Matrix.transpose_one, Matrix.transpose_mul,
        cfcSqrt_transpose B, cfcSqrt_inv_transpose Beta, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one]
      congr 1
      calc CFC.sqrt B * (CFC.sqrt Beta)⁻¹ * ((CFC.sqrt Beta)⁻¹ * CFC.sqrt B)
          = CFC.sqrt B * ((CFC.sqrt Beta)⁻¹ * (CFC.sqrt Beta)⁻¹) * CFC.sqrt B := by
              simp only [Matrix.mul_assoc]
        _ = CFC.sqrt B * Beta⁻¹ * CFC.sqrt B := by rw [cfcSqrt_inv_mul_self hBeta]
    rw [hM_eq, Matrix.transpose_mul, Matrix.transpose_mul]
    calc (Pl⁻¹ * hatA) * ((CFC.sqrt B * (CFC.sqrt Beta)⁻¹) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *
          (((CFC.sqrt B * (CFC.sqrt Beta)⁻¹) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))ᵀ *
            (hatAᵀ * (Pl⁻¹)ᵀ))
        = (Pl⁻¹ * hatA) *
            (((CFC.sqrt B * (CFC.sqrt Beta)⁻¹) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *
              ((CFC.sqrt B * (CFC.sqrt Beta)⁻¹) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))ᵀ) *
            (hatAᵀ * (Pl⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = Pl⁻¹ * hatA *
            ((CFC.sqrt B * Beta⁻¹ * CFC.sqrt B) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *
            hatAᵀ * (Pl⁻¹)ᵀ := by rw [hmid_tr]; simp only [Matrix.mul_assoc]
  obtain ⟨hS_lo, hS_hi⟩ :=
    sqrt_spatialMatrix_mul_tauSpatialMatrix_inv_sandwich hw hc ha m
  have hBeta_inv : Beta⁻¹ = (Real.sqrt 3 / (2 * η)) • Btau⁻¹ := by
    rw [show Beta = (2 * η * Real.sqrt 3 / 3) • Btau from
      tauSpatialMatrixEta_eq_smul η c a_lo a_hi β w m,
      smul_inv_of_isUnit hBtau.isUnit (by positivity)]
    congr 1; field_simp; linarith [hsq3]
  let Q := Pl⁻¹ * hatA * hatAᵀ * (Pl⁻¹)ᵀ
  have hpart1_lo : (1 / (2 * η)) • Q ≤ M * Mᵀ := by
    have h1 := loewner_smul_mono (r := Real.sqrt 3 / (2 * η)) (by positivity) hS_lo
    rw [smul_smul, show (Real.sqrt 3 / (2 * η)) * (Real.sqrt 3 / 3) = 1 / (2 * η) by
      rw [div_mul_div_comm, hsq3]; ring] at h1
    have h2 : (1 / (2 * η)) • (1 : Matrix (GridIndex m × Fin N) (GridIndex m × Fin N) ℝ) ≤
        (CFC.sqrt B * Beta⁻¹ * CFC.sqrt B) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) := by
      simpa only [Matrix.smul_kronecker, Matrix.one_kronecker_one, hBeta_inv, Matrix.mul_smul,
        Matrix.smul_mul] using Matrix.PosSemidef.kronecker_mono_left Matrix.PosSemidef.one h1
    have h3 := mul_le_mul_transpose_same h2 (Pl⁻¹ * hatA)
    rw [Matrix.transpose_mul] at h3
    simpa only [Q, hMMT, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_assoc] using h3
  have hpart1_hi : M * Mᵀ ≤ (3 / (2 * η)) • Q := by
    have h1 := loewner_smul_mono (r := Real.sqrt 3 / (2 * η)) (by positivity) hS_hi
    rw [smul_smul, show (Real.sqrt 3 / (2 * η)) * Real.sqrt 3 = 3 / (2 * η) by
      rw [div_mul_eq_mul_div, hsq3]] at h1
    have h2 : (CFC.sqrt B * Beta⁻¹ * CFC.sqrt B) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) ≤
        (3 / (2 * η)) • (1 : Matrix (GridIndex m × Fin N) (GridIndex m × Fin N) ℝ) := by
      simpa only [Matrix.smul_kronecker, Matrix.one_kronecker_one, hBeta_inv, Matrix.mul_smul,
        Matrix.smul_mul] using Matrix.PosSemidef.kronecker_mono_left Matrix.PosSemidef.one h1
    have h3 := mul_le_mul_transpose_same h2 (Pl⁻¹ * hatA)
    rw [Matrix.transpose_mul] at h3
    simpa only [Q, hMMT, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_assoc] using h3
  let c_lo := min (min (1 / (2 * η)) (2 * η / 3)) 1
  let c_hi := max (max (3 / (2 * η)) (2 * η)) 1
  have hQ_symm : Q.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  obtain ⟨_, hB_lo0, hB_hi0, _, _⟩ :=
    spatialMatrix_loewner_sandwich_tauSpatialMatrix hw hc ha m
  have hBeta_lo : (1 / (2 * η)) • Beta ≤ B := by
    rwa [show Beta = (2 * η * Real.sqrt 3 / 3) • Btau from
      tauSpatialMatrixEta_eq_smul η c a_lo a_hi β w m, smul_smul,
      show (1 / (2 * η)) * (2 * η * Real.sqrt 3 / 3) = Real.sqrt 3 / 3 by field_simp]
  have hBeta_hi : B ≤ (3 / (2 * η)) • Beta := by
    rwa [show Beta = (2 * η * Real.sqrt 3 / 3) • Btau from
      tauSpatialMatrixEta_eq_smul η c a_lo a_hi β w m, smul_smul,
      show (3 / (2 * η)) * (2 * η * Real.sqrt 3 / 3) = Real.sqrt 3 by field_simp]
  have hBinv_lo : (2 * η / 3) • Beta⁻¹ ≤ B⁻¹ := by
    have h1 := (posDef_inv_loewner_antitone hB hBeta_hi).2
    rwa [smul_inv_of_isUnit hBeta.isUnit (by positivity), inv_div] at h1
  have hBinv_hi : B⁻¹ ≤ (2 * η) • Beta⁻¹ := by
    have h1 := (posDef_inv_loewner_antitone (hBeta.smul (by positivity)) hBeta_lo).2
    rwa [smul_inv_of_isUnit hBeta.isUnit (by positivity), one_div, inv_inv] at h1
  have hPl_det : IsUnit Pl.det := (Matrix.isUnit_iff_isUnit_det Pl).mp
    (isUnit_leftPreconditionerEta_local hη hα hT hN c a_lo a_hi β w hw hc ha m)
  have hray : ∀ z : GridIndex m × Fin N → ℝ,
      c_lo * (z ⬝ᵥ z) ≤ z ⬝ᵥ Q *ᵥ z ∧ z ⬝ᵥ Q *ᵥ z ≤ c_hi * (z ⬝ᵥ z) := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp
    · let y := (Pl⁻¹)ᵀ *ᵥ z
      have hz_eq : z = Plᵀ *ᵥ y := by
        simp only [y, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
          Matrix.nonsing_inv_mul Pl hPl_det, Matrix.transpose_one, Matrix.one_mulVec]
      have hy_ne : y ≠ 0 := fun h0 ↦ hz (by rw [hz_eq, h0, Matrix.mulVec_zero])
      have hzz : z ⬝ᵥ z = y ⬝ᵥ (Pl * Plᵀ) *ᵥ y :=
        calc z ⬝ᵥ z = (y ᵥ* Pl) ⬝ᵥ (Plᵀ *ᵥ y) := by rw [hz_eq]; rw [Matrix.mulVec_transpose]
          _ = y ⬝ᵥ (Pl *ᵥ (Plᵀ *ᵥ y)) := (Matrix.dotProduct_mulVec y Pl (Plᵀ *ᵥ y)).symm
          _ = y ⬝ᵥ (Pl * Plᵀ) *ᵥ y := by rw [Matrix.mulVec_mulVec]
      have hzQz : z ⬝ᵥ Q *ᵥ z = y ⬝ᵥ (hatA * hatAᵀ) *ᵥ y := by
        have h1 : Q *ᵥ z = Pl⁻¹ *ᵥ ((hatA * hatAᵀ) *ᵥ y) := by
          simp only [Q, y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        calc z ⬝ᵥ Q *ᵥ z = (y ᵥ* Pl) ⬝ᵥ (Pl⁻¹ *ᵥ ((hatA * hatAᵀ) *ᵥ y)) := by
              rw [h1, hz_eq, Matrix.mulVec_transpose]
          _ = y ⬝ᵥ (Pl *ᵥ (Pl⁻¹ *ᵥ ((hatA * hatAᵀ) *ᵥ y))) :=
              (Matrix.dotProduct_mulVec _ _ _).symm
          _ = y ⬝ᵥ (hatA * hatAᵀ) *ᵥ y := by
              rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Pl hPl_det, Matrix.one_mulVec]
      have hPl_exp : Pl * Plᵀ = Beta ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) +
          (1 : Matrix (GridIndex m) (GridIndex m) ℝ) ⊗ₖ (Tmat + Tmatᵀ) +
          Beta⁻¹ ⊗ₖ (Tmat * Tmatᵀ) := by
        rw [show Pl = CFC.sqrt Beta ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) +
          (CFC.sqrt Beta)⁻¹ ⊗ₖ Tmat by
            rw [show Pl = _ from leftPreconditionerEta_def η α T N c a_lo a_hi β w m, add_comm]]
        exact sqrt_kronecker_pencil_mul_transpose hBeta Tmat
      let ξ₁ := y ⬝ᵥ (B ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ y
      let ξ₂ := y ⬝ᵥ ((1 : Matrix (GridIndex m) (GridIndex m) ℝ) ⊗ₖ (Tmat + Tmatᵀ)) *ᵥ y
      let ξ₃ := y ⬝ᵥ (B⁻¹ ⊗ₖ (Tmat * Tmatᵀ)) *ᵥ y
      let ζ₁ := y ⬝ᵥ (Beta ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ y
      let ζ₃ := y ⬝ᵥ (Beta⁻¹ ⊗ₖ (Tmat * Tmatᵀ)) *ᵥ y
      have hξ₁ : 0 < ξ₁ := by
        simpa only [star_trivial] using (hB.kronecker Matrix.PosDef.one).dotProduct_mulVec_pos hy_ne
      have hζ₁ : 0 < ζ₁ := by
        simpa only [star_trivial] using
          (hBeta.kronecker Matrix.PosDef.one).dotProduct_mulVec_pos hy_ne
      have hξ₂ : 0 < ξ₂ := by
        simpa only [star_trivial] using
          (Matrix.PosDef.one.kronecker hT_sym).dotProduct_mulVec_pos hy_ne
      have hξ₃ : 0 < ξ₃ := by
        simpa only [star_trivial] using (hB.inv.kronecker hTT).dotProduct_mulVec_pos hy_ne
      have hζ₃ : 0 < ζ₃ := by
        simpa only [star_trivial] using (hBeta.inv.kronecker hTT).dotProduct_mulVec_pos hy_ne
      obtain ⟨hw_lo, hw_hi⟩ := weighted_sum_three_ratio_sandwich hξ₁ hξ₂ hξ₃ hζ₁ hξ₂ hζ₃
      have hr1_lo : 1 / (2 * η) ≤ ξ₁ / ζ₁ := (le_div_iff₀ hζ₁).mpr <| by
        simpa only [Matrix.smul_kronecker, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
          dotProduct_le_of_loewner
            (Matrix.PosSemidef.kronecker_mono_left Matrix.PosSemidef.one hBeta_lo) y
      have hr1_hi : ξ₁ / ζ₁ ≤ 3 / (2 * η) := (div_le_iff₀ hζ₁).mpr <| by
        simpa only [Matrix.smul_kronecker, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
          dotProduct_le_of_loewner
            (Matrix.PosSemidef.kronecker_mono_left Matrix.PosSemidef.one hBeta_hi) y
      have hr3_lo : 2 * η / 3 ≤ ξ₃ / ζ₃ := (le_div_iff₀ hζ₃).mpr <| by
        simpa only [Matrix.smul_kronecker, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
          dotProduct_le_of_loewner (Matrix.PosSemidef.kronecker_mono_left hTT.posSemidef hBinv_lo) y
      have hr3_hi : ξ₃ / ζ₃ ≤ 2 * η := (div_le_iff₀ hζ₃).mpr <| by
        simpa only [Matrix.smul_kronecker, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
          dotProduct_le_of_loewner (Matrix.PosSemidef.kronecker_mono_left hTT.posSemidef hBinv_hi) y
      have hmin_ge : c_lo ≤ min (min (ξ₁ / ζ₁) (ξ₂ / ξ₂)) (ξ₃ / ζ₃) := by
        rw [div_self hξ₂.ne']
        exact le_min (le_min (((min_le_left _ _).trans (min_le_left _ _)).trans hr1_lo)
          (min_le_right _ _)) (((min_le_left _ _).trans (min_le_right _ _)).trans hr3_lo)
      have hmax_le : max (max (ξ₁ / ζ₁) (ξ₂ / ξ₂)) (ξ₃ / ζ₃) ≤ c_hi := by
        rw [div_self hξ₂.ne']
        exact max_le (max_le (hr1_hi.trans ((le_max_left _ _).trans (le_max_left _ _)))
          (le_max_right _ _)) (hr3_hi.trans ((le_max_right _ _).trans (le_max_left _ _)))
      have hden_pos : 0 < ζ₁ + ξ₂ + ζ₃ := by linarith
      rw [inv_mul_eq_div] at hw_lo hw_hi
      have hlo_y := (le_div_iff₀ hden_pos).mp (hmin_ge.trans hw_lo)
      have hhi_y := (div_le_iff₀ hden_pos).mp (hw_hi.trans hmax_le)
      rw [hzz, hzQz, sqrt_kronecker_pencil_mul_transpose hB Tmat, hPl_exp]
      simp only [Matrix.add_mulVec, dotProduct_add]
      exact ⟨hlo_y, hhi_y⟩
  have hQ_lo : c_lo • (1 : Matrix (GridIndex m × Fin N) (GridIndex m × Fin N) ℝ) ≤ Q := by
    rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hQ_symm.sub (isHermitian_real_smul_one_local c_lo)) fun z ↦ ?_
    simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg] using (hray z).1
  have hQ_hi : Q ≤ c_hi • (1 : Matrix (GridIndex m × Fin N) (GridIndex m × Fin N) ℝ) := by
    rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((isHermitian_real_smul_one_local c_hi).sub hQ_symm) fun z ↦ ?_
    simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg] using (hray z).2
  exact ⟨by rw [← smul_smul]; exact (loewner_smul_mono (by positivity) hQ_lo).trans hpart1_lo,
    by rw [← smul_smul]; exact hpart1_hi.trans (loewner_smul_mono (by positivity) hQ_hi)⟩

/-- Uniform spectral condition-number bound $\kappa_2(\mathbf{P}_{l, \eta}^{-1} \mathbf{A}
\mathbf{P}_{r, \eta}^{-1}) \le \nu_{\mathrm{corr}}(\eta)$ valid for all $\eta > 0$. -/
theorem l2CondNumber_twoSidedMatrixEta_le_correctedCondBoundNu {d : ℕ} [NeZero d]
    {η α T : ℝ} {N : ℕ} (hη : 0 < η) (hα : α ∈ Set.Ioo 0 1) (hT : 0 < T) (hN : 0 < N)
    {c a_lo a_hi β : Fin d → ℝ} {w : Fin d → ℕ → ℝ}
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i) (m : Fin d → ℕ) :
    (twoSidedMatrixEta η α T N c a_lo a_hi β w m).l2CondNumber ≤ correctedCondBoundNu η := by
  obtain ⟨hlo, hhi⟩ :=
    twoSidedMatrixEta_mul_transpose_sandwich hη hα hT hN hw hc ha m
  have hmin_pos : 0 < min (min (1 / (2 * η)) (2 * η / 3)) 1 :=
    lt_min (lt_min (by positivity) (by positivity)) zero_lt_one
  have hcond := Matrix.PosDef.l2CondNumber_le_of_mul_transpose_sandwich
    (isUnit_twoSidedMatrixEta_local hη hα hT hN c a_lo a_hi β w hw hc ha m)
    (by positivity) hlo hhi
  rw [correctedCondBoundNu_def]
  convert hcond using 2; field_simp

/-- Boundedness above of $\kappa_2(\mathbf{P}_{l, \eta}^{-1} \mathbf{A} \mathbf{P}_{r, \eta}^{-1})$
over all positive space-time mesh sizes $(N, m) \in \mathbb{N}^+ \times (\mathrm{Fin}\, d \to
\mathbb{N}^+)$. -/
theorem bddAbove_l2CondNumber_twoSidedMatrixEta_corrected {d : ℕ} [NeZero d]
    {η α T : ℝ} (hη : 0 < η) (hα : α ∈ Set.Ioo 0 1) (hT : 0 < T)
    {c a_lo a_hi β : Fin d → ℝ} {w : Fin d → ℕ → ℝ}
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i) :
    BddAbove (Set.range fun p : ℕ+ × (Fin d → ℕ+) ↦
      (twoSidedMatrixEta η α T (p.1 : ℕ) c a_lo a_hi β w
        (fun i ↦ (p.2 i : ℕ))).l2CondNumber) :=
  ⟨correctedCondBoundNu η, by
    rintro _ ⟨p, rfl⟩
    exact l2CondNumber_twoSidedMatrixEta_le_correctedCondBoundNu
      hη hα hT p.1.pos hw hc ha _⟩

/-- Uniform supremum condition-number bound $\sup_{N, J} \kappa_2(\mathbf{P}_{l, \eta}^{-1}
\mathbf{A} \mathbf{P}_{r, \eta}^{-1}) \le \nu_{\mathrm{corr}}(\eta)$ for all $\eta > 0$. -/
theorem sSup_l2CondNumber_twoSidedMatrixEta_le_correctedCondBoundNu {d : ℕ} [NeZero d]
    {η α T : ℝ} (hη : 0 < η) (hα : α ∈ Set.Ioo 0 1) (hT : 0 < T)
    {c a_lo a_hi β : Fin d → ℝ} {w : Fin d → ℕ → ℝ}
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i) :
    (⨆ p : ℕ+ × (Fin d → ℕ+),
      (twoSidedMatrixEta η α T (p.1 : ℕ) c a_lo a_hi β w
        (fun i ↦ (p.2 i : ℕ))).l2CondNumber) ≤ correctedCondBoundNu η :=
  ciSup_le fun p ↦
    l2CondNumber_twoSidedMatrixEta_le_correctedCondBoundNu
      hη hα hT p.1.pos hw hc ha _

/-- For all $\eta \ge \sqrt{3}/2$, $\kappa_2(\mathbf{P}_{l, \eta}^{-1} \mathbf{A}
\mathbf{P}_{r, \eta}^{-1}) \le \nu(\eta)$ holds with `condBoundNu η`. -/
theorem l2CondNumber_twoSidedMatrixEta_le_condBoundNu_of_ge {d : ℕ} [NeZero d]
    {η α T : ℝ} {N : ℕ} (hη : Real.sqrt 3 / 2 ≤ η) (hα : α ∈ Set.Ioo 0 1) (hT : 0 < T)
    (hN : 0 < N) {c a_lo a_hi β : Fin d → ℝ} {w : Fin d → ℕ → ℝ}
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i) (m : Fin d → ℕ) :
    (twoSidedMatrixEta η α T N c a_lo a_hi β w m).l2CondNumber ≤ condBoundNu η := by
  rw [← correctedCondBoundNu_eq_condBoundNu_of_ge hη]
  exact l2CondNumber_twoSidedMatrixEta_le_correctedCondBoundNu
    (lt_of_lt_of_le (by positivity) hη) hα hT hN hw hc ha m

/-- Uniform supremum condition-number bound $\sup_{N, J} \kappa_2(\mathbf{P}_{l, \eta}^{-1}
\mathbf{A} \mathbf{P}_{r, \eta}^{-1}) \le \nu(\eta)$ for all $\eta \ge \sqrt{3}/2$. -/
theorem sSup_l2CondNumber_twoSidedMatrixEta_le_condBoundNu_of_ge {d : ℕ} [NeZero d]
    {η α T : ℝ} (hη : Real.sqrt 3 / 2 ≤ η) (hα : α ∈ Set.Ioo 0 1) (hT : 0 < T)
    {c a_lo a_hi β : Fin d → ℝ} {w : Fin d → ℕ → ℝ}
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i) :
    (⨆ p : ℕ+ × (Fin d → ℕ+),
      (twoSidedMatrixEta η α T (p.1 : ℕ) c a_lo a_hi β w
        (fun i ↦ (p.2 i : ℕ))).l2CondNumber) ≤ condBoundNu η :=
  ciSup_le fun p ↦ l2CondNumber_twoSidedMatrixEta_le_condBoundNu_of_ge
    hη hα hT p.1.pos hw hc ha _

private lemma sqrt_nine_eq_three : Real.sqrt 9 = 3 := by
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Evaluation $\nu(\sqrt{3}/2) = 3$ at the optimal scaling parameter $\eta = \sqrt{3}/2$. -/
theorem condBoundNu_sqrt_three_div_two : condBoundNu (Real.sqrt 3 / 2) = 3 := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hgt1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt3 : Real.sqrt 3 < 3 := by
    rw [← sqrt_nine_eq_three]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrec : 1 / (2 * (Real.sqrt 3 / 2)) = Real.sqrt 3 / 3 := by
    rw [eq_div_iff (by norm_num : (3 : ℝ) ≠ 0)]; field_simp; linarith
  have htwo : 2 * (Real.sqrt 3 / 2) = Real.sqrt 3 := by ring
  rw [condBoundNu_def, hrec, htwo,
    max_eq_right (a := Real.sqrt 3 / 3) (b := Real.sqrt 3) (by linarith),
    max_eq_left hgt1.le, min_self, min_eq_left (by linarith),
    show (3 * Real.sqrt 3) / (Real.sqrt 3 / 3) = (9 : ℝ) by field_simp; norm_num,
    sqrt_nine_eq_three]

/-- Global lower bound $3 \le \nu(\eta)$ for every $\eta > 0$. -/
theorem three_le_condBoundNu {η : ℝ} (hη : 0 < η) : 3 ≤ condBoundNu η := by
  let N_eta := max (max (1 / (2 * η)) (2 * η)) 1
  let D_eta := min (min (1 / (2 * η)) (2 * η / 3)) 1
  have hD_pos : 0 < D_eta := lt_min (lt_min (by positivity) (by positivity)) zero_lt_one
  have hD_le : D_eta ≤ 2 * η / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have hN_ge : 2 * η ≤ N_eta := (le_max_right _ _).trans (le_max_left _ _)
  rw [← sqrt_nine_eq_three, condBoundNu_def]
  exact Real.sqrt_le_sqrt ((le_div_iff₀ hD_pos).mpr (by linarith))

/-- $3$ is the least value of `condBoundNu` over $(0, +\infty)$, attained at $\eta = \sqrt{3}/2$. -/
theorem isLeast_condBoundNu : IsLeast (condBoundNu '' Set.Ioi 0) 3 :=
  ⟨⟨Real.sqrt 3 / 2, show (0 : ℝ) < Real.sqrt 3 / 2 by positivity,
    condBoundNu_sqrt_three_div_two⟩, by rintro _ ⟨η, hη, rfl⟩; exact three_le_condBoundNu hη⟩

/-- Evaluation $\nu_{\mathrm{corr}}(\sqrt{3}/2) = 3$. -/
theorem correctedCondBoundNu_sqrt_three_div_two :
    correctedCondBoundNu (Real.sqrt 3 / 2) = 3 := by
  rw [correctedCondBoundNu_eq_condBoundNu_of_ge le_rfl, condBoundNu_sqrt_three_div_two]

/-- Global lower bound $3 \le \nu_{\mathrm{corr}}(\eta)$ for every $\eta > 0$. -/
theorem three_le_correctedCondBoundNu {η : ℝ} (hη : 0 < η) : 3 ≤ correctedCondBoundNu η := by
  let N_eta := max (max (3 / (2 * η)) (2 * η)) 1
  let D_eta := min (min (1 / (2 * η)) (2 * η / 3)) 1
  have hD_pos : 0 < D_eta := lt_min (lt_min (by positivity) (by positivity)) zero_lt_one
  have hD_le : D_eta ≤ 2 * η / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have hN_ge : 2 * η ≤ N_eta := (le_max_right _ _).trans (le_max_left _ _)
  rw [← sqrt_nine_eq_three, correctedCondBoundNu_def]
  exact Real.sqrt_le_sqrt ((le_div_iff₀ hD_pos).mpr (by linarith))

/-- $3$ is the least value of `correctedCondBoundNu` over $(0, +\infty)$. -/
theorem isLeast_correctedCondBoundNu : IsLeast (correctedCondBoundNu '' Set.Ioi 0) 3 :=
  ⟨⟨Real.sqrt 3 / 2, show (0 : ℝ) < Real.sqrt 3 / 2 by positivity,
    correctedCondBoundNu_sqrt_three_div_two⟩,
    by rintro _ ⟨η, hη, rfl⟩; exact three_le_correctedCondBoundNu hη⟩

/-- Unique minimization of `correctedCondBoundNu` on $(0, +\infty)$: for $\eta > 0$,
$\nu_{\mathrm{corr}}(\eta) = 3$ if and only if $\eta = \sqrt{3}/2$. -/
theorem correctedCondBoundNu_eq_three_iff {η : ℝ} (hη : 0 < η) :
    correctedCondBoundNu η = 3 ↔ η = Real.sqrt 3 / 2 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ correctedCondBoundNu_sqrt_three_div_two⟩
  let N_eta := max (max (3 / (2 * η)) (2 * η)) 1
  let D_eta := min (min (1 / (2 * η)) (2 * η / 3)) 1
  have hD_pos : 0 < D_eta := lt_min (lt_min (by positivity) (by positivity)) zero_lt_one
  have hN_pos : 0 < N_eta := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsq : (3 * N_eta) / D_eta = 9 := by
    have h1 := congrArg (· ^ 2) heq
    rw [correctedCondBoundNu_def, Real.sq_sqrt (by positivity)] at h1; linarith
  have hND : N_eta = 3 * D_eta := by rw [div_eq_iff hD_pos.ne'] at hsq; linarith
  have hD1 : D_eta ≤ 1 / (2 * η) := (min_le_left _ _).trans (min_le_left _ _)
  have hD2 : D_eta ≤ 2 * η / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have hN1 : 3 / (2 * η) ≤ N_eta := (le_max_left _ _).trans (le_max_left _ _)
  have hN2 : 2 * η ≤ N_eta := (le_max_right _ _).trans (le_max_left _ _)
  have h3D1 : 3 * D_eta ≤ 3 / (2 * η) := by
    linarith [hD1, show 3 * (1 / (2 * η)) = 3 / (2 * η) by ring]
  have h3D2 : 3 * D_eta ≤ 2 * η := by linarith [hD2]
  have ha := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * η)).mp
    (show 3 / (2 * η) ≤ 2 * η by linarith)
  have hb := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * η)).mp
    (show 2 * η ≤ 3 / (2 * η) by linarith)
  have h4 : 4 * η ^ 2 = 3 := by linarith [show 2 * η * (2 * η) = 4 * η ^ 2 by ring]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hprod : (η - Real.sqrt 3 / 2) * (η + Real.sqrt 3 / 2) = 0 := by
    calc (η - Real.sqrt 3 / 2) * (η + Real.sqrt 3 / 2)
        = η ^ 2 - (Real.sqrt 3 * Real.sqrt 3) / 4 := by ring
      _ = 0 := by rw [hsq3]; linarith
  linarith [(mul_eq_zero.mp hprod).resolve_right (show η + Real.sqrt 3 / 2 ≠ 0 by positivity)]

/-- Unconditional uniform condition-number bound $\kappa_2(\mathbf{P}_l^{-1} \mathbf{A}
\mathbf{P}_r^{-1}) \le 3$ at $\eta = \sqrt{3}/2$. -/
theorem l2CondNumber_twoSidedMatrix_le_three {d : ℕ} [NeZero d] {α T : ℝ} {N : ℕ}
    (hα : α ∈ Set.Ioo 0 1) (hT : 0 < T) (hN : 0 < N)
    {c a_lo a_hi β : Fin d → ℝ} {w : Fin d → ℕ → ℝ}
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i) (m : Fin d → ℕ) :
    (twoSidedMatrix α T N c a_lo a_hi β w m).l2CondNumber ≤ 3 := by
  rw [twoSidedMatrix_def]
  exact (l2CondNumber_twoSidedMatrixEta_le_condBoundNu_of_ge
    le_rfl hα hT hN hw hc ha m).trans condBoundNu_sqrt_three_div_two.le

/-- Boundedness above of $\kappa_2(\mathbf{P}_l^{-1} \mathbf{A} \mathbf{P}_r^{-1})$ over all
positive space-time mesh sizes $(N, m) \in \mathbb{N}^+ \times (\mathrm{Fin}\, d \to \mathbb{N}^+)$.
-/
theorem bddAbove_l2CondNumber_twoSidedMatrix {d : ℕ} [NeZero d] {α T : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hT : 0 < T)
    {c a_lo a_hi β : Fin d → ℝ} {w : Fin d → ℕ → ℝ}
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i) :
    BddAbove (Set.range fun p : ℕ+ × (Fin d → ℕ+) ↦
      (twoSidedMatrix α T (p.1 : ℕ) c a_lo a_hi β w (fun i ↦ (p.2 i : ℕ))).l2CondNumber) := by
  refine ⟨3, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact l2CondNumber_twoSidedMatrix_le_three hα hT p.1.pos hw hc ha _

/-- Uniform supremum condition-number bound $\sup_{N, J} \kappa_2(\mathbf{P}_l^{-1} \mathbf{A}
\mathbf{P}_r^{-1}) \le 3$ over all positive space-time mesh sizes. -/
theorem sSup_l2CondNumber_twoSidedMatrix_le_three {d : ℕ} [NeZero d] {α T : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hT : 0 < T)
    {c a_lo a_hi β : Fin d → ℝ} {w : Fin d → ℕ → ℝ}
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i) :
    (⨆ p : ℕ+ × (Fin d → ℕ+),
      (twoSidedMatrix α T (p.1 : ℕ) c a_lo a_hi β w (fun i ↦ (p.2 i : ℕ))).l2CondNumber) ≤ 3 :=
  ciSup_le fun p ↦ l2CondNumber_twoSidedMatrix_le_three hα hT p.1.pos hw hc ha _

private theorem isSpatialSchemeWeights_unit_center :
    IsSpatialSchemeWeights (3 / 2 : ℝ) (fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0) where
  w_zero_pos := by simp
  w_nonpos k hk := by simp [Nat.ne_of_gt hk]
  inf_pos := by
    rw [propertyOneInf_def]
    refine lt_of_lt_of_le zero_lt_one (le_csInf (Set.range_nonempty _) ?_)
    rintro _ ⟨m, rfl⟩
    rw [propertyOneTerm_def]
    have hsum : ∑ k ∈ Finset.Ico 1 (m : ℕ), (if k = 0 then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [Nat.ne_of_gt (Finset.mem_Ico.mp hk).1]
    simp only [reduceIte, hsum, mul_zero, add_zero, mul_one]
    exact Real.one_le_rpow (by exact_mod_cast Nat.le_add_left 1 (m : ℕ)) (by norm_num)
  mono_from_one k hk := by simp [Nat.ne_of_gt hk]

/-- Genuine-carrier counterexample under all standing assumptions (`d = 1`, `N = 1`, `m = 1`,
`α = 1/2 ∈ (0, 1)`, `T = 1 > 0`, `η = 1/2 > 0`) showing that the literal upper bound
`((3 / (2 * η)) * max (max (1 / (2 * η)) (2 * η)) 1) • 1` fails when `3 / (2 * η)` is replaced by
`1 / (2 * η)` inside `max`. -/
theorem not_twoSidedMatrixEta_mul_transpose_le_printed_at_half :
    ∃ (w : Fin 1 → ℕ → ℝ) (c : Fin 1 → ℝ),
      (∀ i, IsSpatialSchemeWeights (3 / 2 : ℝ) (w i)) ∧
      (∀ i, 0 < c i) ∧
      (∀ _ : Fin 1, (0 : ℝ) < 2) ∧
      ¬ (twoSidedMatrixEta (1 / 2) (1 / 2) 1 1 c (fun _ ↦ 0) (fun _ ↦ 2) (fun _ ↦ 3 / 2)
            w (fun _ ↦ 1) *
          (twoSidedMatrixEta (1 / 2) (1 / 2) 1 1 c (fun _ ↦ 0) (fun _ ↦ 2) (fun _ ↦ 3 / 2)
            w (fun _ ↦ 1))ᵀ ≤
        ((3 / (2 * (1 / 2 : ℝ))) *
          max (max (1 / (2 * (1 / 2 : ℝ))) (2 * (1 / 2 : ℝ))) 1) •
          (1 : Matrix (GridIndex (fun _ : Fin 1 ↦ 1) × Fin 1)
            (GridIndex (fun _ : Fin 1 ↦ 1) × Fin 1) ℝ)) := by
  let w₀ : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  let l₀ : ℝ := l1Weight (1 / 2) 1 1 0
  have hl₀ : 0 < l₀ := l1Weight_zero_pos ⟨by norm_num, by norm_num⟩ zero_lt_one Nat.one_pos
  refine ⟨fun _ ↦ w₀, fun _ ↦ 10 * l₀, fun _ ↦ isSpatialSchemeWeights_unit_center,
    fun _ ↦ by positivity, fun _ ↦ by norm_num, fun hle ↦ ?_⟩
  have hinst : ∀ i : Fin 1, IsSpatialSchemeWeights ((fun _ : Fin 1 ↦ (3 / 2 : ℝ)) i)
      ((fun _ : Fin 1 ↦ w₀) i) := fun _ ↦ isSpatialSchemeWeights_unit_center
  let x₀ : GridIndex (fun _ : Fin 1 ↦ 1) := fun _ ↦ 0
  let p₀ : GridIndex (fun _ : Fin 1 ↦ 1) × Fin 1 := (x₀, 0)
  have hmul1 : ∀ X Y : Matrix (GridIndex (fun _ : Fin 1 ↦ 1) × Fin 1)
      (GridIndex (fun _ : Fin 1 ↦ 1) × Fin 1) ℝ, (X * Y) p₀ p₀ = X p₀ p₀ * Y p₀ p₀ :=
    fun X Y ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single p₀
        (fun b _ hb ↦ (hb (Subsingleton.elim b p₀)).elim)
        (fun h ↦ (h (Finset.mem_univ p₀)).elim)]
  have hscale : spatialScale (10 * l₀) 0 2 (3 / 2) 1 = 10 * l₀ := by
    rw [spatialScale_def, spatialStep_def]; norm_num
  have hBeta_entry : tauSpatialMatrixEta (1 / 2) (fun _ ↦ 10 * l₀) (fun _ ↦ 0) (fun _ ↦ 2)
      (fun _ ↦ 3 / 2) (fun _ ↦ w₀) (fun _ ↦ 1) x₀ x₀ = 5 * l₀ := by
    rw [tauSpatialMatrixEta_def, Matrix.smul_apply, Fin.sum_univ_one, Matrix.smul_apply,
      hscale, kroneckerInsert_apply, ite_eq_left_iff.mpr fun h ↦ (h fun _ _ ↦ rfl).elim,
      Matrix.tauMatrix_apply]
    have hx : (x₀ 0).1 = 0 := rfl
    simp only [hx, Nat.cast_zero, sub_self, Int.natAbs_zero, smul_eq_mul, w₀]; norm_num; ring
  have hB_entry : spatialMatrix (fun _ ↦ 10 * l₀) (fun _ ↦ 0) (fun _ ↦ 2)
      (fun _ ↦ 3 / 2) (fun _ ↦ w₀) (fun _ ↦ 1) x₀ x₀ = 10 * l₀ := by
    rw [spatialMatrix_def, Fin.sum_univ_one, Matrix.smul_apply, hscale, kroneckerInsert_apply,
      ite_eq_left_iff.mpr fun h ↦ (h fun _ _ ↦ rfl).elim, spatialToeplitz_apply]
    have hx : (x₀ 0).1 = 0 := rfl
    simp only [hx, Nat.cast_zero, sub_self, Int.natAbs_zero, smul_eq_mul, w₀, reduceIte, mul_one]
  let Beta := tauSpatialMatrixEta (1 / 2) (fun _ : Fin 1 ↦ 10 * l₀) (fun _ ↦ 0) (fun _ ↦ 2)
    (fun _ ↦ 3 / 2) (fun _ ↦ w₀) (fun _ ↦ 1)
  let S := CFC.sqrt Beta
  have hBeta_pd := posDef_tauSpatialMatrixEta_local (d := 1) (η := 1 / 2) (by norm_num)
    (fun _ ↦ 10 * l₀) (fun _ ↦ 0) (fun _ ↦ 2) (fun _ ↦ 3 / 2) (fun _ ↦ w₀) hinst
    (fun _ ↦ by positivity) (fun _ ↦ by norm_num) (fun _ ↦ 1)
  have hS_sq : S x₀ x₀ * S x₀ x₀ = 5 * l₀ := by
    have hm := congrFun (congrFun (cfcSqrt_mul_self hBeta_pd) x₀) x₀
    rwa [Matrix.mul_apply, Finset.sum_eq_single x₀
      (fun b _ hb ↦ (hb (Subsingleton.elim b x₀)).elim)
      (fun h ↦ (h (Finset.mem_univ x₀)).elim), hBeta_entry] at hm
  have hSinv_mul : S⁻¹ x₀ x₀ * S x₀ x₀ = 1 := by
    have hm := congrFun (congrFun (inv_cfcSqrt_mul hBeta_pd) x₀) x₀
    rwa [Matrix.mul_apply, Finset.sum_eq_single x₀
      (fun b _ hb ↦ (hb (Subsingleton.elim b x₀)).elim)
      (fun h ↦ (h (Finset.mem_univ x₀)).elim), Matrix.one_apply_eq] at hm
  let Pl := leftPreconditionerEta (1 / 2) (1 / 2) 1 1 (fun _ : Fin 1 ↦ 10 * l₀) (fun _ ↦ 0)
    (fun _ ↦ 2) (fun _ ↦ 3 / 2) (fun _ ↦ w₀) (fun _ ↦ 1)
  let Pr := rightPreconditionerEta (1 / 2) 1 (fun _ : Fin 1 ↦ 10 * l₀) (fun _ ↦ 0)
    (fun _ ↦ 2) (fun _ ↦ 3 / 2) (fun _ ↦ w₀) (fun _ ↦ 1)
  let A := allAtOnceMatrix (1 / 2) 1 1 (fun _ : Fin 1 ↦ 10 * l₀) (fun _ ↦ 0) (fun _ ↦ 2)
    (fun _ ↦ 3 / 2) (fun _ ↦ w₀) (fun _ ↦ 1)
  let M := twoSidedMatrixEta (1 / 2) (1 / 2) 1 1 (fun _ : Fin 1 ↦ 10 * l₀) (fun _ ↦ 0)
    (fun _ ↦ 2) (fun _ ↦ 3 / 2) (fun _ ↦ w₀) (fun _ ↦ 1)
  have hA_p : A p₀ p₀ = 11 * l₀ := by
    rw [show A = _ from allAtOnceMatrix_def _ _ _ _ _ _ _ _ _, Matrix.add_apply,
      Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, hB_entry, Matrix.one_apply_eq,
      Matrix.one_apply_eq, temporalToeplitz_diag]
    change 10 * l₀ * 1 + 1 * l₀ = 11 * l₀; ring
  have hPr_p : Pr p₀ p₀ = S x₀ x₀ := by
    rw [show Pr = _ from rightPreconditionerEta_def _ _ _ _ _ _ _ _, Matrix.kroneckerMap_apply,
      Matrix.one_apply_eq, mul_one]
  have hPl_p : Pl p₀ p₀ = S⁻¹ x₀ x₀ * l₀ + S x₀ x₀ := by
    rw [show Pl = _ from leftPreconditionerEta_def _ _ _ _ _ _ _ _ _ _, Matrix.add_apply,
      Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, temporalToeplitz_diag,
      Matrix.one_apply_eq, mul_one]
  have hPl_unit := isUnit_leftPreconditionerEta_local (d := 1) (η := 1 / 2) (α := 1 / 2)
    (T := 1) (N := 1) (by norm_num) ⟨by norm_num, by norm_num⟩ zero_lt_one Nat.one_pos
    (fun _ ↦ 10 * l₀) (fun _ ↦ 0) (fun _ ↦ 2) (fun _ ↦ 3 / 2) (fun _ ↦ w₀) hinst
    (fun _ ↦ by positivity) (fun _ ↦ by norm_num) (fun _ ↦ 1)
  have hPr_unit : IsUnit Pr := by
    rw [show Pr = S ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ) from
      rightPreconditionerEta_def _ _ _ _ _ _ _ _]
    exact isUnit_kronecker_one 1 (hBeta_pd.isStrictlyPositive.isUnit_cfcSqrt _)
  have hPl_inv_p : Pl⁻¹ p₀ p₀ * Pl p₀ p₀ = 1 := by
    have hm := congrFun (congrFun
      (Matrix.nonsing_inv_mul Pl ((Matrix.isUnit_iff_isUnit_det Pl).mp hPl_unit)) p₀) p₀
    rwa [hmul1, Matrix.one_apply_eq] at hm
  have hPr_inv_p : Pr⁻¹ p₀ p₀ * Pr p₀ p₀ = 1 := by
    have hm := congrFun (congrFun
      (Matrix.nonsing_inv_mul Pr ((Matrix.isUnit_iff_isUnit_det Pr).mp hPr_unit)) p₀) p₀
    rwa [hmul1, Matrix.one_apply_eq] at hm
  have hPlPr : Pl p₀ p₀ * Pr p₀ p₀ = 6 * l₀ := by
    rw [hPl_p, hPr_p, add_mul, mul_right_comm, hSinv_mul, one_mul, hS_sq]; ring
  have hM_p : M p₀ p₀ = 11 / 6 := by
    have hm : M p₀ p₀ = Pl⁻¹ p₀ p₀ * A p₀ p₀ * Pr⁻¹ p₀ p₀ := by
      rw [show M = Pl⁻¹ * A * Pr⁻¹ from twoSidedMatrixEta_def _ _ _ _ _ _ _ _ _ _, hmul1, hmul1]
    apply mul_right_cancel₀ (show (6 * l₀ : ℝ) ≠ 0 by positivity)
    calc M p₀ p₀ * (6 * l₀)
        = (Pl⁻¹ p₀ p₀ * Pl p₀ p₀) * (Pr⁻¹ p₀ p₀ * Pr p₀ p₀) * A p₀ p₀ := by rw [hm, ← hPlPr]; ring
      _ = (11 / 6) * (6 * l₀) := by rw [hPl_inv_p, hPr_inv_p, one_mul, one_mul, hA_p]; ring
  have hleM : M * Mᵀ ≤
      ((3 / (2 * (1 / 2 : ℝ))) *
        max (max (1 / (2 * (1 / 2 : ℝ))) (2 * (1 / 2 : ℝ))) 1) • 1 := hle
  have hdiag := (Matrix.le_iff.mp hleM).diag_nonneg (i := p₀)
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    hmul1, Matrix.transpose_apply, hM_p] at hdiag
  norm_num at hdiag

end ConditionNumberBound

end Papers.arxiv_2404_13974
