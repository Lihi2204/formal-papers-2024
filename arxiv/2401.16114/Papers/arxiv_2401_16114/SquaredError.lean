module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Agliari, Domenico Luongo, Alberto
   Fachechi, "A spectral approach to Hebbian-like neural networks", arXiv:2401.16114,
   https://arxiv.org/abs/2401.16114, DOI: https://doi.org/10.1016/j.amc.2024.128689. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2401_16114.LimitingSpectrum

/-!
# Squared Error Between Empirical and Ground-Truth Dreaming Coupling Matrices

Normalized Frobenius squared error between empirical (supervised and unsupervised) and
ground-truth dreaming Hopfield coupling matrices, finite-`N` simultaneous eigenbasis reduction,
thermodynamic-limit spectral integral formulas, and peak-bulk decompositions from Elena Agliari,
Alberto Fachechi, and Domenico Luongo, *A spectral approach to Hebbian-like neural networks*
(`arXiv:2401.16114v1`), formalized under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2401_16114.squaredErrorMatrix`, `squaredErrorMatrix_eq_trace_sq`,
  `squaredErrorSupervised`, `squaredErrorUnsupervised`, `squaredErrorSupervisedLimit`,
  `squaredErrorUnsupervisedLimit`, `ae_tendsto_squaredErrorSupervised_atTop_sample`,
  `ae_tendsto_squaredErrorUnsupervised_atTop_sample`
* `Papers.arxiv_2401_16114.supervisedEigenTransfer`, `unsupervisedEigenTransfer`,
  `supervisedEigenTransfer_eigenvalueStream`, `unsupervisedEigenTransfer_eigenvalueStream`,
  `continuousOn_supervisedEigenTransfer`, `continuousOn_unsupervisedEigenTransfer`
* `Papers.arxiv_2401_16114.squaredErrorSupervisedLimit_eq_integral`,
  `squaredErrorUnsupervisedLimit_eq_integral`, `ae_tendsto_squaredErrorSupervisedLimit`,
  `ae_tendsto_squaredErrorUnsupervisedLimit`, `tendstoInMeasure_squaredErrorSupervisedLimit`,
  `tendstoInMeasure_squaredErrorUnsupervisedLimit`
* `Papers.arxiv_2401_16114.limitingSupervisedSquaredError_eq_bulk`,
  `limitingUnsupervisedSquaredError_eq_peak_add_bulk`, `limitingSupervisedSquaredError_one`,
  `limitingUnsupervisedSquaredError_one`

## Source correspondence
* `AFL_RMT_2023_AMC.tex` (`arXiv:2401.16114v1`): Definition 2
  (`\label{eq:exdeltaM}`, lines 303–309), Proposition 1 (`\label{prop:1}`,
  lines 311–327), Appendix B (`\label{app:B}`, lines 716–733), Remark 4 (lines 735–745), and the
  `r = 1` exact-archetype boundary (line 343).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2401_16114

open Filter Function MeasureTheory ProbabilityTheory Set Topology Unitary
open scoped ENNReal NNReal Matrix

/-! ### Normalized Frobenius squared error and infinite-sample (`M → ∞`) limits -/

/-- Normalized Frobenius squared error `(1 / N) * ‖J_gt - J_emp‖_F^2` between `N × N` matrices. -/
noncomputable def squaredErrorMatrix {N : ℕ} (J_gt J_emp : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  open scoped Matrix.Norms.Frobenius in (1 / (N : ℝ)) * ‖J_gt - J_emp‖ ^ 2

theorem squaredErrorMatrix_def {N : ℕ} (J_gt J_emp : Matrix (Fin N) (Fin N) ℝ) :
    squaredErrorMatrix J_gt J_emp =
      open scoped Matrix.Norms.Frobenius in (1 / (N : ℝ)) * ‖J_gt - J_emp‖ ^ 2 := by rfl

/-- Nonnegativity of `squaredErrorMatrix J_gt J_emp`. -/
theorem squaredErrorMatrix_nonneg {N : ℕ} (J_gt J_emp : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ squaredErrorMatrix J_gt J_emp := by
  open scoped Matrix.Norms.Frobenius in rw [squaredErrorMatrix_def]; positivity

@[simp] theorem squaredErrorMatrix_self {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) :
    squaredErrorMatrix J J = 0 := by
  open scoped Matrix.Norms.Frobenius in simp [squaredErrorMatrix_def]

/-- Symmetry of `squaredErrorMatrix` in its two matrix arguments. -/
theorem squaredErrorMatrix_comm {N : ℕ} (J_gt J_emp : Matrix (Fin N) (Fin N) ℝ) :
    squaredErrorMatrix J_gt J_emp = squaredErrorMatrix J_emp J_gt := by
  open scoped Matrix.Norms.Frobenius in
  rw [squaredErrorMatrix_def, squaredErrorMatrix_def, norm_sub_rev]

private lemma frobenius_norm_sq_eq_sum_sq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖A‖ ^ 2) = ∑ i : Fin N, ∑ j : Fin N, (A i j) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma squaredErrorMatrix_eq_sum {N : ℕ} (J_gt J_emp : Matrix (Fin N) (Fin N) ℝ) :
    squaredErrorMatrix J_gt J_emp =
      (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, (J_gt i j - J_emp i j) ^ 2 := by
  rw [squaredErrorMatrix_def, frobenius_norm_sq_eq_sum_sq]; simp only [Matrix.sub_apply]

private lemma continuous_squaredErrorMatrix_comp {X : Type*} [TopologicalSpace X] {N : ℕ}
    {A B : X → Matrix (Fin N) (Fin N) ℝ} (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun x ↦ squaredErrorMatrix (A x) (B x)) := by
  have hcont_elem : ∀ i j : Fin N, Continuous (fun x ↦ (A x i j - B x i j) ^ 2) := fun i j ↦
    ((hA.matrix_elem i j).sub (hB.matrix_elem i j)).pow 2
  simp_rw [squaredErrorMatrix_eq_sum]; fun_prop

/-- For symmetric matrices `J_gt` and `J_emp`, `squaredErrorMatrix J_gt J_emp` equals
`(1 / N) * Tr((J_gt - J_emp)^2)`. -/
theorem squaredErrorMatrix_eq_trace_sq {N : ℕ} {J_gt J_emp : Matrix (Fin N) (Fin N) ℝ}
    (hgt : J_gt.IsSymm) (hemp : J_emp.IsSymm) :
    squaredErrorMatrix J_gt J_emp = (1 / (N : ℝ)) * ((J_gt - J_emp) ^ 2).trace := by
  have hsymm : ∀ i j : Fin N, J_gt j i - J_emp j i = J_gt i j - J_emp i j := fun i j ↦ by
    simpa only [Matrix.transpose_apply, Matrix.sub_apply] using
      congrArg (fun M ↦ M i j) (hgt.sub hemp).eq
  rw [squaredErrorMatrix_eq_sum, sq, Matrix.trace]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hsymm i j, sq]

/-- Finite-sample (`M` examples per class) squared error in the supervised setting. -/
noncomputable def squaredErrorSupervised {P M N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    (χ : Fin P → Fin M → Fin N → ℝ) (t : ℝ) : ℝ :=
  squaredErrorMatrix (basicCouplingMatrix ζ t) (supervisedCouplingMatrix ζ χ t)

theorem squaredErrorSupervised_def {P M N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    (χ : Fin P → Fin M → Fin N → ℝ) (t : ℝ) : squaredErrorSupervised ζ χ t =
      squaredErrorMatrix (basicCouplingMatrix ζ t) (supervisedCouplingMatrix ζ χ t) := by rfl

/-- Finite-sample (`M` examples per class) squared error in the unsupervised setting. -/
noncomputable def squaredErrorUnsupervised {P M N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    (χ : Fin P → Fin M → Fin N → ℝ) (t : ℝ) : ℝ :=
  squaredErrorMatrix (basicCouplingMatrix ζ t) (unsupervisedCouplingMatrix ζ χ t)

theorem squaredErrorUnsupervised_def {P M N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    (χ : Fin P → Fin M → Fin N → ℝ) (t : ℝ) : squaredErrorUnsupervised ζ χ t =
      squaredErrorMatrix (basicCouplingMatrix ζ t) (unsupervisedCouplingMatrix ζ χ t) := by rfl

/-- Infinite-sample (`M → ∞`) noise-averaged squared error in the supervised setting. -/
noncomputable def squaredErrorSupervisedLimit {P N : ℕ} (r : ℝ)
    (ζ : Matrix (Fin P) (Fin N) ℝ) (t : ℝ) : ℝ :=
  squaredErrorMatrix (basicCouplingMatrix ζ t) (supervisedLimitCouplingMatrix r ζ t)

theorem squaredErrorSupervisedLimit_def {P N : ℕ} (r : ℝ) (ζ : Matrix (Fin P) (Fin N) ℝ)
    (t : ℝ) : squaredErrorSupervisedLimit r ζ t =
      squaredErrorMatrix (basicCouplingMatrix ζ t) (supervisedLimitCouplingMatrix r ζ t) := by rfl

/-- Infinite-sample (`M → ∞`) noise-averaged squared error in the unsupervised setting. -/
noncomputable def squaredErrorUnsupervisedLimit {P N : ℕ} (r : ℝ)
    (ζ : Matrix (Fin P) (Fin N) ℝ) (t : ℝ) : ℝ :=
  squaredErrorMatrix (basicCouplingMatrix ζ t) (unsupervisedLimitCouplingMatrix r ζ t)

theorem squaredErrorUnsupervisedLimit_def {P N : ℕ} (r : ℝ) (ζ : Matrix (Fin P) (Fin N) ℝ)
    (t : ℝ) : squaredErrorUnsupervisedLimit r ζ t =
      squaredErrorMatrix (basicCouplingMatrix ζ t)
        (unsupervisedLimitCouplingMatrix r ζ t) := by rfl

@[simp] theorem squaredErrorSupervisedLimit_one {P N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ) (t : ℝ) :
    squaredErrorSupervisedLimit 1 ζ t = 0 := by
  rw [squaredErrorSupervisedLimit_def, supervisedLimitCouplingMatrix_def, one_smul,
    ← basicCouplingMatrix_def, squaredErrorMatrix_self]

/-- At quality `r = 1`, `squaredErrorUnsupervisedLimit 1 ζ t = 0` (`0 < N`, `0 ≤ t`). -/
theorem squaredErrorUnsupervisedLimit_one {P N : ℕ} (hN : 0 < N) (ζ : Matrix (Fin P) (Fin N) ℝ)
    {t : ℝ} (ht : 0 ≤ t) : squaredErrorUnsupervisedLimit 1 ζ t = 0 := by
  have hHeb : unsupervisedLimitHebbianMatrix 1 ζ = hebbianCouplingMatrix (N : ℝ) ζ := by
    rw [unsupervisedLimitHebbianMatrix_def, basicHebbianMatrix_def]; simp
  rw [squaredErrorUnsupervisedLimit_def, unsupervisedLimitCouplingMatrix_def, hHeb,
    basicCouplingMatrix_def, dreamingCouplingMatrix_eq_hebbian_mul_inv (Nat.cast_pos.mpr hN) ht ζ,
    squaredErrorMatrix_self]

/-- Almost-sure big-data (`M → ∞`) convergence of `squaredErrorSupervised` to
`squaredErrorSupervisedLimit r ζ t` for `0 < N` and `0 ≤ t`. -/
theorem ae_tendsto_squaredErrorSupervised_atTop_sample
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {P N : ℕ} (hN : 0 < N)
    (ζ : Matrix (Fin P) (Fin N) ℝ) {χ : ℕ × ℕ × ℕ → Ω → ℝ} {r t : ℝ}
    (hχ : IsIIDBiasedRademacher χ r ν) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂ν, Tendsto (fun M : ℕ ↦ squaredErrorSupervised ζ (noiseSlice (χ · ω) P M N) t)
      atTop (𝓝 (squaredErrorSupervisedLimit r ζ t)) := by
  filter_upwards [ae_tendsto_supervisedCouplingMatrix hN ζ hχ ht] with ω hω
  simp_rw [squaredErrorSupervised_def, squaredErrorSupervisedLimit_def]
  exact ((continuous_squaredErrorMatrix_comp continuous_const
    continuous_id).continuousAt.tendsto).comp hω

/-- Almost-sure big-data (`M → ∞`) convergence of `squaredErrorUnsupervised` to
`squaredErrorUnsupervisedLimit r ζ t` for `0 < N`, `0 ≤ t`, and binary spin archetypes `ζ`. -/
theorem ae_tendsto_squaredErrorUnsupervised_atTop_sample
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P N : ℕ} (hN : 0 < N) {ζ : Matrix (Fin P) (Fin N) ℝ} (hζ : ∀ μ, IsBinarySpin (ζ μ))
    {χ : ℕ × ℕ × ℕ → Ω → ℝ} {r t : ℝ} (hχ : IsIIDBiasedRademacher χ r ν) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂ν, Tendsto (fun M : ℕ ↦ squaredErrorUnsupervised ζ (noiseSlice (χ · ω) P M N) t)
      atTop (𝓝 (squaredErrorUnsupervisedLimit r ζ t)) := by
  filter_upwards [ae_tendsto_unsupervisedCouplingMatrix hN hζ hχ ht] with ω hω
  simp_rw [squaredErrorUnsupervised_def, squaredErrorUnsupervisedLimit_def]
  exact ((continuous_squaredErrorMatrix_comp continuous_const
    continuous_id).continuousAt.tendsto).comp hω

/-! ### Eigenvalue transfer maps `f^s_{r, t}` and `f^u_{r, t}` -/

/-- Supervised eigenvalue transfer map `f^s_{r, t}(λ)` on dreaming eigenvalues. -/
noncomputable def supervisedEigenTransfer (r t lam : ℝ) : ℝ :=
  (lam * r ^ 2 * (t + 1)) / (lam * (r ^ 2 - 1) * t + t + 1)
theorem supervisedEigenTransfer_def (r t lam : ℝ) :
    supervisedEigenTransfer r t lam =
      (lam * r ^ 2 * (t + 1)) / (lam * (r ^ 2 - 1) * t + t + 1) := by rfl
@[simp] theorem supervisedEigenTransfer_zero_lam (r t : ℝ) : supervisedEigenTransfer r t 0 = 0 := by
  simp [supervisedEigenTransfer_def]
/-- At quality `r = 1`, `supervisedEigenTransfer 1 t` is the identity map whenever `t + 1 ≠ 0`. -/
theorem supervisedEigenTransfer_one_r {t : ℝ} (ht : t + 1 ≠ 0) (lam : ℝ) :
    supervisedEigenTransfer 1 t lam = lam := by
  rw [supervisedEigenTransfer_def]; field_simp [ht]; ring

/-- Unsupervised eigenvalue transfer map `f^u_{r, t}(λ)` at storage load `α`. -/
noncomputable def unsupervisedEigenTransfer (α r t lam : ℝ) : ℝ :=
  ((t + 1) * (lam * r ^ 2 + α * (r ^ 2 - 1) * ((lam - 1) * t - 1))) /
    (lam * (r ^ 2 - 1) * t * (α * t + 1) - (α * (r ^ 2 - 1) * (t + 1) * t) + t + 1)
theorem unsupervisedEigenTransfer_def (α r t lam : ℝ) :
    unsupervisedEigenTransfer α r t lam =
      ((t + 1) * (lam * r ^ 2 + α * (r ^ 2 - 1) * ((lam - 1) * t - 1))) /
        (lam * (r ^ 2 - 1) * t * (α * t + 1) - (α * (r ^ 2 - 1) * (t + 1) * t) + t + 1) := by rfl
/-- Evaluation of `unsupervisedEigenTransfer α r t 0` at the zero-eigenvalue peak (`t + 1 ≠ 0`). -/
theorem unsupervisedEigenTransfer_zero_lam (α r : ℝ) {t : ℝ} (ht : t + 1 ≠ 0) :
    unsupervisedEigenTransfer α r t 0 =
      (α * (r ^ 2 - 1) * (t + 1)) / (α * (r ^ 2 - 1) * t - 1) := by
  rw [unsupervisedEigenTransfer_def]
  have hnum : (t + 1) * (0 * r ^ 2 + α * (r ^ 2 - 1) * ((0 - 1) * t - 1)) =
      (-(t + 1)) * (α * (r ^ 2 - 1) * (t + 1)) := by ring
  have hden : 0 * (r ^ 2 - 1) * t * (α * t + 1) - (α * (r ^ 2 - 1) * (t + 1) * t) + t + 1 =
      (-(t + 1)) * (α * (r ^ 2 - 1) * t - 1) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (neg_ne_zero.mpr ht)]
/-- At quality `r = 1`, `unsupervisedEigenTransfer α 1 t` is the identity (`t + 1 ≠ 0`). -/
theorem unsupervisedEigenTransfer_one_r (α : ℝ) {t : ℝ} (ht : t + 1 ≠ 0) (lam : ℝ) :
    unsupervisedEigenTransfer α 1 t lam = lam := by
  rw [unsupervisedEigenTransfer_def]; simp [mul_div_cancel_left₀ lam ht]

@[fun_prop] private lemma measurable_supervisedEigenTransfer (r t : ℝ) :
    Measurable (supervisedEigenTransfer r t) := by
  rw [funext (supervisedEigenTransfer_def r t)]; fun_prop
@[fun_prop] private lemma measurable_unsupervisedEigenTransfer (α r t : ℝ) :
    Measurable (unsupervisedEigenTransfer α r t) := by
  rw [funext (unsupervisedEigenTransfer_def α r t)]; fun_prop
private lemma supervisedEigenTransfer_den_stream (r : ℝ) {t lam0 : ℝ} (ht : 0 ≤ t)
    (hlam0 : 0 ≤ lam0) : eigenvalueStream t lam0 * (r ^ 2 - 1) * t + t + 1 =
      (1 + t) * (1 + t * (r ^ 2 * lam0)) / (1 + t * lam0) := by
  have hden : 0 < 1 + t * lam0 := by positivity
  rw [eigenvalueStream_def]; field_simp [hden.ne']; ring
private lemma unsupervisedEigenTransfer_den_stream {α r t lam0 : ℝ} (ht : 0 ≤ t)
    (hlam0 : 0 ≤ lam0) : eigenvalueStream t lam0 * (r ^ 2 - 1) * t * (α * t + 1) -
      (α * (r ^ 2 - 1) * (t + 1) * t) + t + 1 =
      (1 + t) * (1 + t * (α * (1 - r ^ 2) + r ^ 2 * lam0)) / (1 + t * lam0) := by
  have hden : 0 < 1 + t * lam0 := by positivity
  rw [eigenvalueStream_def]; field_simp [hden.ne']; ring

/-- Streaming composition identity `f^s_{r, t}(eigenvalueStream t lam0) =
eigenvalueStream t (r^2 * lam0)` for `0 ≤ t` and `0 ≤ lam0`. -/
theorem supervisedEigenTransfer_eigenvalueStream (r : ℝ) {t lam0 : ℝ} (ht : 0 ≤ t)
    (hlam0 : 0 ≤ lam0) :
    supervisedEigenTransfer r t (eigenvalueStream t lam0) = eigenvalueStream t (r ^ 2 * lam0) := by
  have ht1 : 0 < 1 + t := by positivity
  have hden0 : 0 < 1 + t * lam0 := by positivity
  have hden_r : 0 < 1 + t * (r ^ 2 * lam0) := by positivity
  rw [supervisedEigenTransfer_def, supervisedEigenTransfer_den_stream r ht hlam0,
    eigenvalueStream_def, eigenvalueStream_def]
  field_simp [ht1.ne', hden0.ne', hden_r.ne']; ring

/-- Streaming composition identity `f^u_{r, t}(eigenvalueStream t lam0) =
eigenvalueStream t (α (1 - r^2) + r^2 lam0)` for `0 ≤ α`, `r ∈ [-1, 1]`, `0 ≤ t`, `0 ≤ lam0`. -/
theorem unsupervisedEigenTransfer_eigenvalueStream {α r t lam0 : ℝ} (hα : 0 ≤ α)
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) (hlam0 : 0 ≤ lam0) :
    unsupervisedEigenTransfer α r t (eigenvalueStream t lam0) =
      eigenvalueStream t (α * (1 - r ^ 2) + r ^ 2 * lam0) := by
  have hr2 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have ht1 : 0 < 1 + t := by positivity
  have hden0 : 0 < 1 + t * lam0 := by positivity
  have hden_u : 0 < 1 + t * (α * (1 - r ^ 2) + r ^ 2 * lam0) := by positivity
  rw [unsupervisedEigenTransfer_def, unsupervisedEigenTransfer_den_stream ht hlam0,
    eigenvalueStream_def, eigenvalueStream_def]
  field_simp [ht1.ne', hden0.ne', hden_u.ne']; ring

private lemma supervisedEigenTransfer_den_pos (r : ℝ) {t lam : ℝ} (ht : 0 ≤ t) (hlam : 0 ≤ lam)
    (hdom : 0 < 1 + t * (1 - lam)) : 0 < lam * (r ^ 2 - 1) * t + t + 1 := by
  have ht1 : 0 < 1 + t := by positivity
  have hlam0 : 0 ≤ eigenvalueStreamInv t lam := by rw [eigenvalueStreamInv_def]; positivity
  rw [← eigenvalueStream_eigenvalueStreamInv ht1.ne' hdom.ne',
    supervisedEigenTransfer_den_stream r ht hlam0]; positivity
private lemma unsupervisedEigenTransfer_den_pos {α r t lam : ℝ} (hα : 0 ≤ α)
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) (hlam : 0 ≤ lam)
    (hdom : 0 < 1 + t * (1 - lam)) :
    0 < lam * (r ^ 2 - 1) * t * (α * t + 1) - (α * (r ^ 2 - 1) * (t + 1) * t) + t + 1 := by
  have hr2 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have ht1 : 0 < 1 + t := by positivity
  have hlam0 : 0 ≤ eigenvalueStreamInv t lam := by rw [eigenvalueStreamInv_def]; positivity
  rw [← eigenvalueStream_eigenvalueStreamInv ht1.ne' hdom.ne',
    unsupervisedEigenTransfer_den_stream ht hlam0]; positivity

/-- Continuity of `supervisedEigenTransfer r t` on `{lam : ℝ | 0 ≤ lam ∧ 0 < 1 + t * (1 - lam)}`. -/
theorem continuousOn_supervisedEigenTransfer (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (supervisedEigenTransfer r t) {lam : ℝ | 0 ≤ lam ∧ 0 < 1 + t * (1 - lam)} := by
  rw [funext (supervisedEigenTransfer_def r t)]
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun _ ⟨hlam, hdom⟩ ↦
    (supervisedEigenTransfer_den_pos r ht hlam hdom).ne'

/-- Continuity of `unsupervisedEigenTransfer α r t` on
`{lam : ℝ | 0 ≤ lam ∧ 0 < 1 + t * (1 - lam)}` for `0 ≤ α`, `r ∈ [-1, 1]`, and `0 ≤ t`. -/
theorem continuousOn_unsupervisedEigenTransfer {α r t : ℝ} (hα : 0 ≤ α)
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) :
    ContinuousOn (unsupervisedEigenTransfer α r t) {lam : ℝ | 0 ≤ lam ∧ 0 < 1 + t * (1 - lam)} := by
  rw [funext (unsupervisedEigenTransfer_def α r t)]
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun _ ⟨hlam, hdom⟩ ↦
    (unsupervisedEigenTransfer_den_pos hα hr ht hlam hdom).ne'
private lemma continuousOn_uncurry_unsupervisedEigenTransfer {r t : ℝ}
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) :
    ContinuousOn (fun p : ℝ × ℝ ↦ unsupervisedEigenTransfer p.1 r t p.2)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 < 1 + t * (1 - p.2)} := by
  rw [funext fun p : ℝ × ℝ ↦ unsupervisedEigenTransfer_def p.1 r t p.2]
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun _ ⟨ha, hlam, hdom⟩ ↦
    (unsupervisedEigenTransfer_den_pos ha hr ht hlam hdom).ne'

/-! ### Simultaneous diagonalization and Proposition 1 (thermodynamic limit of SE) -/

private lemma spectralMeasure_congr_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℝ} (hEq : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A.spectralMeasure hA = B.spectralMeasure hB := by subst hEq; rfl
private lemma trace_conjStarAlgAut_diagonal {N : ℕ}
    (U : unitary (Matrix (Fin N) (Fin N) ℝ)) (v : Fin N → ℝ) :
    (conjStarAlgAut ℝ (Matrix (Fin N) (Fin N) ℝ) U (Matrix.diagonal v)).trace =
      ∑ i : Fin N, v i := by
  rw [conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Unitary.star_mul_self_of_mem U.2, Matrix.one_mul, Matrix.trace_diagonal]
private lemma basicHebbian_eigenvalues_nonneg {P N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ)
    (i : Fin N) : 0 ≤ (isHermitian_basicHebbianMatrix ζ).eigenvalues i := by
  have hpsd : (basicHebbianMatrix ζ).PosSemidef :=
    (basicHebbianMatrix_def ζ).symm ▸ posSemidef_hebbianCouplingMatrix (Nat.cast_nonneg N) ζ
  rw [Subsingleton.elim (isHermitian_basicHebbianMatrix ζ) hpsd.isHermitian]
  exact hpsd.eigenvalues_nonneg i
private lemma rationalDreaming_affine_eq_conjStarAlgAut {P N : ℕ}
    (ζ : Matrix (Fin P) (Fin N) ℝ) {δ c t : ℝ} (hδ : 0 ≤ δ) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    ((1 + t) • (δ • (1 : Matrix (Fin N) (Fin N) ℝ) + c • basicHebbianMatrix ζ)) *
      (1 + t • (δ • (1 : Matrix (Fin N) (Fin N) ℝ) + c • basicHebbianMatrix ζ))⁻¹ =
      conjStarAlgAut ℝ (Matrix (Fin N) (Fin N) ℝ)
        (isHermitian_basicHebbianMatrix ζ).eigenvectorUnitary
        (Matrix.diagonal fun i ↦
          eigenvalueStream t (δ + c * (isHermitian_basicHebbianMatrix ζ).eigenvalues i)) := by
  set hH0 := isHermitian_basicHebbianMatrix ζ; set U := hH0.eigenvectorUnitary
  set d := hH0.eigenvalues; set A := δ • (1 : Matrix (Fin N) (Fin N) ℝ) + c • basicHebbianMatrix ζ
  have h1 : (1 : Matrix (Fin N) (Fin N) ℝ) = conjStarAlgAut ℝ _ U 1 := (map_one _).symm
  have hJ0 : basicHebbianMatrix ζ = conjStarAlgAut ℝ _ U (Matrix.diagonal d) := by
    simpa [d] using hH0.spectral_theorem
  have hA : A = conjStarAlgAut ℝ _ U (Matrix.diagonal fun i ↦ δ + c * d i) := by
    dsimp [A]; conv_lhs => rw [h1, hJ0]
    rw [← map_smul, ← map_smul, ← map_add]
    apply congrArg (conjStarAlgAut ℝ _ U); ext i j; by_cases hij : i = j <;> simp [hij]
  have hden_mat : (1 : Matrix (Fin N) (Fin N) ℝ) + t • A =
      conjStarAlgAut ℝ _ U (Matrix.diagonal fun i ↦ 1 + t * (δ + c * d i)) := by
    conv_lhs => rw [h1, hA]; rw [← map_smul, ← map_add]
    apply congrArg (conjStarAlgAut ℝ _ U); ext i j; by_cases hij : i = j <;> simp [hij]
  have hden_ne : ∀ i : Fin N, 1 + t * (δ + c * d i) ≠ 0 := fun i ↦ by
    have := basicHebbian_eigenvalues_nonneg ζ i; positivity
  have hinv : (1 + t • A)⁻¹ =
      conjStarAlgAut ℝ _ U (Matrix.diagonal fun i ↦ (1 + t * (δ + c * d i))⁻¹) := by
    rw [hden_mat]; refine Matrix.inv_eq_right_inv ?_
    rw [← map_mul, show (Matrix.diagonal fun i ↦ 1 + t * (δ + c * d i)) *
        (Matrix.diagonal fun i ↦ (1 + t * (δ + c * d i))⁻¹) = 1 from ?_, map_one]
    ext i j; by_cases hij : i = j <;> simp [hij, mul_inv_cancel₀ (hden_ne _), Matrix.one_apply]
  change (1 + t) • A * (1 + t • A)⁻¹ = _; conv_lhs => rw [hinv, hA]
  rw [← map_smul, ← map_mul]; apply congrArg (conjStarAlgAut ℝ _ U); ext i j
  by_cases hij : i = j <;> simp [hij, eigenvalueStream_def, div_eq_mul_inv, mul_assoc]
private lemma squaredErrorMatrix_affine_eq_integral {P N : ℕ} [NeZero N]
    (ζ : Matrix (Fin P) (Fin N) ℝ) {δ c t : ℝ} (hδ : 0 ≤ δ) (hc : 0 ≤ c) (ht : 0 ≤ t)
    {J_emp : Matrix (Fin N) (Fin N) ℝ} (hEmpSymm : J_emp.IsSymm)
    (hEmpEq : J_emp = (1 + t) • (δ • 1 + c • basicHebbianMatrix ζ) *
      (1 + t • (δ • 1 + c • basicHebbianMatrix ζ))⁻¹)
    {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_stream : ∀ x : ℝ, 0 ≤ x → g (eigenvalueStream t x) = eigenvalueStream t (δ + c * x)) :
    squaredErrorMatrix (basicCouplingMatrix ζ t) J_emp =
      ∫ lam, (lam - g lam) ^ 2 ∂((basicCouplingMatrix ζ t).spectralMeasure
        (isHermitian_basicCouplingMatrix ζ t) : Measure ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  set hH0 := isHermitian_basicHebbianMatrix ζ; set U := hH0.eigenvectorUnitary
  set d := hH0.eigenvalues
  have hd_nn : ∀ i : Fin N, 0 ≤ d i := basicHebbian_eigenvalues_nonneg ζ
  have hGtSymm : (basicCouplingMatrix ζ t).IsSymm :=
    basicCouplingMatrix_def ζ t ▸ isSymm_dreamingCouplingMatrix (N : ℝ) ζ t
  have hGtDiag : basicCouplingMatrix ζ t =
      conjStarAlgAut ℝ _ U (Matrix.diagonal fun i ↦ eigenvalueStream t (d i)) := by
    have h0 := rationalDreaming_affine_eq_conjStarAlgAut ζ (δ := 0) (c := 1) le_rfl zero_le_one ht
    simp only [zero_smul, zero_add, one_smul, one_mul] at h0
    rw [basicCouplingMatrix_def, dreamingCouplingMatrix_eq_hebbian_mul_inv hN_pos ht ζ,
      ← basicHebbianMatrix_def, h0]
  have hdiff_sq : (basicCouplingMatrix ζ t - J_emp) ^ 2 =
      conjStarAlgAut ℝ _ U (Matrix.diagonal fun i ↦
        (eigenvalueStream t (d i) - eigenvalueStream t (δ + c * d i)) ^ 2) := by
    rw [hGtDiag, hEmpEq, rationalDreaming_affine_eq_conjStarAlgAut ζ hδ hc ht, ← map_sub, ← map_pow]
    apply congrArg (conjStarAlgAut ℝ _ U); ext i j; by_cases hij : i = j <;> simp [hij, sq, d]
  have hspec : ((basicCouplingMatrix ζ t).spectralMeasure
      (isHermitian_basicCouplingMatrix ζ t) : Measure ℝ) =
      ((basicHebbianMatrix ζ).spectralMeasure hH0 : Measure ℝ).map (eigenvalueStream t) := by
    rw [spectralMeasure_congr_eq (basicCouplingMatrix_def ζ t) _
        (isHermitian_dreamingCouplingMatrix (N : ℝ) ζ t),
      spectralMeasure_dreamingCouplingMatrix hN_pos ht ζ,
      spectralMeasure_congr_eq (basicHebbianMatrix_def ζ).symm _ hH0]
  have hmeas_sq : Measurable (fun lam : ℝ ↦ (lam - g lam) ^ 2) := by fun_prop
  rw [squaredErrorMatrix_eq_trace_sq hGtSymm hEmpSymm, hdiff_sq, trace_conjStarAlgAut_diagonal,
    hspec, integral_map (measurable_eigenvalueStream t).aemeasurable hmeas_sq.aestronglyMeasurable,
    Matrix.integral_spectralMeasure]
  simp only [Fintype.card_fin, smul_eq_mul, one_div]
  exact congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ by rw [hg_stream (d i) (hd_nn i)])

/-- Exact finite-`N` spectral-integral representation of `squaredErrorSupervisedLimit r ζ t` via
simultaneous diagonalization (`[NeZero N]`, `0 ≤ t`). -/
theorem squaredErrorSupervisedLimit_eq_integral {P N : ℕ} [NeZero N] (r : ℝ)
    (ζ : Matrix (Fin P) (Fin N) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    squaredErrorSupervisedLimit r ζ t =
      ∫ lam, (lam - supervisedEigenTransfer r t lam) ^ 2
        ∂((basicCouplingMatrix ζ t).spectralMeasure
          (isHermitian_basicCouplingMatrix ζ t) : Measure ℝ) := by
  rw [squaredErrorSupervisedLimit_def]
  have hSymm : (supervisedLimitCouplingMatrix r ζ t).IsSymm :=
    supervisedLimitCouplingMatrix_def r ζ t ▸ isSymm_dreamingCouplingMatrix (N : ℝ) (r • ζ) t
  have hEq : supervisedLimitCouplingMatrix r ζ t =
      (1 + t) • ((0 : ℝ) • 1 + (r ^ 2) • basicHebbianMatrix ζ) *
        (1 + t • ((0 : ℝ) • 1 + (r ^ 2) • basicHebbianMatrix ζ))⁻¹ := by
    rw [zero_smul, zero_add, ← supervisedLimitHebbianMatrix_def]
    exact supervisedLimitCouplingMatrix_eq (NeZero.pos N) r ζ ht
  exact squaredErrorMatrix_affine_eq_integral ζ le_rfl (sq_nonneg r) ht hSymm hEq
    (measurable_supervisedEigenTransfer r t) fun x hx ↦ by
      simpa only [zero_add] using supervisedEigenTransfer_eigenvalueStream r ht hx

/-- Exact finite-`N` spectral-integral representation of `squaredErrorUnsupervisedLimit r ζ t` via
simultaneous diagonalization (`[NeZero N]`, `r ∈ [-1, 1]`, `0 ≤ t`). -/
theorem squaredErrorUnsupervisedLimit_eq_integral {P N : ℕ} [NeZero N] {r : ℝ}
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) (ζ : Matrix (Fin P) (Fin N) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    squaredErrorUnsupervisedLimit r ζ t =
      ∫ lam, (lam - unsupervisedEigenTransfer ((P : ℝ) / (N : ℝ)) r t lam) ^ 2
        ∂((basicCouplingMatrix ζ t).spectralMeasure
          (isHermitian_basicCouplingMatrix ζ t) : Measure ℝ) := by
  rw [squaredErrorUnsupervisedLimit_def]
  have hr2 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hPN : 0 ≤ (P : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg P) (Nat.cast_nonneg N)
  have hSymm : (unsupervisedLimitCouplingMatrix r ζ t).IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (isHermitian_unsupervisedLimitCouplingMatrix hr ζ ht).eq
  have hEq : unsupervisedLimitCouplingMatrix r ζ t =
      (1 + t) • (((P : ℝ) / (N : ℝ) * (1 - r ^ 2)) • 1 + (r ^ 2) • basicHebbianMatrix ζ) *
        (1 + t • (((P : ℝ) / (N : ℝ) * (1 - r ^ 2)) • 1 + (r ^ 2) • basicHebbianMatrix ζ))⁻¹ := by
    rw [← unsupervisedLimitHebbianMatrix_def, ← unsupervisedLimitCouplingMatrix_def]
  exact squaredErrorMatrix_affine_eq_integral ζ (mul_nonneg hPN hr2) (sq_nonneg r) ht hSymm hEq
    (measurable_unsupervisedEigenTransfer ((P : ℝ) / (N : ℝ)) r t) fun x hx ↦
      unsupervisedEigenTransfer_eigenvalueStream hPN hr ht hx

private lemma abs_integral_spectralMeasure_sub_le_of_compl_Icc_eq_zero {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) {R δ : ℝ}
    (hsupp : (A.spectralMeasure hA : Measure ℝ) (Set.Icc 0 R)ᶜ = 0)
    {f₁ f₂ : ℝ → ℝ} (hbound : ∀ x ∈ Set.Icc 0 R, |f₁ x - f₂ x| ≤ δ) :
    |∫ x, f₁ x ∂(A.spectralMeasure hA : Measure ℝ) -
      ∫ x, f₂ x ∂(A.spectralMeasure hA : Measure ℝ)| ≤ δ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hmem : ∀ i : Fin N, hA.eigenvalues i ∈ Set.Icc 0 R := fun i ↦ by
    by_contra hnot
    have hcompl : hA.eigenvalues i ∈ (Set.Icc 0 R)ᶜ := hnot
    rw [Matrix.spectralMeasure_apply A hA isClosed_Icc.measurableSet.compl, Fintype.card_fin]
      at hsupp
    have hsum_zero : ∑ j : Fin N, (Set.Icc 0 R)ᶜ.indicator (1 : ℝ → ℝ≥0∞) (hA.eigenvalues j) = 0 :=
      (mul_eq_zero.mp hsupp).resolve_left (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top N))
    have hi_zero := (Finset.sum_eq_zero_iff.mp hsum_zero) i (Finset.mem_univ i)
    simp [Set.indicator_of_mem hcompl] at hi_zero
  rw [Matrix.integral_spectralMeasure, Matrix.integral_spectralMeasure, Fintype.card_fin]
  simp only [smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib]
  calc |(N : ℝ)⁻¹ * ∑ i : Fin N, (f₁ (hA.eigenvalues i) - f₂ (hA.eigenvalues i))|
      = (N : ℝ)⁻¹ * |∑ i : Fin N, (f₁ (hA.eigenvalues i) - f₂ (hA.eigenvalues i))| := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |f₁ (hA.eigenvalues i) - f₂ (hA.eigenvalues i)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN_pos.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, δ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hbound _ (hmem i))
          (inv_nonneg.mpr hN_pos.le)
    _ = δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hN_pos.ne']

/-- Almost-sure thermodynamic-limit convergence of the infinite-sample supervised squared error to
`∫ lam, (lam - supervisedEigenTransfer r t lam)^2 ∂basicLimitingMeasure α t` (`0 ≤ t`). -/
theorem ae_tendsto_squaredErrorSupervisedLimit
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α)
    {ζ : ℕ × ℕ → Ω → ℝ} (hζ : IsIIDStandardRademacher ζ ν) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂ν, Tendsto
      (fun N : ℕ+ ↦ squaredErrorSupervisedLimit r (patternSlice (ζ · ω) (P N) N) t) atTop
      (𝓝 (∫ lam, (lam - supervisedEigenTransfer r t lam) ^ 2 ∂basicLimitingMeasure α t)) := by
  have hf : ContinuousOn (fun lam : ℝ ↦ (lam - supervisedEigenTransfer r t lam) ^ 2)
      {lam : ℝ | 0 ≤ lam ∧ 0 < 1 + t * (1 - lam)} :=
    (continuousOn_id.sub (continuousOn_supervisedEigenTransfer r ht)).pow 2
  filter_upwards [ae_tendsto_integral_spectralMeasure_basicCouplingMatrix hTDL hζ ht hf] with ω hω
  exact hω.congr fun N ↦ (squaredErrorSupervisedLimit_eq_integral r _ ht).symm

private lemma map_eigenvalueStream_compl_Icc_eq_zero {μ : Measure ℝ} {t u : ℝ} (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hμ : μ (Set.Icc 0 u)ᶜ = 0) :
    μ.map (eigenvalueStream t) (Set.Icc 0 (eigenvalueStream t u))ᶜ = 0 := by
  rw [Measure.map_apply (measurable_eigenvalueStream t) isClosed_Icc.measurableSet.compl]
  refine measure_mono_null (fun x hx ↦ ?_) hμ
  rw [Set.mem_preimage, Set.mem_compl_iff] at hx; rw [Set.mem_compl_iff]; intro hmem
  exact hx ⟨eigenvalueStream_nonneg ht hmem.1,
    (strictMonoOn_eigenvalueStream ht).monotoneOn hmem.1 hu hmem.2⟩

/-- Almost-sure thermodynamic-limit convergence of the infinite-sample unsupervised squared error
to `∫ lam, (lam - unsupervisedEigenTransfer α r t lam)^2 ∂basicLimitingMeasure α t` (`r ∈ [-1, 1]`,
`0 ≤ t`). -/
theorem ae_tendsto_squaredErrorUnsupervisedLimit
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α)
    {ζ : ℕ × ℕ → Ω → ℝ} (hζ : IsIIDStandardRademacher ζ ν)
    {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂ν, Tendsto
      (fun N : ℕ+ ↦ squaredErrorUnsupervisedLimit r (patternSlice (ζ · ω) (P N) N) t) atTop
      (𝓝 (∫ lam, (lam - unsupervisedEigenTransfer α r t lam) ^ 2 ∂basicLimitingMeasure α t)) := by
  obtain ⟨R₀, hR₀, hsupp₀⟩ :=
    exists_ae_eventually_basicHebbian_spectralMeasure_compl_Icc_eq_zero hTDL hζ
  set R := eigenvalueStream t R₀
  have hR_dom : 0 < 1 + t * (1 - R) := by
    rw [one_add_mul_one_sub_eigenvalueStream ht hR₀]; positivity
  let G : ℝ × ℝ → ℝ := fun p ↦ (p.2 - unsupervisedEigenTransfer p.1 r t p.2) ^ 2
  have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) R) :=
    (continuousOn_snd.sub ((continuousOn_uncurry_unsupervisedEigenTransfer hr ht).mono
      fun ⟨_, _⟩ ⟨⟨ha0, _⟩, ⟨hlam0, _⟩⟩ ↦ ⟨ha0, hlam0, by nlinarith⟩)).pow 2
  have hG_unif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG_cont
  have hpnat : Tendsto (fun N : ℕ+ ↦ (N : ℕ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      ⟨⟨max b 1, by positivity⟩, fun _ hN ↦ (le_max_left b 1).trans hN⟩
  have hrat : Tendsto (fun N : ℕ+ ↦ (P N : ℝ) / (N : ℝ)) atTop (𝓝 α) :=
    hTDL.tendsto_ratio.comp hpnat
  have hrat_mem : ∀ᶠ N : ℕ+ in atTop, (P N : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 2 := by
    filter_upwards [hrat.eventually (Iio_mem_nhds (show α < 2 by linarith [hTDL.alpha_le_one]))]
      with N hN using ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), hN.le⟩
  have hα_mem : α ∈ Set.Icc (0 : ℝ) 2 := ⟨hTDL.alpha_pos.le, by linarith [hTDL.alpha_le_one]⟩
  have hunif_ev : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ+ in atTop,
      ∀ lam ∈ Set.Icc 0 R, |G ((P N : ℝ) / (N : ℝ), lam) - G (α, lam)| ≤ δ := fun δ hδ ↦ by
    obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.mp hG_unif δ hδ
    filter_upwards [hrat_mem, (Metric.tendsto_nhds.mp hrat) η hη] with N hN_mem hN_dist lam hlam
    exact (Real.dist_eq _ _ ▸ huc _ ⟨hN_mem, hlam⟩ _ ⟨hα_mem, hlam⟩
      (by simpa [Prod.dist_eq] using hN_dist)).le
  have hsupp : ∀ᵐ ω ∂ν, ∀ᶠ N : ℕ+ in atTop,
      ((basicCouplingMatrix (patternSlice (ζ · ω) (P N) N) t).spectralMeasure
        (isHermitian_basicCouplingMatrix _ t) : Measure ℝ) (Set.Icc 0 R)ᶜ = 0 := by
    filter_upwards [hsupp₀] with ω hω
    filter_upwards [hω] with N hN
    rw [spectralMeasure_congr_eq (basicCouplingMatrix_def _ t) _
        (isHermitian_dreamingCouplingMatrix (N : ℝ) _ t),
      spectralMeasure_dreamingCouplingMatrix (Nat.cast_pos.mpr N.pos) ht _,
      spectralMeasure_congr_eq (basicHebbianMatrix_def _).symm _ (isHermitian_basicHebbianMatrix _)]
    exact map_eigenvalueStream_compl_Icc_eq_zero ht hR₀ hN
  have hf_α : ContinuousOn (fun lam : ℝ ↦ G (α, lam))
      {lam : ℝ | 0 ≤ lam ∧ 0 < 1 + t * (1 - lam)} :=
    (continuousOn_id.sub (continuousOn_unsupervisedEigenTransfer hTDL.alpha_pos.le hr ht)).pow 2
  filter_upwards [hsupp, ae_tendsto_integral_spectralMeasure_basicCouplingMatrix hTDL hζ ht hf_α]
    with ω hω_supp hω_int
  have hdiff_zero : Tendsto (fun N : ℕ+ ↦
      ∫ lam, G ((P N : ℝ) / (N : ℝ), lam) ∂((basicCouplingMatrix (patternSlice (ζ · ω) (P N) N)
        t).spectralMeasure (isHermitian_basicCouplingMatrix _ t) : Measure ℝ) -
      ∫ lam, G (α, lam) ∂((basicCouplingMatrix (patternSlice (ζ · ω) (P N) N)
        t).spectralMeasure (isHermitian_basicCouplingMatrix _ t) : Measure ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hω_supp, hunif_ev (ε / 2) (half_pos hε)] with N hN_supp hN_unif
    rw [Real.dist_eq, sub_zero]
    exact (abs_integral_spectralMeasure_sub_le_of_compl_Icc_eq_zero _ hN_supp
      hN_unif).trans_lt (half_lt_self hε)
  have hsum := hdiff_zero.add hω_int; rw [zero_add] at hsum
  exact hsum.congr fun N ↦ by
    rw [sub_add_cancel, ← squaredErrorUnsupervisedLimit_eq_integral hr _ ht]

private lemma continuous_rationalDreaming_affine {P N : ℕ} {δ c t : ℝ} (hδ : 0 ≤ δ) (hc : 0 ≤ c)
    (ht : 0 ≤ t) : Continuous (fun X : Matrix (Fin P) (Fin N) ℝ ↦
      (1 + t) • (δ • (1 : Matrix (Fin N) (Fin N) ℝ) + c • basicHebbianMatrix X) *
        (1 + t • (δ • (1 : Matrix (Fin N) (Fin N) ℝ) + c • basicHebbianMatrix X))⁻¹) := by
  let A : Matrix (Fin P) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ :=
    fun X ↦ δ • 1 + c • basicHebbianMatrix X
  have hA : Continuous A := by
    rw [show A = fun X ↦ δ • (1 : Matrix (Fin N) (Fin N) ℝ) + c • (1 / (N : ℝ)) • (Xᵀ * X) by
      ext X i j; simp [A, basicHebbianMatrix_def, hebbianCouplingMatrix_def]]
    exact continuous_const.add (((continuous_id.matrix_transpose.matrix_mul
      continuous_id).const_smul (1 / (N : ℝ))).const_smul c)
  have hB : Continuous (fun X ↦ (1 : Matrix (Fin N) (Fin N) ℝ) + t • A X) :=
    continuous_const.add (hA.const_smul t)
  have hinv : Continuous (fun X ↦ ((1 : Matrix (Fin N) (Fin N) ℝ) + t • A X)⁻¹) :=
    continuous_iff_continuousAt.mpr fun X ↦ hB.continuousAt.matrix_inv <| by
      have hpsdA : (A X).PosSemidef := (Matrix.PosSemidef.one.smul hδ).add
        (((basicHebbianMatrix_def X).symm ▸
          posSemidef_hebbianCouplingMatrix (Nat.cast_nonneg N) X).smul hc)
      exact ((Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.PosDef.one.add_posSemidef (hpsdA.smul ht)).isUnit).ne_zero
  exact (hA.const_smul (1 + t)).matrix_mul hinv

private lemma continuous_basicCouplingMatrix {P N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun X : Matrix (Fin P) (Fin N) ℝ ↦ basicCouplingMatrix X t) :=
  (continuous_rationalDreaming_affine (δ := 0) (c := 1) le_rfl zero_le_one ht).congr fun X ↦ by
    rw [zero_smul, zero_add, one_smul, basicCouplingMatrix_def, basicHebbianMatrix_def,
      dreamingCouplingMatrix_eq_hebbian_mul_inv (Nat.cast_pos.mpr hN) ht X]

private lemma aestronglyMeasurable_comp_patternSlice
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {P N : ℕ}
    {ζ : ℕ × ℕ → Ω → ℝ} (hζ : IsIIDStandardRademacher ζ ν)
    (F : Matrix (Fin P) (Fin N) ℝ → ℝ) (hF : Continuous F) :
    AEStronglyMeasurable (fun ω ↦ F (patternSlice (ζ · ω) P N)) ν := by
  have hslice_aem : AEMeasurable (fun ω (μ : Fin P) (i : Fin N) ↦ ζ (μ.val, i.val) ω) ν :=
    AEMeasurable.of_eval fun μ ↦ AEMeasurable.of_eval fun i ↦
      ((isIIDStandardRademacher_iff.mp hζ).2 (μ.val, i.val)).aemeasurable
  have hmat_cont : Continuous (fun X : Fin P → Fin N → ℝ ↦ F (Matrix.of X)) :=
    hF.comp (continuous_matrix fun μ i ↦ (continuous_apply i).comp (continuous_apply μ))
  rw [show (fun ω ↦ F (patternSlice (ζ · ω) P N)) =
      (fun X : Fin P → Fin N → ℝ ↦ F (Matrix.of X)) ∘
        fun ω (μ : Fin P) (i : Fin N) ↦ ζ (μ.val, i.val) ω from
    funext fun ω ↦ congrArg F (patternSlice_def (ζ · ω) P N)]
  exact (hmat_cont.measurable.comp_aemeasurable hslice_aem).aestronglyMeasurable

/-- Convergence in probability (`TendstoInMeasure`) of `squaredErrorSupervisedLimit` to
`∫ lam, (lam - supervisedEigenTransfer r t lam)^2 ∂basicLimitingMeasure α t` in the thermodynamic
limit (`0 ≤ t`). -/
theorem tendstoInMeasure_squaredErrorSupervisedLimit
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α)
    {ζ : ℕ × ℕ → Ω → ℝ} (hζ : IsIIDStandardRademacher ζ ν) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    TendstoInMeasure ν
      (fun (N : ℕ+) ω ↦ squaredErrorSupervisedLimit r (patternSlice (ζ · ω) (P N) N) t) atTop
      (fun _ ↦ ∫ lam, (lam - supervisedEigenTransfer r t lam) ^ 2 ∂basicLimitingMeasure α t) := by
  have hae := ae_tendsto_squaredErrorSupervisedLimit hTDL hζ r ht
  have hf_meas : ∀ N : ℕ+, AEStronglyMeasurable
      (fun ω ↦ squaredErrorSupervisedLimit r (patternSlice (ζ · ω) (P N) N) t) ν := fun N ↦ by
    refine aestronglyMeasurable_comp_patternSlice hζ
      (fun X ↦ squaredErrorSupervisedLimit r X t) ?_
    have hemp : Continuous (fun X : Matrix (Fin (P N)) (Fin N) ℝ ↦
        supervisedLimitCouplingMatrix r X t) :=
      (continuous_rationalDreaming_affine (δ := 0) (c := r ^ 2) le_rfl (sq_nonneg r) ht).congr
        fun X ↦ by rw [zero_smul, zero_add, ← supervisedLimitHebbianMatrix_def,
          ← supervisedLimitCouplingMatrix_eq N.pos r X ht]
    simp_rw [squaredErrorSupervisedLimit_def]
    exact continuous_squaredErrorMatrix_comp (continuous_basicCouplingMatrix N.pos ht) hemp
  exact fun ε hε ↦ tendsto_iff_seq_tendsto.mpr fun s hs ↦
    tendstoInMeasure_of_tendsto_ae (fun n ↦ hf_meas (s n)) (hae.mono fun _ hω ↦ hω.comp hs) ε hε

/-- Convergence in probability (`TendstoInMeasure`) of `squaredErrorUnsupervisedLimit` to
`∫ lam, (lam - unsupervisedEigenTransfer α r t lam)^2 ∂basicLimitingMeasure α t` in the
thermodynamic limit (`r ∈ [-1, 1]`, `0 ≤ t`). -/
theorem tendstoInMeasure_squaredErrorUnsupervisedLimit
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α)
    {ζ : ℕ × ℕ → Ω → ℝ} (hζ : IsIIDStandardRademacher ζ ν)
    {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    TendstoInMeasure ν
      (fun (N : ℕ+) ω ↦ squaredErrorUnsupervisedLimit r (patternSlice (ζ · ω) (P N) N) t) atTop
      (fun _ ↦
        ∫ lam, (lam - unsupervisedEigenTransfer α r t lam) ^ 2 ∂basicLimitingMeasure α t) := by
  have hae := ae_tendsto_squaredErrorUnsupervisedLimit hTDL hζ hr ht
  have hr2 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hf_meas : ∀ N : ℕ+, AEStronglyMeasurable
      (fun ω ↦ squaredErrorUnsupervisedLimit r (patternSlice (ζ · ω) (P N) N) t) ν := fun N ↦ by
    refine aestronglyMeasurable_comp_patternSlice hζ
      (fun X ↦ squaredErrorUnsupervisedLimit r X t) ?_
    have hδ_nn : 0 ≤ (P N : ℝ) / (N : ℝ) * (1 - r ^ 2) :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hr2
    have hemp : Continuous (fun X : Matrix (Fin (P N)) (Fin N) ℝ ↦
        unsupervisedLimitCouplingMatrix r X t) :=
      (continuous_rationalDreaming_affine hδ_nn (sq_nonneg r) ht).congr fun X ↦ by
        rw [← unsupervisedLimitHebbianMatrix_def, ← unsupervisedLimitCouplingMatrix_def]
    simp_rw [squaredErrorUnsupervisedLimit_def]
    exact continuous_squaredErrorMatrix_comp (continuous_basicCouplingMatrix N.pos ht) hemp
  exact fun ε hε ↦ tendsto_iff_seq_tendsto.mpr fun s hs ↦
    tendstoInMeasure_of_tendsto_ae (fun n ↦ hf_meas (s n)) (hae.mono fun _ hω ↦ hω.comp hs) ε hε

/-! ### Peak-bulk decompositions (Remark 4) and `r = 1` boundary -/

private lemma integrable_dreamingBulkMeasure_of_continuousOn {α t : ℝ} (hα0 : 0 ≤ α)
    (ht : 0 ≤ t) {f : ℝ → ℝ}
    (hf : ContinuousOn f {lam : ℝ | 0 ≤ lam ∧ 0 < 1 + t * (1 - lam)}) :
    Integrable f (dreamingBulkMeasure α 1 0 t) := by
  have _ : IsProbabilityMeasure (dreamingBulkMeasure α 1 0 t) :=
    isProbabilityMeasure_dreamingBulkMeasure hα0 1 0 t
  set u := marchenkoPasturUpperEdge α
  have hu : 0 ≤ u := (marchenkoPasturLowerEdge_nonneg α).trans
    (marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge α)
  set R := eigenvalueStream t u
  have hR : 0 ≤ R := eigenvalueStream_nonneg ht hu
  have hsupp : dreamingBulkMeasure α 1 0 t (Set.Icc 0 R)ᶜ = 0 := by
    rw [dreamingBulkMeasure_def, shiftedMPMeasure_one_zero]
    exact map_eigenvalueStream_compl_Icc_eq_zero ht hu (marchenkoPasturMeasure_compl_Icc_eq_zero α)
  have hdom : Set.Icc 0 R ⊆ {lam : ℝ | 0 ≤ lam ∧ 0 < 1 + t * (1 - lam)} := fun lam ⟨h0, hle⟩ ↦ by
    have hpos : 0 < 1 + t * (1 - R) := by
      rw [one_add_mul_one_sub_eigenvalueStream ht hu]; positivity
    exact ⟨h0, by nlinarith⟩
  let clamp : ℝ → ℝ := fun x ↦ max 0 (min R x)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ x : ℝ, clamp x ∈ Set.Icc 0 R := fun x ↦
    ⟨le_max_left _ _, max_le hR (min_le_left _ _)⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn (hf.mono hdom).norm).bddAbove
  have hg_int : Integrable (fun x ↦ f (clamp x)) (dreamingBulkMeasure α 1 0 t) :=
    Integrable.of_bound ((hf.mono hdom).comp_continuous hclamp_cont hclamp_mem).aestronglyMeasurable
      C (Filter.Eventually.of_forall fun x ↦ hC ⟨clamp x, hclamp_mem x, rfl⟩)
  refine hg_int.congr ((ae_iff.mpr hsupp).mono fun x hx ↦ ?_)
  change f (max 0 (min R x)) = f x; rw [min_eq_right hx.2, max_eq_right hx.1]

private lemma integral_basicLimitingMeasure_eq_peak_add_bulk {α t : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (ht : 0 ≤ t) {f : ℝ → ℝ}
    (hf : ContinuousOn f {lam : ℝ | 0 ≤ lam ∧ 0 < 1 + t * (1 - lam)}) :
    ∫ lam, f lam ∂basicLimitingMeasure α t =
      (1 - α) * f 0 + α * ∫ lam, f lam ∂dreamingBulkMeasure α 1 0 t := by
  have hint_bulk := integrable_dreamingBulkMeasure_of_continuousOn hα0 ht hf
  have hint_dirac : Integrable f (Measure.dirac 0) := integrable_dirac (by simp [eNorm_lt_top])
  rw [basicLimitingMeasure_def, limitingDreamingMeasure_eq_peak_add_bulk,
    eigenvalueStream_zero_right,
    integral_add_measure (hint_dirac.smul_measure ENNReal.ofReal_ne_top)
      (hint_bulk.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hα1), ENNReal.toReal_ofReal hα0]

/-- Bulk reduction of the thermodynamic-limit supervised squared error (`0 ≤ α ≤ 1`, `0 ≤ t`):
the zero-eigenvalue atom `(1 - α) δ_0` contributes `0` because `f^s_{r, t}(0) = 0`. -/
theorem limitingSupervisedSquaredError_eq_bulk {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (r : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ lam, (lam - supervisedEigenTransfer r t lam) ^ 2 ∂basicLimitingMeasure α t =
      α * ∫ lam, (lam - supervisedEigenTransfer r t lam) ^ 2 ∂dreamingBulkMeasure α 1 0 t := by
  have hf : ContinuousOn (fun lam : ℝ ↦ (lam - supervisedEigenTransfer r t lam) ^ 2)
      {lam : ℝ | 0 ≤ lam ∧ 0 < 1 + t * (1 - lam)} :=
    (continuousOn_id.sub (continuousOn_supervisedEigenTransfer r ht)).pow 2
  rw [integral_basicLimitingMeasure_eq_peak_add_bulk hα0 hα1 ht hf]; simp

/-- Peak-plus-bulk decomposition of the thermodynamic-limit unsupervised squared error
(`0 ≤ α ≤ 1`, `r ∈ [-1, 1]`, `0 ≤ t`). -/
theorem limitingUnsupervisedSquaredError_eq_peak_add_bulk {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    ∫ lam, (lam - unsupervisedEigenTransfer α r t lam) ^ 2 ∂basicLimitingMeasure α t =
      (1 - α) * ((α * (r ^ 2 - 1) * (t + 1)) / (α * (r ^ 2 - 1) * t - 1)) ^ 2 +
        α * ∫ lam, (lam - unsupervisedEigenTransfer α r t lam) ^ 2
          ∂dreamingBulkMeasure α 1 0 t := by
  have hf : ContinuousOn (fun lam : ℝ ↦ (lam - unsupervisedEigenTransfer α r t lam) ^ 2)
      {lam : ℝ | 0 ≤ lam ∧ 0 < 1 + t * (1 - lam)} :=
    (continuousOn_id.sub (continuousOn_unsupervisedEigenTransfer hα0 hr ht)).pow 2
  have ht1 : t + 1 ≠ 0 := by linarith
  rw [integral_basicLimitingMeasure_eq_peak_add_bulk hα0 hα1 ht hf,
    unsupervisedEigenTransfer_zero_lam α r ht1, zero_sub, neg_sq]

@[simp] theorem limitingSupervisedSquaredError_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ lam, (lam - supervisedEigenTransfer 1 t lam) ^ 2 ∂basicLimitingMeasure α t = 0 := by
  have ht1 : t + 1 ≠ 0 := by linarith
  rw [limitingSupervisedSquaredError_eq_bulk hα0 hα1 1 ht]; simp [supervisedEigenTransfer_one_r ht1]

@[simp] theorem limitingUnsupervisedSquaredError_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ lam, (lam - unsupervisedEigenTransfer α 1 t lam) ^ 2 ∂basicLimitingMeasure α t = 0 := by
  have ht1 : t + 1 ≠ 0 := by linarith
  rw [limitingUnsupervisedSquaredError_eq_peak_add_bulk hα0 hα1 ⟨by norm_num, by norm_num⟩ ht]
  simp [unsupervisedEigenTransfer_one_r α ht1]

end Papers.arxiv_2401_16114
