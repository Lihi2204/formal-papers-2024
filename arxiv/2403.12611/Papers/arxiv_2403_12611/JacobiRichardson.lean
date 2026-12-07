module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Yannick Riebe, "MOCCA: A
   Fast Algorithm for Parallel MRI Reconstruction Using Model Based Coil Calibration",
   arXiv:2403.12611 (v2), https://arxiv.org/abs/2403.12611. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2403_12611.MoccaAndSense

/-!
# Weighted Jacobi-Richardson Iteration, Matrix Setup, and Spectral Bounds

Iterative solution of the regularized parallel MRI SENSE normal equations on centered 2D grids:
coupled $k$-space and image-domain updates (`wjrInitData`, `wjrInitImage`, `wjrStepData`,
`wjrStepImage`, `wjrIter`), $\beta = 0$ alternating-projection identities, blind-coil vanishing,
scaled matrix $\mathbf{Q}$ (`wjrScaledMatrix`) and iteration matrix $\mathbf{I} - \mathbf{Q}$
(`wjrIterMatrix`), stationary affine recurrence, full-sampling collapse, and eigenvalue bounds
in $[\beta / N^2, 1 + \beta / N^2]$ and $[-\beta / N^2, 1 - \beta / N^2]$. Convergence of
`wjrIter` is proved in `Papers.«arxiv-2403.12611».JacobiRichardsonConvergence`.

## Main declarations

- `Papers.«arxiv-2403.12611».wjrInitData`, `Papers.«arxiv-2403.12611».wjrInitImage`,
  `Papers.«arxiv-2403.12611».wjrStepData`, `Papers.«arxiv-2403.12611».wjrStepData_zero_compl`,
  `Papers.«arxiv-2403.12611».wjrStepData_zero_samplingProj`,
  `Papers.«arxiv-2403.12611».wjrStepImage`, `Papers.«arxiv-2403.12611».wjrIter`.
- `Papers.«arxiv-2403.12611».wjrScaledMatrix`, `Papers.«arxiv-2403.12611».wjrIterMatrix`,
  `Papers.«arxiv-2403.12611».wjrIter_succ_eq_iterMatrix`,
  `Papers.«arxiv-2403.12611».wjrIter_univ_zero`,
  `Papers.«arxiv-2403.12611».eigenvalues_wjrScaledMatrix_ge`,
  `Papers.«arxiv-2403.12611».eigenvalues_wjrScaledMatrix_le`,
  `Papers.«arxiv-2403.12611».eigenvalues_wjrIterMatrix_ge`,
  `Papers.«arxiv-2403.12611».eigenvalues_wjrIterMatrix_le`.

## Source correspondence

- `Parallel-MRItrig_new.tex` Section 3.1 (`\label{sec:Mocca}`), Remark 3.3 item 4: full-sampling
  reduction $\sum_j (\mathbf{B}^{(j)})^* \mathbf{B}^{(j)} = N^2 \mathbf{I}_{N^2}$ and one-step
  recovery.
- `Parallel-MRItrig_new.tex` Section 3.3.1 (`\label{sec:WJR}`), Algorithm 3.4 (`\label{alg3}`),
  and Remark 3.5: weighted Jacobi-Richardson iteration and $\beta = 0$ alternating projections.
- `Parallel-MRItrig_new.tex` Section 4.2 (`\label{sec:ana2}`), equations (`\label{eigab}`),
  (`\label{iteration}`): Rayleigh-quotient and eigenvalue bounds and stationary recurrence.
-/

public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2403_12611

/-! ### 1. Weighted Jacobi-Richardson Iteration -/

section WJRAlgorithm

/-- Initial projected $k$-space data vector $\mathbf{y}_0^{(j)} = \mathcal{P} \mathbf{y}^{(j)}$
for coil channel $j$. -/
noncomputable def wjrInitData {N Nc : ℕ} (ΛP : Finset (Grid2D N))
    (yP : Fin Nc → Grid2D N → ℂ) (j : Fin Nc) : Grid2D N → ℂ :=
  samplingProj ΛP *ᵥ yP j
lemma wjrInitData_def {N Nc : ℕ} (ΛP : Finset (Grid2D N))
    (yP : Fin Nc → Grid2D N → ℂ) (j : Fin Nc) :
    wjrInitData ΛP yP j = samplingProj ΛP *ᵥ yP j := by rfl
@[simp, grind =] lemma wjrInitData_apply {N Nc : ℕ} (ΛP : Finset (Grid2D N))
    (yP : Fin Nc → Grid2D N → ℂ) (j : Fin Nc) (ν : Grid2D N) :
    wjrInitData ΛP yP j ν = if ν ∈ ΛP then yP j ν else 0 := by
  rw [wjrInitData_def, samplingProj_mulVec_apply]

/-- Projecting the input $k$-space data onto `ΛP` leaves `wjrInitData` unchanged. -/
theorem wjrInitData_samplingProj {N Nc : ℕ} (ΛP : Finset (Grid2D N))
    (y : Fin Nc → Grid2D N → ℂ) (j : Fin Nc) :
    wjrInitData ΛP (fun k ↦ samplingProj ΛP *ᵥ y k) j = wjrInitData ΛP y j := by
  rw [wjrInitData_def, wjrInitData_def, samplingProj_mulVec_idem]

/-- Initial magnetization image iterate
$\tilde{\mathbf{m}}_0 = \sum_{j=0}^{N_c-1} \overline{\tilde{\mathbf{s}}^{(j)}} \circ
(\mathcal{F}^{-1} \mathbf{y}_0^{(j)})$. -/
noncomputable def wjrInitImage {N Nc : ℕ} (ΛP : Finset (Grid2D N))
    (sTil yP : Fin Nc → Grid2D N → ℂ) : Grid2D N → ℂ :=
  ∑ j : Fin Nc, star (sTil j) * (centeredIDFT2D N *ᵥ wjrInitData ΛP yP j)
lemma wjrInitImage_def {N Nc : ℕ} (ΛP : Finset (Grid2D N))
    (sTil yP : Fin Nc → Grid2D N → ℂ) :
    wjrInitImage ΛP sTil yP =
      ∑ j : Fin Nc, star (sTil j) * (centeredIDFT2D N *ᵥ wjrInitData ΛP yP j) := by rfl
@[simp, grind =] lemma wjrInitImage_apply {N Nc : ℕ} (ΛP : Finset (Grid2D N))
    (sTil yP : Fin Nc → Grid2D N → ℂ) (n : Grid2D N) :
    wjrInitImage ΛP sTil yP n =
      ∑ j : Fin Nc, star (sTil j n) * (centeredIDFT2D N *ᵥ wjrInitData ΛP yP j) n := by
  simp [wjrInitImage_def]

/-- Projecting the input $k$-space data onto `ΛP` leaves `wjrInitImage` unchanged. -/
theorem wjrInitImage_samplingProj {N Nc : ℕ} (ΛP : Finset (Grid2D N))
    (sTil y : Fin Nc → Grid2D N → ℂ) :
    wjrInitImage ΛP sTil (fun j ↦ samplingProj ΛP *ᵥ y j) = wjrInitImage ΛP sTil y := by
  simp_rw [wjrInitImage_def, wjrInitData_samplingProj]

/-- Updated $k$-space data approximation
$\mathbf{y}_{\kappa + 1}^{(j)} = ((1 - \beta / N^2) \mathbf{I} - \mathcal{P})
\mathcal{F}(\tilde{\mathbf{s}}^{(j)} \circ \tilde{\mathbf{m}}_\kappa) + \mathbf{y}_0^{(j)}$
for coil channel $j$. -/
noncomputable def wjrStepData {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil yP : Fin Nc → Grid2D N → ℂ) (mκ : Grid2D N → ℂ) (j : Fin Nc) : Grid2D N → ℂ :=
  (((1 - β / (N : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Grid2D N) (Grid2D N) ℂ) - samplingProj ΛP) *ᵥ
    (centeredDFT2D N *ᵥ (sTil j * mκ)) + wjrInitData ΛP yP j
lemma wjrStepData_def {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil yP : Fin Nc → Grid2D N → ℂ) (mκ : Grid2D N → ℂ) (j : Fin Nc) :
    wjrStepData β ΛP sTil yP mκ j =
      (((1 - β / (N : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Grid2D N) (Grid2D N) ℂ) -
        samplingProj ΛP) *ᵥ (centeredDFT2D N *ᵥ (sTil j * mκ)) + wjrInitData ΛP yP j := by rfl
lemma wjrStepData_eq_sub_add {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil yP : Fin Nc → Grid2D N → ℂ) (mκ : Grid2D N → ℂ) (j : Fin Nc) :
    wjrStepData β ΛP sTil yP mκ j =
      ((1 - β / (N : ℝ) ^ 2 : ℝ) : ℂ) • (centeredDFT2D N *ᵥ (sTil j * mκ)) -
        samplingProj ΛP *ᵥ (centeredDFT2D N *ᵥ (sTil j * mκ)) + wjrInitData ΛP yP j := by
  rw [wjrStepData_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
@[simp, grind =] lemma wjrStepData_apply {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil yP : Fin Nc → Grid2D N → ℂ) (mκ : Grid2D N → ℂ) (j : Fin Nc) (ν : Grid2D N) :
    wjrStepData β ΛP sTil yP mκ j ν =
      if ν ∈ ΛP then
        -((β : ℂ) / (N : ℂ) ^ 2) * (centeredDFT2D N *ᵥ (sTil j * mκ)) ν + yP j ν
      else
        (1 - (β : ℂ) / (N : ℂ) ^ 2) * (centeredDFT2D N *ᵥ (sTil j * mκ)) ν := by
  have h := congrFun (wjrStepData_eq_sub_add β ΛP sTil yP mκ j) ν
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    samplingProj_mulVec_apply, wjrInitData_apply] at h
  rw [h]; by_cases hν : ν ∈ ΛP
  · simp only [hν, ↓reduceIte]; push_cast; ring
  · simp only [hν, ↓reduceIte, sub_zero, add_zero]; push_cast; rfl

/-- For $\beta = 0$, `wjrStepData` preserves the acquired $k$-space measurement at every
sampled index $\nu \in \Lambda_{\mathcal P}$. -/
theorem wjrStepData_zero_of_mem {N Nc : ℕ} {ΛP : Finset (Grid2D N)}
    (sTil yP : Fin Nc → Grid2D N → ℂ) (mκ : Grid2D N → ℂ) (j : Fin Nc)
    {ν : Grid2D N} (hν : ν ∈ ΛP) :
    wjrStepData 0 ΛP sTil yP mκ j ν = yP j ν := by simp [hν]

/-- For $\beta = 0$, `wjrStepData` fills every unacquired $k$-space index
$\nu \notin \Lambda_{\mathcal P}$ with the synthesized Fourier coefficient
$(\mathcal{F}(\tilde{\mathbf{s}}^{(j)} \circ \tilde{\mathbf{m}}_\kappa))_\nu$. -/
theorem wjrStepData_zero_of_notMem {N Nc : ℕ} {ΛP : Finset (Grid2D N)}
    (sTil yP : Fin Nc → Grid2D N → ℂ) (mκ : Grid2D N → ℂ) (j : Fin Nc)
    {ν : Grid2D N} (hν : ν ∉ ΛP) :
    wjrStepData 0 ΛP sTil yP mκ j ν = (centeredDFT2D N *ᵥ (sTil j * mκ)) ν := by simp [hν]

/-- For $\beta = 0$, the acquired $k$-space projection $\mathcal{P} \mathbf{y}_{\kappa + 1}^{(j)}$
coincides with the measured data $\mathcal{P} \mathbf{y}^{(j)}$. -/
theorem wjrStepData_zero_samplingProj {N Nc : ℕ} (ΛP : Finset (Grid2D N))
    (sTil yP : Fin Nc → Grid2D N → ℂ) (mκ : Grid2D N → ℂ) (j : Fin Nc) :
    samplingProj ΛP *ᵥ wjrStepData 0 ΛP sTil yP mκ j = samplingProj ΛP *ᵥ yP j := by
  funext ν; rw [samplingProj_mulVec_apply, samplingProj_mulVec_apply]
  by_cases hν : ν ∈ ΛP <;> simp [hν]

/-- For $\beta = 0$, $(\mathbf{I} - \mathcal{P}) \mathbf{y}_{\kappa + 1}^{(j)}$ coincides with
$(\mathbf{I} - \mathcal{P})
\mathcal{F}(\tilde{\mathbf{s}}^{(j)} \circ \tilde{\mathbf{m}}_\kappa)$. -/
theorem wjrStepData_zero_compl {N Nc : ℕ} (ΛP : Finset (Grid2D N))
    (sTil yP : Fin Nc → Grid2D N → ℂ) (mκ : Grid2D N → ℂ) (j : Fin Nc) :
    (1 - samplingProj ΛP) *ᵥ wjrStepData 0 ΛP sTil yP mκ j =
      (1 - samplingProj ΛP) *ᵥ (centeredDFT2D N *ᵥ (sTil j * mκ)) := by
  funext ν
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, samplingProj_mulVec_apply]
  by_cases hν : ν ∈ ΛP <;> simp [hν]

/-- Projecting the input $k$-space data onto `ΛP` leaves `wjrStepData` unchanged. -/
theorem wjrStepData_samplingProj {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil y : Fin Nc → Grid2D N → ℂ) (mκ : Grid2D N → ℂ) (j : Fin Nc) :
    wjrStepData β ΛP sTil (fun k ↦ samplingProj ΛP *ᵥ y k) mκ j =
      wjrStepData β ΛP sTil y mκ j := by
  rw [wjrStepData_def, wjrStepData_def, wjrInitData_samplingProj]

/-- Single image-domain WJR update step
$\tilde{\mathbf{m}}_{\kappa + 1} = \sum_j \overline{\tilde{\mathbf{s}}^{(j)}} \circ
(\mathcal{F}^{-1} \mathbf{y}_{\kappa + 1}^{(j)})$. -/
noncomputable def wjrStepImage {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil yP : Fin Nc → Grid2D N → ℂ) (mκ : Grid2D N → ℂ) : Grid2D N → ℂ :=
  ∑ j : Fin Nc, star (sTil j) * (centeredIDFT2D N *ᵥ wjrStepData β ΛP sTil yP mκ j)
lemma wjrStepImage_def {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil yP : Fin Nc → Grid2D N → ℂ) (mκ : Grid2D N → ℂ) :
    wjrStepImage β ΛP sTil yP mκ =
      ∑ j : Fin Nc, star (sTil j) * (centeredIDFT2D N *ᵥ wjrStepData β ΛP sTil yP mκ j) := by rfl
@[simp, grind =] lemma wjrStepImage_apply {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil yP : Fin Nc → Grid2D N → ℂ) (mκ : Grid2D N → ℂ) (n : Grid2D N) :
    wjrStepImage β ΛP sTil yP mκ n =
      ∑ j : Fin Nc, star (sTil j n) * (centeredIDFT2D N *ᵥ wjrStepData β ΛP sTil yP mκ j) n := by
  simp [wjrStepImage_def]

/-- Projecting the input $k$-space data onto `ΛP` leaves `wjrStepImage` unchanged. -/
theorem wjrStepImage_samplingProj {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil y : Fin Nc → Grid2D N → ℂ) (mκ : Grid2D N → ℂ) :
    wjrStepImage β ΛP sTil (fun j ↦ samplingProj ΛP *ᵥ y j) mκ = wjrStepImage β ΛP sTil y mκ := by
  simp_rw [wjrStepImage_def, wjrStepData_samplingProj]

/-- Sequence of magnetization image iterates $(\tilde{\mathbf{m}}_\kappa)_{\kappa \in \mathbb{N}}$
generated by WJR. -/
noncomputable def wjrIter {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil yP : Fin Nc → Grid2D N → ℂ) : ℕ → (Grid2D N → ℂ)
  | 0 => wjrInitImage ΛP sTil yP
  | κ + 1 => wjrStepImage β ΛP sTil yP (wjrIter β ΛP sTil yP κ)
lemma wjrIter_def {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil yP : Fin Nc → Grid2D N → ℂ) (κ : ℕ) :
    wjrIter β ΛP sTil yP κ = (wjrStepImage β ΛP sTil yP)^[κ] (wjrInitImage ΛP sTil yP) := by
  induction κ with | zero => rfl | succ κ ih => rw [Function.iterate_succ_apply', ← ih]; rfl
@[simp, grind =] lemma wjrIter_zero {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil yP : Fin Nc → Grid2D N → ℂ) : wjrIter β ΛP sTil yP 0 = wjrInitImage ΛP sTil yP := by rfl
@[simp, grind =] lemma wjrIter_succ {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil yP : Fin Nc → Grid2D N → ℂ) (κ : ℕ) :
    wjrIter β ΛP sTil yP (κ + 1) = wjrStepImage β ΛP sTil yP (wjrIter β ΛP sTil yP κ) := by rfl

/-- The WJR iterate sequence depends on `y` only through its subsampled projection
`fun j ↦ samplingProj ΛP *ᵥ y j`. -/
theorem wjrIter_samplingProj {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil y : Fin Nc → Grid2D N → ℂ) :
    wjrIter β ΛP sTil (fun j ↦ samplingProj ΛP *ᵥ y j) = wjrIter β ΛP sTil y := by
  funext κ; induction κ with
  | zero => exact wjrInitImage_samplingProj ΛP sTil y
  | succ κ ih => rw [wjrIter_succ, wjrIter_succ, wjrStepImage_samplingProj, ih]

/-- Two $k$-space data families with identical projections on `ΛP` produce identical WJR
iterates. -/
theorem wjrIter_congr_samplingProj {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) {y₁ y₂ : Fin Nc → Grid2D N → ℂ}
    (hy : ∀ j, samplingProj ΛP *ᵥ y₁ j = samplingProj ΛP *ᵥ y₂ j) :
    wjrIter β ΛP sTil y₁ = wjrIter β ΛP sTil y₂ := by
  rw [← wjrIter_samplingProj β ΛP sTil y₁, ← wjrIter_samplingProj β ΛP sTil y₂, funext hy]

/-- At any pixel $n$ where all sensitivity profiles `sTil j n` vanish, every weighted
Jacobi-Richardson iterate vanishes. -/
theorem wjrIter_apply_eq_zero_of_sTil_eq_zero {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil yP : Fin Nc → Grid2D N → ℂ) {n : Grid2D N}
    (hn : ∀ j : Fin Nc, sTil j n = 0) (κ : ℕ) : wjrIter β ΛP sTil yP κ n = 0 := by
  cases κ <;> simp [hn]

/-- On $\Lambda_0 = \{n \mid \mathrm{coilSumSq}\, s\, n = 0\}$, every WJR iterate with
`normCoilSensitivity 0 s` vanishes. -/
theorem wjrIter_apply_eq_zero_of_coilSumSq_eq_zero {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (s yP : Fin Nc → Grid2D N → ℂ) {n : Grid2D N} (hn : coilSumSq s n = 0) (κ : ℕ) :
    wjrIter β ΛP (normCoilSensitivity 0 s) yP κ n = 0 :=
  wjrIter_apply_eq_zero_of_sTil_eq_zero β ΛP (normCoilSensitivity 0 s) yP
    (fun j ↦ normCoilSensitivity_of_le j hn.le) κ

end WJRAlgorithm

/-! ### 2. Scaled System Matrix, Iteration Matrix, Recurrence, and Eigenvalue Bounds -/

section WJRMatricesAndSpectrum

/-- Scaled regularized SENSE normal matrix
$\mathbf{Q} = \frac{1}{N^2} (\beta \mathbf{I} + \sum_{j=0}^{N_c-1} (\mathbf{B}^{(j)})^*
\mathbf{B}^{(j)})$. -/
noncomputable def wjrScaledMatrix {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) : Matrix (Grid2D N) (Grid2D N) ℂ :=
  (((N : ℂ) ^ 2)⁻¹) • senseRegMatrix β ΛP sTil
lemma wjrScaledMatrix_def {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) :
    wjrScaledMatrix β ΛP sTil = (((N : ℂ) ^ 2)⁻¹) • senseRegMatrix β ΛP sTil := by rfl
@[simp, grind =] lemma wjrScaledMatrix_apply {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) (m n : Grid2D N) :
    wjrScaledMatrix β ΛP sTil m n = (((N : ℂ) ^ 2)⁻¹) * senseRegMatrix β ΛP sTil m n := by rfl

/-- At $\beta = 0$, `wjrScaledMatrix 0 ΛP sTil` equals $\frac{1}{N^2}$ times the unregularized
SENSE normal matrix. -/
theorem wjrScaledMatrix_zero {N Nc : ℕ} (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) :
    wjrScaledMatrix 0 ΛP sTil = (((N : ℂ) ^ 2)⁻¹) • senseNormalMatrix ΛP sTil := by
  rw [wjrScaledMatrix_def, senseRegMatrix_zero]

/-- Decomposition $\mathbf{Q}_\beta = \frac{\beta}{N^2} \mathbf{I} + \mathbf{Q}_0$. -/
theorem wjrScaledMatrix_eq_add {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) :
    wjrScaledMatrix β ΛP sTil =
      ((β / (N : ℝ) ^ 2 : ℝ) : ℂ) • 1 + wjrScaledMatrix 0 ΛP sTil := by
  rw [wjrScaledMatrix_def, senseRegMatrix_def, smul_add, smul_smul, ← wjrScaledMatrix_zero]
  congr 2; push_cast; ring

/-- Iteration matrix $\mathbf{I} - \mathbf{Q}$ of the weighted Jacobi-Richardson method. -/
noncomputable def wjrIterMatrix {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) : Matrix (Grid2D N) (Grid2D N) ℂ :=
  1 - wjrScaledMatrix β ΛP sTil
lemma wjrIterMatrix_def {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) :
    wjrIterMatrix β ΛP sTil = 1 - wjrScaledMatrix β ΛP sTil := by rfl
@[simp, grind =] lemma wjrIterMatrix_apply {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) (m n : Grid2D N) :
    wjrIterMatrix β ΛP sTil m n =
      (if m = n then 1 else 0) - (((N : ℂ) ^ 2)⁻¹) * senseRegMatrix β ΛP sTil m n := by
  simp [wjrIterMatrix_def, Matrix.one_apply]

/-- Decomposition $\mathbf{I} - \mathbf{Q}_\beta = (1 - \frac{\beta}{N^2}) \mathbf{I} -
\mathbf{Q}_0$. -/
theorem wjrIterMatrix_eq_sub {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) :
    wjrIterMatrix β ΛP sTil =
      ((1 - β / (N : ℝ) ^ 2 : ℝ) : ℂ) • 1 - wjrScaledMatrix 0 ΛP sTil := by
  rw [wjrIterMatrix_def, wjrScaledMatrix_eq_add, sub_add_eq_sub_sub]
  congr 1; ext m n; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring

/-- The initial WJR image iterate equals $\frac{1}{N^2}$ times the SENSE right-hand side
vector. -/
theorem wjrInitImage_eq_smul_senseRHS {N Nc : ℕ} [NeZero N] (ΛP : Finset (Grid2D N))
    (sTil yP : Fin Nc → Grid2D N → ℂ) :
    wjrInitImage ΛP sTil yP = (((N : ℂ) ^ 2)⁻¹) • senseRHS ΛP sTil yP := by
  have hN2 : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [senseRHS_eq_smul_sum_idft, smul_smul, inv_mul_cancel₀ hN2, one_smul, wjrInitImage_def]
  simp_rw [wjrInitData_def]

private lemma sum_star_mul_self_eq_coilSumSq {N Nc : ℕ}
    (sTil : Fin Nc → Grid2D N → ℂ) (mκ : Grid2D N → ℂ) :
    (∑ j : Fin Nc, star (sTil j) * (sTil j * mκ)) =
      (fun n ↦ (coilSumSq sTil n : ℂ)) * mκ := by
  funext n
  simp only [Finset.sum_apply, Pi.mul_apply, Pi.star_apply, coilSumSq_def, Complex.ofReal_sum]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc]; congr 1; rw [RCLike.star_def, RCLike.conj_mul]
  exact (Complex.ofReal_pow _ 2).symm

/-- Exact image-domain update identity for arbitrary sensitivities `sTil` and iterate `mκ`. -/
theorem wjrStepImage_eq_coilSumSq_sub_scaledMatrix {N Nc : ℕ} [NeZero N] (β : ℝ)
    (ΛP : Finset (Grid2D N)) (sTil yP : Fin Nc → Grid2D N → ℂ) (mκ : Grid2D N → ℂ) :
    wjrStepImage β ΛP sTil yP mκ =
      ((1 - β / (N : ℝ) ^ 2 : ℝ) : ℂ) • ((fun n ↦ (coilSumSq sTil n : ℂ)) * mκ) -
        wjrScaledMatrix 0 ΛP sTil *ᵥ mκ + (((N : ℂ) ^ 2)⁻¹) • senseRHS ΛP sTil yP := by
  have hN2 : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [wjrStepImage_def]
  have hstep : ∀ j : Fin Nc,
      star (sTil j) * (centeredIDFT2D N *ᵥ wjrStepData β ΛP sTil yP mκ j) =
        ((1 - β / (N : ℝ) ^ 2 : ℝ) : ℂ) • (star (sTil j) * (sTil j * mκ)) -
          (((N : ℂ) ^ 2)⁻¹) •
            ((senseCoilMatrix ΛP (sTil j))ᴴ *ᵥ (senseCoilMatrix ΛP (sTil j) *ᵥ mκ)) +
          star (sTil j) * (centeredIDFT2D N *ᵥ wjrInitData ΛP yP j) := fun j ↦ by
    rw [wjrStepData_eq_sub_add, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      centeredIDFT2D_mulVec_centeredDFT2D, mul_add, mul_sub, mul_smul_comm,
      senseCoilMatrix_mulVec, conjTranspose_senseCoilMatrix_mulVec, samplingProj_mulVec_idem,
      smul_smul, inv_mul_cancel₀ hN2, one_smul]
  simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [sum_star_mul_self_eq_coilSumSq, ← senseNormalMatrix_mulVec, ← Matrix.smul_mulVec,
    ← wjrScaledMatrix_zero, ← wjrInitImage_def, wjrInitImage_eq_smul_senseRHS]

/-- Whenever `coilSumSq sTil n = 1` at every pixel in the support of `mκ`, the WJR update equals
$(\mathbf{I} - \mathbf{Q}) \mathbf{m}_\kappa + \frac{1}{N^2} \mathrm{senseRHS}$. -/
theorem wjrStepImage_eq_iterMatrix_of_support {N Nc : ℕ} [NeZero N] (β : ℝ)
    (ΛP : Finset (Grid2D N)) {sTil : Fin Nc → Grid2D N → ℂ} (yP : Fin Nc → Grid2D N → ℂ)
    {mκ : Grid2D N → ℂ} (hmκ : ∀ n : Grid2D N, mκ n ≠ 0 → coilSumSq sTil n = 1) :
    wjrStepImage β ΛP sTil yP mκ =
      wjrIterMatrix β ΛP sTil *ᵥ mκ + (((N : ℂ) ^ 2)⁻¹) • senseRHS ΛP sTil yP := by
  have hmul : (fun n ↦ (coilSumSq sTil n : ℂ)) * mκ = mκ := by
    funext n; by_cases hn : mκ n = 0 <;> simp [hn, hmκ n]
  rw [wjrStepImage_eq_coilSumSq_sub_scaledMatrix, hmul, wjrIterMatrix_eq_sub, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Stationary affine recurrence
$\tilde{\mathbf{m}}_{\kappa + 1} = (\mathbf{I} - \mathbf{Q}) \tilde{\mathbf{m}}_\kappa +
\frac{1}{N^2} \sum_j (\mathbf{B}^{(j)})^* \mathcal{P} \mathbf{y}^{(j)}$ when
$\sum_j |\tilde{s}_n^{(j)}|^2 = 1$ everywhere on $\Lambda_N$. -/
theorem wjrStepImage_eq_iterMatrix {N Nc : ℕ} [NeZero N] (β : ℝ) (ΛP : Finset (Grid2D N))
    {sTil : Fin Nc → Grid2D N → ℂ} (hsTil : ∀ n : Grid2D N, coilSumSq sTil n = 1)
    (yP : Fin Nc → Grid2D N → ℂ) (mκ : Grid2D N → ℂ) :
    wjrStepImage β ΛP sTil yP mκ =
      wjrIterMatrix β ΛP sTil *ᵥ mκ + (((N : ℂ) ^ 2)⁻¹) • senseRHS ΛP sTil yP :=
  wjrStepImage_eq_iterMatrix_of_support β ΛP yP fun n _ ↦ hsTil n

/-- Stationary affine recurrence for all WJR iterates `wjrIter β ΛP sTil yP` whenever
`coilSumSq sTil n ∈ {0, 1}` at every pixel, including when $\Lambda_0$ is nonempty. -/
theorem wjrIter_succ_eq_iterMatrix {N Nc : ℕ} [NeZero N] (β : ℝ) (ΛP : Finset (Grid2D N))
    {sTil : Fin Nc → Grid2D N → ℂ}
    (hsTil : ∀ n : Grid2D N, coilSumSq sTil n = 1 ∨ coilSumSq sTil n = 0)
    (yP : Fin Nc → Grid2D N → ℂ) (κ : ℕ) :
    wjrIter β ΛP sTil yP (κ + 1) =
      wjrIterMatrix β ΛP sTil *ᵥ wjrIter β ΛP sTil yP κ +
        (((N : ℂ) ^ 2)⁻¹) • senseRHS ΛP sTil yP := by
  rw [wjrIter_succ]; refine wjrStepImage_eq_iterMatrix_of_support β ΛP yP fun n hn ↦ ?_
  rcases hsTil n with h1 | h0
  · exact h1
  · exact False.elim (hn (wjrIter_apply_eq_zero_of_sTil_eq_zero β ΛP sTil yP
      ((coilSumSq_eq_zero_iff sTil n).mp h0) κ))

lemma coilSumSq_normCoilSensitivity_eq_one_or_zero {N Nc : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (s : Fin Nc → Grid2D N → ℂ) (n : Grid2D N) :
    coilSumSq (normCoilSensitivity ε s) n = 1 ∨ coilSumSq (normCoilSensitivity ε s) n = 0 := by
  by_cases h : ε < coilSumSq s n
  · exact Or.inl (coilSumSq_normCoilSensitivity_of_lt hε h)
  · exact Or.inr (coilSumSq_normCoilSensitivity_of_le (le_of_not_gt h))

/-- Stationary affine recurrence for `wjrIter` with threshold-normalized sensitivities
`normCoilSensitivity ε s` ($\varepsilon \ge 0$), holding even when $\Lambda_0$ is nonempty. -/
theorem wjrIter_normCoilSensitivity_succ_eq_iterMatrix {N Nc : ℕ} [NeZero N] (β : ℝ)
    (ΛP : Finset (Grid2D N)) {ε : ℝ} (hε : 0 ≤ ε) (s yP : Fin Nc → Grid2D N → ℂ) (κ : ℕ) :
    wjrIter β ΛP (normCoilSensitivity ε s) yP (κ + 1) =
      wjrIterMatrix β ΛP (normCoilSensitivity ε s) *ᵥ
        wjrIter β ΛP (normCoilSensitivity ε s) yP κ +
          (((N : ℂ) ^ 2)⁻¹) • senseRHS ΛP (normCoilSensitivity ε s) yP :=
  wjrIter_succ_eq_iterMatrix β ΛP (coilSumSq_normCoilSensitivity_eq_one_or_zero hε s) yP κ

private lemma senseNormalMatrix_univ_eq {N Nc : ℕ} [NeZero N] (sTil : Fin Nc → Grid2D N → ℂ) :
    senseNormalMatrix (Finset.univ : Finset (Grid2D N)) sTil =
      ((N : ℂ) ^ 2) • Matrix.diagonal fun n ↦ (coilSumSq sTil n : ℂ) := by
  have hvec : ∀ v : Grid2D N → ℂ,
      senseNormalMatrix (Finset.univ : Finset (Grid2D N)) sTil *ᵥ v =
        (((N : ℂ) ^ 2) • Matrix.diagonal fun n ↦ (coilSumSq sTil n : ℂ)) *ᵥ v := fun v ↦ by
    rw [senseNormalMatrix_mulVec]
    have hcoil : ∀ j : Fin Nc,
        (senseCoilMatrix (Finset.univ : Finset (Grid2D N)) (sTil j))ᴴ *ᵥ
          (senseCoilMatrix (Finset.univ : Finset (Grid2D N)) (sTil j) *ᵥ v) =
          ((N : ℂ) ^ 2) • (star (sTil j) * (sTil j * v)) := fun j ↦ by
      rw [senseCoilMatrix_mulVec, conjTranspose_senseCoilMatrix_mulVec, samplingProj_univ,
        Matrix.one_mulVec, Matrix.one_mulVec, centeredIDFT2D_mulVec_centeredDFT2D]
    simp_rw [hcoil, ← Finset.smul_sum, sum_star_mul_self_eq_coilSumSq, Matrix.smul_mulVec]
    congr 1; funext n; simp [Matrix.mulVec_diagonal]
  ext m n
  have h := congrFun (hvec (Pi.single n 1)) m
  rwa [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h

/-- Under full $k$-space sampling $\Lambda_{\mathcal P} = \Lambda_N$ and $\beta = 0$ with
`coilSumSq sTil n ∈ {0, 1}`, every WJR iterate equals `wjrInitImage`. -/
theorem wjrIter_univ_zero {N Nc : ℕ} [NeZero N] {sTil : Fin Nc → Grid2D N → ℂ}
    (hsTil : ∀ n : Grid2D N, coilSumSq sTil n = 1 ∨ coilSumSq sTil n = 0)
    (yP : Fin Nc → Grid2D N → ℂ) (κ : ℕ) :
    wjrIter 0 (Finset.univ : Finset (Grid2D N)) sTil yP κ =
      wjrInitImage (Finset.univ : Finset (Grid2D N)) sTil yP := by
  have hN2 : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  induction κ with
  | zero => rfl
  | succ κ ih =>
    rw [wjrIter_succ_eq_iterMatrix 0 Finset.univ hsTil yP κ, ih, wjrIterMatrix_def,
      wjrScaledMatrix_zero, senseNormalMatrix_univ_eq, smul_smul, inv_mul_cancel₀ hN2, one_smul,
      ← wjrInitImage_eq_smul_senseRHS, Matrix.sub_mulVec, Matrix.one_mulVec]
    have hdiag : (Matrix.diagonal fun n ↦ (coilSumSq sTil n : ℂ)) *ᵥ
        wjrInitImage (Finset.univ : Finset (Grid2D N)) sTil yP =
        wjrInitImage (Finset.univ : Finset (Grid2D N)) sTil yP := by
      funext n; rw [Matrix.mulVec_diagonal]
      rcases hsTil n with h1 | h0
      · simp [h1]
      · have hz := wjrIter_apply_eq_zero_of_sTil_eq_zero 0 Finset.univ sTil yP
          ((coilSumSq_eq_zero_iff sTil n).mp h0) 0
        rw [wjrIter_zero] at hz; rw [h0, Complex.ofReal_zero, zero_mul, hz]
    rw [hdiag, sub_self, zero_add]

/-- The scaled regularized SENSE matrix `wjrScaledMatrix β ΛP sTil` is Hermitian. -/
theorem isHermitian_wjrScaledMatrix {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) : (wjrScaledMatrix β ΛP sTil).IsHermitian := by
  rw [Matrix.IsHermitian, wjrScaledMatrix_def, Matrix.conjTranspose_smul,
    (isHermitian_senseRegMatrix β ΛP sTil).eq]
  congr 1; simp

/-- The WJR iteration matrix `wjrIterMatrix β ΛP sTil` is Hermitian. -/
theorem isHermitian_wjrIterMatrix {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) : (wjrIterMatrix β ΛP sTil).IsHermitian := by
  rw [Matrix.IsHermitian, wjrIterMatrix_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    (isHermitian_wjrScaledMatrix β ΛP sTil).eq]

/-- For $\beta \ge 0$, `wjrScaledMatrix β ΛP sTil` is positive semidefinite. -/
theorem posSemidef_wjrScaledMatrix {N Nc : ℕ} {β : ℝ} (hβ : 0 ≤ β) (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) : (wjrScaledMatrix β ΛP sTil).PosSemidef :=
  (posSemidef_senseRegMatrix hβ ΛP sTil).smul (by simp)

/-- For $N \ne 0$ and $\beta > 0$, `wjrScaledMatrix β ΛP sTil` is strictly positive definite. -/
theorem posDef_wjrScaledMatrix {N Nc : ℕ} [NeZero N] {β : ℝ} (hβ : 0 < β)
    (ΛP : Finset (Grid2D N)) (sTil : Fin Nc → Grid2D N → ℂ) :
    (wjrScaledMatrix β ΛP sTil).PosDef :=
  (posDef_senseRegMatrix hβ ΛP sTil).smul (by
    simpa using Complex.zero_lt_real.mpr
      (inv_pos.mpr (pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) 2)))

private lemma re_star_dotProduct_self {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    RCLike.re (star u ⬝ᵥ u) = ∑ i : ι, ‖u i‖ ^ 2 := by
  rw [dotProduct, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
  rw [← map_pow]; exact RCLike.ofReal_re _

private lemma re_star_dotProduct_wjrScaledMatrix_eq {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) (w : Grid2D N → ℂ) :
    RCLike.re (star w ⬝ᵥ (wjrScaledMatrix β ΛP sTil *ᵥ w)) =
      (β / (N : ℝ) ^ 2) * (∑ n : Grid2D N, ‖w n‖ ^ 2) +
        ((N : ℝ) ^ 2)⁻¹ * ∑ j : Fin Nc, ∑ ν : Grid2D N,
          ‖(senseCoilMatrix ΛP (sTil j) *ᵥ w) ν‖ ^ 2 := by
  rw [wjrScaledMatrix_eq_add, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    wjrScaledMatrix_zero, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
    senseNormalMatrix_mulVec, dotProduct_sum, map_add]
  have h1 : RCLike.re (((β / (N : ℝ) ^ 2 : ℝ) : ℂ) • (star w ⬝ᵥ w)) =
      (β / (N : ℝ) ^ 2) * ∑ n : Grid2D N, ‖w n‖ ^ 2 := by
    rw [smul_eq_mul, RCLike.re_eq_complex_re, Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re,
      re_star_dotProduct_self]
  have hcast : ((((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) = ((N : ℂ) ^ 2)⁻¹ := by push_cast; rfl
  have h2 : RCLike.re ((((N : ℂ) ^ 2)⁻¹) • ∑ j : Fin Nc, star w ⬝ᵥ
      ((senseCoilMatrix ΛP (sTil j))ᴴ *ᵥ (senseCoilMatrix ΛP (sTil j) *ᵥ w))) =
      ((N : ℝ) ^ 2)⁻¹ * ∑ j : Fin Nc, ∑ ν : Grid2D N,
        ‖(senseCoilMatrix ΛP (sTil j) *ᵥ w) ν‖ ^ 2 := by
    rw [← hcast, smul_eq_mul, RCLike.re_eq_complex_re, Complex.re_ofReal_mul,
      ← RCLike.re_eq_complex_re, map_sum]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star, re_star_dotProduct_self]
  rw [h1, h2]

/-- Lower Rayleigh-quotient bound
$\frac{\beta}{N^2} \|w\|_2^2 \le \mathrm{Re}(w^* \mathbf{Q} w)$ for `wjrScaledMatrix`. -/
theorem re_dotProduct_wjrScaledMatrix_ge {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) (w : Grid2D N → ℂ) :
    (β / (N : ℝ) ^ 2) * (∑ n : Grid2D N, ‖w n‖ ^ 2) ≤
      RCLike.re (star w ⬝ᵥ (wjrScaledMatrix β ΛP sTil *ᵥ w)) := by
  rw [re_star_dotProduct_wjrScaledMatrix_eq]; exact le_add_of_nonneg_right (by positivity)

/-- Upper Rayleigh-quotient bound
$\mathrm{Re}(w^* \mathbf{Q} w) \le (1 + \frac{\beta}{N^2}) \|w\|_2^2$ whenever
$\sum_{j=0}^{N_c-1} |\tilde{s}_n^{(j)}|^2 \le 1$ for all $n \in \Lambda_N$. -/
theorem re_dotProduct_wjrScaledMatrix_le {N Nc : ℕ} [NeZero N] (β : ℝ) (ΛP : Finset (Grid2D N))
    {sTil : Fin Nc → Grid2D N → ℂ} (hsTil : ∀ n : Grid2D N, coilSumSq sTil n ≤ 1)
    (w : Grid2D N → ℂ) :
    RCLike.re (star w ⬝ᵥ (wjrScaledMatrix β ΛP sTil *ᵥ w)) ≤
      (1 + β / (N : ℝ) ^ 2) * (∑ n : Grid2D N, ‖w n‖ ^ 2) := by
  have hN2 : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [re_star_dotProduct_wjrScaledMatrix_eq]
  have hsum : ((N : ℝ) ^ 2)⁻¹ * (∑ j : Fin Nc, ∑ ν : Grid2D N,
      ‖(senseCoilMatrix ΛP (sTil j) *ᵥ w) ν‖ ^ 2) ≤ ∑ n : Grid2D N, ‖w n‖ ^ 2 :=
    calc ((N : ℝ) ^ 2)⁻¹ * ∑ j : Fin Nc, ∑ ν : Grid2D N,
          ‖(senseCoilMatrix ΛP (sTil j) *ᵥ w) ν‖ ^ 2
      _ ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ j : Fin Nc,
          ((N : ℝ) ^ 2 * ∑ n : Grid2D N, ‖sTil j n‖ ^ 2 * ‖w n‖ ^ 2) := by
          gcongr with j; rw [senseCoilMatrix_mulVec]
          refine (sum_norm_sq_samplingProj_mulVec_le ΛP _).trans ?_
          rw [sum_norm_sq_centeredDFT2D_mulVec]; gcongr with n
          rw [Pi.mul_apply, norm_mul, mul_pow]
      _ = ∑ j : Fin Nc, ∑ n : Grid2D N, ‖sTil j n‖ ^ 2 * ‖w n‖ ^ 2 := by
          rw [← Finset.mul_sum, inv_mul_cancel_left₀ hN2]
      _ = ∑ n : Grid2D N, coilSumSq sTil n * ‖w n‖ ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun n _ ↦ by rw [← Finset.sum_mul, coilSumSq_def]
      _ ≤ ∑ n : Grid2D N, 1 * ‖w n‖ ^ 2 := by gcongr with n; exact hsTil n
      _ = ∑ n : Grid2D N, ‖w n‖ ^ 2 := by simp
  linarith

private lemma sum_norm_sq_eigenvectorBasis {N : ℕ} {A : Matrix (Grid2D N) (Grid2D N) ℂ}
    (hA : A.IsHermitian) (i : Grid2D N) :
    (∑ n : Grid2D N, ‖(hA.eigenvectorBasis i) n‖ ^ 2) = 1 := by
  rw [← EuclideanSpace.norm_sq_eq, hA.eigenvectorBasis.orthonormal.1 i, one_pow]

/-- Every eigenvalue of `wjrScaledMatrix β ΛP sTil` is at least $\beta / N^2$. -/
theorem eigenvalues_wjrScaledMatrix_ge {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) (i : Grid2D N) :
    β / (N : ℝ) ^ 2 ≤ (isHermitian_wjrScaledMatrix β ΛP sTil).eigenvalues i := by
  let hQ := isHermitian_wjrScaledMatrix β ΛP sTil; rw [hQ.eigenvalues_eq i]
  have hge := re_dotProduct_wjrScaledMatrix_ge β ΛP sTil ⇑(hQ.eigenvectorBasis i)
  rwa [sum_norm_sq_eigenvectorBasis hQ i, mul_one] at hge

/-- Whenever $\sum_{j=0}^{N_c-1} |\tilde{s}_n^{(j)}|^2 \le 1$ for all $n \in \Lambda_N$, every
eigenvalue of `wjrScaledMatrix β ΛP sTil` is at most $1 + \beta / N^2$. -/
theorem eigenvalues_wjrScaledMatrix_le {N Nc : ℕ} [NeZero N] (β : ℝ) (ΛP : Finset (Grid2D N))
    {sTil : Fin Nc → Grid2D N → ℂ} (hsTil : ∀ n : Grid2D N, coilSumSq sTil n ≤ 1)
    (i : Grid2D N) :
    (isHermitian_wjrScaledMatrix β ΛP sTil).eigenvalues i ≤ 1 + β / (N : ℝ) ^ 2 := by
  let hQ := isHermitian_wjrScaledMatrix β ΛP sTil; rw [hQ.eigenvalues_eq i]
  have hle := re_dotProduct_wjrScaledMatrix_le β ΛP hsTil ⇑(hQ.eigenvectorBasis i)
  rwa [sum_norm_sq_eigenvectorBasis hQ i, mul_one] at hle

/-- For `normCoilSensitivity ε s` ($\varepsilon \ge 0$), every eigenvalue of `wjrScaledMatrix`
lies in $[\beta / N^2, 1 + \beta / N^2]$, even when $\Lambda_0$ is nonempty. -/
theorem eigenvalues_wjrScaledMatrix_normCoilSensitivity_mem_Icc {N Nc : ℕ} [NeZero N] (β : ℝ)
    (ΛP : Finset (Grid2D N)) {ε : ℝ} (hε : 0 ≤ ε) (s : Fin Nc → Grid2D N → ℂ) (i : Grid2D N) :
    (isHermitian_wjrScaledMatrix β ΛP (normCoilSensitivity ε s)).eigenvalues i ∈
      Set.Icc (β / (N : ℝ) ^ 2) (1 + β / (N : ℝ) ^ 2) :=
  ⟨eigenvalues_wjrScaledMatrix_ge β ΛP (normCoilSensitivity ε s) i,
    eigenvalues_wjrScaledMatrix_le β ΛP (coilSumSq_normCoilSensitivity_le_one hε s) i⟩

private lemma eigenvalues_wjrIterMatrix_eq {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) (i : Grid2D N) :
    let hI := isHermitian_wjrIterMatrix β ΛP sTil
    let u : Grid2D N → ℂ := ⇑(hI.eigenvectorBasis i)
    hI.eigenvalues i = 1 - RCLike.re (star u ⬝ᵥ (wjrScaledMatrix β ΛP sTil *ᵥ u)) ∧
      (∑ n : Grid2D N, ‖u n‖ ^ 2) = 1 := by
  intro hI u
  have hval : hI.eigenvalues i = RCLike.re (star u ⬝ᵥ (wjrIterMatrix β ΛP sTil *ᵥ u)) :=
    hI.eigenvalues_eq i
  have hu : (∑ n : Grid2D N, ‖u n‖ ^ 2) = 1 := sum_norm_sq_eigenvectorBasis hI i
  refine ⟨?_, hu⟩
  rw [hval, wjrIterMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, map_sub,
    re_star_dotProduct_self, hu]

/-- Whenever $\sum_{j=0}^{N_c-1} |\tilde{s}_n^{(j)}|^2 \le 1$ for all $n \in \Lambda_N$, every
eigenvalue of `wjrIterMatrix β ΛP sTil` is at least $-\beta / N^2$. -/
theorem eigenvalues_wjrIterMatrix_ge {N Nc : ℕ} [NeZero N] (β : ℝ) (ΛP : Finset (Grid2D N))
    {sTil : Fin Nc → Grid2D N → ℂ} (hsTil : ∀ n : Grid2D N, coilSumSq sTil n ≤ 1)
    (i : Grid2D N) :
    -β / (N : ℝ) ^ 2 ≤ (isHermitian_wjrIterMatrix β ΛP sTil).eigenvalues i := by
  obtain ⟨hval, hu⟩ := eigenvalues_wjrIterMatrix_eq β ΛP sTil i
  have hle := re_dotProduct_wjrScaledMatrix_le β ΛP hsTil
    ⇑((isHermitian_wjrIterMatrix β ΛP sTil).eigenvectorBasis i)
  rw [hu, mul_one] at hle; rw [hval, neg_div]; linarith

/-- Every eigenvalue of `wjrIterMatrix β ΛP sTil` is at most $1 - \beta / N^2$. -/
theorem eigenvalues_wjrIterMatrix_le {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) (i : Grid2D N) :
    (isHermitian_wjrIterMatrix β ΛP sTil).eigenvalues i ≤ 1 - β / (N : ℝ) ^ 2 := by
  obtain ⟨hval, hu⟩ := eigenvalues_wjrIterMatrix_eq β ΛP sTil i
  have hge := re_dotProduct_wjrScaledMatrix_ge β ΛP sTil
    ⇑((isHermitian_wjrIterMatrix β ΛP sTil).eigenvectorBasis i)
  rw [hu, mul_one] at hge; rw [hval]; linarith

/-- For `normCoilSensitivity ε s` ($\varepsilon \ge 0$), every eigenvalue of `wjrIterMatrix`
lies in $[-\beta / N^2, 1 - \beta / N^2]$, even when $\Lambda_0$ is nonempty. -/
theorem eigenvalues_wjrIterMatrix_normCoilSensitivity_mem_Icc {N Nc : ℕ} [NeZero N] (β : ℝ)
    (ΛP : Finset (Grid2D N)) {ε : ℝ} (hε : 0 ≤ ε) (s : Fin Nc → Grid2D N → ℂ) (i : Grid2D N) :
    (isHermitian_wjrIterMatrix β ΛP (normCoilSensitivity ε s)).eigenvalues i ∈
      Set.Icc (-β / (N : ℝ) ^ 2) (1 - β / (N : ℝ) ^ 2) :=
  ⟨eigenvalues_wjrIterMatrix_ge β ΛP (coilSumSq_normCoilSensitivity_le_one hε s) i,
    eigenvalues_wjrIterMatrix_le β ΛP (normCoilSensitivity ε s) i⟩

end WJRMatricesAndSpectrum

end Papers.arxiv_2403_12611
