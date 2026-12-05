module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Green, Jonathan Lindbloom, Anne Gelb,
   "Complex-Valued Signal Recovery using the Bayesian LASSO", arXiv:2403.16992,
   https://arxiv.org/abs/2403.16992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.Realify
public import Papers.arxiv_2403_16992.PhasePosterior
public import Papers.arxiv_2403_16992.Preliminaries
public import Papers.arxiv_2403_16992.ProposedMethods

/-!
# Forward Operators, Differencing Transforms, and LASSO MAP Equivalence

Formalization of the numerical forward operators, sparsifying differencing matrices, LASSO MAP
equivalences, and intended-domain non-vacuity witnesses for Green, Lindbloom, and Gelb
(`arXiv:2403.16992v1`) under standard Lean axioms.

## Main declarations

* **Forward operators**: `fourierOperator`, `fourierOperator_conjTranspose_mul_self`,
  `cvblMagPrecision_fourierOperator`, `cvblMagMean_fourierOperator`,
  `joint_phase_density_fourierOperator`, `tilted_phase_fourierOperator`, `blurOperator1D`,
  `isToeplitz_blurOperator1D`, `isBanded_blurOperator1D`, `posDef_blurOperator1D`,
  `isUnit_det_blurOperator1D`, `undersampledFourierOperator`, `undersampledFourierSubmatrix`,
  `blurKernel2D`, `blurOperator2D`, `posDef_blurOperator2D`, `isUnit_det_blurOperator2D`.
* **Differencing transforms and SNR**: `diffOperator1D`, `diffOperator1DInv`, `det_diffOperator1D`,
  `ker_diffOperator1D`, `diffOperator2D`, `ker_diffOperator2D`, `signalToNoiseRatio`.
* **Classical and generalized LASSO MAP equivalences and non-vacuity**: `classicalLassoObj`,
  `classicalLassoRealObj`, `classicalLassoObj_eq_realObj`, `generalizedLassoObj`,
  `classicalLassoObj_le_iff_sparseMagPosterior_le`,
  `generalizedLassoObj_le_iff_sparseTransformPosterior_le`,
  `nonvacuity_rvbl_blurOperator1D_four`, `nonvacuity_cvbl_fourierOperator_four`,
  `nonvacuity_cvbl_blurOperator1D_four`.

## Source correspondence

* `2_preliminaries.tex`: `\label{rem:flat_post}` (`diffOperator2D`, `ker_diffOperator2D`).
* `4_numerical_results.tex`:
  - `\label{eq:Fouriertransform}`: `fourierOperator` and unitary CVBL specializations.
  - `\label{eq:blurtransform}`: `blurOperator1D`, Toeplitz/banded structure, positive definiteness,
    and nonsingularity.
  - `\label{eq:undertransform}`: `undersampledFourierOperator`, `undersampledFourierSubmatrix`.
  - `\label{rem:blur}`: `blurKernel2D`, `blurOperator2D`, `posDef_blurOperator2D`.
  - `\label{eq:Ldiff}`: `diffOperator1D`, `diffOperator1DInv`, `ker_diffOperator1D`.
  - `\label{eq:SNR}`: `signalToNoiseRatio` (typed on `zExact : Fin n → ℂ` matching `F ∈ ℂ^{m × n}`).
  - `\label{eq:sparsesig_classical_lasso}`, `\label{eq:sparsesig_classical_lasso_ab}`,
    `\label{eq:sparseedge_classical_lasso}`: `classicalLassoObj`, `classicalLassoRealObj`,
    `classicalLassoObj_eq_realObj`, `generalizedLassoObj`, and MAP mode-equivalence theorems.

## Formalization notes

* In `4_numerical_results.tex` (`\label{eq:sparsesig_classical_lasso_ab}`), the realified penalty is
  printed as `∑_j √(a_j + b_j)` rather than the Euclidean modulus `∑_j √(a_j^2 + b_j^2)`;
  `classicalLassoRealObj` uses `√(a_j^2 + b_j^2)` so that `classicalLassoObj_eq_realObj` holds
  (counterexample in `ErrataExamples.erratum_classical_lasso_ab_penalty`).
-/

public section

open MeasureTheory ProbabilityTheory Real Matrix
open scoped ComplexConjugate ENNReal RealInnerProductSpace

namespace Papers.arxiv_2403_16992

/-! ### 1D Discrete Fourier Transform Operator `F_F` -/

/-- Normalized 1D discrete Fourier transform operator `F_F ∈ ℂ^{n × n}`. -/
noncomputable def fourierOperator (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.dftMatrix n

/-- Defining formula for `fourierOperator`. -/
theorem fourierOperator_def (n : ℕ) : fourierOperator n = Matrix.dftMatrix n := by rfl

/-- Entrywise evaluation of `fourierOperator`. -/
@[simp] theorem fourierOperator_apply (n : ℕ) (j k : Fin n) :
    fourierOperator n j k = (Real.sqrt n : ℂ)⁻¹ *
      Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (n : ℂ)) := by
  rw [fourierOperator_def, Matrix.dftMatrix_apply]

/-- Unitarity of `fourierOperator n` for `n ≠ 0`. -/
theorem fourierOperator_conjTranspose_mul_self (n : ℕ) [NeZero n] :
    (fourierOperator n)ᴴ * fourierOperator n = 1 := by
  rw [fourierOperator_def]; exact Matrix.dftMatrix_conjTranspose_mul_self n

/-- Specialization of `cvblMagPrecision_of_unitary` to `fourierOperator n`. -/
theorem cvblMagPrecision_fourierOperator {k : Type*} [Fintype k] [DecidableEq k] {n : ℕ}
    [NeZero n] (L : Matrix k (Fin n) ℝ) (σ : ℝ) (τSq : k → ℝ) (ϕ : Fin n → ℝ) :
    cvblMagPrecision L (fourierOperator n) σ τSq ϕ =
      Lᵀ * Matrix.diagonal (fun j ↦ (τSq j)⁻¹) * L +
        (2 / σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
  cvblMagPrecision_of_unitary L (fourierOperator n)
    (fourierOperator_conjTranspose_mul_self n) σ τSq ϕ

/-- Specialization of `cvblMagMean_of_unitary` to `fourierOperator n`. -/
theorem cvblMagMean_fourierOperator {k : Type*} [Fintype k] [DecidableEq k] {n : ℕ} [NeZero n]
    (L : Matrix k (Fin n) ℝ) (σ : ℝ) (τSq : k → ℝ) (ϕ : Fin n → ℝ) (y : Fin n → ℂ)
    (q φ : Fin n → ℝ)
    (hq : (fourierOperator n * phaseDiag ϕ)ᴴ *ᵥ y =
      fun j ↦ (q j : ℂ) * Complex.exp ((φ j : ℂ) * Complex.I)) :
    cvblMagMean L (fourierOperator n) σ τSq ϕ y =
      (Lᵀ * Matrix.diagonal (fun j ↦ (τSq j)⁻¹) * L +
          (2 / σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
        ((2 / σ ^ 2) • fun j ↦ q j * Real.cos (φ j)) :=
  cvblMagMean_of_unitary L (fourierOperator n) (fourierOperator_conjTranspose_mul_self n)
    σ τSq ϕ y q φ hq

/-- Specialization of `joint_phase_density_of_unitary_eq_prod_vonMises` to `fourierOperator n`. -/
theorem joint_phase_density_fourierOperator {n : ℕ} [NeZero n] (g : Fin n → ℝ) (y : Fin n → ℂ)
    (q φ : Fin n → ℝ)
    (hq : (fourierOperator n * Matrix.diagonal (fun j ↦ (g j : ℂ)))ᴴ *ᵥ y =
      fun j ↦ (q j : ℂ) * Complex.exp ((φ j : ℂ) * Complex.I)) (σ : ℝ) (ϕ : Fin n → ℝ) :
    let K : (Fin n → ℝ) → ℝ := fun ψ ↦
      Real.exp (-(∑ j, ‖y j - ((fourierOperator n * Matrix.diagonal (fun k ↦ (g k : ℂ))) *ᵥ
        fun k ↦ Complex.exp ((ψ k : ℂ) * Complex.I)) j‖ ^ 2) / σ ^ 2)
    K ϕ / (∫ ψ in Set.univ.pi (fun _ : Fin n ↦ Set.Ico (-Real.pi) Real.pi), K ψ) =
      ∏ i, (TauCeti.Probability.vonMisesPDFReal
        (φ i : AddCircle (2 * Real.pi)) (2 / σ ^ 2 * q i) (ϕ i) / (2 * Real.pi)) :=
  joint_phase_density_of_unitary_eq_prod_vonMises (fourierOperator n)
    (fourierOperator_conjTranspose_mul_self n) g y q φ hq σ ϕ

/-- Specialization of `tilted_phase_of_unitary_eq_pi_vonMisesAngleMeasure` to `fourierOperator n`.
-/
theorem tilted_phase_fourierOperator {n : ℕ} [NeZero n] (g : Fin n → ℝ) (y : Fin n → ℂ)
    (q φ : Fin n → ℝ) (hq_nonneg : ∀ i, 0 ≤ q i)
    (hq : (fourierOperator n * Matrix.diagonal (fun j ↦ (g j : ℂ)))ᴴ *ᵥ y =
      fun j ↦ (q j : ℂ) * Complex.exp ((φ j : ℂ) * Complex.I)) (σ : ℝ) :
    (volume.restrict (Set.univ.pi (fun _ : Fin n ↦ Set.Ico (-Real.pi) Real.pi))).tilted
        (fun ψ ↦ -(∑ j, ‖y j - ((fourierOperator n * Matrix.diagonal (fun k ↦ (g k : ℂ))) *ᵥ
          fun k ↦ Complex.exp ((ψ k : ℂ) * Complex.I)) j‖ ^ 2) / σ ^ 2) =
      Measure.pi (fun i ↦ TauCeti.Probability.vonMisesAngleMeasure
        (φ i : AddCircle (2 * Real.pi)) (2 / σ ^ 2 * q i)) :=
  tilted_phase_of_unitary_eq_pi_vonMisesAngleMeasure (fourierOperator n)
    (fourierOperator_conjTranspose_mul_self n) g y q φ hq_nonneg hq σ

/-! ### 1D Banded Toeplitz Blurring Operator `F_B` -/

/-- 1D symmetric pentadiagonal blurring operator `F_B ∈ ℝ^{n × n}`. -/
noncomputable def blurOperator1D (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.bandedToeplitz n 2 ![2 / Real.sqrt 26, 1 / Real.sqrt 26]
    (4 / Real.sqrt 26) ![2 / Real.sqrt 26, 1 / Real.sqrt 26]

/-- Defining formula for `blurOperator1D`. -/
theorem blurOperator1D_def (n : ℕ) :
    blurOperator1D n = Matrix.bandedToeplitz n 2 ![2 / Real.sqrt 26, 1 / Real.sqrt 26]
      (4 / Real.sqrt 26) ![2 / Real.sqrt 26, 1 / Real.sqrt 26] := by rfl

/-- `blurOperator1D n` is Toeplitz for every `n`. -/
theorem isToeplitz_blurOperator1D (n : ℕ) : (blurOperator1D n).IsToeplitz := by
  rw [blurOperator1D_def]; exact Matrix.isToeplitz_bandedToeplitz _ _ _

/-- `blurOperator1D n` is 5-banded (`IsBanded 2`) for every `n`. -/
theorem isBanded_blurOperator1D (n : ℕ) : (blurOperator1D n).IsBanded 2 := by
  rw [blurOperator1D_def]; exact Matrix.isBanded_bandedToeplitz _ _ _

/-- `blurOperator1D n` is symmetric for every `n`. -/
theorem isSymm_blurOperator1D (n : ℕ) : (blurOperator1D n).IsSymm := by
  rw [blurOperator1D_def]; exact Matrix.isSymm_bandedToeplitz_of_eq _ _

private lemma blurOperator1D_apply_of_le {n : ℕ} {i j : Fin n} (hij : i.1 ≤ j.1) :
    blurOperator1D n i j = if |(i : ℤ) - j| ≤ 2 then
      (1 / Real.sqrt 26) * (2 : ℝ) ^ ((2 : ℤ) - |(i : ℤ) - j|) else 0 := by
  rcases hij.eq_or_lt with heq | hlt
  · have heq' : i = j := Fin.ext heq; subst heq'
    rw [blurOperator1D_def, Matrix.bandedToeplitz_apply_self, sub_self, abs_zero]
    norm_num [div_eq_mul_inv, mul_comm]
  · by_cases hle : j.1 - i.1 ≤ 2
    · rw [blurOperator1D_def, Matrix.bandedToeplitz_apply_upper _ _ _ hlt hle]
      have habs : |(i : ℤ) - j| = ((j.1 - i.1 : ℕ) : ℤ) := by
        rw [abs_of_nonpos (by omega)]; omega
      rw [ite_eq_left (by rw [habs]; exact_mod_cast hle), habs]
      rcases (by omega : j.1 - i.1 = 1 ∨ j.1 - i.1 = 2) with h1 | h2
      · have hi0 : ∀ h, (⟨j.1 - i.1 - 1, h⟩ : Fin 2) = 0 := fun _ ↦ Fin.ext (by simp [h1])
        rw [hi0 _, h1]; norm_num [div_eq_mul_inv, mul_comm]
      · have hi1 : ∀ h, (⟨j.1 - i.1 - 1, h⟩ : Fin 2) = 1 := fun _ ↦ Fin.ext (by simp [h2])
        rw [hi1 _, h2]; norm_num [div_eq_mul_inv]
    · have hgt : ¬(|(i : ℤ) - j| ≤ 2) := by rw [abs_of_nonpos (by omega)]; omega
      rw [blurOperator1D_def, Matrix.bandedToeplitz_apply_of_dist_gt _ _ _ (Or.inl (by omega)),
        ite_eq_right hgt]

/-- Entrywise closed form `(1 / √26) * 2^{2 - |i - j|}` inside `|i - j| ≤ 2`. -/
@[simp] theorem blurOperator1D_apply (n : ℕ) (i j : Fin n) :
    blurOperator1D n i j = if |(i : ℤ) - j| ≤ 2 then
      (1 / Real.sqrt 26) * (2 : ℝ) ^ ((2 : ℤ) - |(i : ℤ) - j|) else 0 := by
  rcases le_total i.1 j.1 with hij | hij
  · exact blurOperator1D_apply_of_le hij
  · have hsym := congrFun (congrFun (isSymm_blurOperator1D n).eq i) j
    rw [Matrix.transpose_apply] at hsym; rw [← hsym, abs_sub_comm]
    exact blurOperator1D_apply_of_le hij

private def blurFactor1D (n : ℕ) : Matrix (Fin (n + 2)) (Fin n) ℝ :=
  Matrix.of fun r j ↦ if j.1 ≤ r.1 ∧ r.1 ≤ j.1 + 2 then 1 else 0

private lemma sqrt26_smul_blurOperator1D_entry_of_le {n : ℕ} {j k : Fin n} (hjk : j.1 ≤ k.1) :
    (Real.sqrt 26 • blurOperator1D n) j k =
      ((1 : Matrix (Fin n) (Fin n) ℝ) + (blurFactor1D n)ᵀ * blurFactor1D n) j k := by
  have hsq : Real.sqrt 26 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  let f : Fin (n + 2) → ℝ := fun r ↦ if k.1 ≤ r.1 ∧ r.1 ≤ j.1 + 2 then 1 else 0
  have hgram : ((blurFactor1D n)ᵀ * blurFactor1D n) j k = ∑ r : Fin (n + 2), f r := by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.transpose_apply, blurFactor1D, Matrix.of_apply, f]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega)
  let r₀ : Fin (n + 2) := ⟨k.1, by omega⟩; let r₁ : Fin (n + 2) := ⟨k.1 + 1, by omega⟩
  let r₂ : Fin (n + 2) := ⟨k.1 + 2, by omega⟩
  have hsub : ∑ r : Fin (n + 2), f r = f r₀ + f r₁ + f r₂ := by
    have h01 : r₀ ∉ ({r₁, r₂} : Finset (Fin (n + 2))) := by simp [r₀, r₁, r₂, Fin.ext_iff]
    have h12 : r₁ ∉ ({r₂} : Finset (Fin (n + 2))) := by simp [r₁, r₂, Fin.ext_iff]
    have hs : ∑ r : Fin (n + 2), f r = ∑ r ∈ ({r₀, r₁, r₂} : Finset (Fin (n + 2))), f r := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hr
      dsimp [r₀, r₁, r₂] at hr; exact ite_eq_right (by omega)
    rw [hs, Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton, add_assoc]
  rw [Matrix.smul_apply, blurOperator1D_apply, Matrix.add_apply, hgram, hsub, smul_eq_mul]
  have habs : |(j : ℤ) - k| = ((k.1 - j.1 : ℕ) : ℤ) := by
    rw [abs_of_nonpos (by omega)]; omega
  rw [habs]
  rcases (by omega : k.1 = j.1 ∨ k.1 = j.1 + 1 ∨ k.1 = j.1 + 2 ∨ j.1 + 2 < k.1) with
    h0 | h1 | h2 | hgt
  · have hjk' : j = k := Fin.ext h0.symm; subst hjk'; simp [f, r₀, r₁, r₂, hsq]; ring
  · have hne : j ≠ k := fun h ↦ by subst h; omega
    rw [Matrix.one_apply_ne hne, ite_eq_left (by omega), h1]
    simp [f, r₀, r₁, r₂, h1, hsq]; norm_num
  · have hne : j ≠ k := fun h ↦ by subst h; omega
    rw [Matrix.one_apply_ne hne, ite_eq_left (by omega), h2]; simp [f, r₀, r₁, r₂, h2, hsq]
  · have hne : j ≠ k := fun h ↦ by subst h; omega
    rw [Matrix.one_apply_ne hne, ite_eq_right (by omega)]
    simp [f, r₀, r₁, r₂, show ¬(k.1 ≤ j.1 + 2) by omega,
      show ¬(k.1 + 1 ≤ j.1 + 2) by omega, show ¬(k.1 + 2 ≤ j.1 + 2) by omega]

private lemma sqrt26_smul_blurOperator1D_eq (n : ℕ) :
    Real.sqrt 26 • blurOperator1D n = 1 + (blurFactor1D n)ᵀ * blurFactor1D n := by
  ext j k
  rcases le_total j.1 k.1 with hjk | hjk
  · exact sqrt26_smul_blurOperator1D_entry_of_le hjk
  · have hsym1 := congrFun (congrFun (isSymm_blurOperator1D n).eq j) k
    rw [Matrix.transpose_apply] at hsym1
    have hsym2 : (1 + (blurFactor1D n)ᵀ * blurFactor1D n : Matrix (Fin n) (Fin n) ℝ).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    have hsym2' := congrFun (congrFun hsym2.eq j) k; rw [Matrix.transpose_apply] at hsym2'
    rw [Matrix.smul_apply, ← hsym1, ← Matrix.smul_apply, ← hsym2']
    exact sqrt26_smul_blurOperator1D_entry_of_le hjk

/-- `blurOperator1D n` is positive definite for all `n : ℕ` (`√26 • F_B = 1 + Cᵀ C`). -/
theorem posDef_blurOperator1D (n : ℕ) : (blurOperator1D n).PosDef := by
  have hgram : ((blurFactor1D n)ᵀ * blurFactor1D n).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (blurFactor1D n)
  have hscaled : (Real.sqrt 26 • blurOperator1D n).PosDef := by
    rw [sqrt26_smul_blurOperator1D_eq n]; exact Matrix.PosDef.one.add_posSemidef hgram
  have hback : (Real.sqrt 26)⁻¹ • (Real.sqrt 26 • blurOperator1D n) = blurOperator1D n := by
    rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne', one_smul]
  rw [← hback]; exact hscaled.smul (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))

/-- `blurOperator1D n` is nonsingular (`IsUnit det`) for every `n : ℕ`. -/
theorem isUnit_det_blurOperator1D (n : ℕ) : IsUnit (blurOperator1D n).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (posDef_blurOperator1D n).isUnit

/-! ### Random Undersampled Fourier Operator `F_U` -/

/-- Undersampled 1D Fourier operator `F_U ∈ ℂ^{n × n}` with active row mask `mask`. -/
noncomputable def undersampledFourierOperator (n : ℕ) (mask : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if i ∈ mask then fourierOperator n i j else 0

/-- Defining formula for `undersampledFourierOperator`. -/
theorem undersampledFourierOperator_def (n : ℕ) (mask : Finset (Fin n)) :
    undersampledFourierOperator n mask =
      Matrix.of fun i j ↦ if i ∈ mask then fourierOperator n i j else 0 := by rfl

/-- Entrywise evaluation of `undersampledFourierOperator`. -/
@[simp] theorem undersampledFourierOperator_apply (n : ℕ) (mask : Finset (Fin n))
    (i j : Fin n) :
    undersampledFourierOperator n mask i j =
      if i ∈ mask then fourierOperator n i j else 0 := by rfl

/-- Selecting all rows (`mask = Finset.univ`) recovers `fourierOperator n`. -/
theorem undersampledFourierOperator_univ (n : ℕ) :
    undersampledFourierOperator n Finset.univ = fourierOperator n := by ext i j; simp

/-- Rows outside `mask` are zeroed out by `undersampledFourierOperator`. -/
theorem undersampledFourierOperator_mulVec_of_notMem {n : ℕ} (mask : Finset (Fin n))
    (z : Fin n → ℂ) {i : Fin n} (hi : i ∉ mask) :
    (undersampledFourierOperator n mask *ᵥ z) i = 0 := by
  simp [Matrix.mulVec, dotProduct, hi]

/-- Row-compressed rectangular undersampled DFT `F_U ∈ ℂ^{|mask| × n}`. -/
noncomputable def undersampledFourierSubmatrix {n : ℕ} (mask : Finset (Fin n)) :
    Matrix mask (Fin n) ℂ := Matrix.of fun i j ↦ fourierOperator n i.1 j

/-- Defining formula for `undersampledFourierSubmatrix`. -/
theorem undersampledFourierSubmatrix_def {n : ℕ} (mask : Finset (Fin n)) :
    undersampledFourierSubmatrix mask = Matrix.of fun i j ↦ fourierOperator n i.1 j := by rfl

/-- Entrywise evaluation of `undersampledFourierSubmatrix`. -/
@[simp] theorem undersampledFourierSubmatrix_apply {n : ℕ} (mask : Finset (Fin n)) (i : mask)
    (j : Fin n) : undersampledFourierSubmatrix mask i j = fourierOperator n i.1 j := by rfl

/-- Hermitian Gram identity `(F_Uᴴ * F_U)_{j,k} = ∑ i ∈ mask, star (F_F i j) * F_F i k`. -/
theorem undersampledFourierOperator_conjTranspose_mul_self {n : ℕ} (mask : Finset (Fin n))
    (j k : Fin n) :
    ((undersampledFourierOperator n mask)ᴴ * undersampledFourierOperator n mask) j k =
      ∑ i ∈ mask, star (fourierOperator n i j) * fourierOperator n i k := by
  rw [Matrix.mul_apply]
  have hterm : ∀ i : Fin n,
      (undersampledFourierOperator n mask)ᴴ j i * undersampledFourierOperator n mask i k =
        if i ∈ mask then star (fourierOperator n i j) * fourierOperator n i k else 0 := fun i ↦ by
    simp only [Matrix.conjTranspose_apply, undersampledFourierOperator_apply]
    split_ifs <;> simp
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]

/-- `undersampledFourierSubmatrix mask` has the same Gram matrix as
`undersampledFourierOperator n mask`. -/
theorem undersampledFourierSubmatrix_conjTranspose_mul_self {n : ℕ} (mask : Finset (Fin n)) :
    (undersampledFourierSubmatrix mask)ᴴ * undersampledFourierSubmatrix mask =
      (undersampledFourierOperator n mask)ᴴ * undersampledFourierOperator n mask := by
  ext j k
  rw [undersampledFourierOperator_conjTranspose_mul_self, Matrix.mul_apply,
    Finset.univ_eq_attach, ← Finset.sum_coe_sort mask]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Squared `ℓ²` energy of `undersampledFourierOperator n mask *ᵥ z` restricts to `mask`. -/
theorem normSq_undersampledFourierOperator_mulVec {n : ℕ} (mask : Finset (Fin n))
    (z : Fin n → ℂ) :
    ‖WithLp.toLp 2 (undersampledFourierOperator n mask *ᵥ z)‖ ^ 2 =
      ∑ i ∈ mask, ‖(fourierOperator n *ᵥ z) i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hrow : ∀ i : Fin n, ‖(undersampledFourierOperator n mask *ᵥ z) i‖ ^ 2 =
      if i ∈ mask then ‖(fourierOperator n *ᵥ z) i‖ ^ 2 else 0 := fun i ↦ by
    by_cases hi : i ∈ mask
    · rw [ite_eq_left hi]; congr 2; simp [Matrix.mulVec, dotProduct, hi]
    · rw [ite_eq_right hi, undersampledFourierOperator_mulVec_of_notMem mask z hi]; simp
  simp_rw [hrow, Finset.sum_ite_mem, Finset.univ_inter]

/-! ### 2D Blurring Convolution Operator `F_B^{2D}` -/

/-- Normalized 5×5 2D convolution blurring kernel `K`. -/
noncomputable def blurKernel2D (dx dy : ℤ) : ℝ :=
  if dx = 0 ∧ dy = 0 then 16 / (2 * Real.sqrt 70)
  else if |dx| + |dy| = 1 then 2 / (2 * Real.sqrt 70)
  else if |dx| + |dy| = 2 then 1 / (2 * Real.sqrt 70) else 0

/-- Defining formula for `blurKernel2D`. -/
theorem blurKernel2D_def (dx dy : ℤ) :
    blurKernel2D dx dy =
      if dx = 0 ∧ dy = 0 then 16 / (2 * Real.sqrt 70)
      else if |dx| + |dy| = 1 then 2 / (2 * Real.sqrt 70)
      else if |dx| + |dy| = 2 then 1 / (2 * Real.sqrt 70) else 0 := by rfl

/-- Reflection symmetry `K(-dx, -dy) = K(dx, dy)` of `blurKernel2D`. -/
theorem blurKernel2D_neg (dx dy : ℤ) : blurKernel2D (-dx) (-dy) = blurKernel2D dx dy := by
  simp [blurKernel2D_def]

/-- Nonnegativity of `blurKernel2D`. -/
theorem blurKernel2D_nonneg (dx dy : ℤ) : 0 ≤ blurKernel2D dx dy := by
  rw [blurKernel2D_def]; split_ifs <;> positivity

/-- 2D convolution blurring matrix `F_B^{2D}` on `Fin n₁ × Fin n₂`. -/
noncomputable def blurOperator2D (n₁ n₂ : ℕ) :
    Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ :=
  Matrix.of fun p q ↦ blurKernel2D ((p.1 : ℤ) - q.1) ((p.2 : ℤ) - q.2)

/-- Defining formula for `blurOperator2D`. -/
theorem blurOperator2D_def (n₁ n₂ : ℕ) : blurOperator2D n₁ n₂ =
    Matrix.of fun p q ↦ blurKernel2D ((p.1 : ℤ) - q.1) ((p.2 : ℤ) - q.2) := by rfl

/-- Entrywise evaluation of `blurOperator2D`. -/
@[simp] theorem blurOperator2D_apply (n₁ n₂ : ℕ) (p q : Fin n₁ × Fin n₂) :
    blurOperator2D n₁ n₂ p q = blurKernel2D ((p.1 : ℤ) - q.1) ((p.2 : ℤ) - q.2) := by rfl

/-- `blurOperator2D n₁ n₂` is symmetric for all `n₁, n₂`. -/
theorem isSymm_blurOperator2D (n₁ n₂ : ℕ) : (blurOperator2D n₁ n₂).IsSymm := by
  ext p q
  rw [Matrix.transpose_apply, blurOperator2D_apply, blurOperator2D_apply,
    ← blurKernel2D_neg ((p.1 : ℤ) - q.1) ((p.2 : ℤ) - q.2)]
  simp only [neg_sub]

private def blurNatKernel2D (dx dy : ℤ) : ℕ :=
  if dx = 0 ∧ dy = 0 then 16 else if |dx| + |dy| = 1 then 2
  else if |dx| + |dy| = 2 then 1 else 0

private def blurOffSet2D : Finset (ℤ × ℤ) :=
  (Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2).erase (0, 0)

private lemma blurOffSet2D_sum : (∑ d ∈ blurOffSet2D, blurNatKernel2D d.1 d.2) = 16 := by decide

private lemma blurOffSet2D_erase_sum :
    (∑ d ∈ blurOffSet2D.erase (1, 0), blurNatKernel2D d.1 d.2) = 14 := by decide

private lemma norm_blurOperator2D_diag (n₁ n₂ : ℕ) (p : Fin n₁ × Fin n₂) :
    ‖blurOperator2D n₁ n₂ p p‖ = (16 : ℝ) / (2 * Real.sqrt 70) := by
  rw [blurOperator2D_apply, blurKernel2D_def, ite_eq_left ⟨by simp, by simp⟩,
    Real.norm_of_nonneg (by positivity)]

private lemma offDiagRowSum_blurOperator2D_subset (n₁ n₂ : ℕ) (p : Fin n₁ × Fin n₂)
    (T : Finset (ℤ × ℤ))
    (hT : ∀ q ∈ Finset.univ.erase p,
      blurOperator2D n₁ n₂ p q ≠ 0 → ((p.1 : ℤ) - q.1, (p.2 : ℤ) - q.2) ∈ T) :
    (blurOperator2D n₁ n₂).offDiagRowSum p ≤
      ((∑ d ∈ T, blurNatKernel2D d.1 d.2 : ℕ) : ℝ) / (2 * Real.sqrt 70) := by
  let δ : Fin n₁ × Fin n₂ → ℤ × ℤ := fun q ↦ ((p.1 : ℤ) - q.1, (p.2 : ℤ) - q.2)
  let S : Finset (Fin n₁ × Fin n₂) := (Finset.univ.erase p).filter (fun q ↦ δ q ∈ T)
  have hδ_inj : Set.InjOn δ (S : Set (Fin n₁ × Fin n₂)) := fun q₁ _ q₂ _ h ↦ by
    have h1 : (q₁.1 : ℤ) = q₂.1 := by have := congrArg Prod.fst h; dsimp [δ] at this; omega
    have h2 : (q₁.2 : ℤ) = q₂.2 := by have := congrArg Prod.snd h; dsimp [δ] at this; omega
    exact Prod.ext (Fin.ext (Int.ofNat.inj h1)) (Fin.ext (Int.ofNat.inj h2))
  have hsub : S.image δ ⊆ T := fun d hd ↦ by
    rcases Finset.mem_image.mp hd with ⟨q, hq, rfl⟩; exact (Finset.mem_filter.mp hq).2
  have hrow : (blurOperator2D n₁ n₂).offDiagRowSum p =
      ∑ q ∈ S, |blurKernel2D (δ q).1 (δ q).2| := by
    rw [Matrix.offDiagRowSum_def, ← Finset.sum_filter_ne_zero]
    refine Finset.sum_subset (fun q hq ↦ ?_) (fun q hq hnot ↦ ?_)
    · obtain ⟨hm, hz⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hm, hT q hm (by simpa using hz)⟩
    · simp only [Finset.mem_filter, not_and, ne_eq, not_not] at hnot
      simpa [δ] using hnot (Finset.mem_filter.mp hq).1
  have habs : ∀ d : ℤ × ℤ, |blurKernel2D d.1 d.2| =
      (blurNatKernel2D d.1 d.2 : ℝ) / (2 * Real.sqrt 70) := fun d ↦ by
    rw [abs_of_nonneg (blurKernel2D_nonneg d.1 d.2), blurKernel2D_def, blurNatKernel2D]
    split_ifs <;> simp
  have himg : ∑ q ∈ S, |blurKernel2D (δ q).1 (δ q).2| =
      ∑ d ∈ S.image δ, |blurKernel2D d.1 d.2| :=
    (Finset.sum_image (f := fun d : ℤ × ℤ ↦ |blurKernel2D d.1 d.2|) hδ_inj).symm
  rw [hrow, himg]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _).trans_eq ?_
  simp_rw [habs, ← Finset.sum_div, Nat.cast_sum]

private lemma delta_mem_blurOffSet2D {n₁ n₂ : ℕ} {p q : Fin n₁ × Fin n₂}
    (hq : q ∈ Finset.univ.erase p) (hnz : blurOperator2D n₁ n₂ p q ≠ 0) :
    ((p.1 : ℤ) - q.1, (p.2 : ℤ) - q.2) ∈ blurOffSet2D := by
  have hd0 : ((p.1 : ℤ) - q.1, (p.2 : ℤ) - q.2) ≠ (0, 0) := fun h ↦
    Finset.ne_of_mem_erase hq (Prod.ext (Fin.ext (by have := congrArg Prod.fst h; omega))
      (Fin.ext (by have := congrArg Prod.snd h; omega))).symm
  rw [blurOperator2D_apply, blurKernel2D_def] at hnz
  have hle : |((p.1 : ℤ) - q.1)| + |((p.2 : ℤ) - q.2)| ≤ 2 := by
    by_contra hnot; apply hnz
    have h0 : ¬((p.1 : ℤ) - q.1 = 0 ∧ (p.2 : ℤ) - q.2 = 0) := fun h ↦ by simp [h] at hnot
    have h1 : |((p.1 : ℤ) - q.1)| + |((p.2 : ℤ) - q.2)| ≠ 1 := by omega
    have h2 : |((p.1 : ℤ) - q.1)| + |((p.2 : ℤ) - q.2)| ≠ 2 := by omega
    simp [h0, h1, h2]
  exact Finset.mem_erase.mpr ⟨hd0, Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr (abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hle)),
     Finset.mem_Icc.mpr (abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hle))⟩⟩

/-- `blurOperator2D n₁ n₂` is row diagonally dominant (off-diagonal sum `4·2 + 8·1 = 16`). -/
theorem isRowDiagDominant_blurOperator2D (n₁ n₂ : ℕ) :
    (blurOperator2D n₁ n₂).IsRowDiagDominant := fun p ↦ by
  have hle := offDiagRowSum_blurOperator2D_subset n₁ n₂ p blurOffSet2D
    (fun _ hq hnz ↦ delta_mem_blurOffSet2D hq hnz)
  rw [blurOffSet2D_sum, Nat.cast_ofNat] at hle
  rw [norm_blurOperator2D_diag]; exact hle

/-- Boundary pixels `p.1.1 = 0` satisfy strict row diagonal dominance for `blurOperator2D`. -/
theorem offDiagRowSum_blurOperator2D_zero_fst_lt {n₁ n₂ : ℕ} (p : Fin n₁ × Fin n₂)
    (hp : p.1.1 = 0) :
    (blurOperator2D n₁ n₂).offDiagRowSum p < ‖blurOperator2D n₁ n₂ p p‖ := by
  have hle := offDiagRowSum_blurOperator2D_subset n₁ n₂ p (blurOffSet2D.erase (1, 0))
    (fun q hq hnz ↦ Finset.mem_erase.mpr ⟨fun h10 ↦ by
      have hfst : (0 : ℤ) - q.1 = 1 := by simpa [hp] using congrArg Prod.fst h10
      omega, delta_mem_blurOffSet2D hq hnz⟩)
  rw [blurOffSet2D_erase_sum, Nat.cast_ofNat] at hle
  rw [norm_blurOperator2D_diag]
  exact hle.trans_lt (div_lt_div_of_pos_right (by norm_num) (by positivity))

/-- `blurOperator2D n₁ n₂` is positive definite for all `n₁, n₂ : ℕ` via Taussky's theorem. -/
theorem posDef_blurOperator2D (n₁ n₂ : ℕ) : (blurOperator2D n₁ n₂).PosDef := by
  have hH := Matrix.isHermitian_iff_isSymm.mpr (isSymm_blurOperator2D n₁ n₂)
  have hdiag : ∀ p : Fin n₁ × Fin n₂, 0 ≤ RCLike.re (blurOperator2D n₁ n₂ p p) := fun p ↦ by
    simpa [blurOperator2D_apply] using blurKernel2D_nonneg ((p.1 : ℤ) - p.1) ((p.2 : ℤ) - p.2)
  have hreach : ∀ p : Fin n₁ × Fin n₂, ∃ q : Fin n₁ × Fin n₂,
      Relation.ReflTransGen (blurOperator2D n₁ n₂).OffDiagAdj p q ∧
        (blurOperator2D n₁ n₂).offDiagRowSum q < ‖blurOperator2D n₁ n₂ q q‖ := by
    rintro ⟨⟨r, hr⟩, p₂⟩; induction r with
    | zero =>
      exact ⟨(⟨0, hr⟩, p₂), .refl, offDiagRowSum_blurOperator2D_zero_fst_lt (⟨0, hr⟩, p₂) rfl⟩
    | succ r ih =>
      obtain ⟨q, hq, hdom⟩ := ih (Nat.lt_of_succ_lt hr)
      have hadj : (blurOperator2D n₁ n₂).OffDiagAdj (⟨r + 1, hr⟩, p₂)
          (⟨r, Nat.lt_of_succ_lt hr⟩, p₂) := by
        refine ⟨fun h ↦ by simp [Fin.ext_iff] at h, ?_⟩
        rw [blurOperator2D_apply, blurKernel2D_def,
          show ((r + 1 : ℕ) : ℤ) - (r : ℤ) = 1 by omega, sub_self]
        simp only [one_ne_zero, false_and, ↓reduceIte, abs_one, abs_zero, add_zero]; positivity
      exact ⟨q, .head hadj hq, hdom⟩
  exact hH.posDef_of_isRowDiagDominant_of_reachable hdiag
    (isRowDiagDominant_blurOperator2D n₁ n₂) hreach

/-- `blurOperator2D n₁ n₂` is nonsingular (`IsUnit det`) for all `n₁, n₂ : ℕ`. -/
theorem isUnit_det_blurOperator2D (n₁ n₂ : ℕ) : IsUnit (blurOperator2D n₁ n₂).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (posDef_blurOperator2D n₁ n₂).isUnit

/-! ### 1D and 2D First-Order Differencing Operators `L` -/

/-- 1D first-order differencing operator `L ∈ ℝ^{n × n}` with zero boundary conditions. -/
def diffOperator1D (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i.1 = j.1 + 1 then -1 else 0

/-- Defining formula for `diffOperator1D`. -/
theorem diffOperator1D_def (n : ℕ) : diffOperator1D n =
    Matrix.of fun i j ↦ if i = j then 1 else if i.1 = j.1 + 1 then -1 else 0 := by rfl

/-- Entrywise evaluation of `diffOperator1D`. -/
@[simp] theorem diffOperator1D_apply (n : ℕ) (i j : Fin n) :
    diffOperator1D n i j = if i = j then 1 else if i.1 = j.1 + 1 then -1 else 0 := by rfl

/-- Explicit lower-triangular cumulative-sum inverse of `diffOperator1D n`. -/
def diffOperator1DInv (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j.1 ≤ i.1 then 1 else 0

/-- Defining formula for `diffOperator1DInv`. -/
theorem diffOperator1DInv_def (n : ℕ) :
    diffOperator1DInv n = Matrix.of fun i j ↦ if j.1 ≤ i.1 then 1 else 0 := by rfl

/-- Entrywise evaluation of `diffOperator1DInv`. -/
@[simp] theorem diffOperator1DInv_apply (n : ℕ) (i j : Fin n) :
    diffOperator1DInv n i j = if j.1 ≤ i.1 then 1 else 0 := by rfl

/-- `diffOperator1D n` is lower triangular. -/
theorem isLowerTriangular_diffOperator1D (n : ℕ) :
    (diffOperator1D n).IsLowerTriangular := fun i j hij ↦ by
  have hlt : i.1 < j.1 := hij
  rw [diffOperator1D_apply, ite_eq_right fun h ↦ by omega, ite_eq_right (by omega)]

/-- The determinant of `diffOperator1D n` equals `1`. -/
theorem det_diffOperator1D (n : ℕ) : (diffOperator1D n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_diffOperator1D n)]; simp

/-- Right inverse identity `diffOperator1D n * diffOperator1DInv n = 1`. -/
theorem diffOperator1D_mul_inv (n : ℕ) : diffOperator1D n * diffOperator1DInv n = 1 := by
  ext i k; rw [Matrix.mul_apply, Matrix.one_apply]
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · have hsum : ∑ j : Fin n, diffOperator1D n i j * diffOperator1DInv n j k =
        diffOperator1D n i i * diffOperator1DInv n i k :=
      Finset.sum_eq_single i (fun j _ hji ↦ by
        simp [diffOperator1D_apply, hji.symm, show i.1 ≠ j.1 + 1 by omega]) (by simp)
    rw [hsum, diffOperator1D_apply, ite_eq_left rfl, one_mul, diffOperator1DInv_apply]
    simp [show k.1 ≤ i.1 ↔ i = k from ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by subst h; omega⟩]
  · let p : Fin n := ⟨i.1 - 1, by omega⟩
    have hpi : p ≠ i := Fin.ne_of_val_ne (by dsimp [p]; omega)
    have hsub : ∑ j : Fin n, diffOperator1D n i j * diffOperator1DInv n j k =
        ∑ j ∈ ({i, p} : Finset (Fin n)), diffOperator1D n i j * diffOperator1DInv n j k := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have h1 : i ≠ j := fun h ↦ hj.1 h.symm
      have h2 : i.1 ≠ j.1 + 1 := fun h ↦ hj.2 (Fin.ext (by dsimp [p]; omega))
      simp [h1, h2]
    rw [hsub, Finset.sum_insert (Finset.notMem_singleton.mpr hpi.symm), Finset.sum_singleton,
      diffOperator1D_apply, ite_eq_left rfl, one_mul, diffOperator1D_apply,
      ite_eq_right hpi.symm, ite_eq_left (by dsimp [p]; omega), neg_one_mul, ← sub_eq_add_neg,
      diffOperator1DInv_apply, diffOperator1DInv_apply]
    by_cases hik : i = k
    · subst hik; simp only [↓reduceIte, le_rfl]
      rw [ite_eq_right (by dsimp [p]; omega), sub_zero]
    · have hne : i.1 ≠ k.1 := Fin.val_ne_of_ne hik
      have hiff : k.1 ≤ p.1 ↔ k.1 ≤ i.1 := by dsimp [p]; omega
      simp only [hik, ↓reduceIte, hiff, sub_self]

/-- Left inverse identity `diffOperator1DInv n * diffOperator1D n = 1`. -/
theorem diffOperator1DInv_mul (n : ℕ) : diffOperator1DInv n * diffOperator1D n = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin n))).mp (diffOperator1D_mul_inv n)

/-- Matrix inverse of `diffOperator1D n` equals `diffOperator1DInv n`. -/
theorem inv_diffOperator1D (n : ℕ) : (diffOperator1D n)⁻¹ = diffOperator1DInv n :=
  Matrix.inv_eq_left_inv (diffOperator1DInv_mul n)

/-- `diffOperator1D n` has trivial kernel (full column rank `n`). -/
theorem ker_diffOperator1D (n : ℕ) :
    LinearMap.ker (Matrix.mulVecLin (diffOperator1D n)) = ⊥ :=
  LinearMap.ker_eq_bot.mpr <| Matrix.mulVec_injective_of_det_ne_zero <| by
    rw [det_diffOperator1D]; exact one_ne_zero

/-- 2D anisotropic first-order differencing operator `L = [L₁; L₂]` on `Fin n₁ × Fin n₂`. -/
def diffOperator2D (n₁ n₂ : ℕ) :
    Matrix ((Fin n₁ × Fin n₂) ⊕ (Fin n₁ × Fin n₂)) (Fin n₁ × Fin n₂) ℝ :=
  Matrix.fromRows
    (Matrix.of fun p q ↦ if p.2 = q.2 then diffOperator1D n₁ p.1 q.1 else 0)
    (Matrix.of fun p q ↦ if p.1 = q.1 then diffOperator1D n₂ p.2 q.2 else 0)

/-- Defining formula for `diffOperator2D`. -/
theorem diffOperator2D_def (n₁ n₂ : ℕ) : diffOperator2D n₁ n₂ = Matrix.fromRows
    (Matrix.of fun p q ↦ if p.2 = q.2 then diffOperator1D n₁ p.1 q.1 else 0)
    (Matrix.of fun p q ↦ if p.1 = q.1 then diffOperator1D n₂ p.2 q.2 else 0) := by rfl

/-- Evaluation of `diffOperator2D` on the vertical-difference block. -/
@[simp] theorem diffOperator2D_apply_inl (n₁ n₂ : ℕ) (p q : Fin n₁ × Fin n₂) :
    diffOperator2D n₁ n₂ (Sum.inl p) q =
      if p.2 = q.2 then diffOperator1D n₁ p.1 q.1 else 0 := by rfl

/-- Evaluation of `diffOperator2D` on the horizontal-difference block. -/
@[simp] theorem diffOperator2D_apply_inr (n₁ n₂ : ℕ) (p q : Fin n₁ × Fin n₂) :
    diffOperator2D n₁ n₂ (Sum.inr p) q =
      if p.1 = q.1 then diffOperator1D n₂ p.2 q.2 else 0 := by rfl

/-- `diffOperator2D n₁ n₂` has trivial kernel (full column rank `n₁ * n₂`). -/
theorem ker_diffOperator2D (n₁ n₂ : ℕ) :
    LinearMap.ker (Matrix.mulVecLin (diffOperator2D n₁ n₂)) = ⊥ := by
  rw [LinearMap.ker_eq_bot']; intro x hx; ext ⟨i₁, i₂⟩
  have hcol : (diffOperator1D n₁).mulVecLin (fun r ↦ x (r, i₂)) =
      (diffOperator1D n₁).mulVecLin 0 := by
    rw [map_zero]; ext r; have hrow := congrFun hx (Sum.inl (r, i₂))
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, diffOperator2D_apply_inl,
      Pi.zero_apply, Fintype.sum_prod_type] at hrow ⊢
    simpa [ite_mul] using hrow
  exact congrFun (LinearMap.ker_eq_bot.mp (ker_diffOperator1D n₁) hcol) i₁

/-! ### SNR, Classical/Generalized LASSO, and MAP Equivalence -/

/-- Signal-to-noise ratio `SNR = 10 log₁₀(‖F zExact‖₂² / (m σ²))` in decibels. -/
noncomputable def signalToNoiseRatio {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℂ)
    (zExact : Fin n → ℂ) (σ : ℝ) : ℝ :=
  10 * Real.logb 10 (‖WithLp.toLp 2 (F *ᵥ zExact)‖ ^ 2 / ((m : ℝ) * σ ^ 2))

/-- Defining formula for `signalToNoiseRatio`. -/
theorem signalToNoiseRatio_def {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℂ)
    (zExact : Fin n → ℂ) (σ : ℝ) : signalToNoiseRatio F zExact σ =
    10 * Real.logb 10 (‖WithLp.toLp 2 (F *ᵥ zExact)‖ ^ 2 / ((m : ℝ) * σ ^ 2)) := by rfl

/-- When `0 < m`, `0 < σ`, and `F *ᵥ zExact ≠ 0`, `SNR ≥ 0` iff `m σ² ≤ ‖F zExact‖₂²`. -/
theorem signalToNoiseRatio_nonneg_iff {m n : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ)
    (F : Matrix (Fin m) (Fin n) ℂ) {zExact : Fin n → ℂ} (hz : F *ᵥ zExact ≠ 0) :
    0 ≤ signalToNoiseRatio F zExact σ ↔
      (m : ℝ) * σ ^ 2 ≤ ‖WithLp.toLp 2 (F *ᵥ zExact)‖ ^ 2 := by
  have hden : 0 < (m : ℝ) * σ ^ 2 := mul_pos (Nat.cast_pos.mpr hm) (sq_pos_of_pos hσ)
  have hnum : 0 < ‖WithLp.toLp 2 (F *ᵥ zExact)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hz (by simpa using congrArg WithLp.ofLp h))
  rw [signalToNoiseRatio_def, mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < 10),
    Real.logb_nonneg_iff (by norm_num : (1 : ℝ) < 10) (div_pos hnum hden), one_le_div hden]

/-- Classical sparse-magnitude LASSO objective `‖F z - y‖₂² + λ ‖z‖₁`. -/
noncomputable def classicalLassoObj {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℂ)
    (y : Fin m → ℂ) (lam : ℝ) (z : Fin n → ℂ) : ℝ :=
  ‖WithLp.toLp 2 (F *ᵥ z - y)‖ ^ 2 + lam * ∑ j, ‖z j‖

/-- Defining formula for `classicalLassoObj`. -/
theorem classicalLassoObj_def {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℂ)
    (y : Fin m → ℂ) (lam : ℝ) (z : Fin n → ℂ) :
    classicalLassoObj F y lam z = ‖WithLp.toLp 2 (F *ᵥ z - y)‖ ^ 2 + lam * ∑ j, ‖z j‖ := by rfl

/-- Realified classical LASSO objective using `F.realify`, `splitVecReIm y`, and the Euclidean
modulus `√(a_j² + b_j²)`. -/
noncomputable def classicalLassoRealObj {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℂ)
    (y : Fin m → ℂ) (lam : ℝ) (a b : Fin n → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (F.realify *ᵥ Sum.elim a b - splitVecReIm y)‖ ^ 2 +
    lam * ∑ j, Real.sqrt (a j ^ 2 + b j ^ 2)

/-- Defining formula for `classicalLassoRealObj`. -/
theorem classicalLassoRealObj_def {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℂ)
    (y : Fin m → ℂ) (lam : ℝ) (a b : Fin n → ℝ) : classicalLassoRealObj F y lam a b =
    ‖WithLp.toLp 2 (F.realify *ᵥ Sum.elim a b - splitVecReIm y)‖ ^ 2 +
      lam * ∑ j, Real.sqrt (a j ^ 2 + b j ^ 2) := by rfl

/-- Equivalence between `classicalLassoObj` at `a + i b` and `classicalLassoRealObj`. -/
theorem classicalLassoObj_eq_realObj {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℂ)
    (y : Fin m → ℂ) (lam : ℝ) (a b : Fin n → ℝ) :
    classicalLassoObj F y lam (fun j ↦ (a j : ℂ) + (b j : ℂ) * Complex.I) =
      classicalLassoRealObj F y lam a b := by
  let z : Fin n → ℂ := fun j ↦ (a j : ℂ) + (b j : ℂ) * Complex.I
  have hmul : F.realify *ᵥ Sum.elim a b = splitVecReIm (F *ᵥ z) := by
    ext (i | i) <;>
      simp [z, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.realify_apply_inl_inl,
        Matrix.realify_apply_inl_inr, Matrix.realify_apply_inr_inl,
        Matrix.realify_apply_inr_inr, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Finset.sum_add_distrib, sub_eq_add_neg, add_comm]
  have hnorm : ‖WithLp.toLp 2 (F *ᵥ z - y)‖ ^ 2 =
      ‖WithLp.toLp 2 (F.realify *ᵥ Sum.elim a b - splitVecReIm y)‖ ^ 2 := by
    rw [← normSq_toLp_splitVecReIm (F *ᵥ z - y), splitVecReIm_sub, ← hmul]
  have hmod : ∑ j, ‖z j‖ = ∑ j, Real.sqrt (a j ^ 2 + b j ^ 2) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [Complex.norm_def, Complex.normSq_apply]; simp [z, sq]
  rw [classicalLassoObj_def, classicalLassoRealObj_def, hnorm, hmod]

/-- Generalized LASSO objective `‖F z - y‖₂² + λ ‖L |z|‖₁`. -/
noncomputable def generalizedLassoObj {m n k : ℕ} (F : Matrix (Fin m) (Fin n) ℂ)
    (L : Matrix (Fin k) (Fin n) ℝ) (y : Fin m → ℂ) (lam : ℝ) (z : Fin n → ℂ) : ℝ :=
  ‖WithLp.toLp 2 (F *ᵥ z - y)‖ ^ 2 + lam * ∑ i, |(L *ᵥ fun j ↦ ‖z j‖) i|

/-- Defining formula for `generalizedLassoObj`. -/
theorem generalizedLassoObj_def {m n k : ℕ} (F : Matrix (Fin m) (Fin n) ℂ)
    (L : Matrix (Fin k) (Fin n) ℝ) (y : Fin m → ℂ) (lam : ℝ) (z : Fin n → ℂ) :
    generalizedLassoObj F L y lam z =
      ‖WithLp.toLp 2 (F *ᵥ z - y)‖ ^ 2 + lam * ∑ i, |(L *ᵥ fun j ↦ ‖z j‖) i| := by rfl

private lemma normSq_sub_eq_sum {m : ℕ} (u v : Fin m → ℂ) :
    ‖WithLp.toLp 2 (u - v)‖ ^ 2 = ∑ i, ‖(v - u) i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun i _ ↦ by simp [norm_sub_rev]

/-- Exponential identity connecting `complexLikelihood σ F z y * sparseMagPriorKernel η z` to
`classicalLassoObj` with `λ = σ² / η`. -/
theorem complexLikelihood_mul_sparseMagPriorKernel_eq_exp {m n : ℕ} {σ η : ℝ} (hσ : 0 < σ)
    (hη : 0 < η) (F : Matrix (Fin m) (Fin n) ℂ) (y : Fin m → ℂ) (z : Fin n → ℂ) :
    complexLikelihood σ F z y * sparseMagPriorKernel η z =
      ((Real.pi ^ m * σ ^ (2 * m))⁻¹ * (2 * η)⁻¹ ^ n) *
        Real.exp (-classicalLassoObj F y (σ ^ 2 / η) z / σ ^ 2) := by
  rw [complexLikelihood_of_pos hσ, sparseMagPriorKernel_of_pos hη, classicalLassoObj_def,
    normSq_sub_eq_sum, one_div, mul_mul_mul_comm, ← Real.exp_add]
  congr 2; field_simp [hσ.ne', hη.ne']; ring

/-- Sparse-magnitude MAP equivalence (`0 < σ`, `0 < η`). -/
theorem classicalLassoObj_le_iff_sparseMagPosterior_le {m n : ℕ} {σ η : ℝ} (hσ : 0 < σ)
    (hη : 0 < η) (F : Matrix (Fin m) (Fin n) ℂ) (y : Fin m → ℂ) (z₁ z₂ : Fin n → ℂ) :
    classicalLassoObj F y (σ ^ 2 / η) z₁ ≤ classicalLassoObj F y (σ ^ 2 / η) z₂ ↔
      complexLikelihood σ F z₂ y * sparseMagPriorKernel η z₂ ≤
        complexLikelihood σ F z₁ y * sparseMagPriorKernel η z₁ := by
  rw [complexLikelihood_mul_sparseMagPriorKernel_eq_exp hσ hη,
    complexLikelihood_mul_sparseMagPriorKernel_eq_exp hσ hη]
  have hC : 0 < (Real.pi ^ m * σ ^ (2 * m))⁻¹ * (2 * η)⁻¹ ^ n := by positivity
  rw [mul_le_mul_iff_right₀ hC, Real.exp_le_exp, div_le_div_iff_of_pos_right (sq_pos_of_pos hσ)]
  constructor <;> intro h <;> linarith

/-- Exponential identity connecting the sparse-transform posterior kernel to `generalizedLassoObj`
with `λ = σ² / η`. -/
theorem complexLikelihood_mul_sparseTransformPriorKernel_eq_exp {m n k : ℕ} {σ η : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) (F : Matrix (Fin m) (Fin n) ℂ) (L : Matrix (Fin k) (Fin n) ℝ)
    (y : Fin m → ℂ) {g : Fin n → ℝ} (hg : ∀ j, 0 < g j) {φ : Fin n → ℝ}
    (hφ : ∀ j, φ j ∈ Set.Ico (-Real.pi) Real.pi) :
    complexLikelihood σ F (splitMagPhase g φ) y * sparseTransformPriorKernel η L g *
        uniformPhasePriorPDF φ =
      ((Real.pi ^ m * σ ^ (2 * m))⁻¹ * (2 * η)⁻¹ ^ k * (2 * Real.pi)⁻¹ ^ n) *
        Real.exp (-generalizedLassoObj F L y (σ ^ 2 / η) (splitMagPhase g φ) / σ ^ 2) := by
  have hg_mod : (fun j ↦ ‖splitMagPhase g φ j‖) = g :=
    funext fun j ↦ norm_splitMagPhase_apply φ (hg j).le
  rw [complexLikelihood_of_pos hσ, sparseTransformPriorKernel_of_pos hη L hg,
    uniformPhasePriorPDF_of_mem (Set.mem_univ_pi.mpr hφ), generalizedLassoObj_def,
    normSq_sub_eq_sum, hg_mod, one_div]
  calc
    (Real.pi ^ m * σ ^ (2 * m))⁻¹ *
        Real.exp (-(∑ i, ‖(y - F *ᵥ splitMagPhase g φ) i‖ ^ 2) / σ ^ 2) *
        ((2 * η)⁻¹ ^ k * Real.exp (-(∑ i, |(L *ᵥ g) i|) / η)) * (2 * Real.pi)⁻¹ ^ n =
      ((Real.pi ^ m * σ ^ (2 * m))⁻¹ * (2 * η)⁻¹ ^ k * (2 * Real.pi)⁻¹ ^ n) *
        Real.exp (-(∑ i, ‖(y - F *ᵥ splitMagPhase g φ) i‖ ^ 2) / σ ^ 2 +
          -(∑ i, |(L *ᵥ g) i|) / η) := by rw [Real.exp_add]; ring
    _ = _ := by congr 2; field_simp [hσ.ne', hη.ne']; ring

/-- Sparse-transform MAP equivalence (`0 < σ`, `0 < η`, `0 < g`, `φ ∈ [-π, π)^n`). -/
theorem generalizedLassoObj_le_iff_sparseTransformPosterior_le {m n k : ℕ} {σ η : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) (F : Matrix (Fin m) (Fin n) ℂ) (L : Matrix (Fin k) (Fin n) ℝ)
    (y : Fin m → ℂ) {g₁ g₂ : Fin n → ℝ} (hg₁ : ∀ j, 0 < g₁ j) (hg₂ : ∀ j, 0 < g₂ j)
    {φ₁ φ₂ : Fin n → ℝ} (hφ₁ : ∀ j, φ₁ j ∈ Set.Ico (-Real.pi) Real.pi)
    (hφ₂ : ∀ j, φ₂ j ∈ Set.Ico (-Real.pi) Real.pi) :
    generalizedLassoObj F L y (σ ^ 2 / η) (splitMagPhase g₁ φ₁) ≤
        generalizedLassoObj F L y (σ ^ 2 / η) (splitMagPhase g₂ φ₂) ↔
      complexLikelihood σ F (splitMagPhase g₂ φ₂) y * sparseTransformPriorKernel η L g₂ *
          uniformPhasePriorPDF φ₂ ≤
        complexLikelihood σ F (splitMagPhase g₁ φ₁) y * sparseTransformPriorKernel η L g₁ *
          uniformPhasePriorPDF φ₁ := by
  rw [complexLikelihood_mul_sparseTransformPriorKernel_eq_exp hσ hη F L y hg₁ hφ₁,
    complexLikelihood_mul_sparseTransformPriorKernel_eq_exp hσ hη F L y hg₂ hφ₂]
  have hC : 0 < (Real.pi ^ m * σ ^ (2 * m))⁻¹ * (2 * η)⁻¹ ^ k * (2 * Real.pi)⁻¹ ^ n := by
    positivity
  rw [mul_le_mul_iff_right₀ hC, Real.exp_le_exp, div_le_div_iff_of_pos_right (sq_pos_of_pos hσ)]
  constructor <;> intro h <;> linarith

/-! ### Concrete Intended-Domain Non-Vacuity (`n = 4`) -/

/-- Non-vacuity check on `n = 4`, `F = blurOperator1D 4`, and `L = diffOperator1D 4`. -/
theorem nonvacuity_rvbl_blurOperator1D_four :
    let F := blurOperator1D 4; let L := diffOperator1D 4
    let y : Fin 4 → ℝ := fun j ↦ (j.1 : ℝ) + 1; let τSq : Fin 4 → ℝ := fun _ ↦ 1
    F.PosDef ∧ LinearMap.ker (Matrix.mulVecLin L) = ⊥ ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : EuclideanSpace ℝ (Fin 4),
        rvblJointPosteriorKernel 1 (1 / 1000) 1 F L y x.ofLp τSq 1 =
          C * TauCeti.Probability.multivariateGaussianPDFReal
            (WithLp.toLp 2 (rvblMean 1 F L τSq y)) (rvblPrecision 1 F L τSq)⁻¹ x :=
  ⟨posDef_blurOperator1D 4, ker_diffOperator1D 4,
    rvbl_x_cond_eq_const_mul_multivariateGaussianPDFReal (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (blurOperator1D 4) (fun _ ↦ by norm_num)
      (ker_diffOperator1D 4) (fun j ↦ (j.1 : ℝ) + 1)⟩

/-- Non-vacuity check on `n = 4`, `F = fourierOperator 4`, `L = diffOperator1D 4`. -/
theorem nonvacuity_cvbl_fourierOperator_four :
    let F := fourierOperator 4; let L := diffOperator1D 4
    let g : Fin 4 → ℝ := fun _ ↦ 1; let ϕ : Fin 4 → ℝ := fun _ ↦ 0
    let τSq : Fin 4 → ℝ := fun _ ↦ 1; let q : Fin 4 → ℝ := fun j ↦ (j.1 : ℝ) + 1
    let φ : Fin 4 → ℝ := fun _ ↦ 0; let y : Fin 4 → ℂ := F *ᵥ fun j ↦ (q j : ℂ)
    let u := condVonMisesU 1 (fun j k ↦ if j = k then 1 else 0) (fun _ _ ↦ 0) q φ ϕ 0
    let v := condVonMisesV 1 (fun j k ↦ if j = k then 1 else 0) (fun _ _ ↦ 0) q φ ϕ 0
    let Γ := Lᵀ * Matrix.diagonal (fun j ↦ (τSq j)⁻¹) * L +
      (2 / (1 : ℝ) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
    let gbar := Γ⁻¹ *ᵥ ((2 / (1 : ℝ) ^ 2) • fun j ↦ q j * Real.cos (φ j))
    y ≠ 0 ∧
      (∀ gVec : Fin 4 → ℝ, magpostKernel L F 1 τSq ϕ y gVec =
        magpostConst L F 1 τSq ϕ y * TauCeti.Probability.multivariateGaussianPDFReal
          (WithLp.toLp 2 (cvblMagMean L F 1 τSq ϕ y))
          (cvblMagPrecision L F 1 τSq ϕ)⁻¹ (WithLp.toLp 2 gVec)) ∧
      (∀ gVec : Fin 4 → ℝ, magpostKernel L F 1 τSq ϕ y gVec =
        magpostConst L F 1 τSq ϕ y * TauCeti.Probability.multivariateGaussianPDFReal
          (WithLp.toLp 2 gbar) Γ⁻¹ (WithLp.toLp 2 gVec)) ∧
      ((volume.restrict (Set.Ico (-Real.pi) Real.pi)).tilted
          (fun t ↦ -‖WithLp.toLp 2 (y - (F * Matrix.diagonal (fun r ↦ (g r : ℂ))) *ᵥ
            phaseVec (Function.update ϕ 0 t))‖ ^ 2 / (1 : ℝ) ^ 2) =
        TauCeti.Probability.vonMisesAngleMeasure
          ((condVonMisesMu u v) : AddCircle (2 * Real.pi)) (condVonMisesKappa u v)) ∧
      ((volume.restrict (Set.univ.pi (fun _ : Fin 4 ↦ Set.Ico (-Real.pi) Real.pi))).tilted
          (fun ψ ↦ -(∑ j, ‖y j - ((F * Matrix.diagonal (fun k ↦ (g k : ℂ))) *ᵥ
            fun k ↦ Complex.exp ((ψ k : ℂ) * Complex.I)) j‖ ^ 2) / (1 : ℝ) ^ 2) =
        Measure.pi (fun i ↦ TauCeti.Probability.vonMisesAngleMeasure
          (φ i : AddCircle (2 * Real.pi)) (2 / (1 : ℝ) ^ 2 * q i))) := by
  intro F L g ϕ τSq q φ y u v Γ gbar
  have hF : Fᴴ * F = 1 := fourierOperator_conjTranspose_mul_self 4
  have hL : LinearMap.ker (Matrix.mulVecLin L) = ⊥ := ker_diffOperator1D 4
  have hdiag_g : Matrix.diagonal (fun r : Fin 4 ↦ (g r : ℂ)) = 1 := by
    ext i j; simp [g, Matrix.one_apply]
  have hphase_0 : phaseDiag ϕ = 1 := by ext i j; simp [ϕ, Matrix.one_apply]
  have hq_phase : (F * Matrix.diagonal (fun r ↦ (g r : ℂ)))ᴴ *ᵥ y =
      fun j ↦ (q j : ℂ) * Complex.exp ((φ j : ℂ) * Complex.I) := by
    rw [hdiag_g, Matrix.mul_one]; dsimp [y]
    rw [Matrix.mulVec_mulVec, hF, Matrix.one_mulVec]; ext j; simp [φ]
  have hq_mag : (F * phaseDiag ϕ)ᴴ *ᵥ y =
      fun j ↦ (q j : ℂ) * Complex.exp ((φ j : ℂ) * Complex.I) := by
    simpa [hphase_0, hdiag_g] using hq_phase
  have hA_polar : ∀ j k : Fin 4,
      ((F * Matrix.diagonal (fun r ↦ (g r : ℂ)))ᴴ *
          (F * Matrix.diagonal (fun r ↦ (g r : ℂ)))) j k =
        ((if j = k then (1 : ℝ) else 0 : ℝ) : ℂ) * Complex.exp ((0 : ℂ) * Complex.I) := by
    intro j k; rw [hdiag_g, Matrix.mul_one, hF]; simp [Matrix.one_apply]; split_ifs <;> simp
  have hy_ne : y ≠ 0 := fun h ↦ by
    have h0 := congrFun hq_phase 0; rw [h, Matrix.mulVec_zero] at h0; simp [q, φ] at h0
  exact ⟨hy_ne,
    fun gVec ↦ magpost_eq_const_mul_multivariateGaussianPDFReal L F (by norm_num)
      (fun _ ↦ by norm_num) hL ϕ y gVec,
    fun gVec ↦ magpost_of_unitary_eq_const_mul_multivariateGaussianPDFReal L F hF (by norm_num)
      (fun _ ↦ by norm_num) hL ϕ y q φ hq_mag gVec,
    (cond_phase_density_eq_vonMises F g y 1 (fun j k ↦ if j = k then 1 else 0) (fun _ _ ↦ 0)
      q φ hA_polar hq_phase ϕ 0).2.2,
    tilted_phase_fourierOperator g y q φ (fun _ ↦ by dsimp [q]; positivity) hq_phase 1⟩

/-- Non-vacuity check on `n = 4`, `F = (blurOperator1D 4).map Complex.ofReal`, and
`L = diffOperator1D 4` (with `posDef_blurOperator2D 4 4` and `ker_diffOperator2D 4 4`). -/
theorem nonvacuity_cvbl_blurOperator1D_four :
    let FB := blurOperator1D 4
    let F : Matrix (Fin 4) (Fin 4) ℂ := FB.map Complex.ofReal; let L := diffOperator1D 4
    let g : Fin 4 → ℝ := fun _ ↦ 1; let ϕ : Fin 4 → ℝ := fun _ ↦ 0
    let τSq : Fin 4 → ℝ := fun _ ↦ 1; let y : Fin 4 → ℂ := fun _ ↦ 1
    let a : Fin 4 → Fin 4 → ℝ := fun j k ↦ (FBᵀ * FB) j k
    let q : Fin 4 → ℝ := fun j ↦ (FBᵀ *ᵥ fun _ ↦ (1 : ℝ)) j
    let u := condVonMisesU 1 a (fun _ _ ↦ 0) q (fun _ ↦ 0) ϕ 0
    let v := condVonMisesV 1 a (fun _ _ ↦ 0) q (fun _ ↦ 0) ϕ 0
    (blurOperator2D 4 4).PosDef ∧ LinearMap.ker (Matrix.mulVecLin (diffOperator2D 4 4)) = ⊥ ∧
      (∀ gVec : Fin 4 → ℝ, magpostKernel L F 1 τSq ϕ y gVec =
        magpostConst L F 1 τSq ϕ y * TauCeti.Probability.multivariateGaussianPDFReal
          (WithLp.toLp 2 (cvblMagMean L F 1 τSq ϕ y))
          (cvblMagPrecision L F 1 τSq ϕ)⁻¹ (WithLp.toLp 2 gVec)) ∧
      ((volume.restrict (Set.Ico (-Real.pi) Real.pi)).tilted
          (fun t ↦ -‖WithLp.toLp 2 (y - (F * Matrix.diagonal (fun r ↦ (g r : ℂ))) *ᵥ
            phaseVec (Function.update ϕ 0 t))‖ ^ 2 / (1 : ℝ) ^ 2) =
        TauCeti.Probability.vonMisesAngleMeasure
          ((condVonMisesMu u v) : AddCircle (2 * Real.pi)) (condVonMisesKappa u v)) := by
  intro FB F L g ϕ τSq y a q u v
  have hdiag_g : Matrix.diagonal (fun r : Fin 4 ↦ (g r : ℂ)) = 1 := by
    ext i j; simp [g, Matrix.one_apply]
  have hA_polar : ∀ j k : Fin 4,
      ((F * Matrix.diagonal (fun r ↦ (g r : ℂ)))ᴴ *
          (F * Matrix.diagonal (fun r ↦ (g r : ℂ)))) j k =
        (a j k : ℂ) * Complex.exp ((0 : ℂ) * Complex.I) := by
    intro j k; rw [hdiag_g, Matrix.mul_one]
    simp [F, a, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hq_phase : (F * Matrix.diagonal (fun r ↦ (g r : ℂ)))ᴴ *ᵥ y =
      fun j ↦ (q j : ℂ) * Complex.exp ((0 : ℂ) * Complex.I) := by
    rw [hdiag_g, Matrix.mul_one]; ext j
    simp [F, q, y, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  exact ⟨posDef_blurOperator2D 4 4, ker_diffOperator2D 4 4,
    fun gVec ↦ magpost_eq_const_mul_multivariateGaussianPDFReal L F (by norm_num)
      (fun _ ↦ by norm_num) (ker_diffOperator1D 4) ϕ y gVec,
    (cond_phase_density_eq_vonMises F g y 1 a (fun _ _ ↦ 0) q (fun _ ↦ 0)
      hA_polar hq_phase ϕ 0).2.2⟩

end Papers.arxiv_2403_16992
