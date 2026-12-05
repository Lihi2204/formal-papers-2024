/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Camper, "A Szeg\H{o} Limit Theorem
   for Radially-Compressed Toeplitz Operators", arXiv:2412.00612,
   https://arxiv.org/abs/2412.00612. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Papers.arxiv_2412_00612.ToeplitzCompression

/-!
# Spectral Bounds and Functional Calculus Trace Estimates

This module establishes self-adjointness and eigenvalue enclosures for radially-compressed
Toeplitz matrices `w.compressedToeplitzMatrix σ N`, the complex continuous functional calculus
`hermitianMatrixCfc` and its trace norm bound (Lemma 3.3), and the Janssen–Zelditch monomial
trace difference inequality (Lemma 3.2).

## Main declarations

- `Papers.«arxiv-2412.00612».RadialMomentWeight.isHermitian_compressedToeplitzMatrix`:
  self-adjointness of `w.compressedToeplitzMatrix σ N` for real-valued `σ`.
- `Papers.«arxiv-2412.00612».RadialMomentWeight.eigenvalues_compressedToeplitzMatrix_mem_Icc`:
  enclosure of eigenvalues of `w.compressedToeplitzMatrix σ N` in `[a, b]` when `a ≤ σ ≤ b` on
  `𝔻(0, R)`.
- `Papers.«arxiv-2412.00612».RadialMomentWeight.eigenvalues_compressedToeplitzMatrix_abs_le`:
  uniform eigenvalue bound `|λ_j| ≤ M` when `|σ| ≤ M` on `𝔻(0, R)`.
- `Papers.«arxiv-2412.00612».RadialMomentWeight.euclideanNorm_compressedToeplitzMatrix_mulVec_le`:
  Euclidean `ℓ²` operator bound `‖M_N(σ) v‖₂ ≤ M ‖v‖₂`.
- `Papers.«arxiv-2412.00612».hermitianMatrixCfc`: complex-valued continuous functional calculus
  `ψ(A)` for a Hermitian complex matrix `A`.
- `Papers.«arxiv-2412.00612».norm_trace_hermitianMatrixCfc_le_of_bdd`: trace norm bound
  `‖tr(ψ(A))‖ ≤ card n * B` (Lemma 3.3).
- `Papers.«arxiv-2412.00612».norm_trace_hermitianMatrixCfc_le`: spectral supremum form of
  Lemma 3.3, `‖tr(ψ(A))‖ ≤ card n * sSup ((fun r ↦ ‖ψ r‖) '' spectrum ℝ A)`.
- `Papers.«arxiv-2412.00612».RadialMomentWeight.norm_trace_compressedToeplitzMatrix_pow_sub_le`:
  Janssen–Zelditch monomial trace difference estimate (Lemma 3.2).

## Source correspondence

- `main.tex` (`arXiv:2412.00612`, Section 3: Lemma 3.2 and
  Lemma 3.3).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Real Topology InnerProductSpace ComplexConjugate

open AddCircle Filter MeasureTheory Set Matrix

namespace Papers.arxiv_2412_00612

local instance instFactTwoPiPosTrace : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private lemma integrable_sum_finset {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self _ _))
      (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### Hermitian Structure and Eigenvalue Bounds for `compressedToeplitzMatrix` -/

namespace RadialMomentWeight

variable (w : RadialMomentWeight)

/-- For any real-valued symbol `σ : ℂ → ℝ`, `w.compressedToeplitzMatrix σ N` is Hermitian. -/
theorem isHermitian_compressedToeplitzMatrix (σ : ℂ → ℝ) (N : ℕ) :
    (w.compressedToeplitzMatrix σ N).IsHermitian := by
  ext j l
  simp only [Matrix.conjTranspose_apply, compressedToeplitzMatrix_apply, ← starRingEnd_apply,
    ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]; ring

lemma ae_lt_radius_diskMeasure :
    ∀ᵐ z ∂w.diskMeasure, ENNReal.ofReal ‖z‖ < w.radius := by
  have hmeas : MeasurableSet {z : ℂ | ¬ ENNReal.ofReal ‖z‖ < w.radius} :=
    (measurableSet_Iio.preimage (ENNReal.measurable_ofReal.comp measurable_norm)).compl
  rw [ae_iff, w.diskMeasure_def, withDensity_apply _ hmeas]
  refine setLIntegral_eq_zero hmeas fun z hz ↦ ?_
  simp only [mem_ofPred_eq] at hz
  have hnot : ‖z‖ ∉ radialSet w.radius := fun h ↦ hz h.2
  rw [w.diskDensity_of_notMem hnot, ENNReal.ofReal_zero]
  rfl

lemma integrable_monomialFun_mul_star (l j : ℕ) :
    Integrable (fun z : ℂ ↦ w.monomialFun l z * star (w.monomialFun j z)) w.diskMeasure := by
  refine ((w.memLp_monomialFun l).norm.integrable_mul (w.memLp_monomialFun j).norm).mono'
    (((w.measurable_monomialFun l).mul
      (Complex.continuous_conj.measurable.comp (w.measurable_monomialFun j))).aestronglyMeasurable)
    (ae_of_all _ fun z ↦ by simp)

lemma integrable_symbol_mul_monomialFun {σ : ℂ → ℝ} {M : ℝ}
    (hσ_meas : Measurable σ)
    (hσ_bdd : ∀ z : ℂ, ENNReal.ofReal ‖z‖ < w.radius → |σ z| ≤ M) (l j : ℕ) :
    Integrable (fun z : ℂ ↦ (σ z : ℂ) * (w.monomialFun l z * star (w.monomialFun j z)))
      w.diskMeasure := by
  refine Integrable.bdd_mul (c := max M 0) (w.integrable_monomialFun_mul_star l j)
    (Complex.measurable_ofReal.comp hσ_meas).aestronglyMeasurable ?_
  filter_upwards [w.ae_lt_radius_diskMeasure] with z hz
  rw [Complex.norm_real, Real.norm_eq_abs]; exact le_trans (hσ_bdd z hz) (le_max_left M 0)

private lemma quadraticForm_compressedToeplitzMatrix {σ : ℂ → ℝ} {M : ℝ}
    (hσ_meas : Measurable σ)
    (hσ_bdd : ∀ z : ℂ, ENNReal.ofReal ‖z‖ < w.radius → |σ z| ≤ M)
    (N : ℕ) (v : Fin (N + 1) → ℂ) :
    dotProduct (star v) (w.compressedToeplitzMatrix σ N *ᵥ v) =
      ∫ z : ℂ, (σ z : ℂ) * ((‖∑ l : Fin (N + 1), v l * w.monomialFun l z‖ ^ 2 : ℝ) : ℂ)
        ∂w.diskMeasure := by
  simp only [dotProduct, mulVec, Pi.star_apply, compressedToeplitzMatrix_apply, Finset.mul_sum]
  let U : Finset (Fin (N + 1)) := Finset.univ
  have hint_kl : ∀ k l : Fin (N + 1), Integrable (fun z : ℂ ↦
      star (v k) * ((σ z : ℂ) * (w.monomialFun l z * star (w.monomialFun k z)) * v l))
      w.diskMeasure := fun k l ↦
    ((w.integrable_symbol_mul_monomialFun hσ_meas hσ_bdd l k).mul_const _).const_mul _
  simp_rw [← integral_mul_const, ← integral_const_mul]
  change (∑ k ∈ U, ∑ l ∈ U, _) = _
  rw [Finset.sum_congr rfl (fun k _ ↦ (integral_sum_finset U fun l _ ↦ hint_kl k l).symm),
    ← integral_sum_finset U (fun k _ ↦ integrable_sum_finset U fun l _ ↦ hint_kl k l)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
  have hsum : (∑ k ∈ U, ∑ l ∈ U,
      star (v k) * ((σ z : ℂ) * (w.monomialFun l z * star (w.monomialFun k z)) * v l)) =
      (σ z : ℂ) * ((∑ l ∈ U, v l * w.monomialFun l z) *
        star (∑ k ∈ U, v k * w.monomialFun k z)) := by
    simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_; ring
  rw [hsum, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma compressedToeplitzMatrix_one_apply (N : ℕ) (j l : Fin (N + 1)) :
    (w.compressedToeplitzMatrix (fun _ ↦ (1 : ℝ)) N) j l = if j = l then 1 else 0 := by
  have hae : (fun z : ℂ ↦ ((1 : ℝ) : ℂ) * (w.monomialFun l z * star (w.monomialFun j z)))
      =ᵐ[w.diskMeasure] fun z : ℂ ↦ ⟪(w.monomialLp j) z, (w.monomialLp l) z⟫_ℂ := by
    filter_upwards [w.coeFn_monomialLp j, w.coeFn_monomialLp l] with z hzj hzl
    rw [hzj, hzl, RCLike.inner_apply, Complex.ofReal_one, one_mul]; rfl
  rw [compressedToeplitzMatrix_apply, integral_congr_ae hae, ← L2.inner_def]
  simpa [Fin.val_inj] using w.inner_monomialLp j l

private lemma integral_norm_sum_monomialFun_sq (N : ℕ) (v : Fin (N + 1) → ℂ) :
    ∫ z : ℂ, ‖∑ l : Fin (N + 1), v l * w.monomialFun l z‖ ^ 2 ∂w.diskMeasure =
      ∑ l : Fin (N + 1), ‖v l‖ ^ 2 := by
  have hq := w.quadraticForm_compressedToeplitzMatrix (σ := fun _ ↦ (1 : ℝ)) measurable_const
    (M := 1) (fun _ _ ↦ by norm_num) N v
  simp_rw [Complex.ofReal_one, one_mul] at hq
  rw [integral_complex_ofReal] at hq
  have hlhs : dotProduct (star v) (w.compressedToeplitzMatrix (fun _ ↦ (1 : ℝ)) N *ᵥ v) =
      ((∑ l : Fin (N + 1), ‖v l‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, mulVec, Pi.star_apply, w.compressedToeplitzMatrix_one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← starRingEnd_apply, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hlhs] at hq; exact Complex.ofReal_injective hq.symm

private lemma eigenvalues_compressedToeplitzMatrix_eq {σ : ℂ → ℝ} {M : ℝ}
    (hσ_meas : Measurable σ)
    (hσ_bdd : ∀ z : ℂ, ENNReal.ofReal ‖z‖ < w.radius → |σ z| ≤ M)
    (N : ℕ) (j : Fin (N + 1)) :
    (w.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j =
      ∫ z : ℂ, σ z * ‖∑ l : Fin (N + 1),
        ((w.isHermitian_compressedToeplitzMatrix σ N).eigenvectorBasis j) l *
          w.monomialFun l z‖ ^ 2 ∂w.diskMeasure := by
  let hA := w.isHermitian_compressedToeplitzMatrix σ N
  rw [hA.eigenvalues_eq j, w.quadraticForm_compressedToeplitzMatrix hσ_meas hσ_bdd N]
  have h_eq : (fun z : ℂ ↦ (σ z : ℂ) *
      ((‖∑ l : Fin (N + 1), (hA.eigenvectorBasis j) l * w.monomialFun l z‖ ^ 2 : ℝ) : ℂ)) =
      fun z : ℂ ↦ ((σ z * ‖∑ l : Fin (N + 1),
        (hA.eigenvectorBasis j) l * w.monomialFun l z‖ ^ 2 : ℝ) : ℂ) := by ext z; push_cast; rfl
  rw [h_eq, integral_complex_ofReal]; rfl

/-- If `a ≤ σ z ≤ b` for all `z ∈ 𝔻(0, R)`, then every eigenvalue of
`w.compressedToeplitzMatrix σ N` lies in `[a, b]`. -/
theorem eigenvalues_compressedToeplitzMatrix_mem_Icc {σ : ℂ → ℝ} {a b : ℝ}
    (hσ_meas : Measurable σ)
    (hσ_bdd : ∀ z : ℂ, ENNReal.ofReal ‖z‖ < w.radius → a ≤ σ z ∧ σ z ≤ b)
    (N : ℕ) (j : Fin (N + 1)) :
    (w.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j ∈ Set.Icc a b := by
  let hA := w.isHermitian_compressedToeplitzMatrix σ N
  let v : Fin (N + 1) → ℂ := ⇑(hA.eigenvectorBasis j)
  let M : ℝ := max |a| |b|
  have hM_bdd : ∀ z : ℂ, ENNReal.ofReal ‖z‖ < w.radius → |σ z| ≤ M := fun z hz ↦ by
    obtain ⟨ha, hb⟩ := hσ_bdd z hz
    exact abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
      by linarith [le_abs_self b, le_max_right |a| |b|]⟩
  have hv_norm : ∫ z : ℂ, ‖∑ l : Fin (N + 1), v l * w.monomialFun l z‖ ^ 2 ∂w.diskMeasure = 1 := by
    rw [w.integral_norm_sum_monomialFun_sq N v]
    have horth : ‖hA.eigenvectorBasis j‖ ^ 2 = 1 := by
      rw [hA.eigenvectorBasis.orthonormal.1 j, one_pow]
    rwa [PiLp.norm_sq_eq_of_L2] at horth
  have hint_sq : Integrable (fun z : ℂ ↦ ‖∑ l : Fin (N + 1), v l * w.monomialFun l z‖ ^ 2)
      w.diskMeasure := by
    have hint_c : Integrable (fun z : ℂ ↦
        ((‖∑ l : Fin (N + 1), v l * w.monomialFun l z‖ ^ 2 : ℝ) : ℂ)) w.diskMeasure := by
      have h_id : (fun z : ℂ ↦ ((‖∑ l : Fin (N + 1), v l * w.monomialFun l z‖ ^ 2 : ℝ) : ℂ)) =
          fun z : ℂ ↦ ∑ k : Fin (N + 1), ∑ l : Fin (N + 1),
            star (v k) * ((1 : ℂ) * (w.monomialFun l z * star (w.monomialFun k z)) * v l) := by
        ext z; rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Finset.sum_comm, map_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [map_mul (starRingEnd ℂ), Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_; simp only [← Complex.star_def]; ring
      rw [h_id]
      refine integrable_sum_finset Finset.univ fun k _ ↦
        integrable_sum_finset Finset.univ fun l _ ↦ ?_
      exact (((w.integrable_symbol_mul_monomialFun measurable_const (M := 1)
        (fun _ _ ↦ by norm_num) l k).mul_const _).const_mul _)
    exact (funext fun z ↦ Complex.ofReal_re _ :
      (fun z : ℂ ↦ ((‖∑ l : Fin (N + 1), v l * w.monomialFun l z‖ ^ 2 : ℝ) : ℂ).re) =
      fun z : ℂ ↦ ‖∑ l : Fin (N + 1), v l * w.monomialFun l z‖ ^ 2) ▸ hint_c.re
  have hint_prod : Integrable
      (fun z : ℂ ↦ σ z * ‖∑ l : Fin (N + 1), v l * w.monomialFun l z‖ ^ 2) w.diskMeasure := by
    refine Integrable.bdd_mul (c := max M 0) hint_sq hσ_meas.aestronglyMeasurable ?_
    filter_upwards [w.ae_lt_radius_diskMeasure] with z hz
    rw [Real.norm_eq_abs]; exact le_trans (hM_bdd z hz) (le_max_left M 0)
  rw [mem_Icc, w.eigenvalues_compressedToeplitzMatrix_eq hσ_meas hM_bdd N j]
  refine ⟨?_, ?_⟩
  · calc a = ∫ z : ℂ, a * ‖∑ l : Fin (N + 1), v l * w.monomialFun l z‖ ^ 2 ∂w.diskMeasure := by
          rw [integral_const_mul, hv_norm, mul_one]
      _ ≤ ∫ z : ℂ, σ z * ‖∑ l : Fin (N + 1), v l * w.monomialFun l z‖ ^ 2 ∂w.diskMeasure := by
          refine integral_mono_ae (hint_sq.const_mul a) hint_prod ?_
          filter_upwards [w.ae_lt_radius_diskMeasure] with z hz
          exact mul_le_mul_of_nonneg_right (hσ_bdd z hz).1 (sq_nonneg _)
  · calc ∫ z : ℂ, σ z * ‖∑ l : Fin (N + 1), v l * w.monomialFun l z‖ ^ 2 ∂w.diskMeasure
        ≤ ∫ z : ℂ, b * ‖∑ l : Fin (N + 1), v l * w.monomialFun l z‖ ^ 2 ∂w.diskMeasure := by
          refine integral_mono_ae hint_prod (hint_sq.const_mul b) ?_
          filter_upwards [w.ae_lt_radius_diskMeasure] with z hz
          exact mul_le_mul_of_nonneg_right (hσ_bdd z hz).2 (sq_nonneg _)
      _ = b := by rw [integral_const_mul, hv_norm, mul_one]

/-- If `|σ z| ≤ M` on `𝔻(0, R)`, every eigenvalue of `w.compressedToeplitzMatrix σ N` satisfies
`|λ_j| ≤ M`. -/
theorem eigenvalues_compressedToeplitzMatrix_abs_le {σ : ℂ → ℝ} {M : ℝ}
    (hσ_meas : Measurable σ)
    (hσ_bdd : ∀ z : ℂ, ENNReal.ofReal ‖z‖ < w.radius → |σ z| ≤ M)
    (N : ℕ) (j : Fin (N + 1)) :
    |(w.isHermitian_compressedToeplitzMatrix σ N).eigenvalues j| ≤ M :=
  abs_le.mpr (w.eigenvalues_compressedToeplitzMatrix_mem_Icc hσ_meas
    (fun z hz ↦ abs_le.mp (hσ_bdd z hz)) N j)

private lemma unitary_sum_norm_sq {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (v : n → ℂ) :
    ∑ i : n, ‖((U : Matrix n n ℂ) *ᵥ v) i‖ ^ 2 = ∑ i : n, ‖v i‖ ^ 2 := by
  have hU : ((U : Matrix n n ℂ)ᴴ) * (U : Matrix n n ℂ) = 1 := by
    simpa [Unitary.coe_star, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  have hdot : dotProduct (star ((U : Matrix n n ℂ) *ᵥ v)) ((U : Matrix n n ℂ) *ᵥ v) =
      dotProduct (star v) v := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hU, vecMul_one]
  have hre := congr_arg Complex.re hdot
  have hnorm_sq : ∀ x : n → ℂ, (dotProduct (star x) x).re = ∑ i : n, ‖x i‖ ^ 2 := fun x ↦ by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rwa [hnorm_sq, hnorm_sq] at hre

private lemma euclideanNorm_hermitian_mulVec_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {M : ℝ} (hM : 0 ≤ M)
    (heig : ∀ i : n, |hA.eigenvalues i| ≤ M) (v : n → ℂ) :
    Real.sqrt (∑ i : n, ‖(A *ᵥ v) i‖ ^ 2) ≤ M * Real.sqrt (∑ i : n, ‖v i‖ ^ 2) := by
  rw [← Real.sqrt_sq hM, ← Real.sqrt_mul (sq_nonneg M)]
  refine Real.sqrt_le_sqrt ?_
  let U := hA.eigenvectorUnitary
  have hspec : A *ᵥ v = (U : Matrix n n ℂ) *ᵥ
      (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *ᵥ ((star U : Matrix n n ℂ) *ᵥ v)) := by
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply, ← mulVec_mulVec,
      ← mulVec_mulVec]
  rw [hspec, unitary_sum_norm_sq U, ← unitary_sum_norm_sq (star U) v, Unitary.coe_star,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Matrix.mulVec_diagonal, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (heig i) 2)
    (sq_nonneg ‖((star U : Matrix n n ℂ) *ᵥ v) i‖)

/-- Euclidean `ℓ²` operator bound `‖M_N(σ) v‖₂ ≤ M ‖v‖₂` when `|σ| ≤ M` on `𝔻(0, R)`. -/
theorem euclideanNorm_compressedToeplitzMatrix_mulVec_le {σ : ℂ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hσ_meas : Measurable σ)
    (hσ_bdd : ∀ z : ℂ, ENNReal.ofReal ‖z‖ < w.radius → |σ z| ≤ M)
    (N : ℕ) (v : Fin (N + 1) → ℂ) :
    Real.sqrt (∑ i : Fin (N + 1), ‖(w.compressedToeplitzMatrix σ N *ᵥ v) i‖ ^ 2) ≤
      M * Real.sqrt (∑ i : Fin (N + 1), ‖v i‖ ^ 2) :=
  euclideanNorm_hermitian_mulVec_le (w.isHermitian_compressedToeplitzMatrix σ N) hM
    (w.eigenvalues_compressedToeplitzMatrix_abs_le hσ_meas hσ_bdd N) v

end RadialMomentWeight

/-! ### Complex Continuous Functional Calculus and Lemma 3.3 -/

/-- Complex-valued continuous functional calculus `ψ(A) = U diag(ψ(λ_i)) U^*` for a Hermitian
complex matrix `A`. -/
def hermitianMatrixCfc {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (ψ : ℝ → ℂ) : Matrix n n ℂ :=
  Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary (Matrix.diagonal (ψ ∘ hA.eigenvalues))

lemma hermitianMatrixCfc_apply {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (ψ : ℝ → ℂ) :
    hermitianMatrixCfc hA ψ =
      Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary (Matrix.diagonal (ψ ∘ hA.eigenvalues)) := rfl

lemma hermitianMatrixCfc_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    hermitianMatrixCfc hA (fun r ↦ (f r : ℂ)) = hA.cfc f := rfl

@[simp] lemma hermitianMatrixCfc_const {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℂ) :
    hermitianMatrixCfc hA (fun _ ↦ c) = c • (1 : Matrix n n ℂ) := by
  rw [hermitianMatrixCfc_apply, show Matrix.diagonal ((fun _ ↦ c) ∘ hA.eigenvalues) =
    c • (1 : Matrix n n ℂ) by ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply],
    map_smul, map_one]

@[simp] lemma hermitianMatrixCfc_id {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    hermitianMatrixCfc hA (fun r ↦ (r : ℂ)) = A := hA.spectral_theorem.symm

lemma hermitianMatrixCfc_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (ψ₁ ψ₂ : ℝ → ℂ) :
    hermitianMatrixCfc hA (fun r ↦ ψ₁ r * ψ₂ r) =
      hermitianMatrixCfc hA ψ₁ * hermitianMatrixCfc hA ψ₂ := by
  rw [hermitianMatrixCfc_apply, hermitianMatrixCfc_apply, hermitianMatrixCfc_apply, ← map_mul,
    Matrix.diagonal_mul_diagonal]; rfl

@[simp] lemma hermitianMatrixCfc_pow {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (k : ℕ) :
    hermitianMatrixCfc hA (fun r ↦ (r : ℂ) ^ k) = A ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp_rw [pow_succ]; rw [hermitianMatrixCfc_mul, ih, hermitianMatrixCfc_id]

lemma hermitianMatrixCfc_add {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (ψ₁ ψ₂ : ℝ → ℂ) :
    hermitianMatrixCfc hA (fun r ↦ ψ₁ r + ψ₂ r) =
      hermitianMatrixCfc hA ψ₁ + hermitianMatrixCfc hA ψ₂ := by
  rw [hermitianMatrixCfc_apply, hermitianMatrixCfc_apply, hermitianMatrixCfc_apply, ← map_add,
    Matrix.diagonal_add]; rfl

lemma hermitianMatrixCfc_sub {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (ψ₁ ψ₂ : ℝ → ℂ) :
    hermitianMatrixCfc hA (fun r ↦ ψ₁ r - ψ₂ r) =
      hermitianMatrixCfc hA ψ₁ - hermitianMatrixCfc hA ψ₂ := by
  rw [hermitianMatrixCfc_apply, hermitianMatrixCfc_apply, hermitianMatrixCfc_apply, ← map_sub,
    Matrix.diagonal_sub]; rfl

lemma hermitianMatrixCfc_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℂ) (ψ : ℝ → ℂ) :
    hermitianMatrixCfc hA (fun r ↦ c * ψ r) = c • hermitianMatrixCfc hA ψ := by
  rw [hermitianMatrixCfc_apply, hermitianMatrixCfc_apply, ← map_smul,
    show Matrix.diagonal ((fun r ↦ c * ψ r) ∘ hA.eigenvalues) =
      c • Matrix.diagonal (ψ ∘ hA.eigenvalues) by ext i j; simp [Matrix.diagonal_apply]]

/-- Trace formula `tr(ψ(A)) = ∑ i, ψ(λ_i)` for a Hermitian complex matrix `A`. -/
theorem trace_hermitianMatrixCfc {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (ψ : ℝ → ℂ) :
    Matrix.trace (hermitianMatrixCfc hA ψ) = ∑ i : n, ψ (hA.eigenvalues i) := by
  rw [hermitianMatrixCfc_apply, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]; rfl

/-- Lemma 3.3 (`arXiv:2412.00612`), bounded form: `‖tr(ψ(A))‖ ≤ card n * B` whenever
`‖ψ(λ_i)‖ ≤ B` for every eigenvalue `λ_i` of `A`. -/
theorem norm_trace_hermitianMatrixCfc_le_of_bdd {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (ψ : ℝ → ℂ) {B : ℝ}
    (hB : ∀ i : n, ‖ψ (hA.eigenvalues i)‖ ≤ B) :
    ‖Matrix.trace (hermitianMatrixCfc hA ψ)‖ ≤ (Fintype.card n : ℝ) * B := by
  rw [trace_hermitianMatrixCfc]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hB i).trans (by simp))

/-- Lemma 3.3 (`arXiv:2412.00612`): for a Hermitian complex matrix `A` and `ψ : ℝ → ℂ`,
`‖tr(ψ(A))‖ ≤ card n * sSup {‖ψ(r)‖ : r ∈ spectrum ℝ A}`. -/
theorem norm_trace_hermitianMatrixCfc_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (ψ : ℝ → ℂ) :
    ‖Matrix.trace (hermitianMatrixCfc hA ψ)‖ ≤
      (Fintype.card n : ℝ) * sSup ((fun r ↦ ‖ψ r‖) '' spectrum ℝ A) := by
  refine norm_trace_hermitianMatrixCfc_le_of_bdd hA ψ fun i ↦ ?_
  have hfin : ((fun r ↦ ‖ψ r‖) '' spectrum ℝ A).Finite := A.finite_real_spectrum.image _
  exact le_csSup hfin.bddAbove ⟨hA.eigenvalues i, hA.eigenvalues_mem_spectrum_real i, rfl⟩

/-! ### Lemma 3.2: Janssen–Zelditch Monomial Trace Difference Bound -/

namespace RadialMomentWeight

variable (w : RadialMomentWeight)

private lemma matrix_pow_sub_pow {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) (k : ℕ) :
    A ^ k - B ^ k = ∑ j ∈ Finset.range k, A ^ j * (A - B) * B ^ (k - 1 - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show A ^ (k + 1) - B ^ (k + 1) = A ^ k * (A - B) + (A ^ k - B ^ k) * B by
      rw [pow_succ, pow_succ]; noncomm_ring, ih, Finset.sum_mul, Finset.sum_range_succ, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      simp only [Nat.add_sub_cancel, mul_assoc, ← pow_succ, show k - 1 - j + 1 = k - j by omega]
    · simp

private lemma dotProduct_norm_le {m : Type*} [Fintype m] (x y : m → ℂ) :
    ‖dotProduct (star x) y‖ ≤ Real.sqrt (∑ i : m, ‖x i‖ ^ 2) * Real.sqrt (∑ i : m, ‖y i‖ ^ 2) := by
  have hinner : ⟪(WithLp.toLp 2 x : EuclideanSpace ℂ m), (WithLp.toLp 2 y : EuclideanSpace ℂ m)⟫_ℂ =
      dotProduct (star x) y := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [← hinner]
  exact (norm_inner_le_norm (WithLp.toLp 2 x : EuclideanSpace ℂ m)
    (WithLp.toLp 2 y : EuclideanSpace ℂ m)).trans (by rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2])

private lemma trace_hermitian_sandwich_le {m : Type*} [Fintype m] [DecidableEq m]
    {X D : Matrix m m ℂ} (hD : D.IsHermitian) {C : ℝ} (_hC : 0 ≤ C)
    (hX : ∀ i : m,
      ‖dotProduct (star (fun r ↦ (hD.eigenvectorUnitary : Matrix m m ℂ) r i))
        (X *ᵥ (fun r ↦ (hD.eigenvectorUnitary : Matrix m m ℂ) r i))‖ ≤ C) :
    ‖Matrix.trace (X * D)‖ ≤ C * ∑ i : m, |hD.eigenvalues i| := by
  have hspec : D = (hD.eigenvectorUnitary : Matrix m m ℂ) *
      Matrix.diagonal (fun i ↦ (hD.eigenvalues i : ℂ)) *
      star (hD.eigenvectorUnitary : Matrix m m ℂ) := by
    have hs := hD.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hs; exact hs
  have hcyc : Matrix.trace (X * D) =
      ∑ i : m, (hD.eigenvalues i : ℂ) *
        dotProduct (star (fun r ↦ (hD.eigenvectorUnitary : Matrix m m ℂ) r i))
          (X *ᵥ (fun r ↦ (hD.eigenvectorUnitary : Matrix m m ℂ) r i)) := by
    conv_lhs => rw [hspec]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.star_apply, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  rw [hcyc]
  calc ‖∑ i : m, (hD.eigenvalues i : ℂ) *
        dotProduct (star (fun r ↦ (hD.eigenvectorUnitary : Matrix m m ℂ) r i))
          (X *ᵥ (fun r ↦ (hD.eigenvectorUnitary : Matrix m m ℂ) r i))‖
      ≤ ∑ i : m, ‖(hD.eigenvalues i : ℂ) *
          dotProduct (star (fun r ↦ (hD.eigenvectorUnitary : Matrix m m ℂ) r i))
            (X *ᵥ (fun r ↦ (hD.eigenvectorUnitary : Matrix m m ℂ) r i))‖ := norm_sum_le _ _
    _ ≤ ∑ i : m, |hD.eigenvalues i| * C := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hX i) (abs_nonneg _)
    _ = C * ∑ i : m, |hD.eigenvalues i| := by rw [← Finset.sum_mul, mul_comm]

private lemma sum_norm_eigenvectorBasis_mul_sq {m : Type*} [Fintype m] [DecidableEq m]
    {D : Matrix m m ℂ} (hD : D.IsHermitian) (f : m → ℂ) :
    (∑ i : m, ‖∑ l : m, (hD.eigenvectorBasis i).ofLp l * f l‖ ^ 2) = ∑ l : m, ‖f l‖ ^ 2 := by
  let U : Matrix m m ℂ := hD.eigenvectorUnitary
  have hUT_mem : Uᵀ ∈ Matrix.unitaryGroup m ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have hU : U * Uᴴ = 1 := by
      simpa [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
        Unitary.coe_mul_star_self hD.eigenvectorUnitary
    ext i j
    have hij := congr_fun (congr_fun hU j) i
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm, Matrix.one_apply, eq_comm]
      using hij
  have heq : (fun i : m ↦ ∑ l : m, (hD.eigenvectorBasis i).ofLp l * f l) = Uᵀ *ᵥ f := by
    ext i; simp [U, Matrix.mulVec, dotProduct, Matrix.IsHermitian.eigenvectorUnitary_apply]
  exact (congr_arg (fun g : m → ℂ ↦ ∑ i : m, ‖g i‖ ^ 2) heq).trans
    (unitary_sum_norm_sq ⟨Uᵀ, hUT_mem⟩ f)

private lemma compressedToeplitzMatrix_sub {σ η : ℂ → ℝ} {M : ℝ}
    (hσ_meas : Measurable σ) (hη_meas : Measurable η)
    (hσ_bdd : ∀ z : ℂ, ENNReal.ofReal ‖z‖ < w.radius → |σ z| ≤ M)
    (hη_bdd : ∀ z : ℂ, ENNReal.ofReal ‖z‖ < w.radius → |η z| ≤ M) (N : ℕ) :
    w.compressedToeplitzMatrix σ N - w.compressedToeplitzMatrix η N =
      w.compressedToeplitzMatrix (fun z ↦ σ z - η z) N := by
  ext j l; simp only [Matrix.sub_apply, compressedToeplitzMatrix_apply]
  rw [← integral_sub (w.integrable_symbol_mul_monomialFun hσ_meas hσ_bdd l j)
    (w.integrable_symbol_mul_monomialFun hη_meas hη_bdd l j)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); push_cast; ring

private lemma sum_abs_eigenvalues_compressedToeplitzMatrix_sub_le {σ η : ℂ → ℝ} {M : ℝ}
    (hσ_meas : Measurable σ) (hη_meas : Measurable η)
    (hσ_bdd : ∀ z : ℂ, ENNReal.ofReal ‖z‖ < w.radius → |σ z| ≤ M)
    (hη_bdd : ∀ z : ℂ, ENNReal.ofReal ‖z‖ < w.radius → |η z| ≤ M) (N : ℕ) :
    ∑ i : Fin (N + 1),
      |(w.isHermitian_compressedToeplitzMatrix (fun z ↦ σ z - η z) N).eigenvalues i| ≤
      ∑ n ∈ Finset.range (N + 1),
        ∫ z : ℂ, |σ z - η z| * (‖z‖ ^ (2 * n) / w.moment (2 * n + 1)) ∂w.diskMeasure := by
  let hD := w.isHermitian_compressedToeplitzMatrix (fun z ↦ σ z - η z) N
  have hD_bdd : ∀ z : ℂ, ENNReal.ofReal ‖z‖ < w.radius → |σ z - η z| ≤ M + M := fun z hz ↦
    le_trans (abs_sub _ _) (add_le_add (hσ_bdd z hz) (hη_bdd z hz))
  have hint_diff : ∀ l : Fin (N + 1), Integrable
      (fun z : ℂ ↦ |σ z - η z| * (‖z‖ ^ (2 * (l : ℕ)) / w.moment (2 * (l : ℕ) + 1)))
      w.diskMeasure := fun l ↦ by
    simp_rw [← w.norm_monomialFun_sq l]
    refine Integrable.bdd_mul (c := max (M + M) 0) (w.integrable_norm_monomialFun_sq l)
      ((hσ_meas.sub hη_meas).norm.aestronglyMeasurable) ?_
    filter_upwards [w.ae_lt_radius_diskMeasure] with z hz
    rw [Real.norm_of_nonneg (abs_nonneg _)]; exact le_trans (hD_bdd z hz) (le_max_left _ 0)
  have hint_term : ∀ i : Fin (N + 1), Integrable (fun z : ℂ ↦
      |σ z - η z| * ‖∑ l : Fin (N + 1), (hD.eigenvectorBasis i).ofLp l * w.monomialFun l z‖ ^ 2)
      w.diskMeasure := fun i ↦ by
    have hmeas_sum : Measurable (fun z : ℂ ↦
        ‖∑ l : Fin (N + 1), (hD.eigenvectorBasis i).ofLp l * w.monomialFun l z‖ ^ 2) :=
      (Finset.measurable_sum (Finset.univ : Finset (Fin (N + 1))) fun l _ ↦
        measurable_const.mul (w.measurable_monomialFun l)).norm.pow_const 2
    refine (integrable_sum_finset Finset.univ fun l _ ↦ hint_diff l).mono'
      ((hσ_meas.sub hη_meas).norm.mul hmeas_sum).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)), ← Finset.mul_sum]
    have hle : ‖∑ l : Fin (N + 1), (hD.eigenvectorBasis i).ofLp l * w.monomialFun l z‖ ^ 2 ≤
        ∑ l : Fin (N + 1), ‖z‖ ^ (2 * (l : ℕ)) / w.moment (2 * (l : ℕ) + 1) := by
      simp_rw [← w.norm_monomialFun_sq]
      rw [← sum_norm_eigenvectorBasis_mul_sq hD (fun l ↦ w.monomialFun l z)]
      exact Finset.single_le_sum (f := fun j : Fin (N + 1) ↦
          ‖∑ l : Fin (N + 1), (hD.eigenvectorBasis j).ofLp l * w.monomialFun l z‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  calc ∑ i : Fin (N + 1), |hD.eigenvalues i|
      ≤ ∑ i : Fin (N + 1), ∫ z : ℂ, |σ z - η z| *
          ‖∑ l : Fin (N + 1), (hD.eigenvectorBasis i).ofLp l * w.monomialFun l z‖ ^ 2
          ∂w.diskMeasure := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [w.eigenvalues_compressedToeplitzMatrix_eq (hσ_meas.sub hη_meas) hD_bdd N i,
          ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (ae_of_all _ fun z ↦ ?_))
        dsimp only [Pi.sub_apply]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
          (sq_nonneg ‖∑ l : Fin (N + 1), (hD.eigenvectorBasis i).ofLp l * w.monomialFun l z‖)]
    _ = ∫ z : ℂ, ∑ i : Fin (N + 1), |σ z - η z| *
          ‖∑ l : Fin (N + 1), (hD.eigenvectorBasis i).ofLp l * w.monomialFun l z‖ ^ 2
          ∂w.diskMeasure := (integral_sum_finset Finset.univ fun i _ ↦ hint_term i).symm
    _ = ∫ z : ℂ, ∑ l : Fin (N + 1), |σ z - η z| *
          (‖z‖ ^ (2 * (l : ℕ)) / w.moment (2 * (l : ℕ) + 1)) ∂w.diskMeasure := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
        rw [← Finset.mul_sum, sum_norm_eigenvectorBasis_mul_sq, ← Finset.mul_sum]
        exact congr_arg _ (Finset.sum_congr rfl fun l _ ↦ w.norm_monomialFun_sq l z)
    _ = ∑ n ∈ Finset.range (N + 1),
          ∫ z : ℂ, |σ z - η z| * (‖z‖ ^ (2 * n) / w.moment (2 * n + 1)) ∂w.diskMeasure := by
        rw [integral_sum_finset Finset.univ fun l _ ↦ hint_diff l,
          Fin.sum_univ_eq_sum_range (fun n ↦
            ∫ z : ℂ, |σ z - η z| * (‖z‖ ^ (2 * n) / w.moment (2 * n + 1)) ∂w.diskMeasure)]

/-- Lemma 3.2 (`arXiv:2412.00612`): Janssen–Zelditch monomial trace difference inequality
`|tr(M_N(σ)^k) - tr(M_N(η)^k)| ≤ k M^{k-1} ∑_{n=0}^N ∫_{𝔻(0, R)} |σ(z) - η(z)| |e_n(z)|^2 dν(z)`. -/
theorem norm_trace_compressedToeplitzMatrix_pow_sub_le {σ η : ℂ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hσ_meas : Measurable σ) (hη_meas : Measurable η)
    (hσ_bdd : ∀ z : ℂ, ENNReal.ofReal ‖z‖ < w.radius → |σ z| ≤ M)
    (hη_bdd : ∀ z : ℂ, ENNReal.ofReal ‖z‖ < w.radius → |η z| ≤ M) (N k : ℕ) :
    ‖Matrix.trace ((w.compressedToeplitzMatrix σ N) ^ k) -
        Matrix.trace ((w.compressedToeplitzMatrix η N) ^ k)‖ ≤
      (k : ℝ) * M ^ (k - 1) * ∑ n ∈ Finset.range (N + 1),
        ∫ z : ℂ, |σ z - η z| * (‖z‖ ^ (2 * n) / w.moment (2 * n + 1)) ∂w.diskMeasure := by
  have hpow_mulVec : ∀ (C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
      (hC : ∀ x : Fin (N + 1) → ℂ,
        Real.sqrt (∑ i, ‖(C *ᵥ x) i‖ ^ 2) ≤ M * Real.sqrt (∑ i, ‖x i‖ ^ 2))
      (m : ℕ) (x : Fin (N + 1) → ℂ),
      Real.sqrt (∑ i, ‖((C ^ m) *ᵥ x) i‖ ^ 2) ≤ M ^ m * Real.sqrt (∑ i, ‖x i‖ ^ 2) := by
    intro C hC m x; induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← mulVec_mulVec, pow_succ', mul_assoc]
      exact le_trans (hC _) (mul_le_mul_of_nonneg_left ih hM)
  have hA_op := w.euclideanNorm_compressedToeplitzMatrix_mulVec_le hM hσ_meas hσ_bdd N
  have hB_op := w.euclideanNorm_compressedToeplitzMatrix_mulVec_le hM hη_meas hη_bdd N
  have hsub := w.compressedToeplitzMatrix_sub hσ_meas hη_meas hσ_bdd hη_bdd N
  have heig_sum := w.sum_abs_eigenvalues_compressedToeplitzMatrix_sub_le hσ_meas hη_meas
    hσ_bdd hη_bdd N
  let D := w.compressedToeplitzMatrix (fun z ↦ σ z - η z) N
  let hD := w.isHermitian_compressedToeplitzMatrix (fun z ↦ σ z - η z) N
  generalize hA_eq : w.compressedToeplitzMatrix σ N = A at hA_op hsub ⊢
  generalize hB_eq : w.compressedToeplitzMatrix η N = B at hB_op hsub ⊢
  have hterm : ∀ j ∈ Finset.range k, ‖Matrix.trace (A ^ j * D * B ^ (k - 1 - j))‖ ≤
      M ^ (k - 1) * ∑ i : Fin (N + 1), |hD.eigenvalues i| := fun j hj ↦ by
    rw [Finset.mem_range] at hj
    rw [show Matrix.trace (A ^ j * D * B ^ (k - 1 - j)) =
      Matrix.trace ((B ^ (k - 1 - j) * A ^ j) * D) by rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]]
    refine trace_hermitian_sandwich_le hD (pow_nonneg hM _) fun i ↦ ?_
    let ui : Fin (N + 1) → ℂ := fun r ↦
      (hD.eigenvectorUnitary : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) r i
    have hui_norm : Real.sqrt (∑ r : Fin (N + 1), ‖ui r‖ ^ 2) = 1 := by
      have horth : ‖hD.eigenvectorBasis i‖ ^ 2 = 1 := by
        rw [hD.eigenvectorBasis.orthonormal.1 i, one_pow]
      rw [PiLp.norm_sq_eq_of_L2] at horth
      have hsum1 : ∑ r : Fin (N + 1), ‖ui r‖ ^ 2 = 1 := by
        simpa [ui, Matrix.IsHermitian.eigenvectorUnitary_apply] using horth
      rw [hsum1, Real.sqrt_one]
    calc ‖dotProduct (star ui) ((B ^ (k - 1 - j) * A ^ j) *ᵥ ui)‖
        ≤ Real.sqrt (∑ r, ‖ui r‖ ^ 2) *
            Real.sqrt (∑ r, ‖((B ^ (k - 1 - j) * A ^ j) *ᵥ ui) r‖ ^ 2) := dotProduct_norm_le _ _
      _ = Real.sqrt (∑ r, ‖((B ^ (k - 1 - j)) *ᵥ ((A ^ j) *ᵥ ui)) r‖ ^ 2) := by
          rw [hui_norm, one_mul, mulVec_mulVec]
      _ ≤ M ^ (k - 1 - j) * Real.sqrt (∑ r, ‖((A ^ j) *ᵥ ui) r‖ ^ 2) :=
          hpow_mulVec B hB_op (k - 1 - j) _
      _ ≤ M ^ (k - 1 - j) * (M ^ j * Real.sqrt (∑ r, ‖ui r‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hpow_mulVec A hA_op j ui) (pow_nonneg hM _)
      _ = M ^ (k - 1) := by
          rw [hui_norm, mul_one, ← pow_add, show k - 1 - j + j = k - 1 by omega]
  have htr_sub : Matrix.trace (A ^ k) - Matrix.trace (B ^ k) =
      ∑ j ∈ Finset.range k, Matrix.trace (A ^ j * D * B ^ (k - 1 - j)) := by
    rw [← Matrix.trace_sub, matrix_pow_sub_pow, hsub, Matrix.trace_sum]
  rw [htr_sub]
  calc ‖∑ j ∈ Finset.range k, Matrix.trace (A ^ j * D * B ^ (k - 1 - j))‖
      ≤ ∑ j ∈ Finset.range k, ‖Matrix.trace (A ^ j * D * B ^ (k - 1 - j))‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range k, M ^ (k - 1) * ∑ i : Fin (N + 1), |hD.eigenvalues i| :=
        Finset.sum_le_sum hterm
    _ = (k : ℝ) * M ^ (k - 1) * ∑ i : Fin (N + 1), |hD.eigenvalues i| := by simp [mul_assoc]
    _ ≤ (k : ℝ) * M ^ (k - 1) * ∑ n ∈ Finset.range (N + 1),
          ∫ z : ℂ, |σ z - η z| * (‖z‖ ^ (2 * n) / w.moment (2 * n + 1)) ∂w.diskMeasure :=
        mul_le_mul_of_nonneg_left heig_sum (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hM _))

end RadialMomentWeight


end Papers.arxiv_2412_00612
