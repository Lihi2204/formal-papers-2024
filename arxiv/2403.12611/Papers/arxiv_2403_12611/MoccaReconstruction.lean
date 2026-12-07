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

public import Papers.arxiv_2403_12611.VariationalSense

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# MOCCA Reconstruction Algorithm, Theorem 4.1, and Nonlinear Smoothing

Formalization of the MOCCA reconstruction pipeline, unique recovery up to global scalar and SOS
phase ambiguities (Theorem 4.1), the post-processing nonlinear local diffusion smoothing step, and
a joint standing-hypothesis non-vacuity witness:

1. **MOCCA Algorithm 3.2 and Theorem 4.1**: pipeline stages `moccaStepSensitivities`,
   `moccaStepNormSens`, `moccaStepSolveImage`, `moccaStepSosImage`, `moccaStepSosSens`,
   norm-squared positivity `coilSumSq_pos_of_isUnit_senseNormalMatrix`, uniqueness theorem
   `mocca_unique_reconstruction`, and Remark 3.3 item 7 unit-norm normalization
   `moccaNormalizeImage`.
2. **Nonlinear local smoothing**: `peronaMalikDiffusivity`, `smoothingNeighbors`,
   `smoothingNeighbor`, `smoothingWeight`, `smoothingTau`, `nonlinearLocalSmoothing`, positivity
   of $\tau_n$ for $2 \le N$, constant-image fixed-point invariance, and Section 3.4 errata
   verification `smoothing_printed_denom_zero_and_out_of_bounds`.
3. **Non-vacuity witness**: `exists_mocca_reconstruction_witness`.

## Main declarations

- `Papers.«arxiv-2403.12611».moccaStepSensitivities`,
  `Papers.«arxiv-2403.12611».moccaStepNormSens`,
  `Papers.«arxiv-2403.12611».moccaStepSolveImage`,
  `Papers.«arxiv-2403.12611».moccaStepSosImage`,
  `Papers.«arxiv-2403.12611».moccaStepSosSens`,
  `Papers.«arxiv-2403.12611».moccaNormalizeImage`,
  `Papers.«arxiv-2403.12611».sum_norm_sq_moccaNormalizeImage`,
  `Papers.«arxiv-2403.12611».coilSumSq_pos_of_isUnit_senseNormalMatrix`,
  `Papers.«arxiv-2403.12611».mocca_unique_reconstruction`,
  `Papers.«arxiv-2403.12611».exists_mocca_reconstruction_witness`.
- `Papers.«arxiv-2403.12611».peronaMalikDiffusivity`,
  `Papers.«arxiv-2403.12611».smoothingNeighbors`,
  `Papers.«arxiv-2403.12611».smoothingNeighbor`,
  `Papers.«arxiv-2403.12611».smoothingWeight`,
  `Papers.«arxiv-2403.12611».smoothingTau`,
  `Papers.«arxiv-2403.12611».nonlinearLocalSmoothing`,
  `Papers.«arxiv-2403.12611».smoothingTau_pos`,
  `Papers.«arxiv-2403.12611».nonlinearLocalSmoothing_const`,
  `Papers.«arxiv-2403.12611».smoothing_printed_denom_zero_and_out_of_bounds`.

## Source correspondence

- `Parallel-MRItrig_new.tex` Section 3.1: Algorithm 3.2 (`\label{alg2}`, `\label{AM}`,
  `\label{riesig}`) and Remark 3.3 item 7.
- `Parallel-MRItrig_new.tex` Section 3.4 (`\label{smoothing}`): nonlinear local smoothing with
  Perona–Malik diffusivity.
- `Parallel-MRItrig_new.tex` Section 4.1 (`\label{sec:ana1}`): Theorem 4.1 (`\label{theorec2}`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2403_12611

/-! ### 1. MOCCA Algorithm 3.2 and Theorem 4.1 (`\label{theorec2}`) -/

section MoccaAlgorithmAndUniqueness

/-- Step 3 of Algorithm 3.2: reconstruct coil sensitivities
$\mathbf{s}^{(j)} = \mathbf{W} \mathbf{c}^{(j)}$ from stacked calibration coefficients. -/
noncomputable def moccaStepSensitivities {N Nc L : ℕ}
    (c : Fin Nc → Grid2D L → ℂ) : Fin Nc → Grid2D N → ℂ :=
  fun j ↦ coilSensitivity (N := N) (c j)

lemma moccaStepSensitivities_def {N Nc L : ℕ} (c : Fin Nc → Grid2D L → ℂ) :
    moccaStepSensitivities (N := N) c = fun j ↦ coilSensitivity (N := N) (c j) := by rfl

@[simp, grind =] lemma moccaStepSensitivities_apply {N Nc L : ℕ}
    (c : Fin Nc → Grid2D L → ℂ) (j : Fin Nc) :
    moccaStepSensitivities (N := N) c j = coilSensitivity (N := N) (c j) := by rfl

/-- Steps 4–5 of Algorithm 3.2: threshold-normalize coil sensitivities at $\varepsilon$. -/
noncomputable def moccaStepNormSens {N Nc : ℕ} (ε : ℝ)
    (s : Fin Nc → Grid2D N → ℂ) : Fin Nc → Grid2D N → ℂ :=
  normCoilSensitivity ε s

lemma moccaStepNormSens_def {N Nc : ℕ} (ε : ℝ) (s : Fin Nc → Grid2D N → ℂ) :
    moccaStepNormSens ε s = normCoilSensitivity ε s := by rfl

@[simp, grind =] lemma moccaStepNormSens_apply {N Nc : ℕ} (ε : ℝ)
    (s : Fin Nc → Grid2D N → ℂ) (j : Fin Nc) (n : Grid2D N) :
    moccaStepNormSens ε s j n = normCoilSensitivity ε s j n := by rfl

/-- Step 6 of Algorithm 3.2: direct linear-system solve of the regularized SENSE equation
`\ref{riesig}`. -/
noncomputable def moccaStepSolveImage {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil yP : Fin Nc → Grid2D N → ℂ) : Grid2D N → ℂ :=
  (senseRegMatrix β ΛP sTil)⁻¹ *ᵥ senseRHS ΛP sTil yP

lemma moccaStepSolveImage_def {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil yP : Fin Nc → Grid2D N → ℂ) :
    moccaStepSolveImage β ΛP sTil yP =
      (senseRegMatrix β ΛP sTil)⁻¹ *ᵥ senseRHS ΛP sTil yP := by rfl

/-- Step 7 (image output) of Algorithm 3.2: take componentwise modulus $|\tilde{m}_n|$. -/
noncomputable def moccaStepSosImage {N : ℕ} (mTil : Grid2D N → ℂ) : Grid2D N → ℂ :=
  fun n ↦ (‖mTil n‖ : ℂ)

lemma moccaStepSosImage_def {N : ℕ} (mTil : Grid2D N → ℂ) :
    moccaStepSosImage mTil = fun n ↦ (‖mTil n‖ : ℂ) := by rfl

@[simp, grind =] lemma moccaStepSosImage_apply {N : ℕ} (mTil : Grid2D N → ℂ) (n : Grid2D N) :
    moccaStepSosImage mTil n = (‖mTil n‖ : ℂ) := by rfl

/-- Step 7 (sensitivity phase alignment) of Algorithm 3.2:
$\mathrm{sign}(\tilde{m}_n) \tilde{s}_n^{(j)}$. -/
noncomputable def moccaStepSosSens {N Nc : ℕ} (mTil : Grid2D N → ℂ)
    (sTil : Fin Nc → Grid2D N → ℂ) : Fin Nc → Grid2D N → ℂ :=
  fun j n ↦ complexSign (mTil n) * sTil j n

lemma moccaStepSosSens_def {N Nc : ℕ} (mTil : Grid2D N → ℂ)
    (sTil : Fin Nc → Grid2D N → ℂ) :
    moccaStepSosSens mTil sTil = fun j n ↦ complexSign (mTil n) * sTil j n := by rfl

@[simp, grind =] lemma moccaStepSosSens_apply {N Nc : ℕ} (mTil : Grid2D N → ℂ)
    (sTil : Fin Nc → Grid2D N → ℂ) (j : Fin Nc) (n : Grid2D N) :
    moccaStepSosSens mTil sTil j n = complexSign (mTil n) * sTil j n := by rfl

/-- Remark 3.3(7): $\ell^2$-normalization of a reconstructed image to unit Euclidean norm. -/
noncomputable def moccaNormalizeImage {N : ℕ} (mTil : Grid2D N → ℂ) : Grid2D N → ℂ :=
  ((Real.sqrt (∑ n : Grid2D N, ‖mTil n‖ ^ 2) : ℝ) : ℂ)⁻¹ • mTil

lemma moccaNormalizeImage_def {N : ℕ} (mTil : Grid2D N → ℂ) :
    moccaNormalizeImage mTil =
      ((Real.sqrt (∑ n : Grid2D N, ‖mTil n‖ ^ 2) : ℝ) : ℂ)⁻¹ • mTil := by rfl

/-- Remark 3.3(7): normalizing `moccaStepSosImage mTil` when `mTil ≠ 0` gives nonnegative real
entries of unit $\ell^2$-norm. -/
theorem sum_norm_sq_moccaNormalizeImage {N : ℕ} {mTil : Grid2D N → ℂ} (hm : mTil ≠ 0) :
    (∑ n : Grid2D N, ‖moccaNormalizeImage mTil n‖ ^ 2) = 1 ∧
      ∀ n : Grid2D N, ∃ r : ℝ, 0 ≤ r ∧
        moccaNormalizeImage (moccaStepSosImage mTil) n = (r : ℂ) := by
  have hpos : 0 < ∑ n : Grid2D N, ‖mTil n‖ ^ 2 := by
    have hne : ∃ n, mTil n ≠ 0 := by
      by_contra hzero; push Not at hzero; exact hm (funext hzero)
    rcases hne with ⟨n₀, hn₀⟩
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨n₀, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hn₀)⟩
  have hsqrt : 0 < Real.sqrt (∑ n : Grid2D N, ‖mTil n‖ ^ 2) := Real.sqrt_pos.mpr hpos
  refine ⟨?_, fun n ↦ ?_⟩
  · rw [moccaNormalizeImage_def]
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hsqrt, mul_pow, inv_pow, Real.sq_sqrt hpos.le,
      ← Finset.mul_sum, inv_mul_cancel₀ hpos.ne']
  · refine ⟨(Real.sqrt (∑ k : Grid2D N, ‖moccaStepSosImage mTil k‖ ^ 2))⁻¹ * ‖mTil n‖,
      mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _), ?_⟩
    rw [moccaNormalizeImage_def, Pi.smul_apply, smul_eq_mul, moccaStepSosImage_apply]
    push_cast; rfl

/-- Observation in the proof of Theorem 4.1: invertibility of the normalized SENSE normal matrix
forces strictly positive sensitivity energy $\sum_{j=0}^{N_c-1} |s_n^{(j)}|^2 > 0$ at every
pixel $n \in \Lambda_N$. -/
theorem coilSumSq_pos_of_isUnit_senseNormalMatrix {N Nc : ℕ} (ΛP : Finset (Grid2D N))
    (s : Fin Nc → Grid2D N → ℂ)
    (hunit : IsUnit (senseNormalMatrix ΛP (normCoilSensitivity 0 s))) :
    ∀ n : Grid2D N, 0 < coilSumSq s n := by
  intro n
  by_contra hle
  have hle0 : coilSumSq s n ≤ 0 := le_of_not_gt hle
  let e : Grid2D N → ℂ := Pi.single n (1 : ℂ)
  have hzero : ∀ j : Fin Nc, senseCoilMatrix ΛP (normCoilSensitivity 0 s j) *ᵥ e = 0 := by
    intro j
    rw [senseCoilMatrix_mulVec]
    have hmul : normCoilSensitivity 0 s j * e = 0 := by
      funext k
      by_cases hk : k = n
      · subst hk; simp [e, normCoilSensitivity_of_le j hle0]
      · simp [e, hk]
    rw [hmul, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hker : senseNormalMatrix ΛP (normCoilSensitivity 0 s) *ᵥ e = 0 :=
    (senseNormalMatrix_mulVec_eq_zero_iff ΛP (normCoilSensitivity 0 s) e).mpr hzero
  have he0 : e = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
    (hker.trans (Matrix.mulVec_zero _).symm)
  have h1 := congrFun he0 n
  simp [e] at h1

private lemma senseNormalMatrix_smul_of_norm_eq_one {N Nc : ℕ} (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    senseNormalMatrix ΛP (fun j ↦ u • sTil j) = senseNormalMatrix ΛP sTil := by
  have hu_mul : star u * u = 1 := by
    rw [RCLike.star_def, RCLike.conj_mul, hu]; simp
  rw [senseNormalMatrix_def, senseNormalMatrix_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hB : senseCoilMatrix ΛP (u • sTil j) = u • senseCoilMatrix ΛP (sTil j) := by
    rw [senseCoilMatrix_def, senseCoilMatrix_def]
    have hd : Matrix.diagonal (u • sTil j) = u • Matrix.diagonal (sTil j) := by
      ext a b; by_cases hab : a = b <;> simp [hab]
    rw [hd, Matrix.mul_smul]
  rw [hB, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hu_mul,
    one_smul]

private lemma normCoilSensitivity_zero_smul {N Nc : ℕ} {μ : ℂ} (hμ : μ ≠ 0)
    (s : Fin Nc → Grid2D N → ℂ) :
    normCoilSensitivity 0 (fun j ↦ μ • s j) =
      fun j ↦ complexSign μ • normCoilSensitivity 0 s j := by
  have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
  have hμ_sq_pos : 0 < ‖μ‖ ^ 2 := sq_pos_of_pos hμ_pos
  have hsum : ∀ n : Grid2D N, coilSumSq (fun j ↦ μ • s j) n = ‖μ‖ ^ 2 * coilSumSq s n := by
    intro n; simp [coilSumSq_def, mul_pow, ← Finset.mul_sum]
  funext j n
  rw [Pi.smul_apply, smul_eq_mul, normCoilSensitivity_def, hsum n]
  split_ifs with h1
  · have hs : 0 < coilSumSq s n := pos_of_mul_pos_right h1 (sq_nonneg _)
    rw [normCoilSensitivity_of_lt j hs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
      Complex.ofReal_mul, mul_inv, complexSign_of_ne_zero hμ]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · have hs : coilSumSq s n ≤ 0 := le_of_not_gt fun h ↦ h1 (mul_pos hμ_sq_pos h)
    rw [normCoilSensitivity_of_le j hs, mul_zero]

private lemma isUnit_mulVec_solve_unique {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : IsUnit A) {b x : α → ℂ} (hx : A *ᵥ x = b) :
    x = A⁻¹ *ᵥ b := by
  have hdet : IsUnit A.det := Matrix.isUnit_iff_isUnit_det A |>.mp hA
  rw [← hx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Theorem 4.1 (`\label{theorec2}`): Under the generalized trigonometric model, SOS condition,
1-dimensional calibration nullspace $\ker \mathbf{A}_M$, and invertibility of the unregularized
SENSE normal matrix, Algorithm 3.2 uniquely reconstructs $(\tilde{\mathbf{m}},
\tilde{\mathbf{s}}^{(j)})$ from subsampled $k$-space data $\mathcal{P} \mathbf{y}^{(j)}$. -/
theorem mocca_unique_reconstruction {N Nc M L : ℕ} [NeZero N] (hL : Odd L)
    (hMLN : M + L - 1 ≤ N) {ΛP : Finset (Grid2D N)}
    (hACS : acsSubgrid N (M + L - 1) ⊆ ΛP)
    {m : Grid2D N → ℂ} {c : Fin Nc → Grid2D L → ℂ}
    {s y yP : Fin Nc → Grid2D N → ℂ}
    (hs : ∀ j, s j = coilSensitivity (N := N) (c j))
    (hy : ∀ j, y j = kSpaceData m (s j))
    (hyP : ∀ j, yP j = samplingProj ΛP *ᵥ y j)
    (hker : Module.finrank ℂ (LinearMap.ker (moccaMatrix N M L yP).mulVecLin) = 1)
    (hunit : IsUnit (senseNormalMatrix ΛP (normCoilSensitivity 0 s)))
    {cHat : Fin Nc → Grid2D L → ℂ} (hcHat_ne : cHat ≠ 0)
    (hcHat_ker : moccaMatrix N M L yP *ᵥ Function.uncurry cHat = 0) :
    let sHat := moccaStepSensitivities (N := N) cHat
    let sTilHat := moccaStepNormSens 0 sHat
    let mTilHat := moccaStepSolveImage 0 ΛP sTilHat yP
    (∃! μ : ℂ, μ ≠ 0 ∧ cHat = μ • c ∧
      sHat = (fun j ↦ μ • s j) ∧
      sTilHat = (fun j ↦ complexSign μ • normCoilSensitivity 0 s j) ∧
      mTilHat = (complexSign μ)⁻¹ • (fun n ↦ m n * (Real.sqrt (coilSumSq s n) : ℂ))) ∧
    (senseNormalMatrix ΛP sTilHat = senseNormalMatrix ΛP (normCoilSensitivity 0 s) ∧
      IsUnit (senseNormalMatrix ΛP sTilHat)) ∧
    (∀ w : Grid2D N → ℂ,
      senseNormalMatrix ΛP sTilHat *ᵥ w = senseRHS ΛP sTilHat yP → w = mTilHat) ∧
    (moccaStepSosImage mTilHat = (fun n ↦ (sosImage y n : ℂ)) ∧
      ∀ j n, moccaStepSosSens mTilHat sTilHat j n = sosGamma m s n * s j n) := by
  intro sHat sTilHat mTilHat
  have hsum_pos : ∀ n : Grid2D N, 0 < coilSumSq s n :=
    coilSumSq_pos_of_isUnit_senseNormalMatrix ΛP s hunit
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hn0 : Grid2D N :=
      (⟨0, zero_mem_centeredGrid1D (NeZero.pos N)⟩, ⟨0, zero_mem_centeredGrid1D (NeZero.pos N)⟩)
    obtain ⟨j, hj⟩ := (coilSumSq_pos_iff s hn0).mp (hsum_pos hn0)
    apply hj
    rw [hs j, hc0, Pi.zero_apply, coilSensitivity_zero, Pi.zero_apply]
  have hc_vec_ne : Function.uncurry c ≠ 0 := by
    intro h0; apply hc_ne; funext j r
    exact congrFun h0 (j, r)
  have hc_mem : Function.uncurry c ∈ LinearMap.ker (moccaMatrix N M L yP).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hyP_fun : yP = fun j ↦ samplingProj ΛP *ᵥ y j := funext hyP
    rw [hyP_fun]
    exact moccaMatrix_samplingProj_mulVec_self_eq_zero hL hMLN hACS hs hy
  have hcHat_mem : Function.uncurry cHat ∈ LinearMap.ker (moccaMatrix N M L yP).mulVecLin := by
    rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  let v₀ : LinearMap.ker (moccaMatrix N M L yP).mulVecLin := ⟨Function.uncurry c, hc_mem⟩
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ hc_vec_ne (congrArg Subtype.val h)
  obtain ⟨μ, hμ_eq⟩ := (finrank_eq_one_iff_of_ne_zero' v₀ hv₀_ne).mp hker ⟨_, hcHat_mem⟩
  have hcHat_eq : cHat = μ • c := by
    have hval := congrArg Subtype.val hμ_eq
    funext j r
    simpa [v₀] using (congrFun hval (j, r)).symm
  have hμ_ne : μ ≠ 0 := by
    intro h0; apply hcHat_ne; rw [hcHat_eq, h0, zero_smul]
  have hsHat_eq : sHat = fun j ↦ μ • s j := by
    funext j
    dsimp only [sHat]
    rw [moccaStepSensitivities_apply, hcHat_eq, Pi.smul_apply, coilSensitivity_smul, hs j]
  have hsTilHat_eq : sTilHat = fun j ↦ complexSign μ • normCoilSensitivity 0 s j := by
    dsimp only [sTilHat]
    rw [moccaStepNormSens_def, hsHat_eq, normCoilSensitivity_zero_smul hμ_ne s]
  let u : ℂ := complexSign μ
  have hu_norm : ‖u‖ = 1 := norm_complexSign_of_ne_zero hμ_ne
  have hu_ne : u ≠ 0 := complexSign_eq_zero_iff.not.mpr hμ_ne
  have hnormMat : senseNormalMatrix ΛP sTilHat =
      senseNormalMatrix ΛP (normCoilSensitivity 0 s) := by
    rw [hsTilHat_eq]
    exact senseNormalMatrix_smul_of_norm_eq_one ΛP (normCoilSensitivity 0 s) hu_norm
  have hunitHat : IsUnit (senseNormalMatrix ΛP sTilHat) := hnormMat ▸ hunit
  let mTilTrue : Grid2D N → ℂ := fun n ↦ m n * (Real.sqrt (coilSumSq s n) : ℂ)
  have hsolve_true :
      senseNormalMatrix ΛP sTilHat *ᵥ (u⁻¹ • mTilTrue) = senseRHS ΛP sTilHat yP := by
    rw [senseNormalMatrix_mulVec, senseRHS_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [senseCoilMatrix_mulVec, hyP j, samplingProj_mulVec_idem, hy j, kSpaceData_def]
    congr 1; congr 1; funext n
    have hsj : sTilHat j n = u * ((Real.sqrt (coilSumSq s n) : ℂ)⁻¹ * s j n) := by
      rw [hsTilHat_eq]; simp [normCoilSensitivity_of_lt j (hsum_pos n), u]
    have hsqrt_ne : (Real.sqrt (coilSumSq s n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hsum_pos n)).ne'
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hsj, mTilTrue]
    field_simp [hu_ne, hsqrt_ne]
  have hmTilHat_eq : mTilHat = u⁻¹ • mTilTrue := by
    have hinv := isUnit_mulVec_solve_unique hunitHat hsolve_true
    dsimp only [mTilHat]
    rw [moccaStepSolveImage_def, senseRegMatrix_zero]
    exact hinv.symm
  have hsolve_uniq : ∀ w : Grid2D N → ℂ,
      senseNormalMatrix ΛP sTilHat *ᵥ w = senseRHS ΛP sTilHat yP → w = mTilHat := by
    intro w hw
    dsimp only [mTilHat]
    rw [isUnit_mulVec_solve_unique hunitHat hw, moccaStepSolveImage_def, senseRegMatrix_zero]
  have hsos_img : moccaStepSosImage mTilHat = (fun n ↦ (sosImage y n : ℂ)) := by
    funext n
    have hy_fun : y = fun j ↦ kSpaceData m (s j) := funext hy
    rw [moccaStepSosImage_apply, hmTilHat_eq, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv,
      hu_norm, inv_one, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), hy_fun, sosImage_kSpaceData]
  have hsos_sens : ∀ j n, moccaStepSosSens mTilHat sTilHat j n = sosGamma m s n * s j n := by
    intro j n
    have hsqrt_pos : 0 < Real.sqrt (coilSumSq s n) := Real.sqrt_pos.mpr (hsum_pos n)
    have hstar : star u = u⁻¹ := by
      rw [← mul_one (star u), ← mul_inv_cancel₀ hu_ne, ← mul_assoc]
      have h1 : star u * u = 1 := by rw [RCLike.star_def, RCLike.conj_mul, hu_norm]; simp
      rw [h1, one_mul]
    rw [moccaStepSosSens_apply, hmTilHat_eq, Pi.smul_apply, smul_eq_mul, ← hstar, hsTilHat_eq]
    dsimp only [Pi.smul_apply, smul_eq_mul]
    rw [normCoilSensitivity_of_lt j (hsum_pos n), sosGamma_of_pos m (hsum_pos n)]
    change complexSign (star u * (m n * (Real.sqrt (coilSumSq s n) : ℂ))) *
      (u * ((Real.sqrt (coilSumSq s n) : ℂ)⁻¹ * s j n)) = _
    rw [complexSign_phase_cancel_star hu_norm]
    have hr : m n * (Real.sqrt (coilSumSq s n) : ℂ) = Real.sqrt (coilSumSq s n) • m n := by
      rw [Complex.real_smul]; ring
    rw [hr, complexSign_smul_of_pos hsqrt_pos, mul_assoc]
  refine ⟨⟨μ, ⟨hμ_ne, hcHat_eq, hsHat_eq, hsTilHat_eq, hmTilHat_eq⟩, fun μ' hμ' ↦ ?_⟩,
    ⟨hnormMat, hunitHat⟩, hsolve_uniq, hsos_img, hsos_sens⟩
  obtain ⟨j₀, r₀, hj₀⟩ : ∃ j r, c j r ≠ 0 := by
    by_contra hzero; push Not at hzero; exact hc_ne (funext fun j ↦ funext (hzero j))
  have hpt : μ' * c j₀ r₀ = μ * c j₀ r₀ := by
    have h1 := congrFun (congrFun hμ'.2.1 j₀) r₀
    have h2 := congrFun (congrFun hcHat_eq j₀) r₀
    simpa [Pi.smul_apply, smul_eq_mul] using h1.symm.trans h2
  exact mul_right_cancel₀ hj₀ hpt

end MoccaAlgorithmAndUniqueness

/-! ### 2. Nonlinear Local Smoothing (Section 3.4) -/

section NonlinearSmoothing

/-- Perona–Malik edge-stopping diffusivity $g(s) = \frac{1}{1 + s^2 / \lambda}$. -/
noncomputable def peronaMalikDiffusivity (lam s : ℝ) : ℝ :=
  1 / (1 + s ^ 2 / lam)

lemma peronaMalikDiffusivity_def (lam s : ℝ) :
    peronaMalikDiffusivity lam s = 1 / (1 + s ^ 2 / lam) := by rfl

lemma peronaMalikDiffusivity_pos {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    0 < peronaMalikDiffusivity lam s := by
  rw [peronaMalikDiffusivity_def]
  exact div_pos one_pos (add_pos_of_pos_of_nonneg one_pos (div_nonneg (sq_nonneg s) hlam.le))

lemma peronaMalikDiffusivity_le_one {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    peronaMalikDiffusivity lam s ≤ 1 := by
  rw [peronaMalikDiffusivity_def]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (div_nonneg (sq_nonneg s) hlam.le))
    (add_pos_of_pos_of_nonneg one_pos (div_nonneg (sq_nonneg s) hlam.le)).le

/-- Active $3 \times 3$ smoothing offsets $r \in (\Lambda_3 \setminus \{0\})$ around pixel $n$
such that $n - r \in \Lambda_N$ (Neumann boundary truncation on `Grid2D N`). -/
def smoothingNeighbors {N : ℕ} (n : Grid2D N) : Finset (Grid2D 3) :=
  Finset.univ.filter fun r : Grid2D 3 ↦
    ((r.1 : ℤ), (r.2 : ℤ)) ≠ (0, 0) ∧
      ((n.1 : ℤ) - (r.1 : ℤ), (n.2 : ℤ) - (r.2 : ℤ)) ∈ centeredGrid2D N

lemma smoothingNeighbors_def {N : ℕ} (n : Grid2D N) :
    smoothingNeighbors n = Finset.univ.filter fun r : Grid2D 3 ↦
      ((r.1 : ℤ), (r.2 : ℤ)) ≠ (0, 0) ∧
        ((n.1 : ℤ) - (r.1 : ℤ), (n.2 : ℤ) - (r.2 : ℤ)) ∈ centeredGrid2D N := by rfl

@[simp, grind =] lemma mem_smoothingNeighbors {N : ℕ} {n : Grid2D N} {r : Grid2D 3} :
    r ∈ smoothingNeighbors n ↔
      ((r.1 : ℤ), (r.2 : ℤ)) ≠ (0, 0) ∧
        ((n.1 : ℤ) - (r.1 : ℤ), (n.2 : ℤ) - (r.2 : ℤ)) ∈ centeredGrid2D N := by
  simp [smoothingNeighbors]

/-- Neighbor pixel $n - r$ inside `Grid2D N` when $n - r \in \Lambda_N$, defaulting to $n$ outside
the boundary. -/
def smoothingNeighbor {N : ℕ} (n : Grid2D N) (r : Grid2D 3) : Grid2D N :=
  if h : ((n.1 : ℤ) - (r.1 : ℤ), (n.2 : ℤ) - (r.2 : ℤ)) ∈ centeredGrid2D N then
    (⟨(n.1 : ℤ) - (r.1 : ℤ), (mem_centeredGrid2D.mp h).1⟩,
     ⟨(n.2 : ℤ) - (r.2 : ℤ), (mem_centeredGrid2D.mp h).2⟩)
  else n

lemma smoothingNeighbor_def {N : ℕ} (n : Grid2D N) (r : Grid2D 3) :
    smoothingNeighbor n r =
      if h : ((n.1 : ℤ) - (r.1 : ℤ), (n.2 : ℤ) - (r.2 : ℤ)) ∈ centeredGrid2D N then
        (⟨(n.1 : ℤ) - (r.1 : ℤ), (mem_centeredGrid2D.mp h).1⟩,
         ⟨(n.2 : ℤ) - (r.2 : ℤ), (mem_centeredGrid2D.mp h).2⟩)
      else n := by rfl

lemma smoothingNeighbor_eq_subModGrid2D {N : ℕ} [NeZero N] {n : Grid2D N} {r : Grid2D 3}
    (hr : r ∈ smoothingNeighbors n) :
    smoothingNeighbor n r = subModGrid2D N n r := by
  have hmem := (mem_smoothingNeighbors.mp hr).2
  have hcoord := mem_centeredGrid2D.mp hmem
  rw [smoothingNeighbor_def]
  split_ifs
  apply Prod.ext
  · apply Subtype.ext
    rw [subModGrid2D_fst, coe_toGrid1D, modCenteredInt_eq_of_mem hcoord.1]
  · apply Subtype.ext
    rw [subModGrid2D_snd, coe_toGrid1D, modCenteredInt_eq_of_mem hcoord.2]

private lemma smoothingOffset_sq_norm_pos {r : Grid2D 3}
    (hr : ((r.1 : ℤ), (r.2 : ℤ)) ≠ (0, 0)) :
    (0 : ℝ) < (((r.1 : ℤ) ^ 2 + (r.2 : ℤ) ^ 2 : ℤ) : ℝ) := by
  have hsq1 : 0 ≤ (r.1 : ℤ) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (r.2 : ℤ) ^ 2 := sq_nonneg _
  have hpos : (0 : ℤ) < (r.1 : ℤ) ^ 2 + (r.2 : ℤ) ^ 2 := by
    by_cases hr1 : (r.1 : ℤ) = 0
    · have hr2 : (r.2 : ℤ) ≠ 0 := fun h ↦ hr (Prod.ext hr1 h)
      have h2 : 0 < (r.2 : ℤ) ^ 2 := sq_pos_iff.mpr hr2
      omega
    · have h1 : 0 < (r.1 : ℤ) ^ 2 := sq_pos_iff.mpr hr1
      omega
  exact Int.cast_pos.mpr hpos

/-- For $N \ge 2$, every pixel $n \in \Lambda_N$ has at least one in-bounds neighbor in
`smoothingNeighbors n`. -/
theorem smoothingNeighbors_nonempty {N : ℕ} (hN : 2 ≤ N) (n : Grid2D N) :
    (smoothingNeighbors n).Nonempty := by
  have hn1 := mem_centeredGrid1D.mp n.1.2
  have h3_1 : (1 : ℤ) ∈ centeredGrid1D 3 := by rw [mem_centeredGrid1D]; omega
  have h3_neg1 : (-1 : ℤ) ∈ centeredGrid1D 3 := by rw [mem_centeredGrid1D]; omega
  have h3_0 : (0 : ℤ) ∈ centeredGrid1D 3 := zero_mem_centeredGrid1D (by omega)
  by_cases hsub : (n.1 : ℤ) - 1 ∈ centeredGrid1D N
  · refine ⟨(⟨1, h3_1⟩, ⟨0, h3_0⟩), mem_smoothingNeighbors.mpr ⟨by simp, ?_⟩⟩
    exact mem_centeredGrid2D.mpr ⟨hsub, by simp⟩
  · have hadd : (n.1 : ℤ) - (-1 : ℤ) ∈ centeredGrid1D N := by
      rw [mem_centeredGrid1D] at hsub ⊢; omega
    refine ⟨(⟨-1, h3_neg1⟩, ⟨0, h3_0⟩), mem_smoothingNeighbors.mpr ⟨by simp, ?_⟩⟩
    exact mem_centeredGrid2D.mpr ⟨hadd, by simp⟩

/-- Inverse-squared-offset smoothing weight $g(\|m_n - m_{n-r}\|) / \|r\|^2$. -/
noncomputable def smoothingWeight {N : ℕ} (g : ℝ → ℝ) (m : Grid2D N → ℂ)
    (n : Grid2D N) (r : Grid2D 3) : ℝ :=
  g ‖m n - m (smoothingNeighbor n r)‖ / (((r.1 : ℤ) ^ 2 + (r.2 : ℤ) ^ 2 : ℤ) : ℝ)

lemma smoothingWeight_def {N : ℕ} (g : ℝ → ℝ) (m : Grid2D N → ℂ)
    (n : Grid2D N) (r : Grid2D 3) :
    smoothingWeight g m n r =
      g ‖m n - m (smoothingNeighbor n r)‖ / (((r.1 : ℤ) ^ 2 + (r.2 : ℤ) ^ 2 : ℤ) : ℝ) := by rfl

/-- Adaptive local step size $\tau_n = (\sum_r \|r\|^{-2})^{-1}$ from Section 3.4. -/
noncomputable def smoothingTau {N : ℕ} (n : Grid2D N) : ℝ :=
  (∑ r ∈ smoothingNeighbors n, (((r.1 : ℤ) ^ 2 + (r.2 : ℤ) ^ 2 : ℤ) : ℝ)⁻¹)⁻¹

lemma smoothingTau_def {N : ℕ} (n : Grid2D N) :
    smoothingTau n =
      (∑ r ∈ smoothingNeighbors n, (((r.1 : ℤ) ^ 2 + (r.2 : ℤ) ^ 2 : ℤ) : ℝ)⁻¹)⁻¹ := by rfl

/-- For $N \ge 2$, the local smoothing step size $\tau_n$ is strictly positive at every pixel. -/
theorem smoothingTau_pos {N : ℕ} (hN : 2 ≤ N) (n : Grid2D N) : 0 < smoothingTau n := by
  rw [smoothingTau_def, inv_pos]
  refine Finset.sum_pos (fun r hr ↦ ?_) (smoothingNeighbors_nonempty hN n)
  exact inv_pos.mpr (smoothingOffset_sq_norm_pos (mem_smoothingNeighbors.mp hr).1)

/-- One step of the Section 3.4 nonlinear local diffusion smoothing operator. -/
noncomputable def nonlinearLocalSmoothing {N : ℕ} (g : ℝ → ℝ)
    (m : Grid2D N → ℂ) (n : Grid2D N) : ℂ :=
  m n + (smoothingTau n : ℂ) * ∑ r ∈ smoothingNeighbors n,
    (smoothingWeight g m n r : ℂ) * (m (smoothingNeighbor n r) - m n)

lemma nonlinearLocalSmoothing_def {N : ℕ} (g : ℝ → ℝ) (m : Grid2D N → ℂ) (n : Grid2D N) :
    nonlinearLocalSmoothing g m n =
      m n + (smoothingTau n : ℂ) * ∑ r ∈ smoothingNeighbors n,
        (smoothingWeight g m n r : ℂ) * (m (smoothingNeighbor n r) - m n) := by rfl

/-- Constant images are fixed points of `nonlinearLocalSmoothing`. -/
theorem nonlinearLocalSmoothing_const {N : ℕ} (g : ℝ → ℝ) (c : ℂ) :
    nonlinearLocalSmoothing g (fun _ : Grid2D N ↦ c) = fun _ ↦ c := by
  funext n
  rw [nonlinearLocalSmoothing_def]
  simp

/-- Section 3.4 errata verification (`Parallel-MRItrig_new.tex:730-735`): for $N \ge 4$, the
printed denominator $\|n - r\|^2$ can vanish at a nonzero offset $r \in \Lambda_3 \setminus \{0\}$
and the omitted constraint $n - r \in \Lambda_N$ fails at boundary pixels, whereas the repaired
local smoothing step size satisfies $\tau_n > 0$ at every pixel whenever $N \ge 2$. -/
theorem smoothing_printed_denom_zero_and_out_of_bounds :
    (∀ {N : ℕ} (hN : 4 ≤ N),
      let n : Grid2D N :=
        (⟨1, by rw [mem_centeredGrid1D]; omega⟩, ⟨0, zero_mem_centeredGrid1D (by omega)⟩)
      let r : Grid2D 3 :=
        (⟨1, by rw [mem_centeredGrid1D]; omega⟩, ⟨0, zero_mem_centeredGrid1D (by omega)⟩)
      let nB : Grid2D N :=
        (⟨((N : ℤ) + 1) / 2 - 1, by rw [mem_centeredGrid1D]; omega⟩,
          ⟨0, zero_mem_centeredGrid1D (by omega)⟩)
      let rB : Grid2D 3 :=
        (⟨-1, by rw [mem_centeredGrid1D]; omega⟩, ⟨0, zero_mem_centeredGrid1D (by omega)⟩)
      ((r.1 : ℤ), (r.2 : ℤ)) ≠ (0, 0) ∧
        ((n.1 : ℤ) - (r.1 : ℤ)) ^ 2 + ((n.2 : ℤ) - (r.2 : ℤ)) ^ 2 = 0 ∧
        ((nB.1 : ℤ) - (rB.1 : ℤ), (nB.2 : ℤ) - (rB.2 : ℤ)) ∉ centeredGrid2D N) ∧
    (∀ {N : ℕ}, 2 ≤ N → ∀ n : Grid2D N, 0 < smoothingTau n) := by
  refine ⟨fun {N} hN ↦ ?_, fun {N} hN n ↦ smoothingTau_pos hN n⟩
  intro n r nB rB
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [r]; simp
  · dsimp only [n, r]; norm_num
  · intro hmem
    rw [mem_centeredGrid2D, mem_centeredGrid1D] at hmem
    dsimp only [nB, rB] at hmem
    omega

end NonlinearSmoothing

/-! ### 3. Joint Standing-Hypothesis Non-Vacuity Witness -/

section NonVacuityWitness

/-- Explicit non-vacuity witness satisfying all hypotheses of `mocca_unique_reconstruction`
simultaneously on `N = 4`, `Nc = 2`, `M = 1`, `L = 1`, `ΛP = Finset.univ` with nonvanishing
coils and nontrivial magnetization image. -/
theorem exists_mocca_reconstruction_witness :
    ∃ (N Nc M L : ℕ) (_ : NeZero N) (ΛP : Finset (Grid2D N))
      (m : Grid2D N → ℂ) (c : Fin Nc → Grid2D L → ℂ)
      (s y yP : Fin Nc → Grid2D N → ℂ) (cHat : Fin Nc → Grid2D L → ℂ),
      2 ≤ N ∧ 2 ≤ Nc ∧ Odd L ∧ M + L - 1 ≤ N ∧
      acsSubgrid N (M + L - 1) ⊆ ΛP ∧
      (∀ j, s j = coilSensitivity (N := N) (c j)) ∧
      (∀ j, y j = kSpaceData m (s j)) ∧
      (∀ j, yP j = samplingProj ΛP *ᵥ y j) ∧
      Module.finrank ℂ (LinearMap.ker (moccaMatrix N M L yP).mulVecLin) = 1 ∧
      IsUnit (senseNormalMatrix ΛP (normCoilSensitivity 0 s)) ∧
      cHat ≠ 0 ∧ moccaMatrix N M L yP *ᵥ Function.uncurry cHat = 0 := by
  have : NeZero 4 := ⟨by decide⟩
  let ΛP : Finset (Grid2D 4) := Finset.univ
  let m : Grid2D 4 → ℂ := fun _ ↦ 1
  let c : Fin 2 → Grid2D 1 → ℂ := fun _ _ ↦ 1
  let s : Fin 2 → Grid2D 4 → ℂ := fun j ↦ coilSensitivity (N := 4) (c j)
  let y : Fin 2 → Grid2D 4 → ℂ := fun j ↦ kSpaceData m (s j)
  let yP : Fin 2 → Grid2D 4 → ℂ := fun j ↦ samplingProj ΛP *ᵥ y j
  have hs : ∀ j, s j = coilSensitivity (N := 4) (c j) := fun _ ↦ rfl
  have hy : ∀ j, y j = kSpaceData m (s j) := fun _ ↦ rfl
  have hyP : ∀ j, yP j = samplingProj ΛP *ᵥ y j := fun _ ↦ rfl
  have h1 : (0 : ℤ) ∈ centeredGrid1D 1 := zero_mem_centeredGrid1D le_rfl
  let z0 : Grid2D 1 := (⟨0, h1⟩, ⟨0, h1⟩)
  have hz0 : ∀ r : Grid2D 1, r = z0 := fun r ↦ by
    have hr1 : (r.1 : ℤ) = 0 := by have := mem_centeredGrid1D.mp r.1.2; omega
    have hr2 : (r.2 : ℤ) = 0 := by have := mem_centeredGrid1D.mp r.2.2; omega
    exact Prod.ext (Subtype.ext hr1) (Subtype.ext hr2)
  have hs_val : ∀ j n, s j n = 1 := fun j n ↦ by
    rw [hs j, coilSensitivity_apply]
    rw [Finset.sum_eq_single z0 (fun r _ hr ↦ False.elim (hr (hz0 r)))
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp [z0, c]
  have hy_z0 : ∀ j : Fin 2, y j (⟨0, zero_mem_centeredGrid1D (by omega)⟩,
      ⟨0, zero_mem_centeredGrid1D (by omega)⟩) = 16 := fun j ↦ by
    rw [hy j, kSpaceData_apply, Matrix.mulVec, dotProduct]
    have hterm : ∀ n : Grid2D 4,
        centeredDFT2D 4 (⟨0, zero_mem_centeredGrid1D (by omega)⟩,
          ⟨0, zero_mem_centeredGrid1D (by omega)⟩) n * (m * s j) n = 1 := fun n ↦ by
      simp [m, hs_val j n]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_grid2D, nsmul_eq_mul, mul_one]
    norm_num
  have hker_mem : Function.uncurry c ∈ LinearMap.ker (moccaMatrix 4 1 1 yP).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact moccaMatrix_samplingProj_mulVec_self_eq_zero (by decide) (by omega)
      (Finset.subset_univ _) hs hy
  have hker_dim : Module.finrank ℂ (LinearMap.ker (moccaMatrix 4 1 1 yP).mulVecLin) = 1 := by
    let v₀ : LinearMap.ker (moccaMatrix 4 1 1 yP).mulVecLin := ⟨Function.uncurry c, hker_mem⟩
    have hv₀ : v₀ ≠ 0 := fun h ↦ by
      have hval := congrFun (congrArg Subtype.val h) ((0 : Fin 2), z0)
      simp [v₀, c] at hval
    refine (finrank_eq_one_iff_of_ne_zero' v₀ hv₀).mpr fun ⟨w, hw⟩ ↦ ?_
    refine ⟨w ((0 : Fin 2), z0), Subtype.ext ?_⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
    have hrow0 := congrFun hw ((0 : Fin 2), z0)
    rw [moccaMatrix_mulVec_apply, Pi.zero_apply] at hrow0
    have h4 : (⟨0, zero_mem_centeredGrid1D (by omega)⟩,
        ⟨0, zero_mem_centeredGrid1D (by omega)⟩) = subModGrid2D 4 z0 z0 := by
      apply Prod.ext
      · apply Subtype.ext
        rw [subModGrid2D_fst, coe_toGrid1D]
        simp [z0]
      · apply Subtype.ext
        rw [subModGrid2D_snd, coe_toGrid1D]
        simp [z0]
    have hyP_eq : ∀ j, dataBlockMatrix 4 1 1 (yP j) z0 z0 = 16 := fun j ↦ by
      rw [dataBlockMatrix_apply, hyP j, samplingProj_univ, Matrix.one_mulVec, ← h4]
      exact hy_z0 j
    have heq : w ((1 : Fin 2), z0) = w ((0 : Fin 2), z0) := by
      have hterm0 : (∑ l ∈ Finset.univ.erase (0 : Fin 2),
          ((dataBlockMatrix 4 1 1 (yP 0) *ᵥ fun r ↦ w (l, r)) z0 -
            (dataBlockMatrix 4 1 1 (yP l) *ᵥ fun r ↦ w (0, r)) z0)) =
          16 * w ((1 : Fin 2), z0) - 16 * w ((0 : Fin 2), z0) := by
        have her : Finset.univ.erase (0 : Fin 2) = {(1 : Fin 2)} := by decide
        rw [her, Finset.sum_singleton, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single z0 (fun r _ hr ↦ False.elim (hr (hz0 r)))
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        rw [Finset.sum_eq_single z0 (fun r _ hr ↦ False.elim (hr (hz0 r)))
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        rw [hyP_eq 0]
      rw [hterm0] at hrow0
      exact sub_eq_zero.mp (mul_left_cancel₀ (show (16 : ℂ) ≠ 0 by norm_num)
        (by linear_combination hrow0))
    funext ⟨j, r⟩
    rw [hz0 r]
    fin_cases j <;> simp [v₀, c, heq]
  have hunit : IsUnit (senseNormalMatrix ΛP (normCoilSensitivity 0 s)) := by
    have hnorm : ∀ n : Grid2D 4, coilSumSq (normCoilSensitivity 0 s) n = 1 := fun n ↦
      coilSumSq_normCoilSensitivity_of_lt le_rfl (by simp [coilSumSq_def, hs_val])
    rw [senseNormalMatrix_univ_of_coilSumSq_eq_one hnorm]
    refine IsUnit.of_mul_eq_one ((16⁻¹ : ℂ) • 1) ?_
    rw [smul_mul_smul_comm]
    norm_num
  have hc_ne : c ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) z0
    simp [c] at h0
  exact ⟨4, 2, 1, 1, inferInstance, ΛP, m, c, s, y, yP, c,
    by decide, by decide, by decide, by omega, Finset.subset_univ _,
    hs, hy, hyP, hker_dim, hunit, hc_ne,
    (LinearMap.mem_ker.mp hker_mem)⟩

end NonVacuityWitness

end Papers.arxiv_2403_12611
