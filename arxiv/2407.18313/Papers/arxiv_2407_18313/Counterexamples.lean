module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan de Leeuw, "Majorizing Stress Formula
   Two", arXiv:2407.18313, https://arxiv.org/abs/2407.18313. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2407.18313/README.md.
-/

public import Papers.arxiv_2407_18313.DeLeeuwStoop
public import Papers.arxiv_2407_18313.Derivatives

/-!
# Counterexamples for Source Discrepancies and Joint Non-Vacuity Witnesses

Explicit counterexamples on genuine MDS instances (`IsMDSWeights W`, `IsMDSDissim Delta`, and
regular configurations `0 < \eta_2^2(X)`) demonstrating why the sharpened hypotheses and repaired
formulas in `Basic.lean`, `DeLeeuwStoop.lean`, `Majorization.lean`, and `Derivatives.lean` are
necessary, followed by joint non-vacuity witnesses showing that all standing and local hypotheses
of the paper's main theorems are simultaneously satisfiable on non-degenerate configurations.

## Main declarations

* `counterexample_stress_numerator_sign`: literal numerator `\sum w_{ij}(\delta_{ij} - d_{ij}^2)`
  in Equations `(1)` and `(2)` can be strictly negative while `\sigma_R(X) > 0`.
* `counterexample_const_dissim_min_attained`: in `n - 1 = 2` dimensions with equal weights and
  constant positive dissimilarities `\delta = 1`, the infimum `1` of `\sigma_2` IS attained.
* `counterexample_omega_missing_sigma2_factor`: literal Equation `(14)` omits `\sigma_2(Y)` before
  `\mathrm{tr}(X^T M(X) X)` and fails even at `X = Y`.
* `counterexample_matM_ineq_at_zero`: Lemma `\ref{lem:neweq}` (`(16a)`) fails at `Y = 0`.
* `counterexample_thm_main_without_regularity`: Theorem `\ref{thm:main}` never leaves the tie
  hyperplane `d_{10}(X^{(k)}) = 0` when `\sigma_2(X^{(0)}) \le 1` holds without
  `d_{ij}(X^{(k)}) > 0`.
* `counterexample_emergency_non_strict_curvature`: Equation `(24)` fails when
  `\mathrm{tr}(Y^T U(X) Y) = 0`.
* `counterexample_eta2Sq_grad_factor_two`: Equation `(26b)` has a spurious factor of `2`
  compared to `(28b)`.
* `counterexample_stationary_not_fixed_uncentered`,
  `counterexample_stationary_not_fixed_centered`: Equation `(29)` and the Section 5 Theorem fail
  without column centering or `\ker(U(X)) = \mathrm{span}\{\mathbf{1}\}`.
* `exists_joint_regular_smacof2_witness`: simultaneous witness for all main theorem hypotheses.
-/

@[expose] public section

namespace Papers.arxiv_2407_18313

open Matrix Finset

/-! ### 1. Reusable `n = 3` and Symmetric Pseudoinverse Helpers -/

private lemma isMDSWeights_equalWeights3 : IsMDSWeights (equalWeights 3) :=
  isMDSWeights_equalWeights (by omega)

private lemma equalWeights3_one_zero : equalWeights 3 1 0 = 1 / 3 := by
  simp [equalWeights_def]

private lemma equalWeights3_two_zero : equalWeights 3 2 0 = 1 / 3 := by
  simp [equalWeights_def]

private lemma equalWeights3_two_one : equalWeights 3 2 1 = 1 / 3 := by
  simp [equalWeights_def]

private lemma sum_fin3_strict_lower (f : Fin 3 → Fin 3 → ℝ) :
    (∑ i : Fin 3, ∑ j ∈ univ.filter (· < i), f i j) = f 1 0 + f 2 0 + f 2 1 := by
  rw [Fin.sum_univ_three]
  have hf0 : (univ.filter (· < (0 : Fin 3))) = ∅ := by decide
  have hf1 : (univ.filter (· < (1 : Fin 3))) = {0} := by decide
  have hf2 : (univ.filter (· < (2 : Fin 3))) = {0, 1} := by decide
  rw [hf0, hf1, hf2, sum_empty, sum_singleton,
    sum_pair (by decide : (0 : Fin 3) ≠ 1), zero_add, add_assoc]

private lemma sum_fin3_strict_lower_mat (f : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) :
    (∑ i : Fin 3, ∑ j ∈ univ.filter (· < i), f i j) = f 1 0 + f 2 0 + f 2 1 := by
  rw [Fin.sum_univ_three]
  have hf0 : (univ.filter (· < (0 : Fin 3))) = ∅ := by decide
  have hf1 : (univ.filter (· < (1 : Fin 3))) = {0} := by decide
  have hf2 : (univ.filter (· < (2 : Fin 3))) = {0, 1} := by decide
  rw [hf0, hf1, hf2, sum_empty, sum_singleton,
    sum_pair (by decide : (0 : Fin 3) ≠ 1), zero_add, add_assoc]

private lemma pairDist_fin3_col1 (x0 x1 x2 : ℝ) :
    let X : Matrix (Fin 3) (Fin 1) ℝ := !![x0; x1; x2]
    pairDist 1 0 X = |x1 - x0| ∧ pairDist 2 0 X = |x2 - x0| ∧ pairDist 2 1 X = |x2 - x1| := by
  intro X
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [pairDist_def, X, Real.sqrt_sq_eq_abs]

private lemma pairDist_fin3_unit_vals (x0 x1 x2 : ℝ)
    (h10 : |x1 - x0| = 1) (h20 : |x2 - x0| = 2) (h21 : |x2 - x1| = 1) :
    let W := equalWeights 3
    let X : Matrix (Fin 3) (Fin 1) ℝ := !![x0; x1; x2]
    pairDist 1 0 X = 1 ∧ pairDist 2 0 X = 2 ∧ pairDist 2 1 X = 1 ∧ dbar W X = 4 / 3 := by
  intro W X
  rcases pairDist_fin3_col1 x0 x1 x2 with ⟨hd10, hd20, hd21⟩
  have hd10' : pairDist 1 0 X = 1 := hd10.trans h10
  have hd20' : pairDist 2 0 X = 2 := hd20.trans h20
  have hd21' : pairDist 2 1 X = 1 := hd21.trans h21
  refine ⟨hd10', hd20', hd21', ?_⟩
  rw [dbar_def, sum_fin3_strict_lower]
  simp only [W, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
    hd10', hd20', hd21']
  norm_num

private lemma basisLaplacian_fin3_col1 (x0 x1 x2 : ℝ) :
    let X : Matrix (Fin 3) (Fin 1) ℝ := !![x0; x1; x2]
    basisLaplacian 1 0 * X = !![x0 - x1; x1 - x0; 0] ∧
      basisLaplacian 2 0 * X = !![x0 - x2; 0; x2 - x0] ∧
      basisLaplacian 2 1 * X = !![0; x1 - x2; x2 - x1] := by
  intro X
  refine ⟨?_, ?_, ?_⟩ <;>
    · ext i s
      fin_cases i <;> fin_cases s <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, basisLaplacian_apply, X] <;> ring

private lemma transpose_pinv_of_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A) :
    (Matrix.pinv A)ᵀ = Matrix.pinv A := by
  have hmp : Matrix.IsMoorePenroseInverse A (Matrix.pinv A)ᵀ := by
    rw [Matrix.isMoorePenroseInverse_iff]
    have h1 : A * (Matrix.pinv A)ᵀ * A = A := by
      have ht := congrArg Matrix.transpose (mul_pinv_mul_self A)
      simpa only [transpose_mul, hA, Matrix.mul_assoc] using ht
    have h2 : (Matrix.pinv A)ᵀ * A * (Matrix.pinv A)ᵀ = (Matrix.pinv A)ᵀ := by
      have ht := congrArg Matrix.transpose (pinv_mul_self_mul_pinv A)
      simpa only [transpose_mul, hA, Matrix.mul_assoc] using ht
    have h3 : (A * (Matrix.pinv A)ᵀ).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul,
        transpose_transpose, hA]
      have hh : (A.pinv * A)ᵀ = A.pinv * A := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul A).eq
      simpa only [transpose_mul, hA] using hh.symm
    have h4 : ((Matrix.pinv A)ᵀ * A).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul,
        transpose_transpose, hA]
      have hh : (A * A.pinv)ᵀ = A * A.pinv := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv A).eq
      simpa only [transpose_mul, hA] using hh.symm
    exact ⟨h1, h2, h3, h4⟩
  exact (Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr hmp).symm

private lemma pinv_mulVec_of_symm_eig {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A)
    {v : Fin n → ℝ} {c : ℝ} (hc : c ≠ 0) (heig : A *ᵥ v = c • v) :
    Matrix.pinv A *ᵥ v = c⁻¹ • v := by
  have hv : v = c⁻¹ • (A *ᵥ v) := by
    rw [heig, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have h1 : (A * Matrix.pinv A) *ᵥ v = v := by
    calc (A * Matrix.pinv A) *ᵥ v
        = (A * Matrix.pinv A) *ᵥ (c⁻¹ • (A *ᵥ v)) := by rw [← hv]
      _ = c⁻¹ • ((A * Matrix.pinv A * A) *ᵥ v) := by
          rw [mulVec_smul, Matrix.mulVec_mulVec]
      _ = c⁻¹ • (A *ᵥ v) := by rw [mul_pinv_mul_self]
      _ = v := hv.symm
  have h2 : (A * Matrix.pinv A)ᵀ = A * Matrix.pinv A := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv A).eq
  have h3 : (Matrix.pinv A)ᵀ *ᵥ (A *ᵥ v) = v := by
    calc (Matrix.pinv A)ᵀ *ᵥ (A *ᵥ v)
        = ((Matrix.pinv A)ᵀ * Aᵀ) *ᵥ v := by rw [hA, Matrix.mulVec_mulVec]
      _ = (A * Matrix.pinv A)ᵀ *ᵥ v := by rw [← transpose_mul]
      _ = (A * Matrix.pinv A) *ᵥ v := by rw [h2]
      _ = v := h1
  rw [transpose_pinv_of_symm hA, heig, mulVec_smul] at h3
  calc Matrix.pinv A *ᵥ v
      = c⁻¹ • (c • (Matrix.pinv A *ᵥ v)) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = c⁻¹ • v := by rw [h3]

private lemma isMDSDissim_offDiagConst {n : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    IsMDSDissim (Matrix.of fun i j : Fin n ↦ if i = j then 0 else c) := by
  refine ⟨fun i j ↦ ?_, ?_, fun i ↦ by simp⟩
  · simp only [Matrix.of_apply]
    split_ifs
    · exact le_rfl
    · exact hc
  · ext i j
    simp only [transpose_apply, Matrix.of_apply, eq_comm]

/-! ### 2. Erratum 1: Literal Numerator Sign in `(1)` and `(2)` (`stress2.tex:233, 242`) -/

/-- Counterexample showing that writing `\delta_{ij} - d_{ij}(X)^2` instead of
`(\delta_{ij} - d_{ij}(X))^2` in the stress numerator yields a strictly negative numerator `-6`
(and hence negative literal `\sigma_1` and `\sigma_2`) on an admissible MDS instance with
`\eta_2^2(X) = 8/9 > 0` and `\sigma_R(X) = 4/3 > 0`. -/
theorem counterexample_stress_numerator_sign :
    let W := equalWeights 3
    let Delta : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 2
    let X : Matrix (Fin 3) (Fin 1) ℝ := !![0; 2; 4]
    IsMDSWeights W ∧ IsMDSDissim Delta ∧ 0 < eta2Sq W X ∧
      (∑ i : Fin 3, ∑ j ∈ univ.filter (· < i), W i j * (Delta i j - pairDist i j X ^ 2)) = -6 ∧
      rawStress W Delta X = 4 / 3 := by
  intro W Delta X
  have hd := pairDist_fin3_col1 0 2 4
  rcases hd with ⟨hd10, hd20, hd21⟩
  have hd10' : pairDist 1 0 X = 2 := by rw [hd10]; norm_num
  have hd20' : pairDist 2 0 X = 4 := by rw [hd20]; norm_num
  have hd21' : pairDist 2 1 X = 2 := by rw [hd21]; norm_num
  have hdbar : dbar W X = 8 / 3 := by
    rw [dbar_def, sum_fin3_strict_lower]
    simp only [W, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
      hd10', hd20', hd21']
    norm_num
  have heta2 : eta2Sq W X = 8 / 9 := by
    rw [eta2Sq_def, sum_fin3_strict_lower]
    simp only [W, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
      hd10', hd20', hd21', hdbar]
    norm_num
  refine ⟨isMDSWeights_equalWeights3, isMDSDissim_offDiagConst (by norm_num), by linarith, ?_, ?_⟩
  · rw [sum_fin3_strict_lower]
    simp [W, Delta, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
      hd10', hd20', hd21']
    norm_num
  · rw [rawStress_def, sum_fin3_strict_lower]
    simp [W, Delta, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
      hd10', hd20', hd21']
    norm_num

/-! ### 3. Erratum 2: Constant Dissimilarities in `n - 1` Dimensions (`stress2.tex:330–331`) -/

/-- Counterexample showing that for `n = 3` and `p = n - 1 = 2`, equal weights `equalWeights 3`,
and constant positive dissimilarities `\delta_{ij} = 1` (`i \ne j`), the minimum `1` of `\sigma_2`
on `\{\eta_2^2 > 0\}` exists and is attained. -/
theorem counterexample_const_dissim_min_attained :
    let W := equalWeights 3
    let Delta : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    IsMDSWeights W ∧ IsMDSDissim Delta ∧
      ∃ X : Matrix (Fin 3) (Fin (3 - 1)) ℝ,
        0 < eta2Sq W X ∧ sigma2 W Delta X = 1 ∧
          ∀ Y : Matrix (Fin 3) (Fin (3 - 1)) ℝ, 0 < eta2Sq W Y → 1 ≤ sigma2 W Delta Y := by
  intro W Delta
  refine ⟨isMDSWeights_equalWeights3, isMDSDissim_offDiagConst zero_le_one, ?_⟩
  rcases exists_sigma2_eq_one_of_const_dissim (n := 3) (p := 2) (by omega) (by omega) zero_lt_one
    with ⟨X, hetaX, hs2X⟩
  refine ⟨X, hetaX, hs2X, fun Y hetaY ↦ ?_⟩
  have hconst : ∀ i j : Fin 3, j < i → Delta i j = 1 := fun i j hji ↦ by
    simp [Delta, hji.ne']
  exact (sigma2_eq_one_add_of_const_dissim isMDSWeights_equalWeights3.2.2.2 hconst hetaY).2

/-! ### 4. Erratum 3: Missing `\sigma_2(Y)` Factor in `(14)` (`stress2.tex:421`) -/

/-- Counterexample showing that omitting `\sigma_2(Y)` in front of `\mathrm{tr}(X^T M(X) X)` in
the majorizing quadratic `\omega(X, Y)` yields `-8/9 \ne 0 = \omega(X, X)` at
`X = Y = (0, 1, 2)^T`. -/
theorem counterexample_omega_missing_sigma2_factor :
    let W := equalWeights 3
    let Delta : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let X : Matrix (Fin 3) (Fin 1) ℝ := !![0; 1; 2]
    IsMDSWeights W ∧ IsMDSDissim Delta ∧ 0 < eta2Sq W X ∧
      omega W Delta X X = 0 ∧
      etaDeltaSq W Delta + (1 - sigma2 W Delta X) * (Xᵀ * matV W * X).trace -
        2 * (Xᵀ * matB W Delta X * X).trace + (Xᵀ * matM W X * X).trace = -8 / 9 := by
  intro W Delta X
  rcases pairDist_fin3_unit_vals 0 1 2 (by norm_num) (by norm_num) (by norm_num) with
    ⟨(hd10' : pairDist 1 0 X = 1), (hd20' : pairDist 2 0 X = 2),
     (hd21' : pairDist 2 1 X = 1), (hdbar : dbar W X = 4 / 3)⟩
  have heta1 : eta1Sq W X = 2 := by
    rw [eta1Sq_def, sum_fin3_strict_lower]
    simp only [W, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
      hd10', hd20', hd21']
    norm_num
  have heta2 : eta2Sq W X = 2 / 9 := by
    rw [eta2Sq_eq_eta1Sq_sub_dbar_sq isMDSWeights_equalWeights3.2.2.2, heta1, hdbar]
    norm_num
  have hraw : rawStress W Delta X = 1 / 3 := by
    rw [rawStress_def, sum_fin3_strict_lower]
    simp only [W, Delta, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
      hd10', hd20', hd21', Matrix.of_apply, Fin.isValue]
    norm_num
  have hs2 : sigma2 W Delta X = 3 / 2 := by
    rw [sigma2_def, hraw, heta2]
    norm_num
  have hetaD : etaDeltaSq W Delta = 1 := by
    rw [etaDeltaSq_def, sum_fin3_strict_lower]
    simp only [W, Delta, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
      Matrix.of_apply, Fin.isValue]
    norm_num
  have htrV : (Xᵀ * matV W * X).trace = 2 := by
    rw [trace_transpose_mul_matV_mul_eq_eta1Sq, heta1]
  have htrB : (Xᵀ * matB W Delta X * X).trace = 4 / 3 := by
    rw [trace_transpose_mul_matB_mul_eq, sum_fin3_strict_lower]
    simp only [W, Delta, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
      hd10', hd20', hd21', Matrix.of_apply, Fin.isValue]
    norm_num
  have htrM : (Xᵀ * matM W X * X).trace = 16 / 9 := by
    rw [trace_transpose_mul_matM_mul_eq_dbar_sq W X, hdbar]
    norm_num
  refine ⟨isMDSWeights_equalWeights3, isMDSDissim_offDiagConst zero_le_one, by linarith,
    omega_self W Delta (by linarith), ?_⟩
  rw [hetaD, hs2, htrV, htrB, htrM]
  norm_num

/-! ### 5. Erratum 4: Lemma `\ref{lem:neweq}` (`(16a)`) at `Y = 0` (`stress2.tex:444–464`) -/

/-- Counterexample showing that `\mathrm{tr}(X^T M(Y) X) \le \mathrm{tr}(X^T M(X) X)` fails at
`Y = 0` and `X = (0, 1, 2)^T`, where
`\mathrm{tr}(X^T M(0) X) = 0 < 16/9 = \mathrm{tr}(X^T M(X) X)`. -/
theorem counterexample_matM_ineq_at_zero :
    let W := equalWeights 3
    let X : Matrix (Fin 3) (Fin 1) ℝ := !![0; 1; 2]
    let Y : Matrix (Fin 3) (Fin 1) ℝ := 0
    IsMDSWeights W ∧ (Xᵀ * matM W Y * X).trace = 0 ∧ (Xᵀ * matM W X * X).trace = 16 / 9 := by
  intro W X Y
  rcases pairDist_fin3_unit_vals 0 1 2 (by norm_num) (by norm_num) (by norm_num) with
    ⟨_, _, _, hdbarX⟩
  have hY0 : matM W Y = 0 := by
    simp [matM_def, Y, pairDist_def]
  refine ⟨isMDSWeights_equalWeights3, by simp [hY0], ?_⟩
  rw [trace_transpose_mul_matM_mul_eq_dbar_sq W X, hdbarX]
  norm_num

/-! ### 6. Erratum 5: Theorem `\ref{thm:main}` Without Regularity (`stress2.tex:469–498`) -/

/-- Counterexample showing that SMACOF-2 iteration without the regularity invariant
`d_{ij}(X^{(k)}) > 0` on active weights can fail to reach a differentiable configuration: with
`W = equalWeights 3`, `\delta_{10} = 1/2`, `\delta_{20} = \delta_{21} = 1`, and
`X^{(0)} = (0, 0, 1)^T`, we have `\eta_2^2(X^{(0)}) = 2/9 > 0` and `\sigma_2(X^{(0)}) = 3/8 \le 1`,
yet `d_{10}(X^{(0)}) = 0` and every subsequent iterate `X^{(k)}` remains stuck on the tie
hyperplane `d_{10}(X^{(k)}) = 0` where `\sigma_2` fails to be differentiable. -/
theorem counterexample_thm_main_without_regularity :
    let W := equalWeights 3
    let Delta : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1 / 2, 1; 1 / 2, 0, 1; 1, 1, 0]
    let X0 : Matrix (Fin 3) (Fin 1) ℝ := !![0; 0; 1]
    IsMDSWeights W ∧ IsMDSDissim Delta ∧
      0 < eta2Sq W X0 ∧ sigma2 W Delta X0 = 3 / 8 ∧
      ∀ k : ℕ, 0 < eta2Sq W (smacof2Iter W Delta X0 k) ∧
        sigma2 W Delta (smacof2Iter W Delta X0 k) ≤ 1 ∧
        pairDist 1 0 (smacof2Iter W Delta X0 k) = 0 := by
  intro W Delta X0
  have hDelta : IsMDSDissim Delta := by
    refine ⟨fun i j ↦ ?_, ?_, fun i ↦ by fin_cases i <;> simp [Delta]⟩
    · fin_cases i <;> fin_cases j <;> simp [Delta]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Delta]
  have hstep_gen : ∀ (c a : ℝ), 0 < a →
      let Xca : Matrix (Fin 3) (Fin 1) ℝ := !![c; c; c + a]
      sigma2 W Delta Xca ≤ 1 →
      0 < eta2Sq W Xca ∧ pairDist 1 0 Xca = 0 ∧
        ∃ c' a' : ℝ, 0 < a' ∧ smacof2Step W Delta Xca = !![c'; c'; c' + a'] ∧
          sigma2 W Delta !![c'; c'; c' + a'] ≤ sigma2 W Delta Xca := by
    intro c a ha Xca hs2_le
    have hd := pairDist_fin3_col1 c c (c + a)
    rcases hd with ⟨hd10, hd20, hd21⟩
    have hd10' : pairDist 1 0 Xca = 0 := by rw [hd10]; simp
    have hd20' : pairDist 2 0 Xca = a := by
      rw [hd20, add_sub_cancel_left, abs_of_pos ha]
    have hd21' : pairDist 2 1 Xca = a := by
      rw [hd21, add_sub_cancel_left, abs_of_pos ha]
    have hdbar : dbar W Xca = (2 / 3) * a := by
      rw [dbar_def, sum_fin3_strict_lower]
      simp only [W, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
        hd10', hd20', hd21']
      ring
    have heta2 : eta2Sq W Xca = (2 / 9) * a ^ 2 := by
      rw [eta2Sq_def, sum_fin3_strict_lower]
      simp only [W, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
        hd10', hd20', hd21', hdbar]
      ring
    have heta2_pos : 0 < eta2Sq W Xca := by
      rw [heta2]
      exact mul_pos (by norm_num) (sq_pos_of_pos ha)
    have hAX := basisLaplacian_fin3_col1 c c (c + a)
    rcases hAX with ⟨hA10, hA20, hA21⟩
    let v : Fin 3 → ℝ := ![-1 / 3, -1 / 3, 2 / 3]
    have hBX : matB W Delta Xca * Xca = Matrix.of fun (i : Fin 3) (_ : Fin 1) ↦ v i := by
      rw [matB_def, sum_fin3_strict_lower_mat, Matrix.add_mul, Matrix.add_mul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, hA10, hA20, hA21]
      simp only [W, Delta, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
        hd10', hd20', hd21', lt_irrefl, ite_false, ha, ite_true,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      ext i s
      fin_cases i <;> fin_cases s <;> simp [v]
      · field_simp [ha.ne']
      · field_simp [ha.ne']
      · field_simp [ha.ne']; norm_num
    have hVv : matV W *ᵥ v = v := by
      rw [matV_def, sum_fin3_strict_lower_mat, add_mulVec, add_mulVec,
        smul_mulVec, smul_mulVec, smul_mulVec]
      ext i
      fin_cases i <;>
        simp [W, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
          mulVec, dotProduct, Fin.sum_univ_three, basisLaplacian_apply, v] <;> norm_num
    have hMv : matM W Xca *ᵥ v = (2 / 3 : ℝ) • v := by
      rw [matM_def, sum_fin3_strict_lower_mat, smul_mulVec, add_mulVec, add_mulVec,
        smul_mulVec, smul_mulVec, smul_mulVec, hdbar]
      simp only [W, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
        hd10', hd20', hd21', lt_irrefl, ite_false, ha, ite_true]
      ext i
      fin_cases i <;>
        simp [mulVec, dotProduct, Fin.sum_univ_three, basisLaplacian_apply, v] <;>
        field_simp [ha.ne'] <;> ring
    set s2 := sigma2 W Delta Xca
    have hs2_nonneg : 0 ≤ s2 := sigma2_nonneg isMDSWeights_equalWeights3.1 Delta Xca
    have hlam_pos : 0 < 1 - s2 / 3 := by linarith
    have hUv : matU W Delta Xca *ᵥ v = (1 - s2 / 3) • v := by
      rw [matU_def, add_mulVec, smul_mulVec, smul_mulVec, hVv, hMv]
      ext i
      fin_cases i <;> simp [v] <;> ring
    have hpinv_v : Matrix.pinv (matU W Delta Xca) *ᵥ v = (1 - s2 / 3)⁻¹ • v :=
      pinv_mulVec_of_symm_eig (transpose_matU W Delta Xca) hlam_pos.ne' hUv
    let lam : ℝ := (1 - s2 / 3)⁻¹
    have hlam_inv_pos : 0 < lam := inv_pos.mpr hlam_pos
    have hstep : smacof2Step W Delta Xca =
        !![(-1 / 3) * lam; (-1 / 3) * lam; (-1 / 3) * lam + lam] := by
      rw [smacof2Step_def, Matrix.mul_assoc, hBX]
      ext i s
      fin_cases i <;> fin_cases s <;>
        have hi := congrFun hpinv_v 0 <;>
        have hi1 := congrFun hpinv_v 1 <;>
        have hi2 := congrFun hpinv_v 2 <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, mulVec, dotProduct, v, lam]
          at hi hi1 hi2 ⊢ <;>
        linarith
    have hrange : matU W Delta Xca * Matrix.pinv (matU W Delta Xca) * (matB W Delta Xca * Xca) =
        matB W Delta Xca * Xca := by
      have hassoc : matU W Delta Xca * Matrix.pinv (matU W Delta Xca) *
          (matB W Delta Xca * Xca) = matU W Delta Xca * smacof2Step W Delta Xca := by
        rw [smacof2Step_def]
        simp only [Matrix.mul_assoc]
      rw [hassoc, hstep, hBX]
      ext i s
      fin_cases i <;> fin_cases s <;>
        have hu0 := congrFun hUv 0 <;>
        have hu1 := congrFun hUv 1 <;>
        have hu2 := congrFun hUv 2 <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_three, mulVec, dotProduct, v,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
          Pi.smul_apply, smul_eq_mul]
          at hu0 hu1 hu2 ⊢
      · calc _ = lam * (matU W Delta Xca 0 0 * (-1 / 3) + matU W Delta Xca 0 1 * (-1 / 3) +
              matU W Delta Xca 0 2 * (2 / 3)) := by ring
          _ = lam * ((1 - s2 / 3) * (-1 / 3)) := by rw [hu0]
          _ = -1 / 3 := by dsimp only [lam]; rw [← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]
      · calc _ = lam * (matU W Delta Xca 1 0 * (-1 / 3) + matU W Delta Xca 1 1 * (-1 / 3) +
              matU W Delta Xca 1 2 * (2 / 3)) := by ring
          _ = lam * ((1 - s2 / 3) * (-1 / 3)) := by rw [hu1]
          _ = -1 / 3 := by dsimp only [lam]; rw [← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]
      · calc _ = lam * (matU W Delta Xca 2 0 * (-1 / 3) + matU W Delta Xca 2 1 * (-1 / 3) +
              matU W Delta Xca 2 2 * (2 / 3)) := by ring
          _ = lam * ((1 - s2 / 3) * (2 / 3)) := by rw [hu2]
          _ = 2 / 3 := by dsimp only [lam]; rw [← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]
    have hd_next := pairDist_fin3_col1 ((-1 / 3) * lam) ((-1 / 3) * lam) ((-1 / 3) * lam + lam)
    rcases hd_next with ⟨hd10_n, hd20_n, hd21_n⟩
    have hd10_n' : pairDist 1 0 !![(-1 / 3) * lam; (-1 / 3) * lam; (-1 / 3) * lam + lam] = 0 := by
      rw [hd10_n]; simp
    have hd20_n' :
        pairDist 2 0 !![(-1 / 3) * lam; (-1 / 3) * lam; (-1 / 3) * lam + lam] = lam := by
      rw [hd20_n, add_sub_cancel_left, abs_of_pos hlam_inv_pos]
    have hd21_n' :
        pairDist 2 1 !![(-1 / 3) * lam; (-1 / 3) * lam; (-1 / 3) * lam + lam] = lam := by
      rw [hd21_n, add_sub_cancel_left, abs_of_pos hlam_inv_pos]
    have hdbar_n :
        dbar W !![(-1 / 3) * lam; (-1 / 3) * lam; (-1 / 3) * lam + lam] = (2 / 3) * lam := by
      rw [dbar_def, sum_fin3_strict_lower]
      simp only [W, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
        hd10_n', hd20_n', hd21_n']
      ring
    have heta2_n : 0 < eta2Sq W !![(-1 / 3) * lam; (-1 / 3) * lam; (-1 / 3) * lam + lam] := by
      have heq : eta2Sq W !![(-1 / 3) * lam; (-1 / 3) * lam; (-1 / 3) * lam + lam] =
          (2 / 9) * lam ^ 2 := by
        rw [eta2Sq_def, sum_fin3_strict_lower]
        simp only [W, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
          hd10_n', hd20_n', hd21_n', hdbar_n]
        ring
      rw [heq]
      exact mul_pos (by norm_num) (sq_pos_of_pos hlam_inv_pos)
    have hdesc : sigma2 W Delta !![(-1 / 3) * lam; (-1 / 3) * lam; (-1 / 3) * lam + lam] ≤
        sigma2 W Delta Xca := by
      rw [← hstep]
      refine sigma2_smacof2Step_le isMDSWeights_equalWeights3.1 hDelta.1
        isMDSWeights_equalWeights3.2.2.2 heta2_pos hs2_le hrange (by rwa [hstep]) ?_
      intro i j hji _ hpos
      fin_cases i <;> fin_cases j <;> simp at hji <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hpos ⊢
      · rw [hstep, hd10_n'] at hpos; linarith
      · linarith
      · linarith
    exact ⟨heta2_pos, hd10', (-1 / 3) * lam, lam, hlam_inv_pos, hstep, hdesc⟩
  have hs2_0 : sigma2 W Delta X0 = 3 / 8 := by
    have hd := pairDist_fin3_col1 0 0 1
    rcases hd with ⟨hd10, hd20, hd21⟩
    have hd10' : pairDist 1 0 X0 = 0 := by rw [hd10]; simp
    have hd20' : pairDist 2 0 X0 = 1 := by rw [hd20]; norm_num
    have hd21' : pairDist 2 1 X0 = 1 := by rw [hd21]; norm_num
    have hdbar : dbar W X0 = 2 / 3 := by
      rw [dbar_def, sum_fin3_strict_lower]
      simp only [W, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
        hd10', hd20', hd21']
      norm_num
    have heta2 : eta2Sq W X0 = 2 / 9 := by
      rw [eta2Sq_def, sum_fin3_strict_lower]
      simp only [W, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
        hd10', hd20', hd21', hdbar]
      norm_num
    have hraw : rawStress W Delta X0 = 1 / 12 := by
      rw [rawStress_def, sum_fin3_strict_lower]
      simp only [W, Delta, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
        hd10', hd20', hd21', Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      norm_num
    rw [sigma2_def, hraw, heta2]
    norm_num
  have hinv_k : ∀ k : ℕ, ∃ c a : ℝ, 0 < a ∧
      smacof2Iter W Delta X0 k = !![c; c; c + a] ∧
      sigma2 W Delta (smacof2Iter W Delta X0 k) ≤ 1 := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, 1, zero_lt_one, ?_, by rw [smacof2Iter_zero, hs2_0]; norm_num⟩
      ext i s; fin_cases i <;> fin_cases s <;> simp [X0]
    | succ k ih =>
      rcases ih with ⟨c, a, ha, hk, hs2_k⟩
      rw [smacof2Iter_succ, hk]
      rw [hk] at hs2_k
      rcases hstep_gen c a ha hs2_k with ⟨_, _, c', a', ha', hstep, hdesc⟩
      exact ⟨c', a', ha', hstep, by rw [hstep]; exact hdesc.trans hs2_k⟩
  refine ⟨isMDSWeights_equalWeights3, hDelta, ?_, hs2_0, fun k ↦ ?_⟩
  · rcases hinv_k 0 with ⟨c, a, ha, h0, hs2_0'⟩
    rw [smacof2Iter_zero] at h0 hs2_0'
    rw [h0] at hs2_0' ⊢
    exact (hstep_gen c a ha hs2_0').1
  · rcases hinv_k k with ⟨c, a, ha, hk, hs2_k⟩
    rw [hk] at hs2_k ⊢
    rcases hstep_gen c a ha hs2_k with ⟨heta, hd10, _⟩
    exact ⟨heta, hs2_k, hd10⟩

/-! ### 7. Erratum 6: Non-Strict Curvature in `(24)` (`stress2.tex:521–526`) -/

/-- Counterexample showing that when `\sigma_2(X) = 9 > 1` on `W = equalWeights 3`,
`\Delta = 1 - I`, `X = (-3/8, 0, 3/8)^T`, the direction `Y = (-1, 0, 1)^T` satisfies
`\mathrm{tr}(Y^T U(X) Y) = 0 \ge 0`, yet `\xi(X + \alpha Y, X) = \xi(X, X) - (8/3) \alpha`
attains no minimum on `\mathbb{R}`. -/
theorem counterexample_emergency_non_strict_curvature :
    let W := equalWeights 3
    let Delta : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let X : Matrix (Fin 3) (Fin 1) ℝ := !![(-3 / 8 : ℝ); 0; 3 / 8]
    let Y : Matrix (Fin 3) (Fin 1) ℝ := !![(-1 : ℝ); 0; 1]
    IsMDSWeights W ∧ IsMDSDissim Delta ∧ 0 < eta2Sq W X ∧ sigma2 W Delta X = 9 ∧
      (Yᵀ * matU W Delta X * Y).trace = 0 ∧
      ∀ α : ℝ, xi W Delta (X + α • Y) X = xi W Delta X X - (8 / 3) * α := by
  intro W Delta X Y
  have hd := pairDist_fin3_col1 (-3 / 8) 0 (3 / 8)
  rcases hd with ⟨hd10, hd20, hd21⟩
  have hd10' : pairDist 1 0 X = 3 / 8 := by rw [hd10]; norm_num
  have hd20' : pairDist 2 0 X = 3 / 4 := by rw [hd20]; norm_num
  have hd21' : pairDist 2 1 X = 3 / 8 := by rw [hd21]; norm_num
  have hdbar : dbar W X = 1 / 2 := by
    rw [dbar_def, sum_fin3_strict_lower]
    simp only [W, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
      hd10', hd20', hd21']
    norm_num
  have heta2 : eta2Sq W X = 1 / 32 := by
    rw [eta2Sq_def, sum_fin3_strict_lower]
    simp only [W, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
      hd10', hd20', hd21', hdbar]
    norm_num
  have hraw : rawStress W Delta X = 9 / 32 := by
    rw [rawStress_def, sum_fin3_strict_lower]
    simp only [W, Delta, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
      hd10', hd20', hd21', Matrix.of_apply, Fin.isValue]
    norm_num
  have hs2 : sigma2 W Delta X = 9 := by
    rw [sigma2_def, hraw, heta2]
    norm_num
  have hAY := basisLaplacian_fin3_col1 (-1) 0 1
  rcases hAY with ⟨hA10, hA20, hA21⟩
  have hVY : matV W * Y = Y := by
    rw [matV_def, sum_fin3_strict_lower_mat, Matrix.add_mul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, hA10, hA20, hA21]
    simp only [W, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one]
    ext i s
    fin_cases i <;> fin_cases s <;> simp [Y] <;> norm_num
  have hMY : matM W X * Y = (8 / 9 : ℝ) • Y := by
    rw [matM_def, sum_fin3_strict_lower_mat, Matrix.smul_mul, Matrix.add_mul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, hA10, hA20, hA21, hdbar]
    simp only [W, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
      hd10', hd20', hd21']
    ext i s
    fin_cases i <;> fin_cases s <;> simp [Y] <;> norm_num
  have hUY : matU W Delta X * Y = 0 := by
    rw [matU_def, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hs2, hVY, hMY]
    ext i s
    fin_cases i <;> fin_cases s <;> simp [Y] <;> norm_num
  have hX_eq : X = (3 / 8 : ℝ) • Y := by
    ext i s; fin_cases i <;> fin_cases s <;> simp [X, Y]; norm_num
  have hUX : matU W Delta X * X = 0 := by
    calc matU W Delta X * X = matU W Delta X * ((3 / 8 : ℝ) • Y) := by nth_rw 2 [hX_eq]
      _ = 0 := by rw [Matrix.mul_smul, hUY, smul_zero]
  have hBY : matB W Delta X * Y = (16 / 9 : ℝ) • Y := by
    rw [matB_def, sum_fin3_strict_lower_mat, Matrix.add_mul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, hA10, hA20, hA21]
    simp only [W, Delta, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
      hd10', hd20', hd21', Matrix.of_apply, Fin.isValue]
    ext i s
    fin_cases i <;> fin_cases s <;> simp [Y] <;> norm_num
  have hBX : matB W Delta X * X = (2 / 3 : ℝ) • Y := by
    calc matB W Delta X * X = matB W Delta X * ((3 / 8 : ℝ) • Y) := by nth_rw 2 [hX_eq]
      _ = (3 / 8 : ℝ) • (matB W Delta X * Y) := Matrix.mul_smul _ _ _
      _ = (2 / 3 : ℝ) • Y := by rw [hBY, smul_smul]; norm_num
  have htr_curv : (Yᵀ * matU W Delta X * Y).trace = 0 := by
    rw [Matrix.mul_assoc, hUY, Matrix.mul_zero, trace_zero]
  have htr_lin : (Yᵀ * (matU W Delta X * X - matB W Delta X * X)).trace = -4 / 3 := by
    rw [hUX, hBX, zero_sub, Matrix.mul_neg, Matrix.mul_smul, trace_neg, trace_smul, smul_eq_mul]
    have hYY : (Yᵀ * Y).trace = 2 := by
      simp [trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_three, Y]
      norm_num
    rw [hYY]
    norm_num
  refine ⟨isMDSWeights_equalWeights3, isMDSDissim_offDiagConst zero_le_one, by linarith, hs2,
    htr_curv, fun α ↦ ?_⟩
  rw [xi_add_smul_eq, htr_lin, htr_curv]
  ring

/-! ### 8. Erratum 7: Spurious Factor of `2` in `(26b)` (`stress2.tex:540`) -/

/-- Counterexample showing that the literal expression
`2 \sum w_{ij} \mathcal{D} d_{ij}^2(X) - 2 \overline{d}(X) \sum w_{ij} \mathcal{D} d_{ij}(X)`
evaluates to `4 V X - 2 M(X) X` (with `(0, 0)` entry `-20/9`), disagreeing with the exact
gradient `\mathcal{D}\eta_2^2(X) = 2(V - M(X)) X` (whose `(0, 0)` entry is `-2/9`). -/
theorem counterexample_eta2Sq_grad_factor_two :
    let W := equalWeights 3
    let X : Matrix (Fin 3) (Fin 1) ℝ := !![0; 1; 2]
    IsMDSWeights W ∧
      ((4 : ℝ) • (matV W * X) - (2 : ℝ) • (matM W X * X)) 0 0 = -20 / 9 ∧
      ((2 : ℝ) • ((matV W - matM W X) * X)) 0 0 = -2 / 9 := by
  intro W X
  rcases pairDist_fin3_unit_vals 0 1 2 (by norm_num) (by norm_num) (by norm_num) with
    ⟨(hd10' : pairDist 1 0 X = 1), (hd20' : pairDist 2 0 X = 2),
     (hd21' : pairDist 2 1 X = 1), (hdbar : dbar W X = 4 / 3)⟩
  have hAX := basisLaplacian_fin3_col1 0 1 2
  rcases hAX with ⟨hA10, hA20, hA21⟩
  have hVX : (matV W * X) 0 0 = -1 := by
    rw [matV_def, sum_fin3_strict_lower_mat, Matrix.add_mul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, hA10, hA20, hA21]
    simp [W, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one]
    norm_num
  have hMX : (matM W X * X) 0 0 = -8 / 9 := by
    rw [matM_def, sum_fin3_strict_lower_mat, Matrix.smul_mul, Matrix.add_mul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, hA10, hA20, hA21, hdbar]
    simp [W, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
      hd10', hd20', hd21', zero_lt_one]
    norm_num
  refine ⟨isMDSWeights_equalWeights3, ?_, ?_⟩
  · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hVX, hMX]
    norm_num
  · simp only [Matrix.sub_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hVX, hMX]
    norm_num

/-! ### 9. Erratum 8: Equation `(29)` and Section 5 Fixed-Point Theorem (`stress2.tex:556–565`) -/

/-- Uncentered counterexample showing that stationary points of `\sigma_2` need not be fixed
points of `smacof2Step` without column centering: for `W = equalWeights 3`, `\Delta = 1 - I`, and
uncentered `X = (1/4, 1, 7/4)^T`, `X` lies in `IsOpenRegularMDS W X` and
`\mathcal{D}\sigma_2(X) = 0`, yet `smacof2Step W Delta X` has zero column sum and therefore cannot
equal `X`. -/
theorem counterexample_stationary_not_fixed_uncentered :
    let W := equalWeights 3
    let Delta : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let X : Matrix (Fin 3) (Fin 1) ℝ := !![(1 / 4 : ℝ); 1; 7 / 4]
    IsMDSWeights W ∧ IsMDSDissim Delta ∧ IsOpenRegularMDS W X ∧
      fderiv ℝ (fun Y : Fin 3 → Fin 1 → ℝ ↦ sigma2 W Delta (Matrix.of Y)) (Matrix.of.symm X) = 0 ∧
      smacof2Step W Delta X ≠ X := by
  intro W Delta X
  have hd := pairDist_fin3_col1 (1 / 4) 1 (7 / 4)
  rcases hd with ⟨hd10, hd20, hd21⟩
  have hd10' : pairDist 1 0 X = 3 / 4 := by rw [hd10]; norm_num
  have hd20' : pairDist 2 0 X = 3 / 2 := by rw [hd20]; norm_num
  have hd21' : pairDist 2 1 X = 3 / 4 := by rw [hd21]; norm_num
  have hdbar : dbar W X = 1 := by
    rw [dbar_def, sum_fin3_strict_lower]
    simp only [W, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
      hd10', hd20', hd21']
    norm_num
  have heta2 : eta2Sq W X = 1 / 8 := by
    rw [eta2Sq_def, sum_fin3_strict_lower]
    simp only [W, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
      hd10', hd20', hd21', hdbar]
    norm_num
  have hraw : rawStress W Delta X = 1 / 8 := by
    rw [rawStress_def, sum_fin3_strict_lower]
    simp only [W, Delta, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
      hd10', hd20', hd21', Matrix.of_apply, Fin.isValue]
    norm_num
  have hs2 : sigma2 W Delta X = 1 := by
    rw [sigma2_def, hraw, heta2]
    norm_num
  have hreg : IsOpenRegularMDS W X := by
    refine ⟨by linarith, fun i j hji _ ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp at hji <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  have hBM : matB W Delta X = matM W X := by
    rw [matB_def, matM_def, hdbar, one_smul]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    fin_cases i <;> fin_cases j <;> dsimp only <;> simp [Delta, div_eq_mul_inv]
  have hUM : matU W Delta X = matM W X := by
    simp [matU_def, hs2]
  have hfderiv0 : fderiv ℝ (fun Y : Fin 3 → Fin 1 → ℝ ↦
      sigma2 W Delta (Matrix.of Y)) (Matrix.of.symm X) = 0 := by
    rw [fderiv_sigma2_eq_zero_iff isMDSWeights_equalWeights3.1
      isMDSWeights_equalWeights3.2.2.2 Delta hreg, hUM, hBM]
  have hstep_sum : ∑ i : Fin 3, smacof2Step W Delta X i 0 = 0 := by
    let U := matU W Delta X
    let ones : Fin 3 → ℝ := fun _ ↦ 1
    let v : Fin 3 → ℝ := fun i ↦ (matB W Delta X * X) i 0
    have hUsymm : Uᵀ = U := transpose_matU W Delta X
    have hU1 : U *ᵥ ones = 0 := matU_mulVec_const W Delta X 1
    have hpinv1 : Matrix.pinv U *ᵥ ones = 0 := by
      rw [← transpose_pinv_of_symm hUsymm]
      calc (Matrix.pinv U)ᵀ *ᵥ ones
          = (Matrix.pinv U * U * Matrix.pinv U)ᵀ *ᵥ ones := by rw [pinv_mul_self_mul_pinv]
        _ = ((Matrix.pinv U)ᵀ * (Matrix.pinv U * U)ᵀ) *ᵥ ones := by rw [transpose_mul]
        _ = ((Matrix.pinv U)ᵀ * (Matrix.pinv U * U)) *ᵥ ones := by
            have hH : (Matrix.pinv U * U)ᵀ = Matrix.pinv U * U := by
              simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul U).eq
            rw [hH]
        _ = ((Matrix.pinv U)ᵀ * Matrix.pinv U) *ᵥ (U *ᵥ ones) := by
            rw [← Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hU1, mulVec_zero]
    have hdot1 : ones ⬝ᵥ (Matrix.pinv U *ᵥ v) = 0 := by
      calc ones ⬝ᵥ (Matrix.pinv U *ᵥ v)
          = (ones ᵥ* Matrix.pinv U) ⬝ᵥ v := Matrix.dotProduct_mulVec ones (Matrix.pinv U) v
        _ = ((Matrix.pinv U)ᵀ *ᵥ ones) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
        _ = (Matrix.pinv U *ᵥ ones) ⬝ᵥ v := by rw [transpose_pinv_of_symm hUsymm]
        _ = 0 := by rw [hpinv1, zero_dotProduct]
    have hent : ∑ i : Fin 3, smacof2Step W Delta X i 0 = ones ⬝ᵥ (Matrix.pinv U *ᵥ v) := by
      rw [smacof2Step_def]
      dsimp only [U, ones, v]
      simp only [Matrix.mul_apply, mulVec, dotProduct, one_mul, Fin.sum_univ_three]
      ring
    rw [hent, hdot1]
  refine ⟨isMDSWeights_equalWeights3, isMDSDissim_offDiagConst zero_le_one, hreg, hfderiv0,
    fun hfix ↦ ?_⟩
  have hsumX : ∑ i : Fin 3, X i 0 = 3 := by
    rw [Fin.sum_univ_three]; simp [X]; norm_num
  rw [hfix] at hstep_sum
  linarith

/-- Centered counterexample showing that stationary points of `\sigma_2` need not be fixed
points of `smacof2Step` when `\sigma_2(X) > 1` enlarges `\ker(U(X))`: for
`W = equalWeights 3`, `\Delta = 0`, and centered `X = (-1, 0, 1)^T`, `X` lies in
`IsOpenRegularMDS W X` and `\mathcal{D}\sigma_2(X) = 0`, yet `smacof2Step W 0 X = 0 \ne X`. -/
theorem counterexample_stationary_not_fixed_centered :
    let W := equalWeights 3
    let Delta : Matrix (Fin 3) (Fin 3) ℝ := 0
    let X : Matrix (Fin 3) (Fin 1) ℝ := !![(-1 : ℝ); 0; 1]
    IsMDSWeights W ∧ IsMDSDissim Delta ∧ IsOpenRegularMDS W X ∧
      (∀ s : Fin 1, ∑ i : Fin 3, X i s = 0) ∧
      fderiv ℝ (fun Y : Fin 3 → Fin 1 → ℝ ↦ sigma2 W Delta (Matrix.of Y)) (Matrix.of.symm X) = 0 ∧
      smacof2Step W Delta X = 0 ∧ smacof2Step W Delta X ≠ X := by
  intro W Delta X
  rcases pairDist_fin3_unit_vals (-1) 0 1 (by norm_num) (by norm_num) (by norm_num) with
    ⟨(hd10' : pairDist 1 0 X = 1), (hd20' : pairDist 2 0 X = 2),
     (hd21' : pairDist 2 1 X = 1), (hdbar : dbar W X = 4 / 3)⟩
  have heta2 : eta2Sq W X = 2 / 9 := by
    rw [eta2Sq_def, sum_fin3_strict_lower]
    simp only [W, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
      hd10', hd20', hd21', hdbar]
    norm_num
  have hraw : rawStress W Delta X = 2 := by
    rw [rawStress_def, sum_fin3_strict_lower]
    simp only [W, Delta, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
      hd10', hd20', hd21']
    norm_num
  have hs2 : sigma2 W Delta X = 9 := by
    rw [sigma2_def, hraw, heta2]
    norm_num
  have hreg : IsOpenRegularMDS W X := by
    refine ⟨by linarith, fun i j hji _ ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp at hji <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  have hAX := basisLaplacian_fin3_col1 (-1) 0 1
  rcases hAX with ⟨hA10, hA20, hA21⟩
  have hVX : matV W * X = X := by
    rw [matV_def, sum_fin3_strict_lower_mat, Matrix.add_mul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, hA10, hA20, hA21]
    simp only [W, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one]
    ext i s
    fin_cases i <;> fin_cases s <;> simp [X] <;> norm_num
  have hMX : matM W X * X = (8 / 9 : ℝ) • X := by
    rw [matM_def, sum_fin3_strict_lower_mat, Matrix.smul_mul, Matrix.add_mul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, hA10, hA20, hA21, hdbar]
    simp only [W, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
      hd10', hd20', hd21', zero_lt_one, ite_true]
    ext i s
    fin_cases i <;> fin_cases s <;> simp [X] <;> norm_num
  have hUX : matU W Delta X * X = 0 := by
    rw [matU_def, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hs2, hVX, hMX]
    ext i s
    fin_cases i <;> fin_cases s <;> simp [X] <;> norm_num
  have hB0 : matB W Delta X = 0 := by simp [matB_def, Delta]
  have hstep0 : smacof2Step W Delta X = 0 := by simp [smacof2Step_def, hB0]
  have hfderiv0 : fderiv ℝ (fun Y : Fin 3 → Fin 1 → ℝ ↦
      sigma2 W Delta (Matrix.of Y)) (Matrix.of.symm X) = 0 := by
    rw [fderiv_sigma2_eq_zero_iff isMDSWeights_equalWeights3.1
      isMDSWeights_equalWeights3.2.2.2 Delta hreg, hUX, hB0, Matrix.zero_mul]
  refine ⟨isMDSWeights_equalWeights3, ⟨fun _ _ ↦ le_rfl, transpose_zero, fun _ ↦ rfl⟩, hreg,
    fun s ↦ by fin_cases s; rw [Fin.sum_univ_three]; simp [X],
    hfderiv0, hstep0, fun h0 ↦ ?_⟩
  have hX0 : X 0 0 = -1 := by simp [X]
  rw [← h0, hstep0] at hX0
  simp at hX0

/-! ### 10. Positive Joint-Satisfiability Witness for Main Theorem Hypotheses -/

/-- Non-degenerate joint witness (`n = 3`, `p = 1`) satisfying every standing and local hypothesis
of the paper's main theorems simultaneously: `IsMDSWeights W`, `IsMDSDissim Delta`,
`IsOpenRegularMDS W X`, `\sigma_2(X) = 0 < 1`, column centering, weight connectivity, and
`IsAdmissibleSMACOF2State` for all SMACOF-2 iterates. -/
theorem exists_joint_regular_smacof2_witness :
    ∃ (W Delta : Matrix (Fin 3) (Fin 3) ℝ) (X : Matrix (Fin 3) (Fin 1) ℝ),
      IsMDSWeights W ∧ IsMDSDissim Delta ∧ IsOpenRegularMDS W X ∧
      sigma2 W Delta X < 1 ∧ (∀ s : Fin 1, ∑ i : Fin 3, X i s = 0) ∧
      (∀ i j : Fin 3, Relation.ReflTransGen (fun a b ↦ 0 < W a b) i j) ∧
      (∀ k : ℕ, IsAdmissibleSMACOF2State W Delta (smacof2Iter W Delta X k)) := by
  let W := equalWeights 3
  let Delta : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 2; 1, 0, 1; 2, 1, 0]
  let X : Matrix (Fin 3) (Fin 1) ℝ := !![(-1 : ℝ); 0; 1]
  rcases pairDist_fin3_unit_vals (-1) 0 1 (by norm_num) (by norm_num) (by norm_num) with
    ⟨(hd10' : pairDist 1 0 X = 1), (hd20' : pairDist 2 0 X = 2),
     (hd21' : pairDist 2 1 X = 1), (hdbar : dbar W X = 4 / 3)⟩
  have heta2 : eta2Sq W X = 2 / 9 := by
    rw [eta2Sq_def, sum_fin3_strict_lower]
    simp only [W, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
      hd10', hd20', hd21', hdbar]
    norm_num
  have hraw : rawStress W Delta X = 0 := by
    rw [rawStress_def, sum_fin3_strict_lower]
    simp only [W, Delta, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
      hd10', hd20', hd21', Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  have hs2 : sigma2 W Delta X = 0 := by
    rw [sigma2_def, hraw, zero_div]
  have hreg : IsOpenRegularMDS W X := by
    refine ⟨by linarith, fun i j hji _ ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp at hji <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  have hconn : ∀ i j : Fin 3, Relation.ReflTransGen (fun a b ↦ 0 < W a b) i j := by
    intro i j
    by_cases hij : i = j
    · subst hij; exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.single ?_
      simp [W, equalWeights_def, hij]
  have hBV : matB W Delta X = matV W := by
    rw [matB_def, matV_def]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ ?_
    have hji : j < i := (mem_filter.mp hj).2
    fin_cases i <;> fin_cases j <;> dsimp only <;> simp at hji <;>
      simp [Delta, hd10', hd20', hd21']
  have hUV : matU W Delta X = matV W := by
    rw [matU_def, hs2, sub_zero, one_smul, zero_smul, add_zero]
  have hBX_eq : matB W Delta X * X = matU W Delta X * X := by
    rw [hBV, hUV]
  have hfix : smacof2Step W Delta X = X := by
    have hf0 : fderiv ℝ (fun Y : Fin 3 → Fin 1 → ℝ ↦ sigma2 W Delta (Matrix.of Y))
        (Matrix.of.symm X) = 0 := by
      rw [fderiv_sigma2_eq_zero_iff isMDSWeights_equalWeights3.1
        isMDSWeights_equalWeights3.2.2.2 Delta hreg, hBX_eq]
    exact (fderiv_sigma2_eq_zero_iff_smacof2Step_eq_self_of_connected isMDSWeights_equalWeights3
      hconn Delta hreg (by linarith)
      (fun s ↦ by fin_cases s; rw [Fin.sum_univ_three]; simp [X])).mp hf0
  have hiter : ∀ k : ℕ, smacof2Iter W Delta X k = X := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [smacof2Iter_succ, ih, hfix]
  have hVV : matV W * matV W = matV W := by
    rw [matV_def, sum_fin3_strict_lower_mat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, equalWeights3_one_zero, equalWeights3_two_zero, equalWeights3_two_one,
        basisLaplacian_apply, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hpinv_V : Matrix.pinv (matV W) = matV W := by
    have hmp : Matrix.IsMoorePenroseInverse (matV W) (matV W) := by
      rw [Matrix.isMoorePenroseInverse_iff]
      have hV3 : matV W * matV W * matV W = matV W := by rw [hVV, hVV]
      have hVherm : (matV W * matV W).IsHermitian := by
        rw [hVV, Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
        exact transpose_matV W
      exact ⟨hV3, hV3, hVherm, hVherm⟩
    exact Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr hmp
  refine ⟨W, Delta, X, isMDSWeights_equalWeights3, ?_, hreg, by linarith,
    fun s ↦ by fin_cases s; rw [Fin.sum_univ_three]; simp [X], hconn, fun k ↦ ?_⟩
  · refine ⟨fun i j ↦ ?_, ?_, fun i ↦ by fin_cases i <;> simp [Delta]⟩
    · fin_cases i <;> fin_cases j <;> simp [Delta]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Delta]
  · rw [hiter k]
    refine ⟨hreg.1, hreg.2, ?_⟩
    rw [hUV, hBV, hpinv_V, hVV, ← Matrix.mul_assoc, hVV]

end Papers.arxiv_2407_18313
