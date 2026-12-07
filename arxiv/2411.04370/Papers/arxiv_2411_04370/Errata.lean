module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Li, Bruno Clerckx, "Non-Reciprocal
   Beyond Diagonal RIS: Multiport Network Models and Performance Benefits in Full-Duplex
   Systems", arXiv:2411.04370 (v2), https://arxiv.org/abs/2411.04370v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04370.ChannelReduction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Basic.Complex.BigOperators

/-!
# Formalization Notes Counterexamples and Joint Non-Vacuity Witnesses (`arXiv:2411.04370v2`)

This module formalizes concrete standard-Lean-axioms counterexamples for the three source
discrepancies identified in `FINAL_VERSION.tex`, together with joint non-vacuity witnesses for
Sections II–IV.A of Hongyu Li and Bruno Clerckx, *Non-Reciprocal Beyond Diagonal RIS: Multiport
Network Models and Performance Benefits in Full-Duplex Systems* (`arXiv:2411.04370v2`):

1. **Section II.B lossless equivalence (`erratum_lossless_re_zero_not_equiv_unitary`)**:
   `FINAL_VERSION.tex` line 190 characterizes lossless RIS unitarity by $\Re\{\mathbf{Z}_I\} = 0$.
   Explicit $2 \times 2$ witnesses `Z₁ = !![0, 1; -1, 0]` (unitary scattering yet nonzero real
   part) and `Z₂ = !![0, 2*I; -2*I, 0]` (purely imaginary impedance yet non-unitary scattering)
   refute both implications when reciprocity ($\mathbf{Z}_I^\mathsf{T} = \mathbf{Z}_I$) is absent.
2. **Section III.B Result 1, Eq. (13a) (`erratum_result1_eq13a_missing_ARI_ZIT`)**:
   `FINAL_VERSION.tex` lines 293–294 omit the $\mathbf{A}_{RI}\mathbf{Z}_{IT}$ term in
   $\mathbf{S}_{TT}$. On a $1 \times 1$ full-duplex witness (`Z₀ = 1`, `Z_TR = Z_IT = Z_RI = 1`,
   `Z_RT = 0`), the `A_RR * Z_RT` term vanishes while `result1STT = 1 / 9 ≠ 0`.
3. **Section V.B.3, Eq. (55) (`erratum_eq55_missing_abs_display`)**:
   `FINAL_VERSION.tex` line 799 omits the modulus $|\cdot|$ inside $|\cdot|^2$. At `N_I = 2`,
   `φ_BI = π / 3`, `φ_ITU = π / 2`, the literal complex square equals `-I / 2` (`im = -1/2 ≠ 0`),
   whereas `strengthSS_U` equals `1 / 2`.
4. **Joint non-vacuity (`nonvacuity_generalChannel_result1`,
   `nonvacuity_result2_caseStudy_rates`)**: concrete non-degenerate multiport networks satisfying
   all invertibility hypotheses of Sections II–IV.A simultaneously with nonzero channels and
   positive achievable rates.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2411_04370

open Matrix

/-! ### 1. Section II.B Lossless Condition Counterexample -/

section LosslessErratum

/-- Source erratum (`FINAL_VERSION.tex` line 190): for general (non-reciprocal) $2 \times 2$
impedances at $Z_0 = 1$, $\Re\{\mathbf{Z}_I\} = \mathbf{0}$ is neither necessary nor sufficient
for $\mathbf{\Theta} = \mathbf{S}(\mathbf{Z}_I)$ to be unitary. Witness `Z₁ = !![0, 1; -1, 0]` is
skew-Hermitian (giving unitary scattering) with nonzero real part, while
`Z₂ = !![0, 2 * I; -(2 * I), 0]` has zero real part yet non-unitary scattering. -/
theorem erratum_lossless_re_zero_not_equiv_unitary :
    let Z₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
    let Z₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 2 * Complex.I; -(2 * Complex.I), 0]
    IsUnit (Z₁ + ((1 : ℝ) : ℂ) • 1).det ∧
    scatteringOfImpedance 1 Z₁ ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    Z₁.map Complex.re ≠ 0 ∧
    (Z₁ 0 1).re ≠ 0 ∧
    IsUnit (Z₂ + ((1 : ℝ) : ℂ) • 1).det ∧
    Z₂.map Complex.re = 0 ∧
    (∀ i j, (Z₂ i j).re = 0) ∧
    scatteringOfImpedance 1 Z₂ ∉ Matrix.unitaryGroup (Fin 2) ℂ := by
  intro Z₁ Z₂
  have hskew₁ : Z₁ᴴ = -Z₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z₁, Matrix.conjTranspose_apply]
  have hdet₁ : IsUnit (Z₁ + ((1 : ℝ) : ℂ) • 1).det :=
    isUnit_det_add_smul_one_of_skewHermitian one_pos hskew₁
  have hunit₁ : scatteringOfImpedance 1 Z₁ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    scatteringOfImpedance_mem_unitaryGroup_of_skewHermitian one_pos hskew₁
  have hre₁_01 : (Z₁ 0 1).re ≠ 0 := by simp [Z₁]
  have hre₁ : Z₁.map Complex.re ≠ 0 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [Z₁] at h01
  have hdet₂ : IsUnit (Z₂ + ((1 : ℝ) : ℂ) • 1).det := by
    have hval : (Z₂ + ((1 : ℝ) : ℂ) • 1).det = -3 := by
      rw [Matrix.det_fin_two]
      simp [Z₂]
      ring_nf
      rw [Complex.I_sq]
      norm_num
    rw [hval]
    norm_num
  have hre₂_entry : ∀ i j, (Z₂ i j).re = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Z₂]
  have hre₂ : Z₂.map Complex.re = 0 := by
    ext i j
    simp [hre₂_entry i j]
  have hnot_unit₂ : scatteringOfImpedance 1 Z₂ ∉ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [scatteringOfImpedance_mem_unitaryGroup_iff one_pos hdet₂]
    intro hskew₂
    have h01 := congrArg Complex.im (congrFun (congrFun hskew₂ 0) 1)
    simp only [Z₂, Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.conj_im,
      Complex.neg_im, Complex.mul_im, Complex.re_ofNat, Complex.I_im, mul_one,
      Complex.im_ofNat, Complex.I_re, mul_zero, add_zero] at h01
    norm_num at h01
  exact ⟨hdet₁, hunit₁, hre₁, hre₁_01, hdet₂, hre₂, hre₂_entry, hnot_unit₂⟩

/-- Corollary refuting the general equivalence between `scatteringOfImpedance 1 Z ∈ U(2)` and
`Z.map Complex.re = 0` for $2 \times 2$ complex impedance matrices. -/
theorem not_forall_unitary_iff_re_zero :
    ¬ ∀ Z : Matrix (Fin 2) (Fin 2) ℂ, IsUnit (Z + ((1 : ℝ) : ℂ) • 1).det →
      (scatteringOfImpedance 1 Z ∈ Matrix.unitaryGroup (Fin 2) ℂ ↔ Z.map Complex.re = 0) := by
  intro h
  obtain ⟨hdet₁, hunit₁, hre₁, _, _, _, _, _⟩ := erratum_lossless_re_zero_not_equiv_unitary
  exact hre₁ ((h _ hdet₁).mp hunit₁)

end LosslessErratum

/-! ### 2. Section III.B Result 1 Eq. (13a) Counterexample -/

section Result1Erratum

/-- Source erratum (`FINAL_VERSION.tex` lines 293–294, Eq. (13a)): dropping the
$\mathbf{A}_{RI}\mathbf{Z}_{IT}$ term in $\mathbf{S}_{TT}$ is incorrect even when dimensions
conform ($N_T = N_I = N_R = 1$, $Z_0 = 1$). With `Z_TR = Z_IT = Z_RI = 1` and `Z_RT = 0`, the
matrix `result1B` is invertible (`(9 / 4) • 1`) and `-(2⁻¹ : ℂ) • (Z_TR * result1ARR * Z_RT) = 0`,
yet `result1STT ≠ 0` and equals the `(Sum.inl 0, Sum.inl 0)` scattering entry `1 / 9`. -/
theorem erratum_result1_eq13a_missing_ARI_ZIT :
    let Z_TR : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Z_IT : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Z_RT : Matrix (Fin 1) (Fin 1) ℂ := 0
    let Z_RI : Matrix (Fin 1) (Fin 1) ℂ := 1
    result1B 1 Z_TR Z_IT Z_RT Z_RI = (9 / 4 : ℂ) • 1 ∧
    IsUnit (result1B 1 Z_TR Z_IT Z_RT Z_RI).det ∧
    -(2⁻¹ : ℂ) • (Z_TR * result1ARR 1 Z_TR Z_IT Z_RT Z_RI * Z_RT) = 0 ∧
    result1STT 1 Z_TR Z_IT Z_RT Z_RI ≠ 0 ∧
    scatteringOfImpedance 1 (simplifiedImpedance 1 Z_TR Z_IT Z_RT Z_RI)
        (Sum.inl 0) (Sum.inl 0) = result1STT 1 Z_TR Z_IT Z_RT Z_RI 0 0 ∧
    scatteringOfImpedance 1 (simplifiedImpedance 1 Z_TR Z_IT Z_RT Z_RI)
        (Sum.inl 0) (Sum.inl 0) = 1 / 9 := by
  intro Z_TR Z_IT Z_RT Z_RI
  have hB_eq : result1B 1 Z_TR Z_IT Z_RT Z_RI = (9 / 4 : ℂ) • 1 := by
    rw [result1B_def]
    simp only [Z_TR, Z_IT, Z_RT, Z_RI, smul_zero, sub_zero, Matrix.mul_one, Complex.ofReal_one]
    ext i j
    fin_cases i
    fin_cases j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul]
    norm_num
  have hB : IsUnit (result1B 1 Z_TR Z_IT Z_RT Z_RI).det := by
    rw [hB_eq, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, pow_one]
    norm_num
  have hB_inv : (result1B 1 Z_TR Z_IT Z_RT Z_RI)⁻¹ = (4 / 9 : ℂ) • 1 := by
    rw [hB_eq]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
      Matrix.one_apply, ↓reduceIte, smul_eq_mul]
    norm_num
  have hARR_term : -(2⁻¹ : ℂ) • (Z_TR * result1ARR 1 Z_TR Z_IT Z_RT Z_RI * Z_RT) = 0 := by
    simp [Z_RT]
  have hSTT_eq : result1STT 1 Z_TR Z_IT Z_RT Z_RI = (1 / 9 : ℂ) • 1 := by
    rw [result1STT_def, result1ARI_def, result1ARR_def, hB_inv]
    simp only [Z_TR, Z_IT, Z_RT, Z_RI, Matrix.mul_zero, add_zero, Matrix.mul_one,
      Matrix.one_mul, Complex.ofReal_one]
    ext i j
    fin_cases i
    fin_cases j
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul]
    norm_num
  have hSTT_ne : result1STT 1 Z_TR Z_IT Z_RT Z_RI ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [hSTT_eq] at h00
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
      Matrix.zero_apply] at h00
    norm_num at h00
  have hS_eq : scatteringOfImpedance 1 (simplifiedImpedance 1 Z_TR Z_IT Z_RT Z_RI)
      (Sum.inl 0) (Sum.inl 0) = result1STT 1 Z_TR Z_IT Z_RT Z_RI 0 0 :=
    (scatteringOfImpedance_simplifiedImpedance_blocks one_ne_zero Z_TR Z_IT Z_RT Z_RI hB).1 0 0
  have hS_val : scatteringOfImpedance 1 (simplifiedImpedance 1 Z_TR Z_IT Z_RT Z_RI)
      (Sum.inl 0) (Sum.inl 0) = 1 / 9 := by
    rw [hS_eq, hSTT_eq]
    simp
  exact ⟨hB_eq, hB, hARR_term, hSTT_ne, hS_eq, hS_val⟩

end Result1Erratum

/-! ### 3. Section V.B.3 Eq. (55) Counterexample -/

section Eq55Erratum

private lemma exp_I_mul_pi_div_two :
    Complex.exp (Complex.I * Real.pi / 2) = Complex.I := by
  have h : Complex.I * (Real.pi : ℂ) / 2 = (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma exp_neg_I_mul_pi_div_two :
    Complex.exp (-(Complex.I * Real.pi / 2)) = -Complex.I := by
  have h : -(Complex.I * (Real.pi : ℂ) / 2) = (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- Source erratum (`FINAL_VERSION.tex` line 799, Eq. (55)): omitting $|\cdot|$ inside the
squared normalized channel strength yields a non-real complex number outside the specular locus.
For $N_I = 2$, $\phi_{BI} = \pi / 3$, and $\phi_{IT_U} = \pi / 2$, the literal Eq. (55) square
evaluates to `-I / 2` (`im = -1 / 2 ≠ 0`), whereas the true normalized channel strength
`strengthSS_U` under the Eq. (46) steering vectors and Eq. (49) diagonal matrix `Θ_tilde` equals
`1 / 2`. -/
theorem erratum_eq55_missing_abs_display :
    let h_BI_n : Fin 2 → ℂ := fun k ↦
      ((Real.sqrt 2 : ℂ)⁻¹) *
        Complex.exp (Complex.I * Real.pi * (k : ℂ) * Real.cos (Real.pi / 3))
    let h_ITU_n : Fin 2 → ℂ := fun k ↦
      ((Real.sqrt 2 : ℂ)⁻¹) *
        Complex.exp (Complex.I * Real.pi * (k : ℂ) * Real.cos (Real.pi / 2))
    let Θ_tilde : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun k ↦
      Complex.exp (-(Complex.I * Real.pi * (k : ℂ) *
        (Real.cos (Real.pi / 3) + Real.cos (Real.pi / 2))))
    let eq55RHS : ℂ :=
      (1 - (2 : ℂ)⁻¹ * ∑ k : Fin 2,
        Complex.exp (Complex.I * Real.pi * (k : ℂ) *
          (Real.cos (Real.pi / 3) + Real.cos (Real.pi / 2)))) ^ 2
    ‖WithLp.toLp 2 h_BI_n‖ = 1 ∧
    ‖WithLp.toLp 2 h_ITU_n‖ = 1 ∧
    Θ_tilde ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    Θ_tilde.IsSymm ∧
    Θ_tilde.IsDiag ∧
    eq55RHS = -(Complex.I / 2) ∧
    eq55RHS.im = -(1 / 2) ∧
    eq55RHS.im ≠ 0 ∧
    strengthSS_U h_BI_n h_ITU_n Θ_tilde = 1 / 2 := by
  intro h_BI_n h_ITU_n Θ_tilde eq55RHS
  have hcos3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hcos2 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have hBI₀ : h_BI_n 0 = ((Real.sqrt 2 : ℂ)⁻¹) := by
    simp [h_BI_n]
  have hBI₁ : h_BI_n 1 = ((Real.sqrt 2 : ℂ)⁻¹) * Complex.I := by
    have h : Complex.I * (Real.pi : ℂ) * (1 : ℂ) * (Real.cos (Real.pi / 3) : ℂ) =
        Complex.I * Real.pi / 2 := by
      rw [hcos3]
      push_cast
      ring
    simp only [h_BI_n, Fin.val_one, Nat.cast_one, h, exp_I_mul_pi_div_two]
  have hITU₀ : h_ITU_n 0 = ((Real.sqrt 2 : ℂ)⁻¹) := by
    simp [h_ITU_n]
  have hITU₁ : h_ITU_n 1 = ((Real.sqrt 2 : ℂ)⁻¹) := by
    simp [h_ITU_n, hcos2]
  have hΘ₀ : Θ_tilde 0 0 = 1 := by
    simp [Θ_tilde]
  have hΘ₁ : Θ_tilde 1 1 = -Complex.I := by
    have h : -(Complex.I * (Real.pi : ℂ) * (1 : ℂ) *
        ((Real.cos (Real.pi / 3) : ℂ) + (Real.cos (Real.pi / 2) : ℂ))) =
        -(Complex.I * Real.pi / 2) := by
      rw [hcos3, hcos2]
      push_cast
      ring
    simp only [Θ_tilde, Matrix.diagonal_apply_eq, Fin.val_one, Nat.cast_one, h,
      exp_neg_I_mul_pi_div_two]
  have hΘ01 : Θ_tilde 0 1 = 0 := by simp [Θ_tilde]
  have hΘ10 : Θ_tilde 1 0 = 0 := by simp [Θ_tilde]
  have hnorm_BI : ‖WithLp.toLp 2 h_BI_n‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 h_BI_n‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, hBI₀, hBI₁, norm_mul, Complex.norm_I, mul_one, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 h_BI_n)]
  have hnorm_ITU : ‖WithLp.toLp 2 h_ITU_n‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 h_ITU_n‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, hITU₀, hITU₁, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 h_ITU_n)]
  have hΘ_unit : Θ_tilde ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hΘ₀, hΘ₁, hΘ01, hΘ10]
  have hΘ_symm : Θ_tilde.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Θ_tilde]
  have hΘ_diag : Θ_tilde.IsDiag := by
    intro i j hij
    simp [Θ_tilde, hij]
  have heq55_val : eq55RHS = -(Complex.I / 2) := by
    have h1 : Complex.I * (Real.pi : ℂ) * (1 : ℂ) *
        ((Real.cos (Real.pi / 3) : ℂ) + (Real.cos (Real.pi / 2) : ℂ)) =
        Complex.I * Real.pi / 2 := by
      rw [hcos3, hcos2]
      push_cast
      ring
    simp only [eq55RHS, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, mul_zero,
      zero_mul, Complex.exp_zero, Nat.cast_one, h1, exp_I_mul_pi_div_two]
    ring_nf
    rw [Complex.I_sq]
    ring
  have heq55_im : eq55RHS.im = -(1 / 2) := by
    rw [heq55_val]
    simp
  have heq55_im_ne : eq55RHS.im ≠ 0 := by
    rw [heq55_im]
    norm_num
  have hstr : strengthSS_U h_BI_n h_ITU_n Θ_tilde = 1 / 2 := by
    rw [strengthSS_U_def]
    have hdot : h_BI_n ⬝ᵥ ((Θ_tilde - 1) *ᵥ h_ITU_n) = (1 - Complex.I) / 2 := by
      have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
        push_cast
        rfl
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hBI₀, hBI₁, hITU₀, hITU₁,
        Matrix.sub_apply, Matrix.one_apply, hΘ₀, hΘ₁, hΘ01, hΘ10]
      norm_num
      calc ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) * ((-Complex.I - 1) * (Real.sqrt 2 : ℂ)⁻¹)
          = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) * (Complex.I * (-Complex.I - 1)) := by
            ring
        _ = (2 : ℂ)⁻¹ * (-Complex.I ^ 2 - Complex.I) := by rw [hsq2]; ring
        _ = (1 - Complex.I) / 2 := by rw [Complex.I_sq]; ring
    rw [hdot, Complex.normSq_apply]
    simp
    norm_num
  exact ⟨hnorm_BI, hnorm_ITU, hΘ_unit, hΘ_symm, hΘ_diag, heq55_val, heq55_im, heq55_im_ne, hstr⟩

end Eq55Erratum

/-! ### 4. Section II–IV.A Joint Non-Vacuity Witnesses -/

section NonVacuity

private lemma max_norm_le_of_smul_one_add_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {c : ℂ} {E : Matrix ι ι ℂ} {B : ℝ}
    (hE : ∀ i, (∑ j : ι, ‖E i j‖) ≤ B) (hB : B < ‖c‖)
    {x v : ι → ℂ} (hx : (c • (1 : Matrix ι ι ℂ) + E) *ᵥ x = v) :
    ∃ i₀, ∀ k, (‖c‖ - B) * ‖x k‖ ≤ ‖v i₀‖ := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖x i‖) Finset.univ_nonempty
  refine ⟨i₀, fun k ↦ ?_⟩
  have hxmax : ∀ j, ‖x j‖ ≤ ‖x i₀‖ := fun j ↦ hi₀ j (Finset.mem_univ j)
  have hxk : ‖x k‖ ≤ ‖x i₀‖ := hxmax k
  have hv := congrFun hx i₀
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hv
  have hcx : c * x i₀ = v i₀ - (E *ᵥ x) i₀ := eq_sub_of_add_eq hv
  have hnorm_cx : ‖c‖ * ‖x i₀‖ ≤ ‖v i₀‖ + ‖(E *ᵥ x) i₀‖ := by
    calc ‖c‖ * ‖x i₀‖
        = ‖c * x i₀‖ := (norm_mul c (x i₀)).symm
      _ = ‖v i₀ - (E *ᵥ x) i₀‖ := by rw [hcx]
      _ ≤ ‖v i₀‖ + ‖(E *ᵥ x) i₀‖ := norm_sub_le _ _
  have hEx : ‖(E *ᵥ x) i₀‖ ≤ B * ‖x i₀‖ := by
    calc ‖(E *ᵥ x) i₀‖
        = ‖∑ j : ι, E i₀ j * x j‖ := rfl
      _ ≤ ∑ j : ι, ‖E i₀ j * x j‖ := norm_sum_le _ _
      _ = ∑ j : ι, ‖E i₀ j‖ * ‖x j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ norm_mul _ _
      _ ≤ ∑ j : ι, ‖E i₀ j‖ * ‖x i₀‖ := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hxmax j) (norm_nonneg _)
      _ = (∑ j : ι, ‖E i₀ j‖) * ‖x i₀‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ B * ‖x i₀‖ := mul_le_mul_of_nonneg_right (hE i₀) (norm_nonneg _)
  have hpos : 0 ≤ ‖c‖ - B := sub_nonneg.mpr hB.le
  calc (‖c‖ - B) * ‖x k‖
      ≤ (‖c‖ - B) * ‖x i₀‖ := mul_le_mul_of_nonneg_left hxk hpos
    _ = ‖c‖ * ‖x i₀‖ - B * ‖x i₀‖ := sub_mul _ _ _
    _ ≤ ‖v i₀‖ := by linarith

private lemma isUnit_det_of_smul_one_add {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {c : ℂ} {E : Matrix ι ι ℂ} {B : ℝ}
    (hE : ∀ i, (∑ j : ι, ‖E i j‖) ≤ B) (hB : B < ‖c‖) :
    IsUnit (c • (1 : Matrix ι ι ℂ) + E).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨x, hx_ne, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨i₀, hi₀⟩ := max_norm_le_of_smul_one_add_mulVec hE hB hx
  apply hx_ne
  ext k
  have hk := hi₀ k
  simp only [Pi.zero_apply, norm_zero] at hk
  have hpos : 0 < ‖c‖ - B := sub_pos.mpr hB
  have hnk : ‖x k‖ ≤ 0 := by nlinarith
  exact norm_eq_zero.mp (le_antisymm hnk (norm_nonneg _))

private lemma nonvacuity_channel_core (c_T c_R : ℂ)
    (hcT : ‖c_T‖ ≤ 1 / 2) (hcR : ‖c_R‖ ≤ 1 / 2) :
    let Z_TR : Matrix (Fin 1) (Fin 2) ℂ := !![1, 1]
    let Z_IT : Matrix (Fin 2) (Fin 1) ℂ := !![1; Complex.I]
    let Z_RT : Matrix (Fin 2) (Fin 1) ℂ := !![2; 1]
    let Z_RI : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]
    let Θ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
    let Z := simplifiedImpedance 50 Z_TR Z_IT Z_RT Z_RI
    let S := scatteringOfImpedance 50 Z
    let Γ_T : Matrix (Fin 1) (Fin 1) ℂ := c_T • 1
    let Γ_R : Matrix (Fin 2) (Fin 2) ℂ := c_R • 1
    IsUnit (1 - gammaBlock Γ_T Θ Γ_R * S).det ∧
    IsUnit (1 + Γ_T * transferTT Γ_T Θ Γ_R S + transferTT Γ_T Θ Γ_R S).det ∧
    generalChannel Γ_T Θ Γ_R S ≠ 0 := by
  intro Z_TR Z_IT Z_RT Z_RI Θ Z S Γ_T Γ_R
  let Δ : Matrix (Fin 1 ⊕ (Fin 2 ⊕ Fin 2)) (Fin 1 ⊕ (Fin 2 ⊕ Fin 2)) ℂ :=
    blockMatrix3 0 0 Z_TR Z_IT 0 0 Z_RT Z_RI 0
  let E := Δ - gammaBlock Γ_T Θ Γ_R * Δ
  let M := (100 : ℂ) • (1 : Matrix (Fin 1 ⊕ (Fin 2 ⊕ Fin 2)) (Fin 1 ⊕ (Fin 2 ⊕ Fin 2)) ℂ) + E
  have hZadd : Z + ((50 : ℝ) : ℂ) • 1 =
      (100 : ℂ) • (1 : Matrix (Fin 1 ⊕ (Fin 2 ⊕ Fin 2)) (Fin 1 ⊕ (Fin 2 ⊕ Fin 2)) ℂ) + Δ := by
    ext p q
    rcases p with t | (i | r) <;> rcases q with t' | (i' | r') <;>
      simp only [Z, simplifiedImpedance_def, Δ, blockMatrix3_apply_inl_inl,
        blockMatrix3_apply_inl_inr_inl, blockMatrix3_apply_inl_inr_inr,
        blockMatrix3_apply_inr_inl_inl, blockMatrix3_apply_inr_inl_inr_inl,
        blockMatrix3_apply_inr_inl_inr_inr, blockMatrix3_apply_inr_inr_inl,
        blockMatrix3_apply_inr_inr_inr_inl, blockMatrix3_apply_inr_inr_inr_inr,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, mul_zero, zero_add, add_zero] <;>
      split_ifs <;> norm_num
  have hZsub : Z - ((50 : ℝ) : ℂ) • 1 = Δ := by
    ext p q
    rcases p with t | (i | r) <;> rcases q with t' | (i' | r') <;>
      simp only [Z, simplifiedImpedance_def, Δ, blockMatrix3_apply_inl_inl,
        blockMatrix3_apply_inl_inr_inl, blockMatrix3_apply_inl_inr_inr,
        blockMatrix3_apply_inr_inl_inl, blockMatrix3_apply_inr_inl_inr_inl,
        blockMatrix3_apply_inr_inl_inr_inr, blockMatrix3_apply_inr_inr_inl,
        blockMatrix3_apply_inr_inr_inr_inl, blockMatrix3_apply_inr_inr_inr_inr,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] <;>
      simp
  have hΔ_rowT : ∀ t, (∑ q, ‖Δ (Sum.inl t) q‖) = 2 := by
    intro t
    fin_cases t
    simp [Δ, Fintype.sum_sum_type, Fin.sum_univ_two, Z_TR]
    norm_num
  have hΔ_rowI : ∀ i, (∑ q, ‖Δ (Sum.inr (Sum.inl i)) q‖) = 1 := by
    intro i
    fin_cases i <;> simp [Δ, Fintype.sum_sum_type, Z_IT]
  have hΔ_rowR : ∀ r, (∑ q, ‖Δ (Sum.inr (Sum.inr r)) q‖) ≤ 4 := by
    intro r
    fin_cases r <;>
      simp [Δ, Fintype.sum_sum_type, Fin.sum_univ_two, Z_RT, Z_RI] <;> norm_num
  have hΔ_row : ∀ p, (∑ q, ‖Δ p q‖) ≤ 4 := by
    intro p
    rcases p with t | (i | r)
    · linarith [hΔ_rowT t]
    · linarith [hΔ_rowI i]
    · exact hΔ_rowR r
  have hZdet : IsUnit (Z + ((50 : ℝ) : ℂ) • 1).det := by
    rw [hZadd]
    exact isUnit_det_of_smul_one_add hΔ_row (by norm_num : (4 : ℝ) < ‖(100 : ℂ)‖)
  have hΓΔ_T : ∀ t q, (gammaBlock Γ_T Θ Γ_R * Δ) (Sum.inl t) q = c_T * Δ (Sum.inl t) q := by
    intro t q
    fin_cases t
    simp [gammaBlock_def, Γ_T, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hΓΔ_I0 : ∀ q,
      (gammaBlock Γ_T Θ Γ_R * Δ) (Sum.inr (Sum.inl 0)) q = Δ (Sum.inr (Sum.inl 1)) q := by
    intro q
    simp [gammaBlock_def, Θ, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hΓΔ_I1 : ∀ q,
      (gammaBlock Γ_T Θ Γ_R * Δ) (Sum.inr (Sum.inl 1)) q = -Δ (Sum.inr (Sum.inl 0)) q := by
    intro q
    simp [gammaBlock_def, Θ, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hΓΔ_R : ∀ r q,
      (gammaBlock Γ_T Θ Γ_R * Δ) (Sum.inr (Sum.inr r)) q = c_R * Δ (Sum.inr (Sum.inr r)) q := by
    intro r q
    fin_cases r <;>
      simp [gammaBlock_def, Γ_R, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hE_rowT : ∀ t, (∑ q, ‖E (Sum.inl t) q‖) ≤ 3 := by
    intro t
    calc ∑ q, ‖Δ (Sum.inl t) q - (gammaBlock Γ_T Θ Γ_R * Δ) (Sum.inl t) q‖
        ≤ ∑ q, (‖Δ (Sum.inl t) q‖ + ‖(gammaBlock Γ_T Θ Γ_R * Δ) (Sum.inl t) q‖) :=
          Finset.sum_le_sum fun q _ ↦ norm_sub_le _ _
      _ = (∑ q, ‖Δ (Sum.inl t) q‖) + ∑ q, ‖c_T‖ * ‖Δ (Sum.inl t) q‖ := by
          rw [Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [hΓΔ_T, norm_mul]
      _ = (1 + ‖c_T‖) * ∑ q, ‖Δ (Sum.inl t) q‖ := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (1 + 1 / 2) * 2 := by
          rw [hΔ_rowT t]
          linarith
      _ = 3 := by norm_num
  have hE_rowI : ∀ i, (∑ q, ‖E (Sum.inr (Sum.inl i)) q‖) ≤ 2 := by
    intro i
    calc ∑ q, ‖Δ (Sum.inr (Sum.inl i)) q -
          (gammaBlock Γ_T Θ Γ_R * Δ) (Sum.inr (Sum.inl i)) q‖
        ≤ ∑ q, (‖Δ (Sum.inr (Sum.inl i)) q‖ +
            ‖(gammaBlock Γ_T Θ Γ_R * Δ) (Sum.inr (Sum.inl i)) q‖) :=
          Finset.sum_le_sum fun q _ ↦ norm_sub_le _ _
      _ = (∑ q, ‖Δ (Sum.inr (Sum.inl i)) q‖) +
            ∑ q, ‖(gammaBlock Γ_T Θ Γ_R * Δ) (Sum.inr (Sum.inl i)) q‖ :=
          Finset.sum_add_distrib
      _ ≤ 1 + 1 := by
          rw [hΔ_rowI i]
          refine add_le_add le_rfl ?_
          have hΓ0 : ∑ q, ‖(gammaBlock Γ_T Θ Γ_R * Δ) (Sum.inr (Sum.inl 0)) q‖ ≤ 1 := by
            simp [hΓΔ_I0, hΔ_rowI 1]
          have hΓ1 : ∑ q, ‖(gammaBlock Γ_T Θ Γ_R * Δ) (Sum.inr (Sum.inl 1)) q‖ ≤ 1 := by
            simp [hΓΔ_I1, hΔ_rowI 0]
          fin_cases i
          · exact hΓ0
          · exact hΓ1
      _ = 2 := by norm_num
  have hE_rowR : ∀ r, (∑ q, ‖E (Sum.inr (Sum.inr r)) q‖) ≤ 6 := by
    intro r
    calc ∑ q, ‖Δ (Sum.inr (Sum.inr r)) q -
          (gammaBlock Γ_T Θ Γ_R * Δ) (Sum.inr (Sum.inr r)) q‖
        ≤ ∑ q, (‖Δ (Sum.inr (Sum.inr r)) q‖ +
            ‖(gammaBlock Γ_T Θ Γ_R * Δ) (Sum.inr (Sum.inr r)) q‖) :=
          Finset.sum_le_sum fun q _ ↦ norm_sub_le _ _
      _ = (∑ q, ‖Δ (Sum.inr (Sum.inr r)) q‖) +
            ∑ q, ‖c_R‖ * ‖Δ (Sum.inr (Sum.inr r)) q‖ := by
          rw [Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [hΓΔ_R, norm_mul]
      _ = (1 + ‖c_R‖) * ∑ q, ‖Δ (Sum.inr (Sum.inr r)) q‖ := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (1 + 1 / 2) * 4 :=
          mul_le_mul (by linarith) (hΔ_rowR r) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (by norm_num)
      _ = 6 := by norm_num
  have hE_row : ∀ p, (∑ q, ‖E p q‖) ≤ 6 := by
    intro p
    rcases p with t | (i | r)
    · linarith [hE_rowT t]
    · linarith [hE_rowI i]
    · exact hE_rowR r
  have hMdet : IsUnit M.det :=
    isUnit_det_of_smul_one_add hE_row (by norm_num : (6 : ℝ) < ‖(100 : ℂ)‖)
  have hS_eq : S = Δ * (Z + ((50 : ℝ) : ℂ) • 1)⁻¹ := by
    rw [← hZsub]
    exact scatteringOfImpedance_eq_mul_inv hZdet
  have hM_eq : (1 - gammaBlock Γ_T Θ Γ_R * S) * (Z + ((50 : ℝ) : ℂ) • 1) = M := by
    rw [Matrix.sub_mul, Matrix.one_mul, hS_eq, Matrix.mul_assoc (gammaBlock Γ_T Θ Γ_R) (Δ * _) _,
      Matrix.mul_assoc Δ _ _, Matrix.nonsing_inv_mul _ hZdet, Matrix.mul_one, hZadd]
    ext p q
    simp only [M, E, Matrix.sub_apply, Matrix.add_apply]
    ring
  have hLoop : IsUnit (1 - gammaBlock Γ_T Θ Γ_R * S).det := by
    have hmul :
        (1 - gammaBlock Γ_T Θ Γ_R * S).det * (Z + ((50 : ℝ) : ℂ) • 1).det = M.det := by
      rw [← Matrix.det_mul, hM_eq]
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [h0, zero_mul] at hmul
    exact hMdet.ne_zero hmul.symm
  have hT_eq : transferMatrix Γ_T Θ Γ_R S = Δ * M⁻¹ := by
    have hinv : (1 - gammaBlock Γ_T Θ Γ_R * S)⁻¹ = (Z + ((50 : ℝ) : ℂ) • 1) * M⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [← Matrix.mul_assoc, hM_eq, Matrix.mul_nonsing_inv _ hMdet]
    rw [transferMatrix_def, hinv, hS_eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Z + ((50 : ℝ) : ℂ) • 1)⁻¹ _ M⁻¹,
      Matrix.nonsing_inv_mul _ hZdet, Matrix.one_mul]
  let x : Fin 1 ⊕ (Fin 2 ⊕ Fin 2) → ℂ := M⁻¹ *ᵥ Pi.single (Sum.inl 0) 1
  have hMx : M *ᵥ x = Pi.single (Sum.inl 0) 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMdet, Matrix.one_mulVec]
  have hx_bound : ∀ k, ‖x k‖ ≤ 1 / 94 := by
    obtain ⟨i₀, hi₀⟩ := max_norm_le_of_smul_one_add_mulVec hE_row
      (by norm_num : (6 : ℝ) < ‖(100 : ℂ)‖) hMx
    intro k
    have hk := hi₀ k
    have h100 : ‖(100 : ℂ)‖ - 6 = 94 := by norm_num
    have hv : ‖(Pi.single (Sum.inl 0) (1 : ℂ) : Fin 1 ⊕ (Fin 2 ⊕ Fin 2) → ℂ) i₀‖ ≤ 1 := by
      by_cases h : i₀ = Sum.inl 0 <;> simp [h]
    rw [h100] at hk
    linarith
  have hEx_bound : ∀ p B, (∑ q, ‖E p q‖) ≤ B → ‖(E *ᵥ x) p‖ ≤ B / 94 := by
    intro p B hB
    calc ‖(E *ᵥ x) p‖
        = ‖∑ q, E p q * x q‖ := rfl
      _ ≤ ∑ q, ‖E p q * x q‖ := norm_sum_le _ _
      _ = ∑ q, ‖E p q‖ * ‖x q‖ := Finset.sum_congr rfl fun q _ ↦ norm_mul _ _
      _ ≤ ∑ q, ‖E p q‖ * (1 / 94) :=
          Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hx_bound q) (norm_nonneg _)
      _ = (∑ q, ‖E p q‖) * (1 / 94) := (Finset.sum_mul _ _ _).symm
      _ ≤ B / 94 := by linarith
  have hcol0 : ∀ p, (Δ *ᵥ x) p = (Δ * M⁻¹) p (Sum.inl 0) := by
    intro p
    dsimp only [x]
    rw [Matrix.mulVec_mulVec]
    simp [Matrix.mulVec_single]
  have hTT_eq : transferTT Γ_T Θ Γ_R S 0 0 = (Δ *ᵥ x) (Sum.inl 0) := by
    rw [transferTT_def, hT_eq]
    exact (hcol0 (Sum.inl 0)).symm
  have hTT_bound : ‖transferTT Γ_T Θ Γ_R S 0 0‖ ≤ 2 / 94 := by
    rw [hTT_eq]
    calc ‖(Δ *ᵥ x) (Sum.inl 0)‖
        = ‖∑ q, Δ (Sum.inl 0) q * x q‖ := rfl
      _ ≤ ∑ q, ‖Δ (Sum.inl 0) q‖ * ‖x q‖ := by
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun q _ ↦ norm_mul _ _)
      _ ≤ ∑ q, ‖Δ (Sum.inl 0) q‖ * (1 / 94) :=
          Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hx_bound q) (norm_nonneg _)
      _ = (∑ q, ‖Δ (Sum.inl 0) q‖) * (1 / 94) := (Finset.sum_mul _ _ _).symm
      _ = 2 / 94 := by rw [hΔ_rowT 0]; ring
  have hTx_entry : (1 + Γ_T * transferTT Γ_T Θ Γ_R S + transferTT Γ_T Θ Γ_R S) 0 0 ≠ 0 := by
    have hval : (1 + Γ_T * transferTT Γ_T Θ Γ_R S + transferTT Γ_T Θ Γ_R S) 0 0 =
        1 + (c_T + 1) * transferTT Γ_T Θ Γ_R S 0 0 := by
      simp [Γ_T]
      ring
    have hcT1 : ‖c_T + 1‖ ≤ 3 / 2 := by
      calc ‖c_T + 1‖ ≤ ‖c_T‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ 1 / 2 + 1 := by rw [norm_one]; linarith
        _ = 3 / 2 := by norm_num
    have hprod : ‖(c_T + 1) * transferTT Γ_T Θ Γ_R S 0 0‖ < 1 := by
      calc ‖(c_T + 1) * transferTT Γ_T Θ Γ_R S 0 0‖
          = ‖c_T + 1‖ * ‖transferTT Γ_T Θ Γ_R S 0 0‖ := norm_mul _ _
        _ ≤ (3 / 2) * (2 / 94) :=
            mul_le_mul hcT1 hTT_bound (norm_nonneg _) (by norm_num)
        _ < 1 := by norm_num
    intro h0
    rw [hval] at h0
    have heq : (c_T + 1) * transferTT Γ_T Θ Γ_R S 0 0 = -1 := eq_neg_of_add_eq_zero_right h0
    have hnorm := congrArg norm heq
    rw [norm_neg, norm_one] at hnorm
    linarith
  have hTx : IsUnit (1 + Γ_T * transferTT Γ_T Θ Γ_R S + transferTT Γ_T Θ Γ_R S).det := by
    rw [isUnit_iff_ne_zero, Matrix.det_unique]
    exact hTx_entry
  have hxT_low : 91 / 9400 ≤ ‖x (Sum.inl 0)‖ := by
    have h0 := congrFun hMx (Sum.inl 0)
    simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] at h0
    have hdiff : (100 : ℂ) * x (Sum.inl 0) - 1 = -(E *ᵥ x) (Sum.inl 0) := by
      linear_combination h0
    have hnorm : ‖(100 : ℂ) * x (Sum.inl 0) - 1‖ ≤ 3 / 94 := by
      rw [hdiff, norm_neg]
      exact hEx_bound (Sum.inl 0) 3 (hE_rowT 0)
    have htri : 1 - ‖(100 : ℂ) * x (Sum.inl 0)‖ ≤ ‖(100 : ℂ) * x (Sum.inl 0) - 1‖ := by
      rw [norm_sub_rev]
      simpa only [norm_one] using norm_sub_norm_le 1 ((100 : ℂ) * x (Sum.inl 0))
    have h100x : ‖(100 : ℂ) * x (Sum.inl 0)‖ = 100 * ‖x (Sum.inl 0)‖ := by
      rw [norm_mul]; norm_num
    linarith
  have hxI_up : ∀ i, ‖x (Sum.inr (Sum.inl i))‖ ≤ 2 / 9400 := by
    intro i
    have hi := congrFun hMx (Sum.inr (Sum.inl i))
    simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply, reduceCtorEq, ↓reduceIte] at hi
    have h0 : (100 : ℂ) * x (Sum.inr (Sum.inl i)) = -(E *ᵥ x) (Sum.inr (Sum.inl i)) :=
      eq_neg_of_add_eq_zero_left hi
    have hnorm := congrArg norm h0
    rw [norm_neg, norm_mul] at hnorm
    have h100 : ‖(100 : ℂ)‖ = 100 := by norm_num
    rw [h100] at hnorm
    have hb := hEx_bound (Sum.inr (Sum.inl i)) 2 (hE_rowI i)
    linarith
  have hRT_ne : transferRT Γ_T Θ Γ_R S 0 0 ≠ 0 := by
    have hval : transferRT Γ_T Θ Γ_R S 0 0 =
        2 * x (Sum.inl 0) + (x (Sum.inr (Sum.inl 0)) + x (Sum.inr (Sum.inl 1))) := by
      rw [transferRT_def, hT_eq]
      dsimp only
      rw [← hcol0 (Sum.inr (Sum.inr 0))]
      simp [Δ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Z_RT, Z_RI]
    have hpos : 0 < ‖transferRT Γ_T Θ Γ_R S 0 0‖ := by
      rw [hval]
      have h1 : ‖(2 : ℂ) * x (Sum.inl 0)‖ -
          ‖x (Sum.inr (Sum.inl 0)) + x (Sum.inr (Sum.inl 1))‖ ≤
          ‖2 * x (Sum.inl 0) + (x (Sum.inr (Sum.inl 0)) + x (Sum.inr (Sum.inl 1)))‖ := by
        have hsub := norm_sub_norm_le (2 * x (Sum.inl 0))
          (-(x (Sum.inr (Sum.inl 0)) + x (Sum.inr (Sum.inl 1))))
        simpa only [sub_neg_eq_add, norm_neg] using hsub
      have h2 : ‖(2 : ℂ) * x (Sum.inl 0)‖ = 2 * ‖x (Sum.inl 0)‖ := by
        rw [norm_mul]; norm_num
      have h3 : ‖x (Sum.inr (Sum.inl 0)) + x (Sum.inr (Sum.inl 1))‖ ≤
          ‖x (Sum.inr (Sum.inl 0))‖ + ‖x (Sum.inr (Sum.inl 1))‖ := norm_add_le _ _
      linarith [hxI_up 0, hxI_up 1]
    exact norm_ne_zero_iff.mp hpos.ne'
  have hGen_ne : generalChannel Γ_T Θ Γ_R S ≠ 0 := by
    intro h0
    have hmul_mat : generalChannel Γ_T Θ Γ_R S *
        (1 + Γ_T * transferTT Γ_T Θ Γ_R S + transferTT Γ_T Θ Γ_R S) = 0 := by
      rw [h0, Matrix.zero_mul]
    have hR_eq : (Γ_R + 1) * transferRT Γ_T Θ Γ_R S =
        (c_R + 1) • transferRT Γ_T Θ Γ_R S := by
      simp [Γ_R, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, add_smul]
    have hmul0 : ((Γ_R + 1) * transferRT Γ_T Θ Γ_R S) = 0 := by
      rw [generalChannel_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hTx, Matrix.mul_one]
        at hmul_mat
      exact hmul_mat
    rw [hR_eq] at hmul0
    have h00 := congrFun (congrFun hmul0 0) 0
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h00
    have hcR1 : c_R + 1 ≠ 0 := by
      intro h
      have heq : c_R = -1 := eq_neg_of_add_eq_zero_left h
      have hn := congrArg norm heq
      rw [norm_neg, norm_one] at hn
      linarith
    rcases mul_eq_zero.mp h00 with h | h
    · exact hcR1 h
    · exact hRT_ne h
  exact ⟨hLoop, hTx, hGen_ne⟩

/-- Joint non-vacuity witness for Sections II–III.B (Result 1 and general channel Eqs. (7)–(9)):
for $T = \mathrm{Fin}\,1$, $I = \mathrm{Fin}\,2$, $R = \mathrm{Fin}\,2$, $Z_0 = 50$,
nonzero coupling impedances `Z_TR`, `Z_IT`, `Z_RT`, `Z_RI`, and a non-diagonal non-symmetric
unitary RIS scattering matrix `Θ = scatteringOfImpedance 50 Z_I`, all Result 1 invertibility
hypotheses (`result1B`, `1 - Θ * result1SII`, `simplifiedImpedance + Z₀ • 1`, and
`generalChannel` loop/TX inverses) hold simultaneously with nonzero channel `generalChannel`,
both for matched (`Γ_T = 0, Γ_R = 0`) and non-matched (`Γ_T = (1/2) • 1, Γ_R = (1/2) • 1`)
port terminations. -/
theorem nonvacuity_generalChannel_result1 :
    let Z₀ : ℝ := 50
    let Z_I : Matrix (Fin 2) (Fin 2) ℂ := !![0, 50; -50, 0]
    let Θ := scatteringOfImpedance Z₀ Z_I
    let Z_TR : Matrix (Fin 1) (Fin 2) ℂ := !![1, 1]
    let Z_IT : Matrix (Fin 2) (Fin 1) ℂ := !![1; Complex.I]
    let Z_RT : Matrix (Fin 2) (Fin 1) ℂ := !![2; 1]
    let Z_RI : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]
    let S := scatteringOfImpedance Z₀ (simplifiedImpedance Z₀ Z_TR Z_IT Z_RT Z_RI)
    let Γ_Tm := (0 : Matrix (Fin 1) (Fin 1) ℂ)
    let Γ_Rm := (0 : Matrix (Fin 2) (Fin 2) ℂ)
    let Γ_Tn := scatteringOfImpedance Z₀ ((150 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
    let Γ_Rn := scatteringOfImpedance Z₀ ((150 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    0 < Z₀ ∧
    Z_TR ≠ 0 ∧ Z_IT ≠ 0 ∧ Z_RT ≠ 0 ∧ Z_RI ≠ 0 ∧
    IsUnit (Z_I + (Z₀ : ℂ) • 1).det ∧
    Θ ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ ¬ Θ.IsDiag ∧ ¬ Θ.IsSymm ∧
    IsUnit (result1B Z₀ Z_TR Z_IT Z_RT Z_RI).det ∧
    IsUnit (1 - Θ * result1SII Z₀ Z_TR Z_IT Z_RT Z_RI).det ∧
    IsUnit (simplifiedImpedance Z₀ Z_TR Z_IT Z_RT Z_RI + (Z₀ : ℂ) • 1).det ∧
    IsUnit (1 - gammaBlock Γ_Tm Θ Γ_Rm * S).det ∧
    IsUnit (1 + Γ_Tm * transferTT Γ_Tm Θ Γ_Rm S + transferTT Γ_Tm Θ Γ_Rm S).det ∧
    generalChannel Γ_Tm Θ Γ_Rm S ≠ 0 ∧
    IsUnit (1 - gammaBlock Γ_Tn Θ Γ_Rn * S).det ∧
    IsUnit (1 + Γ_Tn * transferTT Γ_Tn Θ Γ_Rn S + transferTT Γ_Tn Θ Γ_Rn S).det ∧
    generalChannel Γ_Tn Θ Γ_Rn S ≠ 0 := by
  intro Z₀ Z_I Θ Z_TR Z_IT Z_RT Z_RI S Γ_Tm Γ_Rm Γ_Tn Γ_Rn
  have hZ₀ : 0 < Z₀ := by norm_num [Z₀]
  have hZ_TR : Z_TR ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 0; simp [Z_TR] at this
  have hZ_IT : Z_IT ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 0; simp [Z_IT] at this
  have hZ_RT : Z_RT ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 0; simp [Z_RT] at this
  have hZ_RI : Z_RI ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 0; simp [Z_RI] at this
  have hZI_skew : Z_Iᴴ = -Z_I := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z_I, Matrix.conjTranspose_apply]
  have hZI_det : IsUnit (Z_I + (Z₀ : ℂ) • 1).det :=
    isUnit_det_add_smul_one_of_skewHermitian hZ₀ hZI_skew
  have hΘ_eq : Θ = !![0, 1; -1, 0] := by
    have hinv : (Z_I + (Z₀ : ℂ) • 1)⁻¹ = (100 : ℂ)⁻¹ • !![(1 : ℂ), -1; 1, 1] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Z_I, Z₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> norm_num
    rw [show Θ = scatteringOfImpedance Z₀ Z_I from rfl, scatteringOfImpedance_def, hinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Z_I, Z₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> norm_num
  have hΘ_unit : Θ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    scatteringOfImpedance_mem_unitaryGroup_of_skewHermitian hZ₀ hZI_skew
  have hΘ_not_diag : ¬ Θ.IsDiag := by
    intro hd
    have h01 := hd (by decide : (0 : Fin 2) ≠ 1)
    rw [hΘ_eq] at h01
    simp at h01
  have hΘ_not_symm : ¬ Θ.IsSymm := by
    intro hs
    have h01 := congrFun (congrFun hs.eq 0) 1
    rw [hΘ_eq] at h01
    simp at h01
    norm_num at h01
  have hB_eq : result1B Z₀ Z_TR Z_IT Z_RT Z_RI =
      !![100 - (199 - Complex.I) / 10000, -(199 - Complex.I) / 10000;
         -(99 + Complex.I) / 10000, 100 - (99 + Complex.I) / 10000] := by
    rw [result1B_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Z₀, Z_TR, Z_IT, Z_RT, Z_RI] <;>
      norm_num [Complex.ext_iff]
  have hB_det_eq : (result1B Z₀ Z_TR Z_IT Z_RT Z_RI).det = 499851 / 50 := by
    rw [hB_eq, Matrix.det_fin_two]
    norm_num [Complex.ext_iff, Complex.I_sq]
  have hB : IsUnit (result1B Z₀ Z_TR Z_IT Z_RT Z_RI).det := by
    rw [hB_det_eq]
    norm_num
  have hBinv_eq : (result1B Z₀ Z_TR Z_IT Z_RT Z_RI)⁻¹ =
      (50 / 499851 : ℂ) • !![100 - (99 + Complex.I) / 10000, (199 - Complex.I) / 10000;
                              (99 + Complex.I) / 10000, 100 - (199 - Complex.I) / 10000] := by
    rw [Matrix.inv_def, hB_det_eq, hB_eq, Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num [Complex.ext_iff]
  have hLoopSII : IsUnit (1 - Θ * result1SII Z₀ Z_TR Z_IT Z_RT Z_RI).det := by
    rw [result1SII_def, result1AIR_def, hBinv_eq, hΘ_eq, isUnit_iff_ne_zero, Matrix.det_fin_two]
    simp only [Z₀, Z_TR, Z_IT, Z_RI, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.smul_apply, Fin.sum_univ_two, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num [Complex.ext_iff, Complex.I_sq]
  have hZdet : IsUnit (simplifiedImpedance Z₀ Z_TR Z_IT Z_RT Z_RI + (Z₀ : ℂ) • 1).det :=
    isUnit_det_simplifiedImpedance_add hZ₀.ne' Z_TR Z_IT Z_RT Z_RI hB
  have hm := nonvacuity_channel_core 0 0 (by norm_num) (by norm_num)
  dsimp only at hm
  have hΓ_Tm_eq : Γ_Tm = (0 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by simp [Γ_Tm]
  have hΓ_Rm_eq : Γ_Rm = (0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp [Γ_Rm]
  have hΓ_Tn_eq : Γ_Tn = (1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [show Γ_Tn = scatteringOfImpedance Z₀ ((150 : ℂ) • 1) from rfl, scatteringOfImpedance_def]
    have hinv : ((150 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) + (Z₀ : ℂ) • 1)⁻¹ =
        (200 : ℂ)⁻¹ • 1 := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j
      simp [Z₀]; norm_num
    rw [hinv]
    ext i j; fin_cases i; fin_cases j
    simp [Z₀]; norm_num
  have hΓ_Rn_eq : Γ_Rn = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [show Γ_Rn = scatteringOfImpedance Z₀ ((150 : ℂ) • 1) from rfl, scatteringOfImpedance_def]
    have hinv : ((150 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Z₀ : ℂ) • 1)⁻¹ =
        (200 : ℂ)⁻¹ • 1 := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [Z₀] <;> norm_num
    rw [hinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z₀] <;> norm_num
  have hn := nonvacuity_channel_core (1 / 2) (1 / 2) (by norm_num) (by norm_num)
  dsimp only at hn
  rw [← hΘ_eq, ← hΓ_Tm_eq, ← hΓ_Rm_eq] at hm
  rw [← hΘ_eq, ← hΓ_Tn_eq, ← hΓ_Rn_eq] at hn
  exact ⟨hZ₀, hZ_TR, hZ_IT, hZ_RT, hZ_RI, hZI_det, hΘ_unit, hΘ_not_diag, hΘ_not_symm, hB,
    hLoopSII, hZdet, hm.1, hm.2.1, hm.2.2, hn.1, hn.2.1, hn.2.2⟩

/-- Joint non-vacuity witness for Sections III.B (Result 2) and IV.A (case study channels,
strengths, and achievable rates): exhibits concrete nonzero channel vectors `h_RDI`, `h_BI`,
`h_ITU`, positive transmit powers and noise variances, and a non-reciprocal non-diagonal unitary
`Θ` satisfying `generalChannel = ssChannel` (via Result 2) and matching `caseChannelSS` (via
Result 3) with strictly positive strengths and achievable rates. -/
theorem nonvacuity_result2_caseStudy_rates :
    let h_RDI : Fin 2 → ℂ := ![1, 1]
    let h_BI : Fin 2 → ℂ := ![1, 2]
    let h_ITU : Fin 2 → ℂ := ![1, -1]
    let Θ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
    let H_RI : Matrix (Unit ⊕ Unit) (Fin 2) ℂ :=
      Matrix.fromRows (Matrix.replicateRow Unit h_BI) (Matrix.replicateRow Unit h_RDI)
    let H_IT : Matrix (Fin 2) (Unit ⊕ Unit) ℂ :=
      Matrix.fromCols (Matrix.replicateCol Unit h_BI) (Matrix.replicateCol Unit h_ITU)
    let S := scatteringOfImpedance 50
      (simplifiedImpedance 50 (0 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ)
        ((100 : ℂ) • H_IT) 0 ((100 : ℂ) • H_RI))
    Θ ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ ¬ Θ.IsDiag ∧ ¬ Θ.IsSymm ∧
    generalChannel 0 Θ 0 S (Sum.inl ()) (Sum.inr ()) =
      caseChannelSS h_RDI h_BI h_ITU Θ 0 1 ∧
    generalChannel 0 Θ 0 S (Sum.inr ()) (Sum.inl ()) =
      caseChannelSS h_RDI h_BI h_ITU Θ 1 0 ∧
    caseChannelSS h_RDI h_BI h_ITU Θ ≠ caseChannelNoSS h_RDI h_BI h_ITU Θ ∧
    0 < strengthSS_D h_RDI h_BI Θ ∧
    0 < strengthSS_U h_BI h_ITU Θ ∧
    0 < rateSS_D 1 1 1 h_RDI h_BI h_ITU Θ ∧
    0 < rateSS_U 1 1 1 h_BI h_ITU Θ ∧
    0 < rateNoSS_D 1 1 1 h_RDI h_BI h_ITU Θ ∧
    0 < rateNoSS_U 1 1 1 h_BI h_ITU Θ := by
  intro h_RDI h_BI h_ITU Θ H_RI H_IT S
  have hΘ_unit : Θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Θ, Matrix.mul_apply, Fin.sum_univ_two]
  have hΘ_not_diag : ¬ Θ.IsDiag := by
    intro h
    have h01 := h (by decide : (0 : Fin 2) ≠ 1)
    simp [Θ] at h01
  have hΘ_not_symm : ¬ Θ.IsSymm := by
    intro h
    have h01 := congrFun (congrFun h.eq 0) 1
    simp [Θ] at h01
    norm_num at h01
  have hgen_eq : generalChannel 0 Θ 0 S = ssChannel 0 H_RI Θ H_IT := by
    have h2 := result2_generalChannel_zero_ZTR (Z₀ := 50) (by norm_num) Θ
      ((100 : ℂ) • H_IT) 0 ((100 : ℂ) • H_RI)
    dsimp only at h2
    have hscale : (2 * ((50 : ℝ) : ℂ))⁻¹ * 100 = 1 := by norm_num
    rw [smul_zero, smul_smul, hscale, one_smul, smul_smul, hscale, one_smul] at h2
    exact h2
  have h3 := result3_ssChannel h_RDI h_BI h_ITU Θ
  dsimp only at h3
  have hgen_01 : generalChannel 0 Θ 0 S (Sum.inl ()) (Sum.inr ()) =
      caseChannelSS h_RDI h_BI h_ITU Θ 0 1 := by
    rw [hgen_eq]
    exact h3.2.1
  have hgen_10 : generalChannel 0 Θ 0 S (Sum.inr ()) (Sum.inl ()) =
      caseChannelSS h_RDI h_BI h_ITU Θ 1 0 := by
    rw [hgen_eq]
    exact h3.2.2.1
  have hss_ne : caseChannelSS h_RDI h_BI h_ITU Θ ≠ caseChannelNoSS h_RDI h_BI h_ITU Θ := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [caseChannelSS_def, caseChannelNoSS_def, Θ, h_BI, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two] at h00
    norm_num at h00
  have hD_val : strengthSS_D h_RDI h_BI Θ = 4 := by
    rw [strengthSS_D_def]
    simp [h_RDI, h_BI, Θ, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.normSq_apply]
    norm_num
  have hU_val : strengthSS_U h_BI h_ITU Θ = 4 := by
    rw [strengthSS_U_def]
    simp [h_BI, h_ITU, Θ, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.normSq_apply]
    norm_num
  have hD_pos : 0 < strengthSS_D h_RDI h_BI Θ := by rw [hD_val]; norm_num
  have hU_pos : 0 < strengthSS_U h_BI h_ITU Θ := by rw [hU_val]; norm_num
  have hrateSS_D : 0 < rateSS_D 1 1 1 h_RDI h_BI h_ITU Θ := by
    rw [rateSS_D_def, hD_val]
    refine Real.logb_pos one_lt_two ?_
    have hden : 0 < 1 * Complex.normSq (h_RDI ⬝ᵥ ((Θ - 1) *ᵥ h_ITU)) + 1 := by
      linarith [Complex.normSq_nonneg (h_RDI ⬝ᵥ ((Θ - 1) *ᵥ h_ITU))]
    linarith [div_pos (by norm_num : (0 : ℝ) < 1 * 4) hden]
  have hrateSS_U : 0 < rateSS_U 1 1 1 h_BI h_ITU Θ := by
    rw [rateSS_U_def, hU_val]
    refine Real.logb_pos one_lt_two ?_
    have hden : 0 < 1 * Complex.normSq (h_BI ⬝ᵥ ((Θ - 1) *ᵥ h_BI)) + 1 := by
      linarith [Complex.normSq_nonneg (h_BI ⬝ᵥ ((Θ - 1) *ᵥ h_BI))]
    linarith [div_pos (by norm_num : (0 : ℝ) < 1 * 4) hden]
  have hrateNoSS_D : 0 < rateNoSS_D 1 1 1 h_RDI h_BI h_ITU Θ := by
    rw [rateNoSS_D_def, strengthNoSS_D_def]
    have hnum : strengthNoSS_D h_RDI h_BI Θ = 1 := by
      rw [strengthNoSS_D_def]
      simp [h_RDI, h_BI, Θ, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.normSq_apply]
      norm_num
    rw [← strengthNoSS_D_def, hnum]
    refine Real.logb_pos one_lt_two ?_
    have hden : 0 < 1 * Complex.normSq (h_RDI ⬝ᵥ (Θ *ᵥ h_ITU)) + 1 := by
      linarith [Complex.normSq_nonneg (h_RDI ⬝ᵥ (Θ *ᵥ h_ITU))]
    linarith [div_pos (by norm_num : (0 : ℝ) < 1 * 1) hden]
  have hrateNoSS_U : 0 < rateNoSS_U 1 1 1 h_BI h_ITU Θ := by
    rw [rateNoSS_U_def, strengthNoSS_U_def]
    have hnum : strengthNoSS_U h_BI h_ITU Θ = 9 := by
      rw [strengthNoSS_U_def]
      simp [h_BI, h_ITU, Θ, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.normSq_apply]
      norm_num
    rw [← strengthNoSS_U_def, hnum]
    refine Real.logb_pos one_lt_two ?_
    have hden : 0 < 1 * Complex.normSq (h_BI ⬝ᵥ (Θ *ᵥ h_BI)) + 1 := by
      linarith [Complex.normSq_nonneg (h_BI ⬝ᵥ (Θ *ᵥ h_BI))]
    linarith [div_pos (by norm_num : (0 : ℝ) < 1 * 9) hden]
  exact ⟨hΘ_unit, hΘ_not_diag, hΘ_not_symm, hgen_01, hgen_10, hss_ne, hD_pos, hU_pos,
    hrateSS_D, hrateSS_U, hrateNoSS_D, hrateNoSS_U⟩

end NonVacuity

end Papers.arxiv_2411_04370
