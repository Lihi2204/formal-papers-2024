module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyan Ni, Yihao Zhao, Zhonghan Hu,
   "Non-unique Hamiltonians for Discrete Symplectic Dynamics", arXiv:2405.07410,
   https://arxiv.org/abs/2405.07410, DOI: https://doi.org/10.1063/5.0221014. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07410.CategoryOne

/-!
# Complete Classification of Shadow Hamiltonians for Discrete Symplectic Dynamics

Categories ii and iii and the complete three-category classification of time-independent quadratic
shadow Hamiltonians generating discrete symplectic dynamics
`(q((n+1)τ), p((n+1)τ)) = R (q(nτ), p(nτ))` for the 1D harmonic oscillator (`arXiv:2405.07410`,
building on Category i from `Papers.arxiv_2405_07410.CategoryOne`):

1. **Category ii — Scalar involution (`R = ±1`)**:
   - Matrix logarithm `categoryTwoLogMatrix` and shadow Hamiltonian `categoryTwoHamiltonian`
     parameterized by `m : ℤ` and `(C₁, C₂, C₃) ∈ ℂ^3` with `C₁ ^ 2 + C₂ * C₃ = 1`.
   - Forward identity `exp Z = ±1`, exhaustiveness converse for all traceless logarithms of `±1`,
     and infinitely many distinct real-valued and complex-valued shadow Hamiltonians for both
     `R = 1` and `R = -1`.
2. **Category iii — Non-diagonalizable Jordan blocks (`trace R = ±2`, `R ≠ ±1`)**:
   - **Subcase iii-a (`trace R = 2`, `R ≠ 1`)**: unique traceless logarithm `Z = R - 1`, unique
     shadow Hamiltonian `categoryThreePlusHamiltonian R τ` up to an additive constant among
     differentiable Hamiltonians, real-valuedness when `R` is real, and real canonical flow
     coinciding with `discreteStep`.
   - **Subcase iii-b (`trace R = -2`, `R ≠ -1`)**: non-existence of any traceless matrix logarithm
     `Z` (`NormedSpace.exp Z = R`) and non-existence of any differentiable Hamiltonian.
3. **Complete trichotomy (`symplectic_shadow_hamiltonian_trichotomy`)**:
   - Exhaustive and pairwise-disjoint four-regime classification for every `2 × 2` complex
     symplectic matrix `R` (`R.det = 1`) into Categories i, ii, iii-a, and iii-b.

## Main declarations

* `Papers.arxiv_2405_07410.categoryTwoSignCoeff`,
  `Papers.arxiv_2405_07410.categoryTwoLogMatrix`,
  `Papers.arxiv_2405_07410.categoryTwoHamiltonian`,
  `Papers.arxiv_2405_07410.exp_categoryTwoLogMatrix`,
  `Papers.arxiv_2405_07410.exists_categoryTwoLogMatrix_of_exp_eq_pm_one`,
  `Papers.arxiv_2405_07410.exists_infinitely_many_real_and_complex_categoryTwo`: Category ii
  forward, converse, and infinite real/complex multiplicity.
* `Papers.arxiv_2405_07410.categoryThreePlusHamiltonian`,
  `Papers.arxiv_2405_07410.exp_sub_one_eq_of_trace_eq_two`,
  `Papers.arxiv_2405_07410.unique_traceless_log_of_trace_eq_two`,
  `Papers.arxiv_2405_07410.existsUnique_traceless_log_of_trace_eq_two`,
  `Papers.arxiv_2405_07410.categoryThreePlus_hamiltonian_unique_up_to_const`,
  `Papers.arxiv_2405_07410.categoryThreePlusHamiltonian_map_ofReal`,
  `Papers.arxiv_2405_07410.categoryThreePlus_real_flow`: Category iii-a uniqueness and real flow.
* `Papers.arxiv_2405_07410.not_exists_traceless_log_of_trace_eq_neg_two`,
  `Papers.arxiv_2405_07410.not_exists_hamiltonian_of_trace_eq_neg_two`: Category iii-b
  non-existence.
* `Papers.arxiv_2405_07410.symplectic_shadow_hamiltonian_trichotomy`,
  `Papers.arxiv_2405_07410.symplectic_shadow_hamiltonian_trichotomy_disjoint`: complete
  four-regime classification theorem.

## Source correspondence

* `nonunique.tex`:
  * Category ii (`\label{eq:h2}`, `nonunique.tex:71-73`, `nonunique.tex:111-113`):
    `categoryTwoSignCoeff`, `categoryTwoLogMatrix`, `categoryTwoHamiltonian`,
    `generalShadowHamiltonian_categoryTwoLogMatrix`, `exp_categoryTwoLogMatrix`,
    `exists_infinitely_many_real_and_complex_categoryTwo`,
    `exists_categoryTwoLogMatrix_of_exp_eq_pm_one`.
  * Category iii (`\label{eq:jordan}`, `nonunique.tex:75-79`,
    `nonunique.tex:115-118`): `categoryThreePlusHamiltonian`, `generalShadowHamiltonian_sub_one`,
    `exp_sub_one_eq_of_trace_eq_two`, `unique_traceless_log_of_trace_eq_two`,
    `existsUnique_traceless_log_of_trace_eq_two`,
    `categoryThreePlus_hamiltonian_unique_up_to_const`, `categoryThreePlusHamiltonian_map_ofReal`,
    `categoryThreePlus_real_flow`, `not_exists_traceless_log_of_trace_eq_neg_two`,
    `not_exists_hamiltonian_of_trace_eq_neg_two`.
  * Complete classification (`nonunique.tex:54-80`, `nonunique.tex:105-118`):
    `symplectic_shadow_hamiltonian_trichotomy`, `symplectic_shadow_hamiltonian_trichotomy_disjoint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_07410

open Matrix NormedSpace

section CategoryTwo

/-- Eigenvalue branch multiplier `i π (4 m + 1 ∓ 1) / 2` in Category ii (`plus = true` for
`R = 1`, `plus = false` for `R = -1`). -/
noncomputable def categoryTwoSignCoeff (plus : Bool) (m : ℤ) : ℂ :=
  Complex.I * Real.pi * ((4 * (m : ℂ) + 1 + if plus then -1 else 1) / 2)

/-- Definitional unfolding of `categoryTwoSignCoeff`. -/
theorem categoryTwoSignCoeff_def (plus : Bool) (m : ℤ) :
    categoryTwoSignCoeff plus m =
      Complex.I * Real.pi * ((4 * (m : ℂ) + 1 + if plus then -1 else 1) / 2) := by rfl

private lemma categoryTwoSignCoeff_eq_multivaluedLog (plus : Bool) (m : ℤ) :
    categoryTwoSignCoeff plus m = multivaluedLog (if plus then 1 else -1) m := by
  cases plus <;>
    simp [categoryTwoSignCoeff_def, multivaluedLog_def, Complex.log_neg_one, Complex.log_one] <;>
    ring

/-- Category ii traceless matrix logarithm `Z(m)` for `R = ±1` and parameters satisfying
`C₁ ^ 2 + C₂ * C₃ = 1`. -/
noncomputable def categoryTwoLogMatrix (plus : Bool) (C₁ C₂ C₃ : ℂ) (m : ℤ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  categoryTwoSignCoeff plus m • mat2 C₁ C₂ C₃ (-C₁)

/-- Definitional unfolding of `categoryTwoLogMatrix`. -/
theorem categoryTwoLogMatrix_def (plus : Bool) (C₁ C₂ C₃ : ℂ) (m : ℤ) :
    categoryTwoLogMatrix plus C₁ C₂ C₃ m =
      categoryTwoSignCoeff plus m • mat2 C₁ C₂ C₃ (-C₁) := by rfl

/-- Every `categoryTwoLogMatrix` has zero trace. -/
theorem trace_categoryTwoLogMatrix (plus : Bool) (C₁ C₂ C₃ : ℂ) (m : ℤ) :
    Matrix.trace (categoryTwoLogMatrix plus C₁ C₂ C₃ m) = 0 := by
  simp only [categoryTwoLogMatrix_def, Matrix.trace_smul, mat2_trace, smul_eq_mul]
  ring

/-- Category ii shadow Hamiltonian `H(τ, q, p | m)` for `R = ±1` and `C₁ ^ 2 + C₂ * C₃ = 1`. -/
noncomputable def categoryTwoHamiltonian (plus : Bool) (C₁ C₂ C₃ τ q p : ℂ) (m : ℤ) : ℂ :=
  categoryTwoSignCoeff plus m * ((C₂ * p ^ 2 - C₃ * q ^ 2 + 2 * C₁ * p * q) / (2 * τ))

/-- Definitional unfolding of `categoryTwoHamiltonian`. -/
theorem categoryTwoHamiltonian_def (plus : Bool) (C₁ C₂ C₃ τ q p : ℂ) (m : ℤ) :
    categoryTwoHamiltonian plus C₁ C₂ C₃ τ q p m =
      categoryTwoSignCoeff plus m * ((C₂ * p ^ 2 - C₃ * q ^ 2 + 2 * C₁ * p * q) / (2 * τ)) := by
  rfl

/-- Evaluation lemma for `categoryTwoHamiltonian`. -/
@[simp] theorem categoryTwoHamiltonian_apply (plus : Bool) (C₁ C₂ C₃ τ q p : ℂ) (m : ℤ) :
    categoryTwoHamiltonian plus C₁ C₂ C₃ τ q p m =
      categoryTwoSignCoeff plus m * ((C₂ * p ^ 2 - C₃ * q ^ 2 + 2 * C₁ * p * q) / (2 * τ)) := by
  rfl

/-- `generalShadowHamiltonian` evaluated on `categoryTwoLogMatrix` coincides identically with
`categoryTwoHamiltonian`. -/
theorem generalShadowHamiltonian_categoryTwoLogMatrix (plus : Bool) (C₁ C₂ C₃ τ q p : ℂ)
    (m : ℤ) :
    generalShadowHamiltonian (categoryTwoLogMatrix plus C₁ C₂ C₃ m) τ q p =
      categoryTwoHamiltonian plus C₁ C₂ C₃ τ q p m := by
  simp only [generalShadowHamiltonian_def, categoryTwoLogMatrix_def, categoryTwoHamiltonian_def,
    Matrix.smul_apply, mat2_apply_zero_zero, mat2_apply_zero_one, mat2_apply_one_zero,
    smul_eq_mul]
  ring

/-- Category ii matrix exponential theorem: whenever `C₁ ^ 2 + C₂ * C₃ = 1`,
`NormedSpace.exp (categoryTwoLogMatrix plus C₁ C₂ C₃ m) = if plus then 1 else -1` for every
`m : ℤ`. -/
theorem exp_categoryTwoLogMatrix (plus : Bool) {C₁ C₂ C₃ : ℂ}
    (hC : C₁ ^ 2 + C₂ * C₃ = 1) (m : ℤ) :
    NormedSpace.exp (categoryTwoLogMatrix plus C₁ C₂ C₃ m) =
      if plus then (1 : Matrix (Fin 2) (Fin 2) ℂ) else -1 := by
  set y : ℂ := if plus then 1 else -1
  have hy0 : y ≠ 0 := by cases plus <;> norm_num [y]
  have hy_inv : y⁻¹ = y := by cases plus <;> norm_num [y]
  set ω := categoryTwoSignCoeff plus m
  have hω_eq : ω = multivaluedLog y m := categoryTwoSignCoeff_eq_multivaluedLog plus m
  have hmat : categoryTwoLogMatrix plus C₁ C₂ C₃ m =
      mat2 (ω * C₁) (ω * C₂) (ω * C₃) (-(ω * C₁)) := by
    simp only [categoryTwoLogMatrix_def, ω, mat2_smul, smul_eq_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsq : (ω * C₁) ^ 2 + (ω * C₂) * (ω * C₃) = ω ^ 2 := by
    calc (ω * C₁) ^ 2 + (ω * C₂) * (ω * C₃) = ω ^ 2 * (C₁ ^ 2 + C₂ * C₃) := by ring
      _ = ω ^ 2 * 1 := by rw [hC]
      _ = ω ^ 2 := mul_one _
  by_cases hω0 : ω = 0
  · have hm0 : multivaluedLog y m = 0 := hω_eq.symm.trans hω0
    have hy1 : y = 1 := ((multivaluedLog_eq_zero_iff hy0 m).mp hm0).1
    have hplus : plus = true := by
      cases plus
      · norm_num [y] at hy1
      · rfl
    have h0 : (ω * C₁) ^ 2 + (ω * C₂) * (ω * C₃) = 0 := by rw [hsq, hω0]; simp
    rw [hmat, exp_traceless_eq_one_add h0]
    simp [hω0, hplus]
  · rw [hmat, exp_traceless_eq_cosh_sinh hω0 hsq]
    have hexp_ω : Complex.exp ω = y := by rw [hω_eq]; exact exp_multivaluedLog hy0 m
    have hexp_neg_ω : Complex.exp (-ω) = y := by rw [Complex.exp_neg, hexp_ω, hy_inv]
    have hcosh : Complex.cosh ω = y := by
      rw [Complex.cosh, hexp_ω, hexp_neg_ω]
      ring
    have hsinh : Complex.sinh ω = 0 := by
      rw [Complex.sinh, hexp_ω, hexp_neg_ω]
      ring
    rw [hcosh, hsinh, zero_div, zero_smul, add_zero]
    cases plus <;> simp [y]

/-- Infinitely many real-valued and infinitely many non-real complex-valued shadow Hamiltonians in
Category ii for both `R = 1` (`plus = true`) and `R = -1` (`plus = false`). -/
theorem exists_infinitely_many_real_and_complex_categoryTwo (plus : Bool) {τ : ℝ} (hτ : τ ≠ 0) :
    (∃ H_real : ℕ → ℝ → ℝ → ℝ,
      (∀ n : ℕ, ∃ C₁ C₂ C₃ : ℂ, C₁ ^ 2 + C₂ * C₃ = 1 ∧
        ∀ q p : ℝ, (H_real n q p : ℂ) = categoryTwoHamiltonian plus C₁ C₂ C₃ τ q p 1) ∧
      Function.Injective (fun n : ℕ ↦ H_real n 1 0)) ∧
    (∃ H_cplx : ℕ → ℝ → ℝ → ℂ,
      (∀ n : ℕ, ∃ C₁ C₂ C₃ : ℂ, C₁ ^ 2 + C₂ * C₃ = 1 ∧
        ∀ q p : ℝ, H_cplx n q p = categoryTwoHamiltonian plus C₁ C₂ C₃ τ q p 1) ∧
      (∀ n : ℕ, (H_cplx n 1 0).im ≠ 0) ∧
      Function.Injective (fun n : ℕ ↦ H_cplx n 1 0)) := by
  let kR : ℝ := if plus then 2 else 3
  have hkR0 : kR ≠ 0 := by cases plus <;> simp [kR]
  have hk_eq : ((4 * (1 : ℂ) + 1 + if plus then -1 else 1) / 2) = (kR : ℂ) := by
    cases plus <;> simp [kR] <;> ring
  have hfactor : kR * Real.pi / (2 * τ) ≠ 0 :=
    div_ne_zero (mul_ne_zero hkR0 Real.pi_ne_zero) (mul_ne_zero two_ne_zero hτ)
  refine ⟨?_, ?_⟩
  · refine ⟨fun n q p ↦ kR * Real.pi * ((p ^ 2 + (1 + (n : ℝ) ^ 2) * q ^ 2 + 2 * n * p * q) /
      (2 * τ)), fun n ↦ ?_, fun n₁ n₂ h ↦ ?_⟩
    · refine ⟨-Complex.I * n, -Complex.I, Complex.I * (1 + (n : ℂ) ^ 2), ?_, fun q p ↦ ?_⟩
      · calc (-Complex.I * (n : ℂ)) ^ 2 + (-Complex.I) * (Complex.I * (1 + (n : ℂ) ^ 2))
            = Complex.I ^ 2 * (n : ℂ) ^ 2 - Complex.I ^ 2 * (1 + (n : ℂ) ^ 2) := by ring
          _ = -((n : ℂ) ^ 2) - -(1 + (n : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
          _ = 1 := by ring
      · simp only [categoryTwoHamiltonian_def, categoryTwoSignCoeff_def, Int.cast_one, hk_eq]
        have hI : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
        push_cast
        set Q : ℂ := ((p : ℂ) ^ 2 + (1 + (n : ℂ) ^ 2) * (q : ℂ) ^ 2 +
          2 * (n : ℂ) * (p : ℂ) * (q : ℂ)) / (2 * (τ : ℂ))
        have hQ : ((-Complex.I * (p : ℂ) ^ 2 - Complex.I * (1 + (n : ℂ) ^ 2) * (q : ℂ) ^ 2 +
            2 * (-Complex.I * (n : ℂ)) * (p : ℂ) * (q : ℂ)) / (2 * (τ : ℂ))) = -Complex.I * Q := by
          simp only [Q]; ring
        rw [hQ]
        calc (kR : ℂ) * Real.pi * Q = (Complex.I * (-Complex.I)) * ((kR : ℂ) * Real.pi * Q) := by
              rw [hI, one_mul]
          _ = Complex.I * Real.pi * (kR : ℂ) * (-Complex.I * Q) := by ring
    · dsimp at h
      have hrew : ∀ n : ℕ,
          kR * Real.pi * ((0 ^ 2 + (1 + (n : ℝ) ^ 2) * 1 ^ 2 + 2 * (n : ℝ) * 0 * 1) / (2 * τ)) =
            (kR * Real.pi / (2 * τ)) * (1 + (n : ℝ) ^ 2) := fun n ↦ by ring
      rw [hrew n₁, hrew n₂] at h
      have hsq_eq : (n₁ : ℝ) ^ 2 = (n₂ : ℝ) ^ 2 := by
        linear_combination mul_left_cancel₀ hfactor h
      have hnat_sq : n₁ ^ 2 = n₂ ^ 2 := by exact_mod_cast hsq_eq
      exact Nat.pow_left_injective two_ne_zero hnat_sq
  · have hval : ∀ n : ℕ,
        categoryTwoHamiltonian plus (n + 2 : ℕ) 1 (1 - ((n + 2 : ℕ) : ℂ) ^ 2)
            (τ : ℂ) (1 : ℝ) (0 : ℝ) 1 =
          (((kR * Real.pi / (2 * τ)) * (((n + 2 : ℕ) : ℝ) ^ 2 - 1) : ℝ) : ℂ) * Complex.I := by
      intro n
      simp only [categoryTwoHamiltonian_def, categoryTwoSignCoeff_def, Int.cast_one, hk_eq]
      push_cast; ring
    refine ⟨fun n q p ↦
        categoryTwoHamiltonian plus (n + 2 : ℕ) 1 (1 - ((n + 2 : ℕ) : ℂ) ^ 2) τ q p 1,
      fun n ↦ ⟨(n + 2 : ℕ), 1, 1 - ((n + 2 : ℕ) : ℂ) ^ 2, by ring, fun _ _ ↦ rfl⟩,
      fun n ↦ ?_, fun n₁ n₂ h ↦ ?_⟩
    · dsimp only
      rw [hval n]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero]
      refine mul_ne_zero hfactor ?_
      have hge : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
      nlinarith
    · dsimp only at h
      rw [hval n₁, hval n₂] at h
      have him := congr_arg Complex.im h
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero] at him
      have hsq_eq : ((n₁ + 2 : ℕ) : ℝ) ^ 2 = ((n₂ + 2 : ℕ) : ℝ) ^ 2 := by
        linear_combination mul_left_cancel₀ hfactor him
      have hnat_sq : (n₁ + 2) ^ 2 = (n₂ + 2) ^ 2 := by exact_mod_cast hsq_eq
      have hadd := Nat.pow_left_injective two_ne_zero hnat_sq
      omega

/-- Category ii exhaustiveness converse: every traceless `2 × 2` complex matrix `Z` exponentiating
to `1` (`plus = true`) or `-1` (`plus = false`) equals `categoryTwoLogMatrix plus C₁ C₂ C₃ m` for
some `m : ℤ` and `C₁, C₂, C₃ : ℂ` with `C₁ ^ 2 + C₂ * C₃ = 1`. -/
theorem exists_categoryTwoLogMatrix_of_exp_eq_pm_one {plus : Bool}
    {Z : Matrix (Fin 2) (Fin 2) ℂ} (htrZ : Matrix.trace Z = 0)
    (hexp : NormedSpace.exp Z = if plus then (1 : Matrix (Fin 2) (Fin 2) ℂ) else -1) :
    ∃ m : ℤ, ∃ C₁ C₂ C₃ : ℂ, C₁ ^ 2 + C₂ * C₃ = 1 ∧
      Z = categoryTwoLogMatrix plus C₁ C₂ C₃ m := by
  have htrZ' : Z 1 1 = -Z 0 0 := by
    have h0 : Z 0 0 + Z 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htrZ
    exact eq_neg_of_add_eq_zero_right h0
  set z₁ : ℂ := Z 0 0
  set z₂ : ℂ := Z 0 1
  set z₃ : ℂ := Z 1 0
  have hZ_mat : Z = mat2 z₁ z₂ z₃ (-z₁) := by
    conv_lhs => rw [← mat2_eta Z]
    rw [htrZ']
  obtain ⟨ω₀, hω₀⟩ := exists_complex_sq_eq (z₁ ^ 2 + z₂ * z₃)
  by_cases hω₀_zero : ω₀ = 0
  · have hnilp : z₁ ^ 2 + z₂ * z₃ = 0 := by rw [← hω₀, hω₀_zero, sq, zero_mul]
    have h1Z : 1 + Z = if plus then (1 : Matrix (Fin 2) (Fin 2) ℂ) else -1 := by
      rw [← hexp, hZ_mat, exp_traceless_eq_one_add hnilp, ← hZ_mat]
    cases plus
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1Z
      have htr_contra := congr_arg Matrix.trace h1Z
      simp only [Matrix.trace_add, Matrix.trace_one, Matrix.trace_neg, Fintype.card_fin,
        Nat.cast_ofNat, htrZ, add_zero] at htr_contra
      norm_num at htr_contra
    · simp only [↓reduceIte] at h1Z
      have hZ0 : Z = 0 := by rw [← add_sub_cancel_left 1 Z, h1Z, sub_self]
      refine ⟨0, 1, 0, 0, by norm_num, ?_⟩
      have hcoeff0 : categoryTwoSignCoeff true 0 = 0 := by
        simp [categoryTwoSignCoeff_def]
      rw [categoryTwoLogMatrix_def, hcoeff0, zero_smul, hZ0]
  · set y : ℂ := if plus then 1 else -1
    have hy0 : y ≠ 0 := by cases plus <;> norm_num [y]
    have hy_sq : y ^ 2 = 1 := by cases plus <;> norm_num [y]
    have hR_eq : (if plus then (1 : Matrix (Fin 2) (Fin 2) ℂ) else -1) =
        Complex.cosh ω₀ • 1 + (Complex.sinh ω₀ / ω₀) • Z := by
      rw [← hexp, hZ_mat, exp_traceless_eq_cosh_sinh hω₀_zero hω₀.symm, ← hZ_mat]
    have htr_eq : (2 : ℂ) * y = 2 * Complex.cosh ω₀ := by
      have htr_l : Matrix.trace (if plus then (1 : Matrix (Fin 2) (Fin 2) ℂ) else -1) =
          (2 : ℂ) * y := by
        cases plus <;> simp [y]
      have htr_r : Matrix.trace (Complex.cosh ω₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (Complex.sinh ω₀ / ω₀) • Z) = 2 * Complex.cosh ω₀ := by
        rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
          Fintype.card_fin, htrZ, smul_zero, add_zero, smul_eq_mul]
        norm_num; ring
      rw [← htr_l, ← htr_r, hR_eq]
    have hcosh : Complex.cosh ω₀ = y := by linear_combination -(1 / 2 : ℂ) * htr_eq
    have hexp_ω : Complex.exp ω₀ = y := by
      rw [Complex.cosh] at hcosh
      have hquad : (Complex.exp ω₀ - y) ^ 2 = 0 := by
        have hmul : (Complex.exp ω₀ + Complex.exp (-ω₀)) * Complex.exp ω₀ =
            (2 * y) * Complex.exp ω₀ := by
          linear_combination 2 * Complex.exp ω₀ * hcosh
        rw [Complex.exp_neg, add_mul, inv_mul_cancel₀ (Complex.exp_ne_zero ω₀)] at hmul
        calc (Complex.exp ω₀ - y) ^ 2
            = Complex.exp ω₀ ^ 2 - 2 * y * Complex.exp ω₀ + y ^ 2 := by ring
          _ = Complex.exp ω₀ ^ 2 - 2 * y * Complex.exp ω₀ + 1 := by rw [hy_sq]
          _ = 0 := by linear_combination hmul
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hquad)
    obtain ⟨m, hm⟩ := exists_int_eq_multivaluedLog_of_exp_eq hy0 hexp_ω
    have hm_coeff : ω₀ = categoryTwoSignCoeff plus m :=
      hm.trans (categoryTwoSignCoeff_eq_multivaluedLog plus m).symm
    refine ⟨m, z₁ / ω₀, z₂ / ω₀, z₃ / ω₀, ?_, ?_⟩
    · calc (z₁ / ω₀) ^ 2 + (z₂ / ω₀) * (z₃ / ω₀)
          = (z₁ ^ 2 + z₂ * z₃) / ω₀ ^ 2 := by ring
        _ = ω₀ ^ 2 / ω₀ ^ 2 := by rw [hω₀]
        _ = 1 := div_self (pow_ne_zero 2 hω₀_zero)
    · rw [categoryTwoLogMatrix_def, ← hm_coeff, hZ_mat, mat2_smul]
      simp only [smul_eq_mul, mul_div_cancel₀ _ hω₀_zero, mul_neg]

end CategoryTwo

section CategoryThree

/-- Category iii-a unique quadratic shadow Hamiltonian for `det R = 1`, `trace R = 2`, and
`R ≠ 1`. -/
noncomputable def categoryThreePlusHamiltonian (R : Matrix (Fin 2) (Fin 2) ℂ) (τ q p : ℂ) : ℂ :=
  (R 0 1 * p ^ 2 - R 1 0 * q ^ 2 + 2 * (R 0 0 - 1) * p * q) / (2 * τ)

/-- Definitional unfolding of `categoryThreePlusHamiltonian`. -/
theorem categoryThreePlusHamiltonian_def (R : Matrix (Fin 2) (Fin 2) ℂ) (τ q p : ℂ) :
    categoryThreePlusHamiltonian R τ q p =
      (R 0 1 * p ^ 2 - R 1 0 * q ^ 2 + 2 * (R 0 0 - 1) * p * q) / (2 * τ) := by rfl

/-- Evaluation lemma for `categoryThreePlusHamiltonian`. -/
@[simp] theorem categoryThreePlusHamiltonian_apply (R : Matrix (Fin 2) (Fin 2) ℂ)
    (τ q p : ℂ) :
    categoryThreePlusHamiltonian R τ q p =
      (R 0 1 * p ^ 2 - R 1 0 * q ^ 2 + 2 * (R 0 0 - 1) * p * q) / (2 * τ) := by rfl

/-- `generalShadowHamiltonian` evaluated on `R - 1` coincides with
`categoryThreePlusHamiltonian R`. -/
theorem generalShadowHamiltonian_sub_one (R : Matrix (Fin 2) (Fin 2) ℂ) (τ q p : ℂ) :
    generalShadowHamiltonian (R - 1) τ q p = categoryThreePlusHamiltonian R τ q p := by
  rw [generalShadowHamiltonian_def, categoryThreePlusHamiltonian_def]
  simp only [Matrix.sub_apply, Matrix.one_apply, zero_ne_one, one_ne_zero, ↓reduceIte, sub_zero]

/-- Category iii-a matrix logarithm existence: when `R.det = 1` and `Matrix.trace R = 2`,
`R - 1` is traceless and satisfies `NormedSpace.exp (R - 1) = R`. -/
theorem exp_sub_one_eq_of_trace_eq_two {R : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : R.det = 1) (htr : Matrix.trace R = 2) :
    Matrix.trace (R - 1) = 0 ∧ NormedSpace.exp (R - 1) = R := by
  have htr' : Matrix.trace (R - 1) = 0 := by
    simp [Matrix.trace_sub, htr]
  refine ⟨htr', ?_⟩
  have htr2 : R 0 0 + R 1 1 = 2 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
  have hZ : R - 1 = mat2 (R 0 0 - 1) (R 0 1) (R 1 0) (-(R 0 0 - 1)) := by
    have h11 : R 1 1 - 1 = -(R 0 0 - 1) := by linear_combination htr2
    conv_lhs => rw [← mat2_eta R, ← mat2_one, mat2_sub]
    rw [h11]
    simp only [sub_zero]
  have hdet' : R 0 0 * R 1 1 - R 0 1 * R 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
  have hnilp : (R 0 0 - 1) ^ 2 + R 0 1 * R 1 0 = 0 := by
    have hr4 : R 1 1 = 2 - R 0 0 := eq_sub_of_add_eq' htr2
    rw [hr4] at hdet'
    linear_combination -hdet'
  rw [hZ, exp_traceless_eq_one_add hnilp, ← hZ, add_sub_cancel]

/-- Category iii-a uniqueness theorem: when `Matrix.trace R = 2` and `R ≠ 1`, `R - 1` is the
unique traceless `2 × 2` complex matrix logarithm satisfying `NormedSpace.exp Z = R`. -/
theorem unique_traceless_log_of_trace_eq_two {R Z : Matrix (Fin 2) (Fin 2) ℂ}
    (htr : Matrix.trace R = 2) (hne : R ≠ 1)
    (htrZ : Matrix.trace Z = 0) (hexp : NormedSpace.exp Z = R) :
    Z = R - 1 := by
  have htrZ' : Z 1 1 = -Z 0 0 := by
    have h0 : Z 0 0 + Z 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htrZ
    exact eq_neg_of_add_eq_zero_right h0
  have hZ_mat : Z = mat2 (Z 0 0) (Z 0 1) (Z 1 0) (-(Z 0 0)) := by
    conv_lhs => rw [← mat2_eta Z]
    rw [htrZ']
  obtain ⟨ω, hω⟩ := exists_complex_sq_eq (Z 0 0 ^ 2 + Z 0 1 * Z 1 0)
  by_cases hω0 : ω = 0
  · have h0 : Z 0 0 ^ 2 + Z 0 1 * Z 1 0 = 0 := by rw [← hω, hω0, sq, zero_mul]
    have hR : R = 1 + Z := by
      rw [← hexp, hZ_mat, exp_traceless_eq_one_add h0, ← hZ_mat]
    rw [hR, add_sub_cancel_left]
  · exfalso
    have hR_eq := hexp.symm
    rw [hZ_mat, exp_traceless_eq_cosh_sinh hω0 hω.symm, ← hZ_mat] at hR_eq
    have htr_eq : Matrix.trace R = 2 * Complex.cosh ω := by
      rw [hR_eq]
      simp [Matrix.trace_add, Matrix.trace_smul, htrZ]
      ring
    rw [htr] at htr_eq
    have hcosh1 : Complex.cosh ω = 1 := by linear_combination -(1 / 2 : ℂ) * htr_eq
    have hexp_ω : Complex.exp ω = 1 := by
      rw [Complex.cosh] at hcosh1
      have hquad : (Complex.exp ω - 1) ^ 2 = 0 := by
        have hmul : (Complex.exp ω + Complex.exp (-ω)) * Complex.exp ω = 2 * Complex.exp ω := by
          linear_combination 2 * Complex.exp ω * hcosh1
        rw [Complex.exp_neg, add_mul, inv_mul_cancel₀ (Complex.exp_ne_zero ω)] at hmul
        linear_combination hmul
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hquad)
    have hexp_neg_ω : Complex.exp (-ω) = 1 := by
      rw [Complex.exp_neg, hexp_ω, inv_one]
    have hsinh0 : Complex.sinh ω = 0 := by
      rw [Complex.sinh, hexp_ω, hexp_neg_ω]
      ring
    rw [hcosh1, hsinh0] at hR_eq
    simp only [one_smul, zero_div, zero_smul, add_zero] at hR_eq
    exact hne hR_eq

/-- Category iii-a unique existence: when `R.det = 1`, `Matrix.trace R = 2`, and `R ≠ 1`, there
exists a unique traceless `2 × 2` complex matrix `Z` satisfying `NormedSpace.exp Z = R`, witnessed
by `R - 1`. -/
theorem existsUnique_traceless_log_of_trace_eq_two {R : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : R.det = 1) (htr : Matrix.trace R = 2) (hne : R ≠ 1) :
    ∃! Z : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace Z = 0 ∧ NormedSpace.exp Z = R :=
  ⟨R - 1, exp_sub_one_eq_of_trace_eq_two hdet htr, fun _ ⟨htrZ, hexp⟩ ↦
    unique_traceless_log_of_trace_eq_two htr hne htrZ hexp⟩

/-- Category iii-a uniqueness of the shadow Hamiltonian up to an additive constant: if
`Matrix.trace R = 2`, `R ≠ 1`, `NormedSpace.exp Z = R`, `τ ≠ 0`, and any differentiable function
`H : ℂ → ℂ → ℂ` satisfies Hamilton's canonical equations for `(1 / τ) • Z`, then
`Matrix.trace Z = 0`, `Z = R - 1`, and `H q p = H 0 0 + categoryThreePlusHamiltonian R τ q p`
for all `q, p : ℂ`. -/
theorem categoryThreePlus_hamiltonian_unique_up_to_const
    {R Z : Matrix (Fin 2) (Fin 2) ℂ} (htr : Matrix.trace R = 2) (hne : R ≠ 1)
    (hexp : NormedSpace.exp Z = R) {τ : ℂ} (hτ : τ ≠ 0) (H : ℂ → ℂ → ℂ)
    (hH : ∀ q p : ℂ,
      HasDerivAt (H q) ((Z 0 0 * q + Z 0 1 * p) / τ) p ∧
      HasDerivAt (fun x ↦ H x p) (-((Z 1 0 * q + Z 1 1 * p) / τ)) q) :
    Matrix.trace Z = 0 ∧
    Z = R - 1 ∧
    ∀ q p : ℂ, H q p = H 0 0 + categoryThreePlusHamiltonian R τ q p := by
  obtain ⟨htrZ, hgen⟩ := trace_eq_zero_and_eq_add_const_of_canonical_equations Z hτ H hH
  have hZ : Z = R - 1 := unique_traceless_log_of_trace_eq_two htr hne htrZ hexp
  refine ⟨htrZ, hZ, fun q p ↦ ?_⟩
  rw [hgen q p, hZ, generalShadowHamiltonian_sub_one]

/-- Real-valuedness in Category iii-a: for any real `2 × 2` matrix `R` and real `τ, q, p`,
the matrix logarithm `R.map Complex.ofReal - 1` has zero imaginary part entrywise and
`categoryThreePlusHamiltonian (R.map Complex.ofReal) τ q p` agrees with the real shadow
Hamiltonian `realShadowHamiltonian (R - 1) τ q p`. -/
theorem categoryThreePlusHamiltonian_map_ofReal (R : Matrix (Fin 2) (Fin 2) ℝ) (τ q p : ℝ) :
    (∀ i j : Fin 2, ((R.map Complex.ofReal - 1) i j).im = 0) ∧
    R.map Complex.ofReal - 1 = (R - 1).map Complex.ofReal ∧
    categoryThreePlusHamiltonian (R.map Complex.ofReal) τ q p =
      (realShadowHamiltonian (R - 1) τ q p : ℂ) ∧
    (categoryThreePlusHamiltonian (R.map Complex.ofReal) τ q p).im = 0 := by
  have hsub : R.map Complex.ofReal - 1 = (R - 1).map Complex.ofReal := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hham : categoryThreePlusHamiltonian (R.map Complex.ofReal) τ q p =
      (realShadowHamiltonian (R - 1) τ q p : ℂ) := by
    rw [← generalShadowHamiltonian_sub_one, hsub, generalShadowHamiltonian_map_ofReal]
  refine ⟨fun i j ↦ ?_, hsub, hham, ?_⟩
  · rw [hsub, Matrix.map_apply, Complex.ofReal_im]
  · rw [hham, Complex.ofReal_im]

/-- Real canonical flow in Category iii-a: for any real symplectic `2 × 2` matrix `R` with
`R.det = 1`, `Matrix.trace R = 2`, and `τ ≠ 0`, `realShadowHamiltonian (R - 1) τ` satisfies
Hamilton's real canonical equations along the continuous trajectory of `(R - 1).map Complex.ofReal`
and coincides with `discreteStep` and `discreteZStep` at all integer multiples `n * τ`. -/
theorem categoryThreePlus_real_flow {R : Matrix (Fin 2) (Fin 2) ℝ} (hdet : R.det = 1)
    (htr : Matrix.trace R = 2) {τ : ℝ} (hτ : τ ≠ 0) (q₀ p₀ : ℝ) :
    Matrix.trace (R - 1) = 0 ∧
    NormedSpace.exp ((R - 1).map Complex.ofReal) = R.map Complex.ofReal ∧
    SatisfiesRealCanonicalEquations (realShadowHamiltonian (R - 1) τ)
      (fun t ↦ (expTrajectory ((R - 1).map Complex.ofReal) τ t q₀ p₀).1.re)
      (fun t ↦ (expTrajectory ((R - 1).map Complex.ofReal) τ t q₀ p₀).2.re) ∧
    (∀ n : ℕ,
      ((expTrajectory ((R - 1).map Complex.ofReal) τ (n * τ) q₀ p₀).1.re,
       (expTrajectory ((R - 1).map Complex.ofReal) τ (n * τ) q₀ p₀).2.re) =
        discreteStep R n q₀ p₀) ∧
    (∀ n : ℤ,
      ((expTrajectory ((R - 1).map Complex.ofReal) τ (n * τ) q₀ p₀).1.re,
       (expTrajectory ((R - 1).map Complex.ofReal) τ (n * τ) q₀ p₀).2.re) =
        discreteZStep R n q₀ p₀) := by
  have htr_sub : Matrix.trace (R - 1) = 0 := by
    simp [Matrix.trace_sub, htr]
  have hdetC : (R.map Complex.ofReal).det = 1 := by
    change (Complex.ofRealHom.mapMatrix R).det = 1
    rw [← Complex.ofRealHom.map_det R, hdet, map_one]
  have htrC : Matrix.trace (R.map Complex.ofReal) = 2 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using congr_arg Complex.ofReal htr
  have hexpC : NormedSpace.exp ((R - 1).map Complex.ofReal) = R.map Complex.ofReal := by
    rw [← (categoryThreePlusHamiltonian_map_ofReal R τ q₀ p₀).2.1]
    exact (exp_sub_one_eq_of_trace_eq_two hdetC htrC).2
  refine ⟨htr_sub, hexpC, satisfiesRealCanonicalEquations_realShadowHamiltonian htr_sub hτ q₀ p₀,
    fun n ↦ ?_, fun n ↦ ?_⟩
  · have hcoin := expTrajectory_nat_mul_ofReal hexpC hτ n q₀ p₀
    rw [hcoin]
    rfl
  · have hcoin := expTrajectory_int_mul_ofReal hexpC hτ n q₀ p₀
    rw [hcoin]
    rfl

/-- Category iii-b non-existence theorem: when `Matrix.trace R = -2` and `R ≠ -1`, there does not
exist any traceless `2 × 2` complex matrix `Z` satisfying `NormedSpace.exp Z = R`. -/
theorem not_exists_traceless_log_of_trace_eq_neg_two {R : Matrix (Fin 2) (Fin 2) ℂ}
    (htr : Matrix.trace R = -2) (hne : R ≠ -1) :
    ¬ ∃ Z : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace Z = 0 ∧ NormedSpace.exp Z = R := by
  rintro ⟨Z, htrZ, hexp⟩
  have htrZ' : Z 1 1 = -Z 0 0 := by
    have h0 : Z 0 0 + Z 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htrZ
    exact eq_neg_of_add_eq_zero_right h0
  have hZ_mat : Z = mat2 (Z 0 0) (Z 0 1) (Z 1 0) (-(Z 0 0)) := by
    conv_lhs => rw [← mat2_eta Z]
    rw [htrZ']
  obtain ⟨ω, hω⟩ := exists_complex_sq_eq (Z 0 0 ^ 2 + Z 0 1 * Z 1 0)
  by_cases hω0 : ω = 0
  · have h0 : Z 0 0 ^ 2 + Z 0 1 * Z 1 0 = 0 := by rw [← hω, hω0, sq, zero_mul]
    have hR : R = 1 + Z := by
      rw [← hexp, hZ_mat, exp_traceless_eq_one_add h0, ← hZ_mat]
    have htr_contra : Matrix.trace R = 2 := by
      rw [hR]
      simp [Matrix.trace_add, htrZ]
    rw [htr] at htr_contra
    norm_num at htr_contra
  · have hR_eq := hexp.symm
    rw [hZ_mat, exp_traceless_eq_cosh_sinh hω0 hω.symm, ← hZ_mat] at hR_eq
    have htr_eq : Matrix.trace R = 2 * Complex.cosh ω := by
      rw [hR_eq]
      simp [Matrix.trace_add, Matrix.trace_smul, htrZ]
      ring
    rw [htr] at htr_eq
    have hcosh_neg1 : Complex.cosh ω = -1 := by linear_combination -(1 / 2 : ℂ) * htr_eq
    have hexp_ω : Complex.exp ω = -1 := by
      rw [Complex.cosh] at hcosh_neg1
      have hquad : (Complex.exp ω + 1) ^ 2 = 0 := by
        have hmul : (Complex.exp ω + Complex.exp (-ω)) * Complex.exp ω = -2 * Complex.exp ω := by
          linear_combination 2 * Complex.exp ω * hcosh_neg1
        rw [Complex.exp_neg, add_mul, inv_mul_cancel₀ (Complex.exp_ne_zero ω)] at hmul
        linear_combination hmul
      exact add_eq_zero_iff_eq_neg.mp (sq_eq_zero_iff.mp hquad)
    have hexp_neg_ω : Complex.exp (-ω) = -1 := by
      rw [Complex.exp_neg, hexp_ω, inv_neg, inv_one]
    have hsinh0 : Complex.sinh ω = 0 := by
      rw [Complex.sinh, hexp_ω, hexp_neg_ω]
      ring
    rw [hcosh_neg1, hsinh0] at hR_eq
    simp only [neg_smul, one_smul, zero_div, zero_smul, add_zero] at hR_eq
    exact hne hR_eq

/-- Category iii-b non-existence of shadow Hamiltonians: when `Matrix.trace R = -2`,
`R ≠ -1`, and `τ ≠ 0`, no matrix logarithm `Z` with `NormedSpace.exp Z = R` admits a
differentiable Hamiltonian `H : ℂ → ℂ → ℂ` generating the linear flow `(1 / τ) • Z`. -/
theorem not_exists_hamiltonian_of_trace_eq_neg_two
    {R : Matrix (Fin 2) (Fin 2) ℂ} (htr : Matrix.trace R = -2) (hne : R ≠ -1)
    {τ : ℂ} (hτ : τ ≠ 0) :
    ¬ ∃ (Z : Matrix (Fin 2) (Fin 2) ℂ) (H : ℂ → ℂ → ℂ),
      NormedSpace.exp Z = R ∧
      ∀ q p : ℂ,
        HasDerivAt (H q) ((Z 0 0 * q + Z 0 1 * p) / τ) p ∧
        HasDerivAt (fun x ↦ H x p) (-((Z 1 0 * q + Z 1 1 * p) / τ)) q := by
  rintro ⟨Z, H, hexp, hH⟩
  have htrZ := (trace_eq_zero_and_eq_add_const_of_canonical_equations Z hτ H hH).1
  exact not_exists_traceless_log_of_trace_eq_neg_two htr hne ⟨Z, htrZ, hexp⟩

end CategoryThree

section Trichotomy

/-- Complete four-regime classification for `2 × 2` complex symplectic matrices `R`
(`R.det = 1`): `R` lies in Category i (distinct eigenvalues and infinitely many integer branches),
Category ii (`R = ±1` with arbitrary `C₁ ^ 2 + C₂ * C₃ = 1`), Category iii-a (`trace R = 2`,
`R ≠ 1`, Jordan block `+1`, unique traceless logarithm `R - 1`), or Category iii-b
(`trace R = -2`, `R ≠ -1`, Jordan block `-1`, no traceless logarithm). -/
theorem symplectic_shadow_hamiltonian_trichotomy {R : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : R.det = 1) :
    ((R 0 0 + R 1 1) ^ 2 ≠ 4 ∧
      ∃ y : ℂ, y ≠ 0 ∧ y ≠ y⁻¹ ∧ y + y⁻¹ = R 0 0 + R 1 1 ∧
        (y • 1 - R).det = 0 ∧ (y⁻¹ • 1 - R).det = 0 ∧
        (∀ m : ℤ,
          Matrix.trace (categoryOneLogMatrix R y m) = 0 ∧
          NormedSpace.exp (categoryOneLogMatrix R y m) = R) ∧
        (∀ Z : Matrix (Fin 2) (Fin 2) ℂ,
          Matrix.trace Z = 0 → NormedSpace.exp Z = R →
            ∃ m : ℤ, Z = categoryOneLogMatrix R y m)) ∨
    ((R = 1 ∨ R = -1) ∧
      ∃ plus : Bool, R = (if plus then 1 else -1) ∧
        (∀ (m : ℤ) (C₁ C₂ C₃ : ℂ), C₁ ^ 2 + C₂ * C₃ = 1 →
          Matrix.trace (categoryTwoLogMatrix plus C₁ C₂ C₃ m) = 0 ∧
          NormedSpace.exp (categoryTwoLogMatrix plus C₁ C₂ C₃ m) = R) ∧
        (∀ Z : Matrix (Fin 2) (Fin 2) ℂ,
          Matrix.trace Z = 0 → NormedSpace.exp Z = R →
            ∃ m : ℤ, ∃ C₁ C₂ C₃ : ℂ, C₁ ^ 2 + C₂ * C₃ = 1 ∧
              Z = categoryTwoLogMatrix plus C₁ C₂ C₃ m)) ∨
    (Matrix.trace R = 2 ∧ R ≠ 1 ∧
      (∃ P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
        (P : Matrix (Fin 2) (Fin 2) ℂ) * mat2 1 1 0 1 *
          (P⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = R) ∧
      (∃! Z : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace Z = 0 ∧ NormedSpace.exp Z = R) ∧
      Matrix.trace (R - 1) = 0 ∧ NormedSpace.exp (R - 1) = R) ∨
    (Matrix.trace R = -2 ∧ R ≠ -1 ∧
      (∃ P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
        (P : Matrix (Fin 2) (Fin 2) ℂ) * mat2 (-1) 1 0 (-1) *
          (P⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = R) ∧
      ¬ ∃ Z : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace Z = 0 ∧ NormedSpace.exp Z = R) := by
  by_cases hne4 : (R 0 0 + R 1 1) ^ 2 ≠ 4
  · left
    obtain ⟨y, hy0, hy_sum, hdet_y, hdet_inv, hdistinct⟩ := exists_eigenvalue_of_det_eq_one hdet
    refine ⟨hne4, y, hy0, hdistinct hne4, hy_sum, hdet_y, hdet_inv, fun m ↦ ?_,
      fun Z htrZ hexp ↦ exists_int_eq_categoryOneLogMatrix_of_exp_eq hne4 hy0 hy_sum htrZ hexp⟩
    exact ⟨trace_categoryOneLogMatrix R y m, exp_categoryOneLogMatrix hdet hne4 hy0 hy_sum m⟩
  · push Not at hne4
    have htr_sq : Matrix.trace R ^ 2 = 4 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using hne4
    have hfac : (Matrix.trace R - 2) * (Matrix.trace R + 2) = 0 := by linear_combination htr_sq
    rcases mul_eq_zero.mp hfac with h2 | hm2
    · have htr2 : Matrix.trace R = 2 := sub_eq_zero.mp h2
      by_cases h1 : R = 1
      · right; left
        refine ⟨Or.inl h1, true, by simpa using h1, fun m C₁ C₂ C₃ hC ↦ ?_,
          fun Z htrZ hexp ↦ ?_⟩
        · refine ⟨trace_categoryTwoLogMatrix true C₁ C₂ C₃ m, ?_⟩
          rw [exp_categoryTwoLogMatrix true hC m, ← h1]
          rfl
        · exact exists_categoryTwoLogMatrix_of_exp_eq_pm_one htrZ (by simpa [h1] using hexp)
      · right; right; left
        exact ⟨htr2, h1, exists_jordan_conj_of_trace_eq_two hdet htr2 h1,
          existsUnique_traceless_log_of_trace_eq_two hdet htr2 h1,
          exp_sub_one_eq_of_trace_eq_two hdet htr2⟩
    · have htrm2 : Matrix.trace R = -2 := eq_neg_of_add_eq_zero_left hm2
      by_cases hm1 : R = -1
      · right; left
        refine ⟨Or.inr hm1, false, by simpa using hm1, fun m C₁ C₂ C₃ hC ↦ ?_,
          fun Z htrZ hexp ↦ ?_⟩
        · refine ⟨trace_categoryTwoLogMatrix false C₁ C₂ C₃ m, ?_⟩
          rw [exp_categoryTwoLogMatrix false hC m, ← hm1]
          rfl
        · exact exists_categoryTwoLogMatrix_of_exp_eq_pm_one htrZ (by simpa [hm1] using hexp)
      · right; right; right
        exact ⟨htrm2, hm1, exists_jordan_conj_of_trace_eq_neg_two hdet htrm2 hm1,
          not_exists_traceless_log_of_trace_eq_neg_two htrm2 hm1⟩

/-- Mutual exclusivity of the four regimes in `symplectic_shadow_hamiltonian_trichotomy`. -/
theorem symplectic_shadow_hamiltonian_trichotomy_disjoint (R : Matrix (Fin 2) (Fin 2) ℂ) :
    ¬ ((R 0 0 + R 1 1) ^ 2 ≠ 4 ∧ (R = 1 ∨ R = -1)) ∧
    ¬ ((R 0 0 + R 1 1) ^ 2 ≠ 4 ∧ Matrix.trace R = 2 ∧ R ≠ 1) ∧
    ¬ ((R 0 0 + R 1 1) ^ 2 ≠ 4 ∧ Matrix.trace R = -2 ∧ R ≠ -1) ∧
    ¬ ((R = 1 ∨ R = -1) ∧ Matrix.trace R = 2 ∧ R ≠ 1) ∧
    ¬ ((R = 1 ∨ R = -1) ∧ Matrix.trace R = -2 ∧ R ≠ -1) ∧
    ¬ ((Matrix.trace R = 2 ∧ R ≠ 1) ∧ (Matrix.trace R = -2 ∧ R ≠ -1)) := by
  have htr_def : Matrix.trace R = R 0 0 + R 1 1 := by simp [Matrix.trace, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hne, rfl | rfl⟩ <;> apply hne <;> norm_num
  · rintro ⟨hne, htr2, _⟩
    apply hne
    rw [← htr_def, htr2]
    norm_num
  · rintro ⟨hne, htrm2, _⟩
    apply hne
    rw [← htr_def, htrm2]
    norm_num
  · rintro ⟨rfl | rfl, htr2, hne1⟩
    · exact hne1 rfl
    · simp at htr2
      norm_num at htr2
  · rintro ⟨rfl | rfl, htrm2, hnem1⟩
    · simp at htrm2
      norm_num at htrm2
    · exact hnem1 rfl
  · rintro ⟨⟨htr2, _⟩, ⟨htrm2, _⟩⟩
    rw [htr2] at htrm2
    norm_num at htrm2

end Trichotomy

end Papers.arxiv_2405_07410
