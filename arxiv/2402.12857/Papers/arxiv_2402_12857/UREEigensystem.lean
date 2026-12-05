module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Kunik, Adrian Kolb, Siegfried
   Müller, Ferdinand Thein, "Radially symmetric solutions of the ultra-relativistic Euler
   equations in several space dimensions", arXiv:2402.12857 (v1),
   https://arxiv.org/abs/2402.12857. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12857.Defs
public import Papers.arxiv_2402_12857.FluxJacobian
public import Papers.arxiv_2402_12857.Eigensystem

/-!
# Ultra-Relativistic Primitive Eigensystem and Strict Hyperbolicity

This module formalizes the primitive-variable specialization of the multi-dimensional normal flux
Jacobian eigensystem, strict subluminal hyperbolicity (`-1 < λ_- < λ_0 < λ_+ < 1`), unconditional
negativity of the normalization determinant `D < 0`, and unconditional biorthogonality and
similarity diagonalization for the ultra-relativistic equation of state in Appendix B of Kunik,
Kolb, Müller, and Thein (`arXiv:2402.12857v1`), under standard Lean axioms.

## Main declarations

* `ureEigenvalueZero`, `ureEigenvalueMinus`, `ureEigenvaluePlus`: repaired primitive-variable
  characteristic eigenvalues `λ_0, λ_-, λ_+`.
* `inner_conservedMomentum_primToConserved`, `eigenvalueZero_primToConserved`,
  `eigenvalueMinus_primToConserved`, `eigenvaluePlus_primToConserved`: primitive-variable
  momentum inner-product identity and agreement of general-EOS eigenvalues on `primToConserved p u`.
* `ureEigenvalue_strict_subluminal`: strict subluminal ordering `-1 < λ_- < λ_0 < λ_+ < 1` for
  all `u ∈ ℝ^d` and unit normals `‖n‖ = 1`.
* `ureAlphaShear`, `ureAlphaShear_eq_sub_norm`, `ureAlphaAcousticPlus`, `ureAlphaAcousticMinus`,
  `ureEigSumS`: repaired primitive-variable eigenvector coefficients and tangential momentum sum
  `S`.
* `ure_shear_denom_pos`, `ure_acoustic_denom_pos`, `ure_charDiscriminant_nonneg`,
  `alphaAcousticPlus_primToConserved`, `alphaAcousticMinus_primToConserved`,
  `alphaShear_primToConserved`, `eigSumS_primToConserved`, `eigDetD_primToConserved`,
  `ure_eigDetD_neg`: strict positivity of denominators, nonnegativity of the characteristic
  discriminant, primitive-variable specializations, and unconditional `D < 0`.
* `ure_leftEigMatrix_mul_rightEigMatrix`, `ure_rightEigMatrix_mul_leftEigMatrix`,
  `ure_leftEigMatrix_mul_ureFluxJacobian_mul_rightEigMatrix`,
  `ure_rightEigMatrix_mul_eigDiagMatrix_mul_leftEigMatrix`: unconditional biorthogonality and
  similarity diagonalization of `ureFluxJacobian`.

## Source correspondence

* `appendix.tex` `\eqref{eq:lambda-spec-pm}` (lines 956–967): `ureEigenvalueZero`,
  `ureEigenvalueMinus`, `ureEigenvaluePlus`, `eigenvalueZero_primToConserved`,
  `eigenvalueMinus_primToConserved`, `eigenvaluePlus_primToConserved`,
  `ureEigenvalue_strict_subluminal`.
* `appendix.tex` lines 969–1029: `ureAlphaShear`, `ureAlphaShear_eq_sub_norm`,
  `ureAlphaAcousticPlus`, `ureAlphaAcousticMinus`, `ureEigSumS`, `ure_shear_denom_pos`,
  `ure_acoustic_denom_pos`, `alphaAcousticPlus_primToConserved`,
  `alphaAcousticMinus_primToConserved`, `alphaShear_primToConserved`, `eigSumS_primToConserved`,
  `eigDetD_primToConserved`, `ure_eigDetD_neg`, `ure_leftEigMatrix_mul_rightEigMatrix`,
  `ure_rightEigMatrix_mul_leftEigMatrix`,
  `ure_leftEigMatrix_mul_ureFluxJacobian_mul_rightEigMatrix`,
  `ure_rightEigMatrix_mul_eigDiagMatrix_mul_leftEigMatrix`.

## Formalization notes

Two statement-level typographical discrepancies appear in the primitive-variable eigensystem
formulas of Appendix B of `arXiv:2402.12857v1` (refuted by genuine-carrier counterexamples in
`AppendixBDiscrepancies`):

1. **`appendix.tex` line 962 (`\eqref{eq:lambda-spec-pm}`, `2 u_n²` vs. `2 u_n √(1 + |u|²)`)**:
   Prints `2 u_n²` in the numerator of `λ_±` instead of `2 u_n √(1 + |u|²)`; formalized in
   repaired form in `ureEigenvalueMinus` and `ureEigenvaluePlus`.
2. **`appendix.tex` line 1017 (primitive `α_i` denominator)**: Prints
   `1 + |u|² + ∑_{i=2}^2 u_{t_i}²` instead of `1 + 2 ∑_{k=2}^d u_{t_k}² = 1 + 2 (|u|² - u_n²)`;
   formalized in repaired form in `ureAlphaShear`.
-/

public section

namespace Papers.arxiv_2402_12857

private lemma inner_sq_le_norm_sq {d : ℕ} {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    (u : EuclideanSpace ℝ (Fin d)) : inner ℝ n u ^ 2 ≤ ‖u‖ ^ 2 := by
  have hcs := abs_real_inner_le_norm n u; rw [hn, one_mul] at hcs
  rw [← sq_abs (inner ℝ n u)]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2

private lemma sum_erase_zero_inner_sq {d : ℕ} [NeZero d] {n : EuclideanSpace ℝ (Fin d)}
    {T : Matrix (Fin d) (Fin d) ℝ} (hT : IsAdaptedOrthonormalFrame n T)
    (u : EuclideanSpace ℝ (Fin d)) :
    (∑ k ∈ Finset.univ.erase (0 : Fin d), inner ℝ (frameVec T k) u ^ 2) =
      ‖u‖ ^ 2 - inner ℝ n u ^ 2 := by
  have hp := hT.parseval u u
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d)), hT.frameVec_zero,
    real_inner_self_eq_norm_sq] at hp
  simp only [← sq] at hp; linarith

/-! ### 1. Primitive eigenvalues and strict subluminal hyperbolicity -/

section UREEigDefs
variable {d : ℕ} (n u : EuclideanSpace ℝ (Fin d))

/-- Primitive contact/shear eigenvalue `λ_0 = u_n / √(1 + ‖u‖²)` for the ultra-relativistic EOS. -/
noncomputable def ureEigenvalueZero : ℝ := inner ℝ n u / Real.sqrt (1 + ‖u‖ ^ 2)
lemma ureEigenvalueZero_def :
    ureEigenvalueZero (d := d) = fun n' u' ↦ inner ℝ n' u' / Real.sqrt (1 + ‖u'‖ ^ 2) := by rfl
@[simp] lemma ureEigenvalueZero_apply :
    ureEigenvalueZero n u = inner ℝ n u / Real.sqrt (1 + ‖u‖ ^ 2) := by rfl

/-- Repaired primitive slow acoustic eigenvalue `λ_-`. -/
noncomputable def ureEigenvalueMinus : ℝ :=
  (2 * inner ℝ n u * Real.sqrt (1 + ‖u‖ ^ 2) -
    Real.sqrt (2 * (‖u‖ ^ 2 - inner ℝ n u ^ 2) + 3)) / (3 + 2 * ‖u‖ ^ 2)
lemma ureEigenvalueMinus_def : ureEigenvalueMinus (d := d) = fun n' u' ↦
    (2 * inner ℝ n' u' * Real.sqrt (1 + ‖u'‖ ^ 2) -
      Real.sqrt (2 * (‖u'‖ ^ 2 - inner ℝ n' u' ^ 2) + 3)) / (3 + 2 * ‖u'‖ ^ 2) := by rfl
@[simp] lemma ureEigenvalueMinus_apply : ureEigenvalueMinus n u =
    (2 * inner ℝ n u * Real.sqrt (1 + ‖u‖ ^ 2) -
      Real.sqrt (2 * (‖u‖ ^ 2 - inner ℝ n u ^ 2) + 3)) / (3 + 2 * ‖u‖ ^ 2) := by rfl

/-- Repaired primitive fast acoustic eigenvalue `λ_+`. -/
noncomputable def ureEigenvaluePlus : ℝ :=
  (2 * inner ℝ n u * Real.sqrt (1 + ‖u‖ ^ 2) +
    Real.sqrt (2 * (‖u‖ ^ 2 - inner ℝ n u ^ 2) + 3)) / (3 + 2 * ‖u‖ ^ 2)
lemma ureEigenvaluePlus_def : ureEigenvaluePlus (d := d) = fun n' u' ↦
    (2 * inner ℝ n' u' * Real.sqrt (1 + ‖u'‖ ^ 2) +
      Real.sqrt (2 * (‖u'‖ ^ 2 - inner ℝ n' u' ^ 2) + 3)) / (3 + 2 * ‖u'‖ ^ 2) := by rfl
@[simp] lemma ureEigenvaluePlus_apply : ureEigenvaluePlus n u =
    (2 * inner ℝ n u * Real.sqrt (1 + ‖u‖ ^ 2) +
      Real.sqrt (2 * (‖u‖ ^ 2 - inner ℝ n u ^ 2) + 3)) / (3 + 2 * ‖u‖ ^ 2) := by rfl

end UREEigDefs

/-- Inner product of `v` with conserved momentum `w̄(p, u) = 4 p √(1 + ‖u‖²) u`. -/
theorem inner_conservedMomentum_primToConserved {d : ℕ} (p : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ v (conservedMomentum (primToConserved p u)) =
      4 * p * Real.sqrt (1 + ‖u‖ ^ 2) * inner ℝ v u := by
  rw [conservedMomentum_primToConserved, inner_smul_right]

private lemma charPolyCoeffP_primToConserved {d : ℕ} {p : ℝ} (hp : 0 < p)
    (n u : EuclideanSpace ℝ (Fin d)) :
    charPolyCoeffP n (urePressureGrad (primToConserved p u)) (primToConserved p u) p =
      -4 * inner ℝ n u * Real.sqrt (1 + ‖u‖ ^ 2) / (3 + 2 * ‖u‖ ^ 2) := by
  have hs : 0 < Real.sqrt (1 + ‖u‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (1 + ‖u‖ ^ 2) ^ 2 = 1 + ‖u‖ ^ 2 := Real.sq_sqrt (by positivity)
  rw [charPolyCoeffP_apply, conservedEnergy_primToConserved,
    show p * (3 + 4 * ‖u‖ ^ 2) + p = 4 * p * (1 + ‖u‖ ^ 2) by ring,
    inner_conservedMomentum_primToConserved, urePressureGrad_primToConserved hp,
    conservedMomentum_primToConserved, inner_smul_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  field_simp [hp.ne', (show 1 + ‖u‖ ^ 2 ≠ 0 by positivity),
    (show 3 + 2 * ‖u‖ ^ 2 ≠ 0 by positivity), hs.ne']
  simp only [hsq]; ring

private lemma charPolyCoeffQ_primToConserved {d : ℕ} {p : ℝ} (hp : 0 < p)
    (n u : EuclideanSpace ℝ (Fin d)) :
    charPolyCoeffQ n (urePressureGrad (primToConserved p u))
        (urePressureEnergyDeriv (primToConserved p u)) (primToConserved p u) p =
      (2 * inner ℝ n u ^ 2 - 1) / (3 + 2 * ‖u‖ ^ 2) := by
  have hsq : Real.sqrt (1 + ‖u‖ ^ 2) ^ 2 = 1 + ‖u‖ ^ 2 := Real.sq_sqrt (by positivity)
  rw [charPolyCoeffQ_apply, conservedEnergy_primToConserved,
    show p * (3 + 4 * ‖u‖ ^ 2) + p = 4 * p * (1 + ‖u‖ ^ 2) by ring,
    urePressureEnergyDeriv_primToConserved hp, urePressureGrad_primToConserved hp,
    inner_conservedMomentum_primToConserved, conservedMomentum_primToConserved,
    inner_smul_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq]
  field_simp [hp.ne', (show 1 + ‖u‖ ^ 2 ≠ 0 by positivity),
    (show 3 + 2 * ‖u‖ ^ 2 ≠ 0 by positivity)]
  simp only [hsq]; ring

private lemma ure_charDiscriminant_primToConserved {d : ℕ} {p : ℝ} (hp : 0 < p)
    (n u : EuclideanSpace ℝ (Fin d)) :
    (charPolyCoeffP n (urePressureGrad (primToConserved p u)) (primToConserved p u) p / 2) ^ 2 -
        charPolyCoeffQ n (urePressureGrad (primToConserved p u))
          (urePressureEnergyDeriv (primToConserved p u)) (primToConserved p u) p =
      (2 * (‖u‖ ^ 2 - inner ℝ n u ^ 2) + 3) / (3 + 2 * ‖u‖ ^ 2) ^ 2 := by
  have hsq : Real.sqrt (1 + ‖u‖ ^ 2) ^ 2 = 1 + ‖u‖ ^ 2 := Real.sq_sqrt (by positivity)
  rw [charPolyCoeffP_primToConserved hp, charPolyCoeffQ_primToConserved hp]
  field_simp [(show 3 + 2 * ‖u‖ ^ 2 ≠ 0 by positivity)]; simp only [hsq]; ring

/-- Specialization of `eigenvalueZero` on `w = primToConserved p u` (`p > 0`). -/
theorem eigenvalueZero_primToConserved {d : ℕ} {p : ℝ} (hp : 0 < p)
    (n u : EuclideanSpace ℝ (Fin d)) : eigenvalueZero n (primToConserved p u)
      (conservedPressure (primToConserved p u)) = ureEigenvalueZero n u := by
  have hs : 0 < Real.sqrt (1 + ‖u‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (1 + ‖u‖ ^ 2) ^ 2 = 1 + ‖u‖ ^ 2 := Real.sq_sqrt (by positivity)
  rw [conservedPressure_primToConserved hp, eigenvalueZero_apply, ureEigenvalueZero_apply,
    conservedEnergy_primToConserved, inner_conservedMomentum_primToConserved,
    show p * (3 + 4 * ‖u‖ ^ 2) + p = 4 * p * (1 + ‖u‖ ^ 2) by ring]
  field_simp [hp.ne', (show 1 + ‖u‖ ^ 2 ≠ 0 by positivity), hs.ne']
  linear_combination inner ℝ n u * hsq

/-- Specialization of `eigenvalueMinus` on `w = primToConserved p u` (`p > 0`, `‖n‖ = 1`). -/
theorem eigenvalueMinus_primToConserved {d : ℕ} {p : ℝ} (hp : 0 < p)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (u : EuclideanSpace ℝ (Fin d)) :
    eigenvalueMinus n (urePressureGrad (primToConserved p u))
        (urePressureEnergyDeriv (primToConserved p u)) (primToConserved p u)
        (conservedPressure (primToConserved p u)) = ureEigenvalueMinus n u := by
  have hut : 0 ≤ ‖u‖ ^ 2 - inner ℝ n u ^ 2 := sub_nonneg.mpr (inner_sq_le_norm_sq hn u)
  rw [conservedPressure_primToConserved hp, eigenvalueMinus_apply, ureEigenvalueMinus_apply,
    ure_charDiscriminant_primToConserved hp, charPolyCoeffP_primToConserved hp,
    Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]; ring

/-- Specialization of `eigenvaluePlus` on `w = primToConserved p u` (`p > 0`, `‖n‖ = 1`). -/
theorem eigenvaluePlus_primToConserved {d : ℕ} {p : ℝ} (hp : 0 < p)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (u : EuclideanSpace ℝ (Fin d)) :
    eigenvaluePlus n (urePressureGrad (primToConserved p u))
        (urePressureEnergyDeriv (primToConserved p u)) (primToConserved p u)
        (conservedPressure (primToConserved p u)) = ureEigenvaluePlus n u := by
  have hut : 0 ≤ ‖u‖ ^ 2 - inner ℝ n u ^ 2 := sub_nonneg.mpr (inner_sq_le_norm_sq hn u)
  rw [conservedPressure_primToConserved hp, eigenvaluePlus_apply, ureEigenvaluePlus_apply,
    ure_charDiscriminant_primToConserved hp, charPolyCoeffP_primToConserved hp,
    Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]; ring

/-- Subluminal strict hyperbolicity `-1 < λ_- < λ_0 < λ_+ < 1` for all `u` and `‖n‖ = 1`. -/
theorem ureEigenvalue_strict_subluminal {d : ℕ} {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    (u : EuclideanSpace ℝ (Fin d)) :
    -1 < ureEigenvalueMinus n u ∧ ureEigenvalueMinus n u < ureEigenvalueZero n u ∧
      ureEigenvalueZero n u < ureEigenvaluePlus n u ∧ ureEigenvaluePlus n u < 1 := by
  set U2 := ‖u‖ ^ 2; set un := inner ℝ n u; set ut2 := U2 - un ^ 2
  have hut : 0 ≤ ut2 := sub_nonneg.mpr (inner_sq_le_norm_sq hn u)
  have hU2 : 0 ≤ U2 := sq_nonneg ‖u‖
  set γ := Real.sqrt (1 + U2); set Δ := Real.sqrt (2 * ut2 + 3)
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (by positivity)
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr (by positivity)
  have h3_pos : 0 < 3 + 2 * U2 := by positivity
  have hγ2 : γ ^ 2 = 1 + U2 := Real.sq_sqrt (by positivity)
  have hΔ2 : Δ ^ 2 = 2 * ut2 + 3 := Real.sq_sqrt (by positivity)
  have hut_def : U2 = un ^ 2 + ut2 := by simp [ut2]
  have hun_bounds : -γ < un ∧ un < γ := abs_lt.mp <| by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hγ_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hmid : -(Δ * γ) < un ∧ un < Δ * γ := abs_lt.mp <| by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg hΔ_pos.le hγ_pos.le)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [mul_pow, hΔ2, hγ2, hut_def]; nlinarith)
  have hm_lt_0 : ureEigenvalueMinus n u < ureEigenvalueZero n u := by
    rw [ureEigenvalueMinus_apply, ureEigenvalueZero_apply, div_lt_div_iff₀ h3_pos hγ_pos]
    change (2 * un * γ - Δ) * γ < un * (3 + 2 * U2); nlinarith [hγ2, hmid.1]
  have h0_lt_p : ureEigenvalueZero n u < ureEigenvaluePlus n u := by
    rw [ureEigenvalueZero_apply, ureEigenvaluePlus_apply, div_lt_div_iff₀ hγ_pos h3_pos]
    change un * (3 + 2 * U2) < (2 * un * γ + Δ) * γ; nlinarith [hγ2, hmid.2]
  have hl0_lt_1 : ureEigenvalueZero n u < 1 :=
    (ureEigenvalueZero_apply n u).symm ▸ (div_lt_one hγ_pos).mpr hun_bounds.2
  have hm1_lt_l0 : -1 < ureEigenvalueZero n u :=
    (ureEigenvalueZero_apply n u).symm ▸ (lt_div_iff₀ hγ_pos).mpr (by linarith [hun_bounds.1])
  have hprod_one : (1 - ureEigenvalueMinus n u) * (1 - ureEigenvaluePlus n u) =
      2 * (γ - un) ^ 2 / (3 + 2 * U2) := by
    rw [ureEigenvalueMinus_apply, ureEigenvaluePlus_apply]
    change (1 - (2 * un * γ - Δ) / (3 + 2 * U2)) * (1 - (2 * un * γ + Δ) / (3 + 2 * U2)) = _
    field_simp [h3_pos.ne']; nlinarith [hγ2, hΔ2, hut_def]
  have hprod_neg_one : (1 + ureEigenvalueMinus n u) * (1 + ureEigenvaluePlus n u) =
      2 * (γ + un) ^ 2 / (3 + 2 * U2) := by
    rw [ureEigenvalueMinus_apply, ureEigenvaluePlus_apply]
    change (1 + (2 * un * γ - Δ) / (3 + 2 * U2)) * (1 + (2 * un * γ + Δ) / (3 + 2 * U2)) = _
    field_simp [h3_pos.ne']; nlinarith [hγ2, hΔ2, hut_def]
  have hp_lt_1 : ureEigenvaluePlus n u < 1 := by
    have hγun : 0 < γ - un := by linarith [hun_bounds.2]
    have hpos : 0 < (1 - ureEigenvalueMinus n u) * (1 - ureEigenvaluePlus n u) :=
      hprod_one ▸ by positivity
    linarith [pos_of_mul_pos_right hpos (by linarith : 0 ≤ 1 - ureEigenvalueMinus n u)]
  have hm1_lt_m : -1 < ureEigenvalueMinus n u := by
    have hγun : 0 < γ + un := by linarith [hun_bounds.1]
    have hpos : 0 < (1 + ureEigenvalueMinus n u) * (1 + ureEigenvaluePlus n u) :=
      hprod_neg_one ▸ by positivity
    linarith [pos_of_mul_pos_left hpos (by linarith : 0 ≤ 1 + ureEigenvaluePlus n u)]
  exact ⟨hm1_lt_m, hm_lt_0, h0_lt_p, hp_lt_1⟩

/-! ### 2. Primitive eigenvector coefficients and unconditional diagonalization -/

/-- Repaired primitive shear coefficient `α_i = -2 u_{t_i} √(1+‖u‖²) / (1 + 2 ∑_{k≠0} u_{t_k}²)`. -/
noncomputable def ureAlphaShear {d : ℕ} [NeZero d] (T : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℝ := -2 * inner ℝ (frameVec T i) u *
  Real.sqrt (1 + ‖u‖ ^ 2) /
    (1 + 2 * ∑ k ∈ Finset.univ.erase (0 : Fin d), inner ℝ (frameVec T k) u ^ 2)
lemma ureAlphaShear_def {d : ℕ} [NeZero d] : ureAlphaShear (d := d) = fun T u i ↦
    -2 * inner ℝ (frameVec T i) u * Real.sqrt (1 + ‖u‖ ^ 2) /
      (1 + 2 * ∑ k ∈ Finset.univ.erase (0 : Fin d), inner ℝ (frameVec T k) u ^ 2) := by rfl
@[simp] lemma ureAlphaShear_apply {d : ℕ} [NeZero d] (T : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ureAlphaShear T u i =
      -2 * inner ℝ (frameVec T i) u * Real.sqrt (1 + ‖u‖ ^ 2) /
        (1 + 2 * ∑ k ∈ Finset.univ.erase (0 : Fin d), inner ℝ (frameVec T k) u ^ 2) := by rfl

/-- Frame-free denominator representation of `ureAlphaShear`. -/
theorem ureAlphaShear_eq_sub_norm {d : ℕ} [NeZero d] {n : EuclideanSpace ℝ (Fin d)}
    {T : Matrix (Fin d) (Fin d) ℝ} (hT : IsAdaptedOrthonormalFrame n T)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ureAlphaShear T u i =
      -2 * inner ℝ (frameVec T i) u * Real.sqrt (1 + ‖u‖ ^ 2) /
        (1 + 2 * (‖u‖ ^ 2 - inner ℝ n u ^ 2)) := by
  rw [ureAlphaShear_apply, sum_erase_zero_inner_sq hT u]

/-- Primitive fast acoustic eigenvector coefficient `α_+`. -/
noncomputable def ureAlphaAcousticPlus {d : ℕ} (p : ℝ) (n u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 / (4 * p * (1 + ‖u‖ ^ 2 - inner ℝ n u ^ 2)) *
    (1 - inner ℝ n u / Real.sqrt (1 + ‖u‖ ^ 2) * ureEigenvaluePlus n u)
lemma ureAlphaAcousticPlus_def {d : ℕ} : ureAlphaAcousticPlus (d := d) = fun p n u ↦
    1 / (4 * p * (1 + ‖u‖ ^ 2 - inner ℝ n u ^ 2)) *
      (1 - inner ℝ n u / Real.sqrt (1 + ‖u‖ ^ 2) * ureEigenvaluePlus n u) := by rfl
@[simp] lemma ureAlphaAcousticPlus_apply {d : ℕ} (p : ℝ) (n u : EuclideanSpace ℝ (Fin d)) :
    ureAlphaAcousticPlus p n u = 1 / (4 * p * (1 + ‖u‖ ^ 2 - inner ℝ n u ^ 2)) *
      (1 - inner ℝ n u / Real.sqrt (1 + ‖u‖ ^ 2) * ureEigenvaluePlus n u) := by rfl

/-- Primitive slow acoustic eigenvector coefficient `α_-`. -/
noncomputable def ureAlphaAcousticMinus {d : ℕ} (p : ℝ) (n u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 / (4 * p * (1 + ‖u‖ ^ 2 - inner ℝ n u ^ 2)) *
    (1 - inner ℝ n u / Real.sqrt (1 + ‖u‖ ^ 2) * ureEigenvalueMinus n u)
lemma ureAlphaAcousticMinus_def {d : ℕ} : ureAlphaAcousticMinus (d := d) = fun p n u ↦
    1 / (4 * p * (1 + ‖u‖ ^ 2 - inner ℝ n u ^ 2)) *
      (1 - inner ℝ n u / Real.sqrt (1 + ‖u‖ ^ 2) * ureEigenvalueMinus n u) := by rfl
@[simp] lemma ureAlphaAcousticMinus_apply {d : ℕ} (p : ℝ) (n u : EuclideanSpace ℝ (Fin d)) :
    ureAlphaAcousticMinus p n u = 1 / (4 * p * (1 + ‖u‖ ^ 2 - inner ℝ n u ^ 2)) *
      (1 - inner ℝ n u / Real.sqrt (1 + ‖u‖ ^ 2) * ureEigenvalueMinus n u) := by rfl

/-- Primitive tangential momentum sum `S = ∑_{i ≠ 0} α_i (4 p u_{t_i} √(1 + ‖u‖²))`. -/
noncomputable def ureEigSumS {d : ℕ} [NeZero d] (p : ℝ) (T : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i ∈ Finset.univ.erase (0 : Fin d),
    ureAlphaShear T u i * (4 * p * inner ℝ (frameVec T i) u * Real.sqrt (1 + ‖u‖ ^ 2))
lemma ureEigSumS_def {d : ℕ} [NeZero d] : ureEigSumS (d := d) = fun p T u ↦
    ∑ i ∈ Finset.univ.erase (0 : Fin d),
      ureAlphaShear T u i * (4 * p * inner ℝ (frameVec T i) u * Real.sqrt (1 + ‖u‖ ^ 2)) := by rfl
@[simp] lemma ureEigSumS_apply {d : ℕ} [NeZero d] (p : ℝ) (T : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : ureEigSumS p T u = ∑ i ∈ Finset.univ.erase (0 : Fin d),
      ureAlphaShear T u i * (4 * p * inner ℝ (frameVec T i) u * Real.sqrt (1 + ‖u‖ ^ 2)) := by rfl

private lemma ure_shear_denom_eq {d : ℕ} {p : ℝ} (hp : 0 < p) (n u : EuclideanSpace ℝ (Fin d)) :
    urePressureEnergyDeriv (primToConserved p u) +
      eigenvalueZero n (primToConserved p u) (conservedPressure (primToConserved p u)) *
        inner ℝ n (urePressureGrad (primToConserved p u)) =
      (1 + 2 * (‖u‖ ^ 2 - inner ℝ n u ^ 2)) / (3 + 2 * ‖u‖ ^ 2) := by
  have hs : 0 < Real.sqrt (1 + ‖u‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [urePressureEnergyDeriv_primToConserved hp, eigenvalueZero_primToConserved hp,
    ureEigenvalueZero_apply, urePressureGrad_primToConserved hp, inner_smul_right]
  field_simp [hs.ne', (show 3 + 2 * ‖u‖ ^ 2 ≠ 0 by positivity)]; ring

/-- Strict positivity of `∂_{w_{d+1}} p + λ_0 ∂_{t̄_1} p` (`p > 0`, `‖n‖ = 1`). -/
theorem ure_shear_denom_pos {d : ℕ} {p : ℝ} (hp : 0 < p) {n : EuclideanSpace ℝ (Fin d)}
    (hn : ‖n‖ = 1) (u : EuclideanSpace ℝ (Fin d)) :
    0 < urePressureEnergyDeriv (primToConserved p u) +
      eigenvalueZero n (primToConserved p u) (conservedPressure (primToConserved p u)) *
        inner ℝ n (urePressureGrad (primToConserved p u)) := by
  have hut : 0 ≤ ‖u‖ ^ 2 - inner ℝ n u ^ 2 := sub_nonneg.mpr (inner_sq_le_norm_sq hn u)
  rw [ure_shear_denom_eq hp]; positivity

/-- Strict positivity of `(w_{d+1} + p)² - w_n²` (`p > 0`, `‖n‖ = 1`). -/
theorem ure_acoustic_denom_pos {d : ℕ} {p : ℝ} (hp : 0 < p) {n : EuclideanSpace ℝ (Fin d)}
    (hn : ‖n‖ = 1) (u : EuclideanSpace ℝ (Fin d)) :
    0 < (conservedEnergy (primToConserved p u) + conservedPressure (primToConserved p u)) ^ 2 -
      inner ℝ n (conservedMomentum (primToConserved p u)) ^ 2 := by
  have hut : 0 ≤ ‖u‖ ^ 2 - inner ℝ n u ^ 2 := sub_nonneg.mpr (inner_sq_le_norm_sq hn u)
  have hsq : Real.sqrt (1 + ‖u‖ ^ 2) ^ 2 = 1 + ‖u‖ ^ 2 := Real.sq_sqrt (by positivity)
  rw [conservedEnergy_primToConserved, conservedPressure_primToConserved hp,
    inner_conservedMomentum_primToConserved]
  have hid : (p * (3 + 4 * ‖u‖ ^ 2) + p) ^ 2 -
      (4 * p * Real.sqrt (1 + ‖u‖ ^ 2) * inner ℝ n u) ^ 2 =
      16 * p ^ 2 * (1 + ‖u‖ ^ 2) * (1 + (‖u‖ ^ 2 - inner ℝ n u ^ 2)) := by
    linear_combination -16 * p ^ 2 * inner ℝ n u ^ 2 * hsq
  rw [hid]; positivity

private lemma alphaAcoustic_primToConserved_aux {d : ℕ} {p : ℝ} (hp : 0 < p)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (u : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    (conservedEnergy (primToConserved p u) + p) / ((conservedEnergy (primToConserved p u) + p) ^ 2 -
        inner ℝ n (conservedMomentum (primToConserved p u)) ^ 2) *
      (1 - inner ℝ n (conservedMomentum (primToConserved p u)) /
        (conservedEnergy (primToConserved p u) + p) * lam) =
      1 / (4 * p * (1 + ‖u‖ ^ 2 - inner ℝ n u ^ 2)) *
        (1 - inner ℝ n u / Real.sqrt (1 + ‖u‖ ^ 2) * lam) := by
  have hut : 0 ≤ ‖u‖ ^ 2 - inner ℝ n u ^ 2 := sub_nonneg.mpr (inner_sq_le_norm_sq hn u)
  have hden : 1 + ‖u‖ ^ 2 - inner ℝ n u ^ 2 ≠ 0 := by linarith
  rw [conservedEnergy_primToConserved, inner_conservedMomentum_primToConserved]
  set s := Real.sqrt (1 + ‖u‖ ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hsq : s ^ 2 = 1 + ‖u‖ ^ 2 := Real.sq_sqrt (by positivity)
  rw [show ‖u‖ ^ 2 = s ^ 2 - 1 by linarith] at hden ⊢
  rw [show (p * (3 + 4 * (s ^ 2 - 1)) + p) ^ 2 - (4 * p * s * inner ℝ n u) ^ 2 =
    16 * p ^ 2 * s ^ 2 * (1 + (s ^ 2 - 1) - inner ℝ n u ^ 2) by ring,
    show p * (3 + 4 * (s ^ 2 - 1)) + p = 4 * p * s ^ 2 by ring]
  field_simp [hp.ne', hs.ne', hden]; ring

/-- Specialization of `alphaAcousticPlus` on `w = primToConserved p u` (`p > 0`, `‖n‖ = 1`). -/
theorem alphaAcousticPlus_primToConserved {d : ℕ} {p : ℝ} (hp : 0 < p)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (u : EuclideanSpace ℝ (Fin d)) :
    alphaAcousticPlus n (urePressureGrad (primToConserved p u))
        (urePressureEnergyDeriv (primToConserved p u)) (primToConserved p u)
        (conservedPressure (primToConserved p u)) = ureAlphaAcousticPlus p n u := by
  rw [alphaAcousticPlus_apply, eigenvaluePlus_primToConserved hp hn,
    conservedPressure_primToConserved hp, ureAlphaAcousticPlus_apply,
    alphaAcoustic_primToConserved_aux hp hn]

/-- Specialization of `alphaAcousticMinus` on `w = primToConserved p u` (`p > 0`, `‖n‖ = 1`). -/
theorem alphaAcousticMinus_primToConserved {d : ℕ} {p : ℝ} (hp : 0 < p)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (u : EuclideanSpace ℝ (Fin d)) :
    alphaAcousticMinus n (urePressureGrad (primToConserved p u))
        (urePressureEnergyDeriv (primToConserved p u)) (primToConserved p u)
        (conservedPressure (primToConserved p u)) = ureAlphaAcousticMinus p n u := by
  rw [alphaAcousticMinus_apply, eigenvalueMinus_primToConserved hp hn,
    conservedPressure_primToConserved hp, ureAlphaAcousticMinus_apply,
    alphaAcoustic_primToConserved_aux hp hn]

/-- Nonnegativity of the quadratic characteristic discriminant `(p̄ / 2)² - q̄ ≥ 0` on
`w = primToConserved p u` (`p > 0`, `‖n‖ = 1`). -/
theorem ure_charDiscriminant_nonneg {d : ℕ} {p : ℝ} (hp : 0 < p)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ (charPolyCoeffP n (urePressureGrad (primToConserved p u)) (primToConserved p u)
        (conservedPressure (primToConserved p u)) / 2) ^ 2 -
      charPolyCoeffQ n (urePressureGrad (primToConserved p u))
        (urePressureEnergyDeriv (primToConserved p u)) (primToConserved p u)
        (conservedPressure (primToConserved p u)) := by
  have hut : 0 ≤ ‖u‖ ^ 2 - inner ℝ n u ^ 2 := sub_nonneg.mpr (inner_sq_le_norm_sq hn u)
  rw [conservedPressure_primToConserved hp, ure_charDiscriminant_primToConserved hp]; positivity

section URETheorems
variable {d : ℕ} [NeZero d] {p : ℝ} {n : EuclideanSpace ℝ (Fin d)} {T : Matrix (Fin d) (Fin d) ℝ}

/-- Specialization of `alphaShear` on `w = primToConserved p u` (`p > 0`). -/
theorem alphaShear_primToConserved (hp : 0 < p) (hT : IsAdaptedOrthonormalFrame n T)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    alphaShear n T (urePressureGrad (primToConserved p u))
        (urePressureEnergyDeriv (primToConserved p u)) (primToConserved p u)
        (conservedPressure (primToConserved p u)) i = ureAlphaShear T u i := by
  have hut : 0 ≤ ‖u‖ ^ 2 - inner ℝ n u ^ 2 := sub_nonneg.mpr (inner_sq_le_norm_sq hT.norm_eq_one u)
  rw [alphaShear_apply, ure_shear_denom_eq hp, ureAlphaShear_eq_sub_norm hT,
    urePressureGrad_primToConserved hp, inner_smul_right]
  field_simp [(show 3 + 2 * ‖u‖ ^ 2 ≠ 0 by positivity),
    (show 1 + 2 * (‖u‖ ^ 2 - inner ℝ n u ^ 2) ≠ 0 by positivity)]

/-- Specialization of `eigSumS` on `w = primToConserved p u` (`p > 0`). -/
theorem eigSumS_primToConserved (hp : 0 < p) (hT : IsAdaptedOrthonormalFrame n T)
    (u : EuclideanSpace ℝ (Fin d)) :
    eigSumS n T (urePressureGrad (primToConserved p u))
        (urePressureEnergyDeriv (primToConserved p u)) (primToConserved p u)
        (conservedPressure (primToConserved p u)) = ureEigSumS p T u := by
  simp only [eigSumS_apply, ureEigSumS_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [alphaShear_primToConserved hp hT u i, inner_conservedMomentum_primToConserved]; ring

private lemma ureEigSumS_closed_form (p : ℝ) (hT : IsAdaptedOrthonormalFrame n T)
    (u : EuclideanSpace ℝ (Fin d)) :
    ureEigSumS p T u = -8 * p * (1 + ‖u‖ ^ 2) * (‖u‖ ^ 2 - inner ℝ n u ^ 2) /
      (1 + 2 * (‖u‖ ^ 2 - inner ℝ n u ^ 2)) := by
  rw [ureEigSumS_apply]
  have hterm : ∀ i ∈ Finset.univ.erase (0 : Fin d),
      ureAlphaShear T u i * (4 * p * inner ℝ (frameVec T i) u * Real.sqrt (1 + ‖u‖ ^ 2)) =
      (-8 * p * (1 + ‖u‖ ^ 2) / (1 + 2 * (‖u‖ ^ 2 - inner ℝ n u ^ 2))) *
        inner ℝ (frameVec T i) u ^ 2 := fun i _ ↦ by
    rw [ureAlphaShear_eq_sub_norm hT u i]; set s := Real.sqrt (1 + ‖u‖ ^ 2)
    have hsq : s ^ 2 = 1 + ‖u‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hden : 1 + 2 * (‖u‖ ^ 2 - inner ℝ n u ^ 2) ≠ 0 := by
      have := inner_sq_le_norm_sq hT.norm_eq_one u; linarith
    rw [show ‖u‖ ^ 2 = s ^ 2 - 1 by linarith] at hden ⊢; field_simp [hden]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_erase_zero_inner_sq hT u]; ring

/-- Closed-form formula `D = (λ_- - λ_+) / (1 + 2 (‖u‖² - u_n²))` on `w = primToConserved p u`. -/
theorem eigDetD_primToConserved (hp : 0 < p) (hT : IsAdaptedOrthonormalFrame n T)
    (u : EuclideanSpace ℝ (Fin d)) :
    eigDetD n T (urePressureGrad (primToConserved p u))
        (urePressureEnergyDeriv (primToConserved p u)) (primToConserved p u)
        (conservedPressure (primToConserved p u)) =
      (ureEigenvalueMinus n u - ureEigenvaluePlus n u) / (1 + 2 * (‖u‖ ^ 2 - inner ℝ n u ^ 2)) := by
  have hn := hT.norm_eq_one
  have hut : 0 ≤ ‖u‖ ^ 2 - inner ℝ n u ^ 2 := sub_nonneg.mpr (inner_sq_le_norm_sq hn u)
  have hs : 0 < Real.sqrt (1 + ‖u‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (1 + ‖u‖ ^ 2) ^ 2 = 1 + ‖u‖ ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : 1 + ‖u‖ ^ 2 ≠ 0 := by positivity
  have hden2 : 1 + 2 * (‖u‖ ^ 2 - inner ℝ n u ^ 2) ≠ 0 := by positivity
  have hβ : eigBeta n (urePressureGrad (primToConserved p u))
      (urePressureEnergyDeriv (primToConserved p u)) (primToConserved p u)
      (conservedPressure (primToConserved p u)) =
      (ureEigenvalueMinus n u - ureEigenvaluePlus n u) / (4 * p * (1 + ‖u‖ ^ 2)) := by
    rw [eigBeta_apply, eigenvalueMinus_primToConserved hp hn, eigenvaluePlus_primToConserved hp hn,
      eigenvalueZero_primToConserved hp, alphaAcousticPlus_primToConserved hp hn,
      alphaAcousticMinus_primToConserved hp hn, ureAlphaAcousticPlus_apply,
      ureAlphaAcousticMinus_apply, ureEigenvalueZero_apply]
    field_simp [hp.ne', h1, (show 1 + ‖u‖ ^ 2 - inner ℝ n u ^ 2 ≠ 0 by linarith), hs.ne']
    linear_combination inner ℝ n u ^ 2 * (ureEigenvalueMinus n u - ureEigenvaluePlus n u) * hsq
  rw [eigDetD_eq_sub_add_mul, hβ, eigSumS_primToConserved hp hT, ureEigSumS_closed_form p hT u,
    eigenvalueMinus_primToConserved hp hn, eigenvaluePlus_primToConserved hp hn]
  field_simp [hp.ne', h1, hden2]; ring

/-- Unconditional strict negativity `D < 0` on every physical state (`p > 0`). -/
theorem ure_eigDetD_neg (hp : 0 < p) (hT : IsAdaptedOrthonormalFrame n T)
    (u : EuclideanSpace ℝ (Fin d)) : eigDetD n T (urePressureGrad (primToConserved p u))
      (urePressureEnergyDeriv (primToConserved p u)) (primToConserved p u)
      (conservedPressure (primToConserved p u)) < 0 := by
  have hn := hT.norm_eq_one
  have hut : 0 ≤ ‖u‖ ^ 2 - inner ℝ n u ^ 2 := sub_nonneg.mpr (inner_sq_le_norm_sq hn u)
  have hsub := ureEigenvalue_strict_subluminal hn u
  rw [eigDetD_primToConserved hp hT u]
  exact div_neg_of_neg_of_pos (by linarith [hsub.2.1, hsub.2.2.1]) (by positivity)

/-- Unconditional biorthogonality `L_{n̄} R_{n̄} = I` on `w = primToConserved p u` (`p > 0`). -/
theorem ure_leftEigMatrix_mul_rightEigMatrix (hp : 0 < p) (hT : IsAdaptedOrthonormalFrame n T)
    (u : EuclideanSpace ℝ (Fin d)) : let w := primToConserved p u
    leftEigMatrix n T (urePressureGrad w) (urePressureEnergyDeriv w) w (conservedPressure w) *
      rightEigMatrix n T (urePressureGrad w) (urePressureEnergyDeriv w) w (conservedPressure w) =
      1 := leftEigMatrix_mul_rightEigMatrix hT _ _ _ _ (ure_eigDetD_neg hp hT u).ne

/-- Unconditional reverse biorthogonality `R_{n̄} L_{n̄} = I` on `w = primToConserved p u`. -/
theorem ure_rightEigMatrix_mul_leftEigMatrix (hp : 0 < p) (hT : IsAdaptedOrthonormalFrame n T)
    (u : EuclideanSpace ℝ (Fin d)) : let w := primToConserved p u
    rightEigMatrix n T (urePressureGrad w) (urePressureEnergyDeriv w) w (conservedPressure w) *
      leftEigMatrix n T (urePressureGrad w) (urePressureEnergyDeriv w) w (conservedPressure w) =
      1 := rightEigMatrix_mul_leftEigMatrix hT _ _ _ _ (ure_eigDetD_neg hp hT u).ne

/-- Unconditional similarity diagonalization `L_{n̄} A_{n̄} R_{n̄} = Λ_{n̄}` (`p > 0`). -/
theorem ure_leftEigMatrix_mul_ureFluxJacobian_mul_rightEigMatrix (hp : 0 < p)
    (hT : IsAdaptedOrthonormalFrame n T) (u : EuclideanSpace ℝ (Fin d)) :
    let w := primToConserved p u
    leftEigMatrix n T (urePressureGrad w) (urePressureEnergyDeriv w) w (conservedPressure w) *
        ureFluxJacobian n w *
        rightEigMatrix n T (urePressureGrad w) (urePressureEnergyDeriv w) w (conservedPressure w) =
      eigDiagMatrix n (urePressureGrad w) (urePressureEnergyDeriv w) w (conservedPressure w) := by
  intro w; rw [ureFluxJacobian_eq]
  exact leftEigMatrix_mul_fluxJacobianMatrix_mul_rightEigMatrix hT _ _ _ _
    (ure_shear_denom_pos hp hT.norm_eq_one u).ne'
    (sub_ne_zero.mp (ure_acoustic_denom_pos hp hT.norm_eq_one u).ne')
    (ure_charDiscriminant_nonneg hp hT.norm_eq_one u) (ure_eigDetD_neg hp hT u).ne

/-- Unconditional spectral reconstruction `R_{n̄} Λ_{n̄} L_{n̄} = A_{n̄}` (`p > 0`). -/
theorem ure_rightEigMatrix_mul_eigDiagMatrix_mul_leftEigMatrix (hp : 0 < p)
    (hT : IsAdaptedOrthonormalFrame n T) (u : EuclideanSpace ℝ (Fin d)) :
    let w := primToConserved p u
    rightEigMatrix n T (urePressureGrad w) (urePressureEnergyDeriv w) w (conservedPressure w) *
        eigDiagMatrix n (urePressureGrad w) (urePressureEnergyDeriv w) w (conservedPressure w) *
        leftEigMatrix n T (urePressureGrad w) (urePressureEnergyDeriv w) w (conservedPressure w) =
      ureFluxJacobian n w := by
  intro w; rw [ureFluxJacobian_eq]
  exact rightEigMatrix_mul_eigDiagMatrix_mul_leftEigMatrix hT _ _ _ _
    (ure_shear_denom_pos hp hT.norm_eq_one u).ne'
    (sub_ne_zero.mp (ure_acoustic_denom_pos hp hT.norm_eq_one u).ne')
    (ure_charDiscriminant_nonneg hp hT.norm_eq_one u) (ure_eigDetD_neg hp hT u).ne

end URETheorems

end Papers.arxiv_2402_12857
