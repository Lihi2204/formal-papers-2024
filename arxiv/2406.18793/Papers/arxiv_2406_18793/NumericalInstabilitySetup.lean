module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Nina Mollisaca, Mauricio Sepúlveda
   Cortés, Rodfigo Véjar Asém, Octavio Vera Villagrán, "Higher order nonlinear Schrödinger
   equation in domains with moving boundaries", arXiv:2406.18793,
   https://arxiv.org/abs/2406.18793, DOI: https://doi.org/10.1002/mma.11000. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18793.NumericalPicard

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Moving-Mesh Operators, Coercivity, and Test Profiles for `\label{esq_num}` (`arXiv:2406.18793`)

Setup definitions and foundational finite-difference lemmas for the moving-mesh instability
counterexample (`not_mesh_independent_bound_literal_esqNum` in `NumericalInstability`): discrete
Cauchy–Schwarz (`norm_discreteInner_sq_le`), literal scheme matrices `litA`/`litB` and their
adjoint and Poincaré coercivity estimates (`litA_coercive`, `discreteL2Sq_litA_inv_mulVec_le`),
the Hermite–geometric adjoint profile `testYReal` and alternating vector `testVReal`, and real
second/third finite-difference identities (`d2Real_testH_eq`, `d2Real_geom_eq`, `d3Real_testH_eq`,
`d3Real_geom_eq`), verified under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2406_18793
open scoped Matrix

section MovingMeshSetup

/-- Discrete Cauchy–Schwarz inequality `‖⟨u, v⟩‖² ≤ ‖u‖₂² * ‖v‖₂²`. -/
theorem norm_discreteInner_sq_le {M : ℕ} (u v : Fin (M + 1) → ℂ) :
    ‖discreteInner u v‖ ^ 2 ≤ discreteL2Sq u * discreteL2Sq v := by
  set S := discreteL2Sq u; set T := discreteL2Sq v
  have hS0 : 0 ≤ S := discreteL2Sq_nonneg u
  have hT0 : 0 ≤ T := discreteL2Sq_nonneg v
  by_cases hST : S = 0 ∨ T = 0
  · rcases hST with h0 | h0
    · obtain rfl : u = 0 := discreteL2Sq_eq_zero_iff.1 h0
      simp [discreteInner_apply, h0]
    · obtain rfl : v = 0 := discreteL2Sq_eq_zero_iff.1 h0
      simp [discreteInner_apply, h0]
  push Not at hST
  have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hST.1)
  have hTpos : 0 < T := lt_of_le_of_ne hT0 (Ne.symm hST.2)
  have hcs_sum : 2 * Real.sqrt S * Real.sqrt T * ∑ j : Fin (M + 1), ‖u j‖ * ‖v j‖ ≤
      2 * S * T := by
    have hnonneg : 0 ≤ ∑ j : Fin (M + 1), (Real.sqrt T * ‖u j‖ - Real.sqrt S * ‖v j‖) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : (∑ j : Fin (M + 1), (Real.sqrt T * ‖u j‖ - Real.sqrt S * ‖v j‖) ^ 2) =
        2 * S * T - 2 * Real.sqrt S * Real.sqrt T * ∑ j : Fin (M + 1), ‖u j‖ * ‖v j‖ := by
      have hterm : ∀ j : Fin (M + 1), (Real.sqrt T * ‖u j‖ - Real.sqrt S * ‖v j‖) ^ 2 =
          T * ‖u j‖ ^ 2 + S * ‖v j‖ ^ 2 -
            (2 * Real.sqrt S * Real.sqrt T) * (‖u j‖ * ‖v j‖) := fun j ↦ by
        rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hT0, Real.sq_sqrt hS0]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← discreteL2Sq_apply u, ← discreteL2Sq_apply v]
      change T * S + S * T - 2 * Real.sqrt S * Real.sqrt T * ∑ j : Fin (M + 1), ‖u j‖ * ‖v j‖ = _
      ring
    linarith
  have hle : ∑ j : Fin (M + 1), ‖u j‖ * ‖v j‖ ≤ Real.sqrt S * Real.sqrt T := by
    have h2pos : 0 < 2 * Real.sqrt S * Real.sqrt T := by positivity
    have hST_eq : (2 * Real.sqrt S * Real.sqrt T) * (Real.sqrt S * Real.sqrt T) = 2 * S * T := by
      calc (2 * Real.sqrt S * Real.sqrt T) * (Real.sqrt S * Real.sqrt T)
          = 2 * (Real.sqrt S ^ 2) * (Real.sqrt T ^ 2) := by ring
        _ = 2 * S * T := by rw [Real.sq_sqrt hS0, Real.sq_sqrt hT0]
    exact le_of_mul_le_mul_left (hcs_sum.trans_eq hST_eq.symm) h2pos
  have hnorm : ‖discreteInner u v‖ ≤ ∑ j : Fin (M + 1), ‖u j‖ * ‖v j‖ := by
    rw [discreteInner_apply]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by rw [norm_mul, norm_star])
  have hfin := hnorm.trans hle
  calc ‖discreteInner u v‖ ^ 2 ≤ (Real.sqrt S * Real.sqrt T) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hfin 2
    _ = S * T := by rw [mul_pow, Real.sq_sqrt hS0, Real.sq_sqrt hT0]

/-- Left-hand matrix `1 - i χ D³ - i γ D²` of the literal `\label{esq_num}` step at `p = 1`,
`Δx = 1 / M`, and `Δt = 1 / 2`. -/
noncomputable def litA (M : ℕ) (χ γ : ℝ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  1 - (Complex.I * (χ : ℂ)) • (matD3 M (1 / (M : ℝ))).map Complex.ofReal -
    (Complex.I * (γ : ℂ)) • (matD2 M (1 / (M : ℝ))).map Complex.ofReal
theorem litA_def (M : ℕ) (χ γ : ℝ) : litA M χ γ =
    1 - (Complex.I * (χ : ℂ)) • (matD3 M (1 / (M : ℝ))).map Complex.ofReal -
      (Complex.I * (γ : ℂ)) • (matD2 M (1 / (M : ℝ))).map Complex.ofReal := by rfl
@[simp, grind =] theorem litA_apply (M : ℕ) (χ γ : ℝ) (i j : Fin (M + 1)) : litA M χ γ i j =
    (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) i j -
      Complex.I * (χ : ℂ) * ((matD3 M (1 / (M : ℝ)) i j : ℝ) : ℂ) -
      Complex.I * (γ : ℂ) * ((matD2 M (1 / (M : ℝ)) i j : ℝ) : ℂ) := by
  simp [litA_def]

/-- Right-hand linear matrix `1 - i χ D³ + i γ D² + D` of the literal `\label{esq_num}` step
for `α(s) = s`, `β(s) = s + 1`, `Δx = 1 / M`, `Δt = 1 / 2`, and `t = 0`. -/
noncomputable def litB (M : ℕ) (χ γ : ℝ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  1 - (Complex.I * (χ : ℂ)) • (matD3 M (1 / (M : ℝ))).map Complex.ofReal +
    (Complex.I * (γ : ℂ)) • (matD2 M (1 / (M : ℝ))).map Complex.ofReal +
    (matD M (1 / (M : ℝ))).map Complex.ofReal
theorem litB_def (M : ℕ) (χ γ : ℝ) : litB M χ γ =
    1 - (Complex.I * (χ : ℂ)) • (matD3 M (1 / (M : ℝ))).map Complex.ofReal +
      (Complex.I * (γ : ℂ)) • (matD2 M (1 / (M : ℝ))).map Complex.ofReal +
      (matD M (1 / (M : ℝ))).map Complex.ofReal := by rfl
@[simp, grind =] theorem litB_apply (M : ℕ) (χ γ : ℝ) (i j : Fin (M + 1)) : litB M χ γ i j =
    (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) i j -
      Complex.I * (χ : ℂ) * ((matD3 M (1 / (M : ℝ)) i j : ℝ) : ℂ) +
      Complex.I * (γ : ℂ) * ((matD2 M (1 / (M : ℝ)) i j : ℝ) : ℂ) +
      ((matD M (1 / (M : ℝ)) i j : ℝ) : ℂ) := by
  simp [litB_def]

private lemma matD_ofReal_conjTranspose (M : ℕ) (h : ℝ) :
    ((matD M h).map Complex.ofReal)ᴴ = -(matD M h).map Complex.ofReal := by
  ext i j
  have hd := congrArg (fun P ↦ P i j) (matD_transpose M h)
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at hd
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.neg_apply, Complex.star_def,
    hd, Complex.ofReal_neg, map_neg, Complex.conj_ofReal]

private lemma matD2_ofReal_conjTranspose (M : ℕ) (h : ℝ) :
    ((matD2 M h).map Complex.ofReal)ᴴ = (matD2 M h).map Complex.ofReal := by
  ext i j
  have hd := congrArg (fun P ↦ P i j) (matD2_transpose M h)
  simp only [Matrix.transpose_apply] at hd
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal,
    hd]

private lemma matD3_ofReal_conjTranspose (M : ℕ) (h : ℝ) :
    ((matD3 M h).map Complex.ofReal)ᴴ = -(matD3 M h).map Complex.ofReal := by
  ext i j
  have hd := congrArg (fun P ↦ P i j) (matD3_transpose M h)
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at hd
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.neg_apply, Complex.star_def,
    hd, Complex.ofReal_neg, map_neg, Complex.conj_ofReal]

/-- Conjugate transpose of `litA`. -/
theorem litA_conjTranspose (M : ℕ) (χ γ : ℝ) :
    (litA M χ γ)ᴴ =
      1 - (Complex.I * (χ : ℂ)) • (matD3 M (1 / (M : ℝ))).map Complex.ofReal +
        (Complex.I * (γ : ℂ)) • (matD2 M (1 / (M : ℝ))).map Complex.ofReal := by
  rw [litA_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, matD3_ofReal_conjTranspose,
    matD2_ofReal_conjTranspose]
  have hstar_c : ∀ r : ℝ, star (Complex.I * (r : ℂ)) = -(Complex.I * (r : ℂ)) := fun r ↦ by
    simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [hstar_c, hstar_c, neg_smul, smul_neg, neg_smul, neg_neg, sub_neg_eq_add]

/-- Conjugate transpose of `litB` expressed relative to `(litA M χ γ)ᴴ`. -/
theorem litB_conjTranspose (M : ℕ) (χ γ : ℝ) :
    (litB M χ γ)ᴴ =
      (litA M χ γ)ᴴ - (2 * Complex.I * (γ : ℂ)) • (matD2 M (1 / (M : ℝ))).map Complex.ofReal -
        (matD M (1 / (M : ℝ))).map Complex.ofReal := by
  rw [litB_def, litA_conjTranspose, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, matD3_ofReal_conjTranspose, matD2_ofReal_conjTranspose,
    matD_ofReal_conjTranspose]
  have hstar_c : ∀ r : ℝ, star (Complex.I * (r : ℂ)) = -(Complex.I * (r : ℂ)) := fun r ↦ by
    simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [hstar_c, hstar_c, neg_smul, smul_neg, neg_smul, neg_neg]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Moving-domain specialization of `IsLiteralEsqNumStep` for `α(s) = s`, `β(s) = s + 1`,
`Δx = 1 / M`, `Δt = 1 / 2`, `t = 0`, and `J = 0`. -/
theorem isLiteralEsqNumStep_mov_iff (M : ℕ) (χ γ : ℝ)
    (uCurr uNext : Fin (M + 1) → ℂ) :
    IsLiteralEsqNumStep (fun s ↦ s) (fun s ↦ s + 1) M (1 / (M : ℝ)) (1 / 2) χ γ 0
        uCurr uNext 0 ↔
      litA M χ γ *ᵥ uNext =
        litB M χ γ *ᵥ uCurr - Complex.I • cubicVec (midpointVec uNext uCurr) := by
  have hL0 : ∀ x : ℝ, coeffL (fun s ↦ s) (fun s ↦ s + 1) x 0 = -1 := fun x ↦ by
    have hdα : deriv (fun s : ℝ ↦ s) 0 = 1 := by simp
    have hdβ : deriv (fun s : ℝ ↦ s + 1) 0 = 1 :=
      (((hasDerivAt_id' (0 : ℝ)).add (hasDerivAt_const (0 : ℝ) (1 : ℝ))).congr_deriv
        (by ring)).deriv
    simp [coeffL_apply, widthInv_apply, hdα, hdβ]
  set hw : ℝ := widthInv (fun s ↦ s) (fun s ↦ s + 1) 0
  have hw0 : hw = 1 := by simp [hw, widthInv_apply]
  have hdiag : (driftDiagMat (fun s ↦ s) (fun s ↦ s + 1) M (1 / (M : ℝ)) 0).map
      Complex.ofReal = -1 := by
    ext r s; simp only [driftDiagMat_apply, Matrix.map_apply, Matrix.neg_apply,
      Matrix.one_apply, hL0]; split_ifs <;> simp
  have hAeq : 1 - (2 * Complex.I * ((1 / 2 * χ * hw ^ 3 : ℝ) : ℂ)) •
        (matD3 M (1 / (M : ℝ))).map Complex.ofReal -
      (2 * Complex.I * ((1 / 2 * γ * hw ^ 2 : ℝ) : ℂ)) •
        (matD2 M (1 / (M : ℝ))).map Complex.ofReal = litA M χ γ := by
    rw [hw0, litA_def]; ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    push_cast; ring
  have hBeq : 1 - (2 * Complex.I * ((1 / 2 * χ * hw ^ 3 : ℝ) : ℂ)) •
        (matD3 M (1 / (M : ℝ))).map Complex.ofReal +
      (2 * Complex.I * ((1 / 2 * γ * hw ^ 2 : ℝ) : ℂ)) •
        (matD2 M (1 / (M : ℝ))).map Complex.ofReal -
      ((2 * (1 / 2 : ℝ) : ℝ) : ℂ) •
        ((driftDiagMat (fun s ↦ s) (fun s ↦ s + 1) M (1 / (M : ℝ)) 0).map Complex.ofReal *
          (matD M (1 / (M : ℝ))).map Complex.ofReal) = litB M χ γ := by
    rw [hw0, hdiag, neg_mul, one_mul, litB_def]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    push_cast; ring
  rw [isLiteralEsqNumStep_iff]
  change (1 - (2 * Complex.I * ((1 / 2 * χ * hw ^ 3 : ℝ) : ℂ)) •
        (matD3 M (1 / (M : ℝ))).map Complex.ofReal -
      (2 * Complex.I * ((1 / 2 * γ * hw ^ 2 : ℝ) : ℂ)) •
        (matD2 M (1 / (M : ℝ))).map Complex.ofReal) *ᵥ uNext = _ ↔ _
  rw [hAeq, hBeq]
  have hcub : (2 * Complex.I * ((1 / 2 : ℝ) : ℂ)) • cubicVec (midpointVec uNext uCurr) =
      Complex.I • cubicVec (midpointVec uNext uCurr) := by
    ext j; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rw [hcub]
  simp only [smul_zero, add_zero]

/-- Discrete Dirichlet quadratic form identity for `-matD2`. -/
theorem neg_re_discreteInner_matD2_eq (M : ℕ) (h : ℝ) (x : Fin (M + 1) → ℂ) :
    -(discreteInner ((matD2 M h).map Complex.ofReal *ᵥ x) x).re =
      (‖x 0‖ ^ 2 + (∑ j : Fin M, ‖x j.succ - x j.castSucc‖ ^ 2) +
        ‖x (Fin.last M)‖ ^ 2) / h ^ 2 := by
  rw [matD2_mulVec_eq_fdSecond, discreteInner_apply]
  have hsum_step1 : ∑ i : Fin (M + 1), zeroExtendVec x ((i : ℤ) + 1) * star (x i) =
      ∑ j : Fin M, x j.succ * star (x j.castSucc) := by
    rw [Fin.sum_univ_castSucc]
    have hlast : zeroExtendVec x ((Fin.last M : ℤ) + 1) * star (x (Fin.last M)) = 0 := by
      have hz : zeroExtendVec x ((Fin.last M : ℤ) + 1) = 0 := by
        rw [zeroExtendVec_apply]; split_ifs with hmem
        · exfalso; simp only [Fin.val_last] at hmem; omega
        · rfl
      rw [hz, zero_mul]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : zeroExtendVec x ((j.castSucc : ℤ) + 1) = x j.succ := by
      rw [zeroExtendVec_apply]; split_ifs with hmem
      · congr 1
      · exfalso
        exact hmem ⟨by positivity, by exact_mod_cast j.isLt⟩
    rw [hj]
  have hsum_step2 : ∑ i : Fin (M + 1), zeroExtendVec x ((i : ℤ) - 1) * star (x i) =
      ∑ j : Fin M, x j.castSucc * star (x j.succ) := by
    rw [Fin.sum_univ_succ]
    have hfirst : zeroExtendVec x (((0 : Fin (M + 1)) : ℤ) - 1) * star (x 0) = 0 := by
      have hz : zeroExtendVec x (((0 : Fin (M + 1)) : ℤ) - 1) = 0 := by
        rw [zeroExtendVec_apply]; split_ifs with hmem
        · exfalso; simp at hmem
        · rfl
      rw [hz, zero_mul]
    rw [hfirst, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : zeroExtendVec x ((j.succ : ℤ) - 1) = x j.castSucc := by
      rw [zeroExtendVec_apply]; split_ifs with hmem
      · congr 1; exact Fin.ext (by simp)
      · exfalso
        exact hmem ⟨by simp, by
          have hjle := j.isLt
          simp only [Fin.val_succ]; omega⟩
    rw [hj]
  have hsum_diag1 : ∑ i : Fin (M + 1), x i * star (x i) =
      x 0 * star (x 0) + ∑ j : Fin M, x j.succ * star (x j.succ) := Fin.sum_univ_succ _
  have hsum_diag2 : ∑ i : Fin (M + 1), x i * star (x i) =
      (∑ j : Fin M, x j.castSucc * star (x j.castSucc)) + x (Fin.last M) * star (x (Fin.last M)) :=
    Fin.sum_univ_castSucc _
  have hnumer : -(∑ i : Fin (M + 1),
      (zeroExtendVec x ((i : ℤ) + 1) - 2 * zeroExtendVec x i +
        zeroExtendVec x ((i : ℤ) - 1)) * star (x i)) =
      x 0 * star (x 0) +
        (∑ j : Fin M, (x j.succ - x j.castSucc) * star (x j.succ - x j.castSucc)) +
        x (Fin.last M) * star (x (Fin.last M)) := by
    have hrew : (∑ i : Fin (M + 1),
        (zeroExtendVec x ((i : ℤ) + 1) - 2 * zeroExtendVec x i +
          zeroExtendVec x ((i : ℤ) - 1)) * star (x i)) =
        (∑ i : Fin (M + 1), zeroExtendVec x ((i : ℤ) + 1) * star (x i)) -
        2 * (∑ i : Fin (M + 1), x i * star (x i)) +
        (∑ i : Fin (M + 1), zeroExtendVec x ((i : ℤ) - 1) * star (x i)) := by
      simp_rw [zeroExtendVec_coe, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        mul_assoc, ← Finset.mul_sum]
    rw [hrew, hsum_step1, hsum_step2]
    have hsq : ∑ j : Fin M, (x j.succ - x j.castSucc) * star (x j.succ - x j.castSucc) =
        (∑ j : Fin M, x j.succ * star (x j.succ)) +
        (∑ j : Fin M, x j.castSucc * star (x j.castSucc)) -
        (∑ j : Fin M, x j.succ * star (x j.castSucc)) -
        (∑ j : Fin M, x j.castSucc * star (x j.succ)) := by
      simp_rw [sub_mul, star_sub, mul_sub, Finset.sum_sub_distrib]; ring
    rw [hsq]
    linear_combination hsum_diag1 + hsum_diag2
  have hdiv : -(∑ i : Fin (M + 1), fdSecond h x i * star (x i)) =
      (x 0 * star (x 0) +
        (∑ j : Fin M, (x j.succ - x j.castSucc) * star (x j.succ - x j.castSucc)) +
        x (Fin.last M) * star (x (Fin.last M))) / ((h ^ 2 : ℝ) : ℂ) := by
    rw [← hnumer]
    have hsum_fd : ∑ i : Fin (M + 1), fdSecond h x i * star (x i) =
        (∑ i : Fin (M + 1), (zeroExtendVec x ((i : ℤ) + 1) - 2 * zeroExtendVec x i +
          zeroExtendVec x ((i : ℤ) - 1)) * star (x i)) / ((h ^ 2 : ℝ) : ℂ) := by
      push_cast; simp_rw [fdSecond_apply, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hsum_fd, neg_div]
  have hre : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [← Complex.neg_re, hdiv, Complex.div_ofReal_re, Complex.add_re, Complex.add_re,
    Complex.re_sum, hre, hre]
  simp_rw [hre]

/-- Discrete Poincaré inequality controlling `‖x‖₂²` by `-Re ⟨D₂ x, x⟩` at `Δx = 1 / M`. -/
theorem discreteL2Sq_le_poincare {M : ℕ} (hM : 1 ≤ M) (x : Fin (M + 1) → ℂ) :
    discreteL2Sq x ≤
      8 * (-(discreteInner ((matD2 M (1 / (M : ℝ))).map Complex.ofReal *ᵥ x) x).re) := by
  have hMpos : (0 : ℝ) < M := by positivity
  have hh : (1 / (M : ℝ)) ≠ 0 := by positivity
  set E : ℝ := ‖x 0‖ ^ 2 + ∑ j : Fin M, ‖x j.succ - x j.castSucc‖ ^ 2
  have hE_le : E ≤ (1 / (M : ℝ)) ^ 2 *
      (-(discreteInner ((matD2 M (1 / (M : ℝ))).map Complex.ofReal *ᵥ x) x).re) := by
    rw [neg_re_discreteInner_matD2_eq M (1 / (M : ℝ)) x]
    have hmul : (1 / (M : ℝ)) ^ 2 *
        ((‖x 0‖ ^ 2 + (∑ j : Fin M, ‖x j.succ - x j.castSucc‖ ^ 2) +
          ‖x (Fin.last M)‖ ^ 2) / (1 / (M : ℝ)) ^ 2) =
        E + ‖x (Fin.last M)‖ ^ 2 := by
      dsimp only [E]; field_simp [hh]
    linarith [sq_nonneg ‖x (Fin.last M)‖]
  have htel : ∀ (n : ℕ) (hn : n < M + 1),
      x ⟨n, hn⟩ = x 0 + ∑ j : Fin M, if (j : ℕ) < n then x j.succ - x j.castSucc else 0 := by
    intro n
    induction n with
    | zero =>
      intro hn; have h0 : (⟨0, hn⟩ : Fin (M + 1)) = 0 := rfl
      simp [h0]
    | succ n ih =>
      intro hn
      have hn' : n < M := by omega
      have ih' := ih (by omega)
      let j₀ : Fin M := ⟨n, hn'⟩
      have hsplit : (∑ j : Fin M, if (j : ℕ) < n + 1 then x j.succ - x j.castSucc else 0) =
          (∑ j : Fin M, if (j : ℕ) < n then x j.succ - x j.castSucc else 0) +
            (x j₀.succ - x j₀.castSucc) := by
        have hstep : (∑ j : Fin M, if (j : ℕ) < n + 1 then x j.succ - x j.castSucc else 0) =
            ∑ j : Fin M,
              ((if (j : ℕ) < n then x j.succ - x j.castSucc else 0) +
                if j = j₀ then x j₀.succ - x j₀.castSucc else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hlt : (j : ℕ) < n
          · have hne : j ≠ j₀ := fun h ↦ by subst h; simp [j₀] at hlt
            simp [hlt, show (j : ℕ) < n + 1 by omega, hne]
          · by_cases heq : j = j₀
            · subst heq; simp [j₀]
            · have hgt : ¬ (j : ℕ) < n + 1 := fun h ↦
                heq (Fin.ext (by dsimp [j₀]; omega))
              simp [hlt, hgt, heq]
        simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hs0 : (⟨n, by omega⟩ : Fin (M + 1)) = j₀.castSucc := Fin.ext rfl
      have hs1 : (⟨n + 1, hn⟩ : Fin (M + 1)) = j₀.succ := Fin.ext rfl
      rw [hs1, hsplit, ← add_assoc, ← ih', hs0]; ring
  have hpt : ∀ k : Fin (M + 1), ‖x k‖ ^ 2 ≤ 2 * ((M : ℝ) + 1) * E := fun k ↦ by
    have hk := htel k k.2
    have hsum_norm : ‖∑ j : Fin M, if (j : ℕ) < k then x j.succ - x j.castSucc else 0‖ ≤
        ∑ j : Fin M, ‖x j.succ - x j.castSucc‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      split_ifs <;> simp
    have hnorm : ‖x k‖ ≤ ‖x 0‖ + ∑ j : Fin M, ‖x j.succ - x j.castSucc‖ := by
      conv_lhs => rw [show k = ⟨k, k.2⟩ from Fin.eta k k.2, hk]
      exact (norm_add_le _ _).trans (by gcongr)
    have hcs : (∑ j : Fin M, ‖x j.succ - x j.castSucc‖) ^ 2 ≤
        (M : ℝ) * ∑ j : Fin M, ‖x j.succ - x j.castSucc‖ ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun j : Fin M ↦ ‖x j.succ - x j.castSucc‖)
    calc ‖x k‖ ^ 2 ≤ (‖x 0‖ + ∑ j : Fin M, ‖x j.succ - x j.castSucc‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ 2 * ‖x 0‖ ^ 2 + 2 * (∑ j : Fin M, ‖x j.succ - x j.castSucc‖) ^ 2 := by
          nlinarith [sq_nonneg (‖x 0‖ - ∑ j : Fin M, ‖x j.succ - x j.castSucc‖)]
      _ ≤ 2 * ‖x 0‖ ^ 2 + 2 * ((M : ℝ) * ∑ j : Fin M, ‖x j.succ - x j.castSucc‖ ^ 2) := by
          gcongr
      _ ≤ 2 * ((M : ℝ) + 1) * E := by
          dsimp only [E]
          have hM_nn : (0 : ℝ) ≤ M := by positivity
          have h0_nn : 0 ≤ ‖x 0‖ ^ 2 := sq_nonneg _
          have hS_nn : 0 ≤ ∑ j : Fin M, ‖x j.succ - x j.castSucc‖ ^ 2 :=
            Finset.sum_nonneg fun (j : Fin M) _ ↦ sq_nonneg _
          have hexp : 2 * ((M : ℝ) + 1) * (‖x 0‖ ^ 2 + ∑ j : Fin M, ‖x j.succ - x j.castSucc‖ ^ 2) =
              2 * ‖x 0‖ ^ 2 + 2 * ((M : ℝ) * ∑ j : Fin M, ‖x j.succ - x j.castSucc‖ ^ 2) +
                2 * ((M : ℝ) * ‖x 0‖ ^ 2) + 2 * ∑ j : Fin M, ‖x j.succ - x j.castSucc‖ ^ 2 := by
            ring
          linarith [mul_nonneg hM_nn h0_nn, hexp]
  have hsum_le : discreteL2Sq x ≤ 2 * ((M : ℝ) + 1) ^ 2 * E := by
    rw [discreteL2Sq_apply]
    calc ∑ k : Fin (M + 1), ‖x k‖ ^ 2
        ≤ ∑ _ : Fin (M + 1), (2 * ((M : ℝ) + 1) * E) := Finset.sum_le_sum fun k _ ↦ hpt k
      _ = ((M : ℝ) + 1) * (2 * ((M : ℝ) + 1) * E) := by simp
      _ = 2 * ((M : ℝ) + 1) ^ 2 * E := by ring
  have hM1 : ((M : ℝ) + 1) / (M : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hMpos]
    exact_mod_cast (by omega : M + 1 ≤ 2 * M)
  have h8 : 2 * ((M : ℝ) + 1) ^ 2 * (1 / (M : ℝ)) ^ 2 ≤ 8 := by
    rw [show 2 * ((M : ℝ) + 1) ^ 2 * (1 / (M : ℝ)) ^ 2 = 2 * (((M : ℝ) + 1) / (M : ℝ)) ^ 2 by ring]
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ ((M : ℝ) + 1) / (M : ℝ)) hM1 2]
  have hneg_nn : 0 ≤ -(discreteInner ((matD2 M (1 / (M : ℝ))).map Complex.ofReal *ᵥ x) x).re := by
    rw [neg_re_discreteInner_matD2_eq M (1 / (M : ℝ)) x]; positivity
  calc discreteL2Sq x
      ≤ 2 * ((M : ℝ) + 1) ^ 2 * ((1 / (M : ℝ)) ^ 2 *
          (-(discreteInner ((matD2 M (1 / (M : ℝ))).map Complex.ofReal *ᵥ x) x).re)) :=
        hsum_le.trans (mul_le_mul_of_nonneg_left hE_le (by positivity))
    _ = (2 * ((M : ℝ) + 1) ^ 2 * (1 / (M : ℝ)) ^ 2) *
          (-(discreteInner ((matD2 M (1 / (M : ℝ))).map Complex.ofReal *ᵥ x) x).re) := by ring
    _ ≤ 8 * (-(discreteInner ((matD2 M (1 / (M : ℝ))).map Complex.ofReal *ᵥ x) x).re) :=
        mul_le_mul_of_nonneg_right h8 hneg_nn

/-- Coercivity lower bound `(γ / 8)² ‖x‖₂² ≤ ‖litA *ᵥ x‖₂²` for `γ > 0`. -/
theorem litA_coercive {M : ℕ} (hM : 1 ≤ M) {γ : ℝ} (hγ : 0 < γ) (χ : ℝ)
    (x : Fin (M + 1) → ℂ) :
    (γ / 8) ^ 2 * discreteL2Sq x ≤ discreteL2Sq (litA M χ γ *ᵥ x) := by
  by_cases hx : x = 0
  · subst hx; simp [Matrix.mulVec_zero]
  have hpos : 0 < discreteL2Sq x :=
    lt_of_le_of_ne (discreteL2Sq_nonneg x) (Ne.symm (mt discreteL2Sq_eq_zero_iff.1 hx))
  let H3 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
    (Complex.I * (χ : ℂ)) • (matD3 M (1 / (M : ℝ))).map Complex.ofReal
  have hH3 : H3ᴴ = H3 := by
    dsimp only [H3]
    rw [Matrix.conjTranspose_smul, matD3_ofReal_conjTranspose, smul_neg]
    have hs : star (Complex.I * (χ : ℂ)) = -(Complex.I * (χ : ℂ)) := by
      simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [hs, neg_smul, neg_neg]
  have hH3_im : (discreteInner (H3 *ᵥ x) x).im = 0 := by
    have hsym : discreteInner (H3 *ᵥ x) x = star (discreteInner (H3 *ᵥ x) x) := by
      rw [star_discreteInner, discreteInner_mulVec_left, hH3]
    have := congrArg Complex.im hsym
    simp only [Complex.star_def, Complex.conj_im] at this; linarith
  have hsplit : litA M χ γ *ᵥ x = x - H3 *ᵥ x -
      ((Complex.I * (γ : ℂ)) • (matD2 M (1 / (M : ℝ))).map Complex.ofReal) *ᵥ x := by
    simp only [litA_def, H3, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hip : (discreteInner (litA M χ γ *ᵥ x) x).im =
      -(γ * (discreteInner ((matD2 M (1 / (M : ℝ))).map Complex.ofReal *ᵥ x) x).re) := by
    have hadd : discreteInner (litA M χ γ *ᵥ x) x = discreteInner x x - discreteInner (H3 *ᵥ x) x -
        discreteInner (((Complex.I * (γ : ℂ)) • (matD2 M (1 / (M : ℝ))).map Complex.ofReal) *ᵥ x)
          x := by
      rw [hsplit]
      simp only [discreteInner_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have hD2 : discreteInner
          (((Complex.I * (γ : ℂ)) • (matD2 M (1 / (M : ℝ))).map Complex.ofReal) *ᵥ x) x =
        Complex.I * (γ : ℂ) *
          discreteInner ((matD2 M (1 / (M : ℝ))).map Complex.ofReal *ᵥ x) x := by
      simp only [discreteInner_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have him := congrArg Complex.im hadd
    simp only [discreteInner_self, hD2, Complex.sub_im, Complex.ofReal_im, hH3_im, sub_zero,
      zero_sub, mul_assoc, Complex.I_mul_im, Complex.mul_re, Complex.ofReal_re] at him
    linarith
  have hpoinc : (γ / 8) * discreteL2Sq x ≤ (discreteInner (litA M χ γ *ᵥ x) x).im := by
    have hp := discreteL2Sq_le_poincare hM x
    rw [hip]; nlinarith
  have hcs : (discreteInner (litA M χ γ *ᵥ x) x).im ^ 2 ≤
      discreteL2Sq (litA M χ γ *ᵥ x) * discreteL2Sq x :=
    (pow_le_pow_left₀ (le_trans (by positivity) hpoinc) (Complex.im_le_norm _) 2).trans
      (norm_discreteInner_sq_le _ _)
  have hsq : (γ / 8) ^ 2 * (discreteL2Sq x) ^ 2 ≤
      discreteL2Sq (litA M χ γ *ᵥ x) * discreteL2Sq x := by
    calc (γ / 8) ^ 2 * (discreteL2Sq x) ^ 2 = ((γ / 8) * discreteL2Sq x) ^ 2 := by ring
      _ ≤ (discreteInner (litA M χ γ *ᵥ x) x).im ^ 2 :=
          pow_le_pow_left₀ (by positivity) hpoinc 2
      _ ≤ discreteL2Sq (litA M χ γ *ᵥ x) * discreteL2Sq x := hcs
  have hsq' : (γ / 8) ^ 2 * discreteL2Sq x * discreteL2Sq x ≤
      discreteL2Sq (litA M χ γ *ᵥ x) * discreteL2Sq x := by linarith
  exact le_of_mul_le_mul_right hsq' hpos

/-- Invertibility of `litA` for `1 ≤ M` and `0 < γ`. -/
theorem isUnit_det_litA {M : ℕ} (hM : 1 ≤ M) {γ : ℝ} (hγ : 0 < γ) (χ : ℝ) :
    IsUnit (litA M χ γ).det := by
  rw [isUnit_iff_ne_zero]; intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hle := litA_coercive hM hγ χ v
  rw [hv0, discreteL2Sq_zero] at hle
  have hzero : discreteL2Sq v = 0 :=
    le_antisymm (by nlinarith [show 0 < (γ / 8) ^ 2 by positivity]) (discreteL2Sq_nonneg v)
  exact hv_ne (discreteL2Sq_eq_zero_iff.1 hzero)

/-- Operator norm bound `‖(litA)⁻¹ *ᵥ y‖₂² ≤ (8 / γ)² ‖y‖₂²`. -/
theorem discreteL2Sq_litA_inv_mulVec_le {M : ℕ} (hM : 1 ≤ M) {γ : ℝ} (hγ : 0 < γ) (χ : ℝ)
    (y : Fin (M + 1) → ℂ) :
    discreteL2Sq ((litA M χ γ)⁻¹ *ᵥ y) ≤ (8 / γ) ^ 2 * discreteL2Sq y := by
  have hdet := isUnit_det_litA hM hγ χ
  have hAy : litA M χ γ *ᵥ ((litA M χ γ)⁻¹ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have h := litA_coercive hM hγ χ ((litA M χ γ)⁻¹ *ᵥ y)
  rw [hAy] at h
  calc discreteL2Sq ((litA M χ γ)⁻¹ *ᵥ y)
      = (8 / γ) ^ 2 * ((γ / 8) ^ 2 * discreteL2Sq ((litA M χ γ)⁻¹ *ᵥ y)) := by
        field_simp [hγ.ne']
    _ ≤ (8 / γ) ^ 2 * discreteL2Sq y := mul_le_mul_of_nonneg_left h (by positivity)

/-- Boundary constant `litCb γ χ` in the residual norm bound of `(litA)ᴴ *ᵥ testYReal`. -/
noncomputable def litCb (γ χ : ℝ) : ℝ :=
  19 + 76 * γ + (1500 + 20 * (γ / χ) + 20 * (γ / χ) ^ 2 + 10 * (γ / χ) ^ 3) * χ
theorem litCb_def (γ χ : ℝ) : litCb γ χ =
    19 + 76 * γ + (1500 + 20 * (γ / χ) + 20 * (γ / χ) ^ 2 + 10 * (γ / χ) ^ 3) * χ := by rfl
@[simp, grind =] theorem litCb_apply (γ χ : ℝ) : litCb γ χ =
    19 + 76 * γ + (1500 + 20 * (γ / χ) + 20 * (γ / χ) ^ 2 + 10 * (γ / χ) ^ 3) * χ := by rfl
theorem litCb_pos {γ χ : ℝ} (hγ : 0 < γ) (hχ : 0 < χ) : 0 < litCb γ χ := by
  rw [litCb_apply]; positivity

/-- Interior constant `litCi γ χ` in the residual norm bound of `(litA)ᴴ *ᵥ testYReal`. -/
noncomputable def litCi (γ χ : ℝ) : ℝ :=
  36 * γ + 24 * χ + 2 * (γ / χ) ^ 2 * χ + 108 * γ + 72 * χ + 20
theorem litCi_def (γ χ : ℝ) : litCi γ χ =
    36 * γ + 24 * χ + 2 * (γ / χ) ^ 2 * χ + 108 * γ + 72 * χ + 20 := by rfl
@[simp, grind =] theorem litCi_apply (γ χ : ℝ) : litCi γ χ =
    36 * γ + 24 * χ + 2 * (γ / χ) ^ 2 * χ + 108 * γ + 72 * χ + 20 := by rfl
theorem litCi_pos {γ χ : ℝ} (hγ : 0 < γ) (hχ : 0 < χ) : 0 < litCi γ χ := by
  rw [litCi_apply]; positivity

/-- Cubic Hermite polynomial correcting boundary stencil cancellation of `r ^ j`. -/
noncomputable def testH (M : ℕ) (rM : ℝ) (j : ℕ) : ℝ :=
  let x : ℝ := (j : ℝ) / (M : ℝ)
  3 * ((1 + 2 * x) * (1 - x) ^ 2) + 2 * (M : ℝ) * (x * (1 - x) ^ 2) +
    3 * rM * (x ^ 2 * (3 - 2 * x)) - 2 * (M : ℝ) * rM * (x ^ 2 * (x - 1))
theorem testH_def (M : ℕ) (rM : ℝ) (j : ℕ) : testH M rM j =
    let x : ℝ := (j : ℝ) / (M : ℝ)
    3 * ((1 + 2 * x) * (1 - x) ^ 2) + 2 * (M : ℝ) * (x * (1 - x) ^ 2) +
      3 * rM * (x ^ 2 * (3 - 2 * x)) - 2 * (M : ℝ) * rM * (x ^ 2 * (x - 1)) := by rfl
@[simp, grind =] theorem testH_apply (M : ℕ) (rM : ℝ) (j : ℕ) : testH M rM j =
    let x : ℝ := (j : ℝ) / (M : ℝ)
    3 * ((1 + 2 * x) * (1 - x) ^ 2) + 2 * (M : ℝ) * (x * (1 - x) ^ 2) +
      3 * rM * (x ^ 2 * (3 - 2 * x)) - 2 * (M : ℝ) * rM * (x ^ 2 * (x - 1)) := by rfl

/-- Real adjoint test vector `testH M (r ^ M) j + r ^ j`. -/
noncomputable def testYReal (M : ℕ) (r : ℝ) (j : Fin (M + 1)) : ℝ :=
  testH M (r ^ M) j + r ^ (j : ℕ)
theorem testYReal_def (M : ℕ) (r : ℝ) (j : Fin (M + 1)) :
    testYReal M r j = testH M (r ^ M) j + r ^ (j : ℕ) := by rfl
@[simp, grind =] theorem testYReal_apply (M : ℕ) (r : ℝ) (j : Fin (M + 1)) :
    testYReal M r j = testH M (r ^ M) j + r ^ (j : ℕ) := by rfl

/-- Alternating test vector in `X_M` (`0` at `j = 0, M - 1, M` and `(-1)^j` elsewhere). -/
noncomputable def testVReal (M : ℕ) (j : Fin (M + 1)) : ℝ :=
  if (j : ℕ) = 0 ∨ M - 1 ≤ (j : ℕ) then 0 else (-1 : ℝ) ^ (j : ℕ)
theorem testVReal_def (M : ℕ) (j : Fin (M + 1)) :
    testVReal M j = if (j : ℕ) = 0 ∨ M - 1 ≤ (j : ℕ) then 0 else (-1 : ℝ) ^ (j : ℕ) := by rfl
@[simp, grind =] theorem testVReal_apply (M : ℕ) (j : Fin (M + 1)) :
    testVReal M j = if (j : ℕ) = 0 ∨ M - 1 ≤ (j : ℕ) then 0 else (-1 : ℝ) ^ (j : ℕ) := by rfl

/-- Monomial expansion of `testH M rM j` in `x = j / M`. -/
theorem testH_eq_poly (M : ℕ) (rM : ℝ) (j : ℕ) :
    let x : ℝ := (j : ℝ) / (M : ℝ)
    testH M rM j = 3 + 2 * (M : ℝ) * x + (-9 + 9 * rM - 4 * (M : ℝ) + 2 * (M : ℝ) * rM) * x ^ 2 +
      (6 - 6 * rM + 2 * (M : ℝ) - 2 * (M : ℝ) * rM) * x ^ 3 := by
  dsimp only; rw [testH_apply]; ring

/-- Reversed monomial expansion of `testH M rM (M - k)` in `s = k / M`. -/
theorem testH_rev_poly (M : ℕ) (rM : ℝ) (k : ℕ) (hk : k ≤ M) (hM : 1 ≤ M) :
    let s : ℝ := (k : ℝ) / (M : ℝ)
    testH M rM (M - k) = 3 * rM + 2 * (M : ℝ) * rM * s +
      (9 - 9 * rM + 2 * (M : ℝ) - 4 * (M : ℝ) * rM) * s ^ 2 +
      (-6 + 6 * rM - 2 * (M : ℝ) + 2 * (M : ℝ) * rM) * s ^ 3 := by
  have hMne : (M : ℝ) ≠ 0 := by positivity
  have hx : ((M - k : ℕ) : ℝ) / (M : ℝ) = 1 - (k : ℝ) / (M : ℝ) := by
    rw [Nat.cast_sub hk]; field_simp [hMne]
  dsimp only; rw [testH_apply]; dsimp only; rw [hx]; ring

/-- Real-valued zero extension of `Fin (M + 1) → ℝ` to `ℤ → ℝ`. -/
def zeroExtendReal (M : ℕ) (w : Fin (M + 1) → ℝ) (k : ℤ) : ℝ :=
  if h : 0 ≤ k ∧ k ≤ M then w ⟨k.toNat, by omega⟩ else 0
theorem zeroExtendReal_def (M : ℕ) (w : Fin (M + 1) → ℝ) (k : ℤ) :
    zeroExtendReal M w k = if h : 0 ≤ k ∧ k ≤ M then w ⟨k.toNat, by omega⟩ else 0 := by rfl
@[simp, grind =] theorem zeroExtendReal_apply (M : ℕ) (w : Fin (M + 1) → ℝ) (k : ℤ) :
    zeroExtendReal M w k = if h : 0 ≤ k ∧ k ≤ M then w ⟨k.toNat, by omega⟩ else 0 := by rfl

/-- Evaluation of `zeroExtendReal` at an in-bounds nonnegative natural index `k ≤ M`. -/
theorem zeroExtendReal_of_nat (M : ℕ) (w : Fin (M + 1) → ℝ) {k : ℕ} (hk : k ≤ M) :
    zeroExtendReal M w (k : ℤ) = w ⟨k, by omega⟩ := by
  rw [zeroExtendReal_apply]; split_ifs with hmem
  · congr 1
  · exact (hmem ⟨Int.natCast_nonneg k, Int.ofNat_le.2 hk⟩).elim

/-- Evaluation of `zeroExtendReal` at a negative integer index. -/
theorem zeroExtendReal_of_neg (M : ℕ) (w : Fin (M + 1) → ℝ) {k : ℤ} (hk : k < 0) :
    zeroExtendReal M w k = 0 := by
  rw [zeroExtendReal_apply]; split_ifs with hmem
  · omega
  · rfl

/-- Evaluation of `zeroExtendReal` above `M`. -/
theorem zeroExtendReal_of_gt (M : ℕ) (w : Fin (M + 1) → ℝ) {k : ℤ} (hk : (M : ℤ) < k) :
    zeroExtendReal M w k = 0 := by
  rw [zeroExtendReal_apply]; split_ifs with hmem
  · omega
  · rfl

/-- Compatibility of `zeroExtendVec` and `zeroExtendReal` under real-to-complex coercion. -/
theorem zeroExtendVec_ofReal (M : ℕ) (w : Fin (M + 1) → ℝ) (k : ℤ) :
    zeroExtendVec (fun j ↦ (w j : ℂ)) k = (zeroExtendReal M w k : ℂ) := by
  simp only [zeroExtendVec_apply, zeroExtendReal_apply]; split_ifs <;> simp

/-- Additivity of `zeroExtendReal`. -/
theorem zeroExtendReal_add (M : ℕ) (w₁ w₂ : Fin (M + 1) → ℝ) (k : ℤ) :
    zeroExtendReal M (fun j ↦ w₁ j + w₂ j) k =
      zeroExtendReal M w₁ k + zeroExtendReal M w₂ k := by
  simp only [zeroExtendReal_apply]; split_ifs <;> ring

/-- Real five-point second difference on mesh size `1 / M`. -/
noncomputable def d2Real (M : ℕ) (w : Fin (M + 1) → ℝ) (i : Fin (M + 1)) : ℝ :=
  (zeroExtendReal M w ((i : ℤ) + 1) - 2 * w i + zeroExtendReal M w ((i : ℤ) - 1)) *
    (M : ℝ) ^ 2
theorem d2Real_def (M : ℕ) (w : Fin (M + 1) → ℝ) (i : Fin (M + 1)) : d2Real M w i =
    (zeroExtendReal M w ((i : ℤ) + 1) - 2 * w i + zeroExtendReal M w ((i : ℤ) - 1)) *
      (M : ℝ) ^ 2 := by rfl
@[simp, grind =] theorem d2Real_apply (M : ℕ) (w : Fin (M + 1) → ℝ) (i : Fin (M + 1)) :
    d2Real M w i = (zeroExtendReal M w ((i : ℤ) + 1) - 2 * w i +
      zeroExtendReal M w ((i : ℤ) - 1)) * (M : ℝ) ^ 2 := by rfl

/-- Real five-point third difference on mesh size `1 / M`. -/
noncomputable def d3Real (M : ℕ) (w : Fin (M + 1) → ℝ) (i : Fin (M + 1)) : ℝ :=
  (zeroExtendReal M w ((i : ℤ) + 2) / 2 - zeroExtendReal M w ((i : ℤ) + 1) +
    zeroExtendReal M w ((i : ℤ) - 1) - zeroExtendReal M w ((i : ℤ) - 2) / 2) * (M : ℝ) ^ 3
theorem d3Real_def (M : ℕ) (w : Fin (M + 1) → ℝ) (i : Fin (M + 1)) : d3Real M w i =
    (zeroExtendReal M w ((i : ℤ) + 2) / 2 - zeroExtendReal M w ((i : ℤ) + 1) +
      zeroExtendReal M w ((i : ℤ) - 1) - zeroExtendReal M w ((i : ℤ) - 2) / 2) *
        (M : ℝ) ^ 3 := by rfl
@[simp, grind =] theorem d3Real_apply (M : ℕ) (w : Fin (M + 1) → ℝ) (i : Fin (M + 1)) :
    d3Real M w i = (zeroExtendReal M w ((i : ℤ) + 2) / 2 - zeroExtendReal M w ((i : ℤ) + 1) +
      zeroExtendReal M w ((i : ℤ) - 1) - zeroExtendReal M w ((i : ℤ) - 2) / 2) *
        (M : ℝ) ^ 3 := by rfl

/-- Additivity of `d2Real`. -/
theorem d2Real_add (M : ℕ) (w₁ w₂ : Fin (M + 1) → ℝ) (i : Fin (M + 1)) :
    d2Real M (fun j ↦ w₁ j + w₂ j) i = d2Real M w₁ i + d2Real M w₂ i := by
  simp only [d2Real_apply, zeroExtendReal_add]; ring

/-- Additivity of `d3Real`. -/
theorem d3Real_add (M : ℕ) (w₁ w₂ : Fin (M + 1) → ℝ) (i : Fin (M + 1)) :
    d3Real M (fun j ↦ w₁ j + w₂ j) i = d3Real M w₁ i + d3Real M w₂ i := by
  simp only [d3Real_apply, zeroExtendReal_add]; ring

/-- Matrix multiplication by `matD2 M (1 / M)` on real vectors coincides with `d2Real`. -/
theorem fdSecond_ofReal_one_div (M : ℕ) (w : Fin (M + 1) → ℝ) (i : Fin (M + 1)) :
    ((matD2 M (1 / (M : ℝ))).map Complex.ofReal *ᵥ (fun j ↦ (w j : ℂ))) i =
      (d2Real M w i : ℂ) := by
  rw [matD2_mulVec_eq_fdSecond, fdSecond_apply, zeroExtendVec_coe]
  simp only [zeroExtendVec_ofReal, d2Real_apply, one_div, Complex.ofReal_inv, inv_pow,
    div_inv_eq_mul]
  push_cast; ring

/-- Matrix multiplication by `matD3 M (1 / M)` on real vectors coincides with `d3Real`. -/
theorem fdThird_ofReal_one_div (M : ℕ) (w : Fin (M + 1) → ℝ) (i : Fin (M + 1)) :
    ((matD3 M (1 / (M : ℝ))).map Complex.ofReal *ᵥ (fun j ↦ (w j : ℂ))) i =
      (d3Real M w i : ℂ) := by
  rw [matD3_mulVec_eq_fdThird, fdThird_apply]
  simp only [zeroExtendVec_ofReal, d3Real_apply, one_div, Complex.ofReal_inv, inv_pow,
    div_inv_eq_mul]
  push_cast; ring

/-- Coordinate formula for `(litA)ᴴ *ᵥ w` on a real vector `w`. -/
theorem litA_conjTranspose_ofReal_mulVec (M : ℕ) (χ γ : ℝ) (w : Fin (M + 1) → ℝ)
    (i : Fin (M + 1)) :
    ((litA M χ γ)ᴴ *ᵥ (fun j ↦ (w j : ℂ))) i =
      (w i : ℂ) + Complex.I * ((γ * d2Real M w i - χ * d3Real M w i : ℝ) : ℂ) := by
  rw [litA_conjTranspose]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, fdSecond_ofReal_one_div,
    fdThird_ofReal_one_div]
  push_cast; ring

/-- Triangle-inequality coordinate bound on `‖((litA)ᴴ *ᵥ w) i‖` for real `w`. -/
theorem norm_litA_conjTranspose_ofReal_le (M : ℕ) (χ γ : ℝ) (w : Fin (M + 1) → ℝ)
    (i : Fin (M + 1)) :
    ‖((litA M χ γ)ᴴ *ᵥ (fun j ↦ (w j : ℂ))) i‖ ≤
      |w i| + |γ * d2Real M w i - χ * d3Real M w i| := by
  rw [litA_conjTranspose_ofReal_mulVec]
  calc ‖(w i : ℂ) + Complex.I * ((γ * d2Real M w i - χ * d3Real M w i : ℝ) : ℂ)‖
      ≤ ‖(w i : ℂ)‖ + ‖Complex.I * ((γ * d2Real M w i - χ * d3Real M w i : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ = |w i| + |γ * d2Real M w i - χ * d3Real M w i| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]

/-- Vanishing imaginary part of `⟨matD *ᵥ u, v⟩` on real vectors `u, v`. -/
theorem discreteInner_matD_ofReal_im_zero (M : ℕ) (h : ℝ) (u v : Fin (M + 1) → ℝ) :
    (discreteInner ((matD M h).map Complex.ofReal *ᵥ (fun j ↦ (u j : ℂ)))
      (fun j ↦ (v j : ℂ))).im = 0 := by
  have hreal : ∀ i : Fin (M + 1),
      ((matD M h).map Complex.ofReal *ᵥ (fun j ↦ (u j : ℂ))) i = (((matD M h *ᵥ u) i : ℝ) : ℂ) :=
    fun i ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum,
        Complex.ofReal_mul]
  simp only [discreteInner_apply, hreal, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_im]

/-- Interior second finite difference of `testH` for `1 ≤ j ≤ M - 1`. -/
theorem d2Real_testH_eq (M : ℕ) (hM : 1 ≤ M) (rM : ℝ) (j : Fin (M + 1))
    (hj1 : 1 ≤ (j : ℕ)) (hjM : (j : ℕ) ≤ M - 1) :
    let a₂ : ℝ := -9 + 9 * rM - 4 * (M : ℝ) + 2 * (M : ℝ) * rM
    let a₃ : ℝ := 6 - 6 * rM + 2 * (M : ℝ) - 2 * (M : ℝ) * rM
    d2Real M (fun k ↦ testH M rM k) j = 2 * a₂ + 6 * a₃ * ((j : ℝ) / (M : ℝ)) := by
  have hMne : (M : ℝ) ≠ 0 := by positivity
  have hpz : (j : ℤ) + 1 = (((j : ℕ) + 1 : ℕ) : ℤ) := by omega
  have hmz : (j : ℤ) - 1 = (((j : ℕ) - 1 : ℕ) : ℤ) := by omega
  have hp : zeroExtendReal M (fun k ↦ testH M rM k) ((j : ℤ) + 1) =
      testH M rM ((j : ℕ) + 1) := by
    rw [hpz, zeroExtendReal_of_nat _ _ (by omega)]
  have hm : zeroExtendReal M (fun k ↦ testH M rM k) ((j : ℤ) - 1) =
      testH M rM ((j : ℕ) - 1) := by
    rw [hmz, zeroExtendReal_of_nat _ _ (by omega)]
  rw [d2Real_apply, hp, hm, testH_eq_poly, testH_eq_poly, testH_eq_poly]
  have hcast_p : (((j : ℕ) + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  have hcast_m : (((j : ℕ) - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1]; push_cast; ring
  dsimp only; rw [hcast_p, hcast_m]; field_simp [hMne]; ring

/-- Interior second finite difference of the geometric mode `k ↦ r ^ k` for `1 ≤ j ≤ M - 1`. -/
theorem d2Real_geom_eq (M : ℕ) (r : ℝ) (j : Fin (M + 1))
    (hj1 : 1 ≤ (j : ℕ)) (hjM : (j : ℕ) ≤ M - 1) :
    d2Real M (fun k ↦ r ^ (k : ℕ)) j = r ^ ((j : ℕ) - 1) * (r - 1) ^ 2 * (M : ℝ) ^ 2 := by
  have hpz : (j : ℤ) + 1 = (((j : ℕ) + 1 : ℕ) : ℤ) := by omega
  have hmz : (j : ℤ) - 1 = (((j : ℕ) - 1 : ℕ) : ℤ) := by omega
  have hp : zeroExtendReal M (fun k ↦ r ^ (k : ℕ)) ((j : ℤ) + 1) = r ^ ((j : ℕ) + 1) := by
    rw [hpz, zeroExtendReal_of_nat _ _ (by omega)]
  have hm : zeroExtendReal M (fun k ↦ r ^ (k : ℕ)) ((j : ℤ) - 1) = r ^ ((j : ℕ) - 1) := by
    rw [hmz, zeroExtendReal_of_nat _ _ (by omega)]
  rw [d2Real_apply, hp, hm]
  have hpowj : r ^ (j : ℕ) = r ^ ((j : ℕ) - 1) * r := by
    nth_rw 1 [show (j : ℕ) = ((j : ℕ) - 1) + 1 by omega]
    rw [pow_succ]
  have hpowj1 : r ^ ((j : ℕ) + 1) = r ^ ((j : ℕ) - 1) * r ^ 2 := by
    rw [show (j : ℕ) + 1 = ((j : ℕ) - 1) + 2 by omega, pow_add]
  rw [hpowj, hpowj1]; ring

/-- Interior third finite difference of `testH` for `2 ≤ j ≤ M - 2`. -/
theorem d3Real_testH_eq (M : ℕ) (hM : 4 ≤ M) (rM : ℝ) (j : Fin (M + 1))
    (hj2 : 2 ≤ (j : ℕ)) (hjM : (j : ℕ) ≤ M - 2) :
    let a₃ : ℝ := 6 - 6 * rM + 2 * (M : ℝ) - 2 * (M : ℝ) * rM
    d3Real M (fun k ↦ testH M rM k) j = 6 * a₃ := by
  have hMne : (M : ℝ) ≠ 0 := by positivity
  have hp2z : (j : ℤ) + 2 = (((j : ℕ) + 2 : ℕ) : ℤ) := by omega
  have hp1z : (j : ℤ) + 1 = (((j : ℕ) + 1 : ℕ) : ℤ) := by omega
  have hm1z : (j : ℤ) - 1 = (((j : ℕ) - 1 : ℕ) : ℤ) := by omega
  have hm2z : (j : ℤ) - 2 = (((j : ℕ) - 2 : ℕ) : ℤ) := by omega
  have hp2 : zeroExtendReal M (fun k ↦ testH M rM k) ((j : ℤ) + 2) =
      testH M rM ((j : ℕ) + 2) := by rw [hp2z, zeroExtendReal_of_nat _ _ (by omega)]
  have hp1 : zeroExtendReal M (fun k ↦ testH M rM k) ((j : ℤ) + 1) =
      testH M rM ((j : ℕ) + 1) := by rw [hp1z, zeroExtendReal_of_nat _ _ (by omega)]
  have hm1 : zeroExtendReal M (fun k ↦ testH M rM k) ((j : ℤ) - 1) =
      testH M rM ((j : ℕ) - 1) := by rw [hm1z, zeroExtendReal_of_nat _ _ (by omega)]
  have hm2 : zeroExtendReal M (fun k ↦ testH M rM k) ((j : ℤ) - 2) =
      testH M rM ((j : ℕ) - 2) := by rw [hm2z, zeroExtendReal_of_nat _ _ (by omega)]
  rw [d3Real_apply, hp2, hp1, hm1, hm2, testH_eq_poly, testH_eq_poly, testH_eq_poly, testH_eq_poly]
  have hc_p2 : (((j : ℕ) + 2 : ℕ) : ℝ) = (j : ℝ) + 2 := by push_cast; ring
  have hc_p1 : (((j : ℕ) + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  have hc_m1 : (((j : ℕ) - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hc_m2 : (((j : ℕ) - 2 : ℕ) : ℝ) = (j : ℝ) - 2 := by rw [Nat.cast_sub hj2]; push_cast; ring
  dsimp only; rw [hc_p2, hc_p1, hc_m1, hc_m2]; field_simp [hMne]; ring

/-- Interior third finite difference of the geometric mode `k ↦ r ^ k` for `2 ≤ j ≤ M - 2`. -/
theorem d3Real_geom_eq (M : ℕ) (r : ℝ) (j : Fin (M + 1))
    (hj2 : 2 ≤ (j : ℕ)) (hjM : (j : ℕ) ≤ M - 2) :
    d3Real M (fun k ↦ r ^ (k : ℕ)) j =
      r ^ ((j : ℕ) - 2) * ((r ^ 4 - 2 * r ^ 3 + 2 * r - 1) / 2) * (M : ℝ) ^ 3 := by
  have hp2z : (j : ℤ) + 2 = (((j : ℕ) + 2 : ℕ) : ℤ) := by omega
  have hp1z : (j : ℤ) + 1 = (((j : ℕ) + 1 : ℕ) : ℤ) := by omega
  have hm1z : (j : ℤ) - 1 = (((j : ℕ) - 1 : ℕ) : ℤ) := by omega
  have hm2z : (j : ℤ) - 2 = (((j : ℕ) - 2 : ℕ) : ℤ) := by omega
  have hp2 : zeroExtendReal M (fun k ↦ r ^ (k : ℕ)) ((j : ℤ) + 2) = r ^ ((j : ℕ) + 2) := by
    rw [hp2z, zeroExtendReal_of_nat _ _ (by omega)]
  have hp1 : zeroExtendReal M (fun k ↦ r ^ (k : ℕ)) ((j : ℤ) + 1) = r ^ ((j : ℕ) + 1) := by
    rw [hp1z, zeroExtendReal_of_nat _ _ (by omega)]
  have hm1 : zeroExtendReal M (fun k ↦ r ^ (k : ℕ)) ((j : ℤ) - 1) = r ^ ((j : ℕ) - 1) := by
    rw [hm1z, zeroExtendReal_of_nat _ _ (by omega)]
  have hm2 : zeroExtendReal M (fun k ↦ r ^ (k : ℕ)) ((j : ℤ) - 2) = r ^ ((j : ℕ) - 2) := by
    rw [hm2z, zeroExtendReal_of_nat _ _ (by omega)]
  rw [d3Real_apply, hp2, hp1, hm1, hm2]
  have e4 : (j : ℕ) + 2 = ((j : ℕ) - 2) + 4 := by omega
  have e3 : (j : ℕ) + 1 = ((j : ℕ) - 2) + 3 := by omega
  have e1 : (j : ℕ) - 1 = ((j : ℕ) - 2) + 1 := by omega
  rw [e4, e3, e1, pow_add, pow_add, pow_succ]; ring

end MovingMeshSetup

end Papers.arxiv_2406_18793
