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

/-!
# Discrete L² Stability Disproofs and Sharp Repairs (`arXiv:2406.18793`)

Counterexample to homogeneous discrete `L²` stability under nonzero forcing (`\label{esq_num}`,
Section 6.3), together with sharp discrete `L²` stability repairs: exact norm conservation for
stationary domains, fixed-mesh inhomogeneous/homogeneous bounds for `IsCrankNicolsonStep`, and
mesh-independent CFL-governed exponential bounds for the midpoint-drift Crank–Nicolson scheme
`IsMidpointDriftCNStep`, verified under standard Lean axioms. (The moving-mesh disproof of
`\label{esq_num}` is proved in `NumericalInstability`.)
-/

public section
namespace Papers.arxiv_2406_18793
open scoped Matrix

section StabilityDisproofsAndRepairs
variable {α β : ℝ → ℝ} {M : ℕ} {dxStep dtStep χ γ t : ℝ}

/-- Neither `IsCrankNicolsonStep` nor `IsLiteralEsqNumStep` admits a homogeneous `L²` bound when
`uCurr = 0` and the forcing `JMid ≠ 0`. -/
theorem not_homogeneous_l2_bound_of_nonzero_forcing (hdt : 0 < dtStep)
    {uNext JMid : Fin (M + 1) → ℂ} (hJ : JMid ≠ 0) :
    (IsCrankNicolsonStep α β M dxStep dtStep χ γ t 0 uNext JMid →
        0 < discreteL2Sq uNext ∧
          ¬ ∃ C : ℝ, discreteL2Sq uNext ≤ C * discreteL2Sq (0 : Fin (M + 1) → ℂ)) ∧
      (IsLiteralEsqNumStep α β M dxStep dtStep χ γ t 0 uNext JMid →
        0 < discreteL2Sq uNext ∧
          ¬ ∃ C : ℝ, discreteL2Sq uNext ≤ C * discreteL2Sq (0 : Fin (M + 1) → ℂ)) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hJ
  have hpos : ∀ {v : Fin (M + 1) → ℂ}, v ≠ 0 →
      0 < discreteL2Sq v ∧ ¬ ∃ C : ℝ, discreteL2Sq v ≤ C * discreteL2Sq (0 : Fin (M + 1) → ℂ) :=
    fun {v} hv ↦ ⟨lt_of_le_of_ne (discreteL2Sq_nonneg _)
      (Ne.symm (mt discreteL2Sq_eq_zero_iff.1 hv)),
      fun ⟨C, hC⟩ ↦ by
        have hC' : discreteL2Sq v ≤ 0 := by simpa only [discreteL2Sq_zero, mul_zero] using hC
        have h0 : discreteL2Sq v = 0 := le_antisymm hC' (discreteL2Sq_nonneg _)
        exact hv (discreteL2Sq_eq_zero_iff.1 h0)⟩
  refine ⟨fun hcn ↦ hpos fun h0 ↦ ?_, fun hlit ↦ hpos fun h0 ↦ ?_⟩
  · rw [isCrankNicolsonStep_iff] at hcn
    have eqj := hcn j; subst h0
    have hz : zeroExtendVec (0 : Fin (M + 1) → ℂ) = 0 := by ext k; simp [zeroExtendVec_apply]
    have hm : midpointVec (0 : Fin (M + 1) → ℂ) 0 = 0 := by ext; simp
    simp only [hm, fdThird_apply, fdSecond_apply, fdCenter_apply, fdPlus_apply, fdMinus_apply, hz,
      cubicVec_apply, Pi.zero_apply, sub_zero, zero_div, mul_zero, add_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.ofReal_zero] at eqj
    exact mul_ne_zero Complex.I_ne_zero hj eqj.symm
  · rw [isLiteralEsqNumStep_iff] at hlit
    have eqj := congrArg (fun v ↦ v j) hlit; subst h0
    simp only [Matrix.mulVec_zero, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul, midpointVec_apply, add_zero, zero_div, cubicVec_apply, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.ofReal_zero, mul_zero,
      sub_zero, zero_add] at eqj
    have h2dt : ((2 * dtStep : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    exact hj ((mul_eq_zero.1 eqj.symm).resolve_left h2dt)

private lemma discreteL2Sq_sub_eq_two_dtStep_im (α β : ℝ → ℝ) (M : ℕ)
    (dxStep dtStep χ γ t : ℝ) (hdt : dtStep ≠ 0) {uCurr uNext W : Fin (M + 1) → ℂ}
    (hstep : ∀ j : Fin (M + 1), Complex.I * ((uNext j - uCurr j) / (dtStep : ℂ)) +
        Complex.I * (χ : ℂ) * (((widthInv α β t) ^ 3 : ℝ) : ℂ) *
          fdThird dxStep (midpointVec uNext uCurr) j +
        (γ : ℂ) * (((widthInv α β t) ^ 2 : ℝ) : ℂ) *
          fdSecond dxStep (midpointVec uNext uCurr) j -
        cubicVec (midpointVec uNext uCurr) j = W j) :
    discreteL2Sq uNext - discreteL2Sq uCurr =
      2 * dtStep * (discreteInner W (midpointVec uNext uCurr)).im := by
  set m := midpointVec uNext uCurr
  have htime : (discreteInner (fun j ↦ Complex.I * ((uNext j - uCurr j) / (dtStep : ℂ))) m).im =
      (discreteL2Sq uNext - discreteL2Sq uCurr) / (2 * dtStep) := by
    simp only [discreteInner_apply, discreteL2Sq_apply, ← Finset.sum_sub_distrib, Finset.sum_div,
      Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpt : ((uNext j - uCurr j) * star (m j)).re = (‖uNext j‖ ^ 2 - ‖uCurr j‖ ^ 2) / 2 := by
      simp only [m, midpointVec_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.star_def, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re,
        Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re,
        Complex.add_im]; ring
    have him : (Complex.I * ((uNext j - uCurr j) / (dtStep : ℂ)) * star (m j)).im =
        (dtStep⁻¹) * ((uNext j - uCurr j) * star (m j)).re := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, show Complex.I * ((uNext j - uCurr j) *
          ((dtStep⁻¹ : ℝ) : ℂ)) * star (m j) =
          ((dtStep⁻¹ : ℝ) : ℂ) * (Complex.I * ((uNext j - uCurr j) * star (m j))) by ring,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.I_mul_im]
    rw [him, hpt]; ring
  have hd3_im : (discreteInner (fun j ↦ Complex.I * (χ : ℂ) * (((widthInv α β t) ^ 3 : ℝ) : ℂ) *
      fdThird dxStep m j) m).im = 0 := by
    have hD3 : ((matD3 M dxStep).map Complex.ofReal)ᴴ = -(matD3 M dxStep).map Complex.ofReal := by
      ext r s; have h := congrArg (fun A ↦ A r s) (matD3_transpose M dxStep)
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.neg_apply, Complex.star_def,
        h, Complex.ofReal_neg, map_neg, Complex.conj_ofReal]
    have hre0 := (discreteInner_skewHermitian_re_zero hD3 m).1
    rw [matD3_mulVec_eq_fdThird] at hre0
    have hpull : discreteInner (fun j ↦ Complex.I * (χ : ℂ) * (((widthInv α β t) ^ 3 : ℝ) : ℂ) *
        fdThird dxStep m j) m =
        Complex.I * ((χ * (widthInv α β t) ^ 3 : ℝ) : ℂ) * discreteInner (fdThird dxStep m) m := by
      simp only [discreteInner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; ring
    rw [hpull, mul_assoc, Complex.I_mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hre0, mul_zero]
  have hd2_im : (discreteInner (fun j ↦ (γ : ℂ) * (((widthInv α β t) ^ 2 : ℝ) : ℂ) *
      fdSecond dxStep m j) m).im = 0 := by
    have hD2 : ((matD2 M dxStep).map Complex.ofReal)ᴴ = (matD2 M dxStep).map Complex.ofReal := by
      ext r s; have h := congrArg (fun A ↦ A r s) (matD2_transpose M dxStep)
      simp only [Matrix.transpose_apply] at h
      simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
        Complex.conj_ofReal, h]
    have hsymm : discreteInner (fdSecond dxStep m) m = star (discreteInner (fdSecond dxStep m) m) :=
      by rw [← matD2_mulVec_eq_fdSecond, star_discreteInner, discreteInner_mulVec_left, hD2]
    have him0 : (discreteInner (fdSecond dxStep m) m).im = 0 := by
      have := congrArg Complex.im hsymm
      simp only [Complex.star_def, Complex.conj_im] at this; linarith
    have hpull : discreteInner (fun j ↦ (γ : ℂ) * (((widthInv α β t) ^ 2 : ℝ) : ℂ) *
        fdSecond dxStep m j) m =
        ((γ * (widthInv α β t) ^ 2 : ℝ) : ℂ) * discreteInner (fdSecond dxStep m) m := by
      simp only [discreteInner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; ring
    rw [hpull, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him0,
      mul_zero]
  have hcub_im : (discreteInner (cubicVec m) m).im = 0 := by
    rw [discreteInner_apply, Complex.im_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [cubicVec_apply, mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul, Complex.ofReal_im]
  have hW : discreteInner W m =
      discreteInner (fun j ↦ Complex.I * ((uNext j - uCurr j) / (dtStep : ℂ))) m +
      discreteInner (fun j ↦ Complex.I * (χ : ℂ) * (((widthInv α β t) ^ 3 : ℝ) : ℂ) *
        fdThird dxStep m j) m +
      discreteInner (fun j ↦ (γ : ℂ) * (((widthInv α β t) ^ 2 : ℝ) : ℂ) *
        fdSecond dxStep m j) m -
      discreteInner (cubicVec m) m := by
    simp only [discreteInner_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← hstep j]; ring
  have himW := congrArg Complex.im hW
  simp only [Complex.sub_im, Complex.add_im, htime, hd3_im, hd2_im, hcub_im, add_zero,
    sub_zero] at himW
  rw [himW]; field_simp [hdt]

/-- Exact discrete `L²` norm conservation for stationary domains (`coeffI = 0`) and zero forcing. -/
theorem discreteL2Sq_eq_of_isCrankNicolsonStep_stationary (hdt : dtStep ≠ 0)
    (hI : ∀ j : Fin (M + 1), coeffI α β ((j : ℕ) * dxStep) t = 0)
    {uCurr uNext : Fin (M + 1) → ℂ}
    (hstep : IsCrankNicolsonStep α β M dxStep dtStep χ γ t uCurr uNext 0) :
    discreteL2Sq uNext = discreteL2Sq uCurr := by
  rw [isCrankNicolsonStep_iff] at hstep
  have hsub := discreteL2Sq_sub_eq_two_dtStep_im α β M dxStep dtStep χ γ t hdt (W := 0) fun j ↦ by
    have hj := hstep j; rw [hI j, zero_mul, add_zero, Pi.zero_apply, mul_zero] at hj; exact hj
  simp only [discreteInner_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, Complex.zero_im,
    mul_zero] at hsub; linarith

private lemma sum_norm_sq_zeroExtend_shift_le (u : Fin (M + 1) → ℂ) (δ : ℤ) :
    ∑ j : Fin (M + 1), ‖zeroExtendVec u ((j : ℤ) + δ)‖ ^ 2 ≤ discreteL2Sq u := by
  have h1 : ∀ k : ℤ, ‖zeroExtendVec u k‖ ^ 2 =
      ∑ i : Fin (M + 1), if (i : ℤ) = k then ‖u i‖ ^ 2 else 0 := fun k ↦ by
    rw [zeroExtendVec_apply]; split_ifs with hk
    · let i₀ : Fin (M + 1) := ⟨k.toNat, by omega⟩
      have hi : ∀ i : Fin (M + 1), ((i : ℤ) = k) ↔ i = i₀ := fun i ↦
        ⟨fun h ↦ Fin.ext (by have hk0 := Int.toNat_of_nonneg hk.1; change (i : ℕ) = k.toNat; omega),
         fun h ↦ by subst h; exact Int.toNat_of_nonneg hk.1⟩
      simp only [hi, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
    · simp only [norm_zero, sq, zero_mul]
      refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
      split_ifs with h; · exact (hk ⟨by omega, by omega⟩).elim
      · rfl
  simp_rw [h1]; rw [Finset.sum_comm, discreteL2Sq_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hmem : 0 ≤ (i : ℤ) - δ ∧ (i : ℤ) - δ ≤ M
  · let j₀ : Fin (M + 1) := ⟨((i : ℤ) - δ).toNat, by omega⟩
    have hj₀ : (j₀ : ℤ) = (i : ℤ) - δ := Int.toNat_of_nonneg hmem.1
    have hj : ∀ j : Fin (M + 1), ((i : ℤ) = (j : ℤ) + δ) ↔ j = j₀ := fun j ↦
      ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by subst h; omega⟩
    simp only [hj, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; exact le_rfl
  · refine le_trans (le_of_eq (Finset.sum_eq_zero fun j _ ↦ ?_)) (sq_nonneg _)
    split_ifs with h; · exact (hmem ⟨by omega, by omega⟩).elim
    · rfl

private lemma discreteL2Sq_fdCenter_le (hdx : 0 < dxStep) (u : Fin (M + 1) → ℂ) :
    discreteL2Sq (fdCenter dxStep u) ≤ (1 / dxStep ^ 2) * discreteL2Sq u := by
  have hpt : ∀ j : Fin (M + 1), ‖fdCenter dxStep u j‖ ^ 2 ≤
      (‖zeroExtendVec u ((j : ℤ) + 1)‖ ^ 2 + ‖zeroExtendVec u ((j : ℤ) + (-1))‖ ^ 2) /
        (2 * dxStep ^ 2) := fun j ↦ by
    have hc : fdCenter dxStep u j =
        (zeroExtendVec u ((j : ℤ) + 1) - zeroExtendVec u ((j : ℤ) - 1)) /
          ((2 * dxStep : ℝ) : ℂ) := by
      simp only [fdCenter_apply, fdPlus_apply, fdMinus_apply, zeroExtendVec_coe, ← add_div]
      push_cast; field_simp [Complex.ofReal_ne_zero.2 hdx.ne']; ring
    rw [hc, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), div_pow]
    have htri : ‖zeroExtendVec u ((j : ℤ) + 1) - zeroExtendVec u ((j : ℤ) + (-1))‖ ≤
        ‖zeroExtendVec u ((j : ℤ) + 1)‖ + ‖zeroExtendVec u ((j : ℤ) + (-1))‖ := by
      simpa only [← sub_eq_add_neg] using
        norm_sub_le (zeroExtendVec u ((j : ℤ) + 1)) (zeroExtendVec u ((j : ℤ) - 1))
    have hsq : ‖zeroExtendVec u ((j : ℤ) + 1) - zeroExtendVec u ((j : ℤ) - 1)‖ ^ 2 ≤
        2 * (‖zeroExtendVec u ((j : ℤ) + 1)‖ ^ 2 + ‖zeroExtendVec u ((j : ℤ) + (-1))‖ ^ 2) := by
      rw [sub_eq_add_neg (j : ℤ) 1]
      nlinarith [htri,
        norm_nonneg (zeroExtendVec u ((j : ℤ) + 1) - zeroExtendVec u ((j : ℤ) + (-1))),
        sq_nonneg (‖zeroExtendVec u ((j : ℤ) + 1)‖ - ‖zeroExtendVec u ((j : ℤ) + (-1))‖)]
    calc _ ≤ 2 * (‖zeroExtendVec u ((j : ℤ) + 1)‖ ^ 2 + ‖zeroExtendVec u ((j : ℤ) + (-1))‖ ^ 2) /
            (4 * dxStep ^ 2) := by rw [show (2 * dxStep) ^ 2 = 4 * dxStep ^ 2 by ring]; gcongr
      _ = _ := by ring
  calc discreteL2Sq (fdCenter dxStep u)
      = ∑ j : Fin (M + 1), ‖fdCenter dxStep u j‖ ^ 2 := discreteL2Sq_apply _
    _ ≤ ∑ j : Fin (M + 1), (‖zeroExtendVec u ((j : ℤ) + 1)‖ ^ 2 +
          ‖zeroExtendVec u ((j : ℤ) + (-1))‖ ^ 2) / (2 * dxStep ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ hpt j
    _ = ((∑ j : Fin (M + 1), ‖zeroExtendVec u ((j : ℤ) + 1)‖ ^ 2) +
          (∑ j : Fin (M + 1), ‖zeroExtendVec u ((j : ℤ) + (-1))‖ ^ 2)) / (2 * dxStep ^ 2) := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ (discreteL2Sq u + discreteL2Sq u) / (2 * dxStep ^ 2) := by
        gcongr <;> exact sum_norm_sq_zeroExtend_shift_le u _
    _ = (1 / dxStep ^ 2) * discreteL2Sq u := by ring

/-- Grid-uniform upper bound on `|coeffL α β (j Δx, t)|` over `j ∈ {0, ..., M}` (`Δx ≥ 0`). -/
noncomputable def driftGridBound (α β : ℝ → ℝ) (M : ℕ) (dxStep t : ℝ) : ℝ :=
  (|deriv α t| + (M : ℝ) * dxStep * |deriv β t - deriv α t|) * |widthInv α β t|
theorem driftGridBound_def (α β : ℝ → ℝ) (M : ℕ) (dxStep t : ℝ) :
    driftGridBound α β M dxStep t =
      (|deriv α t| + (M : ℝ) * dxStep * |deriv β t - deriv α t|) * |widthInv α β t| := by rfl
@[simp, grind =] theorem driftGridBound_apply (α β : ℝ → ℝ) (M : ℕ) (dxStep t : ℝ) :
    driftGridBound α β M dxStep t =
      (|deriv α t| + (M : ℝ) * dxStep * |deriv β t - deriv α t|) * |widthInv α β t| := by rfl

/-- Fixed-mesh inhomogeneous discrete `L²` bound for `IsCrankNicolsonStep`. -/
theorem discreteL2Sq_le_of_isCrankNicolsonStep_inhomog (hdx : 0 < dxStep) (hdt : 0 < dtStep)
    {uCurr uNext JMid : Fin (M + 1) → ℂ}
    (hstep : IsCrankNicolsonStep α β M dxStep dtStep χ γ t uCurr uNext JMid) :
    discreteL2Sq uNext ≤
      (3 + 4 * dtStep ^ 2 * driftGridBound α β M dxStep t ^ 2 / dxStep ^ 2) * discreteL2Sq uCurr +
        4 * dtStep ^ 2 * discreteL2Sq JMid := by
  rw [isCrankNicolsonStep_iff] at hstep
  set W : Fin (M + 1) → ℂ := fun j ↦
    Complex.I * JMid j - coeffI α β ((j : ℕ) * dxStep) t * fdCenter dxStep uCurr j
  have hid := discreteL2Sq_sub_eq_two_dtStep_im α β M dxStep dtStep χ γ t hdt.ne'
    (uCurr := uCurr) (uNext := uNext) (W := W) fun j ↦ by
      dsimp only [W]; linear_combination hstep j
  have hsumW : 2 * dtStep * (discreteInner W (midpointVec uNext uCurr)).im ≤
      (1 / 2) * discreteL2Sq uNext + (1 / 2) * discreteL2Sq uCurr +
        dtStep ^ 2 * discreteL2Sq W := by
    rw [discreteInner_apply, Complex.im_sum, Finset.mul_sum, discreteL2Sq_apply,
      discreteL2Sq_apply, discreteL2Sq_apply, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : (W j * star (midpointVec uNext uCurr j)).im ≤
        ‖W j‖ * ((‖uNext j‖ + ‖uCurr j‖) / 2) := by
      calc _ ≤ ‖W j * star (midpointVec uNext uCurr j)‖ := Complex.im_le_norm _
        _ = ‖W j‖ * ‖(uNext j + uCurr j) / 2‖ := by rw [norm_mul, norm_star, midpointVec_apply]
        _ ≤ _ := by gcongr; rw [norm_div, Complex.norm_ofNat]; gcongr; exact norm_add_le _ _
    nlinarith [h1, sq_nonneg (‖uNext j‖ - dtStep * ‖W j‖), sq_nonneg (‖uCurr j‖ - dtStep * ‖W j‖)]
  have hW_sq : discreteL2Sq W ≤ 2 * discreteL2Sq JMid +
      2 * (driftGridBound α β M dxStep t ^ 2 * discreteL2Sq (fdCenter dxStep uCurr)) := by
    rw [discreteL2Sq_apply, discreteL2Sq_apply, discreteL2Sq_apply, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj_le : ((j : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.le_of_lt_succ j.2
    have hL : |coeffL α β ((j : ℕ) * dxStep) t| ≤ driftGridBound α β M dxStep t := by
      rw [coeffL_apply, driftGridBound_apply, show -deriv α t * widthInv α β t -
          (j : ℕ) * dxStep * (deriv β t - deriv α t) * widthInv α β t =
          (-deriv α t - (j : ℕ) * dxStep * (deriv β t - deriv α t)) * widthInv α β t by ring,
        abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc _ ≤ |-deriv α t| + |(j : ℕ) * dxStep * (deriv β t - deriv α t)| := abs_sub _ _
        _ = |deriv α t| + ((j : ℕ) : ℝ) * dxStep * |deriv β t - deriv α t| := by
            simp only [abs_neg, abs_mul, Nat.abs_cast, abs_of_pos hdx]
        _ ≤ _ := by gcongr
    have hW_norm : ‖W j‖ ≤ ‖JMid j‖ + driftGridBound α β M dxStep t *
        ‖fdCenter dxStep uCurr j‖ := by
      calc ‖W j‖ ≤ ‖Complex.I * JMid j‖ +
              ‖coeffI α β ((j : ℕ) * dxStep) t * fdCenter dxStep uCurr j‖ := norm_sub_le _ _
        _ = ‖JMid j‖ + |coeffL α β ((j : ℕ) * dxStep) t| * ‖fdCenter dxStep uCurr j‖ := by
            rw [norm_mul, Complex.norm_I, one_mul, norm_mul, norm_coeffI]
        _ ≤ _ := by gcongr
    nlinarith [hW_norm, norm_nonneg (W j),
      sq_nonneg (‖JMid j‖ - driftGridBound α β M dxStep t * ‖fdCenter dxStep uCurr j‖)]
  have hcomb : driftGridBound α β M dxStep t ^ 2 * discreteL2Sq (fdCenter dxStep uCurr) ≤
      (driftGridBound α β M dxStep t ^ 2 / dxStep ^ 2) * discreteL2Sq uCurr := by
    calc _ ≤ driftGridBound α β M dxStep t ^ 2 * ((1 / dxStep ^ 2) * discreteL2Sq uCurr) :=
          mul_le_mul_of_nonneg_left (discreteL2Sq_fdCenter_le hdx uCurr) (sq_nonneg _)
      _ = _ := by ring
  have hdt2 : dtStep ^ 2 * discreteL2Sq W ≤ dtStep ^ 2 * (2 * discreteL2Sq JMid +
      2 * ((driftGridBound α β M dxStep t ^ 2 / dxStep ^ 2) * discreteL2Sq uCurr)) :=
    mul_le_mul_of_nonneg_left (hW_sq.trans (by gcongr)) (sq_nonneg dtStep)
  exact (by linarith [hid, hsumW, hdt2] : discreteL2Sq uNext ≤ 3 * discreteL2Sq uCurr +
    2 * (dtStep ^ 2 * (2 * discreteL2Sq JMid +
      2 * ((driftGridBound α β M dxStep t ^ 2 / dxStep ^ 2) * discreteL2Sq uCurr)))).trans_eq
    (by ring)

/-- Fixed-mesh homogeneous discrete `L²` bound for `IsCrankNicolsonStep`. -/
theorem discreteL2Sq_le_of_isCrankNicolsonStep (hdx : 0 < dxStep) (hdt : 0 < dtStep)
    {uCurr uNext : Fin (M + 1) → ℂ}
    (hstep : IsCrankNicolsonStep α β M dxStep dtStep χ γ t uCurr uNext 0) :
    discreteL2Sq uNext ≤
      (3 + 4 * dtStep ^ 2 * driftGridBound α β M dxStep t ^ 2 / dxStep ^ 2) *
        discreteL2Sq uCurr := by
  simpa using discreteL2Sq_le_of_isCrankNicolsonStep_inhomog hdx hdt hstep

/-- Midpoint-drift Crank–Nicolson step evaluating the drift term at `u^{n+1/2}`
(`L D_x = (L D_x + D_x L) / 2 + (L D_x - D_x L) / 2`). -/
def IsMidpointDriftCNStep (α β : ℝ → ℝ) (M : ℕ) (dxStep dtStep χ γ t : ℝ)
    (uCurr uNext JMid : Fin (M + 1) → ℂ) : Prop :=
  ∀ j : Fin (M + 1), Complex.I * ((uNext j - uCurr j) / (dtStep : ℂ)) +
      Complex.I * (χ : ℂ) * (((widthInv α β t) ^ 3 : ℝ) : ℂ) *
        fdThird dxStep (midpointVec uNext uCurr) j +
      (γ : ℂ) * (((widthInv α β t) ^ 2 : ℝ) : ℂ) *
        fdSecond dxStep (midpointVec uNext uCurr) j +
      coeffI α β ((j : ℕ) * dxStep) t * fdCenter dxStep (midpointVec uNext uCurr) j -
      cubicVec (midpointVec uNext uCurr) j = Complex.I * JMid j
theorem isMidpointDriftCNStep_def (α β : ℝ → ℝ) (M : ℕ) (dxStep dtStep χ γ t : ℝ)
    (uCurr uNext JMid : Fin (M + 1) → ℂ) :
    IsMidpointDriftCNStep α β M dxStep dtStep χ γ t uCurr uNext JMid = ∀ j : Fin (M + 1),
      Complex.I * ((uNext j - uCurr j) / (dtStep : ℂ)) + Complex.I * (χ : ℂ) *
        (((widthInv α β t) ^ 3 : ℝ) : ℂ) * fdThird dxStep (midpointVec uNext uCurr) j +
        (γ : ℂ) * (((widthInv α β t) ^ 2 : ℝ) : ℂ) * fdSecond dxStep (midpointVec uNext uCurr) j +
        coeffI α β ((j : ℕ) * dxStep) t * fdCenter dxStep (midpointVec uNext uCurr) j -
        cubicVec (midpointVec uNext uCurr) j = Complex.I * JMid j := by rfl
@[simp, grind =] theorem isMidpointDriftCNStep_iff {uCurr uNext JMid : Fin (M + 1) → ℂ} :
    IsMidpointDriftCNStep α β M dxStep dtStep χ γ t uCurr uNext JMid ↔ ∀ j : Fin (M + 1),
      Complex.I * ((uNext j - uCurr j) / (dtStep : ℂ)) + Complex.I * (χ : ℂ) *
        (((widthInv α β t) ^ 3 : ℝ) : ℂ) * fdThird dxStep (midpointVec uNext uCurr) j +
        (γ : ℂ) * (((widthInv α β t) ^ 2 : ℝ) : ℂ) * fdSecond dxStep (midpointVec uNext uCurr) j +
        coeffI α β ((j : ℕ) * dxStep) t * fdCenter dxStep (midpointVec uNext uCurr) j -
        cubicVec (midpointVec uNext uCurr) j = Complex.I * JMid j := by rfl

private lemma abs_re_discreteInner_driftCenteredVec_le (hdx : dxStep ≠ 0)
    (w : Fin (M + 1) → ℂ) :
    |(discreteInner (driftCenteredVec α β dxStep t w) w).re| ≤
      (|(deriv β t - deriv α t) * widthInv α β t| / 2) * discreteL2Sq w := by
  set Lc := (driftDiagMat α β M dxStep t).map Complex.ofReal
  set Dc := (matD M dxStep).map Complex.ofReal
  set A : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ := (1 / 2 : ℂ) • (Lc * Dc)
  have hAw : A *ᵥ w = driftCenteredVec α β dxStep t w := by
    ext i; simp only [A, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec,
      Dc, matD_mulVec_eq_two_smul_fdCenter, Lc, driftCenteredVec_apply]
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i
      (fun k _ hk ↦ by simp [Matrix.map_apply, driftDiagMat_apply, hk.symm])
      (fun h ↦ (h (Finset.mem_univ i)).elim)]
    simp only [Matrix.map_apply, driftDiagMat_apply, ↓reduceIte, Pi.smul_apply, smul_eq_mul]; ring
  have hAH : Aᴴ = -(1 / 2 : ℂ) • (Dc * Lc) := by
    ext i j
    have hD : Dcᴴ = -Dc := by
      ext r s; have h := congrArg (fun P ↦ P r s) (matD_transpose M dxStep)
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      simp only [Dc, Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.neg_apply,
        Complex.star_def, h, Complex.ofReal_neg, map_neg, Complex.conj_ofReal]
    have hL : Lcᴴ = Lc := by
      ext r s; simp only [Lc, Matrix.conjTranspose_apply, Matrix.map_apply, driftDiagMat_apply,
        Complex.star_def, Complex.conj_ofReal]; split_ifs <;> first | subst_vars; rfl | omega
    have hij := congrArg (fun P ↦ P i j) (show (Lc * Dc)ᴴ = -Dc * Lc by
      rw [Matrix.conjTranspose_mul, hD, hL])
    simp only [A, Matrix.conjTranspose_smul, Complex.star_def, map_div₀, map_one, map_ofNat, hij,
      Matrix.smul_apply, Matrix.neg_apply, Matrix.neg_mul]; ring
  have h2re : 2 * (discreteInner (A *ᵥ w) w).re = (discreteInner ((A + Aᴴ) *ᵥ w) w).re := by
    rw [Matrix.add_mulVec, discreteInner_add_left, Complex.add_re,
      show (discreteInner (Aᴴ *ᵥ w) w).re = (discreteInner (A *ᵥ w) w).re by
        rw [discreteInner_mulVec_left, Matrix.conjTranspose_conjTranspose, ← star_discreteInner,
          Complex.star_def, Complex.conj_re]]
    ring
  set lam : ℝ := (deriv β t - deriv α t) * widthInv α β t
  have hcomm_vec : (A + Aᴴ) *ᵥ w = fun i : Fin (M + 1) ↦ ((lam / 2 : ℝ) : ℂ) *
      (zeroExtendVec w ((i : ℤ) + 1) + zeroExtendVec w ((i : ℤ) - 1)) := by
    ext i
    have hentry : ∀ j : Fin (M + 1), (A + Aᴴ) i j * w j =
        (if (j : ℤ) = (i : ℤ) + 1 then ((lam / 2 : ℝ) : ℂ) else 0) * w j +
        (if (j : ℤ) = (i : ℤ) - 1 then ((lam / 2 : ℝ) : ℂ) else 0) * w j := fun j ↦ by
      rw [Matrix.add_apply, hAH]; simp only [A, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [Lc, driftDiagMat_apply, hk.symm])
          (fun h ↦ (h (Finset.mem_univ i)).elim),
        Finset.sum_eq_single j (fun k _ hk ↦ by simp [Lc, driftDiagMat_apply, hk])
          (fun h ↦ (h (Finset.mem_univ j)).elim)]
      simp only [Lc, Dc, Matrix.map_apply, driftDiagMat_apply, ↓reduceIte, matD_apply]
      by_cases hji : (j : ℕ) = (i : ℕ) + 1
      · have h1 : (j : ℤ) = (i : ℤ) + 1 := by omega
        have h2 : (j : ℤ) ≠ (i : ℤ) - 1 := by omega
        rw [ite_eq_left hji, ite_eq_left h1, ite_eq_right h2]
        simp only [coeffL_apply, lam]
        push_cast [hji]; field_simp [Complex.ofReal_ne_zero.2 hdx]; ring
      · by_cases hij : (i : ℕ) = (j : ℕ) + 1
        · have h1 : (j : ℤ) ≠ (i : ℤ) + 1 := by omega
          have h2 : (j : ℤ) = (i : ℤ) - 1 := by omega
          rw [ite_eq_right hji, ite_eq_left hij, ite_eq_right h1, ite_eq_left h2]
          simp only [coeffL_apply, lam]
          push_cast [hij]; field_simp [Complex.ofReal_ne_zero.2 hdx]; ring
        · have h1 : (j : ℤ) ≠ (i : ℤ) + 1 := by omega
          have h2 : (j : ℤ) ≠ (i : ℤ) - 1 := by omega
          rw [ite_eq_right hji, ite_eq_right hij, ite_eq_right h1, ite_eq_right h2]
          simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
    simp only [Matrix.mulVec, dotProduct, hentry, Finset.sum_add_distrib,
      sum_ite_int_eq_zeroExtendVec]; ring
  have habs : |(discreteInner ((A + Aᴴ) *ᵥ w) w).re| ≤ |lam| * discreteL2Sq w := by
    calc |(discreteInner ((A + Aᴴ) *ᵥ w) w).re|
        ≤ ‖discreteInner ((A + Aᴴ) *ᵥ w) w‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ i : Fin (M + 1), ‖((A + Aᴴ) *ᵥ w) i * star (w i)‖ := by
          rw [discreteInner_apply]; exact norm_sum_le _ _
      _ = (|lam| / 2) * ∑ i : Fin (M + 1),
            ‖zeroExtendVec w ((i : ℤ) + 1) + zeroExtendVec w ((i : ℤ) - 1)‖ * ‖w i‖ := by
          rw [hcomm_vec, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_div,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
      _ ≤ (|lam| / 2) * ∑ i : Fin (M + 1), ((1 / 2) * ‖zeroExtendVec w ((i : ℤ) + 1)‖ ^ 2 +
            (1 / 2) * ‖zeroExtendVec w ((i : ℤ) + (-1))‖ ^ 2 + ‖w i‖ ^ 2) := by
          gcongr with i _
          have htri : ‖zeroExtendVec w ((i : ℤ) + 1) + zeroExtendVec w ((i : ℤ) - 1)‖ ≤
              ‖zeroExtendVec w ((i : ℤ) + 1)‖ + ‖zeroExtendVec w ((i : ℤ) + (-1))‖ := by
            simpa only [sub_eq_add_neg] using norm_add_le _ _
          nlinarith [htri, norm_nonneg (w i),
            sq_nonneg (‖zeroExtendVec w ((i : ℤ) + 1)‖ - ‖w i‖),
            sq_nonneg (‖zeroExtendVec w ((i : ℤ) + (-1))‖ - ‖w i‖)]
      _ ≤ (|lam| / 2) * (2 * discreteL2Sq w) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          have hp := sum_norm_sq_zeroExtend_shift_le w 1
          have hm := sum_norm_sq_zeroExtend_shift_le w (-1)
          have hw : ∑ x : Fin (M + 1), ‖w x‖ ^ 2 = discreteL2Sq w := (discreteL2Sq_apply w).symm
          linarith
      _ = |lam| * discreteL2Sq w := by ring
  rw [← hAw]; have h2abs : |2 * (discreteInner (A *ᵥ w) w).re| =
      2 * |(discreteInner (A *ᵥ w) w).re| := by rw [abs_mul, abs_of_pos (by norm_num)]
  linarith [h2re ▸ habs, h2abs]

/-- Mesh-independent CFL-governed discrete `L²` growth bound for the midpoint-drift
Crank–Nicolson step `IsMidpointDriftCNStep`. -/
theorem discreteL2Sq_le_of_isMidpointDriftCNStep (hdx : dxStep ≠ 0) (hdt : 0 < dtStep)
    (hcfl : dtStep * |(deriv β t - deriv α t) * widthInv α β t| < 2)
    {uCurr uNext : Fin (M + 1) → ℂ}
    (hstep : IsMidpointDriftCNStep α β M dxStep dtStep χ γ t uCurr uNext 0) :
    discreteL2Sq uNext ≤
      ((1 + dtStep * |(deriv β t - deriv α t) * widthInv α β t| / 2) /
        (1 - dtStep * |(deriv β t - deriv α t) * widthInv α β t| / 2)) *
        discreteL2Sq uCurr := by
  rw [isMidpointDriftCNStep_iff] at hstep
  set m := midpointVec uNext uCurr
  set W : Fin (M + 1) → ℂ := fun j ↦ -Complex.I * driftCenteredVec α β dxStep t m j
  have hid := discreteL2Sq_sub_eq_two_dtStep_im α β M dxStep dtStep χ γ t hdt.ne'
    (uCurr := uCurr) (uNext := uNext) (W := W) fun j ↦ by
      have hj := hstep j; simp only [Pi.zero_apply, mul_zero, coeffI_apply] at hj
      dsimp only [W, m]; rw [driftCenteredVec_apply]; linear_combination hj
  have himW : (discreteInner W m).im = -(discreteInner (driftCenteredVec α β dxStep t m) m).re := by
    have hp : discreteInner W m =
        (-Complex.I) * discreteInner (driftCenteredVec α β dxStep t m) m := by
      simp only [W, discreteInner_apply, Finset.mul_sum, mul_assoc]
    rw [hp, neg_mul, Complex.neg_im, Complex.I_mul_im]
  have hm_sq : discreteL2Sq m ≤ (discreteL2Sq uNext + discreteL2Sq uCurr) / 2 := by
    rw [discreteL2Sq_apply, discreteL2Sq_apply, discreteL2Sq_apply, ← Finset.sum_add_distrib,
      Finset.sum_div]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : ‖m j‖ ≤ (‖uNext j‖ + ‖uCurr j‖) / 2 := by
      rw [show m j = (uNext j + uCurr j) / 2 from midpointVec_apply uNext uCurr j,
        norm_div, Complex.norm_ofNat]
      gcongr; exact norm_add_le _ _
    nlinarith [h1, norm_nonneg (m j), sq_nonneg (‖uNext j‖ - ‖uCurr j‖)]
  set r := dtStep * |(deriv β t - deriv α t) * widthInv α β t| / 2
  have hcomm := abs_re_discreteInner_driftCenteredVec_le (α := α) (β := β) (t := t) hdx m
  have hbd : discreteL2Sq uNext - discreteL2Sq uCurr ≤
      r * (discreteL2Sq uNext + discreteL2Sq uCurr) := by
    rw [hid, himW]
    calc _ ≤ 2 * dtStep * (|(deriv β t - deriv α t) * widthInv α β t| / 2 * discreteL2Sq m) :=
          mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hcomm) (by positivity)
      _ ≤ 2 * dtStep * (|(deriv β t - deriv α t) * widthInv α β t| / 2 *
            ((discreteL2Sq uNext + discreteL2Sq uCurr) / 2)) := by gcongr
      _ = _ := by dsimp only [r]; ring
  rw [div_mul_eq_mul_div, le_div_iff₀ (by dsimp only [r]; linarith : 0 < 1 - r)]; linarith
end StabilityDisproofsAndRepairs

end Papers.arxiv_2406_18793
