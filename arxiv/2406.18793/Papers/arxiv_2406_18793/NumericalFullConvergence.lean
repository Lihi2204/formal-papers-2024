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

public import Papers.arxiv_2406_18793.NumericalConvergence

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Full-Grid Crank–Nicolson Consistency Under Order-4 Boundary Vanishing (`arXiv:2406.18793`)

Full-grid Crank–Nicolson truncation residual `cnFullResidual` using zero-extended Toeplitz
stencils across all nodes `0 ≤ k ≤ M`, `O(Δt + Δx²)` mesh-`L²` truncation consistency bounds
under `IsC2TimeC5SpaceOn`, `C³` endpoint regularity, and order-`4` boundary vanishing at
`x ∈ {0, 1}` (`crankNicolson_full_truncation_meshL2Sq_bound` and
`crankNicolson_full_truncation_meshL2Sq_bound_homog`), plus non-vacuity on `quinticBubble` with
moving boundaries (`crankNicolson_full_truncation_nonvacuous`), verified under standard Lean
axioms.
-/

public section
namespace Papers.arxiv_2406_18793
open Set
open scoped ContDiff Nat

section FullGridCrankNicolsonConvergence

/-- Full-grid Crank–Nicolson truncation residual across all `k : Fin (M + 1)` using the
zero-extended Toeplitz stencil operators (`fdCenter`, `fdSecond`, `fdThird`). -/
noncomputable def cnFullResidual (α β : ℝ → ℝ) (M : ℕ) (dxStep dtStep χ γ t : ℝ)
    (u J : ℝ → ℝ → ℂ) (k : Fin (M + 1)) : ℂ :=
  let uCurr := sampleGrid M dxStep (fun x ↦ u x t)
  let uNext := sampleGrid M dxStep (fun x ↦ u x (t + dtStep))
  let uMid := midpointVec uNext uCurr
  let JMid := midpointVec (sampleGrid M dxStep (fun x ↦ J x (t + dtStep)))
    (sampleGrid M dxStep (fun x ↦ J x t))
  Complex.I * ((uNext k - uCurr k) / (dtStep : ℂ)) +
    Complex.I * (χ : ℂ) * (((widthInv α β t) ^ 3 : ℝ) : ℂ) * fdThird dxStep uMid k +
    (γ : ℂ) * (((widthInv α β t) ^ 2 : ℝ) : ℂ) * fdSecond dxStep uMid k +
    coeffI α β ((k : ℕ) * dxStep) t * fdCenter dxStep uCurr k -
    cubicVec uMid k - Complex.I * JMid k

theorem cnFullResidual_def (α β : ℝ → ℝ) (M : ℕ) (dxStep dtStep χ γ t : ℝ)
    (u J : ℝ → ℝ → ℂ) (k : Fin (M + 1)) : cnFullResidual α β M dxStep dtStep χ γ t u J k =
      let uCurr := sampleGrid M dxStep (fun x ↦ u x t)
      let uNext := sampleGrid M dxStep (fun x ↦ u x (t + dtStep))
      let uMid := midpointVec uNext uCurr
      let JMid := midpointVec (sampleGrid M dxStep (fun x ↦ J x (t + dtStep)))
        (sampleGrid M dxStep (fun x ↦ J x t))
      Complex.I * ((uNext k - uCurr k) / (dtStep : ℂ)) +
        Complex.I * (χ : ℂ) * (((widthInv α β t) ^ 3 : ℝ) : ℂ) * fdThird dxStep uMid k +
        (γ : ℂ) * (((widthInv α β t) ^ 2 : ℝ) : ℂ) * fdSecond dxStep uMid k +
        coeffI α β ((k : ℕ) * dxStep) t * fdCenter dxStep uCurr k -
        cubicVec uMid k - Complex.I * JMid k := by rfl

@[simp, grind =] theorem cnFullResidual_apply (α β : ℝ → ℝ) (M : ℕ) (dxStep dtStep χ γ t : ℝ)
    (u J : ℝ → ℝ → ℂ) (k : Fin (M + 1)) : cnFullResidual α β M dxStep dtStep χ γ t u J k =
      let uCurr := sampleGrid M dxStep (fun x ↦ u x t)
      let uNext := sampleGrid M dxStep (fun x ↦ u x (t + dtStep))
      let uMid := midpointVec uNext uCurr
      let JMid := midpointVec (sampleGrid M dxStep (fun x ↦ J x (t + dtStep)))
        (sampleGrid M dxStep (fun x ↦ J x t))
      Complex.I * ((uNext k - uCurr k) / (dtStep : ℂ)) +
        Complex.I * (χ : ℂ) * (((widthInv α β t) ^ 3 : ℝ) : ℂ) * fdThird dxStep uMid k +
        (γ : ℂ) * (((widthInv α β t) ^ 2 : ℝ) : ℂ) * fdSecond dxStep uMid k +
        coeffI α β ((k : ℕ) * dxStep) t * fdCenter dxStep uCurr k -
        cubicVec uMid k - Complex.I * JMid k := by rfl

/-- Zero extension of `sampleGrid` vanishes at negative integer indices. -/
theorem zeroExtendVec_sampleGrid_eq_zero_of_lt (h : ℝ) (g : ℝ → ℂ) {M : ℕ}
    {m : ℤ} (hm : m < 0) : zeroExtendVec (sampleGrid M h g) m = 0 := by
  rw [zeroExtendVec_apply]; split_ifs with hcond
  · omega
  · rfl

/-- Zero extension of `sampleGrid` vanishes above `M`. -/
theorem zeroExtendVec_sampleGrid_eq_zero_of_gt (h : ℝ) (g : ℝ → ℂ) {M : ℕ}
    {m : ℤ} (hm : (M : ℤ) < m) : zeroExtendVec (sampleGrid M h g) m = 0 := by
  rw [zeroExtendVec_apply]; split_ifs with hcond
  · omega
  · rfl

private lemma iteratedDeriv_eq_within_Icc {g : ℝ → ℂ} {m : ℕ} (hm : m ≤ 3)
    (hg : ContDiffOn ℝ 5 g (Icc 0 1)) (hbdry : ContDiffAt ℝ 3 g 0 ∧ ContDiffAt ℝ 3 g 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    iteratedDeriv m g x = iteratedDerivWithin m g (Icc 0 1) x := by
  have hu := uniqueDiffOn_Icc zero_lt_one
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · exact (iteratedDerivWithin_eq_iteratedDeriv hu
      (hbdry.1.of_le (by exact_mod_cast hm)) hx).symm
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · exact (iteratedDerivWithin_eq_iteratedDeriv hu
        (hbdry.2.of_le (by exact_mod_cast hm)) hx).symm
    · have hca : ContDiffAt ℝ m g x :=
        (hg.contDiffAt (Icc_mem_nhds hx0 hx1)).of_le (by exact_mod_cast hm.trans (by decide))
      exact (iteratedDerivWithin_eq_iteratedDeriv hu hca hx).symm

private lemma norm_g_nat_mul_le {g : ℝ → ℂ} {B : ℝ} {M j : ℕ}
    (hg : ContDiffOn ℝ 5 g (Icc 0 1))
    (hvan : ∀ m ≤ 4, iteratedDerivWithin m g (Icc 0 1) 0 = 0)
    (hB : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin 5 g (Icc 0 1) y‖ ≤ B)
    (hM : 4 ≤ M) (hj : j ≤ 3) :
    ‖g ((j : ℝ) * (1 / (M : ℝ)))‖ ≤ (j : ℝ) ^ 5 * B * (1 / (M : ℝ)) ^ 5 / 120 := by
  set h : ℝ := 1 / (M : ℝ)
  have hMpos : (0 : ℝ) < M := by positivity
  have hh0 : 0 ≤ h := by positivity
  have hj3 : (j : ℝ) ≤ 3 := by exact_mod_cast hj
  have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hM
  have hh4 : h ≤ 1 / 4 := by dsimp only [h]; rw [div_le_iff₀ hMpos]; linarith
  have hmem : (j : ℝ) * h ∈ Icc (0 : ℝ) 1 := by
    refine ⟨mul_nonneg (Nat.cast_nonneg j) hh0, ?_⟩
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hrem := norm_le_of_vanish_Icc (n := 4) zero_lt_one hg
    (left_mem_Icc.2 zero_le_one) hmem hvan hB
  simp only [sub_zero, show ((4 + 1 : ℕ)! : ℝ) = 120 by norm_num,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg j) hh0), mul_pow] at hrem
  calc ‖g ((j : ℝ) * h)‖ ≤ B * ((j : ℝ) ^ 5 * h ^ 5) / 120 := hrem
    _ = (j : ℝ) ^ 5 * B * h ^ 5 / 120 := by ring

private lemma norm_g_sub_nat_mul_le {g : ℝ → ℂ} {B : ℝ} {M j : ℕ}
    (hg : ContDiffOn ℝ 5 g (Icc 0 1))
    (hvan : ∀ m ≤ 4, iteratedDerivWithin m g (Icc 0 1) 1 = 0)
    (hB : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin 5 g (Icc 0 1) y‖ ≤ B)
    (hM : 4 ≤ M) (hj : j ≤ 3) :
    ‖g (1 - (j : ℝ) * (1 / (M : ℝ)))‖ ≤ (j : ℝ) ^ 5 * B * (1 / (M : ℝ)) ^ 5 / 120 := by
  set h : ℝ := 1 / (M : ℝ)
  have hMpos : (0 : ℝ) < M := by positivity
  have hh0 : 0 ≤ h := by positivity
  have hj3 : (j : ℝ) ≤ 3 := by exact_mod_cast hj
  have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hM
  have hh4 : h ≤ 1 / 4 := by dsimp only [h]; rw [div_le_iff₀ hMpos]; linarith
  have hmem : 1 - (j : ℝ) * h ∈ Icc (0 : ℝ) 1 := by
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hrem := norm_le_of_vanish_Icc (n := 4) zero_lt_one hg
    (right_mem_Icc.2 zero_le_one) hmem hvan hB
  rw [show (1 - (j : ℝ) * h) - 1 = -((j : ℝ) * h) by ring, abs_neg,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg j) hh0), mul_pow,
    show ((4 + 1 : ℕ)! : ℝ) = 120 by norm_num] at hrem
  calc ‖g (1 - (j : ℝ) * h)‖ ≤ B * ((j : ℝ) ^ 5 * h ^ 5) / 120 := hrem
    _ = (j : ℝ) ^ 5 * B * h ^ 5 / 120 := by ring

private lemma pow_four_le_pow_two {h : ℝ} (_hh0 : 0 ≤ h) (_hh1 : h ≤ 1) : h ^ 4 ≤ h ^ 2 := by
  have h2 : h ^ 2 ≤ 1 := by nlinarith
  calc h ^ 4 = h ^ 2 * h ^ 2 := by ring
    _ ≤ h ^ 2 * 1 := mul_le_mul_of_nonneg_left h2 (sq_nonneg h)
    _ = h ^ 2 := mul_one _

private lemma pow_three_le_pow_two {h : ℝ} (hh1 : h ≤ 1) : h ^ 3 ≤ h ^ 2 := by
  calc h ^ 3 = h ^ 2 * h := by ring
    _ ≤ h ^ 2 * 1 := mul_le_mul_of_nonneg_left hh1 (sq_nonneg h)
    _ = h ^ 2 := mul_one _

private lemma full_fdCenter_error_le {g : ℝ → ℂ} {B : ℝ} {M : ℕ}
    (hB0 : 0 ≤ B) (hg : ContDiffOn ℝ 5 g (Icc 0 1))
    (hvan : ∀ m ≤ 4, iteratedDerivWithin m g (Icc 0 1) 0 = 0 ∧
      iteratedDerivWithin m g (Icc 0 1) 1 = 0)
    (hbdry : ContDiffAt ℝ 3 g 0 ∧ ContDiffAt ℝ 3 g 1)
    (hB : ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin 3 g (Icc 0 1) y‖ ≤ B ∧ ‖iteratedDerivWithin 5 g (Icc 0 1) y‖ ≤ B)
    (hM : 4 ≤ M) (k : Fin (M + 1)) :
    let h := 1 / (M : ℝ)
    ‖fdCenter h (sampleGrid M h g) k - deriv g ((k : ℕ) * h)‖ ≤ (B / 6) * h ^ 2 := by
  intro h
  have hMpos : (0 : ℝ) < M := by positivity
  have hh_pos : 0 < h := one_div_pos.2 hMpos
  have hh_le1 : h ≤ 1 := by
    dsimp only [h]; rw [div_le_one hMpos]; exact_mod_cast (by omega : 1 ≤ M)
  have hM_mul : (M : ℝ) * h = 1 := mul_one_div_cancel hMpos.ne'
  by_cases hk1 : 1 ≤ (k : ℕ) ∧ (k : ℕ) + 1 ≤ M
  · have hxk1_sub : Icc (((k : ℕ) : ℝ) * h - h) (((k : ℕ) : ℝ) * h + h) ⊆ Icc 0 1 := by
      refine Icc_subset_Icc ?_ ?_
      · have : (1 : ℝ) ≤ (k : ℕ) := by exact_mod_cast hk1.1
        nlinarith [hh_pos]
      · have : ((k : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast hk1.2
        nlinarith [hh_pos, hM_mul]
    have hfd_eq : fdCenter h (sampleGrid M h g) k = fdCenterFun h g ((k : ℕ) * h) := by
      rw [fdCenter_apply, fdCenterFun_apply, fdPlus_apply, fdMinus_apply,
        zeroExtendVec_sampleGrid_shift h g k (δ := 1) (by omega) (by omega),
        show (k : ℤ) - 1 = (k : ℤ) + (-1) by omega,
        zeroExtendVec_sampleGrid_shift h g k (δ := -1) (by omega) (by omega),
        zeroExtendVec_coe, sampleGrid_apply]
      push_cast; ring_nf
    rw [hfd_eq]
    refine norm_fdCenterFun_sub_deriv_le hh_pos ((hg.mono hxk1_sub).of_le (by norm_num))
      fun y hy ↦ ?_
    rw [iteratedDerivWithin_Icc_subset hxk1_sub (uniqueDiffOn_Icc (by linarith))
      (uniqueDiffOn_Icc zero_lt_one) (hg.of_le (by norm_num)) hy]
    exact (hB y (hxk1_sub hy)).1
  · have hk_cases : (k : ℕ) = 0 ∨ (k : ℕ) = M := by omega
    rcases hk_cases with hkz | hkM
    · have hxk0 : ((k : ℕ) : ℝ) * h = 0 := by simp [hkz]
      have h0 : deriv g 0 = 0 := by
        simpa only [iteratedDeriv_one] using
          (iteratedDeriv_eq_within_Icc (m := 1) (by decide) hg hbdry
            (left_mem_Icc.2 zero_le_one)).trans (hvan 1 (by decide)).1
      have hg0 : g 0 = 0 := by simpa only [iteratedDerivWithin_zero] using (hvan 0 (by decide)).1
      have hs1 : zeroExtendVec (sampleGrid M h g) ((k : ℤ) + 1) = g h := by
        rw [zeroExtendVec_sampleGrid_shift h g k (δ := 1) (by omega) (by omega), hxk0]; simp
      have hs0 : zeroExtendVec (sampleGrid M h g) (k : ℤ) = 0 := by
        rw [zeroExtendVec_coe, sampleGrid_apply, hxk0, hg0]
      have hsm1 : zeroExtendVec (sampleGrid M h g) ((k : ℤ) - 1) = 0 :=
        zeroExtendVec_sampleGrid_eq_zero_of_lt h g (by omega)
      have hfd : fdCenter h (sampleGrid M h g) k = g h / ((2 * h : ℝ) : ℂ) := by
        rw [fdCenter_apply, fdPlus_apply, fdMinus_apply, hs1, hs0, hsm1]
        push_cast; field_simp [Complex.ofReal_ne_zero.2 hh_pos.ne']; ring
      have hng := norm_g_nat_mul_le hg (fun m hm ↦ (hvan m hm).1)
        (fun y hy ↦ (hB y hy).2) hM (j := 1) (by decide)
      change ‖g ((1 : ℕ) * h)‖ ≤ (1 : ℕ) ^ 5 * B * h ^ 5 / 120 at hng
      simp only [Nat.cast_one, one_pow, one_mul] at hng
      rw [hxk0, hfd, h0, sub_zero, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 2 * h)]
      calc ‖g h‖ / (2 * h) ≤ (B * h ^ 5 / 120) / (2 * h) := by gcongr
        _ = (B / 240) * h ^ 4 := by field_simp [hh_pos.ne']; ring
        _ ≤ (B / 6) * h ^ 2 := by nlinarith [hB0, pow_four_le_pow_two hh_pos.le hh_le1]
    · have hxk1 : ((k : ℕ) : ℝ) * h = 1 := by simp [hkM, hM_mul]
      have h1 : deriv g 1 = 0 := by
        simpa only [iteratedDeriv_one] using
          (iteratedDeriv_eq_within_Icc (m := 1) (by decide) hg hbdry
            (right_mem_Icc.2 zero_le_one)).trans (hvan 1 (by decide)).2
      have hg1 : g 1 = 0 := by simpa only [iteratedDerivWithin_zero] using (hvan 0 (by decide)).2
      have hs1 : zeroExtendVec (sampleGrid M h g) ((k : ℤ) + 1) = 0 :=
        zeroExtendVec_sampleGrid_eq_zero_of_gt h g (by omega)
      have hs0 : zeroExtendVec (sampleGrid M h g) (k : ℤ) = 0 := by
        rw [zeroExtendVec_coe, sampleGrid_apply, hxk1, hg1]
      have hsm1 : zeroExtendVec (sampleGrid M h g) ((k : ℤ) - 1) = g (1 - h) := by
        rw [show (k : ℤ) - 1 = (k : ℤ) + (-1) by omega,
          zeroExtendVec_sampleGrid_shift h g k (δ := -1) (by omega) (by omega), hxk1]
        push_cast; ring_nf
      have hfd : fdCenter h (sampleGrid M h g) k = -g (1 - h) / ((2 * h : ℝ) : ℂ) := by
        rw [fdCenter_apply, fdPlus_apply, fdMinus_apply, hs1, hs0, hsm1]
        push_cast; field_simp [Complex.ofReal_ne_zero.2 hh_pos.ne']; ring
      have hng := norm_g_sub_nat_mul_le hg (fun m hm ↦ (hvan m hm).2)
        (fun y hy ↦ (hB y hy).2) hM (j := 1) (by decide)
      change ‖g (1 - (1 : ℕ) * h)‖ ≤ (1 : ℕ) ^ 5 * B * h ^ 5 / 120 at hng
      simp only [Nat.cast_one, one_pow, one_mul] at hng
      rw [hxk1, hfd, h1, sub_zero, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 2 * h)]
      calc ‖g (1 - h)‖ / (2 * h) ≤ (B * h ^ 5 / 120) / (2 * h) := by gcongr
        _ = (B / 240) * h ^ 4 := by field_simp [hh_pos.ne']; ring
        _ ≤ (B / 6) * h ^ 2 := by nlinarith [hB0, pow_four_le_pow_two hh_pos.le hh_le1]

private lemma full_fdSecond_error_le {g : ℝ → ℂ} {B : ℝ} {M : ℕ}
    (hB0 : 0 ≤ B) (hg : ContDiffOn ℝ 5 g (Icc 0 1))
    (hvan : ∀ m ≤ 4, iteratedDerivWithin m g (Icc 0 1) 0 = 0 ∧
      iteratedDerivWithin m g (Icc 0 1) 1 = 0)
    (hbdry : ContDiffAt ℝ 3 g 0 ∧ ContDiffAt ℝ 3 g 1)
    (hB : ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin 4 g (Icc 0 1) y‖ ≤ B ∧ ‖iteratedDerivWithin 5 g (Icc 0 1) y‖ ≤ B)
    (hM : 4 ≤ M) (k : Fin (M + 1)) :
    let h := 1 / (M : ℝ)
    ‖fdSecond h (sampleGrid M h g) k - iteratedDeriv 2 g ((k : ℕ) * h)‖ ≤ (B / 12) * h ^ 2 := by
  intro h
  have hMpos : (0 : ℝ) < M := by positivity
  have hh_pos : 0 < h := one_div_pos.2 hMpos
  have hh_le1 : h ≤ 1 := by
    dsimp only [h]; rw [div_le_one hMpos]; exact_mod_cast (by omega : 1 ≤ M)
  have hM_mul : (M : ℝ) * h = 1 := mul_one_div_cancel hMpos.ne'
  by_cases hk1 : 1 ≤ (k : ℕ) ∧ (k : ℕ) + 1 ≤ M
  · have hxk1_sub : Icc (((k : ℕ) : ℝ) * h - h) (((k : ℕ) : ℝ) * h + h) ⊆ Icc 0 1 := by
      refine Icc_subset_Icc ?_ ?_
      · have : (1 : ℝ) ≤ (k : ℕ) := by exact_mod_cast hk1.1
        nlinarith [hh_pos]
      · have : ((k : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast hk1.2
        nlinarith [hh_pos, hM_mul]
    have hfd_eq : fdSecond h (sampleGrid M h g) k = fdSecondFun h g ((k : ℕ) * h) := by
      rw [fdSecond_apply, fdSecondFun_apply,
        zeroExtendVec_sampleGrid_shift h g k (δ := 1) (by omega) (by omega),
        show (k : ℤ) - 1 = (k : ℤ) + (-1) by omega,
        zeroExtendVec_sampleGrid_shift h g k (δ := -1) (by omega) (by omega),
        zeroExtendVec_coe, sampleGrid_apply]
      push_cast; ring_nf
    rw [hfd_eq]
    refine norm_fdSecondFun_sub_iteratedDeriv_two_le hh_pos
      ((hg.mono hxk1_sub).of_le (by norm_num)) fun y hy ↦ ?_
    rw [iteratedDerivWithin_Icc_subset hxk1_sub (uniqueDiffOn_Icc (by linarith))
      (uniqueDiffOn_Icc zero_lt_one) (hg.of_le (by norm_num)) hy]
    exact (hB y (hxk1_sub hy)).1
  · have hk_cases : (k : ℕ) = 0 ∨ (k : ℕ) = M := by omega
    rcases hk_cases with hkz | hkM
    · have hxk0 : ((k : ℕ) : ℝ) * h = 0 := by simp [hkz]
      have h0 : iteratedDeriv 2 g 0 = 0 :=
        (iteratedDeriv_eq_within_Icc (m := 2) (by decide) hg hbdry
          (left_mem_Icc.2 zero_le_one)).trans (hvan 2 (by decide)).1
      have hg0 : g 0 = 0 := by simpa only [iteratedDerivWithin_zero] using (hvan 0 (by decide)).1
      have hs1 : zeroExtendVec (sampleGrid M h g) ((k : ℤ) + 1) = g h := by
        rw [zeroExtendVec_sampleGrid_shift h g k (δ := 1) (by omega) (by omega), hxk0]; simp
      have hs0 : zeroExtendVec (sampleGrid M h g) (k : ℤ) = 0 := by
        rw [zeroExtendVec_coe, sampleGrid_apply, hxk0, hg0]
      have hsm1 : zeroExtendVec (sampleGrid M h g) ((k : ℤ) - 1) = 0 :=
        zeroExtendVec_sampleGrid_eq_zero_of_lt h g (by omega)
      have hfd : fdSecond h (sampleGrid M h g) k = g h / (h : ℂ) ^ 2 := by
        rw [fdSecond_apply, hs1, hs0, hsm1]; ring
      have hng := norm_g_nat_mul_le hg (fun m hm ↦ (hvan m hm).1)
        (fun y hy ↦ (hB y hy).2) hM (j := 1) (by decide)
      change ‖g ((1 : ℕ) * h)‖ ≤ (1 : ℕ) ^ 5 * B * h ^ 5 / 120 at hng
      simp only [Nat.cast_one, one_pow, one_mul] at hng
      rw [hxk0, hfd, h0, sub_zero, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hh_pos]
      calc ‖g h‖ / h ^ 2 ≤ (B * h ^ 5 / 120) / h ^ 2 := by gcongr
        _ = (B / 120) * h ^ 3 := by field_simp [hh_pos.ne']
        _ ≤ (B / 12) * h ^ 2 := by nlinarith [hB0, pow_three_le_pow_two hh_le1]
    · have hxk1 : ((k : ℕ) : ℝ) * h = 1 := by simp [hkM, hM_mul]
      have h1 : iteratedDeriv 2 g 1 = 0 :=
        (iteratedDeriv_eq_within_Icc (m := 2) (by decide) hg hbdry
          (right_mem_Icc.2 zero_le_one)).trans (hvan 2 (by decide)).2
      have hg1 : g 1 = 0 := by simpa only [iteratedDerivWithin_zero] using (hvan 0 (by decide)).2
      have hs1 : zeroExtendVec (sampleGrid M h g) ((k : ℤ) + 1) = 0 :=
        zeroExtendVec_sampleGrid_eq_zero_of_gt h g (by omega)
      have hs0 : zeroExtendVec (sampleGrid M h g) (k : ℤ) = 0 := by
        rw [zeroExtendVec_coe, sampleGrid_apply, hxk1, hg1]
      have hsm1 : zeroExtendVec (sampleGrid M h g) ((k : ℤ) - 1) = g (1 - h) := by
        rw [show (k : ℤ) - 1 = (k : ℤ) + (-1) by omega,
          zeroExtendVec_sampleGrid_shift h g k (δ := -1) (by omega) (by omega), hxk1]
        push_cast; ring_nf
      have hfd : fdSecond h (sampleGrid M h g) k = g (1 - h) / (h : ℂ) ^ 2 := by
        rw [fdSecond_apply, hs1, hs0, hsm1]; ring
      have hng := norm_g_sub_nat_mul_le hg (fun m hm ↦ (hvan m hm).2)
        (fun y hy ↦ (hB y hy).2) hM (j := 1) (by decide)
      change ‖g (1 - (1 : ℕ) * h)‖ ≤ (1 : ℕ) ^ 5 * B * h ^ 5 / 120 at hng
      simp only [Nat.cast_one, one_pow, one_mul] at hng
      rw [hxk1, hfd, h1, sub_zero, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hh_pos]
      calc ‖g (1 - h)‖ / h ^ 2 ≤ (B * h ^ 5 / 120) / h ^ 2 := by gcongr
        _ = (B / 120) * h ^ 3 := by field_simp [hh_pos.ne']
        _ ≤ (B / 12) * h ^ 2 := by nlinarith [hB0, pow_three_le_pow_two hh_le1]

private lemma full_fdThird_error_le {g : ℝ → ℂ} {B : ℝ} {M : ℕ}
    (hB0 : 0 ≤ B) (hg : ContDiffOn ℝ 5 g (Icc 0 1))
    (hvan : ∀ m ≤ 4, iteratedDerivWithin m g (Icc 0 1) 0 = 0 ∧
      iteratedDerivWithin m g (Icc 0 1) 1 = 0)
    (hbdry : ContDiffAt ℝ 3 g 0 ∧ ContDiffAt ℝ 3 g 1)
    (hB : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin 5 g (Icc 0 1) y‖ ≤ B)
    (hM : 4 ≤ M) (k : Fin (M + 1)) :
    let h := 1 / (M : ℝ)
    ‖fdThird h (sampleGrid M h g) k - iteratedDeriv 3 g ((k : ℕ) * h)‖ ≤ (2 * B) * h ^ 2 := by
  intro h
  have hMpos : (0 : ℝ) < M := by positivity
  have hh_pos : 0 < h := one_div_pos.2 hMpos
  have hM_mul : (M : ℝ) * h = 1 := mul_one_div_cancel hMpos.ne'
  by_cases hk2 : 2 ≤ (k : ℕ) ∧ (k : ℕ) + 2 ≤ M
  · have hxk_sub : Icc (((k : ℕ) : ℝ) * h - 2 * h) (((k : ℕ) : ℝ) * h + 2 * h) ⊆ Icc 0 1 := by
      refine Icc_subset_Icc ?_ ?_
      · have : (2 : ℝ) ≤ (k : ℕ) := by exact_mod_cast hk2.1
        nlinarith [hh_pos]
      · have : ((k : ℕ) : ℝ) + 2 ≤ M := by exact_mod_cast hk2.2
        nlinarith [hh_pos, hM_mul]
    have hfd_eq : fdThird h (sampleGrid M h g) k = fdThirdFun h g ((k : ℕ) * h) := by
      rw [fdThird_apply, fdThirdFun_apply,
        zeroExtendVec_sampleGrid_shift h g k (δ := 2) (by omega) (by omega),
        zeroExtendVec_sampleGrid_shift h g k (δ := 1) (by omega) (by omega),
        show (k : ℤ) - 1 = (k : ℤ) + (-1) by omega,
        show (k : ℤ) - 2 = (k : ℤ) + (-2) by omega,
        zeroExtendVec_sampleGrid_shift h g k (δ := -1) (by omega) (by omega),
        zeroExtendVec_sampleGrid_shift h g k (δ := -2) (by omega) (by omega)]
      push_cast; ring_nf
    rw [hfd_eq]
    have hbd := norm_fdThirdFun_sub_iteratedDeriv_three_le hh_pos (hg.mono hxk_sub) fun y hy ↦ by
      rw [iteratedDerivWithin_Icc_subset hxk_sub (uniqueDiffOn_Icc (by linarith))
        (uniqueDiffOn_Icc zero_lt_one) hg hy]
      exact hB y (hxk_sub hy)
    exact hbd.trans (by nlinarith [hB0, sq_nonneg h])
  · have hg0 : g 0 = 0 := by simpa only [iteratedDerivWithin_zero] using (hvan 0 (by decide)).1
    have hg1 : g 1 = 0 := by simpa only [iteratedDerivWithin_zero] using (hvan 0 (by decide)).2
    have hcases : (k : ℕ) = 0 ∨ (k : ℕ) = 1 ∨ (k : ℕ) = M - 1 ∨ (k : ℕ) = M := by omega
    rcases hcases with hkz | hk1 | hkMm1 | hkM
    · have hxk0 : ((k : ℕ) : ℝ) * h = 0 := by simp [hkz]
      have h0 : iteratedDeriv 3 g 0 = 0 :=
        (iteratedDeriv_eq_within_Icc (m := 3) le_rfl hg hbdry
          (left_mem_Icc.2 zero_le_one)).trans (hvan 3 (by decide)).1
      have hs2 : zeroExtendVec (sampleGrid M h g) ((k : ℤ) + 2) = g (2 * h) := by
        rw [zeroExtendVec_sampleGrid_shift h g k (δ := 2) (by omega) (by omega), hxk0]; simp
      have hs1 : zeroExtendVec (sampleGrid M h g) ((k : ℤ) + 1) = g h := by
        rw [zeroExtendVec_sampleGrid_shift h g k (δ := 1) (by omega) (by omega), hxk0]; simp
      have hsm1 : zeroExtendVec (sampleGrid M h g) ((k : ℤ) - 1) = 0 :=
        zeroExtendVec_sampleGrid_eq_zero_of_lt h g (by omega)
      have hsm2 : zeroExtendVec (sampleGrid M h g) ((k : ℤ) - 2) = 0 :=
        zeroExtendVec_sampleGrid_eq_zero_of_lt h g (by omega)
      have hfd : fdThird h (sampleGrid M h g) k =
          ((1 / 2 : ℂ) * g (2 * h) - g h) / (h : ℂ) ^ 3 := by
        rw [fdThird_apply, hs2, hs1, hsm1, hsm2]; ring
      have hng1 := norm_g_nat_mul_le hg (fun m hm ↦ (hvan m hm).1) hB hM (j := 1) (by decide)
      have hng2 := norm_g_nat_mul_le hg (fun m hm ↦ (hvan m hm).1) hB hM (j := 2) (by decide)
      change ‖g ((1 : ℕ) * h)‖ ≤ (1 : ℕ) ^ 5 * B * h ^ 5 / 120 at hng1
      change ‖g ((2 : ℕ) * h)‖ ≤ (2 : ℕ) ^ 5 * B * h ^ 5 / 120 at hng2
      simp only [Nat.cast_one, one_pow, one_mul, Nat.cast_ofNat] at hng1 hng2
      have hnum : ‖(1 / 2 : ℂ) * g (2 * h) - g h‖ ≤
          (1 / 2) * (2 ^ 5 * B * h ^ 5 / 120) + B * h ^ 5 / 120 := by
        calc ‖(1 / 2 : ℂ) * g (2 * h) - g h‖ ≤ ‖(1 / 2 : ℂ) * g (2 * h)‖ + ‖g h‖ :=
              norm_sub_le _ _
          _ = (1 / 2) * ‖g (2 * h)‖ + ‖g h‖ := by rw [norm_mul]; norm_num
          _ ≤ (1 / 2) * (2 ^ 5 * B * h ^ 5 / 120) + B * h ^ 5 / 120 := by gcongr
      rw [hxk0, hfd, h0, sub_zero, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hh_pos]
      calc ‖(1 / 2 : ℂ) * g (2 * h) - g h‖ / h ^ 3
          ≤ ((1 / 2) * (2 ^ 5 * B * h ^ 5 / 120) + B * h ^ 5 / 120) / h ^ 3 := by gcongr
        _ = (17 / 120) * B * h ^ 2 := by field_simp [hh_pos.ne']; ring
        _ ≤ (2 * B) * h ^ 2 := by nlinarith [hB0, sq_nonneg h]
    · have hxk1 : ((k : ℕ) : ℝ) * h = h := by simp [hk1]
      have hs2 : zeroExtendVec (sampleGrid M h g) ((k : ℤ) + 2) = g (3 * h) := by
        rw [zeroExtendVec_sampleGrid_shift h g k (δ := 2) (by omega) (by omega), hxk1]
        push_cast; ring_nf
      have hs1 : zeroExtendVec (sampleGrid M h g) ((k : ℤ) + 1) = g (2 * h) := by
        rw [zeroExtendVec_sampleGrid_shift h g k (δ := 1) (by omega) (by omega), hxk1]
        push_cast; ring_nf
      have hsm1 : zeroExtendVec (sampleGrid M h g) ((k : ℤ) - 1) = 0 := by
        rw [show (k : ℤ) - 1 = (k : ℤ) + (-1) by omega,
          zeroExtendVec_sampleGrid_shift h g k (δ := -1) (by omega) (by omega), hxk1]
        simp [hg0]
      have hsm2 : zeroExtendVec (sampleGrid M h g) ((k : ℤ) - 2) = 0 :=
        zeroExtendVec_sampleGrid_eq_zero_of_lt h g (by omega)
      have hfd : fdThird h (sampleGrid M h g) k =
          ((1 / 2 : ℂ) * g (3 * h) - g (2 * h)) / (h : ℂ) ^ 3 := by
        rw [fdThird_apply, hs2, hs1, hsm1, hsm2]; ring
      have hng2 := norm_g_nat_mul_le hg (fun m hm ↦ (hvan m hm).1) hB hM (j := 2) (by decide)
      have hng3 := norm_g_nat_mul_le hg (fun m hm ↦ (hvan m hm).1) hB hM (j := 3) (by decide)
      change ‖g ((2 : ℕ) * h)‖ ≤ (2 : ℕ) ^ 5 * B * h ^ 5 / 120 at hng2
      change ‖g ((3 : ℕ) * h)‖ ≤ (3 : ℕ) ^ 5 * B * h ^ 5 / 120 at hng3
      simp only [Nat.cast_ofNat] at hng2 hng3
      have hmem_h : h ∈ Icc (0 : ℝ) 1 := by
        have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hM
        have hh_le1 : h ≤ 1 := by dsimp only [h]; rw [div_le_one hMpos]; linarith
        exact ⟨hh_pos.le, hh_le1⟩
      have hd3_bd : ‖iteratedDeriv 3 g h‖ ≤ B * h ^ 2 / 2 := by
        rw [iteratedDeriv_eq_within_Icc (m := 3) le_rfl hg hbdry hmem_h]
        have h3 := norm_iteratedDerivWithin_three_le_of_vanish_four_Icc zero_lt_one hg
          (left_mem_Icc.2 zero_le_one) hmem_h (fun m hm ↦ (hvan m hm).1) hB
        simpa only [sub_zero, abs_of_pos hh_pos] using h3
      have hfd_bd : ‖fdThird h (sampleGrid M h g) k‖ ≤ (307 / 240) * B * h ^ 2 := by
        rw [hfd, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh_pos]
        have hnum : ‖(1 / 2 : ℂ) * g (3 * h) - g (2 * h)‖ ≤
            (1 / 2) * (3 ^ 5 * B * h ^ 5 / 120) + 2 ^ 5 * B * h ^ 5 / 120 := by
          calc ‖(1 / 2 : ℂ) * g (3 * h) - g (2 * h)‖ ≤
                ‖(1 / 2 : ℂ) * g (3 * h)‖ + ‖g (2 * h)‖ := norm_sub_le _ _
            _ = (1 / 2) * ‖g (3 * h)‖ + ‖g (2 * h)‖ := by rw [norm_mul]; norm_num
            _ ≤ (1 / 2) * (3 ^ 5 * B * h ^ 5 / 120) + 2 ^ 5 * B * h ^ 5 / 120 := by gcongr
        calc ‖(1 / 2 : ℂ) * g (3 * h) - g (2 * h)‖ / h ^ 3
            ≤ ((1 / 2) * (3 ^ 5 * B * h ^ 5 / 120) + 2 ^ 5 * B * h ^ 5 / 120) / h ^ 3 := by gcongr
          _ = (307 / 240) * B * h ^ 2 := by field_simp [hh_pos.ne']; ring
      rw [hxk1]
      calc ‖fdThird h (sampleGrid M h g) k - iteratedDeriv 3 g h‖ ≤
            ‖fdThird h (sampleGrid M h g) k‖ + ‖iteratedDeriv 3 g h‖ := norm_sub_le _ _
        _ ≤ (307 / 240) * B * h ^ 2 + B * h ^ 2 / 2 := add_le_add hfd_bd hd3_bd
        _ ≤ (2 * B) * h ^ 2 := by nlinarith [hB0, sq_nonneg h]
    · have hxk_eq : ((k : ℕ) : ℝ) * h = 1 - h := by
        rw [hkMm1, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one, sub_mul, one_mul, hM_mul]
      have hs2 : zeroExtendVec (sampleGrid M h g) ((k : ℤ) + 2) = 0 :=
        zeroExtendVec_sampleGrid_eq_zero_of_gt h g (by omega)
      have hs1 : zeroExtendVec (sampleGrid M h g) ((k : ℤ) + 1) = 0 := by
        rw [zeroExtendVec_sampleGrid_shift h g k (δ := 1) (by omega) (by omega), hxk_eq]
        simp [hg1]
      have hsm1 : zeroExtendVec (sampleGrid M h g) ((k : ℤ) - 1) = g (1 - 2 * h) := by
        rw [show (k : ℤ) - 1 = (k : ℤ) + (-1) by omega,
          zeroExtendVec_sampleGrid_shift h g k (δ := -1) (by omega) (by omega), hxk_eq]
        push_cast; ring_nf
      have hsm2 : zeroExtendVec (sampleGrid M h g) ((k : ℤ) - 2) = g (1 - 3 * h) := by
        rw [show (k : ℤ) - 2 = (k : ℤ) + (-2) by omega,
          zeroExtendVec_sampleGrid_shift h g k (δ := -2) (by omega) (by omega), hxk_eq]
        push_cast; ring_nf
      have hfd : fdThird h (sampleGrid M h g) k =
          (g (1 - 2 * h) - (1 / 2 : ℂ) * g (1 - 3 * h)) / (h : ℂ) ^ 3 := by
        rw [fdThird_apply, hs2, hs1, hsm1, hsm2]; ring
      have hng2 := norm_g_sub_nat_mul_le hg (fun m hm ↦ (hvan m hm).2) hB hM (j := 2) (by decide)
      have hng3 := norm_g_sub_nat_mul_le hg (fun m hm ↦ (hvan m hm).2) hB hM (j := 3) (by decide)
      change ‖g (1 - (2 : ℕ) * h)‖ ≤ (2 : ℕ) ^ 5 * B * h ^ 5 / 120 at hng2
      change ‖g (1 - (3 : ℕ) * h)‖ ≤ (3 : ℕ) ^ 5 * B * h ^ 5 / 120 at hng3
      simp only [Nat.cast_ofNat] at hng2 hng3
      have hmem_1h : 1 - h ∈ Icc (0 : ℝ) 1 := by
        have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hM
        have hh_le : h ≤ 1 / 4 := by dsimp only [h]; rw [div_le_iff₀ hMpos]; linarith
        exact ⟨by linarith, by linarith⟩
      have hd3_bd : ‖iteratedDeriv 3 g (1 - h)‖ ≤ B * h ^ 2 / 2 := by
        rw [iteratedDeriv_eq_within_Icc (m := 3) le_rfl hg hbdry hmem_1h]
        have h3 := norm_iteratedDerivWithin_three_le_of_vanish_four_Icc zero_lt_one hg
          (right_mem_Icc.2 zero_le_one) hmem_1h (fun m hm ↦ (hvan m hm).2) hB
        rwa [show (1 - h) - 1 = -h by ring, abs_neg, abs_of_pos hh_pos] at h3
      have hfd_bd : ‖fdThird h (sampleGrid M h g) k‖ ≤ (307 / 240) * B * h ^ 2 := by
        rw [hfd, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh_pos]
        have hnum : ‖g (1 - 2 * h) - (1 / 2 : ℂ) * g (1 - 3 * h)‖ ≤
            2 ^ 5 * B * h ^ 5 / 120 + (1 / 2) * (3 ^ 5 * B * h ^ 5 / 120) := by
          calc ‖g (1 - 2 * h) - (1 / 2 : ℂ) * g (1 - 3 * h)‖ ≤
                ‖g (1 - 2 * h)‖ + ‖(1 / 2 : ℂ) * g (1 - 3 * h)‖ := norm_sub_le _ _
            _ = ‖g (1 - 2 * h)‖ + (1 / 2) * ‖g (1 - 3 * h)‖ := by rw [norm_mul]; norm_num
            _ ≤ 2 ^ 5 * B * h ^ 5 / 120 + (1 / 2) * (3 ^ 5 * B * h ^ 5 / 120) := by gcongr
        calc ‖g (1 - 2 * h) - (1 / 2 : ℂ) * g (1 - 3 * h)‖ / h ^ 3
            ≤ (2 ^ 5 * B * h ^ 5 / 120 + (1 / 2) * (3 ^ 5 * B * h ^ 5 / 120)) / h ^ 3 := by gcongr
          _ = (307 / 240) * B * h ^ 2 := by field_simp [hh_pos.ne']; ring
      rw [hxk_eq]
      calc ‖fdThird h (sampleGrid M h g) k - iteratedDeriv 3 g (1 - h)‖ ≤
            ‖fdThird h (sampleGrid M h g) k‖ + ‖iteratedDeriv 3 g (1 - h)‖ := norm_sub_le _ _
        _ ≤ (307 / 240) * B * h ^ 2 + B * h ^ 2 / 2 := add_le_add hfd_bd hd3_bd
        _ ≤ (2 * B) * h ^ 2 := by nlinarith [hB0, sq_nonneg h]
    · have hxk1 : ((k : ℕ) : ℝ) * h = 1 := by simp [hkM, hM_mul]
      have h1 : iteratedDeriv 3 g 1 = 0 :=
        (iteratedDeriv_eq_within_Icc (m := 3) le_rfl hg hbdry
          (right_mem_Icc.2 zero_le_one)).trans (hvan 3 (by decide)).2
      have hs2 : zeroExtendVec (sampleGrid M h g) ((k : ℤ) + 2) = 0 :=
        zeroExtendVec_sampleGrid_eq_zero_of_gt h g (by omega)
      have hs1 : zeroExtendVec (sampleGrid M h g) ((k : ℤ) + 1) = 0 :=
        zeroExtendVec_sampleGrid_eq_zero_of_gt h g (by omega)
      have hsm1 : zeroExtendVec (sampleGrid M h g) ((k : ℤ) - 1) = g (1 - h) := by
        rw [show (k : ℤ) - 1 = (k : ℤ) + (-1) by omega,
          zeroExtendVec_sampleGrid_shift h g k (δ := -1) (by omega) (by omega), hxk1]
        push_cast; ring_nf
      have hsm2 : zeroExtendVec (sampleGrid M h g) ((k : ℤ) - 2) = g (1 - 2 * h) := by
        rw [show (k : ℤ) - 2 = (k : ℤ) + (-2) by omega,
          zeroExtendVec_sampleGrid_shift h g k (δ := -2) (by omega) (by omega), hxk1]
        push_cast; ring_nf
      have hfd : fdThird h (sampleGrid M h g) k =
          (g (1 - h) - (1 / 2 : ℂ) * g (1 - 2 * h)) / (h : ℂ) ^ 3 := by
        rw [fdThird_apply, hs2, hs1, hsm1, hsm2]; ring
      have hng1 := norm_g_sub_nat_mul_le hg (fun m hm ↦ (hvan m hm).2) hB hM (j := 1) (by decide)
      have hng2 := norm_g_sub_nat_mul_le hg (fun m hm ↦ (hvan m hm).2) hB hM (j := 2) (by decide)
      change ‖g (1 - (1 : ℕ) * h)‖ ≤ (1 : ℕ) ^ 5 * B * h ^ 5 / 120 at hng1
      change ‖g (1 - (2 : ℕ) * h)‖ ≤ (2 : ℕ) ^ 5 * B * h ^ 5 / 120 at hng2
      simp only [Nat.cast_one, one_pow, one_mul, Nat.cast_ofNat] at hng1 hng2
      have hnum : ‖g (1 - h) - (1 / 2 : ℂ) * g (1 - 2 * h)‖ ≤
          B * h ^ 5 / 120 + (1 / 2) * (2 ^ 5 * B * h ^ 5 / 120) := by
        calc ‖g (1 - h) - (1 / 2 : ℂ) * g (1 - 2 * h)‖ ≤
              ‖g (1 - h)‖ + ‖(1 / 2 : ℂ) * g (1 - 2 * h)‖ := norm_sub_le _ _
          _ = ‖g (1 - h)‖ + (1 / 2) * ‖g (1 - 2 * h)‖ := by rw [norm_mul]; norm_num
          _ ≤ B * h ^ 5 / 120 + (1 / 2) * (2 ^ 5 * B * h ^ 5 / 120) := by gcongr
      rw [hxk1, hfd, h1, sub_zero, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hh_pos]
      calc ‖g (1 - h) - (1 / 2 : ℂ) * g (1 - 2 * h)‖ / h ^ 3
          ≤ (B * h ^ 5 / 120 + (1 / 2) * (2 ^ 5 * B * h ^ 5 / 120)) / h ^ 3 := by gcongr
        _ = (17 / 120) * B * h ^ 2 := by field_simp [hh_pos.ne']; ring
        _ ≤ (2 * B) * h ^ 2 := by nlinarith [hB0, sq_nonneg h]

private lemma pointwise_full_res_norm_le {α β : ℝ → ℝ} {γ χ T B BJ Cw Cα Cβ : ℝ}
    {u J : ℝ → ℝ → ℂ} (hT : 0 < T) (hB0 : 0 ≤ B) (hBJ0 : 0 ≤ BJ) (hCw0 : 0 ≤ Cw)
    (hCα0 : 0 ≤ Cα) (hCβ0 : 0 ≤ Cβ)
    (hB : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 T,
      ‖u x s‖ ≤ B ∧ ‖derivWithin (fun τ ↦ u x τ) (Icc 0 T) s‖ ≤ B ∧
      ‖iteratedDerivWithin 2 (fun τ ↦ u x τ) (Icc 0 T) s‖ ≤ B ∧
      ‖derivWithin (fun τ ↦ dxx u x τ) (Icc 0 T) s‖ ≤ B ∧
      ‖derivWithin (fun τ ↦ dxxx u x τ) (Icc 0 T) s‖ ≤ B ∧
      ‖iteratedDerivWithin 3 (fun y ↦ u y s) (Icc 0 1) x‖ ≤ B ∧
      ‖iteratedDerivWithin 4 (fun y ↦ u y s) (Icc 0 1) x‖ ≤ B ∧
      ‖iteratedDerivWithin 5 (fun y ↦ u y s) (Icc 0 1) x‖ ≤ B)
    (hu_reg : (∀ s ∈ Icc 0 T, ContDiffOn ℝ 5 (fun x ↦ u x s) (Icc 0 1)) ∧
      ∀ x ∈ Icc 0 1, ContDiffOn ℝ 2 (fun s ↦ u x s) (Icc 0 T) ∧
        (∀ s ∈ Icc 0 T, HasDerivAt (fun τ ↦ u x τ) (dt u x s) s) ∧
        ContDiffOn ℝ 1 (fun s ↦ dxx u x s) (Icc 0 T) ∧
        ContDiffOn ℝ 1 (fun s ↦ dxxx u x s) (Icc 0 T))
    (hvan : ∀ s ∈ Icc 0 T, ∀ m ≤ 4,
      iteratedDerivWithin m (fun y ↦ u y s) (Icc 0 1) 0 = 0 ∧
      iteratedDerivWithin m (fun y ↦ u y s) (Icc 0 1) 1 = 0)
    (hbdry : ∀ s ∈ Icc 0 T, ContDiffAt ℝ 3 (fun y ↦ u y s) 0 ∧ ContDiffAt ℝ 3 (fun y ↦ u y s) 1)
    (hJ : ∀ x ∈ Icc 0 1, ContDiffOn ℝ 1 (fun s ↦ J x s) (Icc 0 T))
    (hJB : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 T,
      ‖derivWithin (fun τ ↦ J p.1 τ) (Icc 0 T) p.2‖ ≤ BJ)
    (hCwB : ∀ τ ∈ Icc 0 T, |widthInv α β τ| ≤ Cw)
    (hCαB : ∀ τ ∈ Icc 0 T, |deriv α τ| ≤ Cα)
    (hCβB : ∀ τ ∈ Icc 0 T, |deriv β τ| ≤ Cβ)
    (hpde : ∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 T, hnlsOp α β γ χ u x s = Complex.I * J x s)
    {M : ℕ} (hM : 4 ≤ M) {t dtStep : ℝ} (ht0 : 0 ≤ t) (hdt : 0 < dtStep) (hT_le : t + dtStep ≤ T)
    (k : Fin (M + 1)) :
    let h := 1 / (M : ℝ)
    let C₀ := (1 / 2 + 3 * B ^ 2 / 2) * B + |χ| * Cw ^ 3 * (B / 2 + 2 * B) +
      |γ| * Cw ^ 2 * (B / 2 + B / 12) + (Cα + (Cβ + Cα)) * Cw * (B / 6) + BJ / 2
    ‖cnFullResidual α β M h dtStep χ γ t u J k‖ ≤ C₀ * (dtStep + h ^ 2) := by
  intro h C₀
  have hMpos : (0 : ℝ) < M := by positivity
  have hh_pos : 0 < h := one_div_pos.2 hMpos
  have hM_le : (M : ℝ) * h = 1 := mul_one_div_cancel hMpos.ne'
  have ht_mem : t ∈ Icc 0 T := ⟨ht0, by linarith⟩
  have ht1_mem : t + dtStep ∈ Icc 0 T := ⟨by linarith, hT_le⟩
  have hIcc_t : Icc t (t + dtStep) ⊆ Icc 0 T := Icc_subset_Icc ht0 hT_le
  set xk : ℝ := (k : ℕ) * h
  have hxk_mem : xk ∈ Icc (0 : ℝ) 1 := ⟨by dsimp only [xk]; positivity, by
    have hkM : ((k : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    dsimp only [xk]; nlinarith [hh_pos, hM_le]⟩
  have htime : ‖(u xk (t + dtStep) - u xk t) / (dtStep : ℂ) - dt u xk t‖ ≤ (B / 2) * dtStep := by
    simpa only [dt_apply] using
      norm_forwardDiff_sub_deriv_le hdt ((hu_reg.2 xk hxk_mem).1.mono hIcc_t)
      ((hu_reg.2 xk hxk_mem).2.1 t ht_mem).differentiableAt fun τ hτ ↦ by
      rw [iteratedDerivWithin_Icc_subset hIcc_t (uniqueDiffOn_Icc (by linarith))
        (uniqueDiffOn_Icc hT) (hu_reg.2 xk hxk_mem).1 hτ]
      exact (hB xk hxk_mem τ (hIcc_t hτ)).2.2.1
  have hu_mid : ‖(u xk (t + dtStep) + u xk t) / 2 - u xk t‖ ≤ (B / 2) * dtStep :=
    norm_midpoint_sub_left_le hdt.le (((hu_reg.2 xk hxk_mem).1.mono hIcc_t).of_le (by norm_num))
      fun τ hτ ↦ by
        rw [derivWithin_subset hIcc_t (uniqueDiffOn_Icc (by linarith) τ hτ)
          (((hu_reg.2 xk hxk_mem).1.differentiableOn (by norm_num)) τ (hIcc_t hτ))]
        exact (hB xk hxk_mem τ (hIcc_t hτ)).2.1
  have hJ_mid : ‖(J xk (t + dtStep) + J xk t) / 2 - J xk t‖ ≤ (BJ / 2) * dtStep :=
    norm_midpoint_sub_left_le hdt.le ((hJ xk hxk_mem).mono hIcc_t) fun τ hτ ↦ by
      rw [derivWithin_subset hIcc_t (uniqueDiffOn_Icc (by linarith) τ hτ)
        (((hJ xk hxk_mem).differentiableOn (by norm_num)) τ (hIcc_t hτ))]
      exact hJB (xk, τ) ⟨hxk_mem, hIcc_t hτ⟩
  have hcub : ‖((‖(u xk (t + dtStep) + u xk t) / 2‖ ^ 2 : ℝ) : ℂ) *
        ((u xk (t + dtStep) + u xk t) / 2) - ((‖u xk t‖ ^ 2 : ℝ) : ℂ) * u xk t‖ ≤
      (3 * B ^ 2 / 2) * B * dtStep := by
    have hBm : ‖(u xk (t + dtStep) + u xk t) / 2‖ ≤ B := by
      rw [norm_div, Complex.norm_ofNat]
      calc _ ≤ (‖u xk (t + dtStep)‖ + ‖u xk t‖) / 2 := by gcongr; exact norm_add_le _ _
        _ ≤ B := by linarith [(hB xk hxk_mem (t + dtStep) ht1_mem).1, (hB xk hxk_mem t ht_mem).1]
    calc _ ≤ 3 * B ^ 2 * ‖(u xk (t + dtStep) + u xk t) / 2 - u xk t‖ :=
          norm_cubic_sub_le hBm (hB xk hxk_mem t ht_mem).1
      _ ≤ 3 * B ^ 2 * ((B / 2) * dtStep) := by gcongr
      _ = _ := by ring
  have hfd1 : ‖fdCenter h (sampleGrid M h (fun y ↦ u y t)) k - dx u xk t‖ ≤ (B / 6) * h ^ 2 := by
    simpa only [dx_apply] using full_fdCenter_error_le hB0 (hu_reg.1 t ht_mem)
      (hvan t ht_mem) (hbdry t ht_mem)
      (fun y hy ↦ ⟨(hB y hy t ht_mem).2.2.2.2.2.1, (hB y hy t ht_mem).2.2.2.2.2.2.2⟩) hM k
  have hfd2_s : ∀ s ∈ Icc t (t + dtStep),
      ‖fdSecond h (sampleGrid M h (fun y ↦ u y s)) k - dxx u xk s‖ ≤ (B / 12) * h ^ 2 :=
    fun s hs ↦ by
      simpa only [dxx_apply] using full_fdSecond_error_le hB0 (hu_reg.1 s (hIcc_t hs))
        (hvan s (hIcc_t hs)) (hbdry s (hIcc_t hs))
        (fun y hy ↦ ⟨(hB y hy s (hIcc_t hs)).2.2.2.2.2.2.1,
          (hB y hy s (hIcc_t hs)).2.2.2.2.2.2.2⟩) hM k
  have hfd3_s : ∀ s ∈ Icc t (t + dtStep),
      ‖fdThird h (sampleGrid M h (fun y ↦ u y s)) k - dxxx u xk s‖ ≤ (2 * B) * h ^ 2 :=
    fun s hs ↦ by
      simpa only [dxxx_apply] using full_fdThird_error_le hB0 (hu_reg.1 s (hIcc_t hs))
        (hvan s (hIcc_t hs)) (hbdry s (hIcc_t hs))
        (fun y hy ↦ (hB y hy s (hIcc_t hs)).2.2.2.2.2.2.2) hM k
  have hdxx_t : ‖(dxx u xk (t + dtStep) + dxx u xk t) / 2 - dxx u xk t‖ ≤ (B / 2) * dtStep :=
    norm_midpoint_sub_left_le hdt.le ((hu_reg.2 xk hxk_mem).2.2.1.mono hIcc_t) fun τ hτ ↦ by
      rw [derivWithin_subset hIcc_t (uniqueDiffOn_Icc (by linarith) τ hτ)
        ((((hu_reg.2 xk hxk_mem).2.2.1).differentiableOn (by norm_num)) τ (hIcc_t hτ))]
      exact (hB xk hxk_mem τ (hIcc_t hτ)).2.2.2.1
  have hdxxx_t : ‖(dxxx u xk (t + dtStep) + dxxx u xk t) / 2 - dxxx u xk t‖ ≤
      (B / 2) * dtStep :=
    norm_midpoint_sub_left_le hdt.le ((hu_reg.2 xk hxk_mem).2.2.2.mono hIcc_t) fun τ hτ ↦ by
      rw [derivWithin_subset hIcc_t (uniqueDiffOn_Icc (by linarith) τ hτ)
        ((((hu_reg.2 xk hxk_mem).2.2.2).differentiableOn (by norm_num)) τ (hIcc_t hτ))]
      exact (hB xk hxk_mem τ (hIcc_t hτ)).2.2.2.2.1
  have hfd2_mid : ‖fdSecond h (midpointVec (sampleGrid M h (fun y ↦ u y (t + dtStep)))
        (sampleGrid M h (fun y ↦ u y t))) k - dxx u xk t‖ ≤
      (B / 2) * dtStep + (B / 12) * h ^ 2 := by
    have hmid_lin : fdSecond h (midpointVec (sampleGrid M h (fun y ↦ u y (t + dtStep)))
        (sampleGrid M h (fun y ↦ u y t))) k - dxx u xk t =
        ((fdSecond h (sampleGrid M h (fun y ↦ u y (t + dtStep))) k - dxx u xk (t + dtStep)) +
          (fdSecond h (sampleGrid M h (fun y ↦ u y t)) k - dxx u xk t)) / 2 +
          ((dxx u xk (t + dtStep) + dxx u xk t) / 2 - dxx u xk t) := by
      simp only [fdSecond_apply, zeroExtendVec_apply, midpointVec_apply, sampleGrid_apply]
      split_ifs <;> ring
    rw [hmid_lin]
    calc _ ≤ ‖((fdSecond h (sampleGrid M h (fun y ↦ u y (t + dtStep))) k - dxx u xk (t + dtStep)) +
            (fdSecond h (sampleGrid M h (fun y ↦ u y t)) k - dxx u xk t)) / 2‖ +
          ‖(dxx u xk (t + dtStep) + dxx u xk t) / 2 - dxx u xk t‖ := norm_add_le _ _
      _ ≤ (‖fdSecond h (sampleGrid M h (fun y ↦ u y (t + dtStep))) k - dxx u xk (t + dtStep)‖ +
            ‖fdSecond h (sampleGrid M h (fun y ↦ u y t)) k - dxx u xk t‖) / 2 + _ := by
          rw [norm_div, Complex.norm_ofNat]; gcongr; exact norm_add_le _ _
      _ ≤ ((B / 12) * h ^ 2 + (B / 12) * h ^ 2) / 2 + (B / 2) * dtStep := by
          gcongr; · exact hfd2_s (t + dtStep) ⟨by linarith, le_rfl⟩
          · exact hfd2_s t ⟨le_rfl, by linarith⟩
      _ = _ := by ring
  have hfd3_mid : ‖fdThird h (midpointVec (sampleGrid M h (fun y ↦ u y (t + dtStep)))
        (sampleGrid M h (fun y ↦ u y t))) k - dxxx u xk t‖ ≤
      (B / 2) * dtStep + (2 * B) * h ^ 2 := by
    have hmid_lin : fdThird h (midpointVec (sampleGrid M h (fun y ↦ u y (t + dtStep)))
        (sampleGrid M h (fun y ↦ u y t))) k - dxxx u xk t =
        ((fdThird h (sampleGrid M h (fun y ↦ u y (t + dtStep))) k - dxxx u xk (t + dtStep)) +
          (fdThird h (sampleGrid M h (fun y ↦ u y t)) k - dxxx u xk t)) / 2 +
          ((dxxx u xk (t + dtStep) + dxxx u xk t) / 2 - dxxx u xk t) := by
      simp only [fdThird_apply, zeroExtendVec_apply, midpointVec_apply, sampleGrid_apply]
      split_ifs <;> ring
    rw [hmid_lin]
    calc _ ≤ ‖((fdThird h (sampleGrid M h (fun y ↦ u y (t + dtStep))) k - dxxx u xk (t + dtStep)) +
            (fdThird h (sampleGrid M h (fun y ↦ u y t)) k - dxxx u xk t)) / 2‖ +
          ‖(dxxx u xk (t + dtStep) + dxxx u xk t) / 2 - dxxx u xk t‖ := norm_add_le _ _
      _ ≤ (‖fdThird h (sampleGrid M h (fun y ↦ u y (t + dtStep))) k - dxxx u xk (t + dtStep)‖ +
            ‖fdThird h (sampleGrid M h (fun y ↦ u y t)) k - dxxx u xk t‖) / 2 + _ := by
          rw [norm_div, Complex.norm_ofNat]; gcongr; exact norm_add_le _ _
      _ ≤ ((2 * B) * h ^ 2 + (2 * B) * h ^ 2) / 2 + (B / 2) * dtStep := by
          gcongr; · exact hfd3_s (t + dtStep) ⟨by linarith, le_rfl⟩
          · exact hfd3_s t ⟨le_rfl, by linarith⟩
      _ = _ := by ring
  have hw_bd : |widthInv α β t| ≤ Cw := hCwB t ht_mem
  have hL_bd : |coeffL α β xk t| ≤ (Cα + (Cβ + Cα)) * Cw := by
    have hda : |deriv α t| ≤ Cα := hCαB t ht_mem; have hdb : |deriv β t| ≤ Cβ := hCβB t ht_mem
    rw [coeffL_apply, show -deriv α t * widthInv α β t -
        xk * (deriv β t - deriv α t) * widthInv α β t =
        (-deriv α t - xk * (deriv β t - deriv α t)) * widthInv α β t by ring, abs_mul]
    refine mul_le_mul ?_ hw_bd (abs_nonneg _) (by positivity)
    calc _ ≤ |-deriv α t| + |xk * (deriv β t - deriv α t)| := abs_sub _ _
      _ = |deriv α t| + |xk| * |deriv β t - deriv α t| := by rw [abs_neg, abs_mul]
      _ ≤ Cα + 1 * (Cβ + Cα) := by
          gcongr; · rw [abs_of_nonneg hxk_mem.1]; exact hxk_mem.2
          · exact (abs_sub _ _).trans (add_le_add hdb hda)
      _ = _ := by ring
  rw [cnFullResidual_apply, res_decomp_eq h dtStep t k (hpde xk hxk_mem t ht_mem)]
  have htri := res_decomp_norm_le (α := α) (β := β) (γ := γ) (χ := χ) (t := t) (xk := xk)
    ((u xk (t + dtStep) - u xk t) / (dtStep : ℂ) - dt u xk t)
    (fdThird h (midpointVec (sampleGrid M h (fun x ↦ u x (t + dtStep)))
      (sampleGrid M h (fun x ↦ u x t))) k - dxxx u xk t)
    (fdSecond h (midpointVec (sampleGrid M h (fun x ↦ u x (t + dtStep)))
      (sampleGrid M h (fun x ↦ u x t))) k - dxx u xk t)
    (fdCenter h (sampleGrid M h (fun x ↦ u x t)) k - dx u xk t)
    (((‖(u xk (t + dtStep) + u xk t) / 2‖ ^ 2 : ℝ) : ℂ) *
      ((u xk (t + dtStep) + u xk t) / 2) - ((‖u xk t‖ ^ 2 : ℝ) : ℂ) * u xk t)
    ((J xk (t + dtStep) + J xk t) / 2 - J xk t)
  have hterm1 : |χ| * |widthInv α β t| ^ 3 *
      ‖fdThird h (midpointVec (sampleGrid M h (fun x ↦ u x (t + dtStep)))
        (sampleGrid M h (fun x ↦ u x t))) k - dxxx u xk t‖ ≤
      |χ| * Cw ^ 3 * ((B / 2) * dtStep + (2 * B) * h ^ 2) := by gcongr
  have hterm2 : |γ| * |widthInv α β t| ^ 2 *
      ‖fdSecond h (midpointVec (sampleGrid M h (fun x ↦ u x (t + dtStep)))
        (sampleGrid M h (fun x ↦ u x t))) k - dxx u xk t‖ ≤
      |γ| * Cw ^ 2 * ((B / 2) * dtStep + (B / 12) * h ^ 2) := by gcongr
  have hterm3 : |coeffL α β xk t| *
      ‖fdCenter h (sampleGrid M h (fun x ↦ u x t)) k - dx u xk t‖ ≤
      (Cα + (Cβ + Cα)) * Cw * ((B / 6) * h ^ 2) := by gcongr
  set Adt : ℝ := (1 / 2 + 3 * B ^ 2 / 2) * B + |χ| * Cw ^ 3 * (B / 2) +
    |γ| * Cw ^ 2 * (B / 2) + BJ / 2
  set Ah2 : ℝ := |χ| * Cw ^ 3 * (2 * B) + |γ| * Cw ^ 2 * (B / 12) +
    (Cα + (Cβ + Cα)) * Cw * (B / 6)
  have hAdt_le : Adt ≤ C₀ := by
    have p1 : 0 ≤ |χ| * Cw ^ 3 * (2 * B) := by positivity
    have p2 : 0 ≤ |γ| * Cw ^ 2 * (B / 12) := by positivity
    have p3 : 0 ≤ (Cα + (Cβ + Cα)) * Cw * (B / 6) := by positivity
    dsimp only [Adt, C₀]; linarith
  have hAh2_le : Ah2 ≤ C₀ := by
    have p1 : 0 ≤ (1 / 2 + 3 * B ^ 2 / 2) * B := by positivity
    have p2 : 0 ≤ |χ| * Cw ^ 3 * (B / 2) := by positivity
    have p3 : 0 ≤ |γ| * Cw ^ 2 * (B / 2) := by positivity
    have p4 : 0 ≤ BJ / 2 := by positivity
    dsimp only [Ah2, C₀]; linarith
  refine htri.trans (le_trans (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add htime hterm1) hterm2) hterm3) hcub) hJ_mid) ?_)
  have hsum_eq : (B / 2) * dtStep + |χ| * Cw ^ 3 * ((B / 2) * dtStep + (2 * B) * h ^ 2) +
      |γ| * Cw ^ 2 * ((B / 2) * dtStep + (B / 12) * h ^ 2) +
      (Cα + (Cβ + Cα)) * Cw * ((B / 6) * h ^ 2) + (3 * B ^ 2 / 2) * B * dtStep +
      (BJ / 2) * dtStep = Adt * dtStep + Ah2 * h ^ 2 := by dsimp only [Adt, Ah2]; ring
  rw [hsum_eq]
  calc Adt * dtStep + Ah2 * h ^ 2 ≤ C₀ * dtStep + C₀ * h ^ 2 := by gcongr
    _ = C₀ * (dtStep + h ^ 2) := by ring

/-- Full-grid `O(Δt + Δx²)` mesh-`L²` truncation consistency bound for `cnFullResidual` when `u`
is `IsC2TimeC5SpaceOn`, `C³` across endpoints `0, 1`, and vanishes to order `4` at `{0, 1}`. -/
theorem crankNicolson_full_truncation_meshL2Sq_bound {α β : ℝ → ℝ} {γ χ T : ℝ}
    {u J : ℝ → ℝ → ℂ} (hT : 0 < T)
    (hα : ContinuousOn α (Icc 0 T)) (hβ : ContinuousOn β (Icc 0 T))
    (hα' : ContinuousOn (deriv α) (Icc 0 T)) (hβ' : ContinuousOn (deriv β) (Icc 0 T))
    (hne : ∀ τ ∈ Icc 0 T, β τ - α τ ≠ 0)
    (hu : IsC2TimeC5SpaceOn u T)
    (hvan : ∀ s ∈ Icc 0 T, ∀ m ≤ 4,
      iteratedDerivWithin m (fun y ↦ u y s) (Icc 0 1) 0 = 0 ∧
      iteratedDerivWithin m (fun y ↦ u y s) (Icc 0 1) 1 = 0)
    (hbdry : ∀ s ∈ Icc 0 T, ContDiffAt ℝ 3 (fun y ↦ u y s) 0 ∧ ContDiffAt ℝ 3 (fun y ↦ u y s) 1)
    (hJ : ∀ x ∈ Icc 0 1, ContDiffOn ℝ 1 (fun s ↦ J x s) (Icc 0 T))
    (hJc : ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun τ ↦ J p.1 τ) (Icc 0 T) p.2)
      (Icc 0 1 ×ˢ Icc 0 T))
    (hpde : ∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 T, hnlsOp α β γ χ u x s = Complex.I * J x s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 4 ≤ M → ∀ t dtStep : ℝ, 0 ≤ t → 0 < dtStep → t + dtStep ≤ T →
      Real.sqrt (meshL2Sq (1 / (M : ℝ))
        (cnFullResidual α β M (1 / (M : ℝ)) dtStep χ γ t u J)) ≤
        C * (dtStep + (1 / (M : ℝ)) ^ 2) := by
  have hkrect : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc 0 T) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨hc0, hct, hctt, hctxx, hctxxx, hcx3, hcx4, hcx5, hu_reg⟩ :=
    isC2TimeC5SpaceOn_iff.1 hu
  obtain ⟨B₀, hB₀⟩ := hkrect.exists_bound_of_continuousOn hc0
  obtain ⟨B_t, hB_t⟩ := hkrect.exists_bound_of_continuousOn hct
  obtain ⟨B_tt, hB_tt⟩ := hkrect.exists_bound_of_continuousOn hctt
  obtain ⟨B_txx, hB_txx⟩ := hkrect.exists_bound_of_continuousOn hctxx
  obtain ⟨B_txxx, hB_txxx⟩ := hkrect.exists_bound_of_continuousOn hctxxx
  obtain ⟨B_3, hB_3⟩ := hkrect.exists_bound_of_continuousOn hcx3
  obtain ⟨B_4, hB_4⟩ := hkrect.exists_bound_of_continuousOn hcx4
  obtain ⟨B_5, hB_5⟩ := hkrect.exists_bound_of_continuousOn hcx5
  obtain ⟨BJ₀, hBJ₀⟩ := hkrect.exists_bound_of_continuousOn hJc
  obtain ⟨Cw₀, hCw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_widthInv hα hβ hne)
  obtain ⟨Cα₀, hCα⟩ := isCompact_Icc.exists_bound_of_continuousOn hα'
  obtain ⟨Cβ₀, hCβ⟩ := isCompact_Icc.exists_bound_of_continuousOn hβ'
  set B : ℝ := max 0 B₀ + max 0 B_t + max 0 B_tt + max 0 B_txx + max 0 B_txxx + max 0 B_3 +
    max 0 B_4 + max 0 B_5
  set BJ : ℝ := max 0 BJ₀; set Cw : ℝ := max 0 Cw₀; set Cα : ℝ := max 0 Cα₀; set Cβ : ℝ := max 0 Cβ₀
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  have hB : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 T,
      ‖u x s‖ ≤ B ∧ ‖derivWithin (fun τ ↦ u x τ) (Icc 0 T) s‖ ≤ B ∧
      ‖iteratedDerivWithin 2 (fun τ ↦ u x τ) (Icc 0 T) s‖ ≤ B ∧
      ‖derivWithin (fun τ ↦ dxx u x τ) (Icc 0 T) s‖ ≤ B ∧
      ‖derivWithin (fun τ ↦ dxxx u x τ) (Icc 0 T) s‖ ≤ B ∧
      ‖iteratedDerivWithin 3 (fun y ↦ u y s) (Icc 0 1) x‖ ≤ B ∧
      ‖iteratedDerivWithin 4 (fun y ↦ u y s) (Icc 0 1) x‖ ≤ B ∧
      ‖iteratedDerivWithin 5 (fun y ↦ u y s) (Icc 0 1) x‖ ≤ B := fun x hx s hs ↦ by
    have hdt_eq : derivWithin (fun τ ↦ u x τ) (Icc 0 T) s = dt u x s :=
      ((hu_reg.2 x hx).2.1 s hs).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT s hs)
    have hp : (x, s) ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 T := ⟨hx, hs⟩
    rw [hdt_eq]
    exact le_sum_eight_max (hB₀ (x, s) hp) (hB_t (x, s) hp) (hB_tt (x, s) hp)
      (hB_txx (x, s) hp) (hB_txxx (x, s) hp) (hB_3 (x, s) hp) (hB_4 (x, s) hp) (hB_5 (x, s) hp)
  set C₀ : ℝ := (1 / 2 + 3 * B ^ 2 / 2) * B + |χ| * Cw ^ 3 * (B / 2 + 2 * B) +
    |γ| * Cw ^ 2 * (B / 2 + B / 12) + (Cα + (Cβ + Cα)) * Cw * (B / 6) + BJ / 2
  have hCw0 : 0 ≤ Cw := le_max_left _ _; have hCα0 : 0 ≤ Cα := le_max_left _ _
  have hCβ0 : 0 ≤ Cβ := le_max_left _ _; have hBJ0 : 0 ≤ BJ := le_max_left _ _
  have hC₀0 : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  refine ⟨2 * C₀, by positivity, fun M hM t dtStep ht0 hdt hT_le ↦ ?_⟩
  refine meshL2Sq_of_pointwise_le hM hC₀0 hdt.le fun k ↦
    pointwise_full_res_norm_le hT hB0 hBJ0 hCw0 hCα0 hCβ0 hB hu_reg hvan hbdry hJ
      (fun p hp ↦ (hBJ₀ p hp).trans (le_max_right _ _))
      (fun τ hτ ↦ by simpa only [Real.norm_eq_abs] using (hCw τ hτ).trans (le_max_right _ _))
      (fun τ hτ ↦ by simpa only [Real.norm_eq_abs] using (hCα τ hτ).trans (le_max_right _ _))
      (fun τ hτ ↦ by simpa only [Real.norm_eq_abs] using (hCβ τ hτ).trans (le_max_right _ _))
      hpde hM ht0 hdt hT_le k

/-- Homogeneous (`J = 0`) specialization of `crankNicolson_full_truncation_meshL2Sq_bound`. -/
theorem crankNicolson_full_truncation_meshL2Sq_bound_homog {α β : ℝ → ℝ} {γ χ T : ℝ}
    {u : ℝ → ℝ → ℂ} (hT : 0 < T)
    (hα : ContinuousOn α (Icc 0 T)) (hβ : ContinuousOn β (Icc 0 T))
    (hα' : ContinuousOn (deriv α) (Icc 0 T)) (hβ' : ContinuousOn (deriv β) (Icc 0 T))
    (hne : ∀ τ ∈ Icc 0 T, β τ - α τ ≠ 0)
    (hu : IsC2TimeC5SpaceOn u T)
    (hvan : ∀ s ∈ Icc 0 T, ∀ m ≤ 4,
      iteratedDerivWithin m (fun y ↦ u y s) (Icc 0 1) 0 = 0 ∧
      iteratedDerivWithin m (fun y ↦ u y s) (Icc 0 1) 1 = 0)
    (hbdry : ∀ s ∈ Icc 0 T, ContDiffAt ℝ 3 (fun y ↦ u y s) 0 ∧ ContDiffAt ℝ 3 (fun y ↦ u y s) 1)
    (hpde : ∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 T, hnlsOp α β γ χ u x s = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 4 ≤ M → ∀ t dtStep : ℝ, 0 ≤ t → 0 < dtStep → t + dtStep ≤ T →
      Real.sqrt (meshL2Sq (1 / (M : ℝ))
        (cnFullResidual α β M (1 / (M : ℝ)) dtStep χ γ t u 0)) ≤
        C * (dtStep + (1 / (M : ℝ)) ^ 2) :=
  crankNicolson_full_truncation_meshL2Sq_bound hT hα hβ hα' hβ' hne hu hvan hbdry
    (fun _ _ ↦ contDiffOn_const) (by simpa using (continuousOn_const :
      ContinuousOn (fun _ : ℝ × ℝ ↦ (0 : ℂ)) (Icc 0 1 ×ˢ Icc 0 T)))
    fun x hx s hs ↦ by simpa using hpde x hx s hs

/-- Time-independent smooth spatial profiles satisfy `IsC2TimeC5SpaceOn`. -/
theorem isC2TimeC5SpaceOn_timeConst {g : ℝ → ℂ} (hg : ContDiff ℝ ⊤ g) (T : ℝ) :
    IsC2TimeC5SpaceOn (fun x _ ↦ g x) T := by
  have hdt0 : dt (fun x _ ↦ g x) = fun _ _ ↦ 0 := by ext; simp [dt_apply]
  have hdxx_eq : dxx (fun x _ ↦ g x) = fun x _ ↦ iteratedDeriv 2 g x :=
    funext fun x ↦ funext fun _ ↦ dxx_apply _ _ _
  have hdxxx_eq : dxxx (fun x _ ↦ g x) = fun x _ ↦ iteratedDeriv 3 g x :=
    funext fun x ↦ funext fun _ ↦ dxxx_apply _ _ _
  have hcont_m : ∀ m : ℕ, ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDerivWithin m (fun y ↦ g y) (Icc 0 1) p.1)
      (Icc 0 1 ×ˢ Icc 0 T) := fun m ↦ by
    have hcm : Continuous (iteratedDeriv m g) := (hg.of_le le_top).continuous_iteratedDeriv' m
    refine (hcm.comp continuous_fst).continuousOn.congr fun ⟨x, _⟩ hx ↦ ?_
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hg.contDiffAt.of_le le_top) hx.1
  have hderiv_const : ∀ (c : ℂ) (τ : ℝ), derivWithin (fun _ : ℝ ↦ c) (Icc 0 T) τ = 0 :=
    fun c τ ↦ by rw [derivWithin_fun_const, Pi.zero_apply]
  refine isC2TimeC5SpaceOn_iff.2 ⟨(hg.continuous.comp continuous_fst).continuousOn,
    by rw [hdt0]; exact continuousOn_const, ?_, ?_, ?_, hcont_m 3, hcont_m 4, hcont_m 5,
    fun _ _ ↦ (hg.contDiffOn.mono (subset_univ _)).of_le (by norm_num),
    fun x _ ↦ ⟨contDiffOn_const, fun s _ ↦ by simpa [hdt0] using hasDerivAt_const s (g x),
      by rw [hdxx_eq]; exact contDiffOn_const, by rw [hdxxx_eq]; exact contDiffOn_const⟩⟩
  · have h2 : ∀ p : ℝ × ℝ, iteratedDerivWithin 2 (fun _ : ℝ ↦ g p.1) (Icc 0 T) p.2 = 0 :=
      fun p ↦ by rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_fun_const,
        show (0 : ℝ → ℂ) = fun _ ↦ (0 : ℂ) from rfl, derivWithin_fun_const, Pi.zero_apply]
    simpa only [h2] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ (0 : ℂ)) (Icc 0 1 ×ˢ Icc 0 T))
  · simpa only [hdxx_eq, hderiv_const] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ (0 : ℂ)) (Icc 0 1 ×ˢ Icc 0 T))
  · simpa only [hdxxx_eq, hderiv_const] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ (0 : ℂ)) (Icc 0 1 ×ˢ Icc 0 T))

/-- Non-vacuity of `crankNicolson_full_truncation_meshL2Sq_bound` on `quinticBubble` with
moving boundaries `α(t) = t`, `β(t) = t + 1`. -/
theorem crankNicolson_full_truncation_nonvacuous {T : ℝ} (hT : 0 < T) :
    let α : ℝ → ℝ := fun t ↦ t
    let β : ℝ → ℝ := fun t ↦ t + 1
    let u : ℝ → ℝ → ℂ := fun x _ ↦ quinticBubble x
    let J : ℝ → ℝ → ℂ := fun x _ ↦ -Complex.I * hnlsOp α β 0 1 u x 0
    u (1 / 2) 0 ≠ 0 ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 4 ≤ M → ∀ t dtStep : ℝ, 0 ≤ t → 0 < dtStep → t + dtStep ≤ T →
        Real.sqrt (meshL2Sq (1 / (M : ℝ))
          (cnFullResidual α β M (1 / (M : ℝ)) dtStep 1 0 t u J)) ≤
          C * (dtStep + (1 / (M : ℝ)) ^ 2) := by
  intro α β u J
  have hvan : ∀ s ∈ Icc 0 T, ∀ m ≤ 4,
      iteratedDerivWithin m (fun y ↦ u y s) (Icc 0 1) 0 = 0 ∧
      iteratedDerivWithin m (fun y ↦ u y s) (Icc 0 1) 1 = 0 := fun _ _ m hm ↦ by
    have hu := uniqueDiffOn_Icc zero_lt_one
    have hca : ContDiffAt ℝ m quinticBubble 0 := (contDiff_quinticBubble.of_le le_top).contDiffAt
    have hca1 : ContDiffAt ℝ m quinticBubble 1 := (contDiff_quinticBubble.of_le le_top).contDiffAt
    refine ⟨(iteratedDerivWithin_eq_iteratedDeriv hu hca (left_mem_Icc.2 zero_le_one)).trans
      (iteratedDeriv_quinticBubble_zero hm),
      (iteratedDerivWithin_eq_iteratedDeriv hu hca1 (right_mem_Icc.2 zero_le_one)).trans
      (iteratedDeriv_quinticBubble_one hm)⟩
  have hbdry : ∀ s ∈ Icc 0 T,
      ContDiffAt ℝ 3 (fun y ↦ u y s) 0 ∧ ContDiffAt ℝ 3 (fun y ↦ u y s) 1 := fun _ _ ↦
    ⟨contDiff_quinticBubble.contDiffAt.of_le (by norm_num),
      contDiff_quinticBubble.contDiffAt.of_le (by norm_num)⟩
  have hJcont : ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun τ ↦ J p.1 τ) (Icc 0 T) p.2)
      (Icc 0 1 ×ˢ Icc 0 T) := by
    have h0 : ∀ p : ℝ × ℝ, derivWithin (fun τ ↦ J p.1 τ) (Icc 0 T) p.2 = 0 := fun p ↦ by
      rw [show (fun τ ↦ J p.1 τ) = fun _ ↦ J p.1 0 from rfl, derivWithin_fun_const, Pi.zero_apply]
    exact (continuousOn_const :
      ContinuousOn (fun _ : ℝ × ℝ ↦ (0 : ℂ)) (Icc 0 1 ×ˢ Icc 0 T)).congr fun p _ ↦ h0 p
  have hpde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 T, hnlsOp α β 0 1 u x s = Complex.I * J x s := by
    intro x _ s _
    have hdt0 : ∀ τ, dt u x τ = 0 := fun τ ↦ by simp [u, dt_apply]
    have hB : coeffB α β s = 1 := by simp [α, β, coeffB_apply, widthInv_apply]
    have hB0 : coeffB α β 0 = 1 := by simp [α, β, coeffB_apply, widthInv_apply]
    have hdα : ∀ τ, deriv α τ = 1 := fun τ ↦ by simp [α]
    have hdβ : ∀ τ, deriv β τ = 1 := fun τ ↦ by simp [β]
    have hI : coeffI α β x s = -Complex.I := by
      simp [coeffI_apply, coeffL_apply, hdα, hdβ, widthInv_apply, α, β]
    have hI0 : coeffI α β x 0 = -Complex.I := by
      simp [coeffI_apply, coeffL_apply, hdα, hdβ, widthInv_apply, α, β]
    have hdx_eq : dx u x s = dx u x 0 := by rw [dx_apply, dx_apply]
    have hdxxx_eq : dxxx u x s = dxxx u x 0 := by rw [dxxx_apply, dxxx_apply]
    have hu_eq : u x s = u x 0 := rfl
    dsimp only [J]
    rw [hnlsOp_apply, hnlsOp_apply, hdt0 s, hdt0 0, hB, hB0, hI, hI0, hdx_eq, hdxxx_eq, hu_eq,
      Complex.ofReal_zero, Complex.ofReal_one]
    linear_combination (Complex.I * dxxx u x 0 + (-Complex.I) * dx u x 0 -
      ((‖u x 0‖ ^ 2 : ℝ) : ℂ) * u x 0) * Complex.I_sq
  have hα' : ContinuousOn (deriv α) (Icc 0 T) := by
    rw [show deriv α = fun _ ↦ (1 : ℝ) by ext τ; simp [α]]; exact continuousOn_const
  have hβ' : ContinuousOn (deriv β) (Icc 0 T) := by
    rw [show deriv β = fun _ ↦ (1 : ℝ) by ext τ; simp [β]]; exact continuousOn_const
  refine ⟨quinticBubble_half_ne_zero, crankNicolson_full_truncation_meshL2Sq_bound hT
    continuousOn_id (continuousOn_id.add continuousOn_const) hα' hβ'
    (fun τ _ ↦ by simp [α, β]) (isC2TimeC5SpaceOn_timeConst contDiff_quinticBubble T) hvan hbdry
    (fun _ _ ↦ contDiffOn_const) hJcont hpde⟩

end FullGridCrankNicolsonConvergence

end Papers.arxiv_2406_18793
