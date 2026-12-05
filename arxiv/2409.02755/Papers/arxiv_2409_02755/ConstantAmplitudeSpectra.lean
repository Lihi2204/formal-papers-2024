module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shikun Cui, Dmitry E. Pelinovsky,
   "Stability of standing periodic waves in the massive Thirring model", arXiv:2409.02755 (v1),
   https://arxiv.org/abs/2409.02755. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2409_02755.Defs
public import Papers.arxiv_2409_02755.PhasePlane

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_02755.LaxSpectrumProperties

/-!
# Lax and Stability Spectra for Constant-Amplitude Solutions

This module formalizes the exact Lax spectra, characteristic Laurent root sets, and spectral
stability and instability properties of the constant-amplitude standing-wave solutions of the
massive Thirring model (MTM) corresponding to $\mathrm{P}_-$, $\mathrm{P}_+$, and $\mathrm{Q}_\pm$.

## Main declarations

- `constAmpUMinus`, `constAmpVMinus`, `constAmpMinus_isStandingWaveODE`,
  `spatialHamiltonian_constAmpMinus`, `constAmpMinus_eq_polarProfile`: constant-amplitude profile
  $(U, V) = (i\sqrt{1 - \omega}, -i\sqrt{1 - \omega})$ at $\mathrm{P}_-$.
- `constAmpUPlus`, `constAmpVPlus`, `constAmpPlus_isStandingWaveODE`,
  `spatialHamiltonian_constAmpPlus`, `constAmpPlus_eq_polarProfile`: constant-amplitude profile
  $(U, V) = (\sqrt{-(1 + \omega)}, \sqrt{-(1 + \omega)})$ at $\mathrm{P}_+$.
- `zeroBackground_isStandingWaveODE`, `spatialHamiltonian_zeroBackground`,
  `spatialMomentum_zeroBackground`: the zero-amplitude standing-wave background.
- `isInLaxSpectrum_const_iff`: determinant criterion for the constant-potential Lax spectrum.
- `laxBeta2Minus`, `laxAlpha1Minus`, `prop_71_nonpos`, `prop_71_pos`,
  `characteristicP_constAmpMinus_factor_nonpos`, `characteristicP_constAmpMinus_factor_pos`,
  `cor_roots_1_nonpos`, `cor_roots_1_pos`: Lax spectrum and root factorizations for $\mathrm{P}_-$.
- `laxBeta2Plus`, `prop_72`, `not_isInLaxSpectrum_constAmpPlus_I`,
  `characteristicP_constAmpPlus_factor`, `cor_roots_2`: Lax spectrum and roots for $\mathrm{P}_+$.
- `constAmpMinus_isSpectrallyUnstable`, `constAmpPlus_laxSpectrum_stability`,
  `constAmpPlus_isSpectrallyStable`, `zeroBackground_isSpectrallyStable`: spectral instability of
  $\mathrm{P}_-$ ($\omega < 1$) and spectral stability of $\mathrm{P}_+$ ($\omega \le -1$) and the
  zero background ($\omega \in \mathbb{R}$).

## Source correspondence

- `arXiv:2409.02755v1`, Section 1 (constant-background stability claims) and Section 5: equation
  `\label{constant_1}`, Proposition `\label{pro_71}`,
  Corollary `\label{cor-roots-1}`, Remark `\label{rem-1}`, equation `\label{constant_2}`,
  Proposition `\label{pro_72}`, Corollary `\label{cor-roots-2}`, Remark `\label{rem-2}`, and the
  concluding stability remark of Section 5.3.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2409_02755

open Complex

/-! ### Constant-Amplitude Profiles for `P_-`, `P_+`, and the Zero Background -/

/-- Constant-amplitude `U`-component `U(x) = i \sqrt{1 - \omega}` at `P_-(\omega)`. -/
def constAmpUMinus (omega : ℝ) : ℝ → ℂ := fun _ ↦ I * (Real.sqrt (1 - omega) : ℂ)
/-- Constant-amplitude `V`-component `V(x) = -i \sqrt{1 - \omega}` at `P_-(\omega)`. -/
def constAmpVMinus (omega : ℝ) : ℝ → ℂ := fun _ ↦ -I * (Real.sqrt (1 - omega) : ℂ)

/-- Evaluation formula for `constAmpUMinus`. -/
@[simp] theorem constAmpUMinus_apply (omega x : ℝ) :
    constAmpUMinus omega x = I * (Real.sqrt (1 - omega) : ℂ) := rfl
/-- Evaluation formula for `constAmpVMinus`. -/
@[simp] theorem constAmpVMinus_apply (omega x : ℝ) :
    constAmpVMinus omega x = -I * (Real.sqrt (1 - omega) : ℂ) := rfl

/-- Conjugation symmetry `V = \bar{U}` for the constant-amplitude profile at `P_-`. -/
theorem constAmpVMinus_eq_conj (omega x : ℝ) :
    constAmpVMinus omega x = starRingEnd ℂ (constAmpUMinus omega x) := by
  simp [Complex.conj_I, Complex.conj_ofReal]

/-- The spatial momentum vanishes identically on the constant-amplitude profile at `P_-`. -/
theorem spatialMomentum_constAmpMinus (omega x : ℝ) :
    spatialMomentum (constAmpUMinus omega x) (constAmpVMinus omega x) = 0 := by
  rw [constAmpVMinus_eq_conj, spatialMomentum_conj]

/-- Global boundedness of the constant-amplitude spinor at `P_-`. -/
theorem isBoundedSpinor_constAmpMinus (omega : ℝ) :
    IsBoundedSpinor (constAmpUMinus omega) (constAmpVMinus omega) :=
  (isBoundedSpinor_def _ _).mpr ⟨Real.sqrt (1 - omega), fun _ ↦ by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]⟩

/-- Identification of `(constAmpUMinus, constAmpVMinus)` with the polar ansatz at `P_-(\omega)`. -/
theorem constAmpMinus_eq_polarProfile (omega x : ℝ) :
    polarProfileU (fun _ ↦ Real.sqrt (eqPointPMinus omega).2)
        (fun _ ↦ (eqPointPMinus omega).1) x = constAmpUMinus omega x ∧
      polarProfileV (fun _ ↦ Real.sqrt (eqPointPMinus omega).2)
        (fun _ ↦ (eqPointPMinus omega).1) x = constAmpVMinus omega x := by
  have hp : Complex.exp (I * ((Real.pi : ℂ) / 2)) = I := by
    rw [show I * ((Real.pi : ℂ) / 2) = ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hn : Complex.exp (-I * ((Real.pi : ℂ) / 2)) = -I := by
    rw [show -I * ((Real.pi : ℂ) / 2) = ((-(Real.pi / 2) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  exact ⟨by rw [polarProfileU_apply, eqPointPMinus_fst, eqPointPMinus_snd, hp, mul_comm]; rfl,
    by rw [polarProfileV_apply, eqPointPMinus_fst, eqPointPMinus_snd, hn, constAmpVMinus_apply]
       ring⟩

private lemma normSq_constAmpMinus {omega : ℝ} (hw : omega ≤ 1) (x : ℝ) :
    Complex.normSq (constAmpUMinus omega x) = 1 - omega ∧
      Complex.normSq (constAmpVMinus omega x) = 1 - omega := by
  have hsq := Real.mul_self_sqrt (sub_nonneg.mpr hw)
  exact ⟨by simp [Complex.normSq_mul, Complex.normSq_ofReal, hsq],
    by simp [Complex.normSq_mul, Complex.normSq_ofReal, hsq]⟩

/-- For `\omega \le 1`, `(constAmpUMinus \omega, constAmpVMinus \omega)` solves the standing-wave
spatial ODE system at frequency `\omega`. -/
theorem constAmpMinus_isStandingWaveODE {omega : ℝ} (hw : omega ≤ 1) :
    IsStandingWaveODE omega (constAmpUMinus omega) (constAmpVMinus omega) := fun x ↦ by
  rcases normSq_constAmpMinus hw x with ⟨hnu, hnv⟩
  have hdU : deriv (constAmpUMinus omega) x = 0 := deriv_const x _
  have hdV : deriv (constAmpVMinus omega) x = 0 := deriv_const x _
  exact ⟨differentiableAt_const _, differentiableAt_const _,
    by rw [hdU, hnv, constAmpUMinus_apply, constAmpVMinus_apply]; push_cast; ring,
    by rw [hdV, hnu, constAmpUMinus_apply, constAmpVMinus_apply]; push_cast; ring⟩

/-- For `\omega \le 1`, the spatial Hamiltonian at `P_-` equals `(1 - \omega)^2`. -/
theorem spatialHamiltonian_constAmpMinus {omega : ℝ} (hw : omega ≤ 1) (x : ℝ) :
    spatialHamiltonian omega (constAmpUMinus omega x) (constAmpVMinus omega x) =
      (1 - omega) ^ 2 := by
  rw [constAmpVMinus_eq_conj, spatialHamiltonian_conj, (normSq_constAmpMinus hw x).1]
  have hs : (Real.sqrt (1 - omega) : ℂ) ^ 2 = ((1 - omega : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hw)
  rw [show constAmpUMinus omega x ^ 2 = -((1 - omega : ℝ) : ℂ) by
    rw [constAmpUMinus_apply, mul_pow, Complex.I_sq, hs]; ring, Complex.neg_re,
    Complex.ofReal_re]; ring

/-- Constant-amplitude `U`-component `U(x) = \sqrt{-(1 + \omega)}` at `P_+(\omega)`. -/
def constAmpUPlus (omega : ℝ) : ℝ → ℂ := fun _ ↦ (Real.sqrt (-(1 + omega)) : ℂ)
/-- Constant-amplitude `V`-component `V(x) = \sqrt{-(1 + \omega)}` at `P_+(\omega)`. -/
def constAmpVPlus (omega : ℝ) : ℝ → ℂ := fun _ ↦ (Real.sqrt (-(1 + omega)) : ℂ)

/-- Evaluation formula for `constAmpUPlus`. -/
@[simp] theorem constAmpUPlus_apply (omega x : ℝ) :
    constAmpUPlus omega x = (Real.sqrt (-(1 + omega)) : ℂ) := rfl
/-- Evaluation formula for `constAmpVPlus`. -/
@[simp] theorem constAmpVPlus_apply (omega x : ℝ) :
    constAmpVPlus omega x = (Real.sqrt (-(1 + omega)) : ℂ) := rfl

/-- Conjugation symmetry `V = \bar{U}` for the constant-amplitude profile at `P_+`. -/
theorem constAmpVPlus_eq_conj (omega x : ℝ) :
    constAmpVPlus omega x = starRingEnd ℂ (constAmpUPlus omega x) := by simp [Complex.conj_ofReal]

/-- The spatial momentum vanishes identically on the constant-amplitude profile at `P_+`. -/
theorem spatialMomentum_constAmpPlus (omega x : ℝ) :
    spatialMomentum (constAmpUPlus omega x) (constAmpVPlus omega x) = 0 := by
  rw [constAmpVPlus_eq_conj, spatialMomentum_conj]

/-- Global boundedness of the constant-amplitude spinor at `P_+`. -/
theorem isBoundedSpinor_constAmpPlus (omega : ℝ) :
    IsBoundedSpinor (constAmpUPlus omega) (constAmpVPlus omega) :=
  (isBoundedSpinor_def _ _).mpr ⟨Real.sqrt (-(1 + omega)), fun _ ↦ by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]⟩

/-- Identification of `(constAmpUPlus, constAmpVPlus)` with the polar ansatz at `P_+(\omega)`. -/
theorem constAmpPlus_eq_polarProfile (omega x : ℝ) :
    polarProfileU (fun _ ↦ Real.sqrt (eqPointPPlus omega).2)
        (fun _ ↦ (eqPointPPlus omega).1) x = constAmpUPlus omega x ∧
      polarProfileV (fun _ ↦ Real.sqrt (eqPointPPlus omega).2)
        (fun _ ↦ (eqPointPPlus omega).1) x = constAmpVPlus omega x := by simp

private lemma normSq_constAmpPlus {omega : ℝ} (hw : omega ≤ -1) (x : ℝ) :
    Complex.normSq (constAmpUPlus omega x) = -(1 + omega) ∧
      Complex.normSq (constAmpVPlus omega x) = -(1 + omega) := by
  have hsq := Real.mul_self_sqrt (by linarith : 0 ≤ -(1 + omega))
  exact ⟨by rw [constAmpUPlus_apply, Complex.normSq_ofReal, hsq],
    by rw [constAmpVPlus_apply, Complex.normSq_ofReal, hsq]⟩

/-- For `\omega \le -1`, `(constAmpUPlus \omega, constAmpVPlus \omega)` solves the standing-wave
spatial ODE system at frequency `\omega`. -/
theorem constAmpPlus_isStandingWaveODE {omega : ℝ} (hw : omega ≤ -1) :
    IsStandingWaveODE omega (constAmpUPlus omega) (constAmpVPlus omega) := fun x ↦ by
  rcases normSq_constAmpPlus hw x with ⟨hnu, hnv⟩
  have hdU : deriv (constAmpUPlus omega) x = 0 := deriv_const x _
  have hdV : deriv (constAmpVPlus omega) x = 0 := deriv_const x _
  exact ⟨differentiableAt_const _, differentiableAt_const _,
    by rw [hdU, hnv, constAmpUPlus_apply, constAmpVPlus_apply]; push_cast; ring,
    by rw [hdV, hnu, constAmpUPlus_apply, constAmpVPlus_apply]; push_cast; ring⟩

/-- For `\omega \le -1`, the spatial Hamiltonian at `P_+` equals `(1 + \omega)^2`. -/
theorem spatialHamiltonian_constAmpPlus {omega : ℝ} (hw : omega ≤ -1) (x : ℝ) :
    spatialHamiltonian omega (constAmpUPlus omega x) (constAmpVPlus omega x) =
      (1 + omega) ^ 2 := by
  rw [constAmpVPlus_eq_conj, spatialHamiltonian_conj, (normSq_constAmpPlus hw x).1]
  have hs : (Real.sqrt (-(1 + omega)) : ℂ) ^ 2 = ((-(1 + omega) : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by linarith : 0 ≤ -(1 + omega))
  rw [constAmpUPlus_apply, hs, Complex.ofReal_re]; ring

/-- The zero-amplitude background `(0, 0)` solves the standing-wave ODE for every `\omega`. -/
theorem zeroBackground_isStandingWaveODE (omega : ℝ) :
    IsStandingWaveODE omega (fun _ ↦ 0) (fun _ ↦ 0) :=
  fun _ ↦ ⟨differentiableAt_const 0, differentiableAt_const 0, by simp, by simp⟩

/-- The spatial Hamiltonian of the zero-amplitude background vanishes identically. -/
@[simp] theorem spatialHamiltonian_zeroBackground (omega : ℝ) :
    spatialHamiltonian omega 0 0 = 0 := by simp [spatialHamiltonian_def]
/-- The spatial momentum of the zero-amplitude background vanishes identically. -/
@[simp] theorem spatialMomentum_zeroBackground :
    spatialMomentum 0 0 = 0 := by simp [spatialMomentum_def]

/-! ### Constant-Potential `2 × 2` Trace-Zero Lax Spectrum Characterization -/

private lemma hasDerivAt_exp_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  simpa [mul_comm, mul_one] using
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).const_mul c).cexp

private lemma hasDerivAt_lin2 {a b : ℂ} {p q : ℝ → ℂ} {x : ℝ}
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) :
    HasDerivAt (fun t ↦ a * p t + b * q t) (a * deriv p x + b * deriv q x) x :=
  (hp.hasDerivAt.const_mul a).add (hq.hasDerivAt.const_mul b)

private lemma norm_lin2_bdd {c1 c2 : ℂ} {f1 f2 : ℝ → ℂ} {C1 C2 : ℝ}
    (h1 : ∀ x, ‖f1 x‖ ≤ C1) (h2 : ∀ x, ‖f2 x‖ ≤ C2) :
    ∃ B : ℝ, ∀ x, ‖c1 * f1 x + c2 * f2 x‖ ≤ B :=
  ⟨‖c1‖ * C1 + ‖c2‖ * C2, fun x ↦ (norm_add_le _ _).trans <| by
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h1 x) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (h2 x) (norm_nonneg _))⟩

private lemma eq_zero_of_deriv_eq_mul_of_bounded {f : ℝ → ℂ} {mu : ℂ} (hre : mu.re ≠ 0)
    (hf : ∀ x : ℝ, DifferentiableAt ℝ f x ∧ deriv f x = mu * f x)
    (hb : ∃ C : ℝ, ∀ x : ℝ, ‖f x‖ ≤ C) : ∀ x : ℝ, f x = 0 := by
  let g : ℝ → ℂ := fun x ↦ f x * Complex.exp (-mu * (x : ℂ))
  have hg_const := is_const_of_deriv_eq_zero (f := g)
    (fun x ↦ (hf x).1.mul (hasDerivAt_exp_mul (-mu) x).differentiableAt) fun x ↦ by
      have hd : HasDerivAt g (deriv f x * Complex.exp (-mu * (x : ℂ)) +
          f x * (-mu * Complex.exp (-mu * (x : ℂ)))) x :=
        (hf x).1.hasDerivAt.mul (hasDerivAt_exp_mul (-mu) x)
      rw [hd.deriv, (hf x).2]; ring
  have hf_exp : ∀ x : ℝ, f x = f 0 * Complex.exp (mu * (x : ℂ)) := fun x ↦ by
    have hx0 := hg_const x 0
    simp only [g, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hx0
    calc f x = (f x * Complex.exp (-mu * (x : ℂ))) * Complex.exp (mu * (x : ℂ)) := by
          rw [mul_assoc, ← Complex.exp_add]; simp
      _ = f 0 * Complex.exp (mu * (x : ℂ)) := by rw [hx0]
  have hf0 : f 0 = 0 := by
    by_contra hne; have hpos : 0 < ‖f 0‖ := norm_pos_iff.mpr hne; rcases hb with ⟨C, hC⟩
    let y : ℝ := C / ‖f 0‖ + 1; have hbound := hC (y / mu.re)
    rw [hf_exp (y / mu.re), norm_mul, Complex.norm_exp,
      show (mu * ((y / mu.re : ℝ) : ℂ)).re = y by
        rw [show (mu * ((y / mu.re : ℝ) : ℂ)).re = mu.re * (y / mu.re) by simp [Complex.mul_re]]
        exact mul_div_cancel₀ _ hre] at hbound
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp y) hpos.le
    have h2 : ‖f 0‖ * (y + 1) = C + 2 * ‖f 0‖ := by dsimp only [y]; field_simp [hpos.ne']; ring
    linarith
  intro x; rw [hf_exp x, hf0, zero_mul]

private lemma exists_sq_eq (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  let r : ℝ := ‖z‖; have habs := abs_le.mp (Complex.abs_re_le_norm z)
  have hr_sq : r ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [show r ^ 2 = Complex.normSq z from Complex.sq_norm z, Complex.normSq_apply]; ring
  let a : ℝ := Real.sqrt ((r + z.re) / 2); let b0 : ℝ := Real.sqrt ((r - z.re) / 2)
  let b : ℝ := if 0 ≤ z.im then b0 else -b0
  have ha_sq : a ^ 2 = (r + z.re) / 2 := Real.sq_sqrt (by linarith)
  have hb0_sq : b0 ^ 2 = (r - z.re) / 2 := Real.sq_sqrt (by linarith)
  have hb_sq : b ^ 2 = (r - z.re) / 2 := by dsimp only [b]; split_ifs <;> simp [hb0_sq]
  have hab_sq : (2 * a * b0) ^ 2 = z.im ^ 2 := by nlinarith [ha_sq, hb0_sq, hr_sq]
  have hab : 2 * a * b = z.im := by
    have hnn : 0 ≤ 2 * a * b0 := by positivity
    dsimp only [b]; split_ifs with him <;>
      [rcases sq_eq_sq_iff_eq_or_eq_neg.mp hab_sq with h | h;
       (push Not at him; rcases sq_eq_sq_iff_eq_or_eq_neg.mp hab_sq with h | h)] <;> linarith
  refine ⟨(a : ℂ) + I * (b : ℂ), ?_⟩
  calc ((a : ℂ) + I * (b : ℂ)) ^ 2
      = ((a ^ 2 - b ^ 2 : ℝ) : ℂ) + ((2 * a * b : ℝ) : ℂ) * I := by
          push_cast; ring_nf; rw [Complex.I_sq]; ring
    _ = z := by rw [show a ^ 2 - b ^ 2 = z.re by linarith, hab, Complex.re_add_im]

private lemma exists_ker_vec_of_det_eq_zero {m00 m01 m10 m11 : ℂ}
    (hdet : m00 * m11 - m01 * m10 = 0) :
    ∃ p0 q0 : ℂ, (p0 ≠ 0 ∨ q0 ≠ 0) ∧ m00 * p0 + m01 * q0 = 0 ∧ m10 * p0 + m11 * q0 = 0 := by
  by_cases h0 : m01 ≠ 0 ∨ m00 ≠ 0
  · exact ⟨m01, -m00, h0.elim Or.inl (Or.inr ∘ neg_ne_zero.mpr), by ring,
      by linear_combination -hdet⟩
  · push Not at h0; rcases h0 with ⟨hm01, hm00⟩
    by_cases h1 : m11 ≠ 0 ∨ m10 ≠ 0
    · exact ⟨m11, -m10, h1.elim Or.inl (Or.inr ∘ neg_ne_zero.mpr), by simp [hm00, hm01], by ring⟩
    · push Not at h1; exact ⟨1, 0, Or.inl one_ne_zero, by simp [hm00, hm01], by simp [h1.1, h1.2]⟩

private lemma trace_zero_const_ode_zero {a00 a01 a10 a11 : ℂ} {p q : ℝ → ℂ} (htr : a11 = -a00)
    (hnot : ¬(0 ≤ (a00 * a11 - a01 * a10).re ∧ (a00 * a11 - a01 * a10).im = 0))
    (hsol : ∀ x : ℝ, DifferentiableAt ℝ p x ∧ DifferentiableAt ℝ q x ∧
      deriv p x = a00 * p x + a01 * q x ∧ deriv q x = a10 * p x + a11 * q x)
    (hb : IsBoundedSpinor p q) : ∀ x : ℝ, p x = 0 ∧ q x = 0 := by
  let detA : ℂ := a00 * a11 - a01 * a10
  have hdet_eq : detA = -(a00 ^ 2 + a01 * a10) := by dsimp only [detA]; rw [htr]; ring
  rcases exists_sq_eq (-detA) with ⟨mu, hmu⟩
  have hmu_re : mu.re ≠ 0 := fun hre0 ↦ hnot <| by
    let b : ℝ := mu.im
    have h1 : mu ^ 2 = -((b ^ 2 : ℝ) : ℂ) := by
      rw [show mu = I * (b : ℂ) from Complex.ext (by simp [hre0]) (by simp [b]),
        mul_pow, Complex.I_sq]; push_cast; ring
    have hdet_r : detA = ((b ^ 2 : ℝ) : ℂ) := neg_inj.mp (hmu.symm.trans h1)
    change 0 ≤ detA.re ∧ detA.im = 0; rw [hdet_r]; exact ⟨sq_nonneg _, rfl⟩
  have hmu_sq : a00 ^ 2 + a01 * a10 = mu ^ 2 := by rw [hdet_eq, neg_neg] at hmu; exact hmu.symm
  rcases (isBoundedSpinor_def p q).mp hb with ⟨C, hC⟩
  have hlin_zero : ∀ {c1 c2 : ℂ}, c1 * a00 + c2 * a10 = mu * c1 → c1 * a01 + c2 * a11 = mu * c2 →
      ∀ x, c1 * p x + c2 * q x = 0 := fun {c1 c2} hc1 hc2 ↦
    eq_zero_of_deriv_eq_mul_of_bounded hmu_re (fun x ↦ by
      rcases hsol x with ⟨hp, hq, hdp, hdq⟩
      have hd := hasDerivAt_lin2 (a := c1) (b := c2) hp hq
      exact ⟨hd.differentiableAt, by
        rw [hd.deriv, hdp, hdq]; linear_combination p x * hc1 + q x * hc2⟩)
      (norm_lin2_bdd (fun x ↦ (hC x).1) (fun x ↦ (hC x).2))
  have hf0 := hlin_zero (c1 := a00 + mu) (c2 := a01) (by linear_combination hmu_sq)
    (by rw [htr]; ring)
  have hg0 := hlin_zero (c1 := a10) (c2 := a11 + mu) (by rw [htr]; ring)
    (by rw [htr]; linear_combination hmu_sq)
  have hnmu : (-mu).re ≠ 0 := by simp [hmu_re]
  exact fun x ↦
    ⟨eq_zero_of_deriv_eq_mul_of_bounded hnmu (fun t ↦ ⟨(hsol t).1, by
        rw [(hsol t).2.2.1]; linear_combination hf0 t⟩) ⟨C, fun t ↦ (hC t).1⟩ x,
     eq_zero_of_deriv_eq_mul_of_bounded hnmu (fun t ↦ ⟨(hsol t).2.1, by
        rw [(hsol t).2.2.2]; linear_combination hg0 t⟩) ⟨C, fun t ↦ (hC t).2⟩ x⟩

/-- For arbitrary constant potentials `(U_0, V_0) \in \mathbb{C}^2`, `\lambda \in \sigma_L` if and
only if `\lambda \neq 0` and `\det L(U_0, V_0, \lambda)` is real and nonnegative. -/
theorem isInLaxSpectrum_const_iff (U0 V0 lam : ℂ) :
    IsInLaxSpectrum (fun _ ↦ U0) (fun _ ↦ V0) lam ↔
      lam ≠ 0 ∧ 0 ≤ (Matrix.det (laxMatrixL U0 V0 lam)).re ∧
        (Matrix.det (laxMatrixL U0 V0 lam)).im = 0 := by
  let L := laxMatrixL U0 V0 lam
  have htr : L 1 1 = -L 0 0 := by simp only [L, laxMatrixL_00, laxMatrixL_11]; ring
  constructor
  · rintro ⟨hlam, p, q, hsol, hb, x0, hx0⟩; refine ⟨hlam, ?_⟩; by_contra hnot
    rw [Matrix.det_fin_two] at hnot
    rcases trace_zero_const_ode_zero htr hnot ((isLaxSpectralSolution_def _ _ _ _ _).mp hsol)
        hb x0 with ⟨hp0, hq0⟩
    exact hx0.elim (fun h ↦ h hp0) (fun h ↦ h hq0)
  · rintro ⟨hlam, hre, him⟩; let kappa : ℝ := Real.sqrt (Matrix.det L).re
    have hdet_c : Matrix.det L = ((kappa ^ 2 : ℝ) : ℂ) := by
      rw [Real.sq_sqrt hre]; exact Complex.ext rfl (him.trans (Complex.ofReal_im _).symm)
    have hm_det : (L 0 0 - I * (kappa : ℂ)) * (L 1 1 - I * (kappa : ℂ)) - L 0 1 * L 1 0 = 0 := by
      rw [Matrix.det_fin_two] at hdet_c; rw [htr] at hdet_c ⊢
      calc (L 0 0 - I * (kappa : ℂ)) * (-L 0 0 - I * (kappa : ℂ)) - L 0 1 * L 1 0
          = (L 0 0 * (-L 0 0) - L 0 1 * L 1 0) - ((kappa ^ 2 : ℝ) : ℂ) := by
              push_cast; ring_nf; rw [Complex.I_sq]; ring
        _ = 0 := by rw [hdet_c, sub_self]
    rcases exists_ker_vec_of_det_eq_zero hm_det with ⟨p0, q0, hpq0, hker0, hker1⟩
    let E : ℝ → ℂ := fun x ↦ Complex.exp ((I * (kappa : ℂ)) * (x : ℂ))
    have hnormE : ∀ x : ℝ, ‖E x‖ = 1 := fun x ↦ by
      dsimp only [E]; rw [show (I * (kappa : ℂ)) * (x : ℂ) = ((kappa * x : ℝ) : ℂ) * I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    refine (isInLaxSpectrum_def _ _ _).mpr ⟨hlam, fun x ↦ p0 * E x, fun x ↦ q0 * E x, ?_,
      (isBoundedSpinor_def _ _).mpr ⟨max ‖p0‖ ‖q0‖, fun x ↦
        ⟨by simp [hnormE x], by simp [hnormE x]⟩⟩, 0, by simpa [E] using hpq0⟩
    intro x; have hexp := hasDerivAt_exp_mul (I * (kappa : ℂ)) x
    exact ⟨(hexp.const_mul p0).differentiableAt, (hexp.const_mul q0).differentiableAt,
      by rw [(hexp.const_mul p0).deriv]; change p0 * (_ * E x) = _; linear_combination -E x * hker0,
      by rw [(hexp.const_mul q0).deriv]; change q0 * (_ * E x) = _; linear_combination -E x * hker1⟩

/-! ### Exact Lax Spectrum and Characteristic Roots for `P_-` -/

/-- Imaginary-axis spectral endpoint `\beta_2(\omega) = \sqrt{1 - \omega} + \sqrt{-\omega}`
associated with `P_-` for `\omega \le 0`. -/
def laxBeta2Minus (omega : ℝ) : ℝ := Real.sqrt (1 - omega) + Real.sqrt (-omega)
/-- Definitional expansion of `laxBeta2Minus`. -/
theorem laxBeta2Minus_def (omega : ℝ) :
    laxBeta2Minus omega = Real.sqrt (1 - omega) + Real.sqrt (-omega) := rfl

/-- Unit-circle spectral arc endpoint `\alpha_1(\omega) = \arccos(\sqrt{\omega})` associated
with `P_-` for `\omega \in (0, 1)`. -/
def laxAlpha1Minus (omega : ℝ) : ℝ := Real.arccos (Real.sqrt omega)
/-- Definitional expansion of `laxAlpha1Minus`. -/
theorem laxAlpha1Minus_def (omega : ℝ) :
    laxAlpha1Minus omega = Real.arccos (Real.sqrt omega) := rfl

private lemma quad_nonneg_im_zero_iff {W : ℂ} {omega : ℝ} :
    (0 ≤ ((1 / 16 : ℂ) * W * (W - 4 * (omega : ℂ))).re ∧
      ((1 / 16 : ℂ) * W * (W - 4 * (omega : ℂ))).im = 0) ↔
      W.im = 0 ∧ 0 ≤ W.re * (W.re - 4 * omega) := by
  have hre : ((1 / 16 : ℂ) * W * (W - 4 * (omega : ℂ))).re =
      (1 / 16 : ℝ) * (W.re * (W.re - 4 * omega) - W.im ^ 2) := by
    simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, Complex.sub_im]; norm_num; ring
  have him : ((1 / 16 : ℂ) * W * (W - 4 * (omega : ℂ))).im =
      (1 / 8 : ℝ) * W.im * (W.re - 2 * omega) := by
    simp only [Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.sub_re]; norm_num; ring
  rw [hre, him]; constructor
  · rintro ⟨h1, h2⟩
    have him0 : W.im = 0 := by
      by_contra hne
      have hx : W.re = 2 * omega := (mul_eq_zero.mp h2).resolve_left
        (mul_ne_zero (by norm_num) hne) |> fun h ↦ by linarith
      rw [hx] at h1; nlinarith [sq_pos_of_ne_zero hne, sq_nonneg omega]
    exact ⟨him0, by rw [him0] at h1; linarith⟩
  · rintro ⟨him0, h1⟩; rw [him0]; exact ⟨by linarith, by ring⟩

private lemma add_sub_inv_re_im {lam : ℂ} (hlam : lam ≠ 0) (s : ℝ) :
    (lam + (s : ℂ) * lam⁻¹).re = lam.re * (1 + s * (Complex.normSq lam)⁻¹) ∧
      (lam + (s : ℂ) * lam⁻¹).im = lam.im * (1 - s * (Complex.normSq lam)⁻¹) := by
  have hinv : lam⁻¹ = starRingEnd ℂ lam * ((Complex.normSq lam)⁻¹ : ℂ) := by
    apply mul_left_cancel₀ hlam
    rw [mul_inv_cancel₀ hlam, ← mul_assoc, Complex.mul_conj, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, mul_inv_cancel₀ (Complex.normSq_pos.mpr hlam).ne', Complex.ofReal_one]
  rw [hinv, ← Complex.ofReal_inv]
  exact ⟨by simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul]; ring,
    by simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, zero_mul]; ring⟩

private lemma beta_band_iff {beta beta2 : ℝ} (hb2 : 1 ≤ beta2) :
    0 ≤ (beta ^ 2 - beta2 ^ 2) * (beta ^ 2 - beta2⁻¹ ^ 2) ↔
      beta2 ≤ |beta| ∨ |beta| ≤ beta2⁻¹ := by
  have hinv_pos : 0 < beta2⁻¹ := inv_pos.mpr (by linarith)
  have hinv_le : beta2⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb2
  have hinv_sq : beta2⁻¹ ^ 2 ≤ beta2 ^ 2 := sq_le_sq' (by linarith) (by linarith)
  constructor
  · intro hprod; by_contra hnot; push Not at hnot
    have h1 : beta ^ 2 < beta2 ^ 2 := by
      simpa [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg beta]) hnot.1
    have h2 : beta2⁻¹ ^ 2 < beta ^ 2 := by simpa [sq_abs] using sq_lt_sq' (by linarith) hnot.2
    nlinarith
  · rintro (hge | hle)
    · have h1 : beta2 ^ 2 ≤ beta ^ 2 := by simpa [sq_abs] using sq_le_sq' (by linarith) hge
      exact mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (by linarith))
    · have h2 : beta ^ 2 ≤ beta2⁻¹ ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg beta]) hle
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by linarith)) (sub_nonpos.mpr h2)

private lemma sqrt_sum_inv_props {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) (hdiff : x - y = 1) :
    1 ≤ Real.sqrt x + Real.sqrt y ∧
      (Real.sqrt x + Real.sqrt y) ^ 2 + (Real.sqrt x + Real.sqrt y)⁻¹ ^ 2 = 2 * (x + y) := by
  have hsx : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
  have hsy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
  have hge1 : 1 ≤ Real.sqrt x := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  have hpos : 0 < Real.sqrt x + Real.sqrt y := by linarith [Real.sqrt_nonneg y]
  have hconj : (Real.sqrt x + Real.sqrt y) * (Real.sqrt x - Real.sqrt y) = 1 := by nlinarith
  have hinv : (Real.sqrt x + Real.sqrt y)⁻¹ = Real.sqrt x - Real.sqrt y :=
    mul_left_cancel₀ hpos.ne' (by rw [mul_inv_cancel₀ hpos.ne', hconj])
  exact ⟨by linarith [Real.sqrt_nonneg y], by rw [hinv]; nlinarith⟩

private lemma laxBeta2Minus_props {omega : ℝ} (hw : omega ≤ 0) :
    1 ≤ laxBeta2Minus omega ∧
      (laxBeta2Minus omega) ^ 2 + (laxBeta2Minus omega)⁻¹ ^ 2 = 2 - 4 * omega := by
  rcases sqrt_sum_inv_props (x := 1 - omega) (y := -omega) (by linarith) (by linarith) (by ring)
    with ⟨h1, h2⟩
  exact ⟨h1, by rw [laxBeta2Minus_def]; linarith⟩

private lemma det_laxMatrixL_constAmpMinus {omega : ℝ} {lam : ℂ}
    (hw : omega ≤ 1) (hlam : lam ≠ 0) :
    Matrix.det (laxMatrixL (constAmpUMinus omega 0) (constAmpVMinus omega 0) lam) =
      (1 / 16 : ℂ) * (lam + lam⁻¹) ^ 2 * ((lam + lam⁻¹) ^ 2 - 4 * (omega : ℂ)) := by
  rcases normSq_constAmpMinus hw 0 with ⟨hnu, hnv⟩
  have hs : (Real.sqrt (1 - omega) : ℂ) ^ 2 = ((1 - omega : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hw)
  rw [Matrix.det_fin_two, laxMatrixL_00, laxMatrixL_01, laxMatrixL_10, laxMatrixL_11,
    hnu, hnv, constAmpUMinus_apply, constAmpVMinus_apply]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  field_simp [hlam]; ring_nf; rw [Complex.I_sq, hs]; push_cast; ring

private lemma beta_quad_factor {beta b2 c : ℝ} (hb0 : beta ≠ 0) (hb2 : 1 ≤ b2)
    (hsum : b2 ^ 2 + b2⁻¹ ^ 2 = c) :
    (beta ^ 2 - b2 ^ 2) * (beta ^ 2 - b2⁻¹ ^ 2) = beta ^ 2 * (beta ^ 2 + beta⁻¹ ^ 2 - c) := by
  have hinv : b2 * b2⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  calc (beta ^ 2 - b2 ^ 2) * (beta ^ 2 - b2⁻¹ ^ 2)
      = beta ^ 4 - (b2 ^ 2 + b2⁻¹ ^ 2) * beta ^ 2 + (b2 * b2⁻¹) ^ 2 := by ring
    _ = beta ^ 4 - c * beta ^ 2 + 1 := by rw [hsum, hinv]; ring
    _ = beta ^ 2 * (beta ^ 2 + beta⁻¹ ^ 2 - c) := by field_simp [hb0]; ring

private lemma z_sq_nonneg_decomp {lam : ℂ} (hlam : lam ≠ 0) (s omega : ℝ)
    (hs : s = 1 ∨ s = -1) :
    (((lam + (s : ℂ) * lam⁻¹) ^ 2).im = 0 ∧
      0 ≤ ((lam + (s : ℂ) * lam⁻¹) ^ 2).re *
        (((lam + (s : ℂ) * lam⁻¹) ^ 2).re - 4 * omega)) ↔
      (lam.im = 0 ∧
        0 ≤ (lam.re + s * lam.re⁻¹) ^ 2 * ((lam.re + s * lam.re⁻¹) ^ 2 - 4 * omega)) ∨
      (lam.re = 0 ∧
        0 ≤ (lam.im - s * lam.im⁻¹) ^ 2 * ((lam.im - s * lam.im⁻¹) ^ 2 + 4 * omega)) ∨
      (‖lam‖ = 1 ∧ 0 ≤ (if s = 1 then (4 * lam.re ^ 2) * (4 * lam.re ^ 2 - 4 * omega)
        else (4 * lam.im ^ 2) * (4 * lam.im ^ 2 + 4 * omega))) := by
  set Z := lam + (s : ℂ) * lam⁻¹
  rcases add_sub_inv_re_im hlam s with ⟨hZre, hZim⟩
  have hnsq_pos : 0 < Complex.normSq lam := Complex.normSq_pos.mpr hlam
  have hW_im : (Z ^ 2).im = 2 * Z.re * Z.im := by rw [sq, Complex.mul_im]; ring
  have hW_re : (Z ^ 2).re = Z.re ^ 2 - Z.im ^ 2 := by rw [sq, Complex.mul_re]; ring
  have him_br : lam.im = 0 → Z.re = lam.re + s * lam.re⁻¹ ∧ Z.im = 0 := fun hi0 ↦ by
    have hr0 : lam.re ≠ 0 := fun hr0 ↦ hlam (Complex.ext hr0 hi0)
    exact ⟨by rw [hZre, Complex.normSq_apply, hi0]; field_simp [hr0]; ring,
      by rw [hZim, hi0, zero_mul]⟩
  have hre_br : lam.re = 0 → Z.re = 0 ∧ Z.im = lam.im - s * lam.im⁻¹ := fun hr0 ↦ by
    have hi0 : lam.im ≠ 0 := fun hi0 ↦ hlam (Complex.ext hr0 hi0)
    exact ⟨by rw [hZre, hr0, zero_mul],
      by rw [hZim, Complex.normSq_apply, hr0]; field_simp [hi0]; ring⟩
  have hn1_br : ‖lam‖ = 1 → Z.re = (1 + s) * lam.re ∧ Z.im = (1 - s) * lam.im := fun hn1 ↦ by
    have hnsq1 : Complex.normSq lam = 1 := by rw [Complex.normSq_eq_norm_sq, hn1, one_pow]
    rw [hZre, hZim, hnsq1, inv_one]; constructor <;> ring
  constructor
  · rintro ⟨himW, hreW⟩; rw [hW_im] at himW
    rcases mul_eq_zero.mp (by linarith : Z.re * Z.im = 0) with hZre0 | hZim0
    · rcases mul_eq_zero.mp (hZre.symm.trans hZre0) with hr0 | hnorm
      · rcases hre_br hr0 with ⟨hZre', hZim'⟩
        rw [hW_re, hZre', hZim'] at hreW; exact Or.inr (Or.inl ⟨hr0, by nlinarith⟩)
      · rcases hs with rfl | rfl
        · exfalso; linarith [inv_pos.mpr hnsq_pos]
        · have hn1 : ‖lam‖ = 1 := by
            rw [Complex.norm_def, inv_eq_one.mp (by linarith : (Complex.normSq lam)⁻¹ = 1),
              Real.sqrt_one]
          rcases hn1_br hn1 with ⟨hZre', hZim'⟩; rw [hW_re, hZre', hZim'] at hreW
          exact Or.inr (Or.inr ⟨hn1, by
            simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]; nlinarith⟩)
    · rcases mul_eq_zero.mp (hZim.symm.trans hZim0) with hi0 | hnorm
      · rcases him_br hi0 with ⟨hZre', hZim'⟩
        rw [hW_re, hZre', hZim'] at hreW; exact Or.inl ⟨hi0, by nlinarith⟩
      · rcases hs with rfl | rfl
        · have hn1 : ‖lam‖ = 1 := by
            rw [Complex.norm_def, inv_eq_one.mp (by linarith : (Complex.normSq lam)⁻¹ = 1),
              Real.sqrt_one]
          rcases hn1_br hn1 with ⟨hZre', hZim'⟩; rw [hW_re, hZre', hZim'] at hreW
          exact Or.inr (Or.inr ⟨hn1, by simp only [↓reduceIte]; nlinarith⟩)
        · exfalso; linarith [inv_pos.mpr hnsq_pos]
  · rintro (⟨hi0, hval⟩ | ⟨hr0, hval⟩ | ⟨hn1, hval⟩)
    · rcases him_br hi0 with ⟨hZre', hZim'⟩
      rw [hW_im, hW_re, hZre', hZim']; exact ⟨by ring, by nlinarith⟩
    · rcases hre_br hr0 with ⟨hZre', hZim'⟩
      rw [hW_im, hW_re, hZre', hZim']; exact ⟨by ring, by nlinarith⟩
    · rcases hn1_br hn1 with ⟨hZre', hZim'⟩
      rw [hW_im, hW_re, hZre', hZim']
      rcases hs with rfl | rfl
      · simp only [↓reduceIte] at hval; exact ⟨by ring, by nlinarith⟩
      · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hval; exact ⟨by ring, by nlinarith⟩

/-- Exact spatial Lax spectrum of the constant-amplitude solution at `P_-` for `\omega \le 0`. -/
theorem prop_71_nonpos {omega : ℝ} {lam : ℂ} (hw : omega ≤ 0) :
    IsInLaxSpectrum (constAmpUMinus omega) (constAmpVMinus omega) lam ↔
      lam ≠ 0 ∧ (lam.im = 0 ∨
        (lam.re = 0 ∧ (laxBeta2Minus omega ≤ |lam.im| ∨ |lam.im| ≤ (laxBeta2Minus omega)⁻¹)) ∨
        ‖lam‖ = 1) := by
  rw [show constAmpUMinus omega = fun _ ↦ constAmpUMinus omega 0 from rfl,
    show constAmpVMinus omega = fun _ ↦ constAmpVMinus omega 0 from rfl, isInLaxSpectrum_const_iff]
  by_cases hlam : lam = 0
  · subst hlam; simp
  simp only [hlam, ne_eq, not_false_eq_true, true_and]
  rw [det_laxMatrixL_constAmpMinus (by linarith) hlam, quad_nonneg_im_zero_iff,
    show lam + lam⁻¹ = lam + ((1 : ℝ) : ℂ) * lam⁻¹ by simp,
    z_sq_nonneg_decomp hlam 1 omega (Or.inl rfl)]
  rcases laxBeta2Minus_props hw with ⟨hb2_ge, hb2_sum⟩
  simp only [one_mul, ↓reduceIte]; constructor
  · rintro (⟨hi0, _⟩ | ⟨hr0, hval⟩ | ⟨hn1, _⟩)
    · exact Or.inl hi0
    · by_cases hn1 : ‖lam‖ = 1
      · exact Or.inr (Or.inr hn1)
      · refine Or.inr (Or.inl ⟨hr0, (beta_band_iff hb2_ge).mp ?_⟩)
        have hb0 : lam.im ≠ 0 := fun hi0 ↦ hlam (Complex.ext hr0 hi0)
        have hb_ne1 : lam.im ^ 2 ≠ 1 := fun h1 ↦ hn1 (by
          rw [Complex.norm_def, Complex.normSq_apply, hr0]; simp [← sq, h1])
        have hdiff_pos : 0 < (lam.im - lam.im⁻¹) ^ 2 := sq_pos_of_ne_zero fun h0 ↦
          hb_ne1 (by have := sub_eq_zero.mp h0; field_simp [hb0] at this; linarith)
        rw [beta_quad_factor hb0 hb2_ge hb2_sum, show lam.im ^ 2 + lam.im⁻¹ ^ 2 - (2 - 4 * omega) =
          (lam.im - lam.im⁻¹) ^ 2 + 4 * omega by field_simp [hb0]; ring]
        exact mul_nonneg (sq_nonneg _) (nonneg_of_mul_nonneg_right hval hdiff_pos)
    · exact Or.inr (Or.inr hn1)
  · rintro (hi0 | ⟨hr0, hband⟩ | hn1)
    · exact Or.inl ⟨hi0, mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (lam.re + lam.re⁻¹)])⟩
    · refine Or.inr (Or.inl ⟨hr0, ?_⟩)
      have hb0 : lam.im ≠ 0 := fun hi0 ↦ hlam (Complex.ext hr0 hi0)
      have hprod := (beta_band_iff hb2_ge).mpr hband
      rw [beta_quad_factor hb0 hb2_ge hb2_sum, show lam.im ^ 2 + lam.im⁻¹ ^ 2 - (2 - 4 * omega) =
        (lam.im - lam.im⁻¹) ^ 2 + 4 * omega by field_simp [hb0]; ring] at hprod
      exact mul_nonneg (sq_nonneg _) (nonneg_of_mul_nonneg_right hprod (sq_pos_of_ne_zero hb0))
    · exact Or.inr (Or.inr ⟨hn1, mul_nonneg (by positivity) (by nlinarith [sq_nonneg lam.re])⟩)

private lemma exp_I_re_im (alpha : ℝ) :
    (Complex.exp (I * (alpha : ℂ))).re = Real.cos alpha ∧
      (Complex.exp (I * (alpha : ℂ))).im = Real.sin alpha := by
  rw [show I * (alpha : ℂ) = (alpha : ℂ) * I by ring, Complex.exp_ofReal_mul_I]
  exact ⟨by simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im],
    by simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]⟩

private lemma right_arc_witness {omega : ℝ} {z : ℂ} (hz1 : ‖z‖ = 1)
    (hre : Real.sqrt omega ≤ z.re) :
    ∃ alpha ∈ Set.Icc (-laxAlpha1Minus omega) (laxAlpha1Minus omega),
      z = Complex.exp (I * (alpha : ℂ)) := by
  have hnsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z; rw [hz1, one_pow, Complex.normSq_apply] at h; linarith
  let a0 : ℝ := Real.arccos z.re
  have hcos0 : Real.cos a0 = z.re := Real.cos_arccos (by nlinarith) (by nlinarith)
  have hsin0 : Real.sin a0 = |z.im| := by
    rw [Real.sin_arccos, show 1 - z.re ^ 2 = z.im ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  let alpha : ℝ := if 0 ≤ z.im then a0 else -a0
  have ha0_le : a0 ≤ laxAlpha1Minus omega := Real.arccos_le_arccos hre
  have ha0_nn : 0 ≤ a0 := Real.arccos_nonneg _
  refine ⟨alpha, by dsimp only [alpha]; split_ifs <;> exact ⟨by linarith, by linarith⟩,
    Complex.ext ?_ ?_⟩
  · rw [(exp_I_re_im alpha).1]; dsimp only [alpha]; split_ifs <;> simp [hcos0]
  · rw [(exp_I_re_im alpha).2]; dsimp only [alpha]; split_ifs with him
    · rw [abs_of_nonneg him] at hsin0; exact hsin0.symm
    · push Not at him; rw [Real.sin_neg, hsin0, abs_of_neg him, neg_neg]

private lemma unit_circle_arc_iff {omega : ℝ} {lam : ℂ} (hw0 : 0 < omega) (hw1 : omega < 1) :
    (‖lam‖ = 1 ∧ omega ≤ lam.re ^ 2) ↔
      ∃ alpha : ℝ,
        (alpha ∈ Set.Icc (-laxAlpha1Minus omega) (laxAlpha1Minus omega) ∨
          alpha ∈ Set.Icc (Real.pi - laxAlpha1Minus omega) (Real.pi + laxAlpha1Minus omega)) ∧
        lam = Complex.exp (I * (alpha : ℂ)) := by
  let s : ℝ := Real.sqrt omega; have hs_sq : s ^ 2 = omega := Real.sq_sqrt hw0.le
  have hs_lt1 : s < 1 := (Real.sqrt_lt_sqrt hw0.le hw1).trans_eq Real.sqrt_one
  have ha1_nn : 0 ≤ laxAlpha1Minus omega := Real.arccos_nonneg s
  have ha1_pi : laxAlpha1Minus omega ≤ Real.pi := Real.arccos_le_pi s
  have hcos_a1 : Real.cos (laxAlpha1Minus omega) = s :=
    Real.cos_arccos (by linarith [Real.sqrt_nonneg omega]) (by linarith)
  constructor
  · rintro ⟨hn1, hre_sq⟩
    have habs_re : s ≤ |lam.re| := by
      have h := Real.sqrt_le_sqrt hre_sq; rwa [Real.sqrt_sq_eq_abs] at h
    rcases le_abs.mp habs_re with hpos_re | hneg_re
    · rcases right_arc_witness hn1 hpos_re with ⟨alpha, harc, hlam_eq⟩
      exact ⟨alpha, Or.inl harc, hlam_eq⟩
    · rcases right_arc_witness (z := -lam) (by simpa using hn1) (by simpa using hneg_re) with
        ⟨beta, ⟨hblo, hbhi⟩, hneg_eq⟩
      refine ⟨Real.pi + beta, Or.inr ⟨by linarith, by linarith⟩, ?_⟩
      rw [neg_eq_iff_eq_neg.mp hneg_eq, Complex.ofReal_add, mul_add, Complex.exp_add,
        show I * (Real.pi : ℂ) = (Real.pi : ℂ) * I by ring, Complex.exp_pi_mul_I]; ring
  · rintro ⟨alpha, harc, rfl⟩
    refine ⟨by rw [show I * (alpha : ℂ) = (alpha : ℂ) * I by ring, Complex.norm_exp_ofReal_mul_I],
      ?_⟩
    rw [(exp_I_re_im alpha).1, ← hs_sq]
    have hcos_bnd : ∀ t : ℝ, |t| ≤ laxAlpha1Minus omega → s ^ 2 ≤ Real.cos t ^ 2 := fun t ht ↦ by
      have hc : s ≤ Real.cos |t| := by
        rw [← hcos_a1]; exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg t, ht.trans ha1_pi⟩ ⟨ha1_nn, ha1_pi⟩ ht
      rw [Real.cos_abs] at hc; exact sq_le_sq' (by linarith [Real.sqrt_nonneg omega]) hc
    rcases harc with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · exact hcos_bnd alpha (abs_le.mpr ⟨hlo, hhi⟩)
    · rw [show alpha = (alpha - Real.pi) + Real.pi by ring, Real.cos_add_pi, neg_sq]
      exact hcos_bnd (alpha - Real.pi) (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Exact spatial Lax spectrum of the constant-amplitude solution at `P_-` for
`\omega \in (0, 1)`. -/
theorem prop_71_pos {omega : ℝ} {lam : ℂ} (hw0 : 0 < omega) (hw1 : omega < 1) :
    IsInLaxSpectrum (constAmpUMinus omega) (constAmpVMinus omega) lam ↔
      lam ≠ 0 ∧ (lam.im = 0 ∨ lam.re = 0 ∨
        ∃ alpha : ℝ,
          (alpha ∈ Set.Icc (-laxAlpha1Minus omega) (laxAlpha1Minus omega) ∨
            alpha ∈ Set.Icc (Real.pi - laxAlpha1Minus omega) (Real.pi + laxAlpha1Minus omega)) ∧
          lam = Complex.exp (I * (alpha : ℂ))) := by
  rw [show constAmpUMinus omega = fun _ ↦ constAmpUMinus omega 0 from rfl,
    show constAmpVMinus omega = fun _ ↦ constAmpVMinus omega 0 from rfl, isInLaxSpectrum_const_iff]
  by_cases hlam : lam = 0
  · subst hlam; simp
  simp only [hlam, ne_eq, not_false_eq_true, true_and]
  rw [det_laxMatrixL_constAmpMinus hw1.le hlam, quad_nonneg_im_zero_iff,
    show lam + lam⁻¹ = lam + ((1 : ℝ) : ℂ) * lam⁻¹ by simp,
    z_sq_nonneg_decomp hlam 1 omega (Or.inl rfl), ← unit_circle_arc_iff hw0 hw1]
  simp only [one_mul, ↓reduceIte]; constructor
  · rintro (⟨hi0, _⟩ | ⟨hr0, _⟩ | ⟨hn1, hval⟩)
    · exact Or.inl hi0
    · exact Or.inr (Or.inl hr0)
    · by_cases hre0 : lam.re = 0
      · exact Or.inr (Or.inl hre0)
      · exact Or.inr (Or.inr ⟨hn1, by
          have := nonneg_of_mul_nonneg_right hval (by positivity : 0 < 4 * lam.re ^ 2); linarith⟩)
  · rintro (hi0 | hr0 | ⟨hn1, hre_sq⟩)
    · refine Or.inl ⟨hi0, mul_nonneg (sq_nonneg _) ?_⟩
      have hr0 : lam.re ≠ 0 := fun h ↦ hlam (Complex.ext h hi0)
      have hid : (lam.re + lam.re⁻¹) ^ 2 - (lam.re - lam.re⁻¹) ^ 2 = 4 := by field_simp [hr0]; ring
      nlinarith [sq_nonneg (lam.re - lam.re⁻¹)]
    · exact Or.inr (Or.inl ⟨hr0, by positivity⟩)
    · exact Or.inr (Or.inr ⟨hn1, mul_nonneg (by positivity) (by linarith)⟩)

private lemma characteristicP_double_root_factor {omega b : ℝ} {lam s q1 q2 : ℂ}
    (hs2 : s ^ 2 = 1) (hb : (b : ℂ) = ((omega : ℂ) - s) ^ 2)
    (hsum : q1 + q2 = 4 * (omega : ℂ) - 2 * s) (hprod : q1 * q2 = 1) (hlam : lam ≠ 0) :
    characteristicP omega b lam =
      (1 / (4 * lam ^ 4)) * (lam ^ 2 - s) ^ 2 * (lam ^ 2 - q1) * (lam ^ 2 - q2) := by
  rw [characteristicP_def, hb]
  have hnum : (lam ^ 4 + 1 - 2 * (omega : ℂ) * lam ^ 2) ^ 2 - 4 * ((omega : ℂ) - s) ^ 2 * lam ^ 4 =
      (lam ^ 2 - s) ^ 2 * (lam ^ 4 + 1 - (4 * (omega : ℂ) - 2 * s) * lam ^ 2) := by
    linear_combination -(lam ^ 4 - (4 * (omega : ℂ) - 2 * s) * lam ^ 2 + 1) * hs2
  calc (1 / 4 : ℂ) * (lam ^ 2 + 1 / lam ^ 2 - 2 * (omega : ℂ)) ^ 2 - ((omega : ℂ) - s) ^ 2
      = (1 / (4 * lam ^ 4)) * ((lam ^ 4 + 1 - 2 * (omega : ℂ) * lam ^ 2) ^ 2 -
          4 * ((omega : ℂ) - s) ^ 2 * lam ^ 4) := by field_simp [hlam]
    _ = (1 / (4 * lam ^ 4)) * (lam ^ 2 - s) ^ 2 * (lam ^ 2 - q1) * (lam ^ 2 - q2) := by
        rw [hnum, ← hsum, ← hprod]; ring

private lemma six_roots_iff {lam r0 r1 r2 : ℂ} (hlam : lam ≠ 0) :
    (1 / (4 * lam ^ 4)) * (lam ^ 2 - r0 ^ 2) ^ 2 * (lam ^ 2 - r1 ^ 2) * (lam ^ 2 - r2 ^ 2) = 0 ↔
      lam = r0 ∨ lam = -r0 ∨ lam = r1 ∨ lam = -r1 ∨ lam = r2 ∨ lam = -r2 := by
  have hpref : (1 / (4 * lam ^ 4) : ℂ) ≠ 0 := by simp [hlam]
  simp only [mul_eq_zero, sq_eq_zero_iff, hpref, false_or, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
  tauto

/-- Multiplicity factorization of `P(\lambda)` at `b = (1 - \omega)^2` for `\omega \le 0`. -/
theorem characteristicP_constAmpMinus_factor_nonpos {omega : ℝ} {lam : ℂ}
    (hw : omega ≤ 0) (hlam : lam ≠ 0) :
    characteristicP omega ((1 - omega) ^ 2) lam =
      (1 / (4 * lam ^ 4)) * (lam ^ 2 - 1) ^ 2 *
        (lam ^ 2 - (I * (laxBeta2Minus omega : ℂ)) ^ 2) *
        (lam ^ 2 - (I * ((laxBeta2Minus omega)⁻¹ : ℂ)) ^ 2) := by
  rcases laxBeta2Minus_props hw with ⟨hb2_ge, hb2_sum⟩
  have hsum_c : (laxBeta2Minus omega : ℂ) ^ 2 + ((laxBeta2Minus omega)⁻¹ : ℂ) ^ 2 =
      2 - 4 * (omega : ℂ) := by exact_mod_cast hb2_sum
  have hprod_c : (laxBeta2Minus omega : ℂ) * ((laxBeta2Minus omega)⁻¹ : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ (by linarith : laxBeta2Minus omega ≠ 0)
  exact characteristicP_double_root_factor (s := 1) (one_pow 2) (by push_cast; ring)
    (by rw [mul_pow, mul_pow, Complex.I_sq]; linear_combination -hsum_c)
    (by calc (I * (laxBeta2Minus omega : ℂ)) ^ 2 * (I * ((laxBeta2Minus omega)⁻¹ : ℂ)) ^ 2
          = (I ^ 2) ^ 2 * ((laxBeta2Minus omega : ℂ) * ((laxBeta2Minus omega)⁻¹ : ℂ)) ^ 2 := by ring
        _ = 1 := by rw [Complex.I_sq, hprod_c]; ring) hlam

/-- Exact nonzero root set of `P(\lambda)` at `b = (1 - \omega)^2` for `\omega \le 0`. -/
theorem cor_roots_1_nonpos {omega : ℝ} {lam : ℂ} (hw : omega ≤ 0) (hlam : lam ≠ 0) :
    characteristicP omega ((1 - omega) ^ 2) lam = 0 ↔
      lam = 1 ∨ lam = -1 ∨
      lam = I * (laxBeta2Minus omega : ℂ) ∨ lam = -I * (laxBeta2Minus omega : ℂ) ∨
      lam = I * ((laxBeta2Minus omega)⁻¹ : ℂ) ∨ lam = -I * ((laxBeta2Minus omega)⁻¹ : ℂ) := by
  rw [characteristicP_constAmpMinus_factor_nonpos hw hlam,
    show lam ^ 2 - 1 = lam ^ 2 - 1 ^ 2 by ring, six_roots_iff hlam]; simp only [neg_mul]

/-- Multiplicity factorization of `P(\lambda)` at `b = (1 - \omega)^2` for `\omega \in (0, 1)`. -/
theorem characteristicP_constAmpMinus_factor_pos {omega : ℝ} {lam : ℂ}
    (hw0 : 0 < omega) (hw1 : omega < 1) (hlam : lam ≠ 0) :
    characteristicP omega ((1 - omega) ^ 2) lam =
      (1 / (4 * lam ^ 4)) * (lam ^ 2 - 1) ^ 2 *
        (lam ^ 2 - Complex.exp (I * (laxAlpha1Minus omega : ℂ)) ^ 2) *
        (lam ^ 2 - Complex.exp (-I * (laxAlpha1Minus omega : ℂ)) ^ 2) := by
  have hcos : Real.cos (laxAlpha1Minus omega) = Real.sqrt omega :=
    Real.cos_arccos (by linarith [Real.sqrt_nonneg omega])
      ((Real.sqrt_le_sqrt hw1.le).trans_eq Real.sqrt_one)
  have hcos_sq : Real.cos (laxAlpha1Minus omega) ^ 2 = omega := by rw [hcos, Real.sq_sqrt hw0.le]
  have hsin_sq : Real.sin (laxAlpha1Minus omega) ^ 2 = 1 - omega := by
    linarith [Real.sin_sq_add_cos_sq (laxAlpha1Minus omega), hcos_sq]
  let e1 : ℂ := Complex.exp (I * (laxAlpha1Minus omega : ℂ))
  let e2 : ℂ := Complex.exp (-I * (laxAlpha1Minus omega : ℂ))
  have he1 : e1 = (Real.cos (laxAlpha1Minus omega) : ℂ) +
      (Real.sin (laxAlpha1Minus omega) : ℂ) * I := by
    dsimp only [e1]; rw [show I * (laxAlpha1Minus omega : ℂ) = (laxAlpha1Minus omega : ℂ) * I
      by ring, Complex.exp_ofReal_mul_I]
  have he2 : e2 = (Real.cos (laxAlpha1Minus omega) : ℂ) -
      (Real.sin (laxAlpha1Minus omega) : ℂ) * I := by
    dsimp only [e2]; rw [show -I * (laxAlpha1Minus omega : ℂ) = ((-laxAlpha1Minus omega : ℝ) : ℂ) *
      I by push_cast; ring, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have he_sum : e1 ^ 2 + e2 ^ 2 = 4 * (omega : ℂ) - 2 * 1 := by
    calc e1 ^ 2 + e2 ^ 2
        = ((2 * (Real.cos (laxAlpha1Minus omega) ^ 2 -
            Real.sin (laxAlpha1Minus omega) ^ 2) : ℝ) : ℂ) := by
          rw [he1, he2]; push_cast; ring_nf; rw [Complex.I_sq]; ring
      _ = 4 * (omega : ℂ) - 2 * 1 := by rw [hcos_sq, hsin_sq]; push_cast; ring
  have he_prod : e1 ^ 2 * e2 ^ 2 = 1 := by
    calc e1 ^ 2 * e2 ^ 2 = (e1 * e2) ^ 2 := by ring
      _ = 1 := by dsimp only [e1, e2]; rw [← Complex.exp_add]; simp
  exact characteristicP_double_root_factor (s := 1) (one_pow 2) (by push_cast; ring)
    he_sum he_prod hlam

/-- Exact nonzero root set of `P(\lambda)` at `b = (1 - \omega)^2` for `\omega \in (0, 1)`. -/
theorem cor_roots_1_pos {omega : ℝ} {lam : ℂ}
    (hw0 : 0 < omega) (hw1 : omega < 1) (hlam : lam ≠ 0) :
    characteristicP omega ((1 - omega) ^ 2) lam = 0 ↔
      lam = 1 ∨ lam = -1 ∨
      lam = Complex.exp (I * (laxAlpha1Minus omega : ℂ)) ∨
      lam = -Complex.exp (I * (laxAlpha1Minus omega : ℂ)) ∨
      lam = Complex.exp (-I * (laxAlpha1Minus omega : ℂ)) ∨
      lam = -Complex.exp (-I * (laxAlpha1Minus omega : ℂ)) := by
  rw [characteristicP_constAmpMinus_factor_pos hw0 hw1 hlam,
    show lam ^ 2 - 1 = lam ^ 2 - 1 ^ 2 by ring, six_roots_iff hlam]

/-! ### Exact Lax Spectrum and Characteristic Roots for `P_+` -/

/-- Imaginary-axis spectral endpoint `\beta_2(\omega) = \sqrt{-(1 + \omega)} + \sqrt{-\omega}`
associated with `P_+` for `\omega \le -1`. -/
def laxBeta2Plus (omega : ℝ) : ℝ := Real.sqrt (-(1 + omega)) + Real.sqrt (-omega)
/-- Definitional expansion of `laxBeta2Plus`. -/
theorem laxBeta2Plus_def (omega : ℝ) :
    laxBeta2Plus omega = Real.sqrt (-(1 + omega)) + Real.sqrt (-omega) := rfl

private lemma laxBeta2Plus_props {omega : ℝ} (hw : omega ≤ -1) :
    1 ≤ laxBeta2Plus omega ∧
      (laxBeta2Plus omega) ^ 2 + (laxBeta2Plus omega)⁻¹ ^ 2 = -4 * omega - 2 := by
  rcases sqrt_sum_inv_props (x := -omega) (y := -(1 + omega))
    (by linarith) (by linarith) (by ring) with ⟨h1, h2⟩
  rw [add_comm (Real.sqrt (-omega)) _] at h1 h2
  rw [laxBeta2Plus_def]; exact ⟨h1, by linarith⟩

private lemma det_laxMatrixL_constAmpPlus {omega : ℝ} {lam : ℂ}
    (hw : omega ≤ -1) (hlam : lam ≠ 0) :
    Matrix.det (laxMatrixL (constAmpUPlus omega 0) (constAmpVPlus omega 0) lam) =
      (1 / 16 : ℂ) * (lam - lam⁻¹) ^ 2 * ((lam - lam⁻¹) ^ 2 - 4 * (omega : ℂ)) := by
  rcases normSq_constAmpPlus hw 0 with ⟨hnu, hnv⟩
  have ha_sq : (Real.sqrt (-(1 + omega)) : ℂ) ^ 2 = ((-(1 + omega) : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by linarith : 0 ≤ -(1 + omega))
  rw [Matrix.det_fin_two, laxMatrixL_00, laxMatrixL_01, laxMatrixL_10, laxMatrixL_11,
    hnu, hnv, constAmpUPlus_apply, constAmpVPlus_apply]; simp only [Complex.conj_ofReal]
  field_simp [hlam]; ring_nf; rw [Complex.I_sq]
  rw [show Real.sqrt (-1 - omega) = Real.sqrt (-(1 + omega)) by ring_nf, ha_sq]
  push_cast; ring

/-- Exact spatial Lax spectrum of the constant-amplitude solution at `P_+` for `\omega < -1`. -/
theorem prop_72 {omega : ℝ} {lam : ℂ} (hw : omega < -1) :
    IsInLaxSpectrum (constAmpUPlus omega) (constAmpVPlus omega) lam ↔
      lam ≠ 0 ∧ (lam.im = 0 ∨
        (lam.re = 0 ∧ (laxBeta2Plus omega ≤ |lam.im| ∨ |lam.im| ≤ (laxBeta2Plus omega)⁻¹))) := by
  rw [show constAmpUPlus omega = fun _ ↦ constAmpUPlus omega 0 from rfl,
    show constAmpVPlus omega = fun _ ↦ constAmpVPlus omega 0 from rfl, isInLaxSpectrum_const_iff]
  by_cases hlam : lam = 0
  · subst hlam; simp
  simp only [hlam, ne_eq, not_false_eq_true, true_and]
  rw [det_laxMatrixL_constAmpPlus hw.le hlam, quad_nonneg_im_zero_iff,
    show lam - lam⁻¹ = lam + ((-1 : ℝ) : ℂ) * lam⁻¹ by push_cast; ring,
    z_sq_nonneg_decomp hlam (-1) omega (Or.inr rfl)]
  rcases laxBeta2Plus_props hw.le with ⟨hb2_ge, hb2_sum⟩
  simp only [neg_mul, one_mul, sub_neg_eq_add, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
  constructor
  · rintro (⟨hi0, _⟩ | ⟨hr0, hval⟩ | ⟨hn1, hval⟩)
    · exact Or.inl hi0
    · refine Or.inr ⟨hr0, (beta_band_iff hb2_ge).mp ?_⟩
      have hb0 : lam.im ≠ 0 := fun hi0 ↦ hlam (Complex.ext hr0 hi0)
      have hsum_pos : 0 < (lam.im + lam.im⁻¹) ^ 2 := by
        have hid : (lam.im + lam.im⁻¹) ^ 2 - (lam.im - lam.im⁻¹) ^ 2 = 4 := by
          field_simp [hb0]; ring
        linarith [sq_nonneg (lam.im - lam.im⁻¹)]
      rw [beta_quad_factor hb0 hb2_ge hb2_sum, show lam.im ^ 2 + lam.im⁻¹ ^ 2 - (-4 * omega - 2) =
        (lam.im + lam.im⁻¹) ^ 2 + 4 * omega by field_simp [hb0]; ring]
      exact mul_nonneg (sq_nonneg _) (nonneg_of_mul_nonneg_right hval hsum_pos)
    · have him_le1 : lam.im ^ 2 ≤ 1 := by
        have hnsq1 : Complex.normSq lam = 1 := by rw [Complex.normSq_eq_norm_sq, hn1, one_pow]
        rw [Complex.normSq_apply] at hnsq1; nlinarith [sq_nonneg lam.re]
      exact Or.inl (sq_eq_zero_iff.mp (by nlinarith : lam.im ^ 2 = 0))
  · rintro (hi0 | ⟨hr0, hband⟩)
    · exact Or.inl ⟨hi0, mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (lam.re + -lam.re⁻¹)])⟩
    · refine Or.inr (Or.inl ⟨hr0, ?_⟩)
      have hb0 : lam.im ≠ 0 := fun hi0 ↦ hlam (Complex.ext hr0 hi0)
      have hprod := (beta_band_iff hb2_ge).mpr hband
      rw [beta_quad_factor hb0 hb2_ge hb2_sum, show lam.im ^ 2 + lam.im⁻¹ ^ 2 - (-4 * omega - 2) =
        (lam.im + lam.im⁻¹) ^ 2 + 4 * omega by field_simp [hb0]; ring] at hprod
      exact mul_nonneg (sq_nonneg _) (nonneg_of_mul_nonneg_right hprod (sq_pos_of_ne_zero hb0))

/-- For `\omega < -1`, the double characteristic roots `\pm i` do not belong to the spatial Lax
spectrum of the constant-amplitude solution at `P_+`. -/
theorem not_isInLaxSpectrum_constAmpPlus_I {omega : ℝ} (hw : omega < -1) :
    ¬ IsInLaxSpectrum (constAmpUPlus omega) (constAmpVPlus omega) I ∧
      ¬ IsInLaxSpectrum (constAmpUPlus omega) (constAmpVPlus omega) (-I) := by
  have hb2_gt : 1 < laxBeta2Plus omega := by
    rw [laxBeta2Plus_def]
    have h1 : 0 < Real.sqrt (-(1 + omega)) := Real.sqrt_pos.mpr (by linarith)
    have h2 : 1 < Real.sqrt (-omega) := Real.sqrt_one.symm.trans_lt
      (Real.sqrt_lt_sqrt zero_le_one (by linarith))
    linarith
  have hinv_lt : (laxBeta2Plus omega)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb2_gt
  have hnotI : ¬ IsInLaxSpectrum (constAmpUPlus omega) (constAmpVPlus omega) I := by
    rw [prop_72 hw]; rintro ⟨_, hi0 | ⟨_, hge | hle⟩⟩
    · simp at hi0
    · simp only [Complex.I_im, abs_one] at hge; linarith
    · simp only [Complex.I_im, abs_one] at hle; linarith
  exact ⟨hnotI, fun hneg ↦ hnotI (by simpa using isInLaxSpectrum_neg hneg)⟩

/-- Multiplicity factorization of `P(\lambda)` at `b = (1 + \omega)^2` for `\omega \le -1`. -/
theorem characteristicP_constAmpPlus_factor {omega : ℝ} {lam : ℂ}
    (hw : omega ≤ -1) (hlam : lam ≠ 0) :
    characteristicP omega ((1 + omega) ^ 2) lam =
      (1 / (4 * lam ^ 4)) * (lam ^ 2 + 1) ^ 2 *
        (lam ^ 2 - (I * (laxBeta2Plus omega : ℂ)) ^ 2) *
        (lam ^ 2 - (I * ((laxBeta2Plus omega)⁻¹ : ℂ)) ^ 2) := by
  rcases laxBeta2Plus_props hw with ⟨hb2_ge, hb2_sum⟩
  have hsum_c : (laxBeta2Plus omega : ℂ) ^ 2 + ((laxBeta2Plus omega)⁻¹ : ℂ) ^ 2 =
      -4 * (omega : ℂ) - 2 := by exact_mod_cast hb2_sum
  have hprod_c : (laxBeta2Plus omega : ℂ) * ((laxBeta2Plus omega)⁻¹ : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ (by linarith : laxBeta2Plus omega ≠ 0)
  simpa [sub_neg_eq_add] using characteristicP_double_root_factor (s := -1) (by ring)
    (by push_cast; ring) (by rw [mul_pow, mul_pow, Complex.I_sq]; linear_combination -hsum_c)
    (by calc (I * (laxBeta2Plus omega : ℂ)) ^ 2 * (I * ((laxBeta2Plus omega)⁻¹ : ℂ)) ^ 2
          = (I ^ 2) ^ 2 * ((laxBeta2Plus omega : ℂ) * ((laxBeta2Plus omega)⁻¹ : ℂ)) ^ 2 := by ring
        _ = 1 := by rw [Complex.I_sq, hprod_c]; ring) hlam

/-- Exact nonzero root set of `P(\lambda)` at `b = (1 + \omega)^2` for `\omega < -1`. -/
theorem cor_roots_2 {omega : ℝ} {lam : ℂ} (hw : omega < -1) (hlam : lam ≠ 0) :
    characteristicP omega ((1 + omega) ^ 2) lam = 0 ↔
      lam = I ∨ lam = -I ∨
      lam = I * (laxBeta2Plus omega : ℂ) ∨ lam = -I * (laxBeta2Plus omega : ℂ) ∨
      lam = I * ((laxBeta2Plus omega)⁻¹ : ℂ) ∨ lam = -I * ((laxBeta2Plus omega)⁻¹ : ℂ) := by
  rw [characteristicP_constAmpPlus_factor hw.le hlam,
    show lam ^ 2 + 1 = lam ^ 2 - I ^ 2 by rw [Complex.I_sq]; ring, six_roots_iff hlam]
  simp only [neg_mul]

/-! ### Spectral Instability of `P_-` and Spectral Stability of `P_+` and the Zero Background -/

/-- For every `\omega < 1`, the constant-amplitude standing-wave solution at `P_-` is
spectrally unstable. -/
theorem constAmpMinus_isSpectrallyUnstable {omega : ℝ} (hw : omega < 1) :
    IsSpectrallyUnstable omega (constAmpUMinus omega) (constAmpVMinus omega) := by
  let a : ℝ := Real.sqrt (1 - omega); have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have ha_sq : a ^ 2 = 1 - omega := Real.sq_sqrt (by linarith)
  let d : ℝ := Real.sqrt (omega ^ 2 + a ^ 2)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos ha_pos, sq_nonneg omega])
  have hd_sq : d ^ 2 = omega ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hlam_arg : 0 < 2 * d - (2 * omega + a ^ 2) := by
    have hdiff : (2 * d) ^ 2 - (2 * omega + a ^ 2) ^ 2 = 3 * a ^ 4 := by nlinarith [hd_sq, ha_sq]
    have hpos_sq : 0 < (2 * d) ^ 2 - (2 * omega + a ^ 2) ^ 2 := by rw [hdiff]; positivity
    by_contra hle; push Not at hle; nlinarith [hd_pos]
  let LambdaR : ℝ := Real.sqrt (2 * d - (2 * omega + a ^ 2))
  have hLam_pos : 0 < LambdaR := Real.sqrt_pos.mpr hlam_arg
  have hL2 : (LambdaR : ℂ) ^ 2 = ((2 * d - (2 * omega + a ^ 2) : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt hlam_arg.le
  have ha_c : (Real.sqrt (1 - omega) : ℂ) = (a : ℂ) := rfl
  have ha_sq_c : (a : ℂ) ^ 2 = ((1 - omega : ℝ) : ℂ) := by exact_mod_cast ha_sq
  have hd_sq_c : (d : ℂ) ^ 2 = (omega : ℂ) ^ 2 + (a : ℂ) ^ 2 := by exact_mod_cast hd_sq
  let X : ℂ := I * (LambdaR : ℂ)
  let u10 : ℂ := ((a ^ 2 * (d + a) : ℝ) : ℂ); let v10 : ℂ := -((a ^ 2 * omega : ℝ) : ℂ)
  let u20 : ℂ := (1 + (a : ℂ) + X) * (omega : ℂ) - (omega : ℂ) * ((d : ℂ) + (a : ℂ))
  let v20 : ℂ := -(1 - (a : ℂ) + X) * ((d : ℂ) + (a : ℂ)) + (omega : ℂ) ^ 2
  let E : ℝ → ℂ := fun x ↦ Complex.exp ((I * (a : ℂ)) * (x : ℂ))
  have hnormE : ∀ x : ℝ, ‖E x‖ = 1 := fun x ↦ by
    dsimp only [E]; rw [show (I * (a : ℂ)) * (x : ℂ) = ((a * x : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  let B : ℝ := max (max ‖u10‖ ‖u20‖) (max ‖v10‖ ‖v20‖)
  refine ⟨(LambdaR : ℂ), (isInStabilitySpectrum_def _ _ _ _).mpr
    ⟨fun x ↦ u10 * E x, fun x ↦ u20 * E x, fun x ↦ v10 * E x, fun x ↦ v20 * E x, ?_,
      (isBoundedPerturbation_def _ _ _ _).mpr ⟨B, fun x ↦ by
        simp only [norm_mul, hnormE x, mul_one]
        exact ⟨(le_max_left _ _).trans (le_max_left _ _),
          (le_max_right _ _).trans (le_max_left _ _),
          (le_max_left _ _).trans (le_max_right _ _),
          (le_max_right _ _).trans (le_max_right _ _)⟩⟩,
      0, Or.inl (by
        dsimp only [u10]; rw [show E 0 = 1 by simp [E], mul_one, ne_eq, Complex.ofReal_eq_zero]
        positivity)⟩, by rw [Complex.ofReal_re]; exact hLam_pos⟩
  rw [isLinearizedMTMSolution_def]; intro x; rcases normSq_constAmpMinus hw.le x with ⟨hnu, hnv⟩
  have hdE : HasDerivAt E ((I * (a : ℂ)) * E x) x := hasDerivAt_exp_mul (I * (a : ℂ)) x
  have hI3 : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
  have ha3 : (a : ℂ) ^ 3 = (a : ℂ) * ((1 - omega : ℝ) : ℂ) := by rw [pow_succ, ha_sq_c]; ring
  have ha4 : (a : ℂ) ^ 4 = ((1 - omega : ℝ) : ℂ) ^ 2 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, ha_sq_c]; ring
  have ha5 : (a : ℂ) ^ 5 = (a : ℂ) * ((1 - omega : ℝ) : ℂ) ^ 2 := by rw [pow_succ, ha4]; ring
  refine ⟨(hdE.const_mul u10).differentiableAt, (hdE.const_mul u20).differentiableAt,
    (hdE.const_mul v10).differentiableAt, (hdE.const_mul v20).differentiableAt, ?_, ?_, ?_, ?_⟩
  · rw [(hdE.const_mul u10).deriv, hnv, constAmpUMinus_apply, constAmpVMinus_apply, ha_c]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    dsimp only [u10, v10, v20, X]; push_cast; ring_nf; rw [hI3, Complex.I_sq, ha4, ha3, ha_sq_c]
    push_cast; ring
  · rw [(hdE.const_mul u20).deriv, hnv, constAmpUMinus_apply, constAmpVMinus_apply, ha_c]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    dsimp only [u20, v10, v20, X]; push_cast; ring_nf; rw [hI3, Complex.I_sq, hL2]
    push_cast; ring_nf; rw [ha4, ha3, ha_sq_c]; push_cast; ring
  · rw [(hdE.const_mul v10).deriv, hnu, constAmpUMinus_apply, constAmpVMinus_apply, ha_c]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    dsimp only [u10, u20, v10, X]; push_cast; ring_nf
    rw [hI3, Complex.I_sq, ha5, ha4, ha3, ha_sq_c]; push_cast; ring
  · rw [(hdE.const_mul v20).deriv, hnu, constAmpUMinus_apply, constAmpVMinus_apply, ha_c]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    dsimp only [u10, u20, v20, X]; push_cast; ring_nf; rw [hI3, Complex.I_sq, hL2]
    push_cast; ring_nf; rw [hd_sq_c]; ring_nf; rw [ha5, ha4, ha3, ha_sq_c]; push_cast; ring

/-- Along the spatial Lax spectrum at `P_+` for `\omega < -1`, `P(\lambda)` is real and
nonnegative, so `\Lambda^2 = -P(\lambda)` forces `\mathrm{Re}(\Lambda) = 0`. -/
theorem constAmpPlus_laxSpectrum_stability {omega : ℝ} {lam : ℂ}
    (hw : omega < -1) (hspec : IsInLaxSpectrum (constAmpUPlus omega) (constAmpVPlus omega) lam) :
    0 ≤ (characteristicP omega ((1 + omega) ^ 2) lam).re ∧
      (characteristicP omega ((1 + omega) ^ 2) lam).im = 0 ∧
      ∀ Lambda : ℂ, Lambda ^ 2 = -characteristicP omega ((1 + omega) ^ 2) lam →
        Lambda.re = 0 := by
  have hre_zero : ∀ {val : ℝ} {Lambda : ℂ}, 0 ≤ val → Lambda ^ 2 = -(val : ℂ) → Lambda.re = 0 := by
    intro val Lambda hval hLam
    have him_sq : 2 * Lambda.re * Lambda.im = 0 := by
      have h := congrArg Complex.im hLam; simp [sq, Complex.mul_im] at h; linarith
    rcases mul_eq_zero.mp (by linarith : Lambda.re * Lambda.im = 0) with h | h
    · exact h
    · have hre_sq := congrArg Complex.re hLam
      simp only [sq, Complex.mul_re, h, mul_zero, sub_zero, Complex.neg_re,
        Complex.ofReal_re] at hre_sq
      exact mul_self_eq_zero.mp (by linarith [mul_self_nonneg Lambda.re])
  rcases (prop_72 hw).mp hspec with ⟨hlam, hi0 | ⟨hre0, hband⟩⟩
  · have hr_ne : lam.re ≠ 0 := fun hr0 ↦ hlam (Complex.ext hr0 hi0)
    have hP_real : characteristicP omega ((1 + omega) ^ 2) (lam.re : ℂ) =
        (((1 / 4 : ℝ) * (lam.re ^ 2 + 1 / lam.re ^ 2 - 2 * omega) ^ 2 -
          (1 + omega) ^ 2 : ℝ) : ℂ) := by rw [characteristicP_def]; push_cast; ring
    have hge2 : 2 ≤ lam.re ^ 2 + 1 / lam.re ^ 2 := by
      have hid : lam.re ^ 2 + 1 / lam.re ^ 2 - 2 = (lam.re - 1 / lam.re) ^ 2 := by
        field_simp [hr_ne]; ring
      linarith [sq_nonneg (lam.re - 1 / lam.re)]
    have hval : 0 ≤ (1 / 4 : ℝ) * (lam.re ^ 2 + 1 / lam.re ^ 2 - 2 * omega) ^ 2 -
        (1 + omega) ^ 2 := by nlinarith
    rw [show lam = (lam.re : ℂ) from Complex.ext rfl hi0, hP_real, Complex.ofReal_re,
      Complex.ofReal_im]
    exact ⟨hval, rfl, fun Lambda hLam ↦ hre_zero hval hLam⟩
  · have hb0 : lam.im ≠ 0 := fun hi0 ↦ hlam (Complex.ext hre0 hi0)
    have hlam_eq : lam = I * (lam.im : ℂ) := Complex.ext (by simp [hre0]) (by simp)
    rcases laxBeta2Plus_props hw.le with ⟨hb2_ge, _⟩
    have hprod := (beta_band_iff hb2_ge).mpr hband
    have hI4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, Complex.I_sq]; ring
    have hP_imag : characteristicP omega ((1 + omega) ^ 2) lam =
        (((1 / (4 * lam.im ^ 4)) * (1 - lam.im ^ 2) ^ 2 *
          ((lam.im ^ 2 - laxBeta2Plus omega ^ 2) *
            (lam.im ^ 2 - (laxBeta2Plus omega)⁻¹ ^ 2)) : ℝ) : ℂ) := by
      rw [characteristicP_constAmpPlus_factor hw.le hlam]; conv_lhs => rw [hlam_eq]
      push_cast; field_simp [hb0, I_ne_zero]; ring_nf; rw [hI4, Complex.I_sq]; ring
    have hval : 0 ≤ (1 / (4 * lam.im ^ 4)) * (1 - lam.im ^ 2) ^ 2 *
        ((lam.im ^ 2 - laxBeta2Plus omega ^ 2) *
          (lam.im ^ 2 - (laxBeta2Plus omega)⁻¹ ^ 2)) := by positivity
    rw [hP_imag, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hval, rfl, fun Lambda hLam ↦ hre_zero hval hLam⟩

private lemma not_nonneg_im_zero_sq_sub_one {omega : ℝ} {Lambda : ℂ} (hre : 0 < Lambda.re) :
    ¬(0 ≤ (((omega : ℂ) + I * Lambda) ^ 2 - 1).re ∧
        (((omega : ℂ) + I * Lambda) ^ 2 - 1).im = 0) ∧
      ¬(0 ≤ (((omega : ℂ) - I * Lambda) ^ 2 - 1).re ∧
        (((omega : ℂ) - I * Lambda) ^ 2 - 1).im = 0) := by
  have haux : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ¬(0 ≤ (((omega : ℂ) + (s : ℂ) * I * Lambda) ^ 2 - 1).re ∧
        (((omega : ℂ) + (s : ℂ) * I * Lambda) ^ 2 - 1).im = 0) := by
    rintro s hs ⟨h1, h2⟩
    have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have him : (((omega : ℂ) + (s : ℂ) * I * Lambda) ^ 2 - 1).im =
        2 * s * Lambda.re * (omega - s * Lambda.im) := by
      simp only [sq, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im,
        Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]; ring
    have hre_eq : (((omega : ℂ) + (s : ℂ) * I * Lambda) ^ 2 - 1).re =
        (omega - s * Lambda.im) ^ 2 - s ^ 2 * Lambda.re ^ 2 - 1 := by
      simp only [sq, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.add_re,
        Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]; ring
    rw [him] at h2
    have hw_eq : omega - s * Lambda.im = 0 :=
      (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hs_ne) hre.ne')
    rw [hre_eq, hw_eq, hs_sq] at h1; nlinarith [sq_pos_of_pos hre]
  exact ⟨by simpa using haux 1 (Or.inl rfl),
    by simpa [sub_eq_add_neg, neg_mul] using haux (-1) (Or.inr rfl)⟩

/-- The zero-amplitude background `(0, 0)` is spectrally stable for all `\omega \in \mathbb{R}`. -/
theorem zeroBackground_isSpectrallyStable (omega : ℝ) :
    IsSpectrallyStable omega (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro Lambda hspec; by_contra hlt; push Not at hlt
  rcases not_nonneg_im_zero_sq_sub_one (omega := omega) hlt with ⟨hnot1, hnot2⟩
  rcases (isInStabilitySpectrum_def _ _ _ _).mp hspec with ⟨u1, u2, v1, v2, hlin, hbdd, x0, hx0⟩
  rcases (isBoundedPerturbation_def _ _ _ _).mp hbdd with ⟨C, hC⟩
  let z1 : ℂ := (omega : ℂ) + I * Lambda; let z2 : ℂ := (omega : ℂ) - I * Lambda
  have hsol1 : ∀ x : ℝ, DifferentiableAt ℝ u1 x ∧ DifferentiableAt ℝ v1 x ∧
      deriv u1 x = (I * z1) * u1 x + I * v1 x ∧ deriv v1 x = (-I) * u1 x + (-I * z1) * v1 x :=
    fun x ↦ by
      rcases (isLinearizedMTMSolution_def _ _ _ _ _ _ _ _).mp hlin x with
        ⟨hu1, _, hv1, _, eq1, _, eq3, _⟩
      simp only [Complex.ofReal_zero, add_zero, zero_mul, map_zero, mul_zero, one_mul] at eq1 eq3
      exact ⟨hu1, hv1,
        by calc deriv u1 x = -I * (I * deriv u1 x) := by rw [← mul_assoc]; simp
            _ = _ := by dsimp only [z1]; linear_combination -I * eq1,
        by calc deriv v1 x = I * (-I * deriv v1 x) := by rw [← mul_assoc]; simp
            _ = _ := by dsimp only [z1]; linear_combination I * eq3⟩
  have hsol2 : ∀ x : ℝ, DifferentiableAt ℝ u2 x ∧ DifferentiableAt ℝ v2 x ∧
      deriv u2 x = (-I * z2) * u2 x + (-I) * v2 x ∧ deriv v2 x = I * u2 x + (I * z2) * v2 x :=
    fun x ↦ by
      rcases (isLinearizedMTMSolution_def _ _ _ _ _ _ _ _).mp hlin x with
        ⟨_, hu2, _, hv2, _, eq2, _, eq4⟩
      simp only [Complex.ofReal_zero, add_zero, zero_mul, map_zero, mul_zero, one_mul] at eq2 eq4
      exact ⟨hu2, hv2,
        by calc deriv u2 x = I * (-I * deriv u2 x) := by rw [← mul_assoc]; simp
            _ = _ := by dsimp only [z2]; linear_combination I * eq2,
        by calc deriv v2 x = -I * (I * deriv v2 x) := by rw [← mul_assoc]; simp
            _ = _ := by dsimp only [z2]; linear_combination -I * eq4⟩
  have hdet1 : (I * z1) * (-I * z1) - I * (-I) = z1 ^ 2 - 1 := by ring_nf; rw [Complex.I_sq]; ring
  have hdet2 : (-I * z2) * (I * z2) - (-I) * I = z2 ^ 2 - 1 := by ring_nf; rw [Complex.I_sq]; ring
  rcases trace_zero_const_ode_zero (by ring) (by rwa [hdet1]) hsol1
      ⟨C, fun x ↦ ⟨(hC x).1, (hC x).2.2.1⟩⟩ x0 with ⟨hu10, hv10⟩
  rcases trace_zero_const_ode_zero (by ring) (by rwa [hdet2]) hsol2
      ⟨C, fun x ↦ ⟨(hC x).2.1, (hC x).2.2.2⟩⟩ x0 with ⟨hu20, hv20⟩
  rcases hx0 with h | h | h | h
  · exact h hu10
  · exact h hu20
  · exact h hv10
  · exact h hv20

private lemma biquad_re_ne_zero (a : ℝ) {Lambda mu : ℂ} (hre : 0 < Lambda.re)
    (hroot :
      let d1 : ℂ := (Lambda + I) ^ 2 + 1 + 2 * (a : ℂ) ^ 2
      let d2 : ℂ := (Lambda - I) ^ 2 + 1 + 2 * (a : ℂ) ^ 2
      let b0 : ℂ := 2 * (a : ℂ) ^ 2
      (mu ^ 2) ^ 2 - (d1 + d2) * mu ^ 2 + (d1 * d2 - b0 ^ 2) = 0) : mu.re ≠ 0 := by
  intro hmu0; let k : ℝ := mu.im
  have hmu_sq : mu ^ 2 = -((k ^ 2 : ℝ) : ℂ) := by
    rw [show mu = I * (k : ℂ) from Complex.ext (by simp [hmu0]) (by simp [k]),
      mul_pow, Complex.I_sq]; push_cast; ring
  have hid : ((Lambda ^ 2 + ((k ^ 2 + 2 * (1 + a ^ 2) : ℝ) : ℂ)) ^ 2 : ℂ) =
      ((4 * (k ^ 2 + (1 + a ^ 2) ^ 2) : ℝ) : ℂ) := by
    dsimp only at hroot; rw [hmu_sq] at hroot
    have hI4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, Complex.I_sq]; ring
    have hcalc : ((Lambda ^ 2 + ((k ^ 2 + 2 * (1 + a ^ 2) : ℝ) : ℂ)) ^ 2 : ℂ) -
          ((4 * (k ^ 2 + (1 + a ^ 2) ^ 2) : ℝ) : ℂ) =
        (-((k ^ 2 : ℝ) : ℂ)) ^ 2 -
          (((Lambda + I) ^ 2 + 1 + 2 * (a : ℂ) ^ 2) +
            ((Lambda - I) ^ 2 + 1 + 2 * (a : ℂ) ^ 2)) * (-((k ^ 2 : ℝ) : ℂ)) +
          (((Lambda + I) ^ 2 + 1 + 2 * (a : ℂ) ^ 2) *
            ((Lambda - I) ^ 2 + 1 + 2 * (a : ℂ) ^ 2) - (2 * (a : ℂ) ^ 2) ^ 2) := by
      push_cast; ring_nf; rw [hI4, Complex.I_sq]; ring
    linear_combination hcalc + hroot
  set X : ℂ := Lambda ^ 2 + ((k ^ 2 + 2 * (1 + a ^ 2) : ℝ) : ℂ)
  set R : ℝ := 4 * (k ^ 2 + (1 + a ^ 2) ^ 2)
  have hX_im : X.im = 0 := by
    have him := congrArg Complex.im hid; simp only [sq, Complex.mul_im, Complex.ofReal_im] at him
    rcases mul_eq_zero.mp (by linarith : X.re * X.im = 0) with hXr | hXi
    · have hre_eq := congrArg Complex.re hid
      simp only [sq, Complex.mul_re, hXr, zero_mul, zero_sub, Complex.ofReal_re] at hre_eq
      have hR_pos : 0 < R := by dsimp only [R]; positivity
      linarith [mul_self_nonneg X.im]
    · exact hXi
  have hLi0 : Lambda.im = 0 := by
    have h := hX_im; simp only [X, Complex.add_im, Complex.ofReal_im, add_zero, sq,
      Complex.mul_im] at h
    exact (mul_eq_zero.mp (by linarith : Lambda.re * Lambda.im = 0)).resolve_left hre.ne'
  have hX_re : X.re = Lambda.re ^ 2 + (k ^ 2 + 2 * (1 + a ^ 2)) := by
    simp [X, sq, Complex.mul_re, hLi0]
  have hX_sq : X.re ^ 2 = R := by
    have hre_eq := congrArg Complex.re hid
    simp only [sq, Complex.mul_re, hX_im, mul_zero, sub_zero, Complex.ofReal_re] at hre_eq
    linarith
  have hgap : R < X.re ^ 2 := by
    rw [hX_re]; dsimp only [R]
    nlinarith [sq_pos_of_pos hre, (by positivity : 0 ≤ k ^ 4 + 4 * a ^ 2 * k ^ 2)]
  linarith

private lemma second_order_step_zero {p q : ℝ → ℂ} {mu : ℂ} (hre : mu.re ≠ 0)
    (hp : ∀ x : ℝ, DifferentiableAt ℝ p x) (hdp : ∀ x : ℝ, DifferentiableAt ℝ (deriv p) x)
    (h2 : ∀ x : ℝ, deriv (deriv p) x - mu ^ 2 * p x = q x)
    (hp_bdd : ∃ C : ℝ, ∀ x : ℝ, ‖p x‖ ≤ C) (hdp_bdd : ∃ C : ℝ, ∀ x : ℝ, ‖deriv p x‖ ≤ C)
    (hq0 : ∀ x : ℝ, q x = 0) : ∀ x : ℝ, p x = 0 := by
  rcases hp_bdd with ⟨Cp, hCp⟩; rcases hdp_bdd with ⟨Cdp, hCdp⟩
  let f : ℝ → ℂ := fun x ↦ deriv p x + mu * p x
  have hf0 := eq_zero_of_deriv_eq_mul_of_bounded (f := f) hre (fun x ↦ by
    have hd : HasDerivAt f (deriv (deriv p) x + mu * deriv p x) x :=
      (hdp x).hasDerivAt.add ((hp x).hasDerivAt.const_mul mu)
    exact ⟨hd.differentiableAt, by
      rw [hd.deriv]; dsimp only [f]; linear_combination (h2 x).trans (hq0 x)⟩)
    ⟨Cdp + ‖mu‖ * max Cp 0, fun x ↦ (norm_add_le _ _).trans <| by
      rw [norm_mul]
      exact add_le_add (hCdp x)
        (mul_le_mul_of_nonneg_left ((hCp x).trans (le_max_left _ _)) (norm_nonneg _))⟩
  exact eq_zero_of_deriv_eq_mul_of_bounded (by simp [hre] : (-mu).re ≠ 0)
    (fun x ↦ ⟨hp x, by linear_combination (hf0 x : deriv p x + mu * p x = 0)⟩) ⟨Cp, hCp⟩

private lemma second_order_coupled_fst {p q : ℝ → ℂ} {cp cq b0 m1 m2 : ℂ} {C0 Dp Dq : ℝ}
    (hm1 : m1.re ≠ 0) (hm2 : m2.re ≠ 0)
    (htr : cp + cq = m1 ^ 2 + m2 ^ 2) (hdet : cp * cq - b0 ^ 2 = m1 ^ 2 * m2 ^ 2)
    (hp_d : ∀ x, DifferentiableAt ℝ p x) (hq_d : ∀ x, DifferentiableAt ℝ q x)
    (h2p : ∀ x, DifferentiableAt ℝ (deriv p) x ∧ deriv (deriv p) x = cp * p x + b0 * q x)
    (h2q : ∀ x, DifferentiableAt ℝ (deriv q) x ∧ deriv (deriv q) x = b0 * p x + cq * q x)
    (hp_b : ∀ x, ‖p x‖ ≤ C0) (hq_b : ∀ x, ‖q x‖ ≤ C0)
    (hdp_b : ∀ x, ‖deriv p x‖ ≤ Dp) (hdq_b : ∀ x, ‖deriv q x‖ ≤ Dq) : ∀ x, p x = 0 := by
  let y : ℝ → ℂ := fun x ↦ (cp - m2 ^ 2) * p x + b0 * q x
  have hdy : deriv y = fun x ↦ (cp - m2 ^ 2) * deriv p x + b0 * deriv q x :=
    funext fun x ↦ (hasDerivAt_lin2 (hp_d x) (hq_d x)).deriv
  have hy0 := second_order_step_zero (p := y) hm1
    (fun x ↦ ((hp_d x).const_mul _).add ((hq_d x).const_mul _))
    (fun x ↦ by rw [hdy]; exact ((h2p x).1.const_mul _).add ((h2q x).1.const_mul _))
    (fun x ↦ by
      have hd : HasDerivAt (deriv y)
          ((cp - m2 ^ 2) * deriv (deriv p) x + b0 * deriv (deriv q) x) x :=
        hdy ▸ hasDerivAt_lin2 (h2p x).1 (h2q x).1
      rw [hd.deriv, (h2p x).2, (h2q x).2]; dsimp only [y]
      linear_combination (cp * p x + b0 * q x) * htr - p x * hdet)
    (norm_lin2_bdd hp_b hq_b) (by rw [hdy]; exact norm_lin2_bdd hdp_b hdq_b) (fun _ ↦ rfl)
  exact second_order_step_zero hm2 hp_d (fun x ↦ (h2p x).1)
    (fun x ↦ by simp only [(h2p x).2, y]; ring) ⟨C0, hp_b⟩ ⟨Dp, hdp_b⟩ hy0

private lemma second_order_coupled_both {p q : ℝ → ℂ} {cp cq b0 m1 m2 : ℂ} {C0 Dp Dq : ℝ}
    (hm1 : m1.re ≠ 0) (hm2 : m2.re ≠ 0)
    (htr : cp + cq = m1 ^ 2 + m2 ^ 2) (hdet : cp * cq - b0 ^ 2 = m1 ^ 2 * m2 ^ 2)
    (hp_d : ∀ x, DifferentiableAt ℝ p x) (hq_d : ∀ x, DifferentiableAt ℝ q x)
    (h2p : ∀ x, DifferentiableAt ℝ (deriv p) x ∧ deriv (deriv p) x = cp * p x + b0 * q x)
    (h2q : ∀ x, DifferentiableAt ℝ (deriv q) x ∧ deriv (deriv q) x = b0 * p x + cq * q x)
    (hp_b : ∀ x, ‖p x‖ ≤ C0) (hq_b : ∀ x, ‖q x‖ ≤ C0)
    (hdp_b : ∀ x, ‖deriv p x‖ ≤ Dp) (hdq_b : ∀ x, ‖deriv q x‖ ≤ Dq) :
    (∀ x, p x = 0) ∧ (∀ x, q x = 0) :=
  ⟨second_order_coupled_fst hm1 hm2 htr hdet hp_d hq_d h2p h2q hp_b hq_b hdp_b hdq_b,
   second_order_coupled_fst (cp := cq) (cq := cp) (b0 := b0) hm1 hm2
     (by rw [add_comm, htr]) (by rw [mul_comm, hdet]) hq_d hp_d
     (fun x ↦ ⟨(h2q x).1, by rw [(h2q x).2]; ring⟩)
     (fun x ↦ ⟨(h2p x).1, by rw [(h2p x).2]; ring⟩) hq_b hp_b hdq_b hdp_b⟩

private lemma deriv_lin3_props {cA cB cC : ℂ} {f fA fB fC : ℝ → ℂ} {C0 : ℝ}
    (hf : ∀ x, deriv f x = cA * fA x + cB * fB x + cC * fC x)
    (hd : ∀ x, DifferentiableAt ℝ fA x ∧ DifferentiableAt ℝ fB x ∧ DifferentiableAt ℝ fC x)
    (hb : ∀ x, ‖fA x‖ ≤ C0 ∧ ‖fB x‖ ≤ C0 ∧ ‖fC x‖ ≤ C0) :
    (∀ x, ‖deriv f x‖ ≤ (‖cA‖ + ‖cB‖ + ‖cC‖) * C0) ∧ ∀ x, DifferentiableAt ℝ (deriv f) x ∧
      deriv (deriv f) x = cA * deriv fA x + cB * deriv fB x + cC * deriv fC x := by
  have hdf : deriv f = fun x ↦ cA * fA x + cB * fB x + cC * fC x := funext hf
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hf x]; rcases hb x with ⟨hA, hB, hC⟩
    have h1 := norm_add_le (cA * fA x + cB * fB x) (cC * fC x)
    have h2 := (norm_add_le (cA * fA x) (cB * fB x)).trans (by rw [norm_mul, norm_mul])
    have h3 := norm_mul cC (fC x)
    have hA' := mul_le_mul_of_nonneg_left hA (norm_nonneg cA)
    have hB' := mul_le_mul_of_nonneg_left hB (norm_nonneg cB)
    have hC' := mul_le_mul_of_nonneg_left hC (norm_nonneg cC); linarith
  · rcases hd x with ⟨hdA, hdB, hdC⟩
    have h2 : HasDerivAt (deriv f) (cA * deriv fA x + cB * deriv fB x + cC * deriv fC x) x :=
      hdf ▸ (((hdA.hasDerivAt.const_mul cA).add (hdB.hasDerivAt.const_mul cB)).add
        (hdC.hasDerivAt.const_mul cC))
    exact ⟨h2.differentiableAt, h2.deriv⟩

/-- For every `\omega \le -1`, the constant-amplitude standing-wave solution at `P_+` is
spectrally stable. -/
theorem constAmpPlus_isSpectrallyStable {omega : ℝ} (hw : omega ≤ -1) :
    IsSpectrallyStable omega (constAmpUPlus omega) (constAmpVPlus omega) := by
  intro Lambda hspec; by_contra hlt; push Not at hlt
  let a : ℝ := Real.sqrt (-(1 + omega))
  rcases (isInStabilitySpectrum_def _ _ _ _).mp hspec with ⟨u1, u2, v1, v2, hlin, hbdd, x0, hx0⟩
  rcases (isBoundedPerturbation_def _ _ _ _).mp hbdd with ⟨C, hC⟩; let C0 : ℝ := max C 0
  have hC0 : ∀ x, ‖u1 x‖ ≤ C0 ∧ ‖u2 x‖ ≤ C0 ∧ ‖v1 x‖ ≤ C0 ∧ ‖v2 x‖ ≤ C0 := fun x ↦
    ⟨(hC x).1.trans (le_max_left _ _), (hC x).2.1.trans (le_max_left _ _),
      (hC x).2.2.1.trans (le_max_left _ _), (hC x).2.2.2.trans (le_max_left _ _)⟩
  let c1 : ℂ := 1 + (a : ℂ) ^ 2; let c2 : ℂ := (a : ℂ) ^ 2
  have hode : ∀ x : ℝ,
      DifferentiableAt ℝ u1 x ∧ DifferentiableAt ℝ u2 x ∧
      DifferentiableAt ℝ v1 x ∧ DifferentiableAt ℝ v2 x ∧
      deriv u1 x = (-I - Lambda) * u1 x + (I * c1) * v1 x + (I * c2) * v2 x ∧
      deriv u2 x = (I - Lambda) * u2 x + (-I * c2) * v1 x + (-I * c1) * v2 x ∧
      deriv v1 x = (-I * c1) * u1 x + (-I * c2) * u2 x + (I + Lambda) * v1 x ∧
      deriv v2 x = (I * c2) * u1 x + (I * c1) * u2 x + (-I + Lambda) * v2 x := fun x ↦ by
    rcases (isLinearizedMTMSolution_def _ _ _ _ _ _ _ _).mp hlin x with
      ⟨hu1, hu2, hv1, hv2, eq1, eq2, eq3, eq4⟩
    rcases normSq_constAmpPlus hw x with ⟨hnu, hnv⟩
    rw [hnv, constAmpUPlus_apply, constAmpVPlus_apply] at eq1 eq2
    rw [hnu, constAmpUPlus_apply, constAmpVPlus_apply] at eq3 eq4
    simp only [Complex.conj_ofReal] at eq1 eq2 eq3 eq4
    have hw_a : ((omega : ℂ) + ((-(1 + omega) : ℝ) : ℂ)) = -1 := by push_cast; ring
    have ha_c : (Real.sqrt (-(1 + omega)) : ℂ) = (a : ℂ) := rfl
    rw [hw_a, ha_c] at eq1 eq2 eq3 eq4
    refine ⟨hu1, hu2, hv1, hv2, ?_, ?_, ?_, ?_⟩
    · calc deriv u1 x = -I * (I * deriv u1 x) := by rw [← mul_assoc]; simp
        _ = _ := by dsimp only [c1, c2]; linear_combination -I * eq1 + Lambda * u1 x * Complex.I_sq
    · calc deriv u2 x = I * (-I * deriv u2 x) := by rw [← mul_assoc]; simp
        _ = _ := by dsimp only [c1, c2]; linear_combination I * eq2 + Lambda * u2 x * Complex.I_sq
    · calc deriv v1 x = I * (-I * deriv v1 x) := by rw [← mul_assoc]; simp
        _ = _ := by dsimp only [c1, c2]; linear_combination I * eq3 - Lambda * v1 x * Complex.I_sq
    · calc deriv v2 x = -I * (I * deriv v2 x) := by rw [← mul_assoc]; simp
        _ = _ := by dsimp only [c1, c2]; linear_combination -I * eq4 - Lambda * v2 x * Complex.I_sq
  let d1 : ℂ := (Lambda + I) ^ 2 + 1 + 2 * (a : ℂ) ^ 2
  let d2 : ℂ := (Lambda - I) ^ 2 + 1 + 2 * (a : ℂ) ^ 2
  let b0 : ℂ := 2 * (a : ℂ) ^ 2
  rcases deriv_lin3_props (fun x ↦ (hode x).2.2.2.2.1)
    (fun x ↦ ⟨(hode x).1, (hode x).2.2.1, (hode x).2.2.2.1⟩)
    (fun x ↦ ⟨(hC0 x).1, (hC0 x).2.2.1, (hC0 x).2.2.2⟩) with ⟨hdu1_b, hdu1_d2⟩
  rcases deriv_lin3_props (fun x ↦ (hode x).2.2.2.2.2.1)
    (fun x ↦ ⟨(hode x).2.1, (hode x).2.2.1, (hode x).2.2.2.1⟩)
    (fun x ↦ ⟨(hC0 x).2.1, (hC0 x).2.2.1, (hC0 x).2.2.2⟩) with ⟨hdu2_b, hdu2_d2⟩
  rcases deriv_lin3_props (fun x ↦ (hode x).2.2.2.2.2.2.1)
    (fun x ↦ ⟨(hode x).1, (hode x).2.1, (hode x).2.2.1⟩)
    (fun x ↦ ⟨(hC0 x).1, (hC0 x).2.1, (hC0 x).2.2.1⟩) with ⟨hdv1_b, hdv1_d2⟩
  rcases deriv_lin3_props (fun x ↦ (hode x).2.2.2.2.2.2.2)
    (fun x ↦ ⟨(hode x).1, (hode x).2.1, (hode x).2.2.2.1⟩)
    (fun x ↦ ⟨(hC0 x).1, (hC0 x).2.1, (hC0 x).2.2.2⟩) with ⟨hdv2_b, hdv2_d2⟩
  let S : ℂ := d1 + d2; let P0 : ℂ := d1 * d2 - b0 ^ 2
  rcases exists_sq_eq (S ^ 2 - 4 * P0) with ⟨delta, hdelta⟩
  rcases exists_sq_eq ((S + delta) / 2) with ⟨m1, hm1⟩
  rcases exists_sq_eq ((S - delta) / 2) with ⟨m2, hm2⟩
  have hsum_m : m1 ^ 2 + m2 ^ 2 = S := by rw [hm1, hm2]; ring
  have hprod_m : m1 ^ 2 * m2 ^ 2 = P0 := by
    rw [hm1, hm2]; calc _ = (S ^ 2 - delta ^ 2) / 4 := by ring
      _ = P0 := by rw [hdelta]; ring
  have hm1_re : m1.re ≠ 0 := biquad_re_ne_zero a hlt
    (by dsimp only; change (m1 ^ 2) ^ 2 - S * m1 ^ 2 + P0 = 0; rw [← hsum_m, ← hprod_m]; ring)
  have hm2_re : m2.re ≠ 0 := biquad_re_ne_zero a hlt
    (by dsimp only; change (m2 ^ 2) ^ 2 - S * m2 ^ 2 + P0 = 0; rw [← hsum_m, ← hprod_m]; ring)
  have hd2_u1 : ∀ x, DifferentiableAt ℝ (deriv u1) x ∧ deriv (deriv u1) x = d1 * u1 x + b0 * v2 x :=
    fun x ↦ ⟨(hdu1_d2 x).1, by
      rcases hode x with ⟨_, _, _, _, du1, _, dv1, dv2⟩
      rw [(hdu1_d2 x).2, du1, dv1, dv2]; dsimp only [d1, b0, c1, c2]; ring_nf
      rw [Complex.I_sq]; ring⟩
  have hd2_v2 : ∀ x, DifferentiableAt ℝ (deriv v2) x ∧ deriv (deriv v2) x = b0 * u1 x + d2 * v2 x :=
    fun x ↦ ⟨(hdv2_d2 x).1, by
      rcases hode x with ⟨_, _, _, _, du1, du2, _, dv2⟩
      rw [(hdv2_d2 x).2, du1, du2, dv2]; dsimp only [d2, b0, c1, c2]; ring_nf
      rw [Complex.I_sq]; ring⟩
  have hd2_u2 : ∀ x, DifferentiableAt ℝ (deriv u2) x ∧ deriv (deriv u2) x = d2 * u2 x + b0 * v1 x :=
    fun x ↦ ⟨(hdu2_d2 x).1, by
      rcases hode x with ⟨_, _, _, _, _, du2, dv1, dv2⟩
      rw [(hdu2_d2 x).2, du2, dv1, dv2]; dsimp only [d2, b0, c1, c2]; ring_nf
      rw [Complex.I_sq]; ring⟩
  have hd2_v1 : ∀ x, DifferentiableAt ℝ (deriv v1) x ∧ deriv (deriv v1) x = b0 * u2 x + d1 * v1 x :=
    fun x ↦ ⟨(hdv1_d2 x).1, by
      rcases hode x with ⟨_, _, _, _, du1, du2, dv1, _⟩
      rw [(hdv1_d2 x).2, du1, du2, dv1]; dsimp only [d1, b0, c1, c2]; ring_nf
      rw [Complex.I_sq]; ring⟩
  rcases second_order_coupled_both hm1_re hm2_re hsum_m.symm hprod_m.symm
    (fun x ↦ (hode x).1) (fun x ↦ (hode x).2.2.2.1) hd2_u1 hd2_v2
    (fun x ↦ (hC0 x).1) (fun x ↦ (hC0 x).2.2.2) hdu1_b hdv2_b with ⟨hu10, hv20⟩
  rcases second_order_coupled_both hm1_re hm2_re (by rw [add_comm, hsum_m])
    (by rw [mul_comm, hprod_m]) (fun x ↦ (hode x).2.1) (fun x ↦ (hode x).2.2.1)
    hd2_u2 hd2_v1 (fun x ↦ (hC0 x).2.1) (fun x ↦ (hC0 x).2.2.1) hdu2_b hdv1_b with ⟨hu20, hv10⟩
  rcases hx0 with h | h | h | h
  · exact h (hu10 x0)
  · exact h (hu20 x0)
  · exact h (hv10 x0)
  · exact h (hv20 x0)

end Papers.arxiv_2409_02755

end
