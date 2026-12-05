module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Du Trinh, Nengkun Yu, "Adaptivity is
   not helpful for Pauli channel learning", arXiv:2403.09033, https://arxiv.org/abs/2403.09033,
   DOI: https://doi.org/10.22331/q-2025-09-24-1864. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09033.PolynomialApprox
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1D and 2D Absolute-Value Chebyshev Approximations

This module develops the 1D and 2D Chebyshev approximations of `|u|` and `|x - y|` used by the
sublinear `ℓ₁` / diamond-distance estimator in Section 3.4 of Trinh and Yu (`arXiv:2403.09033`):

- **Cosine series** `absSinSeries L α` approximating `|Real.sin α|` to uniform error
  `≤ 2 / (π * (2 L + 1))`, proved via `hasSum_fourier_series_of_summable` on `AddCircle π`;
- **1D even polynomial** `absPoly L` approximating `|u|` on `[-1, 1]` to error
  `≤ 2 / (π * (2 L + 1))` with `polyNorm (absPoly L) R ≤ 2 * (2 R + 1)^(2 L)`;
- **Factored 2D polynomial** `absSubPoly2DCoeff L` / `absSubPoly2DEval L` approximating `|x - y|`
  on `[0, 1]²` to error `≤ (2 √2 / (π L)) √(x + y) + 1 / (π² L²)` with weighted coefficient norm
  `≤ 4 * (4 R + 3)^(4 L)`.
-/

open scoped BigOperators Polynomial
open Polynomial.Chebyshev

namespace Papers.arxiv_2403_09033

public section

private lemma sum_Icc_inv_four_sq_sub_one (L : ℕ) :
    ∑ m ∈ Finset.Icc 1 L, (1 : ℝ) / (4 * (m : ℝ) ^ 2 - 1) =
      1 / 2 - 1 / (2 * (2 * (L : ℝ) + 1)) := by
  induction L with
  | zero => norm_num
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    have h1 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 2 * ((k : ℝ) + 1) + 1 ≠ 0 := by positivity
    push_cast
    have hfac : 4 * ((k : ℝ) + 1) ^ 2 - 1 = (2 * (k : ℝ) + 1) * (2 * ((k : ℝ) + 1) + 1) := by ring
    rw [hfac]
    field_simp [h1, h2]; ring

/-- Degree-`L` cosine truncation approximating `|Real.sin α|`:
`G_L(α) = 2 / π - (4 / π) * ∑_{m=1}^L cos(2 m α) / (4 m² - 1)`. -/
noncomputable def absSinSeries (L : ℕ) (α : ℝ) : ℝ :=
  2 / Real.pi - (4 / Real.pi) * ∑ m ∈ Finset.Icc 1 L,
    Real.cos (2 * (m : ℝ) * α) / (4 * (m : ℝ) ^ 2 - 1)

theorem absSinSeries_eq (L : ℕ) (α : ℝ) :
    absSinSeries L α =
      2 / Real.pi - (4 / Real.pi) * ∑ m ∈ Finset.Icc 1 L,
        Real.cos (2 * (m : ℝ) * α) / (4 * (m : ℝ) ^ 2 - 1) := by rfl

/-- Uniform Fourier approximation of `|Real.sin α|`:
`|(|Real.sin α|) - absSinSeries L α| ≤ 2 / (π * (2 L + 1))` for all `L : ℕ` and `α : ℝ`. -/
theorem abs_abs_sin_sub_absSinSeries_le (L : ℕ) (α : ℝ) :
    |(|Real.sin α|) - absSinSeries L α| ≤ 2 / (Real.pi * (2 * (L : ℝ) + 1)) := by
  have : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  let fR : ℝ → ℂ := fun x => Complex.ofReal |Real.sin x|
  have hper : Function.Periodic fR Real.pi := fun x => by
    simp [fR, Real.sin_add_pi]
  let g : C(AddCircle Real.pi, ℂ) :=
    ⟨hper.lift, continuous_coinduced_dom.mpr (by
      have hcont : Continuous fR :=
        Complex.continuous_ofReal.comp (continuous_abs.comp Real.continuous_sin)
      exact hcont.congr fun x => (hper.lift_coe x).symm)⟩
  have hcoeff : ∀ n : ℤ,
      fourierCoeff g n = Complex.ofReal ((-2 : ℝ) / (Real.pi * (4 * (n : ℝ) ^ 2 - 1))) := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral g n 0, zero_add]
    have hden_ne : (1 : ℂ) - 4 * (n : ℂ) ^ 2 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, Complex.zero_re] at hre
      have hn : 1 - 4 * (n : ℝ) ^ 2 = 0 := by
        simpa [sq] using hre
      have h4 : (4 : ℤ) * n ^ 2 = 1 := by
        have : ((4 * n ^ 2 : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
        exact Int.cast_injective this
      have h2dvd : (2 : ℤ) ∣ 1 := ⟨2 * n ^ 2, by linarith⟩
      omega
    have hint_eq :
        ∫ x in (0 : ℝ)..Real.pi,
            (fourier (T := Real.pi) (-n) (x : AddCircle Real.pi)) • g (x : AddCircle Real.pi) =
        ∫ x in (0 : ℝ)..Real.pi,
            Complex.exp (-(2 * (n : ℂ) * (x : ℂ) * Complex.I)) * Complex.sin (x : ℂ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at hx
      have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2
      simp only [g, ContinuousMap.coe_mk, Function.Periodic.lift_coe, fR, abs_of_nonneg hsin_nn,
        smul_eq_mul, fourier_coe_apply, Complex.ofReal_sin]
      congr 1; congr 1
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      push_cast; field_simp [hpi]
    rw [hint_eq]
    let F : ℝ → ℂ := fun x =>
      Complex.exp (-(2 * (n : ℂ) * (x : ℂ) * Complex.I)) *
        (-Complex.cos (x : ℂ) - 2 * (n : ℂ) * Complex.I * Complex.sin (x : ℂ)) /
        (1 - 4 * (n : ℂ) ^ 2)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt F (Complex.exp (-(2 * (n : ℂ) * (x : ℂ) * Complex.I)) *
          Complex.sin (x : ℂ)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => -(2 * (n : ℂ) * (t : ℂ) * Complex.I))
          (-(2 * (n : ℂ) * Complex.I)) x := by
        have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
        have hd := ((hc.const_mul (2 * (n : ℂ))).mul_const Complex.I).neg
        convert hd using 1; ring
      have hexp : HasDerivAt (fun t : ℝ => Complex.exp (-(2 * (n : ℂ) * (t : ℂ) * Complex.I)))
          (Complex.exp (-(2 * (n : ℂ) * (x : ℂ) * Complex.I)) * (-(2 * (n : ℂ) * Complex.I))) x :=
        h1.cexp
      have hcos : HasDerivAt (fun t : ℝ => Complex.cos (t : ℂ)) (-Complex.sin (x : ℂ)) x := by
        simpa using (Complex.hasDerivAt_cos (x : ℂ)).comp_ofReal
      have hsin : HasDerivAt (fun t : ℝ => Complex.sin (t : ℂ)) (Complex.cos (x : ℂ)) x := by
        simpa using (Complex.hasDerivAt_sin (x : ℂ)).comp_ofReal
      have h2 : HasDerivAt (fun t : ℝ => -Complex.cos (t : ℂ) -
          2 * (n : ℂ) * Complex.I * Complex.sin (t : ℂ))
          (Complex.sin (x : ℂ) - 2 * (n : ℂ) * Complex.I * Complex.cos (x : ℂ)) x := by
        have hd := hcos.neg.sub (hsin.const_mul (2 * (n : ℂ) * Complex.I))
        convert hd using 1
        simp
      have hmul := (hexp.mul h2).div_const (1 - 4 * (n : ℂ) ^ 2)
      convert hmul using 1
      rw [eq_div_iff hden_ne]
      linear_combination -4 * (n : ℂ) ^ 2 * Complex.sin (x : ℂ) *
        Complex.exp (-(2 * (n : ℂ) * (x : ℂ) * Complex.I)) * Complex.I_sq
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ =>
        Complex.exp (-(2 * (n : ℂ) * (x : ℂ) * Complex.I)) *
          Complex.sin (x : ℂ)).intervalIntegrable 0 Real.pi)
    rw [hftc]
    have hFpi : F Real.pi = 1 / (1 - 4 * (n : ℂ) ^ 2) := by
      simp only [F, ← Complex.ofReal_cos, Real.cos_pi, ← Complex.ofReal_sin, Real.sin_pi]
      have hexp : Complex.exp (-(2 * (n : ℂ) * (Real.pi : ℂ) * Complex.I)) = 1 := by
        rw [show -(2 * (n : ℂ) * (Real.pi : ℂ) * Complex.I) =
          ((-n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I (-n)
      rw [hexp]; simp
    have hF0 : F 0 = -1 / (1 - 4 * (n : ℂ) ^ 2) := by
      simp only [F, Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero,
        Complex.cos_zero, Complex.sin_zero]; ring
    rw [hFpi, hF0, Complex.real_smul]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hden_ne' : 4 * (n : ℂ) ^ 2 - 1 ≠ 0 := fun h => hden_ne (by linear_combination -h)
    push_cast; field_simp [hpi, hden_ne, hden_ne']; ring
  have hsumm_nat : Summable fun m : ℕ =>
      if 1 ≤ m then (1 : ℝ) / (4 * (m : ℝ) ^ 2 - 1) else 0 := by
    refine summable_of_sum_range_le (c := 1 / 2) (fun m => by
      split_ifs with hm
      · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have : 0 < 4 * (m : ℝ) ^ 2 - 1 := by nlinarith
        positivity
      · exact le_rfl) fun N => ?_
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hfilt : ∑ m ∈ Finset.range N, (if 1 ≤ m then (1 : ℝ) / (4 * (m : ℝ) ^ 2 - 1) else 0) =
          ∑ m ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / (4 * (m : ℝ) ^ 2 - 1) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
      rw [hfilt, sum_Icc_inv_four_sq_sub_one (N - 1)]
      linarith [show (0 : ℝ) ≤ 1 / (2 * (2 * ((N - 1 : ℕ) : ℝ) + 1)) by positivity]
  have hsumm_coeff : Summable (fourierCoeff g) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hpos : Summable fun n : ℕ => fourierCoeff g n := by
      have hbound : Summable fun n : ℕ =>
          (if n = 0 then (2 / Real.pi) else (2 / Real.pi) * (1 / (4 * (n : ℝ) ^ 2 - 1))) := by
        have h1 : Summable fun n : ℕ => if n = 0 then (2 / Real.pi : ℝ) else 0 :=
          summable_of_ne_finset_zero (s := {0}) fun b hb => by simp at hb; simp [hb]
        have h2 : Summable fun n : ℕ =>
            (2 / Real.pi) * (if 1 ≤ n then (1 : ℝ) / (4 * (n : ℝ) ^ 2 - 1) else 0) :=
          hsumm_nat.mul_left _
        refine (h1.add h2).congr fun n => ?_
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · simp [Nat.ne_of_gt hn]
      refine hbound.of_norm_bounded fun n => ?_
      rw [hcoeff n, Complex.norm_real, Real.norm_eq_abs]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [abs_of_pos (div_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)]
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hden : 0 < 4 * (n : ℝ) ^ 2 - 1 := by nlinarith
        simp only [Nat.ne_of_gt hn, ↓reduceIte, Int.cast_natCast, abs_div, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (mul_pos Real.pi_pos hden)]
        rw [show (2 : ℝ) / (Real.pi * (4 * (n : ℝ) ^ 2 - 1)) =
          2 / Real.pi * (1 / (4 * (n : ℝ) ^ 2 - 1)) by field_simp [Real.pi_pos.ne', hden.ne']]
    refine ⟨hpos, hpos.congr fun n => ?_⟩
    rw [hcoeff n, hcoeff (-↑n)]
    simp
  have hseries := hasSum_fourier_series_of_summable hsumm_coeff
  have heval := (ContinuousMap.evalCLM ℂ (α : AddCircle Real.pi)).hasSum hseries
  have hre := Complex.reCLM.hasSum heval
  have hval : (g (α : AddCircle Real.pi)).re = |Real.sin α| := by
    simp [g, fR, Function.Periodic.lift_coe]
  rw [ContinuousMap.evalCLM_apply, Complex.reCLM_apply, hval] at hre
  have hterm_re : ∀ n : ℤ,
      ((fourierCoeff g n • fourier (T := Real.pi) n) (α : AddCircle Real.pi)).re =
      (-2 : ℝ) / (Real.pi * (4 * (n : ℝ) ^ 2 - 1)) * Real.cos (2 * (n : ℝ) * α) := by
    intro n
    simp only [ContinuousMap.smul_apply, smul_eq_mul, hcoeff n, fourier_coe_apply]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ) / (Real.pi : ℂ) =
        ((2 * (n : ℝ) * α : ℝ) : ℂ) * Complex.I := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      push_cast; field_simp [hpi]
    rw [harg]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      zero_mul, sub_zero]
  have hre' : HasSum (fun n : ℤ => (-2 : ℝ) / (Real.pi * (4 * (n : ℝ) ^ 2 - 1)) *
      Real.cos (2 * (n : ℝ) * α)) |Real.sin α| := hre.congr_fun fun n => by
    simpa [ContinuousMap.evalCLM_apply, Complex.reCLM_apply] using (hterm_re n).symm
  have hpair : ∑' m : ℕ,
      (if 1 ≤ m then (-4 : ℝ) / (Real.pi * (4 * (m : ℝ) ^ 2 - 1)) * Real.cos (2 * (m : ℝ) * α)
        else 0) = |Real.sin α| - 2 / Real.pi := by
    have hz := hre'.tsum_eq
    have hsumm_z := hre'.summable
    have hsplit_z : ∑' n : ℤ, (-2 : ℝ) / (Real.pi * (4 * (n : ℝ) ^ 2 - 1)) *
        Real.cos (2 * (n : ℝ) * α) =
        2 / Real.pi +
        ∑' m : ℕ, (if 1 ≤ m then (-4 : ℝ) / (Real.pi * (4 * (m : ℝ) ^ 2 - 1)) *
          Real.cos (2 * (m : ℝ) * α) else 0) := by
      let F : ℤ → ℝ := fun n =>
        (-2 : ℝ) / (Real.pi * (4 * (n : ℝ) ^ 2 - 1)) * Real.cos (2 * (n : ℝ) * α)
      have hpos_s : Summable fun m : ℕ => F m := by
        simpa [F] using (summable_int_iff_summable_nat_and_neg.mp hsumm_z).1
      have hneg_s : Summable fun m : ℕ => F (-(m : ℤ)) :=
        (summable_int_iff_summable_nat_and_neg.mp hsumm_z).2
      have hpos1 : Summable fun m : ℕ => F ((m + 1 : ℕ) : ℤ) :=
        (summable_nat_add_iff 1).mpr hpos_s
      have hneg1 : Summable fun m : ℕ => F (-((m + 1 : ℕ) : ℤ)) :=
        (summable_nat_add_iff 1).mpr hneg_s
      let Fpos : ℤ → ℝ := fun z => if 0 ≤ z then F z else 0
      let Fneg : ℤ → ℝ := fun z => if z < 0 then F z else 0
      have hFpos_s : Summable Fpos := (hsumm_z.abs).of_norm_bounded fun z => by
        rw [Real.norm_eq_abs]; simp only [Fpos]; split_ifs
        · exact le_rfl
        · rw [abs_zero]; exact abs_nonneg _
      have hFneg_s : Summable Fneg := (hsumm_z.abs).of_norm_bounded fun z => by
        rw [Real.norm_eq_abs]; simp only [Fneg]; split_ifs
        · exact le_rfl
        · rw [abs_zero]; exact abs_nonneg _
      have htsum_split : ∑' z : ℤ, F z = (∑' z : ℤ, Fpos z) + ∑' z : ℤ, Fneg z := by
        rw [← hFpos_s.tsum_add hFneg_s]
        refine tsum_congr fun z => ?_
        simp only [Fpos, Fneg]
        split_ifs with h1 h2
        · omega
        · ring
        · ring
        · omega
      have hpos_eq : ∑' z : ℤ, Fpos z = ∑' n : ℕ, F n := by
        have hinj : Function.Injective (fun n : ℕ => (n : ℤ)) := fun a b h => Int.ofNat.inj h
        have hoff : ∀ z ∉ Set.range (fun n : ℕ => (n : ℤ)), Fpos z = 0 := fun z hz => by
          have hlt : ¬ (0 ≤ z) := fun h0 => hz ⟨z.toNat, Int.toNat_of_nonneg h0⟩
          simp [Fpos, hlt]
        have hh : HasSum (Fpos ∘ fun n : ℕ => (n : ℤ)) (∑' n : ℕ, F n) := by
          refine hpos_s.hasSum.congr_fun fun n => ?_
          simp [Fpos]
        exact ((hinj.hasSum_iff hoff).mp hh).tsum_eq
      have hneg_eq : ∑' z : ℤ, Fneg z = ∑' n : ℕ, F (-((n + 1 : ℕ) : ℤ)) := by
        have hinj : Function.Injective (fun n : ℕ => -((n + 1 : ℕ) : ℤ)) := fun a b h => by
          dsimp only at h; omega
        have hoff : ∀ z ∉ Set.range (fun n : ℕ => -((n + 1 : ℕ) : ℤ)), Fneg z = 0 := fun z hz => by
          have hge : ¬ (z < 0) := fun hlt => hz ⟨(-z - 1).toNat, by dsimp only; omega⟩
          simp [Fneg, hge]
        have hh : HasSum (Fneg ∘ fun n : ℕ => -((n + 1 : ℕ) : ℤ))
            (∑' n : ℕ, F (-((n + 1 : ℕ) : ℤ))) := by
          refine hneg1.hasSum.congr_fun fun n => ?_
          have hlt : -((n + 1 : ℕ) : ℤ) < 0 := by omega
          simp only [Function.comp_apply, Fneg, hlt, ↓reduceIte]
        exact ((hinj.hasSum_iff hoff).mp hh).tsum_eq
      change ∑' n : ℤ, F n = _
      rw [htsum_split, hpos_eq, hneg_eq, hpos_s.tsum_eq_zero_add, add_assoc]
      have h0 : F ((0 : ℕ) : ℤ) = 2 / Real.pi := by simp [F]
      rw [h0]
      congr 1
      rw [← hpos1.tsum_add hneg1]
      have hpair_s : Summable fun m : ℕ =>
          if 1 ≤ m then (-4 : ℝ) / (Real.pi * (4 * (m : ℝ) ^ 2 - 1)) *
            Real.cos (2 * (m : ℝ) * α) else 0 := by
        rw [← summable_nat_add_iff 1]
        refine (hpos1.add hneg1).congr fun m => ?_
        simp only [F, show 1 ≤ m + 1 by omega, ↓reduceIte, Int.cast_neg, Int.cast_natCast, neg_sq,
          mul_neg, neg_mul, Real.cos_neg]
        ring
      rw [hpair_s.tsum_eq_zero_add]
      simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, zero_add]
      refine tsum_congr fun m => ?_
      simp only [F, show 1 ≤ m + 1 by omega, ↓reduceIte, Int.cast_neg, Int.cast_natCast, neg_sq,
        mul_neg, neg_mul, Real.cos_neg]
      ring
    linarith
  have hpair_summ : Summable fun m : ℕ =>
      if 1 ≤ m then (-4 : ℝ) / (Real.pi * (4 * (m : ℝ) ^ 2 - 1)) *
        Real.cos (2 * (m : ℝ) * α) else 0 := by
    refine (hsumm_nat.mul_left (4 / Real.pi)).of_norm_bounded fun m => ?_
    simp only [Real.norm_eq_abs]
    split_ifs with hm
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hden : 0 < 4 * (m : ℝ) ^ 2 - 1 := by nlinarith
      rw [abs_mul, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos (mul_pos Real.pi_pos hden)]
      calc 4 / (Real.pi * (4 * (m : ℝ) ^ 2 - 1)) * |Real.cos (2 * (m : ℝ) * α)|
          ≤ 4 / (Real.pi * (4 * (m : ℝ) ^ 2 - 1)) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
        _ = 4 / Real.pi * (1 / (4 * (m : ℝ) ^ 2 - 1)) := by
            simp only [div_eq_mul_inv, mul_inv]; ring
    · simp
  have hsplit_L := hpair_summ.sum_add_tsum_nat_add (L + 1)
  have hhead_eq : ∑ m ∈ Finset.range (L + 1),
      (if 1 ≤ m then (-4 : ℝ) / (Real.pi * (4 * (m : ℝ) ^ 2 - 1)) *
        Real.cos (2 * (m : ℝ) * α) else 0) =
      -(4 / Real.pi) * ∑ m ∈ Finset.Icc 1 L, Real.cos (2 * (m : ℝ) * α) / (4 * (m : ℝ) ^ 2 -
        1) := by
    have hsub : ∑ m ∈ Finset.range (L + 1),
        (if 1 ≤ m then (-4 : ℝ) / (Real.pi * (4 * (m : ℝ) ^ 2 - 1)) *
          Real.cos (2 * (m : ℝ) * α) else 0) =
        ∑ m ∈ Finset.Icc 1 L,
          (-4 : ℝ) / (Real.pi * (4 * (m : ℝ) ^ 2 - 1)) * Real.cos (2 * (m : ℝ) * α) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by simp only [div_eq_mul_inv, mul_inv]; ring
  have hdiff_eq : |Real.sin α| - absSinSeries L α =
      ∑' n : ℕ, (-4 : ℝ) / (Real.pi * (4 * ((n + (L + 1) : ℕ) : ℝ) ^ 2 - 1)) *
        Real.cos (2 * ((n + (L + 1) : ℕ) : ℝ) * α) := by
    have h1 : |Real.sin α| - 2 / Real.pi =
        -(4 / Real.pi) * (∑ m ∈ Finset.Icc 1 L,
            Real.cos (2 * (m : ℝ) * α) / (4 * (m : ℝ) ^ 2 - 1)) +
        ∑' n : ℕ, (-4 : ℝ) / (Real.pi * (4 * ((n + (L + 1) : ℕ) : ℝ) ^ 2 - 1)) *
          Real.cos (2 * ((n + (L + 1) : ℕ) : ℝ) * α) := by
      rw [← hpair, ← hsplit_L, hhead_eq]
      congr 1
    unfold absSinSeries
    linarith
  rw [hdiff_eq]
  have htail_summ : Summable fun n : ℕ =>
      (4 : ℝ) / (Real.pi * (4 * ((n + (L + 1) : ℕ) : ℝ) ^ 2 - 1)) := by
    have h := ((summable_nat_add_iff (L + 1)).mpr hsumm_nat).mul_left (4 / Real.pi)
    refine h.congr fun n => ?_
    simp only [show 1 ≤ n + (L + 1) by omega, ↓reduceIte, div_eq_mul_inv, mul_inv]; ring
  have hnorm_le :
      |∑' n : ℕ, (-4 : ℝ) / (Real.pi * (4 * ((n + (L + 1) : ℕ) : ℝ) ^ 2 - 1)) *
          Real.cos (2 * ((n + (L + 1) : ℕ) : ℝ) * α)| ≤
      ∑' n : ℕ, (4 : ℝ) / (Real.pi * (4 * ((n + (L + 1) : ℕ) : ℝ) ^ 2 - 1)) := by
    have hs := (summable_nat_add_iff (L + 1)).mpr hpair_summ
    have hs' : Summable fun n : ℕ =>
        (-4 : ℝ) / (Real.pi * (4 * ((n + (L + 1) : ℕ) : ℝ) ^ 2 - 1)) *
          Real.cos (2 * ((n + (L + 1) : ℕ) : ℝ) * α) :=
      hs.congr fun n => by simp [show 1 ≤ n + (L + 1) by omega]
    have h1 := norm_tsum_le_tsum_norm hs'.norm
    simp only [Real.norm_eq_abs] at h1
    refine h1.trans (Summable.tsum_le_tsum (fun n => ?_) hs'.abs htail_summ)
    have hn1 : (1 : ℝ) ≤ (n + (L + 1) : ℕ) := by exact_mod_cast (by omega : 1 ≤ n + (L + 1))
    have hden : 0 < 4 * ((n + (L + 1) : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
    rw [abs_mul, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (mul_pos Real.pi_pos hden)]
    calc 4 / (Real.pi * (4 * ((n + (L + 1) : ℕ) : ℝ) ^ 2 - 1)) *
          |Real.cos (2 * ((n + (L + 1) : ℕ) : ℝ) * α)|
        ≤ 4 / (Real.pi * (4 * ((n + (L + 1) : ℕ) : ℝ) ^ 2 - 1)) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = 4 / (Real.pi * (4 * ((n + (L + 1) : ℕ) : ℝ) ^ 2 - 1)) := mul_one _
  refine hnorm_le.trans (htail_summ.tsum_le_of_sum_range_le fun K => ?_)
  have hsum_eq : ∑ n ∈ Finset.range K,
      (4 : ℝ) / (Real.pi * (4 * ((n + (L + 1) : ℕ) : ℝ) ^ 2 - 1)) =
      (4 / Real.pi) * ((∑ m ∈ Finset.Icc 1 (L + K), (1 : ℝ) / (4 * (m : ℝ) ^ 2 - 1)) -
        ∑ m ∈ Finset.Icc 1 L, (1 : ℝ) / (4 * (m : ℝ) ^ 2 - 1)) := by
    have hIcc : Finset.Icc 1 (L + K) = Finset.Icc 1 L ∪ Finset.Icc (L + 1) (L + K) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 L) (Finset.Icc (L + 1) (L + K)) := by
      rw [Finset.disjoint_left]
      intro m h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    rw [hIcc, Finset.sum_union hdisj, add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_bij (fun n _ => n + (L + 1))
      (fun n hn => by rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h => by omega)
      (fun m hm => ⟨m - (L + 1), by rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega,
        by rw [Finset.mem_Icc] at hm; omega⟩)
      (fun n _ => by simp only [div_eq_mul_inv, mul_inv]; ring)
  rw [hsum_eq, sum_Icc_inv_four_sq_sub_one (L + K), sum_Icc_inv_four_sq_sub_one L]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos2 : 0 ≤ 1 / (2 * (2 * ((L + K : ℕ) : ℝ) + 1)) := by positivity
  calc 4 / Real.pi * (1 / 2 - 1 / (2 * (2 * ((L + K : ℕ) : ℝ) + 1)) -
          (1 / 2 - 1 / (2 * (2 * (L : ℝ) + 1))))
      ≤ 4 / Real.pi * (1 / (2 * (2 * (L : ℝ) + 1))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    _ = 2 / (Real.pi * (2 * (L : ℝ) + 1)) := by
        have hden : 2 * (L : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hpi.ne', hden]; ring

/-- 1D degree-`2L` even Chebyshev polynomial approximating `|u|` on `[-1, 1]`:
`A_L(u) = 2 / π - (4 / π) * ∑_{m=1}^L ((-1)^m / (4 m² - 1)) T_{2m}(u)`. -/
noncomputable def absPoly (L : ℕ) : ℝ[X] :=
  Polynomial.C (2 / Real.pi) -
    ∑ m ∈ Finset.Icc 1 L,
      ((4 * (-1 : ℝ) ^ m / (Real.pi * (4 * (m : ℝ) ^ 2 - 1))) • T ℝ (2 * m))

theorem absPoly_natDegree_le (L : ℕ) : (absPoly L).natDegree ≤ 2 * L := by
  unfold absPoly
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [Finset.mem_Icc] at hm
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  rw [show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; rfl]
  have hT := natDegree_T ℝ ((2 * m : ℕ) : ℤ)
  rw [hT, Int.natAbs_natCast]
  omega

theorem abs_abs_sub_absPoly_le (L : ℕ) {u : ℝ} (hu : |u| ≤ 1) :
    |(|u|) - (absPoly L).eval u| ≤ 2 / (Real.pi * (2 * (L : ℝ) + 1)) := by
  have hu' := abs_le.mp hu
  set θ : ℝ := Real.arccos u
  have hcos : Real.cos θ = u := Real.cos_arccos hu'.1 hu'.2
  set α : ℝ := Real.pi / 2 - θ
  have hsin : Real.sin α = u := by
    simp only [α, Real.sin_pi_div_two_sub, hcos]
  have heval : (absPoly L).eval u = absSinSeries L α := by
    unfold absPoly absSinSeries
    have hsum_eval :
        (∑ m ∈ Finset.Icc 1 L,
          ((4 * (-1 : ℝ) ^ m / (Real.pi * (4 * (m : ℝ) ^ 2 - 1))) • T ℝ (2 * m))).eval u =
        ∑ m ∈ Finset.Icc 1 L,
          ((4 * (-1 : ℝ) ^ m / (Real.pi * (4 * (m : ℝ) ^ 2 - 1))) • T ℝ (2 * m)).eval u :=
      map_sum (Polynomial.evalRingHom u) _ (Finset.Icc 1 L)
    rw [Polynomial.eval_sub, Polynomial.eval_C, hsum_eval, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.eval_smul, smul_eq_mul, ← hcos, T_real_cos]
    have hcos_eq : Real.cos (2 * (m : ℝ) * α) =
      (-1 : ℝ) ^ m * Real.cos (((2 * (m : ℤ) : ℤ) : ℝ) * θ) := by
      have harg : 2 * (m : ℝ) * α = (m : ℝ) * Real.pi - 2 * (m : ℝ) * θ := by simp only [α]; ring
      rw [harg, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_mul, add_zero]
      push_cast; ring
    rw [hcos_eq]; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [heval, ← hsin]
  exact abs_abs_sin_sub_absSinSeries_le L α

theorem polyNorm_absPoly_le (L : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    polyNorm (absPoly L) R ≤ 2 * (2 * R + 1) ^ (2 * L) := by
  have hR0 : 0 ≤ R := by linarith
  have hbase : 1 ≤ 2 * R + 1 := by linarith
  unfold absPoly
  refine (polyNorm_sub_le _ _ hR0).trans ?_
  rw [polyNorm_C, abs_of_pos (div_pos (by norm_num) Real.pi_pos)]
  have h2pi : 2 / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have hsum : polyNorm (∑ m ∈ Finset.Icc 1 L,
      ((4 * (-1 : ℝ) ^ m / (Real.pi * (4 * (m : ℝ) ^ 2 - 1))) • T ℝ (2 * m))) R ≤
      (2 * R + 1) ^ (2 * L) := by
    refine (polyNorm_sum_le _ _ hR0).trans ?_
    calc ∑ m ∈ Finset.Icc 1 L,
            polyNorm ((4 * (-1 : ℝ) ^ m / (Real.pi * (4 * (m : ℝ) ^ 2 - 1))) • T ℝ (2 * m)) R
        ≤ ∑ m ∈ Finset.Icc 1 L,
            (4 / Real.pi) * (1 / (4 * (m : ℝ) ^ 2 - 1)) * (2 * R + 1) ^ (2 * L) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.mem_Icc] at hm
          have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm.1
          have hden : 0 < 4 * (m : ℝ) ^ 2 - 1 := by nlinarith
          rw [polyNorm_smul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
            abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (mul_pos Real.pi_pos hden)]
          have hTle : polyNorm (T ℝ (2 * m : ℤ)) R ≤ (2 * R + 1) ^ (2 * L) := by
            rw [show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; rfl]
            exact (polyNorm_chebyshevT_le (2 * m) hR).trans
              (pow_le_pow_right₀ hbase (show 2 * m ≤ 2 * L by omega))
          calc 4 / (Real.pi * (4 * (m : ℝ) ^ 2 - 1)) * polyNorm (T ℝ (2 * m : ℤ)) R
              ≤ 4 / (Real.pi * (4 * (m : ℝ) ^ 2 - 1)) * (2 * R + 1) ^ (2 * L) :=
                mul_le_mul_of_nonneg_left hTle (by positivity)
            _ = 4 / Real.pi * (1 / (4 * (m : ℝ) ^ 2 - 1)) * (2 * R + 1) ^ (2 * L) := by
                field_simp [Real.pi_pos.ne', hden.ne']
      _ = (4 / Real.pi) * (∑ m ∈ Finset.Icc 1 L, 1 / (4 * (m : ℝ) ^ 2 - 1)) *
            (2 * R + 1) ^ (2 * L) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 1 * (2 * R + 1) ^ (2 * L) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [sum_Icc_inv_four_sq_sub_one L]
          have hle : 1 / 2 - 1 / (2 * (2 * (L : ℝ) + 1)) ≤ 1 / 2 := by
            linarith [show (0 : ℝ) ≤ 1 / (2 * (2 * (L : ℝ) + 1)) by positivity]
          calc 4 / Real.pi * (1 / 2 - 1 / (2 * (2 * (L : ℝ) + 1)))
              ≤ 4 / Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left hle (by positivity)
            _ = 2 / Real.pi := by ring
            _ ≤ 1 := h2pi
      _ = (2 * R + 1) ^ (2 * L) := one_mul _
  have h1_le : (1 : ℝ) ≤ (2 * R + 1) ^ (2 * L) := one_le_pow₀ hbase
  linarith

/-- Helper coefficient of `absSinSeries`: `c_0 = 2 / π` and `c_m = -4 / (π (4 m² - 1))` for
`m ≥ 1`. -/
noncomputable def absSinCoeff (m : ℕ) : ℝ :=
  if m = 0 then 2 / Real.pi else -4 / (Real.pi * (4 * (m : ℝ) ^ 2 - 1))

theorem absSinSeries_eq_sum_absSinCoeff (L : ℕ) (α : ℝ) :
    absSinSeries L α = ∑ m ∈ Finset.range (L + 1), absSinCoeff m * Real.cos (2 * (m : ℝ) * α) := by
  unfold absSinSeries absSinCoeff
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos L)]
  have h0 : (if (0 : ℕ) = 0 then 2 / Real.pi else -4 / (Real.pi * (4 * ((0 : ℕ) : ℝ) ^ 2 - 1))) *
      Real.cos (2 * ((0 : ℕ) : ℝ) * α) = 2 / Real.pi := by simp
  rw [h0]
  have hIco : Finset.Ico 1 (L + 1) = Finset.Icc 1 L := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIco, sub_eq_add_neg, ← neg_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_Icc] at hm
  simp only [show m ≠ 0 by omega, ↓reduceIte, div_eq_mul_inv, mul_inv]; ring

/-- Factored 2D Chebyshev polynomial approximating `|x - y|` on `[0, 1]²`:
`Q_L(x, y) = (1 / 2) ∑_{m, r = 0}^L c_m c_r (T_{|m-r|}(1 - 2x) T_{m+r}(1 - 2y) + ...)`
Stored via explicit `(i, j)` monomial coefficients `absSubPoly2DCoeff L i j` for `i, j ≤ 2L`. -/
noncomputable def absSubPoly2DCoeff (L i j : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ m ∈ Finset.range (L + 1), ∑ r ∈ Finset.range (L + 1),
    absSinCoeff m * absSinCoeff r *
      ((((T ℝ ((m : ℤ) - r)).comp (1 - 2 * Polynomial.X)).coeff i *
          ((T ℝ ((m : ℤ) + r)).comp (1 - 2 * Polynomial.X)).coeff j) +
       (((T ℝ ((m : ℤ) + r)).comp (1 - 2 * Polynomial.X)).coeff i *
          ((T ℝ ((m : ℤ) - r)).comp (1 - 2 * Polynomial.X)).coeff j))

/-- Evaluate the 2D polynomial `Q_L(x, y)` on `(x, y) ∈ ℝ²`. -/
noncomputable def absSubPoly2DEval (L : ℕ) (x y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (2 * L + 1), ∑ j ∈ Finset.range (2 * L + 1),
    absSubPoly2DCoeff L i j * x ^ i * y ^ j

theorem absSubPoly2DEval_eq_sum (L : ℕ) (x y : ℝ) :
    absSubPoly2DEval L x y =
      ∑ i ∈ Finset.range (2 * L + 1), ∑ j ∈ Finset.range (2 * L + 1),
        absSubPoly2DCoeff L i j * x ^ i * y ^ j := by
  unfold absSubPoly2DEval; rfl

private lemma sum_bilinear_swap {α β : Type*} (s : Finset α) (t : Finset β)
    (w : α → ℝ) (A B : α → β → ℝ) (x y : β → ℝ) :
    ∑ i ∈ t, ∑ j ∈ t, (∑ k ∈ s, w k * (A k i * B k j)) * x i * y j =
    ∑ k ∈ s, w k * ((∑ i ∈ t, A k i * x i) * (∑ j ∈ t, B k j * y j)) := by
  have h1 : ∀ i j, (∑ k ∈ s, w k * (A k i * B k j)) * x i * y j =
      ∑ k ∈ s, w k * ((A k i * x i) * (B k j * y j)) := fun i j => by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [h1]
  trans ∑ k ∈ s, ∑ i ∈ t, ∑ j ∈ t, w k * ((A k i * x i) * (B k j * y j))
  · rw [Finset.sum_comm]
    trans ∑ j ∈ t, ∑ k ∈ s, ∑ i ∈ t, w k * ((A k i * x i) * (B k j * y j))
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]

private lemma absSubPoly2DEval_eq_chebyshev (L : ℕ) (x y : ℝ) :
    absSubPoly2DEval L x y =
      (1 / 2 : ℝ) * ∑ m ∈ Finset.range (L + 1), ∑ r ∈ Finset.range (L + 1),
        absSinCoeff m * absSinCoeff r *
          (((T ℝ ((m : ℤ) - r)).eval (1 - 2 * x) * (T ℝ ((m : ℤ) + r)).eval (1 - 2 * y)) +
           ((T ℝ ((m : ℤ) + r)).eval (1 - 2 * x) * (T ℝ ((m : ℤ) - r)).eval (1 - 2 * y))) := by
  let Q : ℝ[X] := 1 - 2 * Polynomial.X
  have hdeg : ∀ k : ℤ, k.natAbs ≤ 2 * L → ((T ℝ k).comp Q).natDegree ≤ 2 * L := fun k hk => by
    refine Polynomial.natDegree_comp_le.trans ?_
    have hT : (T ℝ k).natDegree = k.natAbs := natDegree_T ℝ k
    have hlin : Q.natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact Polynomial.natDegree_mul_le.trans (by simp)
    rw [hT]; exact (Nat.mul_le_mul_left _ hlin).trans (by omega)
  have heval_sum : ∀ k : ℤ, k.natAbs ≤ 2 * L → ∀ z : ℝ,
      ∑ i ∈ Finset.range (2 * L + 1), ((T ℝ k).comp Q).coeff i * z ^ i =
        (T ℝ k).eval (1 - 2 * z) := fun k hk z => by
    rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg k hk)), Polynomial.eval_comp]
    simp [Q]
  let s := Finset.range (L + 1) ×ˢ Finset.range (L + 1)
  let t := Finset.range (2 * L + 1)
  let w : ℕ × ℕ → ℝ := fun p => absSinCoeff p.1 * absSinCoeff p.2
  let A : ℕ × ℕ → ℕ → ℝ := fun p i => ((T ℝ ((p.1 : ℤ) - p.2)).comp Q).coeff i
  let B : ℕ × ℕ → ℕ → ℝ := fun p i => ((T ℝ ((p.1 : ℤ) + p.2)).comp Q).coeff i
  have hcoeff_split : ∀ i j, absSubPoly2DCoeff L i j * x ^ i * y ^ j =
      (1 / 2 : ℝ) * ((∑ p ∈ s, w p * (A p i * B p j)) * x ^ i * y ^ j +
        (∑ p ∈ s, w p * (B p i * A p j)) * x ^ i * y ^ j) := fun i j => by
    unfold absSubPoly2DCoeff
    have hprod :
        ∑ m ∈ Finset.range (L + 1), ∑ r ∈ Finset.range (L + 1),
          absSinCoeff m * absSinCoeff r *
            (A (m, r) i * B (m, r) j + B (m, r) i * A (m, r) j) =
        ∑ p ∈ s, (w p * (A p i * B p j) + w p * (B p i * A p j)) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => by
        simp only [w]; ring
    change ((1 / 2 : ℝ) * ∑ m ∈ Finset.range (L + 1), ∑ r ∈ Finset.range (L + 1),
        absSinCoeff m * absSinCoeff r *
          (A (m, r) i * B (m, r) j + B (m, r) i * A (m, r) j)) * x ^ i * y ^ j = _
    rw [hprod, Finset.sum_add_distrib]
    ring
  unfold absSubPoly2DEval
  simp_rw [hcoeff_split, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [sum_bilinear_swap s t w A B (fun i => x ^ i) (fun j => y ^ j),
    sum_bilinear_swap s t w B A (fun i => x ^ i) (fun j => y ^ j),
    ← Finset.sum_add_distrib, Finset.sum_product]
  congr 1
  refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at hm hr
  have h1 : ((m : ℤ) - r).natAbs ≤ 2 * L := by omega
  have h2 : ((m : ℤ) + r).natAbs ≤ 2 * L := by omega
  simp only [w, A, B, t]
  rw [heval_sum _ h1 x, heval_sum _ h2 y, heval_sum _ h2 x, heval_sum _ h1 y]
  ring

/-- Exact 2D Chebyshev approximation error on `[0, 1]²`:
for every `L ≥ 1` and `x, y ∈ [0, 1]`,
`|absSubPoly2DEval L x y - (|x - y|)| ≤ (2 √2 / (π L)) √(x + y) + 1 / (π² L²)`. -/
theorem abs_absSubPoly2DEval_sub_abs_le {L : ℕ} (hL : 1 ≤ L) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |absSubPoly2DEval L x y - (|x - y|)| ≤
      (2 * Real.sqrt 2 / (Real.pi * (L : ℝ))) * Real.sqrt (x + y) +
      1 / (Real.pi ^ 2 * (L : ℝ) ^ 2) := by
  set α : ℝ := Real.arcsin (Real.sqrt x)
  set β : ℝ := Real.arcsin (Real.sqrt y)
  have hsqx0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hsqx1 : Real.sqrt x ≤ 1 := by
    calc Real.sqrt x ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hx1
      _ = 1 := Real.sqrt_one
  have hsqy0 : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  have hsqy1 : Real.sqrt y ≤ 1 := by
    calc Real.sqrt y ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hy1
      _ = 1 := Real.sqrt_one
  have hsinα : Real.sin α = Real.sqrt x := Real.sin_arcsin (by linarith) hsqx1
  have hsinβ : Real.sin β = Real.sqrt y := Real.sin_arcsin (by linarith) hsqy1
  have hcos2α : Real.cos (2 * α) = 1 - 2 * x := by
    rw [Real.cos_two_mul', hsinα, Real.sq_sqrt hx0]
    have hcs := Real.cos_sq_add_sin_sq α
    rw [hsinα, Real.sq_sqrt hx0] at hcs
    linarith
  have hcos2β : Real.cos (2 * β) = 1 - 2 * y := by
    rw [Real.cos_two_mul', hsinβ, Real.sq_sqrt hy0]
    have hcs := Real.cos_sq_add_sin_sq β
    rw [hsinβ, Real.sq_sqrt hy0] at hcs
    linarith
  have hfact : absSubPoly2DEval L x y = absSinSeries L (α + β) * absSinSeries L (α - β) := by
    have havg : absSinSeries L (α + β) * absSinSeries L (α - β) =
        (1 / 2 : ℝ) * (absSinSeries L (α + β) * absSinSeries L (α - β) +
          absSinSeries L (α - β) * absSinSeries L (α + β)) := by ring
    rw [havg, absSubPoly2DEval_eq_chebyshev, absSinSeries_eq_sum_absSinCoeff,
      absSinSeries_eq_sum_absSinCoeff]
    congr 1
    simp_rw [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => ?_
    simp only [← hcos2α, ← hcos2β, T_real_cos]
    have htrig :
        Real.cos (2 * (m : ℝ) * (α + β)) * Real.cos (2 * (r : ℝ) * (α - β)) +
        Real.cos (2 * (m : ℝ) * (α - β)) * Real.cos (2 * (r : ℝ) * (α + β)) =
        Real.cos (((m : ℤ) - r : ℝ) * (2 * α)) * Real.cos (((m : ℤ) + r : ℝ) * (2 * β)) +
        Real.cos (((m : ℤ) + r : ℝ) * (2 * α)) * Real.cos (((m : ℤ) - r : ℝ) * (2 * β)) := by
      have h1 : Real.cos (2 * (m : ℝ) * (α + β)) * Real.cos (2 * (r : ℝ) * (α - β)) =
          (Real.cos (2 * ((m : ℝ) + r) * α + 2 * ((m : ℝ) - r) * β) +
           Real.cos (2 * ((m : ℝ) - r) * α + 2 * ((m : ℝ) + r) * β)) / 2 := by
        have ha := Real.cos_add (2 * (m : ℝ) * (α + β)) (2 * (r : ℝ) * (α - β))
        have hb := Real.cos_sub (2 * (m : ℝ) * (α + β)) (2 * (r : ℝ) * (α - β))
        have e1 : 2 * (m : ℝ) * (α + β) + 2 * (r : ℝ) * (α - β) =
            2 * ((m : ℝ) + r) * α + 2 * ((m : ℝ) - r) * β := by ring
        have e2 : 2 * (m : ℝ) * (α + β) - 2 * (r : ℝ) * (α - β) =
            2 * ((m : ℝ) - r) * α + 2 * ((m : ℝ) + r) * β := by ring
        rw [e1] at ha; rw [e2] at hb; linarith
      have h2 : Real.cos (2 * (m : ℝ) * (α - β)) * Real.cos (2 * (r : ℝ) * (α + β)) =
          (Real.cos (2 * ((m : ℝ) + r) * α - 2 * ((m : ℝ) - r) * β) +
           Real.cos (2 * ((m : ℝ) - r) * α - 2 * ((m : ℝ) + r) * β)) / 2 := by
        have ha := Real.cos_add (2 * (m : ℝ) * (α - β)) (2 * (r : ℝ) * (α + β))
        have hb := Real.cos_sub (2 * (m : ℝ) * (α - β)) (2 * (r : ℝ) * (α + β))
        have e1 : 2 * (m : ℝ) * (α - β) + 2 * (r : ℝ) * (α + β) =
            2 * ((m : ℝ) + r) * α - 2 * ((m : ℝ) - r) * β := by ring
        have e2 : 2 * (m : ℝ) * (α - β) - 2 * (r : ℝ) * (α + β) =
            2 * ((m : ℝ) - r) * α - 2 * ((m : ℝ) + r) * β := by ring
        rw [e1] at ha; rw [e2] at hb; linarith
      have h3 := Real.cos_add (2 * ((m : ℝ) + r) * α) (2 * ((m : ℝ) - r) * β)
      have h4 := Real.cos_sub (2 * ((m : ℝ) + r) * α) (2 * ((m : ℝ) - r) * β)
      have h5 := Real.cos_add (2 * ((m : ℝ) - r) * α) (2 * ((m : ℝ) + r) * β)
      have h6 := Real.cos_sub (2 * ((m : ℝ) - r) * α) (2 * ((m : ℝ) + r) * β)
      have ea : (((m : ℤ) - r : ℝ) * (2 * α)) = 2 * ((m : ℝ) - r) * α := by push_cast; ring
      have eb : (((m : ℤ) + r : ℝ) * (2 * β)) = 2 * ((m : ℝ) + r) * β := by push_cast; ring
      have ec : (((m : ℤ) + r : ℝ) * (2 * α)) = 2 * ((m : ℝ) + r) * α := by push_cast; ring
      have ed : (((m : ℤ) - r : ℝ) * (2 * β)) = 2 * ((m : ℝ) - r) * β := by push_cast; ring
      rw [ea, eb, ec, ed]
      linarith
    push_cast
    linear_combination -(absSinCoeff m * absSinCoeff r) * htrig
  have hxy_fact : |x - y| = |Real.sin (α + β)| * |Real.sin (α - β)| := by
    rw [← abs_mul]
    congr 1
    have h1 : Real.sin (α + β) * Real.sin (α - β) = Real.sin α ^ 2 - Real.sin β ^ 2 := by
      rw [Real.sin_add, Real.sin_sub]
      have hca := Real.cos_sq_add_sin_sq α
      have hcb := Real.cos_sq_add_sin_sq β
      nlinarith
    rw [h1, hsinα, hsinβ, Real.sq_sqrt hx0, Real.sq_sqrt hy0]
  have herr1 : |absSinSeries L (α + β) - (|Real.sin (α + β)|)| ≤ 1 / (Real.pi * (L : ℝ)) := by
    rw [abs_sub_comm]
    refine (abs_abs_sin_sub_absSinSeries_le L (α + β)).trans ?_
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  have herr2 : |absSinSeries L (α - β) - (|Real.sin (α - β)|)| ≤ 1 / (Real.pi * (L : ℝ)) := by
    rw [abs_sub_comm]
    refine (abs_abs_sin_sub_absSinSeries_le L (α - β)).trans ?_
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  have hsin_le : |Real.sin (α + β)| ≤ Real.sqrt (2 * (x + y)) := by
    have h1 : |Real.sin (α + β)| ≤ |Real.sin α| + |Real.sin β| := by
      rw [Real.sin_add]
      calc |Real.sin α * Real.cos β + Real.cos α * Real.sin β|
          ≤ |Real.sin α * Real.cos β| + |Real.cos α * Real.sin β| := abs_add_le _ _
        _ = |Real.sin α| * |Real.cos β| + |Real.cos α| * |Real.sin β| := by rw [abs_mul, abs_mul]
        _ ≤ |Real.sin α| * 1 + 1 * |Real.sin β| := by
            gcongr
            · exact Real.abs_cos_le_one _
            · exact Real.abs_cos_le_one _
        _ = |Real.sin α| + |Real.sin β| := by ring
    rw [hsinα, hsinβ, abs_of_nonneg hsqx0, abs_of_nonneg hsqy0] at h1
    have hcs : Real.sqrt x + Real.sqrt y ≤ Real.sqrt (2 * (x + y)) := by
      have hsq : (Real.sqrt x + Real.sqrt y) ^ 2 ≤ 2 * (x + y) := by
        have hx := Real.sq_sqrt hx0
        have hy := Real.sq_sqrt hy0
        nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y)]
      exact Real.le_sqrt_of_sq_le hsq
    exact h1.trans hcs
  have hsin_le2 : |Real.sin (α - β)| ≤ Real.sqrt (2 * (x + y)) := by
    have h1 : |Real.sin (α - β)| ≤ |Real.sin α| + |Real.sin β| := by
      rw [Real.sin_sub]
      calc |Real.sin α * Real.cos β - Real.cos α * Real.sin β|
          ≤ |Real.sin α * Real.cos β| + |Real.cos α * Real.sin β| := abs_sub _ _
        _ = |Real.sin α| * |Real.cos β| + |Real.cos α| * |Real.sin β| := by rw [abs_mul, abs_mul]
        _ ≤ |Real.sin α| * 1 + 1 * |Real.sin β| := by
            gcongr
            · exact Real.abs_cos_le_one _
            · exact Real.abs_cos_le_one _
        _ = |Real.sin α| + |Real.sin β| := by ring
    rw [hsinα, hsinβ, abs_of_nonneg hsqx0, abs_of_nonneg hsqy0] at h1
    have hcs : Real.sqrt x + Real.sqrt y ≤ Real.sqrt (2 * (x + y)) := by
      have hsq : (Real.sqrt x + Real.sqrt y) ^ 2 ≤ 2 * (x + y) := by
        have hx := Real.sq_sqrt hx0
        have hy := Real.sq_sqrt hy0
        nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y)]
      exact Real.le_sqrt_of_sq_le hsq
    exact h1.trans hcs
  rw [hfact, hxy_fact]
  set A := absSinSeries L (α + β)
  set B := absSinSeries L (α - β)
  set S₁ := |Real.sin (α + β)|
  set S₂ := |Real.sin (α - β)|
  have halg : A * B - S₁ * S₂ = (A - S₁) * S₂ + S₁ * (B - S₂) + (A - S₁) * (B - S₂) := by ring
  rw [halg]
  have htri : |(A - S₁) * S₂ + S₁ * (B - S₂) + (A - S₁) * (B - S₂)| ≤
      |A - S₁| * S₂ + S₁ * |B - S₂| + |A - S₁| * |B - S₂| := by
    calc |(A - S₁) * S₂ + S₁ * (B - S₂) + (A - S₁) * (B - S₂)|
        ≤ |(A - S₁) * S₂ + S₁ * (B - S₂)| + |(A - S₁) * (B - S₂)| := abs_add_le _ _
      _ ≤ |(A - S₁) * S₂| + |S₁ * (B - S₂)| + |(A - S₁) * (B - S₂)| := by
          gcongr; exact abs_add_le _ _
      _ = |A - S₁| * S₂ + S₁ * |B - S₂| + |A - S₁| * |B - S₂| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (abs_nonneg _), abs_of_nonneg (abs_nonneg _)]
  have h1 : |A - S₁| * S₂ ≤ (1 / (Real.pi * (L : ℝ))) * Real.sqrt (2 * (x + y)) :=
    mul_le_mul herr1 hsin_le2 (abs_nonneg _) (by positivity)
  have h2 : S₁ * |B - S₂| ≤ Real.sqrt (2 * (x + y)) * (1 / (Real.pi * (L : ℝ))) :=
    mul_le_mul hsin_le herr2 (abs_nonneg _) (Real.sqrt_nonneg _)
  have h3 : |A - S₁| * |B - S₂| ≤ (1 / (Real.pi * (L : ℝ))) * (1 / (Real.pi * (L : ℝ))) :=
    mul_le_mul herr1 herr2 (abs_nonneg _) (by positivity)
  have hsqrt_mul : Real.sqrt (2 * (x + y)) = Real.sqrt 2 * Real.sqrt (x + y) :=
    Real.sqrt_mul (by norm_num) (x + y)
  have hsq : (1 / (Real.pi * (L : ℝ))) * (1 / (Real.pi * (L : ℝ))) =
      1 / (Real.pi ^ 2 * (L : ℝ) ^ 2) := by ring
  rw [hsqrt_mul] at h1 h2
  rw [hsq] at h3
  have hsum12 : (1 / (Real.pi * (L : ℝ))) * (Real.sqrt 2 * Real.sqrt (x + y)) +
      (Real.sqrt 2 * Real.sqrt (x + y)) * (1 / (Real.pi * (L : ℝ))) =
      (2 * Real.sqrt 2 / (Real.pi * (L : ℝ))) * Real.sqrt (x + y) := by ring
  linarith [htri, h1, h2, h3, hsum12]

/-- Total weighted `ℓ₁` coefficient norm of `absSubPoly2DCoeff L` at radius `R ≥ 1`. -/
theorem sum_abs_absSubPoly2DCoeff_le (L : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∑ i ∈ Finset.range (2 * L + 1), ∑ j ∈ Finset.range (2 * L + 1),
        |absSubPoly2DCoeff L i j| * R ^ (i + j) ≤
      4 * (4 * R + 3) ^ (4 * L) := by
  have hR0 : 0 ≤ R := by linarith
  have hbase : 1 ≤ 4 * R + 3 := by linarith
  let Q : ℝ[X] := 1 - 2 * Polynomial.X
  have hlin : polyNorm Q R ≤ 2 * R + 1 := by
    refine (polyNorm_sub_le _ _ hR0).trans ?_
    have h1 : polyNorm (1 : ℝ[X]) R = 1 := by
      rw [show (1 : ℝ[X]) = Polynomial.C 1 by simp, polyNorm_C]; norm_num
    have h2X : polyNorm (2 * Polynomial.X) R = 2 * R := by
      rw [show (2 : ℝ[X]) * Polynomial.X = (2 : ℝ) • Polynomial.X by
        rw [Polynomial.smul_eq_C_mul, Polynomial.C_ofNat], polyNorm_smul, polyNorm_X]
      norm_num
    rw [h1, h2X]; linarith
  have hTcomp : ∀ k : ℤ, k.natAbs ≤ 2 * L →
      polyNorm ((T ℝ k).comp Q) R ≤ (4 * R + 3) ^ (2 * L) := fun k hk => by
    rw [← T_natAbs ℝ k]
    calc polyNorm ((T ℝ k.natAbs).comp Q) R
        ≤ polyNorm (T ℝ k.natAbs) (polyNorm Q R) := polyNorm_comp_le (T ℝ k.natAbs) Q hR0
      _ ≤ polyNorm (T ℝ k.natAbs) (2 * R + 1) :=
          polyNorm_mono (T ℝ k.natAbs) (polyNorm_nonneg Q hR0) hlin
      _ ≤ (2 * (2 * R + 1) + 1) ^ k.natAbs := polyNorm_chebyshevT_le k.natAbs (by linarith)
      _ = (4 * R + 3) ^ k.natAbs := by ring_nf
      _ ≤ (4 * R + 3) ^ (2 * L) := pow_le_pow_right₀ hbase hk
  have hdeg : ∀ k : ℤ, k.natAbs ≤ 2 * L → ((T ℝ k).comp Q).natDegree ≤ 2 * L := fun k hk => by
    refine Polynomial.natDegree_comp_le.trans ?_
    have hT : (T ℝ k).natDegree = k.natAbs := natDegree_T ℝ k
    have hlin_deg : Q.natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact Polynomial.natDegree_mul_le.trans (by simp)
    rw [hT]; exact (Nat.mul_le_mul_left _ hlin_deg).trans (by omega)
  have hsum_c : ∑ m ∈ Finset.range (L + 1), |absSinCoeff m| ≤ 2 := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos L)]
    have h2pi : 2 / Real.pi ≤ 1 := by
      rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
    have h0 : |absSinCoeff 0| ≤ 1 := by
      simp only [absSinCoeff, ↓reduceIte,
        abs_of_pos (div_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)]
      exact h2pi
    have hIco : Finset.Ico 1 (L + 1) = Finset.Icc 1 L := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIco]
    have hrest : ∑ m ∈ Finset.Icc 1 L, |absSinCoeff m| ≤ 1 := by
      have hterm : ∀ m ∈ Finset.Icc 1 L,
          |absSinCoeff m| = (4 / Real.pi) * (1 / (4 * (m : ℝ) ^ 2 - 1)) := fun m hm => by
        rw [Finset.mem_Icc] at hm
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm.1
        have hden : 0 < 4 * (m : ℝ) ^ 2 - 1 := by nlinarith
        simp only [absSinCoeff, show m ≠ 0 by omega, ↓reduceIte, abs_div, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (mul_pos Real.pi_pos hden)]
        field_simp [Real.pi_pos.ne', hden.ne']
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_Icc_inv_four_sq_sub_one L]
      have hle : 1 / 2 - 1 / (2 * (2 * (L : ℝ) + 1)) ≤ 1 / 2 := by
        linarith [show (0 : ℝ) ≤ 1 / (2 * (2 * (L : ℝ) + 1)) by positivity]
      calc 4 / Real.pi * (1 / 2 - 1 / (2 * (2 * (L : ℝ) + 1)))
          ≤ 4 / Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 2 / Real.pi := by ring
        _ ≤ 1 := h2pi
    linarith
  let s := Finset.range (L + 1) ×ˢ Finset.range (L + 1)
  let t := Finset.range (2 * L + 1)
  let w : ℕ × ℕ → ℝ := fun p => |absSinCoeff p.1| * |absSinCoeff p.2|
  let A : ℕ × ℕ → ℕ → ℝ := fun p i => |((T ℝ ((p.1 : ℤ) - p.2)).comp Q).coeff i|
  let B : ℕ × ℕ → ℕ → ℝ := fun p i => |((T ℝ ((p.1 : ℤ) + p.2)).comp Q).coeff i|
  have hpt : ∀ i j,
      |absSubPoly2DCoeff L i j| * R ^ (i + j) ≤
      (1 / 2 : ℝ) * ((∑ p ∈ s, w p * (A p i * B p j)) * R ^ i * R ^ j +
        (∑ p ∈ s, w p * (B p i * A p j)) * R ^ i * R ^ j) := by
    intro i j
    unfold absSubPoly2DCoeff
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc, pow_add]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hprod :
        |∑ m ∈ Finset.range (L + 1), ∑ r ∈ Finset.range (L + 1),
          absSinCoeff m * absSinCoeff r *
            ((((T ℝ ((m : ℤ) - r)).comp Q).coeff i * ((T ℝ ((m : ℤ) + r)).comp Q).coeff j) +
             (((T ℝ ((m : ℤ) + r)).comp Q).coeff i * ((T ℝ ((m : ℤ) - r)).comp Q).coeff j))| ≤
        (∑ p ∈ s, w p * (A p i * B p j)) + (∑ p ∈ s, w p * (B p i * A p j)) := by
      rw [← Finset.sum_add_distrib, Finset.sum_product]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
      rw [abs_mul, abs_mul]
      have htri := abs_add_le
        (((T ℝ ((m : ℤ) - r)).comp Q).coeff i * ((T ℝ ((m : ℤ) + r)).comp Q).coeff j)
        (((T ℝ ((m : ℤ) + r)).comp Q).coeff i * ((T ℝ ((m : ℤ) - r)).comp Q).coeff j)
      rw [abs_mul, abs_mul] at htri
      calc |absSinCoeff m| * |absSinCoeff r| * |_ + _|
          ≤ |absSinCoeff m| * |absSinCoeff r| * (A (m, r) i * B (m, r) j +
              B (m, r) i * A (m, r) j) := mul_le_mul_of_nonneg_left htri (by positivity)
        _ = w (m, r) * (A (m, r) i * B (m, r) j) + w (m, r) * (B (m, r) i * A (m, r) j) := by
            simp only [w]; ring
    calc |∑ m ∈ Finset.range (L + 1), ∑ r ∈ Finset.range (L + 1), _| * (R ^ i * R ^ j)
        ≤ ((∑ p ∈ s, w p * (A p i * B p j)) + (∑ p ∈ s, w p * (B p i * A p j))) *
            (R ^ i * R ^ j) := mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = (∑ p ∈ s, w p * (A p i * B p j)) * R ^ i * R ^ j +
            (∑ p ∈ s, w p * (B p i * A p j)) * R ^ i * R ^ j := by ring
  calc ∑ i ∈ t, ∑ j ∈ t, |absSubPoly2DCoeff L i j| * R ^ (i + j)
      ≤ ∑ i ∈ t, ∑ j ∈ t,
          (1 / 2 : ℝ) * ((∑ p ∈ s, w p * (A p i * B p j)) * R ^ i * R ^ j +
            (∑ p ∈ s, w p * (B p i * A p j)) * R ^ i * R ^ j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
    _ = (1 / 2 : ℝ) * ∑ m ∈ Finset.range (L + 1), ∑ r ∈ Finset.range (L + 1),
          |absSinCoeff m| * |absSinCoeff r| *
            (2 * (polyNorm ((T ℝ ((m : ℤ) - r)).comp Q) R *
              polyNorm ((T ℝ ((m : ℤ) + r)).comp Q) R)) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
        rw [sum_bilinear_swap s t w A B (fun i => R ^ i) (fun j => R ^ j),
          sum_bilinear_swap s t w B A (fun i => R ^ i) (fun j => R ^ j),
          ← Finset.sum_add_distrib, Finset.sum_product]
        congr 1
        refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_range] at hm hr
        have h1 : ((m : ℤ) - r).natAbs ≤ 2 * L := by omega
        have h2 : ((m : ℤ) + r).natAbs ≤ 2 * L := by omega
        simp only [w, A, B, t]
        rw [← polyNorm_eq_sum_of_natDegree_le (hdeg _ h1),
          ← polyNorm_eq_sum_of_natDegree_le (hdeg _ h2)]
        ring
    _ ≤ (1 / 2 : ℝ) * ∑ m ∈ Finset.range (L + 1), ∑ r ∈ Finset.range (L + 1),
          |absSinCoeff m| * |absSinCoeff r| * (2 * (4 * R + 3) ^ (4 * L)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm =>
          Finset.sum_le_sum fun r hr => ?_) (by norm_num)
        rw [Finset.mem_range] at hm hr
        have h1 := hTcomp ((m : ℤ) - r) (by omega)
        have h2 := hTcomp ((m : ℤ) + r) (by omega)
        have hprod : polyNorm ((T ℝ ((m : ℤ) - r)).comp Q) R *
            polyNorm ((T ℝ ((m : ℤ) + r)).comp Q) R ≤ (4 * R + 3) ^ (4 * L) := by
          calc _ ≤ (4 * R + 3) ^ (2 * L) * (4 * R + 3) ^ (2 * L) :=
                mul_le_mul h1 h2 (polyNorm_nonneg _ hR0) (by positivity)
            _ = (4 * R + 3) ^ (4 * L) := by rw [← pow_add]; congr 1; omega
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = (∑ m ∈ Finset.range (L + 1), |absSinCoeff m|) ^ 2 * (4 * R + 3) ^ (4 * L) := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ ≤ 4 * (4 * R + 3) ^ (4 * L) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hnn : 0 ≤ ∑ m ∈ Finset.range (L + 1), |absSinCoeff m| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        nlinarith

end

end Papers.arxiv_2403_09033
