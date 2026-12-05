module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergő Nemes, "Simple error bounds for an
   asymptotic expansion of the partition function", arXiv:2402.07115,
   https://arxiv.org/abs/2402.07115, DOI: https://doi.org/10.1007/s11139-024-00958-8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ClassFieldHecke.BruinierOnoSalie
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import PaperLib.NumberTheory.ClassFieldHecke.BruinierOnoOrbit
import PaperLib.NumberTheory.ClassFieldHecke.BruinierOnoTrace
import Mathlib.Analysis.Calculus.MeanValue
import Papers.arxiv_2402_07115.SmallNCheck
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Rademacher Series and Analytic Error Bound for the Partition Function

This module establishes the Salié sum identities, Rademacher's convergent series for the integer
partition function $p(n)$, and the uniform error bound comparing $p(n)$ against the leading
hyperbolic-exponential main term for all $n \ge 1$.

## Main declarations

* `Papers.arxiv_2402_07115.salieSum_im_eq_zero`, `Papers.arxiv_2402_07115.salieSum_one`,
  `Papers.arxiv_2402_07115.norm_etaGaussSum_eq_one`, `Papers.arxiv_2402_07115.norm_salieSum_le`:
  reality, unit-modulus evaluation, and totient/square-root upper bounds for `TauCeti.salieSum`
  and `TauCeti.etaGaussSum`.
* `Papers.arxiv_2402_07115.rademacherKloosterman`,
  `Papers.arxiv_2402_07115.rademacherKloosterman_def`,
  `Papers.arxiv_2402_07115.rademacher_hasSum_partition`:
  classical Kloosterman sum $A_k(n)$ and Rademacher's convergent series for $p(n)$.
* `Papers.arxiv_2402_07115.mu`, `Papers.arxiv_2402_07115.mu_def`,
  `Papers.arxiv_2402_07115.rademacherLead`, `Papers.arxiv_2402_07115.rademacherLead_def`,
  `Papers.arxiv_2402_07115.abs_leading_sub_rademacherLead_le`:
  leading Rademacher main term and uniform bound
  $|\widehat{R}(n)| \le \exp(-\frac{\pi}{2}\sqrt{2n/3})$ for all $n \ge 1$.

## Source correspondence

* Source file: `main.tex` (`arXiv:2402.07115`):
  - `\eqref{eq3}`: `Papers.arxiv_2402_07115.rademacher_hasSum_partition`.
  - `\label{lemma3}` (analytic and small-$n$ estimate): `Papers.arxiv_2402_07115.mu`,
    `Papers.arxiv_2402_07115.rademacherLead`,
    `Papers.arxiv_2402_07115.abs_leading_sub_rademacherLead_le`.

## Formalization Notes

None.
-/

public section

open Complex Filter Finset Real
open PaperLib.NumberTheory.ClassFieldHecke
open scoped BigOperators

namespace Papers.arxiv_2402_07115

/-! ### 1. Salié Sums, $\eta$-Gauss Sums, and Rademacher's Series -/

/-- The Salié sum `TauCeti.salieSum k n` has zero imaginary part for all `k, n : ℕ`. -/
theorem salieSum_im_eq_zero (k n : ℕ) : (TauCeti.salieSum k n).im = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [TauCeti.salieSum_def]
  · have hN : 0 < 12 * k := by omega
    have hconj : starRingEnd ℂ (TauCeti.salieSum k n) = TauCeti.salieSum k n := by
      rw [TauCeti.salieSum_def, map_sum]
      let f : ℕ → ℂ := fun b ↦
        if (24 * k : ℤ) ∣ ((b : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) then
          (TauCeti.chi12 (b : ℤ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) / ((12 * k : ℕ) : ℂ))
        else 0
      change (∑ b ∈ Finset.range (12 * k), starRingEnd ℂ (f b)) =
        ∑ b ∈ Finset.range (12 * k), f b
      have hperm : (∑ b ∈ Finset.range (12 * k), f ((12 * k - b) % (12 * k))) =
          ∑ b ∈ Finset.range (12 * k), f b := by
        refine Finset.sum_nbij (fun b ↦ (12 * k - b) % (12 * k))
          (fun b _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hN)) ?_ ?_ (fun _ _ ↦ rfl)
        · intro b₁ hb₁ b₂ hb₂ heq
          dsimp only at heq
          have h1 := Finset.mem_range.mp hb₁; have h2 := Finset.mem_range.mp hb₂
          rcases eq_or_ne b₁ 0 with rfl | h10 <;> rcases eq_or_ne b₂ 0 with rfl | h20
          · rfl
          · simp only [Nat.sub_zero, Nat.mod_self,
              Nat.mod_eq_of_lt (by omega : 12 * k - b₂ < 12 * k)] at heq; omega
          · simp only [Nat.sub_zero, Nat.mod_self,
              Nat.mod_eq_of_lt (by omega : 12 * k - b₁ < 12 * k)] at heq; omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
        · intro y hy
          have hy' := Finset.mem_range.mp hy
          refine ⟨(12 * k - y) % (12 * k), Finset.mem_range.mpr (Nat.mod_lt _ hN), ?_⟩
          dsimp only
          rcases eq_or_ne y 0 with rfl | hy0
          · simp
          · rw [Nat.mod_eq_of_lt (by omega : 12 * k - y < 12 * k),
              show 12 * k - (12 * k - y) = y by omega, Nat.mod_eq_of_lt hy']
      rw [← hperm]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hb' := Finset.mem_range.mp hb
      rcases eq_or_ne b 0 with rfl | hb0
      · simp [f, TauCeti.chi12_def]
      · set b' : ℕ := 12 * k - b
        have hbr : (b' : ℤ) = 12 * (k : ℤ) - (b : ℤ) := by omega
        have hchi : TauCeti.chi12 (b' : ℤ) = TauCeti.chi12 (b : ℤ) := by
          rw [hbr, show 12 * (k : ℤ) - (b : ℤ) = -(b : ℤ) + 12 * (k : ℤ) by ring,
            TauCeti.chi12_add_twelve_mul, TauCeti.chi12_neg]
        have hdvd_iff : (24 * k : ℤ) ∣ ((b' : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) ↔
            (24 * k : ℤ) ∣ ((b : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) := by
          have hsub : ((b' : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) -
              ((b : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) =
              (24 * k : ℤ) * (6 * (k : ℤ) - (b : ℤ)) := by rw [hbr]; ring
          constructor <;> intro hd
          · rw [show ((b : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) =
              ((b' : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) -
              (24 * k : ℤ) * (6 * (k : ℤ) - (b : ℤ)) by linarith]
            exact dvd_sub hd (dvd_mul_right _ _)
          · rw [show ((b' : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) =
              ((b : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) +
              (24 * k : ℤ) * (6 * (k : ℤ) - (b : ℤ)) by linarith]
            exact dvd_add hd (dvd_mul_right _ _)
        dsimp only [f]; rw [Nat.mod_eq_of_lt (by omega : b' < 12 * k)]
        by_cases h1 : (24 * k : ℤ) ∣ ((b : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ))
        · have h2 := hdvd_iff.mpr h1
          simp only [h1, h2, ↓reduceIte, map_mul, map_intCast, hchi]
          congr 1; rw [← Complex.exp_conj]
          have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
          have hbrC : (b' : ℂ) = 12 * (k : ℂ) - (b : ℂ) := by exact_mod_cast hbr
          have hconj_arg :
              (starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) / ((12 * k : ℕ) : ℂ)) =
              2 * (Real.pi : ℂ) * Complex.I * (b' : ℂ) / ((12 * k : ℕ) : ℂ) +
                ((-1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
            simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
              map_natCast]
            rw [hbrC]; push_cast; field_simp [hkC]; ring
          rw [hconj_arg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        · have h2 : ¬ (24 * k : ℤ) ∣ ((b' : ℤ) ^ 2 + ((24 * n - 1 : ℕ) : ℤ)) :=
            fun h ↦ h1 (hdvd_iff.mp h)
          simp [h1, h2]
    have him := congrArg Complex.im hconj
    simp only [Complex.conj_im] at him; linarith

/-- Evaluation of the Salié sum at `k = 1` for `1 ≤ n`: `TauCeti.salieSum 1 n = 2 * √3`. -/
theorem salieSum_one {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.salieSum 1 n = ((2 * Real.sqrt 3 : ℝ) : ℂ) := by
  rw [TauCeti.salieSum_def]
  have hdvd : ∀ b : ℤ,
      ((24 * (1 : ℕ) : ℤ) ∣ (b ^ 2 + ((24 * n - 1 : ℕ) : ℤ))) ↔
        ((24 : ℤ) ∣ (b ^ 2 - 1)) := fun b ↦ by
    have hD : ((24 * n - 1 : ℕ) : ℤ) = 24 * (n : ℤ) - 1 := by omega
    rw [hD, show b ^ 2 + (24 * (n : ℤ) - 1) = (b ^ 2 - 1) + 24 * (n : ℤ) by ring,
      show (24 * (1 : ℕ) : ℤ) = 24 by norm_num]
    exact ⟨fun h ↦ (dvd_add_left (dvd_mul_right 24 (n : ℤ))).mp h,
      fun h ↦ dvd_add h (dvd_mul_right 24 (n : ℤ))⟩
  simp only [mul_one, hdvd]
  rw [show (12 : ℕ) = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by decide]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [TauCeti.chi12_def]
  have he1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * 7 / 12) =
      -Complex.exp ((Real.pi : ℂ) * Complex.I / 6) := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * 7 / 12 =
        (Real.pi : ℂ) * Complex.I / 6 + (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have he2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * 5 / 12) =
      -Complex.exp (-((Real.pi : ℂ) * Complex.I / 6)) := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * 5 / 12 =
        -((Real.pi : ℂ) * Complex.I / 6) + (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have he3 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * 11 / 12) =
      Complex.exp (-((Real.pi : ℂ) * Complex.I / 6)) := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * 11 / 12 =
        -((Real.pi : ℂ) * Complex.I / 6) + 2 * (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have he4 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 12) =
      Complex.exp ((Real.pi : ℂ) * Complex.I / 6) := by congr 1; ring
  have hcos : Complex.exp ((Real.pi : ℂ) * Complex.I / 6) +
      Complex.exp (-((Real.pi : ℂ) * Complex.I / 6)) =
      2 * Complex.cos ((Real.pi / 6 : ℝ) : ℂ) := by
    rw [Complex.cos]
    have h1 : (Real.pi : ℂ) * Complex.I / 6 = ((Real.pi / 6 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, show -(((Real.pi / 6 : ℝ) : ℂ) * Complex.I) =
      -((Real.pi / 6 : ℝ) : ℂ) * Complex.I by ring]; ring
  have hcosR : Complex.cos ((Real.pi / 6 : ℝ) : ℂ) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_six]
  rw [he1, he2, he3, he4]
  have hlin : Complex.exp ((Real.pi : ℂ) * Complex.I / 6) +
      - -Complex.exp (-((Real.pi : ℂ) * Complex.I / 6)) +
      - -Complex.exp ((Real.pi : ℂ) * Complex.I / 6) +
      Complex.exp (-((Real.pi : ℂ) * Complex.I / 6)) =
      2 * (Complex.exp ((Real.pi : ℂ) * Complex.I / 6) +
        Complex.exp (-((Real.pi : ℂ) * Complex.I / 6))) := by ring
  rw [hlin, hcos, hcosR]; push_cast; ring

/-- The normalized $\eta$-Gauss sum `TauCeti.etaGaussSum h k` has unit norm whenever `1 ≤ k`
and `IsCoprime h (k : ℤ)`. -/
theorem norm_etaGaussSum_eq_one {h : ℤ} {k : ℕ} (hk : 1 ≤ k) (hcop : IsCoprime h (k : ℤ)) :
    ‖TauCeti.etaGaussSum h k‖ = 1 := by
  obtain ⟨a, b, hab⟩ := hcop
  have hdet : (k : ℤ) * b - h * (-a) = 1 := by linarith
  have hinv := TauCeti.inv_etaMultiplier_mul_exp hk hdet
  have hnorm_mult := (TauCeti.eta_transform_and_norm hk hdet).1
  rw [← Complex.norm_conj, ← hinv, norm_mul, norm_inv, hnorm_mult, inv_one, one_mul,
    show -(Real.pi : ℂ) * Complex.I * ((-a : ℤ) : ℂ) / ((12 * k : ℕ) : ℂ) =
      ((-Real.pi * ((-a : ℤ) : ℝ) / ((12 * k : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Totient upper bound for the Salié sum: `‖TauCeti.salieSum k n‖ ≤ √(12 / k) * φ(k)`. -/
theorem norm_salieSum_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ‖TauCeti.salieSum k n‖ ≤ Real.sqrt (12 / (k : ℝ)) * (k.totient : ℝ) := by
  have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) / 12) :=
    Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hk) (by norm_num))
  have hsalie := congrArg norm (TauCeti.salie_selberg_sum hk hn)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le] at hsalie
  have hsum_le :
      ‖∑ h ∈ (Finset.range k).filter (fun h ↦ Nat.Coprime h k),
        starRingEnd ℂ (TauCeti.etaGaussSum (h : ℤ) k) *
          Complex.exp (-(Real.pi : ℂ) * Complex.I * ((24 * n - 1 : ℕ) : ℂ) * (h : ℂ) /
            ((12 * k : ℕ) : ℂ))‖ ≤ (k.totient : ℝ) := by
    calc _ ≤ ∑ h ∈ (Finset.range k).filter (fun h ↦ Nat.Coprime h k),
            ‖starRingEnd ℂ (TauCeti.etaGaussSum (h : ℤ) k) *
              Complex.exp (-(Real.pi : ℂ) * Complex.I * ((24 * n - 1 : ℕ) : ℂ) * (h : ℂ) /
                ((12 * k : ℕ) : ℂ))‖ := norm_sum_le _ _
      _ = ∑ _h ∈ (Finset.range k).filter (fun h ↦ Nat.Coprime h k), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun h hh ↦ ?_
          have hcop_int : IsCoprime (h : ℤ) (k : ℤ) :=
            Int.isCoprime_iff_nat_coprime.mpr (by simpa using (Finset.mem_filter.mp hh).2)
          rw [norm_mul, Complex.norm_conj, norm_etaGaussSum_eq_one hk hcop_int, one_mul,
            show -(Real.pi : ℂ) * Complex.I * ((24 * n - 1 : ℕ) : ℂ) * (h : ℂ) /
                ((12 * k : ℕ) : ℂ) =
              ((-Real.pi * ((24 * n - 1 : ℕ) : ℝ) * (h : ℝ) / ((12 * k : ℕ) : ℝ) : ℝ) : ℂ) *
                Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
      _ = (((Finset.range k).filter (fun h ↦ Nat.Coprime h k)).card : ℝ) := by simp
      _ = (k.totient : ℝ) := by
          congr 1; rw [Nat.totient_eq_card_coprime]; congr 1; ext h; simp [Nat.coprime_comm]
  rw [hsalie] at hsum_le
  refine ((le_div_iff₀' hsqrt_pos).mpr hsum_le).trans_eq ?_
  rw [div_eq_mul_inv, ← Real.sqrt_inv, inv_div, mul_comm]

/-- Square-root upper bound for the Salié sum: `‖TauCeti.salieSum k n‖ ≤ √(12 * k)`. -/
theorem norm_salieSum_le_sqrt_twelve_mul {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ‖TauCeti.salieSum k n‖ ≤ Real.sqrt (12 * (k : ℝ)) := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 := (norm_salieSum_le hk hn).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.totient_le k)) (Real.sqrt_nonneg _))
  refine h1.trans_eq ?_
  rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
  have hsk : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hkR).ne'
  have hsq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hkR.le
  field_simp [hsk]; nlinarith [hsq]

/-- Classical Kloosterman sum $A_k(n) = \sqrt{k / 12}\, \mathrm{Re}(B(k, n))$ appearing in
Rademacher's convergent series for $p(n)$. -/
@[expose] noncomputable def rademacherKloosterman (k n : ℕ) : ℝ :=
  Real.sqrt ((k : ℝ) / 12) * (TauCeti.salieSum k n).re

/-- Definitional unfolding of `Papers.arxiv_2402_07115.rademacherKloosterman`. -/
theorem rademacherKloosterman_def (k n : ℕ) :
    rademacherKloosterman k n = Real.sqrt ((k : ℝ) / 12) * (TauCeti.salieSum k n).re :=
  rfl

/-- Evaluation of `rademacherKloosterman 1 n = 1` for `1 ≤ n`. -/
theorem rademacherKloosterman_one {n : ℕ} (hn : 1 ≤ n) :
    rademacherKloosterman 1 n = 1 := by
  rw [rademacherKloosterman_def, salieSum_one hn, Complex.ofReal_re]
  have h12 : Real.sqrt (1 / 12 : ℝ) = (2 * Real.sqrt 3)⁻¹ := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div,
      show (12 : ℝ) = 4 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  simp only [Nat.cast_one]
  rw [h12, inv_mul_cancel₀ (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')]

/-- Totient bound `|rademacherKloosterman k n| ≤ φ(k)` for `1 ≤ k` and `1 ≤ n`. -/
theorem abs_rademacherKloosterman_le_totient {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    |rademacherKloosterman k n| ≤ (k.totient : ℝ) := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [rademacherKloosterman_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt ((k : ℝ) / 12) * |(TauCeti.salieSum k n).re|
      ≤ Real.sqrt ((k : ℝ) / 12) * (Real.sqrt (12 / (k : ℝ)) * (k.totient : ℝ)) :=
        mul_le_mul_of_nonneg_left
          ((Complex.abs_re_le_norm _).trans (norm_salieSum_le hk hn)) (Real.sqrt_nonneg _)
    _ = (k.totient : ℝ) := by
        rw [← mul_assoc, ← Real.sqrt_mul (by positivity),
          show ((k : ℝ) / 12) * (12 / (k : ℝ)) = 1 by field_simp [hkR.ne'],
          Real.sqrt_one, one_mul]

/-- Linear bound `|rademacherKloosterman k n| ≤ k` for `1 ≤ k` and `1 ≤ n`. -/
theorem abs_rademacherKloosterman_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    |rademacherKloosterman k n| ≤ (k : ℝ) :=
  (abs_rademacherKloosterman_le_totient hk hn).trans (Nat.cast_le.mpr (Nat.totient_le k))

/-- **Rademacher's convergent series for $p(n)$**: for every $n \ge 1$, the
Hardy--Ramanujan--Rademacher series converges unconditionally to
`Fintype.card (Nat.Partition n)`. -/
theorem rademacher_hasSum_partition {n : ℕ} (hn : 1 ≤ n) :
    HasSum
      (fun m : ℕ+ ↦
        (4 * Real.sqrt 3 / ((24 * n - 1 : ℕ) : ℝ)) *
          (rademacherKloosterman m.1 n / Real.sqrt (m.1 : ℝ)) *
          (Real.cosh (Real.pi / (6 * (m.1 : ℝ)) * Real.sqrt ((24 * n - 1 : ℕ) : ℝ)) -
            6 * (m.1 : ℝ) / (Real.pi * Real.sqrt ((24 * n - 1 : ℕ) : ℝ)) *
              Real.sinh (Real.pi / (6 * (m.1 : ℝ)) * Real.sqrt ((24 * n - 1 : ℕ) : ℝ))))
      (Fintype.card (Nat.Partition n) : ℝ) := by
  obtain ⟨hsumC, htsumC⟩ := TauCeti.bruinierOnoPClass_finsum_eq_tsum_salie hn
  have htrace := TauCeti.bruinierOnoPClass_tsum_eq hn
  rw [htsumC, Nat.card_eq_fintype_card] at htrace
  have hhasC : HasSum
      (fun m : ℕ+ ↦ TauCeti.salieSum m.1 n *
        (maassPhi (Real.pi * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) / (6 * (m.1 : ℝ))) : ℂ))
      (((24 * n - 1 : ℕ) : ℂ) * (Fintype.card (Nat.Partition n) : ℂ)) := by
    rw [← htrace]; exact hsumC.hasSum
  have hhasR : HasSum
      (fun m : ℕ+ ↦ (TauCeti.salieSum m.1 n).re *
        maassPhi (Real.pi * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) / (6 * (m.1 : ℝ))))
      (((24 * n - 1 : ℕ) : ℝ) * (Fintype.card (Nat.Partition n) : ℝ)) := by
    have hre := Complex.reCLM.hasSum hhasC
    refine hre.congr_fun (fun m ↦ ?_) |>.trans_eq ?_
    · simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    · simp only [Complex.reCLM_apply, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        mul_zero, sub_zero]
  have hD0 : ((24 * n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hscaled := hhasR.mul_left (((24 * n - 1 : ℕ) : ℝ)⁻¹)
  rw [inv_mul_cancel_left₀ hD0] at hscaled
  refine hscaled.congr_fun fun m ↦ ?_
  have hmR : (0 : ℝ) < (m.1 : ℝ) := Nat.cast_pos.mpr m.2
  have hDR : (0 : ℝ) < ((24 * n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsm : Real.sqrt (m.1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hmR).ne'
  have hsD : Real.sqrt ((24 * n - 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hDR).ne'
  have hsqrt_m12 : Real.sqrt ((m.1 : ℝ) / 12) = Real.sqrt (m.1 : ℝ) / (2 * Real.sqrt 3) := by
    rw [Real.sqrt_div hmR.le, show (12 : ℝ) = 4 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have harg : Real.pi * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) / (6 * (m.1 : ℝ)) =
      Real.pi / (6 * (m.1 : ℝ)) * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) := by ring
  rw [maassPhi_def, harg, rademacherKloosterman_def, hsqrt_m12]
  field_simp [hD0, hmR.ne', Real.pi_ne_zero, hs3, hsm, hsD]; ring

/-! ### 2. Leading Main Term and Analytic Tail Bound (`37 ≤ n`) -/

/-- Auxiliary argument $\mu(n) = \frac{\pi}{6}\sqrt{24n - 1}$. -/
@[expose] noncomputable def mu (n : ℕ) : ℝ :=
  Real.pi / 6 * Real.sqrt ((24 * n - 1 : ℕ) : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2402_07115.mu`. -/
theorem mu_def (n : ℕ) : mu n = Real.pi / 6 * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) :=
  rfl

/-- Leading Rademacher asymptotic term
$\frac{24n}{24n-1}\exp\bigl(\mu(n) - \pi\sqrt{2n/3}\bigr)\bigl(1 - \frac{1}{\mu(n)}\bigr)$. -/
@[expose] noncomputable def rademacherLead (n : ℕ) : ℝ :=
  ((24 * n : ℝ) / ((24 * n - 1 : ℕ) : ℝ)) *
    Real.exp (mu n - Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) * (1 - 1 / mu n)

/-- Definitional unfolding of `Papers.arxiv_2402_07115.rademacherLead`. -/
theorem rademacherLead_def (n : ℕ) :
    rademacherLead n =
      ((24 * n : ℝ) / ((24 * n - 1 : ℕ) : ℝ)) *
        Real.exp (mu n - Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) * (1 - 1 / mu n) :=
  rfl

private lemma maassPhi_le_exp {u : ℝ} (hu : 0 < u) : maassPhi u ≤ Real.exp u := by
  rw [maassPhi_def, Real.cosh_eq, Real.sinh_eq]
  have h1 : 1 + u ≤ Real.exp (2 * u) :=
    (by linarith : 1 + u ≤ 2 * u + 1).trans (Real.add_one_le_exp (2 * u))
  have h2 : (1 + u) * Real.exp (-u) ≤ Real.exp u := by
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u)).le
    rwa [← Real.exp_add, show 2 * u + -u = u by ring] at hmul
  have hdiff : 0 ≤ (Real.exp u - (1 + u) * Real.exp (-u)) / u :=
    div_nonneg (sub_nonneg.mpr h2) hu.le
  have hid : Real.exp u - 2 * ((Real.exp u + Real.exp (-u)) / 2 -
      (Real.exp u - Real.exp (-u)) / 2 / u) =
      (Real.exp u - (1 + u) * Real.exp (-u)) / u := by
    field_simp [hu.ne']; ring
  linarith

private lemma exp_neg_mul_maassPhi_eq {u : ℝ} (hu : u ≠ 0) :
    Real.exp (-u) * maassPhi u = (1 - 1 / u) + (1 + 1 / u) * Real.exp (-2 * u) := by
  rw [maassPhi_def, Real.cosh_eq, Real.sinh_eq]
  have he : Real.exp (-u) * Real.exp u = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have he2 : Real.exp (-u) * Real.exp (-u) = Real.exp (-(u * 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  field_simp [hu]
  linear_combination (u + 1) * he2 + (u - 1) * he

private lemma pi_sqrt_two_mul_div_three (n : ℕ) :
    Real.pi * Real.sqrt (2 * (n : ℝ) / 3) =
      Real.pi / 6 * Real.sqrt ((24 * n : ℕ) : ℝ) := by
  have h24 : 2 * (n : ℝ) / 3 = ((24 * n : ℕ) : ℝ) / 36 := by push_cast; ring
  rw [h24, Real.sqrt_div (by positivity),
    show Real.sqrt 36 = 6 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

private lemma mu_sub_pi_sqrt_eq {n : ℕ} (hn : 1 ≤ n) :
    mu n - Real.pi * Real.sqrt (2 * (n : ℝ) / 3) =
      -(Real.pi / 6) / (Real.sqrt ((24 * n - 1 : ℕ) : ℝ) + Real.sqrt ((24 * n : ℕ) : ℝ)) := by
  rw [mu_def, pi_sqrt_two_mul_div_three]
  have hsum_pos : 0 < Real.sqrt ((24 * n - 1 : ℕ) : ℝ) + Real.sqrt ((24 * n : ℕ) : ℝ) := by
    have : (0 : ℝ) < ((24 * n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hsq1 := Real.sq_sqrt (Nat.cast_nonneg (24 * n - 1))
  have hsq2 := Real.sq_sqrt (Nat.cast_nonneg (24 * n))
  have hcast : ((24 * n - 1 : ℕ) : ℝ) = ((24 * n : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hid : (Real.sqrt ((24 * n - 1 : ℕ) : ℝ) - Real.sqrt ((24 * n : ℕ) : ℝ)) *
      (Real.sqrt ((24 * n - 1 : ℕ) : ℝ) + Real.sqrt ((24 * n : ℕ) : ℝ)) = -1 := by
    rw [mul_comm, ← sq_sub_sq, hsq1, hsq2, hcast]; ring
  rw [eq_div_iff hsum_pos.ne']
  calc (Real.pi / 6 * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) -
          Real.pi / 6 * Real.sqrt ((24 * n : ℕ) : ℝ)) *
        (Real.sqrt ((24 * n - 1 : ℕ) : ℝ) + Real.sqrt ((24 * n : ℕ) : ℝ))
      = Real.pi / 6 * ((Real.sqrt ((24 * n - 1 : ℕ) : ℝ) - Real.sqrt ((24 * n : ℕ) : ℝ)) *
          (Real.sqrt ((24 * n - 1 : ℕ) : ℝ) + Real.sqrt ((24 * n : ℕ) : ℝ))) := by ring
    _ = -(Real.pi / 6) := by rw [hid]; ring

private lemma prefactor_le_one {n : ℕ} (hn : 1 ≤ n) :
    ((24 * n : ℝ) / ((24 * n - 1 : ℕ) : ℝ)) *
      Real.exp (mu n - Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) ≤ 1 := by
  set x : ℝ := (Real.sqrt ((24 * n : ℕ) : ℝ))⁻¹
  have hn24 : (16 : ℝ) ≤ ((24 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 16 ≤ 24 * n)
  have hsq24_ge : (4 : ℝ) ≤ Real.sqrt ((24 * n : ℕ) : ℝ) := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hn24
  have hx_pos : 0 < x := inv_pos.mpr (by linarith)
  have hx_le : x ≤ 1 / 4 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
  have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
  have hfrac : ((24 * n : ℝ) / ((24 * n - 1 : ℕ) : ℝ)) = (1 - x ^ 2)⁻¹ := by
    have hsq : Real.sqrt ((24 * n : ℕ) : ℝ) ^ 2 = 24 * (n : ℝ) := by
      simpa using Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((24 * n : ℕ) : ℝ))
    have hcast : ((24 * n - 1 : ℕ) : ℝ) = 24 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hx2 : x ^ 2 = (24 * (n : ℝ))⁻¹ := by simp only [x, inv_pow, hsq]
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hD0 : 24 * (n : ℝ) - 1 ≠ 0 := by linarith
    have h24 : 24 * (n : ℝ) ≠ 0 := by linarith
    rw [hcast, hx2]; field_simp [hD0, h24]
  have hexp_le : Real.exp (mu n - Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) ≤
      Real.exp (-(Real.pi / 12 * x)) := by
    rw [mu_sub_pi_sqrt_eq hn]; apply Real.exp_le_exp.mpr
    have hle_sqrt : Real.sqrt ((24 * n - 1 : ℕ) : ℝ) ≤ Real.sqrt ((24 * n : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le _ 1)
    have hsum_pos : 0 < Real.sqrt ((24 * n - 1 : ℕ) : ℝ) + Real.sqrt ((24 * n : ℕ) : ℝ) := by
      linarith [Real.sqrt_nonneg ((24 * n - 1 : ℕ) : ℝ)]
    have hdiv : (Real.pi / 6) / (2 * Real.sqrt ((24 * n : ℕ) : ℝ)) ≤
        (Real.pi / 6) / (Real.sqrt ((24 * n - 1 : ℕ) : ℝ) + Real.sqrt ((24 * n : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity [Real.pi_pos]) hsum_pos (by linarith)
    have heq : (Real.pi / 6) / (2 * Real.sqrt ((24 * n : ℕ) : ℝ)) = Real.pi / 12 * x := by
      simp only [x]; ring
    rw [neg_div]; linarith [hdiv, heq]
  have hpoly : 1 ≤ (1 - x ^ 2) * Real.exp (Real.pi / 12 * x) := by
    have ha : (0.2617 : ℝ) ≤ Real.pi / 12 := by linarith [Real.pi_gt_d4]
    have hsum : 1 + (Real.pi / 12 * x) + (Real.pi / 12 * x) ^ 2 / 2 ≤
        Real.exp (Real.pi / 12 * x) := by
      have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ Real.pi / 12 * x) 3
      rw [show (3 : ℕ) = 1 + 1 + 1 by rfl] at h
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at h
      linarith
    have hmono : 1 + (0.2617 : ℝ) * x + (0.2617 * x) ^ 2 / 2 ≤
        1 + (Real.pi / 12 * x) + (Real.pi / 12 * x) ^ 2 / 2 := by
      have hax : (0.2617 : ℝ) * x ≤ Real.pi / 12 * x := by gcongr
      nlinarith
    have hquad : 1 ≤ (1 - x ^ 2) * (1 + (0.2617 : ℝ) * x + (0.2617 * x) ^ 2 / 2) := by
      have hx2 : x ^ 2 ≤ 1 / 16 := by nlinarith
      have hx3 : x ^ 3 ≤ 1 / 64 := by nlinarith
      have hpos_inner :
          0 ≤ 0.2617 - x + 0.2617 ^ 2 / 2 * x - 0.2617 * x ^ 2 - 0.2617 ^ 2 / 2 * x ^ 3 := by
        nlinarith
      nlinarith
    exact hquad.trans (mul_le_mul_of_nonneg_left (hmono.trans hsum) h1mx2.le)
  calc ((24 * n : ℝ) / ((24 * n - 1 : ℕ) : ℝ)) *
        Real.exp (mu n - Real.pi * Real.sqrt (2 * (n : ℝ) / 3))
      ≤ (1 - x ^ 2)⁻¹ * Real.exp (-(Real.pi / 12 * x)) := by
        rw [hfrac]; exact mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr h1mx2.le)
    _ = ((1 - x ^ 2) * Real.exp (Real.pi / 12 * x))⁻¹ := by rw [Real.exp_neg, mul_inv]
    _ ≤ 1 := inv_le_one_of_one_le₀ hpoly

private lemma inv_mul_sqrt_le_telescoping {m : ℕ} (hm : 2 ≤ m) :
    1 / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤
      2 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsm1_pos : 0 < Real.sqrt ((m - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
  have hsm_le : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le m 1)
  have hdiff_sq : Real.sqrt (m : ℝ) ^ 2 - Real.sqrt ((m - 1 : ℕ) : ℝ) ^ 2 = 1 := by
    rw [Real.sq_sqrt hm_pos.le, Real.sq_sqrt hm1_pos.le, Nat.cast_sub (by omega)]
    push_cast; ring
  have hdiff_eq :
      1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ) =
        1 / (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) *
          (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ))) := by
    have hsum_ne : Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) ≠ 0 := by linarith
    field_simp [hsm1_pos.ne', hsm_pos.ne', hsum_ne]
    linear_combination hdiff_sq
  rw [hdiff_eq, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hprod : Real.sqrt ((m - 1 : ℕ) : ℝ) *
      (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) ≤ 2 * (m : ℝ) := by
    have h1 : Real.sqrt ((m - 1 : ℕ) : ℝ) *
        (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) ≤
        Real.sqrt (m : ℝ) * (2 * Real.sqrt (m : ℝ)) := by nlinarith
    have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
    linarith
  nlinarith

private lemma hasSum_telescoping_tail :
    HasSum
      (fun k : ℕ ↦ 2 * (1 / Real.sqrt ((k + 9 : ℕ) : ℝ) - 1 / Real.sqrt ((k + 10 : ℕ) : ℝ)))
      (2 / 3) := by
  have hnn : ∀ k : ℕ,
      0 ≤ 2 * (1 / Real.sqrt ((k + 9 : ℕ) : ℝ) - 1 / Real.sqrt ((k + 10 : ℕ) : ℝ)) := fun k ↦ by
    have h1 : (0 : ℝ) < Real.sqrt ((k + 9 : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have h2 : Real.sqrt ((k + 9 : ℕ) : ℝ) ≤ Real.sqrt ((k + 10 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : k + 9 ≤ k + 10))
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2))
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hsum : ∀ N : ℕ,
      (∑ k ∈ Finset.range N,
        2 * (1 / Real.sqrt ((k + 9 : ℕ) : ℝ) - 1 / Real.sqrt ((k + 10 : ℕ) : ℝ))) =
        2 / 3 - 2 / Real.sqrt ((N + 9 : ℕ) : ℝ) := fun N ↦ by
    rw [← Finset.mul_sum]
    have htel := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / Real.sqrt ((k + 9 : ℕ) : ℝ)) N
    have h9 : Real.sqrt ((0 + 9 : ℕ) : ℝ) = 3 := by
      rw [show ((0 + 9 : ℕ) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have htel' : (∑ i ∈ Finset.range N,
        (1 / Real.sqrt ((i + 9 : ℕ) : ℝ) - 1 / Real.sqrt ((i + 10 : ℕ) : ℝ))) =
        1 / 3 - 1 / Real.sqrt ((N + 9 : ℕ) : ℝ) := by
      rw [h9] at htel
      convert htel using 2
    rw [htel']; ring
  simp_rw [hsum]
  have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt ((N + 9 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 9))
  simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hsqrt)

private lemma antitoneOn_sq_mul_exp_neg {c a : ℝ} (hc : 0 < c) (ha : 2 ≤ c * a) :
    AntitoneOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-c * t)) (Set.Ici a) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici a) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
  have ht_ge : a ≤ t := le_of_lt (by simpa using ht)
  have ht_pos : 0 < t := by nlinarith
  have hderiv : HasDerivAt (fun s : ℝ ↦ s ^ 2 * Real.exp (-c * s))
      (t * (2 - c * t) * Real.exp (-c * t)) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using (hasDerivAt_pow 2 t)
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-c * s)) (-c * Real.exp (-c * t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -c * s) (-c) t := by
        simpa using (hasDerivAt_id t).const_mul (-c)
      simpa [mul_comm] using h1.exp
    refine (hp.mul he).congr_deriv ?_; ring
  rw [hderiv.deriv]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos ht_pos.le (by nlinarith)) (Real.exp_pos _).le

private lemma exp_neg_split_le (k : ℕ) (r : ℝ) (d : ℕ) (c : ℝ) (hr : 0 ≤ r) (hc_pos : 0 < c)
    (hc : c ≤ (2.7182818283 : ℝ) ^ k * ∑ j ∈ Finset.range d, r ^ j / (Nat.factorial j : ℝ)) :
    Real.exp (-((k : ℝ) + r)) ≤ c⁻¹ := by
  have hk_le : (2.7182818283 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    rw [show (k : ℝ) = (k : ℝ) * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range d, r ^ j / (Nat.factorial j : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hmul : c ≤ Real.exp ((k : ℝ) + r) := by
    rw [Real.exp_add]
    exact hc.trans (mul_le_mul hk_le (Real.sum_le_exp_of_nonneg hr d) hsum_nn (Real.exp_pos _).le)
  rw [Real.exp_neg]; exact inv_anti₀ hc_pos hmul

private lemma div_sqrt_le_of_sq {a q : ℝ} {m : ℕ} (hq : 0 ≤ q) (hm : 0 < m)
    (h : a ^ 2 ≤ (m : ℝ) * q ^ 2) : a / Real.sqrt (m : ℝ) ≤ q := by
  have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  rw [div_le_iff₀ hsm]
  calc a ≤ Real.sqrt ((m : ℝ) * q ^ 2) := Real.le_sqrt_of_sq_le h
    _ = q * Real.sqrt (m : ℝ) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hq, mul_comm]

private lemma mid_term_le {n : ℕ} (m k d : ℕ) (s r c q : ℝ) (hm : 2 ≤ m)
    (hmu : (15.5 : ℝ) ≤ mu n) (htot : (m.totient : ℝ) ^ 2 ≤ (m : ℝ) * s ^ 2) (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hc_pos : 0 < c)
    (harg : -((1 / 2 : ℝ) - 1 / (m : ℝ)) * 15.5 ≤ -((k : ℝ) + r))
    (hc : c ≤ (2.7182818283 : ℝ) ^ k * ∑ j ∈ Finset.range d, r ^ j / (Nat.factorial j : ℝ))
    (hq : s * c⁻¹ ≤ q) :
    ((m.totient : ℝ) / Real.sqrt (m : ℝ)) * Real.exp (-(1 / 2 - 1 / (m : ℝ)) * mu n) ≤ q := by
  have hsq : (m.totient : ℝ) / Real.sqrt (m : ℝ) ≤ s := div_sqrt_le_of_sq hs (by omega) htot
  have hcm : (0 : ℝ) ≤ 1 / 2 - 1 / (m : ℝ) := by
    have : 1 / (m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
    linarith
  have he1 : Real.exp (-(1 / 2 - 1 / (m : ℝ)) * mu n) ≤ Real.exp (-((k : ℝ) + r)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact (mul_le_mul hsq (he1.trans (exp_neg_split_le k r d c hr hc_pos hc))
    (Real.exp_pos _).le hs).trans hq

private lemma exp_mu_bound_at_thirtySeven {n : ℕ} (hn : 37 ≤ n) :
    (1 + 1 / mu n) * Real.exp (-(3 / 2 : ℝ) * mu n) + 1 / Real.sqrt 2 +
      (∑ m ∈ (Finset.Icc 3 9 : Finset ℕ),
        ((m.totient : ℝ) / Real.sqrt (m : ℝ)) * Real.exp (-(1 / 2 - 1 / (m : ℝ)) * mu n)) +
      (2 / 9 : ℝ) * (mu n ^ 2 * Real.exp (-(2 / 5 : ℝ) * mu n) +
        mu n ^ 2 * Real.exp (-(3 / 5 : ℝ) * mu n)) ≤ 0.98 := by
  have hmu : (15.5 : ℝ) ≤ mu n := by
    rw [mu_def]
    have h887 : (887 : ℝ) ≤ ((24 * n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 887 ≤ 24 * n - 1)
    have hsq : (93 / 3.14 : ℝ) ≤ Real.sqrt 887 := Real.le_sqrt_of_sq_le (by norm_num)
    have hpi : (3.14 : ℝ) ≤ Real.pi := Real.pi_gt_d2.le
    calc (15.5 : ℝ) = (3.14 / 6) * (93 / 3.14) := by ring
      _ ≤ (Real.pi / 6) * Real.sqrt 887 := by gcongr
      _ ≤ (Real.pi / 6) * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) := by gcongr
  have hk1 : (1 + 1 / mu n) * Real.exp (-(3 / 2 : ℝ) * mu n) ≤ 10⁻¹ ^ 6 := by
    have h1 : 1 + 1 / mu n ≤ 1 + 1 / (15.5 : ℝ) := by gcongr
    have h2 : Real.exp (-(3 / 2 : ℝ) * mu n) ≤ Real.exp (-((23 : ℕ) + (0 : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    have h3 := exp_neg_split_le 23 0 1 2000000 le_rfl (by norm_num) (by norm_num)
    exact (mul_le_mul h1 (h2.trans h3) (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  have h2_bd : 1 / Real.sqrt 2 ≤ 0.7072 := by
    simpa using div_sqrt_le_of_sq (a := 1) (q := 0.7072) (m := 2) (by norm_num) (by omega)
      (by norm_num)
  have hk3 := mid_term_le 3 2 5 1.155 (7 / 12) 13.23 (1.155 * 0.0756) (by omega) hmu
    (by rw [show Nat.totient 3 = 2 by decide]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hk4 := mid_term_le 4 3 5 1 (7 / 8) 48 0.0209 (by omega) hmu
    (by rw [show Nat.totient 4 = 2 by decide]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hk5 := mid_term_le 5 4 4 1.789 (13 / 20) 100 (1.789 * 0.01) (by omega) hmu
    (by rw [show Nat.totient 5 = 4 by decide]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hk6 := mid_term_le 6 5 1 0.817 0 148 (0.817 * 0.0068) (by omega) hmu
    (by rw [show Nat.totient 6 = 2 by decide]; norm_num) (by norm_num) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hk7 := mid_term_le 7 5 4 2.268 (1 / 2) 240 (2.268 * 0.0042) (by omega) hmu
    (by rw [show Nat.totient 7 = 6 by decide]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hk8 := mid_term_le 8 5 4 1.415 (4 / 5) 320 (1.415 * 0.0033) (by omega) hmu
    (by rw [show Nat.totient 8 = 4 by decide]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hk9 := mid_term_le 9 6 1 2 0 403 (2 * 0.0025) (by omega) hmu
    (by rw [show Nat.totient 9 = 6 by decide]; norm_num) (by norm_num) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmid : (∑ m ∈ (Finset.Icc 3 9 : Finset ℕ),
      ((m.totient : ℝ) / Real.sqrt (m : ℝ)) * Real.exp (-(1 / 2 - 1 / (m : ℝ)) * mu n)) ≤
      1.155 * 0.0756 + 0.0209 + 1.789 * 0.01 + 0.817 * 0.0068 +
        2.268 * 0.0042 + 1.415 * 0.0033 + 2 * 0.0025 := by
    rw [show (Finset.Icc 3 9 : Finset ℕ) = {3, 4, 5, 6, 7, 8, 9} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_singleton, Nat.cast_ofNat]
    linarith
  have htail1 : mu n ^ 2 * Real.exp (-(2 / 5 : ℝ) * mu n) ≤ 15.5 ^ 2 * (492 : ℝ)⁻¹ :=
    (antitoneOn_sq_mul_exp_neg (c := (2 / 5 : ℝ)) (a := 15.5) (by norm_num) (by norm_num)
      Set.self_mem_Ici hmu hmu).trans (mul_le_mul_of_nonneg_left (by
        rw [show -(2 / 5 : ℝ) * 15.5 = -((6 : ℕ) + (1 / 5 : ℝ)) by norm_num]
        exact exp_neg_split_le 6 (1 / 5) 4 492 (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])) (by norm_num))
  have htail2 : mu n ^ 2 * Real.exp (-(3 / 5 : ℝ) * mu n) ≤ 15.5 ^ 2 * (10000 : ℝ)⁻¹ :=
    (antitoneOn_sq_mul_exp_neg (c := (3 / 5 : ℝ)) (a := 15.5) (by norm_num) (by norm_num)
      Set.self_mem_Ici hmu hmu).trans (mul_le_mul_of_nonneg_left (by
        rw [show -(3 / 5 : ℝ) * 15.5 = -((9 : ℕ) + (3 / 10 : ℝ)) by norm_num]
        exact exp_neg_split_le 9 (3 / 10) 3 10000 (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])) (by norm_num))
  linarith

private lemma abs_leading_sub_rademacherLead_le_of_thirtySeven_le {n : ℕ} (hn : 37 ≤ n) :
    |(Fintype.card (Nat.Partition n) : ℝ) * (4 * Real.sqrt 3 * (n : ℝ)) /
        Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) - rademacherLead n| ≤
      Real.exp (-(Real.pi / 2) * Real.sqrt (2 * (n : ℝ) / 3)) := by
  have hn1 : 1 ≤ n := by omega
  have hD_pos : (0 : ℝ) < ((24 * n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmu_pos : 0 < mu n := by rw [mu_def]; positivity [Real.pi_pos]
  set c : ℝ := Real.pi * Real.sqrt (2 * (n : ℝ) / 3)
  set P : ℝ := ((24 * n : ℝ) / ((24 * n - 1 : ℕ) : ℝ)) * Real.exp (mu n - c)
  have hP_pos : 0 < P := by positivity
  have hP_le : P ≤ 1 := prefactor_le_one hn1
  let g : ℕ → ℝ := fun m ↦
    (rademacherKloosterman m n / Real.sqrt (m : ℝ)) * Real.exp (-mu n) *
      maassPhi (mu n / (m : ℝ))
  have hhas_rad := (rademacher_hasSum_partition hn1).mul_left
    ((4 * Real.sqrt 3 * (n : ℝ)) / Real.exp c)
  have hhas_Pg : HasSum (fun m : ℕ+ ↦ P * g m.1)
      ((Fintype.card (Nat.Partition n) : ℝ) * (4 * Real.sqrt 3 * (n : ℝ)) / Real.exp c) := by
    rw [show (4 * Real.sqrt 3 * (n : ℝ)) / Real.exp c * (Fintype.card (Nat.Partition n) : ℝ) =
        (Fintype.card (Nat.Partition n) : ℝ) * (4 * Real.sqrt 3 * (n : ℝ)) / Real.exp c by ring]
      at hhas_rad
    refine hhas_rad.congr_fun fun m ↦ ?_
    have hm_pos : (0 : ℝ) < (m.1 : ℝ) := Nat.cast_pos.mpr m.2
    have hsm_pos : 0 < Real.sqrt (m.1 : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hexp_eq : (Real.exp c)⁻¹ = Real.exp (mu n - c) * Real.exp (-mu n) := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    have hphi : 2 * (Real.cosh (Real.pi / (6 * (m.1 : ℝ)) * Real.sqrt ((24 * n - 1 : ℕ) : ℝ)) -
        6 * (m.1 : ℝ) / (Real.pi * Real.sqrt ((24 * n - 1 : ℕ) : ℝ)) *
          Real.sinh (Real.pi / (6 * (m.1 : ℝ)) * Real.sqrt ((24 * n - 1 : ℕ) : ℝ))) =
        maassPhi (mu n / (m.1 : ℝ)) := by
      rw [maassPhi_def, mu_def]
      have harg : Real.pi / (6 * (m.1 : ℝ)) * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) =
          Real.pi / 6 * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) / (m.1 : ℝ) := by ring
      rw [harg]; congr 1; congr 1
      have harg0 : Real.pi * Real.sqrt ((24 * n - 1 : ℕ) : ℝ) ≠ 0 :=
        mul_ne_zero Real.pi_ne_zero (Real.sqrt_pos.mpr hD_pos).ne'
      field_simp [hm_pos.ne', harg0]
    have hc0 : Real.exp c ≠ 0 := (Real.exp_pos c).ne'
    symm
    calc (4 * Real.sqrt 3 * (n : ℝ)) / Real.exp c *
          ((4 * Real.sqrt 3 / ((24 * n - 1 : ℕ) : ℝ)) *
            (rademacherKloosterman m.1 n / Real.sqrt (m.1 : ℝ)) *
            (Real.cosh (Real.pi / (6 * (m.1 : ℝ)) * Real.sqrt ((24 * n - 1 : ℕ) : ℝ)) -
              6 * (m.1 : ℝ) / (Real.pi * Real.sqrt ((24 * n - 1 : ℕ) : ℝ)) *
                Real.sinh (Real.pi / (6 * (m.1 : ℝ)) * Real.sqrt ((24 * n - 1 : ℕ) : ℝ))))
        = (24 * (n : ℝ) / ((24 * n - 1 : ℕ) : ℝ)) * (Real.exp c)⁻¹ *
            (rademacherKloosterman m.1 n / Real.sqrt (m.1 : ℝ)) *
            maassPhi (mu n / (m.1 : ℝ)) := by
          rw [← hphi]; field_simp [hD_pos.ne', hc0, hsm_pos.ne']; rw [hs3_sq]; ring
      _ = P * g m.1 := by rw [hexp_eq]; dsimp only [P, g]; ring
  have hhas_g : HasSum (fun m : ℕ+ ↦ g m.1)
      (((Fintype.card (Nat.Partition n) : ℝ) * (4 * Real.sqrt 3 * (n : ℝ)) / Real.exp c) / P) := by
    have h1 := hhas_Pg.mul_left P⁻¹
    rw [inv_mul_eq_div] at h1
    exact h1.congr_fun fun m ↦ by rw [inv_mul_cancel_left₀ hP_pos.ne']
  let e : ℕ ≃ ℕ+ :=
    { toFun := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩, invFun := fun m ↦ m.1 - 1,
      left_inv := fun _ ↦ rfl, right_inv := fun m ↦ Subtype.ext (Nat.sub_add_cancel m.2) }
  have hhas_nat : HasSum (fun k : ℕ ↦ g (k + 1))
      (((Fintype.card (Nat.Partition n) : ℝ) * (4 * Real.sqrt 3 * (n : ℝ)) / Real.exp c) / P) :=
    (e.hasSum_iff).mpr hhas_g
  have hsplit := hhas_nat.summable.sum_add_tsum_nat_add 9
  rw [hhas_nat.tsum_eq] at hsplit
  have hg1 : g 1 = (1 - 1 / mu n) + (1 + 1 / mu n) * Real.exp (-2 * mu n) := by
    simp only [g, Nat.cast_one, Real.sqrt_one, div_one, rademacherKloosterman_one hn1, one_mul,
      exp_neg_mul_maassPhi_eq hmu_pos.ne']
  have hsum9 :
      (∑ k ∈ Finset.range 9, g (k + 1)) = g 1 + ∑ m ∈ (Finset.Icc 2 9 : Finset ℕ), g m := by
    rw [show (Finset.Icc 2 9 : Finset ℕ) = {2, 3, 4, 5, 6, 7, 8, 9} by decide]
    norm_num [Finset.sum_range_succ, Finset.sum_insert, Finset.sum_singleton]; ring
  have hdiff_eq :
      (Fintype.card (Nat.Partition n) : ℝ) * (4 * Real.sqrt 3 * (n : ℝ)) / Real.exp c -
          rademacherLead n =
        P * ((1 + 1 / mu n) * Real.exp (-2 * mu n) + (∑ m ∈ (Finset.Icc 2 9 : Finset ℕ), g m) +
          ∑' k : ℕ, g (k + 10)) := by
    have hlead : rademacherLead n = P * (1 - 1 / mu n) := by rw [rademacherLead_def]
    rw [hlead]
    have hdiv_eq :
        ((Fintype.card (Nat.Partition n) : ℝ) * (4 * Real.sqrt 3 * (n : ℝ)) / Real.exp c) =
          P * (((Fintype.card (Nat.Partition n) : ℝ) * (4 * Real.sqrt 3 * (n : ℝ)) /
            Real.exp c) / P) := (mul_div_cancel₀ _ hP_pos.ne').symm
    conv_lhs => rw [hdiv_eq, ← hsplit, hsum9, hg1]
    rw [show (∑' k : ℕ, g (k + 9 + 1)) = ∑' k : ℕ, g (k + 10) from
      tsum_congr fun k ↦ by rw [Nat.add_assoc]]
    ring
  have hg_mid : ∀ {m : ℕ}, 2 ≤ m →
      |g m| ≤ ((m.totient : ℝ) / Real.sqrt (m : ℝ)) * Real.exp (-(1 / 2 - 1 / (m : ℝ)) * mu n) *
        Real.exp (-mu n / 2) := fun {m} hm ↦ by
    have hm1 : 1 ≤ m := by omega
    have hmu_div : 0 < mu n / (m : ℝ) := div_pos hmu_pos (Nat.cast_pos.mpr hm1)
    have hphi_nn := maassPhi_nonneg hmu_div
    have hphi_le := maassPhi_le_exp hmu_div
    have hk_le := abs_rademacherKloosterman_le_totient (k := m) hm1 hn1
    dsimp only [g]
    rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (Real.exp_pos _), abs_of_nonneg hphi_nn]
    have hexp_split : Real.exp (-mu n) * Real.exp (mu n / (m : ℝ)) =
        Real.exp (-(1 / 2 - 1 / (m : ℝ)) * mu n) * Real.exp (-mu n / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc |rademacherKloosterman m n| / Real.sqrt (m : ℝ) * Real.exp (-mu n) *
          maassPhi (mu n / (m : ℝ))
        ≤ (m.totient : ℝ) / Real.sqrt (m : ℝ) * Real.exp (-mu n) * Real.exp (mu n / (m : ℝ)) := by
          gcongr
      _ = ((m.totient : ℝ) / Real.sqrt (m : ℝ)) *
            (Real.exp (-mu n) * Real.exp (mu n / (m : ℝ))) := by ring
      _ = ((m.totient : ℝ) / Real.sqrt (m : ℝ)) * Real.exp (-(1 / 2 - 1 / (m : ℝ)) * mu n) *
            Real.exp (-mu n / 2) := by rw [hexp_split]; ring
  have hg2 : |g 2| ≤ (1 / Real.sqrt 2) * Real.exp (-mu n / 2) := by
    have h2 := hg_mid (m := 2) (by omega)
    have htot2 : Nat.totient 2 = 1 := by decide
    have hexp2 : -(1 / 2 - 1 / ((2 : ℕ) : ℝ)) * mu n = 0 := by norm_num
    simpa [htot2, hexp2] using h2
  have hmid_le : |∑ m ∈ (Finset.Icc 2 9 : Finset ℕ), g m| ≤
      (1 / Real.sqrt 2 + ∑ m ∈ (Finset.Icc 3 9 : Finset ℕ),
        ((m.totient : ℝ) / Real.sqrt (m : ℝ)) * Real.exp (-(1 / 2 - 1 / (m : ℝ)) * mu n)) *
        Real.exp (-mu n / 2) := by
    rw [show (Finset.Icc 2 9 : Finset ℕ) = insert 2 (Finset.Icc 3 9) by decide,
      Finset.sum_insert (by decide : (2 : ℕ) ∉ (Finset.Icc 3 9 : Finset ℕ))]
    calc |g 2 + ∑ m ∈ (Finset.Icc 3 9 : Finset ℕ), g m|
        ≤ |g 2| + |∑ m ∈ (Finset.Icc 3 9 : Finset ℕ), g m| := abs_add_le _ _
      _ ≤ |g 2| + ∑ m ∈ (Finset.Icc 3 9 : Finset ℕ), |g m| :=
          add_le_add le_rfl (Finset.abs_sum_le_sum_abs g (Finset.Icc 3 9 : Finset ℕ))
      _ ≤ (1 / Real.sqrt 2) * Real.exp (-mu n / 2) +
            ∑ m ∈ (Finset.Icc 3 9 : Finset ℕ),
              ((m.totient : ℝ) / Real.sqrt (m : ℝ)) * Real.exp (-(1 / 2 - 1 / (m : ℝ)) * mu n) *
                Real.exp (-mu n / 2) :=
          add_le_add hg2
            (Finset.sum_le_sum fun m hm ↦ hg_mid (by have := (Finset.mem_Icc.mp hm).1; omega))
      _ = _ := by rw [← Finset.sum_mul]; ring
  let Ctail : ℝ := (2 / 3 : ℝ) * mu n ^ 2 * Real.exp (-mu n) * Real.cosh (mu n / 10)
  have hCtail_nn : 0 ≤ Ctail := by positivity
  have hg_tail_pt : ∀ k : ℕ, |g (k + 10)| ≤
      Ctail * (2 * (1 / Real.sqrt ((k + 9 : ℕ) : ℝ) - 1 / Real.sqrt ((k + 10 : ℕ) : ℝ))) := by
    intro k
    have hm_pos : (0 : ℝ) < ((k + 10 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsm_pos : 0 < Real.sqrt ((k + 10 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hmu_div : 0 < mu n / ((k + 10 : ℕ) : ℝ) := div_pos hmu_pos hm_pos
    have hphi_nn := maassPhi_nonneg hmu_div
    have hphi_le := maassPhi_le hmu_div
    have hcosh_le : Real.cosh (mu n / ((k + 10 : ℕ) : ℝ)) ≤ Real.cosh (mu n / 10) := by
      rw [Real.cosh_le_cosh, abs_of_pos hmu_div, abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_left hmu_pos.le (by norm_num)
        (by exact_mod_cast (by omega : 10 ≤ k + 10))
    have hk_le := abs_rademacherKloosterman_le (k := k + 10) (by omega) hn1
    have hsqrt_div : ((k + 10 : ℕ) : ℝ) / Real.sqrt ((k + 10 : ℕ) : ℝ) *
        (1 / ((k + 10 : ℕ) : ℝ) ^ 2) = 1 / (((k + 10 : ℕ) : ℝ) * Real.sqrt ((k + 10 : ℕ) : ℝ)) := by
      field_simp [hm_pos.ne', hsm_pos.ne']
    have htel : 1 / (((k + 10 : ℕ) : ℝ) * Real.sqrt ((k + 10 : ℕ) : ℝ)) ≤
        2 * (1 / Real.sqrt ((k + 9 : ℕ) : ℝ) - 1 / Real.sqrt ((k + 10 : ℕ) : ℝ)) := by
      simpa [show k + 10 - 1 = k + 9 by omega] using
        inv_mul_sqrt_le_telescoping (m := k + 10) (by omega)
    dsimp only [g]
    rw [abs_mul, abs_mul, abs_div, abs_of_nonneg hsm_pos.le,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg hphi_nn]
    have hterm1 : |rademacherKloosterman (k + 10) n| / Real.sqrt ((k + 10 : ℕ) : ℝ) ≤
        ((k + 10 : ℕ) : ℝ) / Real.sqrt ((k + 10 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hk_le hsm_pos.le
    have hterm2 : maassPhi (mu n / ((k + 10 : ℕ) : ℝ)) ≤
        (2 / 3) * (mu n / ((k + 10 : ℕ) : ℝ)) ^ 2 * Real.cosh (mu n / 10) :=
      hphi_le.trans (mul_le_mul_of_nonneg_left hcosh_le (by positivity))
    calc |rademacherKloosterman (k + 10) n| / Real.sqrt ((k + 10 : ℕ) : ℝ) *
          Real.exp (-mu n) * maassPhi (mu n / ((k + 10 : ℕ) : ℝ))
        ≤ ((k + 10 : ℕ) : ℝ) / Real.sqrt ((k + 10 : ℕ) : ℝ) * Real.exp (-mu n) *
            ((2 / 3) * (mu n / ((k + 10 : ℕ) : ℝ)) ^ 2 * Real.cosh (mu n / 10)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hterm1 (Real.exp_pos _).le) hterm2 hphi_nn
            (by positivity)
      _ = Ctail * (((k + 10 : ℕ) : ℝ) / Real.sqrt ((k + 10 : ℕ) : ℝ) *
            (1 / ((k + 10 : ℕ) : ℝ) ^ 2)) := by dsimp only [Ctail]; ring
      _ ≤ Ctail * (2 * (1 / Real.sqrt ((k + 9 : ℕ) : ℝ) - 1 / Real.sqrt ((k + 10 : ℕ) : ℝ))) := by
          rw [hsqrt_div]; exact mul_le_mul_of_nonneg_left htel hCtail_nn
  have htel_sum := hasSum_telescoping_tail.mul_left Ctail
  have htail_abs_sum : Summable (fun k : ℕ ↦ |g (k + 10)|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hg_tail_pt htel_sum.summable
  have htail_norm_sum : Summable (fun k : ℕ ↦ ‖g (k + 10)‖) := by
    simpa only [Real.norm_eq_abs] using htail_abs_sum
  have htail_le : |∑' k : ℕ, g (k + 10)| ≤
      (2 / 9 : ℝ) * (mu n ^ 2 * Real.exp (-(2 / 5 : ℝ) * mu n) +
        mu n ^ 2 * Real.exp (-(3 / 5 : ℝ) * mu n)) * Real.exp (-mu n / 2) := by
    have hnorm : |∑' k : ℕ, g (k + 10)| ≤ ∑' k : ℕ, |g (k + 10)| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm htail_norm_sum
    have hts : |∑' k : ℕ, g (k + 10)| ≤ Ctail * (2 / 3) :=
      hnorm.trans
        ((htail_abs_sum.tsum_le_tsum hg_tail_pt htel_sum.summable).trans_eq htel_sum.tsum_eq)
    refine hts.trans_eq ?_
    dsimp only [Ctail]; rw [Real.cosh_eq]
    have he1 : Real.exp (-mu n) * Real.exp (mu n / 10) =
        Real.exp (-(2 / 5 : ℝ) * mu n) * Real.exp (-mu n / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-mu n) * Real.exp (-(mu n / 10)) =
        Real.exp (-(3 / 5 : ℝ) * mu n) * Real.exp (-mu n / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination (2 / 9 * mu n ^ 2) * he1 + (2 / 9 * mu n ^ 2) * he2
  have hk1_split : |(1 + 1 / mu n) * Real.exp (-2 * mu n)| =
      (1 + 1 / mu n) * Real.exp (-(3 / 2 : ℝ) * mu n) * Real.exp (-mu n / 2) := by
    rw [abs_of_pos (by positivity),
      show Real.exp (-2 * mu n) = Real.exp (-(3 / 2 : ℝ) * mu n) * Real.exp (-mu n / 2) by
        rw [← Real.exp_add]; congr 1; ring]; ring
  have hT_le : |((1 + 1 / mu n) * Real.exp (-2 * mu n) + (∑ m ∈ (Finset.Icc 2 9 : Finset ℕ), g m) +
      ∑' k : ℕ, g (k + 10))| ≤ 0.98 * Real.exp (-mu n / 2) := by
    calc _ ≤ |(1 + 1 / mu n) * Real.exp (-2 * mu n) + ∑ m ∈ (Finset.Icc 2 9 : Finset ℕ), g m| +
            |∑' k : ℕ, g (k + 10)| := abs_add_le _ _
      _ ≤ (|(1 + 1 / mu n) * Real.exp (-2 * mu n)| + |∑ m ∈ (Finset.Icc 2 9 : Finset ℕ), g m|) +
            |∑' k : ℕ, g (k + 10)| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ ((1 + 1 / mu n) * Real.exp (-(3 / 2 : ℝ) * mu n) + 1 / Real.sqrt 2 +
            (∑ m ∈ (Finset.Icc 3 9 : Finset ℕ),
              ((m.totient : ℝ) / Real.sqrt (m : ℝ)) * Real.exp (-(1 / 2 - 1 / (m : ℝ)) * mu n)) +
            (2 / 9 : ℝ) * (mu n ^ 2 * Real.exp (-(2 / 5 : ℝ) * mu n) +
              mu n ^ 2 * Real.exp (-(3 / 5 : ℝ) * mu n))) * Real.exp (-mu n / 2) := by
          rw [hk1_split]; nlinarith [hmid_le, htail_le]
      _ ≤ 0.98 * Real.exp (-mu n / 2) :=
          mul_le_mul_of_nonneg_right (exp_mu_bound_at_thirtySeven hn) (Real.exp_pos _).le
  have hfinal_exp : 0.98 * Real.exp (-mu n / 2) ≤
      Real.exp (-(Real.pi / 2) * Real.sqrt (2 * (n : ℝ) / 3)) := by
    have hdiff_exp : Real.exp (c / 2 - mu n / 2) ≤ 1 / (1 - (0.005 : ℝ)) := by
      rw [show c / 2 - mu n / 2 = -(mu n - c) / 2 by ring, mu_sub_pi_sqrt_eq hn1]
      rw [show -(-(Real.pi / 6) / (Real.sqrt ((24 * n - 1 : ℕ) : ℝ) +
          Real.sqrt ((24 * n : ℕ) : ℝ))) / 2 =
          (Real.pi / 12) / (Real.sqrt ((24 * n - 1 : ℕ) : ℝ) +
            Real.sqrt ((24 * n : ℕ) : ℝ)) by ring]
      have h841 : (29 : ℝ) = Real.sqrt 841 := by
        rw [show (841 : ℝ) = 29 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h887 : (29 : ℝ) ≤ Real.sqrt ((24 * n - 1 : ℕ) : ℝ) :=
        h841 ▸ Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 841 ≤ 24 * n - 1))
      have h888 : (29 : ℝ) ≤ Real.sqrt ((24 * n : ℕ) : ℝ) :=
        h841 ▸ Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 841 ≤ 24 * n))
      have harg_le : (Real.pi / 12) /
          (Real.sqrt ((24 * n - 1 : ℕ) : ℝ) + Real.sqrt ((24 * n : ℕ) : ℝ)) ≤ 0.005 := by
        calc (Real.pi / 12) /
              (Real.sqrt ((24 * n - 1 : ℕ) : ℝ) + Real.sqrt ((24 * n : ℕ) : ℝ))
            ≤ (3.1416 / 12) / (29 + 29) :=
              div_le_div₀ (by positivity [Real.pi_pos]) (by linarith [Real.pi_lt_d4])
                (by norm_num) (by linarith)
          _ ≤ 0.005 := by norm_num
      exact (Real.exp_le_exp.mpr harg_le).trans
        (Real.exp_bound_div_one_sub_of_interval (by positivity [Real.pi_pos]) (by norm_num))
    have hmul : 0.98 * Real.exp (c / 2 - mu n / 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hdiff_exp (by norm_num)).trans (by norm_num)
    have hec : Real.exp (-mu n / 2) = Real.exp (c / 2 - mu n / 2) * Real.exp (-c / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hec, show -(Real.pi / 2) * Real.sqrt (2 * (n : ℝ) / 3) = -c / 2 by dsimp only [c]; ring,
      ← mul_assoc]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hmul
  rw [hdiff_eq, abs_mul, abs_of_pos hP_pos]
  exact (mul_le_mul hP_le hT_le (abs_nonneg _) zero_le_one).trans
    ((one_mul _).le.trans hfinal_exp)

/-! ### 4. Master Uniform Error Bound (`n ≥ 1`) -/

/-- **Uniform Rademacher error bound**: for every positive integer $n \ge 1$,
$$
  \left|\frac{4\sqrt{3}\,n\,p(n)}{\exp(\pi\sqrt{2n/3})} -
    \frac{24n}{24n-1}\exp\bigl(\mu(n) - \pi\sqrt{2n/3}\bigr)\left(1 - \frac{1}{\mu(n)}\right)\right|
  \le \exp\left(-\frac{\pi}{2}\sqrt{\frac{2n}{3}}\right).
$$ -/
theorem abs_leading_sub_rademacherLead_le {n : ℕ} (hn : 1 ≤ n) :
    |(Fintype.card (Nat.Partition n) : ℝ) * (4 * Real.sqrt 3 * (n : ℝ)) /
        Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) - rademacherLead n| ≤
      Real.exp (-(Real.pi / 2) * Real.sqrt (2 * (n : ℝ) / 3)) := by
  rcases le_or_gt n 36 with hn36 | hn37
  · exact abs_leading_sub_rademacherLead_le_of_le_thirtySix hn hn36 rfl rfl
  · exact abs_leading_sub_rademacherLead_le_of_thirtySeven_le hn37

end Papers.arxiv_2402_07115
