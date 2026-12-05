module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaaki Furusawa, Tomo Narahara, "On a
   certain identity for the cotangent zeta finite Dirichlet series and its application to the
   Berndt--Arakawa formula", arXiv:2412.05627, https://arxiv.org/abs/2412.05627. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05627.Defs

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Character Orthogonality and Bernoulli Polynomial Asymptotics

This module establishes the finite character sum modulo `c` and Lemma `\ref{lemma1}` of Furusawa
and Narahara giving the `O(1/n)` asymptotic expansion of the truncated exponential sum
`A_{n,q}(x) = ∑_{0 < |u| ≤ n} e(u x) u^{-q}` in terms of the Bernoulli polynomial `B_q({x})`.

## Main declarations

* `Papers.arxiv_2412_05627.sum_eChar_zmod`: orthogonality of additive characters modulo `c > 0`.
* `Papers.arxiv_2412_05627.bernoulliExpSum_eq_zero_of_one_of_int`: `A_{n,1}(x) = 0` for `x ∈ ℤ`.
* `Papers.arxiv_2412_05627.norm_bernoulliExpSum_sub_le_of_two_le`: explicit `2 / n` bound
  for `A_{n,q}(x)` when `q ≥ 2`.
* `Papers.arxiv_2412_05627.norm_bernoulliExpSum_one_sub_le`: explicit `O(1/n)` error bound for
  `A_{n,1}(x)` when `x ∉ ℤ`, proved via Abel summation and the Fourier cosine series of `B_2`.
* `Papers.arxiv_2412_05627.bernoulliExpSum_isBigO`: `O(1/n)` asymptotic form of Lemma
  `\ref{lemma1}`.

## Source correspondence

* Lemma `\ref{lemma1}`, Equation `\eqref{e:1-2}` (Subsection 2.1):
  `bernoulliExpSum_eq_zero_of_one_of_int`, `norm_bernoulliExpSum_sub_le_of_two_le`,
  `norm_bernoulliExpSum_one_sub_le`, `bernoulliExpSum_isBigO`.
* Equation `\eqref{character}` (Subsection 2.2.1): `sum_eChar_zmod`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Real Topology

open Asymptotics Filter MeasureTheory Set

namespace Papers.arxiv_2412_05627

private lemma eChar_nat_mul (n : ℕ) (x : ℝ) : eChar ((n : ℝ) * x) = eChar x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, eChar_add, ih, pow_succ]

/-- Orthogonality of additive characters modulo `c > 0` (`\eqref{character}`):
`∑_{j=0}^{c-1} e(m j / c)` equals `c` if `c ∣ m` and `0` otherwise. -/
theorem sum_eChar_zmod {c : ℤ} (hc : 0 < c) (m : ℤ) :
    (∑ j ∈ Finset.range c.natAbs, eChar ((m : ℝ) * (j : ℤ) / (c : ℝ))) =
      if c ∣ m then (c : ℂ) else 0 := by
  have hc0 : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne'
  have hc_abs : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg hc.le
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hterm : ∀ j : ℕ, eChar (((c * q : ℤ) : ℝ) * (j : ℤ) / (c : ℝ)) = 1 := by
      intro j
      have harg : ((c * q : ℤ) : ℝ) * (j : ℤ) / (c : ℝ) = ((q * (j : ℤ) : ℤ) : ℝ) := by
        push_cast
        field_simp [hc0]
      rw [harg, eChar_int]
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [← Int.cast_natCast, hc_abs]
  · set ζ : ℂ := eChar ((m : ℝ) / (c : ℝ))
    have hterm : ∀ j : ℕ, eChar ((m : ℝ) * (j : ℤ) / (c : ℝ)) = ζ ^ j := by
      intro j
      have harg : (m : ℝ) * (j : ℤ) / (c : ℝ) = (j : ℝ) * ((m : ℝ) / (c : ℝ)) := by
        push_cast; ring
      rw [harg, eChar_nat_mul]
    have hζ_pow : ζ ^ c.natAbs = 1 := by
      rw [← eChar_nat_mul]
      have harg : (c.natAbs : ℝ) * ((m : ℝ) / (c : ℝ)) = (m : ℝ) := by
        have h1 : (c.natAbs : ℝ) = (c : ℝ) := by rw [← Int.cast_natCast, hc_abs]
        rw [h1]
        field_simp [hc0]
      rw [harg, eChar_int]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      dsimp only [ζ] at h1
      rw [eChar_def, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmc : ((m : ℝ) / (c : ℝ) : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc (2 : ℂ) * Real.pi * Complex.I * ((m : ℝ) / (c : ℝ) : ℂ)
            = (k : ℂ) * (2 * Real.pi * Complex.I) := by
                simpa [Complex.ofReal_div] using hk
          _ = (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) := by ring
      have hmcR : (m : ℝ) / (c : ℝ) = (k : ℝ) := by exact_mod_cast hmc
      rw [div_eq_iff hc0] at hmcR
      have hmk : m = c * k := by exact_mod_cast hmcR.trans (mul_comm _ _)
      exact hdvd ⟨k, hmk⟩
    simp_rw [hterm]
    rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]

/-- Symmetrized representation of `A_{n,q}(x)` as a sum over `1 ≤ u ≤ n`. -/
theorem bernoulliExpSum_eq_sum_range (n q : ℕ) (x : ℝ) :
    bernoulliExpSum n q x =
      ∑ u ∈ Finset.range n,
        (eChar (((u + 1 : ℕ) : ℝ) * x) + (-1 : ℂ) ^ q * eChar (-(((u + 1 : ℕ) : ℝ) * x))) *
          (((u + 1 : ℕ) : ℂ) ^ q)⁻¹ := by
  rw [bernoulliExpSum_def]
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : (Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ)).erase 0 =
        insert ((n + 1 : ℕ) : ℤ) (insert (-((n + 1 : ℕ) : ℤ))
          ((Finset.Icc (-(n : ℤ)) n).erase 0)) := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : ((n + 1 : ℕ) : ℤ) ∉ insert (-((n + 1 : ℕ) : ℤ))
        ((Finset.Icc (-(n : ℤ)) n).erase 0) := by
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc]
      omega
    have hnot2 : (-((n + 1 : ℕ) : ℤ)) ∉ (Finset.Icc (-(n : ℤ)) n).erase 0 := by
      simp only [Finset.mem_erase, Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih, Finset.sum_range_succ]
    have hinv1 : ((-1 : ℂ) ^ q)⁻¹ = (-1 : ℂ) ^ q :=
      inv_eq_of_mul_eq_one_right (by rw [← mul_pow]; norm_num)
    have hneg_pow : (-((n + 1 : ℕ) : ℂ)) ^ q = (-1 : ℂ) ^ q * ((n + 1 : ℕ) : ℂ) ^ q := by
      rw [neg_eq_neg_one_mul, mul_pow]
    simp only [Int.cast_natCast, Int.cast_neg, zpow_natCast, hneg_pow, mul_inv, hinv1]
    have hneg_arg : (-((n + 1 : ℕ) : ℝ)) * x = -(((n + 1 : ℕ) : ℝ) * x) := by ring
    rw [hneg_arg]
    ring

/-- Vanishing of `A_{n,1}(x)` when `x ∈ ℤ`: `A_{n,1}(m) = 0`. -/
theorem bernoulliExpSum_eq_zero_of_one_of_int (n : ℕ) (m : ℤ) :
    bernoulliExpSum n 1 (m : ℝ) = 0 := by
  rw [bernoulliExpSum_eq_sum_range]
  refine Finset.sum_eq_zero fun u _ => ?_
  have h1 : (((u + 1 : ℕ) : ℝ) * (m : ℝ)) = (((u + 1 : ℤ) * m : ℤ) : ℝ) := by push_cast; ring
  have h2 : -(((u + 1 : ℕ) : ℝ) * (m : ℝ)) = ((-((u + 1 : ℤ) * m) : ℤ) : ℝ) := by
    push_cast; ring
  rw [h2, h1, eChar_int, eChar_int]
  ring

private lemma fourier_unitAddCircle_eq_eChar (k : ℤ) (x : ℝ) :
    fourier k ((Int.fract x : ℝ) : UnitAddCircle) = eChar ((k : ℝ) * x) := by
  rw [fourier_coe_apply, Complex.ofReal_one, div_one]
  have hfract : eChar ((k : ℝ) * Int.fract x) = eChar ((k : ℝ) * x) := by
    have : (k : ℝ) * Int.fract x = (k : ℝ) * x - ((k * ⌊x⌋ : ℤ) : ℝ) := by
      rw [Int.fract]; push_cast; ring
    rw [this, eChar_sub, eChar_int, div_one]
  rw [← hfract, eChar_def]
  congr 1
  push_cast
  ring

private lemma hasSum_bernoulliExp_of_two_le {q : ℕ} (hq : 2 ≤ q) (x : ℝ) :
    HasSum
      (fun u : ℕ =>
        (eChar ((u : ℝ) * x) + (-1 : ℂ) ^ q * eChar (-((u : ℝ) * x))) * ((u : ℂ) ^ q)⁻¹)
      (-(2 * Real.pi * Complex.I) ^ q / (q.factorial : ℂ) *
        (bernoulliFun q (Int.fract x) : ℂ)) := by
  have hx : Int.fract x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  convert hasSum_one_div_nat_pow_mul_fourier hq hx using 2 with u
  rw [fourier_unitAddCircle_eq_eChar, fourier_unitAddCircle_eq_eChar]
  simp only [Int.cast_natCast, Int.cast_neg]
  have hneg : -(u : ℝ) * x = -((u : ℝ) * x) := by ring
  rw [hneg]
  ring

private lemma hasSum_tail_inv_nat_mul (n : ℕ) (hn : 1 ≤ n) :
    HasSum (fun k : ℕ => (1 : ℝ) / (((n + 1 + k : ℕ) : ℝ) * ((n + k : ℕ) : ℝ))) (1 / (n : ℝ)) := by
  have htelesc : ∀ k : ℕ,
      (1 : ℝ) / (((n + 1 + k : ℕ) : ℝ) * ((n + k : ℕ) : ℝ)) =
        (1 / ((n + k : ℕ) : ℝ)) - (1 / ((n + 1 + k : ℕ) : ℝ)) := by
    intro k
    have h1 : ((n + k : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((n + 1 + k : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [h1, h2]
    ring
  simp_rw [htelesc]
  have hlim : Tendsto (fun k : ℕ => (1 : ℝ) / ((n + k : ℕ) : ℝ)) atTop (𝓝 0) := by
    have : (fun k : ℕ => (1 : ℝ) / ((n + k : ℕ) : ℝ)) =
        fun k : ℕ => ((k : ℝ) + (n : ℝ))⁻¹ := by
      ext k; push_cast; rw [one_div, add_comm]
    rw [this]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend : Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N,
        (1 / ((n + k : ℕ) : ℝ) - 1 / ((n + 1 + k : ℕ) : ℝ)))
      atTop (𝓝 (1 / (n : ℝ))) := by
    have hsum_eq : ∀ N : ℕ,
        (∑ k ∈ Finset.range N, (1 / ((n + k : ℕ) : ℝ) - 1 / ((n + 1 + k : ℕ) : ℝ))) =
          1 / (n : ℝ) - 1 / ((n + N : ℕ) : ℝ) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have : n + 1 + N = n + (N + 1) := by omega
        rw [this]
        push_cast
        ring
    simp_rw [hsum_eq]
    simpa using tendsto_const_nhds.sub hlim
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun k => by
    have hle : ((n + k : ℕ) : ℝ) ≤ ((n + 1 + k : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + k ≤ n + 1 + k)
    have hpos : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by positivity
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hpos hle)) (1 / (n : ℝ))).mpr htend

/-- Explicit `2 / n` bound for `A_{n,q}(x)` when `q ≥ 2`. -/
theorem norm_bernoulliExpSum_sub_le_of_two_le {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) (x : ℝ) :
    ‖bernoulliExpSum n q x -
        (-(2 * Real.pi * Complex.I) ^ q / (q.factorial : ℂ) *
          (bernoulliFun q (Int.fract x) : ℂ))‖ ≤ 2 / (n : ℝ) := by
  have hs := hasSum_bernoulliExp_of_two_le hq x
  set f : ℕ → ℂ := fun u =>
    (eChar ((u : ℝ) * x) + (-1 : ℂ) ^ q * eChar (-((u : ℝ) * x))) * ((u : ℂ) ^ q)⁻¹
  have hpart : bernoulliExpSum n q x = ∑ u ∈ Finset.range (n + 1), f u := by
    rw [bernoulliExpSum_eq_sum_range, Finset.sum_range_succ']
    have hf0 : f 0 = 0 := by
      simp [f, zero_pow (by omega : q ≠ 0)]
    rw [hf0, add_zero]
  have hdiff : bernoulliExpSum n q x -
      (-(2 * Real.pi * Complex.I) ^ q / (q.factorial : ℂ) *
        (bernoulliFun q (Int.fract x) : ℂ)) = -(∑' k : ℕ, f (n + 1 + k)) := by
    rw [hpart, ← hs.tsum_eq]
    conv_lhs =>
      arg 2
      rw [← hs.summable.sum_add_tsum_nat_add (n + 1)]
    simp_rw [add_comm (n + 1)]
    ring
  rw [hdiff, norm_neg]
  have hdom : ∀ k : ℕ, ‖f (n + 1 + k)‖ ≤
      2 * (1 / (((n + 1 + k : ℕ) : ℝ) * ((n + k : ℕ) : ℝ))) := by
    intro k
    have hnorm_num :
        ‖eChar (((n + 1 + k : ℕ) : ℝ) * x) +
            (-1 : ℂ) ^ q * eChar (-(((n + 1 + k : ℕ) : ℝ) * x))‖ ≤ 2 := by
      calc ‖eChar (((n + 1 + k : ℕ) : ℝ) * x) +
              (-1 : ℂ) ^ q * eChar (-(((n + 1 + k : ℕ) : ℝ) * x))‖
          ≤ ‖eChar (((n + 1 + k : ℕ) : ℝ) * x)‖ +
              ‖(-1 : ℂ) ^ q * eChar (-(((n + 1 + k : ℕ) : ℝ) * x))‖ := norm_add_le _ _
        _ = 1 + 1 := by simp [norm_eChar]
        _ = 2 := by norm_num
    have hden_ge : (((n + 1 + k : ℕ) : ℝ) * ((n + k : ℕ) : ℝ)) ≤
        ((n + 1 + k : ℕ) : ℝ) ^ q := by
      have hle1 : ((n + k : ℕ) : ℝ) ≤ ((n + 1 + k : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n + k ≤ n + 1 + k)
      have hle2 : ((n + 1 + k : ℕ) : ℝ) ^ 2 ≤ ((n + 1 + k : ℕ) : ℝ) ^ q :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n + 1 + k)) hq
      nlinarith [show (0 : ℝ) ≤ ((n + 1 + k : ℕ) : ℝ) by positivity]
    have hpos_prod : (0 : ℝ) < ((n + 1 + k : ℕ) : ℝ) * ((n + k : ℕ) : ℝ) := by positivity
    calc ‖f (n + 1 + k)‖
        = ‖eChar (((n + 1 + k : ℕ) : ℝ) * x) +
            (-1 : ℂ) ^ q * eChar (-(((n + 1 + k : ℕ) : ℝ) * x))‖ *
            (((n + 1 + k : ℕ) : ℝ) ^ q)⁻¹ := by
          dsimp only [f]
          rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      _ ≤ 2 * (((n + 1 + k : ℕ) : ℝ) ^ q)⁻¹ := by gcongr
      _ ≤ 2 * (((n + 1 + k : ℕ) : ℝ) * ((n + k : ℕ) : ℝ))⁻¹ := by gcongr
      _ = 2 * (1 / (((n + 1 + k : ℕ) : ℝ) * ((n + k : ℕ) : ℝ))) := by rw [one_div]
  have hsum_dom : Summable (fun k : ℕ =>
      2 * (1 / (((n + 1 + k : ℕ) : ℝ) * ((n + k : ℕ) : ℝ)))) :=
    (hasSum_tail_inv_nat_mul n hn).summable.mul_left 2
  have hsum_f : Summable (fun k : ℕ => ‖f (n + 1 + k)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom hsum_dom
  calc ‖∑' k : ℕ, f (n + 1 + k)‖
      ≤ ∑' k : ℕ, ‖f (n + 1 + k)‖ := norm_tsum_le_tsum_norm hsum_f
    _ ≤ ∑' k : ℕ, 2 * (1 / (((n + 1 + k : ℕ) : ℝ) * ((n + k : ℕ) : ℝ))) :=
        hsum_f.tsum_le_tsum hdom hsum_dom
    _ = 2 * (1 / (n : ℝ)) := by rw [tsum_mul_left, (hasSum_tail_inv_nat_mul n hn).tsum_eq]
    _ = 2 / (n : ℝ) := by ring

private lemma two_mul_sin_mul_sum_sin (x : ℝ) (r : ℕ) :
    2 * Real.sin (Real.pi * x) *
        (∑ u ∈ Finset.range r, Real.sin (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * x)) =
      Real.cos (Real.pi * x) - Real.cos (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * x) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hprod : 2 * Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * ((r + 1 : ℕ) : ℝ) * x) =
        Real.cos (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * x) -
          Real.cos (Real.pi * ((2 * (r + 1) + 1 : ℕ) : ℝ) * x) := by
      have h1 : Real.pi * ((2 * r + 1 : ℕ) : ℝ) * x =
          2 * Real.pi * ((r + 1 : ℕ) : ℝ) * x - Real.pi * x := by
        push_cast; ring
      have h2 : Real.pi * ((2 * (r + 1) + 1 : ℕ) : ℝ) * x =
          2 * Real.pi * ((r + 1 : ℕ) : ℝ) * x + Real.pi * x := by
        push_cast; ring
      rw [h1, h2, Real.cos_sub, Real.cos_add]
      ring
    linarith

private lemma abs_sum_sin_le {x : ℝ} (hx : Real.sin (Real.pi * x) ≠ 0) (r : ℕ) :
    |∑ u ∈ Finset.range r, Real.sin (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * x)| ≤
      1 / |Real.sin (Real.pi * x)| := by
  rw [le_div_iff₀ (abs_pos.mpr hx)]
  have hid := congrArg abs (two_mul_sin_mul_sum_sin x r)
  simp only [abs_mul, Nat.abs_ofNat] at hid
  have hcos : |Real.cos (Real.pi * x) - Real.cos (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * x)| ≤ 2 := by
    calc |Real.cos (Real.pi * x) - Real.cos (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * x)|
        ≤ |Real.cos (Real.pi * x)| + |Real.cos (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * x)| :=
          abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by norm_num
  linarith

private lemma abs_sum_Ico_sin_div_le {x : ℝ} (hx : Real.sin (Real.pi * x) ≠ 0)
    {n r : ℕ} (hn : 1 ≤ n) (hnr : n ≤ r) :
    |∑ u ∈ Finset.Ico n r,
        Real.sin (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * x) / ((u + 1 : ℕ) : ℝ)| ≤
      2 / (|Real.sin (Real.pi * x)| * (n : ℝ)) := by
  set A : ℕ → ℝ := fun m => ∑ u ∈ Finset.range m, Real.sin (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * x)
  have habel : ∀ m : ℕ, n ≤ m →
      (∑ u ∈ Finset.Ico n m,
          Real.sin (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * x) / ((u + 1 : ℕ) : ℝ)) =
        if m = n then 0 else
          A m / (m : ℝ) - A n / ((n + 1 : ℕ) : ℝ) +
            ∑ u ∈ Finset.Ico n (m - 1),
              A (u + 1) * (1 / ((u + 1 : ℕ) : ℝ) - 1 / ((u + 2 : ℕ) : ℝ)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, ih, ite_eq_right (by omega : m + 1 ≠ n), Nat.add_sub_cancel]
      have hAm : Real.sin (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x) = A (m + 1) - A m := by
        simp [A, Finset.sum_range_succ]
      rw [hAm]
      by_cases hmn : m = n
      · subst m
        rw [ite_eq_left rfl]
        simp only [Finset.Ico_self, Finset.sum_empty, zero_add, add_zero]
        have hm0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hm0]
      · rw [ite_eq_right hmn]
        have hm_gt : n ≤ m - 1 := by omega
        have hIco : Finset.Ico n m = insert (m - 1) (Finset.Ico n (m - 1)) := by
          ext u
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        have hnot : (m - 1) ∉ Finset.Ico n (m - 1) := by simp
        have hm1 : m - 1 + 1 = m := by omega
        have hm2 : m - 1 + 2 = m + 1 := by omega
        rw [hIco, Finset.sum_insert hnot, hm1, hm2]
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hm10 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hm0, hm10]
        ring
  rw [habel r hnr]
  split_ifs with hrn
  · simp only [abs_zero]
    positivity
  · have hM : ∀ m : ℕ, |A m| ≤ 1 / |Real.sin (Real.pi * x)| := abs_sum_sin_le hx
    set M := 1 / |Real.sin (Real.pi * x)|
    have hM0 : 0 ≤ M := by positivity
    have hsum_tri :
        |∑ u ∈ Finset.Ico n (r - 1),
            A (u + 1) * (1 / ((u + 1 : ℕ) : ℝ) - 1 / ((u + 2 : ℕ) : ℝ))| ≤
          M * (1 / ((n + 1 : ℕ) : ℝ) - 1 / (r : ℝ)) := by
      have hterm : ∀ u ∈ Finset.Ico n (r - 1),
          |A (u + 1) * (1 / ((u + 1 : ℕ) : ℝ) - 1 / ((u + 2 : ℕ) : ℝ))| ≤
            M * (1 / ((u + 1 : ℕ) : ℝ) - 1 / ((u + 2 : ℕ) : ℝ)) := by
        intro u _
        have hdiff_nn : 0 ≤ 1 / ((u + 1 : ℕ) : ℝ) - 1 / ((u + 2 : ℕ) : ℝ) := by
          apply sub_nonneg.mpr
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast Nat.le_add_right _ 1
        rw [abs_mul, abs_of_nonneg hdiff_nn]
        exact mul_le_mul_of_nonneg_right (hM (u + 1)) hdiff_nn
      calc |∑ u ∈ Finset.Ico n (r - 1),
              A (u + 1) * (1 / ((u + 1 : ℕ) : ℝ) - 1 / ((u + 2 : ℕ) : ℝ))|
          ≤ ∑ u ∈ Finset.Ico n (r - 1),
            |A (u + 1) * (1 / ((u + 1 : ℕ) : ℝ) - 1 / ((u + 2 : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u ∈ Finset.Ico n (r - 1),
              M * (1 / ((u + 1 : ℕ) : ℝ) - 1 / ((u + 2 : ℕ) : ℝ)) := Finset.sum_le_sum hterm
        _ = M * (1 / ((n + 1 : ℕ) : ℝ) - 1 / (r : ℝ)) := by
          rw [← Finset.mul_sum]
          congr 1
          have hnr1 : n ≤ r - 1 := by omega
          have ht : ∀ m : ℕ, n ≤ m →
              (∑ u ∈ Finset.Ico n m, (1 / ((u + 1 : ℕ) : ℝ) - 1 / ((u + 2 : ℕ) : ℝ))) =
                1 / ((n + 1 : ℕ) : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base => simp
            | succ m hm ih =>
              rw [Finset.sum_Ico_succ_top hm, ih]
              have : m + 1 + 1 = m + 2 := by omega
              rw [this]
              ring
          rw [ht (r - 1) hnr1]
          have : r - 1 + 1 = r := by omega
          rw [this]
    calc |A r / (r : ℝ) - A n / ((n + 1 : ℕ) : ℝ) +
            ∑ u ∈ Finset.Ico n (r - 1),
              A (u + 1) * (1 / ((u + 1 : ℕ) : ℝ) - 1 / ((u + 2 : ℕ) : ℝ))|
        ≤ |A r / (r : ℝ)| + |A n / ((n + 1 : ℕ) : ℝ)| +
            |∑ u ∈ Finset.Ico n (r - 1),
              A (u + 1) * (1 / ((u + 1 : ℕ) : ℝ) - 1 / ((u + 2 : ℕ) : ℝ))| := by
          linarith [abs_add_le (A r / (r : ℝ) - A n / ((n + 1 : ℕ) : ℝ))
            (∑ u ∈ Finset.Ico n (r - 1),
              A (u + 1) * (1 / ((u + 1 : ℕ) : ℝ) - 1 / ((u + 2 : ℕ) : ℝ))),
            abs_sub (A r / (r : ℝ)) (A n / ((n + 1 : ℕ) : ℝ))]
      _ ≤ M / (r : ℝ) + M / ((n + 1 : ℕ) : ℝ) + M * (1 / ((n + 1 : ℕ) : ℝ) - 1 / (r : ℝ)) := by
          rw [abs_div, abs_div, Nat.abs_cast, Nat.abs_cast]
          gcongr
          · exact hM r
          · exact hM n
      _ = 2 * M / ((n + 1 : ℕ) : ℝ) := by ring
      _ ≤ 2 * M / (n : ℝ) := by
          gcongr
          exact_mod_cast Nat.le_succ n
      _ = 2 / (|Real.sin (Real.pi * x)| * (n : ℝ)) := by
          simp only [M]
          ring

private lemma tendstoUniformlyOn_sin_div_Icc {a b : ℝ} (hab : a ≤ b)
    (hs_sub : Icc a b ⊆ Ioo (0 : ℝ) 1)
    {G : ℝ → ℝ}
    (hG : ∀ t ∈ Ioo (0 : ℝ) 1,
      Tendsto
        (fun N : ℕ => ∑ u ∈ Finset.range N,
          Real.sin (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * t) / ((u + 1 : ℕ) : ℝ))
        atTop (𝓝 (G t))) :
    TendstoUniformlyOn
      (fun N t => ∑ u ∈ Finset.range N,
        Real.sin (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * t) / ((u + 1 : ℕ) : ℝ))
      G atTop (Icc a b) := by
  let F : ℕ → ℝ → ℝ := fun N t =>
    ∑ u ∈ Finset.range N, Real.sin (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * t) / ((u + 1 : ℕ) : ℝ)
  have hs_ne : (Icc a b).Nonempty := ⟨a, le_refl a, hab⟩
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hs_ne
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).abs.continuousOn
  have hδ : 0 < |Real.sin (Real.pi * t₀)| := by
    rw [abs_pos]
    intro h0
    rw [Real.sin_eq_zero_iff] at h0
    obtain ⟨k, hk⟩ := h0
    have ht₀_Ioo := hs_sub ht₀
    have hkR : (k : ℝ) = t₀ := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    have hk1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith [ht₀_Ioo.2])
    have hk0 : 0 ≤ k := by exact_mod_cast (show (0 : ℝ) ≤ k by linarith [ht₀_Ioo.1])
    have hkeq : k = 0 := by omega
    linarith [ht₀_Ioo.1, show t₀ = 0 by rw [← hkR, hkeq, Int.cast_zero]]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / (|Real.sin (Real.pi * t₀)| * ε))
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN t ht
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have ht_Ioo := hs_sub ht
  rw [dist_comm, Real.dist_eq, abs_sub_comm]
  have hlim_d : Tendsto (fun M : ℕ => |F M t - F N t|) atTop (𝓝 |G t - F N t|) :=
    ((hG t ht_Ioo).sub tendsto_const_nhds).abs
  have hle_b : |G t - F N t| ≤ 2 / (|Real.sin (Real.pi * t₀)| * (N : ℝ)) := by
    refine le_of_tendsto hlim_d (Filter.eventually_atTop.mpr ⟨N, fun M hNM => ?_⟩)
    have hdiff : F M t - F N t =
        ∑ u ∈ Finset.Ico N M,
          Real.sin (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * t) / ((u + 1 : ℕ) : ℝ) := by
      simp only [F]; rw [← Finset.sum_range_add_sum_Ico _ hNM, add_sub_cancel_left]
    rw [hdiff]
    have hst : Real.sin (Real.pi * t) ≠ 0 := by
      intro h0
      have hle : |Real.sin (Real.pi * t₀)| ≤ |Real.sin (Real.pi * t)| := hmin ht
      rw [h0, abs_zero] at hle
      linarith
    calc |∑ u ∈ Finset.Ico N M,
            Real.sin (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * t) / ((u + 1 : ℕ) : ℝ)|
        ≤ 2 / (|Real.sin (Real.pi * t)| * (N : ℝ)) := abs_sum_Ico_sin_div_le hst hN1 hNM
      _ ≤ 2 / (|Real.sin (Real.pi * t₀)| * (N : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right (hmin ht) (Nat.cast_nonneg N))
  have hnN₀ : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hN
  have hpos : 0 < |Real.sin (Real.pi * t₀)| * ε := by positivity
  rw [div_lt_iff₀ hpos] at hN₀
  have hlt : 2 / (|Real.sin (Real.pi * t₀)| * (N : ℝ)) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  exact lt_of_le_of_lt hle_b hlt

private lemma tendsto_sum_sin_div_on_Ioo {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    Tendsto
      (fun N : ℕ => ∑ u ∈ Finset.range N, Real.sin (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * y) /
        ((u + 1 : ℕ) : ℝ))
      atTop (𝓝 (Real.pi * (1 / 2 - y))) := by
  let F : ℕ → ℝ → ℝ := fun N t =>
    ∑ u ∈ Finset.range N, Real.sin (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * t) / ((u + 1 : ℕ) : ℝ)
  have hconv : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ L : ℝ, Tendsto (fun N : ℕ => F N t) atTop (𝓝 L) := by
    intro t ht
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / (|Real.sin (Real.pi * t)| * ε))
    refine ⟨max N₀ 1, fun m hm n hn => ?_⟩
    wlog hmn : n ≤ m generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    have hst : Real.sin (Real.pi * t) ≠ 0 := by
      intro h0
      rw [Real.sin_eq_zero_iff] at h0
      obtain ⟨k, hk⟩ := h0
      have hkR : (k : ℝ) = t := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
      have hk1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith [ht.2])
      have hk0 : 0 ≤ k := by exact_mod_cast (show (0 : ℝ) ≤ k by linarith [ht.1])
      have hkeq : k = 0 := by omega
      linarith [ht.1, show t = 0 by rw [← hkR, hkeq, Int.cast_zero]]
    have hst_pos : 0 < |Real.sin (Real.pi * t)| := abs_pos.mpr hst
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hdiff : F m t - F n t =
        ∑ u ∈ Finset.Ico n m,
          Real.sin (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * t) / ((u + 1 : ℕ) : ℝ) := by
      simp only [F]
      rw [← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]
    rw [Real.dist_eq, hdiff]
    calc |∑ u ∈ Finset.Ico n m,
            Real.sin (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * t) / ((u + 1 : ℕ) : ℝ)|
        ≤ 2 / (|Real.sin (Real.pi * t)| * (n : ℝ)) := abs_sum_Ico_sin_div_le hst hn1 hmn
      _ < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have hnN₀ : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
          have hpos : 0 < |Real.sin (Real.pi * t)| * ε := by positivity
          rw [div_lt_iff₀ hpos] at hN₀
          nlinarith
  choose g hg using fun t (ht : t ∈ Ioo (0 : ℝ) 1) => hconv t ht
  let G : ℝ → ℝ := fun t => if ht : t ∈ Ioo (0 : ℝ) 1 then g t ht else 0
  have hG_lim : ∀ t ∈ Ioo (0 : ℝ) 1, Tendsto (fun N : ℕ => F N t) atTop (𝓝 (G t)) := by
    intro t ht
    have hGeq : G t = g t ht := by dsimp only [G]; split_ifs; rfl
    rw [hGeq]
    exact hg t ht
  have hint_FN : ∀ N : ℕ, ∀ z : ℝ,
      (∫ t in (1 / 2 : ℝ)..z, F N t) =
        (1 / (2 * Real.pi)) * ∑ u ∈ Finset.range N,
          (Real.cos (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * (1 / 2)) -
            Real.cos (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * z)) / ((u + 1 : ℕ) : ℝ) ^ 2 := by
    intro N z
    let H_N : ℝ → ℝ := fun t =>
      (1 / (2 * Real.pi)) * ∑ u ∈ Finset.range N,
        (-Real.cos (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * t)) / ((u + 1 : ℕ) : ℝ) ^ 2
    have hderiv : ∀ t ∈ uIcc (1 / 2 : ℝ) z, HasDerivAt H_N (F N t) t := by
      intro t _
      have hterm_d : ∀ u ∈ Finset.range N,
          HasDerivAt
            (fun r : ℝ =>
              (-Real.cos (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * r)) / ((u + 1 : ℕ) : ℝ) ^ 2)
            ((2 * Real.pi) * (Real.sin (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * t) /
              ((u + 1 : ℕ) : ℝ))) t := by
        intro u _
        have hlin : HasDerivAt (fun r : ℝ => 2 * Real.pi * ((u + 1 : ℕ) : ℝ) * r)
            (2 * Real.pi * ((u + 1 : ℕ) : ℝ)) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * ((u + 1 : ℕ) : ℝ))
        have hcos := (Real.hasDerivAt_cos (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * t)).comp t hlin
        have hneg : HasDerivAt
            (fun r : ℝ => -Real.cos (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * r))
            (-(-Real.sin (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * t) *
              (2 * Real.pi * ((u + 1 : ℕ) : ℝ)))) t := hcos.neg
        convert hneg.div_const (((u + 1 : ℕ) : ℝ) ^ 2) using 1
        have hu0 : ((u + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hu0]
      have hsum_d := HasDerivAt.fun_sum hterm_d
      convert hsum_d.const_mul (1 / (2 * Real.pi)) using 1
      dsimp only [F]
      symm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      field_simp [hpi]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by dsimp only [F]; fun_prop) _ _)]
    dsimp only [H_N]
    rw [← mul_sub (1 / (2 * Real.pi) : ℝ), ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  have hcos_lim : ∀ z ∈ Icc (0 : ℝ) 1,
      Tendsto
        (fun N : ℕ => ∑ u ∈ Finset.range N,
          Real.cos (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * z) / ((u + 1 : ℕ) : ℝ) ^ 2)
        atTop (𝓝 (Real.pi ^ 2 * bernoulliFun 2 z)) := by
    intro z hz
    have hs2 := (hasSum_one_div_nat_pow_mul_cos one_ne_zero hz).summable.hasSum_iff_tendsto_nat.mp
      (hasSum_one_div_nat_pow_mul_cos one_ne_zero hz)
    have hshift : ∀ N : ℕ,
        (∑ u ∈ Finset.range (N + 1),
          1 / (u : ℝ) ^ (2 * 1) * Real.cos (2 * Real.pi * (u : ℝ) * z)) =
        ∑ u ∈ Finset.range N,
          Real.cos (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * z) / ((u + 1 : ℕ) : ℝ) ^ 2 := by
      intro N
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, one_div, add_zero]
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
    have hs2' := hs2.comp (tendsto_add_atTop_nat 1)
    simp only [Function.comp_def, hshift] at hs2'
    have hval : (-1 : ℝ) ^ (1 + 1) * (2 * Real.pi) ^ (2 * 1) / 2 / ((2 * 1).factorial : ℝ) *
        (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval z =
        Real.pi ^ 2 * bernoulliFun 2 z := by
      have hb2 : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval z =
          bernoulliFun 2 z := rfl
      rw [hb2, bernoulliFun_two]
      simp only [Nat.factorial_two, Nat.reduceMul, Nat.cast_ofNat]
      ring
    rw [hval] at hs2'
    exact hs2'
  have hint_G_eq : ∀ z ∈ Ioo (0 : ℝ) 1,
      (∫ t in (1 / 2 : ℝ)..z, G t) = Real.pi * (-z ^ 2 / 2 + z / 2 - 1 / 8) := by
    intro z hz
    let sz : Set ℝ := Icc (min z (1 / 2)) (max z (1 / 2))
    have hsz_sub : sz ⊆ Ioo (0 : ℝ) 1 := by
      intro t ht
      refine ⟨lt_of_lt_of_le (lt_min hz.1 (by norm_num)) ht.1,
        lt_of_le_of_lt ht.2 (max_lt hz.2 (by norm_num))⟩
    have hunif_z : TendstoUniformlyOn F G atTop sz :=
      tendstoUniformlyOn_sin_div_Icc min_le_max hsz_sub hG_lim
    have hint_lim1 : Tendsto (fun N : ℕ => ∫ t in (1 / 2 : ℝ)..z, F N t) atTop
        (𝓝 (∫ t in (1 / 2 : ℝ)..z, G t)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hlen : 0 < |z - 1 / 2| + 1 := by positivity
      have hunif_z' := Metric.tendstoUniformlyOn_iff.mp hunif_z
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hunif_z' (ε / (|z - 1 / 2| + 1)) (by positivity))
      refine ⟨N₀, fun N hN => ?_⟩
      have hG_int_z : IntervalIntegrable G volume (1 / 2 : ℝ) z :=
        ((hunif_z.continuousOn (Filter.Frequently.of_forall fun k => by
          dsimp only [F]; fun_prop)).mono
          (uIcc_subset_Icc ⟨min_le_right _ _, le_max_right _ _⟩
            ⟨min_le_left _ _, le_max_left _ _⟩)).intervalIntegrable
      rw [Real.dist_eq, ← intervalIntegral.integral_sub (a := 1 / 2) (b := z)
        (Continuous.intervalIntegrable (by dsimp only [F]; fun_prop) _ _) hG_int_z]
      have hbound : ∀ t ∈ uIoc (1 / 2 : ℝ) z, ‖F N t - G t‖ ≤ ε / (|z - 1 / 2| + 1) := by
        intro t ht
        have hts : t ∈ sz := by
          rw [uIoc_eq_union] at ht
          rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨(min_le_right _ _).trans h1.le, h2.trans (le_max_left _ _)⟩
          · exact ⟨(min_le_left _ _).trans h1.le, h2.trans (le_max_right _ _)⟩
        rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
        exact (hN₀ N hN t hts).le
      calc |∫ t in (1 / 2 : ℝ)..z, (F N t - G t)|
          ≤ (ε / (|z - 1 / 2| + 1)) * |z - 1 / 2| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbound
        _ < ε := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ hlen]
            nlinarith [abs_nonneg (z - 1 / 2)]
    have hint_lim2 : Tendsto (fun N : ℕ => ∫ t in (1 / 2 : ℝ)..z, F N t) atTop
        (𝓝 (Real.pi * (-z ^ 2 / 2 + z / 2 - 1 / 8))) := by
      have hfeq : (fun N : ℕ => ∫ t in (1 / 2 : ℝ)..z, F N t) =
          fun N : ℕ => (1 / (2 * Real.pi)) *
            ((∑ u ∈ Finset.range N,
                Real.cos (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * (1 / 2)) / ((u + 1 : ℕ) : ℝ) ^ 2) -
             (∑ u ∈ Finset.range N,
                Real.cos (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * z) / ((u + 1 : ℕ) : ℝ) ^ 2)) := by
        ext N
        rw [hint_FN N z, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        ring
      rw [hfeq]
      have h12 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
      have hzIcc : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2.le⟩
      have hlim := ((hcos_lim (1 / 2) h12).sub (hcos_lim z hzIcc)).const_mul (1 / (2 * Real.pi))
      convert hlim using 1
      congr 1
      rw [bernoulliFun_two, bernoulliFun_two]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
      ring
    exact tendsto_nhds_unique hint_lim1 hint_lim2
  let a := y / 2
  let b := (y + 1) / 2
  let sab : Set ℝ := Icc (min a (1 / 2)) (max b (1 / 2))
  have hsab_sub : sab ⊆ Ioo (0 : ℝ) 1 := by
    intro t ht
    dsimp only [sab, a, b] at ht
    refine ⟨lt_of_lt_of_le (lt_min (by linarith [hy.1]) (by norm_num)) ht.1,
      lt_of_le_of_lt ht.2 (max_lt (by linarith [hy.2]) (by norm_num))⟩
  have hab_le : min a (1 / 2) ≤ max b (1 / 2) :=
    min_le_of_right_le (le_max_right b (1 / 2))
  have hG_cont_ab : ContinuousOn G sab :=
    (tendstoUniformlyOn_sin_div_Icc hab_le hsab_sub hG_lim).continuousOn
      (Filter.Frequently.of_forall fun _ => by fun_prop)
  have hy_ab : y ∈ Ioo a b := by
    dsimp only [a, b]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hab_sub_sab : Ioo a b ⊆ sab := fun t ht =>
    ⟨(min_le_left _ _).trans ht.1.le, ht.2.le.trans (le_max_left _ _)⟩
  have hG_at_y : ContinuousAt G y :=
    (hG_cont_ab.mono hab_sub_sab).continuousAt (Ioo_mem_nhds hy_ab.1 hy_ab.2)
  have hG_int_ab : IntervalIntegrable G volume (1 / 2 : ℝ) y :=
    (hG_cont_ab.mono (uIcc_subset_Icc ⟨min_le_right _ _, le_max_right _ _⟩
      (hab_sub_sab hy_ab))).intervalIntegrable (a := 1 / 2) (b := y)
  have hd1 : HasDerivAt (fun z : ℝ => ∫ t in (1 / 2 : ℝ)..z, G t) (G y) y := by
    refine intervalIntegral.integral_hasDerivAt_right hG_int_ab ?_ hG_at_y
    exact (hG_cont_ab.mono hab_sub_sab).stronglyMeasurableAtFilter isOpen_Ioo y hy_ab
  have hd2 : HasDerivAt (fun z : ℝ => Real.pi * (-z ^ 2 / 2 + z / 2 - 1 / 8))
      (Real.pi * (1 / 2 - y)) y := by
    have hpol : HasDerivAt (fun z : ℝ => -z ^ 2 / 2 + z / 2 - 1 / 8) (1 / 2 - y) y := by
      have h1 : HasDerivAt (fun z : ℝ => -z ^ 2 / 2) (-y) y := by
        convert (hasDerivAt_pow 2 y).neg.div_const 2 using 1
        ring
      have h2 : HasDerivAt (fun z : ℝ => z / 2) (1 / 2) y := by
        simpa using (hasDerivAt_id y).div_const 2
      convert (h1.add h2).sub_const (1 / 8 : ℝ) using 1
      ring
    exact hpol.const_mul Real.pi
  have hd1' : HasDerivAt (fun z : ℝ => Real.pi * (-z ^ 2 / 2 + z / 2 - 1 / 8)) (G y) y :=
    hd1.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) fun z hz =>
      (hint_G_eq z hz).symm)
  have hGy : G y = Real.pi * (1 / 2 - y) := hd1'.unique hd2
  have hgy_eq : g y hy = Real.pi * (1 / 2 - y) := by
    rw [← hGy]
    dsimp only [G]
    split_ifs
    rfl
  rw [← hgy_eq]
  exact hg y hy

/-- Explicit `O(1/n)` bound for `A_{n,1}(x)` when `x ∉ ℤ`. -/
theorem norm_bernoulliExpSum_one_sub_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : ∀ m : ℤ, x ≠ m) :
    ‖bernoulliExpSum n 1 x -
        (-(2 * Real.pi * Complex.I) ^ 1 / (1 : ℕ).factorial *
          (bernoulliFun 1 (Int.fract x) : ℂ))‖ ≤
      4 / (|Real.sin (Real.pi * x)| * (n : ℝ)) := by
  have hy : Int.fract x ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne (Int.fract_nonneg x) ?_, Int.fract_lt_one x⟩
    intro h0
    have hfl : x = (⌊x⌋ : ℝ) := by
      have := Int.fract_add_floor x
      linarith [h0.symm]
    exact hx ⌊x⌋ hfl
  have hsin_ne : Real.sin (Real.pi * x) ≠ 0 := by
    intro h0
    rw [Real.sin_eq_zero_iff] at h0
    obtain ⟨m, hm⟩ := h0
    have hxm : x = (m : ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    exact hx m hxm
  have hsin_per : ∀ u : ℕ,
      Real.sin (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * x) =
        Real.sin (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * Int.fract x) := by
    intro u
    have harg : 2 * Real.pi * ((u + 1 : ℕ) : ℝ) * x =
        2 * Real.pi * ((u + 1 : ℕ) : ℝ) * Int.fract x +
          (((u + 1 : ℤ) * ⌊x⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [Int.fract]; push_cast; ring
    rw [harg]
    exact Real.sin_add_int_mul_two_pi (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * Int.fract x)
      ((u + 1 : ℤ) * ⌊x⌋)
  have htend_x : Tendsto
      (fun N : ℕ => ∑ u ∈ Finset.range N,
        Real.sin (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * x) / ((u + 1 : ℕ) : ℝ))
      atTop (𝓝 (Real.pi * (1 / 2 - Int.fract x))) := by
    simp_rw [hsin_per]
    exact tendsto_sum_sin_div_on_Ioo hy
  have hsum_A : bernoulliExpSum n 1 x =
      2 * Complex.I * ((∑ u ∈ Finset.range n,
        Real.sin (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * x) / ((u + 1 : ℕ) : ℝ)) : ℝ) := by
    rw [bernoulliExpSum_eq_sum_range, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [pow_one, neg_one_mul, ← sub_eq_add_neg, eChar_sub_eChar_neg, mul_assoc (2 * Real.pi)]
    push_cast
    ring
  have htarget : -(2 * Real.pi * Complex.I) ^ 1 / (1 : ℕ).factorial *
      (bernoulliFun 1 (Int.fract x) : ℂ) =
      2 * Complex.I * ((Real.pi * (1 / 2 - Int.fract x) : ℝ) : ℂ) := by
    rw [bernoulliFun_one]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    push_cast
    ring
  rw [hsum_A, htarget, ← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  have h2I : ‖(2 : ℂ) * Complex.I‖ = 2 := by simp
  rw [h2I]
  set S : ℕ → ℝ := fun N =>
    ∑ u ∈ Finset.range N, Real.sin (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * x) / ((u + 1 : ℕ) : ℝ)
  have hlim_abs : Tendsto (fun N : ℕ => |S n - S N|) atTop
      (𝓝 |S n - Real.pi * (1 / 2 - Int.fract x)|) :=
    (tendsto_const_nhds.sub htend_x).abs
  have habs_le : |S n - Real.pi * (1 / 2 - Int.fract x)| ≤
      2 / (|Real.sin (Real.pi * x)| * (n : ℝ)) := by
    refine le_of_tendsto hlim_abs (Filter.eventually_atTop.mpr ⟨n, fun N hnN => ?_⟩)
    have hdiff : S n - S N =
        -(∑ u ∈ Finset.Ico n N,
          Real.sin (2 * Real.pi * ((u + 1 : ℕ) : ℝ) * x) / ((u + 1 : ℕ) : ℝ)) := by
      simp only [S]
      rw [← Finset.sum_range_add_sum_Ico _ hnN]
      ring
    rw [hdiff, abs_neg]
    exact abs_sum_Ico_sin_div_le hsin_ne hn hnN
  calc 2 * |S n - Real.pi * (1 / 2 - Int.fract x)|
      ≤ 2 * (2 / (|Real.sin (Real.pi * x)| * (n : ℝ))) := by gcongr
    _ = 4 / (|Real.sin (Real.pi * x)| * (n : ℝ)) := by ring

/-- Asymptotic expansion of `A_{n,q}(x)`: whenever `q ≥ 2` or `x ∉ ℤ`,
`A_{n,q}(x) = -B_q({x}) (2πi)^q / q! + O(1 / n)` as `n → ∞`. -/
theorem bernoulliExpSum_isBigO {q : ℕ} (hq : 1 ≤ q) {x : ℝ}
    (hcase : 2 ≤ q ∨ ∀ m : ℤ, x ≠ m) :
    (fun n : ℕ =>
      bernoulliExpSum n q x -
        (-(2 * Real.pi * Complex.I) ^ q / (q.factorial : ℂ) *
          (bernoulliFun q (Int.fract x) : ℂ))) =O[atTop]
      (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
  rcases hcase with hq2 | hx
  · refine IsBigO.of_bound 2 (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
    rw [Real.norm_of_nonneg (by positivity)]
    simpa [div_eq_mul_inv] using norm_bernoulliExpSum_sub_le_of_two_le hn hq2 x
  · by_cases hq1 : q = 1
    · subst hq1
      refine IsBigO.of_bound (4 / |Real.sin (Real.pi * x)|)
        (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
      rw [Real.norm_of_nonneg (by positivity)]
      calc ‖bernoulliExpSum n 1 x -
              (-(2 * Real.pi * Complex.I) ^ 1 / (1 : ℕ).factorial *
                (bernoulliFun 1 (Int.fract x) : ℂ))‖
          ≤ 4 / (|Real.sin (Real.pi * x)| * (n : ℝ)) := norm_bernoulliExpSum_one_sub_le hn hx
        _ = 4 / |Real.sin (Real.pi * x)| * (1 / (n : ℝ)) := by ring
    · have hq2 : 2 ≤ q := by omega
      refine IsBigO.of_bound 2 (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
      rw [Real.norm_of_nonneg (by positivity)]
      simpa [div_eq_mul_inv] using norm_bernoulliExpSum_sub_le_of_two_le hn hq2 x

end Papers.arxiv_2412_05627
