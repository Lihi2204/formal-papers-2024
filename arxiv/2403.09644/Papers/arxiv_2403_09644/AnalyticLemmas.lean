module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Gaitanas, "An extension of
   Wilson's Theorem", arXiv:2403.09644 (v1), https://arxiv.org/abs/2403.09644v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Analytic Inequalities for Gaitanas's Wilson Theorem Extension

This module formalizes the two real-analytic inequalities of Section 3 of Konstantinos Gaitanas's
paper *An extension of Wilson's Theorem* (`arXiv:2403.09644v1`), together with the logarithmic
and integer valuation consequences used in the prime-power analysis of the main theorem.

## Main declarations

- `Papers.arxiv_2403_09644.lemma_three_one`: for every $n \ge 25$,
  $\frac{15n}{16} > \frac{(\sqrt{n} + 1)\ln n}{2 \ln 2}$.
- `Papers.arxiv_2403_09644.lemma_three_two`: for every $3 \le p \le \sqrt{n}$,
  $(\frac{n}{p} - 1)\frac{\ln p}{\ln n} \ge \frac{\sqrt{n} - 1}{2}$.
- `Papers.arxiv_2403_09644.odd_prime_valuation_step_bound`: integer lower bound
  $(c + 1) \cdot x \le n / p - 1$ for odd primes $p$ with $p^2 \le n$, $p^x \le n$, and
  $(2c + 3)^2 \le n$.
- `Papers.arxiv_2403_09644.two_valuation_step_bound`: integer lower bound
  $(c + 2) \cdot x \le 15 \cdot n / 16$ for $c \ge 1$, $(2c + 3)^2 \le n$, and $2^x \le n$.

## Source correspondence

- Section 3, Lemma 3.1: `lemma_three_one`.
- Section 3, Lemma 3.2: `lemma_three_two`.
- Section 4, Case 1 inequalities (`\eqref{eq7}` and `\eqref{eq9}`):
  `odd_prime_valuation_step_bound` and `two_valuation_step_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_09644

private lemma exp_one_le_six_fifths_pow_six : Real.exp 1 ≤ (6 / 5 : ℝ) ^ 6 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 6 : ℝ))
    linarith
  have h2 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    rw [Real.exp_neg] at h1
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1
    linarith
  calc
    Real.exp 1 = Real.exp ((6 : ℕ) * (1 / 6 : ℝ)) := by norm_num
    _ = Real.exp (1 / 6 : ℝ) ^ 6 := Real.exp_nat_mul (1 / 6 : ℝ) 6
    _ ≤ (6 / 5 : ℝ) ^ 6 := by gcongr

private lemma eight_lt_fifteen_mul_log_two : (8 : ℝ) < 15 * Real.log 2 := by
  have h1 : Real.exp 8 < (2 : ℝ) ^ 15 := by
    have he := exp_one_le_six_fifths_pow_six
    calc
      Real.exp 8 = Real.exp ((8 : ℕ) * (1 : ℝ)) := by norm_num
      _ = Real.exp 1 ^ 8 := Real.exp_nat_mul 1 8
      _ ≤ ((6 / 5 : ℝ) ^ 6) ^ 8 := by gcongr
      _ < (2 : ℝ) ^ 15 := by norm_num
  have h2 : (8 : ℝ) < Real.log ((2 : ℝ) ^ 15) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    exact h1
  rwa [Real.log_pow, Nat.cast_ofNat] at h2

private lemma f_twenty_five_pos :
    (0 : ℝ) < (25 : ℝ) / (Real.sqrt 25 + 1) - 8 * Real.log 25 / (15 * Real.log 2) := by
  have hsqrt : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog25 : Real.log 25 = 2 * Real.log 5 := by
    rw [show (25 : ℝ) = 5 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [hsqrt, hlog25]
  have hpow : (5 : ℝ) ^ (32 : ℕ) < (2 : ℝ) ^ (125 : ℕ) := by norm_num
  have hlog_ineq : 32 * Real.log 5 < 125 * Real.log 2 := by
    have h := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    exact h
  have hden : (0 : ℝ) < 15 * Real.log 2 := by positivity
  rw [sub_pos, div_lt_div_iff₀ hden (by norm_num)]
  linarith

private lemma aux_f_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t / (Real.sqrt t + 1) - 8 * Real.log t / (15 * Real.log 2))
      ((Real.sqrt x / 2 + 1) / (Real.sqrt x + 1) ^ 2 - 8 / (15 * Real.log 2 * x)) x := by
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hden1 : Real.sqrt x + 1 ≠ 0 := by linarith
  have hden2 : (15 * Real.log 2 : ℝ) ≠ 0 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    linarith
  have hd1 : HasDerivAt (fun t => t / (Real.sqrt t + 1))
      ((1 * (Real.sqrt x + 1) - x * (1 / (2 * Real.sqrt x))) / (Real.sqrt x + 1) ^ 2) x :=
    (hasDerivAt_id x).div ((Real.hasDerivAt_sqrt hx.ne').add_const 1) hden1
  have hd2 : HasDerivAt (fun t => 8 * Real.log t / (15 * Real.log 2))
      (8 * x⁻¹ / (15 * Real.log 2)) x :=
    ((Real.hasDerivAt_log hx.ne').const_mul 8).div_const (15 * Real.log 2)
  convert hd1.sub hd2 using 1
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  field_simp [hx.ne', hden1, hden2, hsqrt_pos.ne']
  ring_nf
  rw [hsq]
  ring

private lemma aux_f_deriv_pos {x : ℝ} (hx : 25 < x) :
    0 < (Real.sqrt x / 2 + 1) / (Real.sqrt x + 1) ^ 2 - 8 / (15 * Real.log 2 * x) := by
  have hx0 : 0 < x := by linarith
  have hsqrt_ge : 5 ≤ Real.sqrt x := by
    rw [show (5 : ℝ) = Real.sqrt 25 by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx.le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h8 : 8 / (15 * Real.log 2 * x) < 1 / x := by
    rw [div_lt_div_iff₀ (by positivity) hx0]
    have h8' := eight_lt_fifteen_mul_log_two
    nlinarith
  have halg : 0 < (Real.sqrt x / 2 + 1) / (Real.sqrt x + 1) ^ 2 - 1 / x := by
    have hden : 0 < 2 * x * (Real.sqrt x + 1) ^ 2 := by positivity
    have hrew : (Real.sqrt x / 2 + 1) / (Real.sqrt x + 1) ^ 2 - 1 / x =
        (Real.sqrt x * (x - 4) - 2) / (2 * x * (Real.sqrt x + 1) ^ 2) := by
      have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
      field_simp [hx0.ne', (show Real.sqrt x + 1 ≠ 0 by linarith)]
      ring_nf
      rw [hsq]
      ring
    rw [hrew, div_pos_iff_of_pos_right hden]
    nlinarith
  linarith

/-- For every integer `n ≥ 25`, `(15 * n) / 16 > ((√n + 1) * log n) / (2 * log 2)`. -/
theorem lemma_three_one {n : ℕ} (hn : 25 ≤ n) :
    (15 * (n : ℝ)) / 16 > ((Real.sqrt n + 1) * Real.log n) / (2 * Real.log 2) := by
  let f : ℝ → ℝ := fun t => t / (Real.sqrt t + 1) - 8 * Real.log t / (15 * Real.log 2)
  let f' : ℝ → ℝ := fun t =>
    (Real.sqrt t / 2 + 1) / (Real.sqrt t + 1) ^ 2 - 8 / (15 * Real.log 2 * t)
  have hcont : ContinuousOn f (Set.Ici 25) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
    exact (aux_f_hasDerivAt hx0).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ interior (Set.Ici (25 : ℝ)),
      HasDerivWithinAt f (f' x) (interior (Set.Ici 25)) x := by
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    exact (aux_f_hasDerivAt (by linarith)).hasDerivWithinAt
  have hpos_deriv : ∀ x ∈ interior (Set.Ici (25 : ℝ)), 0 < f' x := by
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    exact aux_f_deriv_pos hx
  have hmono : StrictMonoOn f (Set.Ici 25) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 25) hcont hderiv hpos_deriv
  have hn_real : (25 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hfn : 0 < f (n : ℝ) := by
    rcases eq_or_lt_of_le hn_real with h25 | hgt
    · rw [← h25]; exact f_twenty_five_pos
    · exact f_twenty_five_pos.trans (hmono Set.self_mem_Ici hn_real hgt)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt n + 1 := by positivity
  dsimp [f] at hfn
  rw [sub_pos, div_lt_div_iff₀ (by positivity) hsqrt_pos] at hfn
  rw [gt_iff_lt, div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma aux_g_antitone : AntitoneOn (fun x => Real.log x / x) (Set.Ici 3) := by
  let g : ℝ → ℝ := fun x => Real.log x / x
  let g' : ℝ → ℝ := fun x => (1 - Real.log x) / x ^ 2
  have hcont : ContinuousOn g (Set.Ici 3) := by
    intro x hx
    have hx0 : x ≠ 0 := by
      have : (3 : ℝ) ≤ x := hx
      linarith
    exact ((Real.hasDerivAt_log hx0).div (hasDerivAt_id x) hx0).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ interior (Set.Ici (3 : ℝ)),
      HasDerivWithinAt g (g' x) (interior (Set.Ici 3)) x := by
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hx0 : x ≠ 0 := by linarith
    have hdiv : HasDerivWithinAt g ((x⁻¹ * x - Real.log x * 1) / x ^ 2)
        (interior (Set.Ici 3)) x :=
      ((Real.hasDerivAt_log hx0).div (hasDerivAt_id x) hx0).hasDerivWithinAt
    have heq : (x⁻¹ * x - Real.log x * 1) / x ^ 2 = g' x := by
      simp only [g']
      rw [inv_mul_cancel₀ hx0, mul_one]
    rwa [heq] at hdiv
  have hnonpos : ∀ x ∈ interior (Set.Ici (3 : ℝ)), g' x ≤ 0 := by
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have he : Real.exp 1 < x :=
      lt_of_le_of_lt exp_one_le_six_fifths_pow_six
        (lt_trans (by norm_num : ((6 / 5 : ℝ) ^ 6) < 3) hx)
    have hlog : 1 < Real.log x := by rwa [Real.lt_log_iff_exp_lt (by linarith)]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg x)
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 3) hcont hderiv hnonpos

/-- For integers `p, n` with `3 ≤ p` and `(p : ℝ) ≤ Real.sqrt n`,
`((n : ℝ) / p - 1) * (Real.log p / Real.log n) ≥ (Real.sqrt n - 1) / 2`. -/
theorem lemma_three_two {p n : ℕ} (hp : 3 ≤ p) (hpn : (p : ℝ) ≤ Real.sqrt n) :
    ((n : ℝ) / p - 1) * (Real.log p / Real.log n) ≥ (Real.sqrt n - 1) / 2 := by
  have hp_real : (3 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hsqrt_ge : (3 : ℝ) ≤ Real.sqrt n := hp_real.trans hpn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle
    push Not at hle
    rw [Real.sqrt_eq_zero_of_nonpos hle] at hsqrt_ge
    linarith
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by nlinarith [Real.mul_self_sqrt hn_pos.le])
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by linarith)
  have hlog_half : Real.log p / Real.log n ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hlogn_pos (by norm_num)]
    have hsq : (p : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) := by
      nlinarith [Real.mul_self_sqrt hn_pos.le]
    have hlog_sq := Real.log_le_log (by positivity) hsq
    rw [Real.log_pow] at hlog_sq
    push_cast at hlog_sq
    linarith
  have hg : Real.log (Real.sqrt n) / Real.sqrt n ≤ Real.log p / p :=
    aux_g_antitone hp_real hsqrt_ge hpn
  have hlog_sqrt : Real.log (Real.sqrt n) = Real.log n / 2 := Real.log_sqrt hn_pos.le
  rw [hlog_sqrt] at hg
  have hmain : (Real.sqrt n : ℝ) / 2 ≤ ((n : ℝ) / p) * (Real.log p / Real.log n) := by
    have hmul := mul_le_mul_of_nonneg_left hg (div_nonneg hn_pos.le hlogn_pos.le)
    have hlhs : ((n : ℝ) / Real.log n) * (Real.log n / 2 / Real.sqrt n) = Real.sqrt n / 2 := by
      have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      field_simp [hlogn_pos.ne', (show Real.sqrt n ≠ 0 by linarith)]
      linarith
    have hrhs : ((n : ℝ) / Real.log n) * (Real.log p / p) =
        ((n : ℝ) / p) * (Real.log p / Real.log n) := by ring
    linarith
  rw [ge_iff_le]
  calc
    (Real.sqrt n - 1) / 2 = Real.sqrt n / 2 - 1 / 2 := by ring
    _ ≤ ((n : ℝ) / p) * (Real.log p / Real.log n) - Real.log p / Real.log n := by linarith
    _ = ((n : ℝ) / p - 1) * (Real.log p / Real.log n) := by ring

/-- Integer valuation step bound for odd primes: if `3 ≤ p`, `p ^ 2 ≤ n`, `p ^ x ≤ n`, and
`(2 * c + 3) ^ 2 ≤ n`, then `(c + 1) * x ≤ n / p - 1`. -/
theorem odd_prime_valuation_step_bound {p n c x : ℕ} (hp : 3 ≤ p) (hp2 : p ^ 2 ≤ n)
    (hpx : p ^ x ≤ n) (hnc : (2 * c + 3) ^ 2 ≤ n) :
    (c + 1) * x ≤ n / p - 1 := by
  have hp_pos : 0 < p := by omega
  have hpn : (p : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (Nat.cast_nonneg p) (Nat.cast_nonneg n)]
    exact_mod_cast hp2
  have hsqrt_c : (2 * (c : ℝ) + 3) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg n)]
    exact_mod_cast hnc
  have hlem := lemma_three_two hp hpn
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hn_ge9 : 9 ≤ n := by nlinarith
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hx_log : (x : ℝ) ≤ Real.log n / Real.log p := by
    rw [le_div_iff₀ hlogp_pos]
    have hpx_real : ((p : ℝ) ^ x) ≤ (n : ℝ) := by exact_mod_cast hpx
    have h := Real.log_le_log (by positivity) hpx_real
    rwa [Real.log_pow] at h
  have hdiv_real : (n : ℝ) / p - 1 < ((n / p : ℕ) : ℝ) := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
    have hnat : n < (n / p + 1) * p := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.lt_div_mul_add hp_pos
    have hreal : (n : ℝ) < (((n / p + 1) * p : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hreal
    linarith
  have hstep1 : ((c : ℝ) + 1) ≤ ((n : ℝ) / p - 1) * (Real.log p / Real.log n) := by linarith
  have hstep2 : ((c : ℝ) + 1) * (Real.log n / Real.log p) ≤ (n : ℝ) / p - 1 := by
    have hmul := mul_le_mul_of_nonneg_right hstep1 (div_nonneg hlogn_pos.le hlogp_pos.le)
    have hcancel : ((n : ℝ) / p - 1) * (Real.log p / Real.log n) * (Real.log n / Real.log p) =
        (n : ℝ) / p - 1 := by
      field_simp [hlogp_pos.ne', hlogn_pos.ne']
    linarith
  have hstep3 : ((c : ℝ) + 1) * (x : ℝ) < ((n / p : ℕ) : ℝ) := by
    have hmul : ((c : ℝ) + 1) * (x : ℝ) ≤ ((c : ℝ) + 1) * (Real.log n / Real.log p) :=
      mul_le_mul_of_nonneg_left hx_log (by positivity)
    linarith
  have hnat_lt : (c + 1) * x < n / p := by
    have hreal_lt : (((c + 1) * x : ℕ) : ℝ) < ((n / p : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_lt.mp hreal_lt
  omega

/-- Integer valuation step bound for `p = 2`: if `1 ≤ c`, `(2 * c + 3) ^ 2 ≤ n`, and
`2 ^ x ≤ n`, then `(c + 2) * x ≤ (15 * n) / 16`. -/
theorem two_valuation_step_bound {n c x : ℕ} (hc : 1 ≤ c) (hnc : (2 * c + 3) ^ 2 ≤ n)
    (h2x : 2 ^ x ≤ n) :
    (c + 2) * x ≤ (15 * n) / 16 := by
  have hn25 : 25 ≤ n := by nlinarith
  have hlem := lemma_three_one hn25
  have hsqrt_c : (2 * (c : ℝ) + 3) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg n)]
    exact_mod_cast hnc
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx_log : (x : ℝ) ≤ Real.log n / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have h2x_real : ((2 : ℝ) ^ x) ≤ (n : ℝ) := by exact_mod_cast h2x
    have h := Real.log_le_log (by positivity) h2x_real
    rwa [Real.log_pow] at h
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc2_le : ((c : ℝ) + 2) ≤ (Real.sqrt n + 1) / 2 := by linarith
  have h1 : ((c : ℝ) + 2) * (x : ℝ) ≤ (15 * (n : ℝ)) / 16 := by
    calc
      ((c : ℝ) + 2) * (x : ℝ) ≤ ((Real.sqrt n + 1) / 2) * (Real.log n / Real.log 2) :=
        mul_le_mul hc2_le hx_log (Nat.cast_nonneg x) (by positivity)
      _ = ((Real.sqrt n + 1) * Real.log n) / (2 * Real.log 2) := by ring
      _ ≤ (15 * (n : ℝ)) / 16 := le_of_lt hlem
  have hstrict : (((c + 2) * x : ℕ) : ℝ) < (((15 * n) / 16 + 1 : ℕ) : ℝ) := by
    have hmod : 16 * (((15 * n) / 16 : ℕ) : ℝ) + (((15 * n) % 16 : ℕ) : ℝ) = 15 * (n : ℝ) := by
      exact_mod_cast Nat.div_add_mod (15 * n) 16
    have hrem : (((15 * n) % 16 : ℕ) : ℝ) < 16 := by
      exact_mod_cast Nat.mod_lt (15 * n) (by decide : 0 < 16)
    push_cast
    linarith
  exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hstrict)

end Papers.arxiv_2403_09644
