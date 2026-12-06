module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, Volker Ziegler, "On the
   unique solvability of the simultaneous Pell equations $x^2-ay^2 = 1$ and $z^2-bx^2 = 1$",
   arXiv:2406.06191 (v1), https://arxiv.org/abs/2406.06191v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2406_06191.CertDefs
public import Papers.arxiv_2406_06191.CertMatveev

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Soundness of Fixed-Point Logarithms and PQA Minimality

This module proves the arithmetic soundness theorems underlying the kernel-checked Algorithm 1
verifier (`CertDefs.lean`):
1. `fpLnBounds_sound`: 224-bit fixed-point interval bounds on `Real.log (x / 2 ^ 224)`.
2. `pqaMinPellFour_sound`: PQA quadratic-form invariant and Legendre unimodular lower bound proving
   `(M, N) = (Pell.minPellFourM b, Pell.minPellFourN b)`.
-/

@[expose] public section

open Real

namespace Papers.arxiv_2406_06191

/-! ### Part 1: 224-Bit Fixed-Point Natural Logarithm Soundness (`fpLnBounds_sound`) -/

lemma oneFP_eq_pow : oneFP = 2 ^ 224 := by decide

lemma oneFP_cast_eq : (oneFP : ℝ) = (2 : ℝ) ^ (224 : ℕ) := by
  rw [oneFP_eq_pow, Nat.cast_pow, Nat.cast_ofNat]

lemma oneFP_pos : (0 : ℝ) < (oneFP : ℝ) := by
  rw [oneFP_cast_eq]; positivity

lemma cmMax_eq_pow : cmMax = 2 ^ 64 := by decide

lemma cmMax_cast_eq : (cmMax : ℝ) = (2 : ℝ) ^ (64 : ℕ) := by
  rw [cmMax_eq_pow, Nat.cast_pow, Nat.cast_ofNat]

private def atanhPair (d : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 =>
    let pq := atanhPair d n
    let tDen := d ^ (2 * n + 1) * (2 * n + 1)
    let g := Nat.gcd pq.2 tDen
    (pq.1 * (tDen / g) + pq.2 / g, pq.2 * (tDen / g))

private lemma atanhPair_spec {d : ℕ} (hd : 1 ≤ d) :
    ∀ n : ℕ, 0 < (atanhPair d n).2 ∧
      ((atanhPair d n).1 : ℝ) / ((atanhPair d n).2 : ℝ) =
        ∑ i ∈ Finset.range n, (1 / (d : ℝ)) ^ (2 * i + 1) / (2 * (i : ℝ) + 1)
  | 0 => by simp [atanhPair]
  | n + 1 => by
    obtain ⟨hq_pos, ih⟩ := atanhPair_spec hd n
    set p := (atanhPair d n).1
    set q := (atanhPair d n).2
    set tDen := d ^ (2 * n + 1) * (2 * n + 1)
    set g := Nat.gcd q tDen
    have ht_pos : 0 < tDen := Nat.mul_pos (pow_pos hd _) (by omega)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left tDen hq_pos
    have hq_mul : (q / g) * g = q := Nat.div_mul_cancel (Nat.gcd_dvd_left q tDen)
    have ht_mul : (tDen / g) * g = tDen := Nat.div_mul_cancel (Nat.gcd_dvd_right q tDen)
    have htdg_pos : 0 < tDen / g :=
      Nat.div_pos (Nat.le_of_dvd ht_pos (Nat.gcd_dvd_right q tDen)) hg_pos
    have hqg_pos : 0 < q / g :=
      Nat.div_pos (Nat.le_of_dvd hq_pos (Nat.gcd_dvd_left q tDen)) hg_pos
    have hden_pos : 0 < q * (tDen / g) := Nat.mul_pos hq_pos htdg_pos
    change 0 < q * (tDen / g) ∧
      (((p * (tDen / g) + q / g : ℕ) : ℝ) / ((q * (tDen / g) : ℕ) : ℝ)) = _
    refine ⟨hden_pos, ?_⟩
    rw [Finset.sum_range_succ, ← ih]
    have hgR : (g : ℝ) ≠ 0 := by positivity
    have hqgR : ((q / g : ℕ) : ℝ) ≠ 0 := by positivity
    have htdgR : ((tDen / g : ℕ) : ℝ) ≠ 0 := by positivity
    have hq_eq : (q : ℝ) = ((q / g : ℕ) : ℝ) * (g : ℝ) := by exact_mod_cast hq_mul.symm
    have ht_eq : (tDen : ℝ) = ((tDen / g : ℕ) : ℝ) * (g : ℝ) := by exact_mod_cast ht_mul.symm
    have hterm_eq : (1 / (d : ℝ)) ^ (2 * n + 1) / (2 * (n : ℝ) + 1) = 1 / (tDen : ℝ) := by
      have ht_cast : (tDen : ℝ) = (d : ℝ) ^ (2 * n + 1) * (2 * (n : ℝ) + 1) := by
        dsimp only [tDen]; push_cast; ring
      rw [ht_cast, one_div_pow, div_div, one_div]
    rw [hterm_eq]
    push_cast
    rw [hq_eq, ht_eq]
    field_simp [hgR, hqgR, htdgR]

private lemma nat_atanh_bounds {d n S cLo cHi : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) (hS : 0 < S)
    (hlo_nat : cLo * (atanhPair d n).2 ≤ 2 * (atanhPair d n).1 * S)
    (hhi_nat : 2 * ((atanhPair d n).1 * (d ^ (2 * n - 1) * (d * d - 1)) +
      (atanhPair d n).2) * S ≤ cHi * (atanhPair d n).2 * (d ^ (2 * n - 1) * (d * d - 1))) :
    (cLo : ℝ) / (S : ℝ) ≤ Real.log (((d + 1 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ)) ∧
      Real.log (((d + 1 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ)) ≤ (cHi : ℝ) / (S : ℝ) := by
  obtain ⟨hq_pos, hsum⟩ := atanhPair_spec (by omega : 1 ≤ d) n
  set p := (atanhPair d n).1
  set q := (atanhPair d n).2
  set rDen := d ^ (2 * n - 1) * (d * d - 1)
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hS_pos : (0 : ℝ) < S := by exact_mod_cast hS
  have hqR_pos : (0 : ℝ) < q := by exact_mod_cast hq_pos
  have hr_pos : 0 < rDen := by
    dsimp only [rDen]
    have hd4 : 4 ≤ d * d := by nlinarith
    exact Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have hrR_pos : (0 : ℝ) < rDen := by exact_mod_cast hr_pos
  set x : ℝ := 1 / (d : ℝ)
  have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  have hx1 : x < 1 := by dsimp only [x]; exact div_lt_one hd_pos |>.mpr (by linarith)
  have hdiv_eq : (1 + x) / (1 - x) = ((d + 1 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ) := by
    dsimp only [x]
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_add, Nat.cast_one]
    field_simp [hd_pos.ne', (by linarith : (d : ℝ) - 1 ≠ 0)]
  have hlo := Real.sum_range_le_log_div hx0 hx1 n
  have hhi := Real.log_div_le_sum_range_add hx0 hx1 n
  rw [hdiv_eq, ← hsum] at hlo hhi
  constructor
  · have h1 : (cLo : ℝ) / (S : ℝ) ≤ 2 * ((p : ℝ) / (q : ℝ)) := by
      rw [mul_div_assoc', div_le_div_iff₀ hS_pos hqR_pos]
      have hR : (cLo : ℝ) * (q : ℝ) ≤ 2 * (p : ℝ) * (S : ℝ) := by exact_mod_cast hlo_nat
      linarith
    linarith
  · have hrem_eq : x ^ (2 * n + 1) / (1 - x ^ 2) = 1 / (rDen : ℝ) := by
      have hr_cast : (rDen : ℝ) = (d : ℝ) ^ (2 * n - 1) * ((d : ℝ) ^ 2 - 1) := by
        dsimp only [rDen]
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by nlinarith : 1 ≤ d * d),
          Nat.cast_mul, Nat.cast_one, sq]
      have hpow_split : (d : ℝ) ^ (2 * n + 1) = (d : ℝ) ^ (2 * n - 1) * (d : ℝ) ^ 2 := by
        rw [← pow_add]; congr 1; omega
      dsimp only [x]
      rw [hr_cast, one_div_pow, one_div_pow]
      rw [hpow_split]
      field_simp [hd_pos.ne', (by nlinarith : (d : ℝ) ^ 2 - 1 ≠ 0)]
    rw [hrem_eq] at hhi
    have h2 : 2 * ((p : ℝ) / (q : ℝ) + 1 / (rDen : ℝ)) ≤ (cHi : ℝ) / (S : ℝ) := by
      have hlhs : 2 * ((p : ℝ) / (q : ℝ) + 1 / (rDen : ℝ)) =
          (2 * ((p : ℝ) * (rDen : ℝ) + (q : ℝ))) / ((q : ℝ) * (rDen : ℝ)) := by
        field_simp [hqR_pos.ne', hrR_pos.ne']
      rw [hlhs, div_le_div_iff₀ (mul_pos hqR_pos hrR_pos) hS_pos]
      have hR : 2 * ((p : ℝ) * (rDen : ℝ) + (q : ℝ)) * (S : ℝ) ≤
          (cHi : ℝ) * (q : ℝ) * (rDen : ℝ) := by exact_mod_cast hhi_nat
      linarith
    linarith

lemma cB3_bounds :
    (cB3Lo : ℝ) / (oneFP : ℝ) ≤ Real.log (8 / 7 : ℝ) ∧
      Real.log (8 / 7 : ℝ) ≤ (cB3Hi : ℝ) / (oneFP : ℝ) := by
  have h := nat_atanh_bounds (d := 15) (n := 32) (S := oneFP) (cLo := cB3Lo) (cHi := cB3Hi)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have harg : ((15 + 1 : ℕ) : ℝ) / ((15 - 1 : ℕ) : ℝ) = (8 / 7 : ℝ) := by norm_num
  rwa [harg] at h

lemma cB4_bounds :
    (cB4Lo : ℝ) / (oneFP : ℝ) ≤ Real.log (16 / 15 : ℝ) ∧
      Real.log (16 / 15 : ℝ) ≤ (cB4Hi : ℝ) / (oneFP : ℝ) := by
  have h := nat_atanh_bounds (d := 31) (n := 28) (S := oneFP) (cLo := cB4Lo) (cHi := cB4Hi)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have harg : ((31 + 1 : ℕ) : ℝ) / ((31 - 1 : ℕ) : ℝ) = (16 / 15 : ℝ) := by norm_num
  rwa [harg] at h

lemma cB5_bounds :
    (cB5Lo : ℝ) / (oneFP : ℝ) ≤ Real.log (32 / 31 : ℝ) ∧
      Real.log (32 / 31 : ℝ) ≤ (cB5Hi : ℝ) / (oneFP : ℝ) := by
  have h := nat_atanh_bounds (d := 63) (n := 20) (S := oneFP) (cLo := cB5Lo) (cHi := cB5Hi)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have harg : ((63 + 1 : ℕ) : ℝ) / ((63 - 1 : ℕ) : ℝ) = (32 / 31 : ℝ) := by norm_num
  rwa [harg] at h

lemma cB6_bounds :
    (cB6Lo : ℝ) / (oneFP : ℝ) ≤ Real.log (64 / 63 : ℝ) ∧
      Real.log (64 / 63 : ℝ) ≤ (cB6Hi : ℝ) / (oneFP : ℝ) := by
  have h := nat_atanh_bounds (d := 127) (n := 17) (S := oneFP) (cLo := cB6Lo) (cHi := cB6Hi)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have harg : ((127 + 1 : ℕ) : ℝ) / ((127 - 1 : ℕ) : ℝ) = (64 / 63 : ℝ) := by norm_num
  rwa [harg] at h

private def lo31 : ℕ := 445428502488497415114497656075032926895214999492592890918671177471841
private def hi31 : ℕ := 445428502488497415114497656075032926895214999492592890918671177471842
private def lo49 : ℕ := 281743051548875253989632611865496431080653167878751240836592912325635
private def hi49 : ℕ := 281743051548875253989632611865496431080653167878751240836592912325636
private def lo161 : ℕ := 85737082017974552597922492116695847614842447204783368113761625542298
private def hi161 : ℕ := 85737082017974552597922492116695847614842447204783368113761625542299

lemma cLn2_and_cB2_bounds :
    ((cLn2Lo : ℝ) / (oneFP : ℝ) ≤ Real.log 2 ∧
      Real.log 2 ≤ (cLn2Hi : ℝ) / (oneFP : ℝ)) ∧
    ((cB2Lo : ℝ) / (oneFP : ℝ) ≤ Real.log (4 / 3 : ℝ) ∧
      Real.log (4 / 3 : ℝ) ≤ (cB2Hi : ℝ) / (oneFP : ℝ)) := by
  obtain ⟨h31_lo, h31_hi⟩ := nat_atanh_bounds (d := 31) (n := 28) (S := 256 * oneFP)
    (cLo := lo31) (cHi := hi31) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h49_lo, h49_hi⟩ := nat_atanh_bounds (d := 49) (n := 22) (S := 256 * oneFP)
    (cLo := lo49) (cHi := hi49) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h161_lo, h161_hi⟩ := nat_atanh_bounds (d := 161) (n := 16) (S := 256 * oneFP)
    (cLo := lo161) (cHi := hi161) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ha31 : ((31 + 1 : ℕ) : ℝ) / ((31 - 1 : ℕ) : ℝ) = (16 / 15 : ℝ) := by norm_num
  have ha49 : ((49 + 1 : ℕ) : ℝ) / ((49 - 1 : ℕ) : ℝ) = (25 / 24 : ℝ) := by norm_num
  have ha161 : ((161 + 1 : ℕ) : ℝ) / ((161 - 1 : ℕ) : ℝ) = (81 / 80 : ℝ) := by norm_num
  rw [ha31] at h31_lo h31_hi
  rw [ha49] at h49_lo h49_hi
  rw [ha161] at h161_lo h161_hi
  have hlog2_eq : Real.log 2 =
      7 * Real.log (16 / 15 : ℝ) + 5 * Real.log (25 / 24 : ℝ) + 3 * Real.log (81 / 80 : ℝ) := by
    have hm : (2 : ℝ) = (16 / 15 : ℝ) ^ (7 : ℕ) * (25 / 24 : ℝ) ^ (5 : ℕ) *
        (81 / 80 : ℝ) ^ (3 : ℕ) := by norm_num
    conv_lhs => rw [hm]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    norm_num
  have hlog43_eq : Real.log (4 / 3 : ℝ) =
      3 * Real.log (16 / 15 : ℝ) + 2 * Real.log (25 / 24 : ℝ) + Real.log (81 / 80 : ℝ) := by
    have hm : (4 / 3 : ℝ) = (16 / 15 : ℝ) ^ (3 : ℕ) * (25 / 24 : ℝ) ^ (2 : ℕ) *
        (81 / 80 : ℝ) := by norm_num
    conv_lhs => rw [hm]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    norm_num
  have hcLn_lo : 256 * cLn2Lo ≤ 7 * lo31 + 5 * lo49 + 3 * lo161 := by decide
  have hcLn_hi : 7 * hi31 + 5 * hi49 + 3 * hi161 ≤ 256 * cLn2Hi := by decide
  have hcB2_lo : 256 * cB2Lo ≤ 3 * lo31 + 2 * lo49 + lo161 := by decide
  have hcB2_hi : 3 * hi31 + 2 * hi49 + hi161 ≤ 256 * cB2Hi := by decide
  have hcLn_loR : 256 * (cLn2Lo : ℝ) ≤ 7 * (lo31 : ℝ) + 5 * (lo49 : ℝ) + 3 * (lo161 : ℝ) := by
    exact_mod_cast hcLn_lo
  have hcLn_hiR : 7 * (hi31 : ℝ) + 5 * (hi49 : ℝ) + 3 * (hi161 : ℝ) ≤ 256 * (cLn2Hi : ℝ) := by
    exact_mod_cast hcLn_hi
  have hcB2_loR : 256 * (cB2Lo : ℝ) ≤ 3 * (lo31 : ℝ) + 2 * (lo49 : ℝ) + (lo161 : ℝ) := by
    exact_mod_cast hcB2_lo
  have hcB2_hiR : 3 * (hi31 : ℝ) + 2 * (hi49 : ℝ) + (hi161 : ℝ) ≤ 256 * (cB2Hi : ℝ) := by
    exact_mod_cast hcB2_hi
  set S : ℝ := ((256 * oneFP : ℕ) : ℝ)
  have hS_pos : 0 < S := by
    dsimp only [S]; rw [Nat.cast_mul, Nat.cast_ofNat]; exact mul_pos (by norm_num) oneFP_pos
  have hdiv256 : ∀ c : ℝ, c / (oneFP : ℝ) = (256 * c) / S := by
    intro c; dsimp only [S]; push_cast; field_simp [oneFP_pos.ne']
  have hl_lo : (256 * (cLn2Lo : ℝ)) / S ≤
      7 * ((lo31 : ℝ) / S) + 5 * ((lo49 : ℝ) / S) + 3 * ((lo161 : ℝ) / S) := by
    have h := div_le_div_of_nonneg_right hcLn_loR hS_pos.le
    have hr : (7 * (lo31 : ℝ) + 5 * (lo49 : ℝ) + 3 * (lo161 : ℝ)) / S =
        7 * ((lo31 : ℝ) / S) + 5 * ((lo49 : ℝ) / S) + 3 * ((lo161 : ℝ) / S) := by ring
    rwa [hr] at h
  have hl_hi : 7 * ((hi31 : ℝ) / S) + 5 * ((hi49 : ℝ) / S) + 3 * ((hi161 : ℝ) / S) ≤
      (256 * (cLn2Hi : ℝ)) / S := by
    have h := div_le_div_of_nonneg_right hcLn_hiR hS_pos.le
    have hl : (7 * (hi31 : ℝ) + 5 * (hi49 : ℝ) + 3 * (hi161 : ℝ)) / S =
        7 * ((hi31 : ℝ) / S) + 5 * ((hi49 : ℝ) / S) + 3 * ((hi161 : ℝ) / S) := by ring
    rwa [hl] at h
  have hb_lo : (256 * (cB2Lo : ℝ)) / S ≤
      3 * ((lo31 : ℝ) / S) + 2 * ((lo49 : ℝ) / S) + (lo161 : ℝ) / S := by
    have h := div_le_div_of_nonneg_right hcB2_loR hS_pos.le
    have hr : (3 * (lo31 : ℝ) + 2 * (lo49 : ℝ) + (lo161 : ℝ)) / S =
        3 * ((lo31 : ℝ) / S) + 2 * ((lo49 : ℝ) / S) + (lo161 : ℝ) / S := by ring
    rwa [hr] at h
  have hb_hi : 3 * ((hi31 : ℝ) / S) + 2 * ((hi49 : ℝ) / S) + (hi161 : ℝ) / S ≤
      (256 * (cB2Hi : ℝ)) / S := by
    have h := div_le_div_of_nonneg_right hcB2_hiR hS_pos.le
    have hl : (3 * (hi31 : ℝ) + 2 * (hi49 : ℝ) + (hi161 : ℝ)) / S =
        3 * ((hi31 : ℝ) / S) + 2 * ((hi49 : ℝ) / S) + (hi161 : ℝ) / S := by ring
    rwa [hl] at h
  rw [hdiv256 cLn2Lo, hdiv256 cLn2Hi, hdiv256 cB2Lo, hdiv256 cB2Hi]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma log_add_one_div_le {r : ℕ} (hr : oneFP ≤ r) :
    Real.log (((r + 1 : ℕ) : ℝ) / (r : ℝ)) ≤ 1 / (oneFP : ℝ) := by
  have hr_pos : (0 : ℝ) < r := lt_of_lt_of_le oneFP_pos (by exact_mod_cast hr)
  have h1 : Real.log (((r + 1 : ℕ) : ℝ) / (r : ℝ)) ≤ ((r + 1 : ℕ) : ℝ) / (r : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by positivity) hr_pos)
  have h2 : ((r + 1 : ℕ) : ℝ) / (r : ℝ) - 1 = 1 / (r : ℝ) := by
    push_cast; field_simp [hr_pos.ne']; ring
  have h3 : 1 / (r : ℝ) ≤ 1 / (oneFP : ℝ) :=
    one_div_le_one_div_of_le oneFP_pos (by exact_mod_cast hr)
  linarith

private lemma briggsStep_sound {m k cLo cHi : ℕ} {L : ℝ} (st : BriggsState)
    (hm_pos : 0 < m) (hd_eq : 1 <<< k = 2 ^ k)
    (hc_lo : (cLo : ℝ) / (oneFP : ℝ) ≤ Real.log (((2 : ℝ) ^ k) / (m : ℝ)))
    (hc_hi : Real.log (((2 : ℝ) ^ k) / (m : ℝ)) ≤ (cHi : ℝ) / (oneFP : ℝ))
    (hr : oneFP ≤ st.r) (hlh : st.lo ≤ st.hi) (hconst_le : cLo ≤ cHi)
    (hlo : (st.lo : ℝ) / (oneFP : ℝ) + Real.log ((st.r : ℝ) / (oneFP : ℝ)) ≤ L)
    (hhi : L ≤ (st.hi : ℝ) / (oneFP : ℝ) + Real.log ((st.r : ℝ) / (oneFP : ℝ))) :
    let st' := briggsStep m k cLo cHi st
    oneFP ≤ st'.r ∧ st'.lo ≤ st'.hi ∧
      (st'.lo : ℝ) / (oneFP : ℝ) + Real.log ((st'.r : ℝ) / (oneFP : ℝ)) ≤ L ∧
      L ≤ (st'.hi : ℝ) / (oneFP : ℝ) + Real.log ((st'.r : ℝ) / (oneFP : ℝ)) := by
  dsimp only []
  rw [briggsStep_def]
  split_ifs with hcond
  · rw [hd_eq] at hcond
    set r' : ℕ := (st.r * m) >>> k
    have hr'_eq : r' = (st.r * m) / 2 ^ k := Nat.shiftRight_eq_div_pow _ _
    have hpow_pos : 0 < 2 ^ k := pow_pos (by decide) k
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos zero_lt_two k
    have hr'_ge : oneFP ≤ r' := by
      rw [hr'_eq, Nat.le_div_iff_mul_le hpow_pos]
      linarith
    have hr_pos : (0 : ℝ) < st.r := lt_of_lt_of_le oneFP_pos (by exact_mod_cast hr)
    have hr'_pos : (0 : ℝ) < r' := lt_of_lt_of_le oneFP_pos (by exact_mod_cast hr'_ge)
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
    have hmul_lo : (r' : ℝ) * (2 : ℝ) ^ k ≤ (st.r : ℝ) * (m : ℝ) := by
      have : r' * 2 ^ k ≤ st.r * m := by rw [hr'_eq]; exact Nat.div_mul_le_self _ _
      exact_mod_cast this
    have hmul_hi : (st.r : ℝ) * (m : ℝ) < ((r' + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k := by
      have : st.r * m < (r' + 1) * 2 ^ k := by
        rw [hr'_eq]; exact (Nat.div_lt_iff_lt_mul hpow_pos).mp (Nat.lt_succ_self _)
      exact_mod_cast this
    have hf1_pos : 0 < (r' : ℝ) / (oneFP : ℝ) := div_pos hr'_pos oneFP_pos
    have hf2_pos : 0 < ((2 : ℝ) ^ k) / (m : ℝ) := div_pos h2k_pos hmR
    have hf3_pos : 0 < ((r' + 1 : ℕ) : ℝ) / (r' : ℝ) := div_pos (by positivity) hr'_pos
    have hlog_lo :
        Real.log ((r' : ℝ) / (oneFP : ℝ)) + (cLo : ℝ) / (oneFP : ℝ) ≤
          Real.log ((st.r : ℝ) / (oneFP : ℝ)) := by
      have hdiv : ((r' : ℝ) / (oneFP : ℝ)) * (((2 : ℝ) ^ k) / (m : ℝ)) ≤
          (st.r : ℝ) / (oneFP : ℝ) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos oneFP_pos hmR) oneFP_pos]
        nlinarith [oneFP_pos]
      have hl := Real.log_le_log (mul_pos hf1_pos hf2_pos) hdiv
      rw [Real.log_mul hf1_pos.ne' hf2_pos.ne'] at hl
      linarith
    have hlog_hi :
        Real.log ((st.r : ℝ) / (oneFP : ℝ)) ≤
          Real.log ((r' : ℝ) / (oneFP : ℝ)) + ((cHi + 1 : ℕ) : ℝ) / (oneFP : ℝ) := by
      have hdiv : (st.r : ℝ) / (oneFP : ℝ) ≤
          ((r' : ℝ) / (oneFP : ℝ)) * (((r' + 1 : ℕ) : ℝ) / (r' : ℝ)) *
            (((2 : ℝ) ^ k) / (m : ℝ)) := by
        have hrhs :
            ((r' : ℝ) / (oneFP : ℝ)) * (((r' + 1 : ℕ) : ℝ) / (r' : ℝ)) *
              (((2 : ℝ) ^ k) / (m : ℝ)) =
            (((r' + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k)) / ((oneFP : ℝ) * (m : ℝ)) := by
          field_simp [oneFP_pos.ne', hr'_pos.ne', hmR.ne']
        rw [hrhs, div_le_div_iff₀ oneFP_pos (mul_pos oneFP_pos hmR)]
        nlinarith [oneFP_pos]
      have hl := Real.log_le_log (div_pos hr_pos oneFP_pos) hdiv
      rw [Real.log_mul (mul_pos hf1_pos hf3_pos).ne' hf2_pos.ne',
        Real.log_mul hf1_pos.ne' hf3_pos.ne'] at hl
      have hstep1 := log_add_one_div_le hr'_ge
      have hcast : ((cHi + 1 : ℕ) : ℝ) / (oneFP : ℝ) =
          (cHi : ℝ) / (oneFP : ℝ) + 1 / (oneFP : ℝ) := by push_cast; ring
      linarith
    dsimp only []
    refine ⟨hr'_ge, by omega, ?_, ?_⟩
    · have : ((st.lo + cLo : ℕ) : ℝ) / (oneFP : ℝ) =
          (st.lo : ℝ) / (oneFP : ℝ) + (cLo : ℝ) / (oneFP : ℝ) := by push_cast; ring
      linarith
    · have : ((st.hi + cHi + 1 : ℕ) : ℝ) / (oneFP : ℝ) =
          (st.hi : ℝ) / (oneFP : ℝ) + ((cHi + 1 : ℕ) : ℝ) / (oneFP : ℝ) := by
        push_cast; ring
      linarith
  · exact ⟨hr, hlh, hlo, hhi⟩

private lemma fp_mul_bounds {a b : ℕ} {x y ea eb : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (_hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (ha_lo : (a : ℝ) / (oneFP : ℝ) ≤ x) (ha_hi : x ≤ (a : ℝ) / (oneFP : ℝ) + ea / (oneFP : ℝ))
    (hb_lo : (b : ℝ) / (oneFP : ℝ) ≤ y) (hb_hi : y ≤ (b : ℝ) / (oneFP : ℝ) + eb / (oneFP : ℝ))
    (_hea : 0 ≤ ea) (_heb : 0 ≤ eb) :
    (((a * b) >>> 224 : ℕ) : ℝ) / (oneFP : ℝ) ≤ x * y ∧
      x * y ≤ (((a * b) >>> 224 : ℕ) : ℝ) / (oneFP : ℝ) + (ea + eb + 1) / (oneFP : ℝ) := by
  set c : ℕ := (a * b) >>> 224
  have hc_eq : c = (a * b) / oneFP := by
    dsimp only [c]; rw [Nat.shiftRight_eq_div_pow, oneFP_eq_pow]
  have hop : 0 < oneFP := by rw [oneFP_eq_pow]; positivity
  have h1 : (c : ℝ) * (oneFP : ℝ) ≤ (a : ℝ) * (b : ℝ) := by
    have : c * oneFP ≤ a * b := by rw [hc_eq]; exact Nat.div_mul_le_self _ _
    exact_mod_cast this
  have h2 : (a : ℝ) * (b : ℝ) < ((c + 1 : ℕ) : ℝ) * (oneFP : ℝ) := by
    have : a * b < (c + 1) * oneFP := by
      rw [hc_eq]; exact (Nat.div_lt_iff_lt_mul hop).mp (Nat.lt_succ_self _)
    exact_mod_cast this
  have hlo : (c : ℝ) / (oneFP : ℝ) ≤ x * y := by
    have hdiv : (c : ℝ) / (oneFP : ℝ) ≤ ((a : ℝ) / (oneFP : ℝ)) * ((b : ℝ) / (oneFP : ℝ)) := by
      rw [div_mul_div_comm, div_le_div_iff₀ oneFP_pos (mul_pos oneFP_pos oneFP_pos)]
      nlinarith [oneFP_pos]
    exact hdiv.trans (mul_le_mul ha_lo hb_lo (by positivity) hx0)
  refine ⟨hlo, ?_⟩
  have hb_le1 : (b : ℝ) / (oneFP : ℝ) ≤ 1 := hb_lo.trans hy1
  have hdiff1 : x * (y - (b : ℝ) / (oneFP : ℝ)) ≤ eb / (oneFP : ℝ) := by
    calc x * (y - (b : ℝ) / (oneFP : ℝ))
        ≤ 1 * (eb / (oneFP : ℝ)) := mul_le_mul hx1 (by linarith) (by linarith) zero_le_one
      _ = eb / (oneFP : ℝ) := one_mul _
  have hdiff2 : ((b : ℝ) / (oneFP : ℝ)) * (x - (a : ℝ) / (oneFP : ℝ)) ≤ ea / (oneFP : ℝ) := by
    calc ((b : ℝ) / (oneFP : ℝ)) * (x - (a : ℝ) / (oneFP : ℝ))
        ≤ 1 * (ea / (oneFP : ℝ)) :=
          mul_le_mul hb_le1 (by linarith) (by linarith) zero_le_one
      _ = ea / (oneFP : ℝ) := one_mul _
  have hab_hi : ((a : ℝ) / (oneFP : ℝ)) * ((b : ℝ) / (oneFP : ℝ)) ≤
      (c : ℝ) / (oneFP : ℝ) + 1 / (oneFP : ℝ) := by
    have : ((c : ℝ) / (oneFP : ℝ) + 1 / (oneFP : ℝ)) = ((c + 1 : ℕ) : ℝ) / (oneFP : ℝ) := by
      push_cast; ring
    rw [this, div_mul_div_comm, div_le_div_iff₀ (mul_pos oneFP_pos oneFP_pos) oneFP_pos]
    nlinarith [oneFP_pos]
  have hid : x * y = ((a : ℝ) / (oneFP : ℝ)) * ((b : ℝ) / (oneFP : ℝ)) +
      x * (y - (b : ℝ) / (oneFP : ℝ)) +
      ((b : ℝ) / (oneFP : ℝ)) * (x - (a : ℝ) / (oneFP : ℝ)) := by ring
  have hsum_r : (c : ℝ) / (oneFP : ℝ) + (ea + eb + 1) / (oneFP : ℝ) =
      (c : ℝ) / (oneFP : ℝ) + 1 / (oneFP : ℝ) + eb / (oneFP : ℝ) + ea / (oneFP : ℝ) := by ring
  linarith

private lemma fp_div_term {p k : ℕ} {t e : ℝ} (hk : 1 ≤ k)
    (he : e ≤ 2 * (k : ℝ))
    (hlo : (p : ℝ) / (oneFP : ℝ) ≤ t)
    (hhi : t ≤ (p : ℝ) / (oneFP : ℝ) + e / (oneFP : ℝ)) :
    ((p / k : ℕ) : ℝ) / (oneFP : ℝ) ≤ t / (k : ℝ) ∧
      t / (k : ℝ) ≤ ((p / k : ℕ) : ℝ) / (oneFP : ℝ) + 3 / (oneFP : ℝ) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : ((p / k : ℕ) : ℝ) * (k : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self p k
  have h2 : (p : ℝ) < (((p / k + 1 : ℕ)) : ℝ) * (k : ℝ) := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  constructor
  · rw [le_div_iff₀ hkR]
    have : ((p / k : ℕ) : ℝ) / (oneFP : ℝ) * (k : ℝ) =
        (((p / k : ℕ) : ℝ) * (k : ℝ)) / (oneFP : ℝ) := by ring
    rw [this]
    exact (div_le_div_of_nonneg_right h1 oneFP_pos.le).trans hlo
  · have hp_div : (p : ℝ) / ((oneFP : ℝ) * (k : ℝ)) ≤
        ((p / k : ℕ) : ℝ) / (oneFP : ℝ) + 1 / (oneFP : ℝ) := by
      have : ((p / k : ℕ) : ℝ) / (oneFP : ℝ) + 1 / (oneFP : ℝ) =
          (((p / k + 1 : ℕ)) : ℝ) / (oneFP : ℝ) := by push_cast; ring
      rw [this, div_le_div_iff₀ (mul_pos oneFP_pos hkR) oneFP_pos]
      nlinarith [oneFP_pos]
    have he_div : (e / (oneFP : ℝ)) / (k : ℝ) ≤ 2 / (oneFP : ℝ) := by
      rw [div_div, div_le_div_iff₀ (mul_pos oneFP_pos hkR) oneFP_pos]
      nlinarith [oneFP_pos]
    have htd : t / (k : ℝ) ≤
        (p : ℝ) / ((oneFP : ℝ) * (k : ℝ)) + (e / (oneFP : ℝ)) / (k : ℝ) := by
      have := div_le_div_of_nonneg_right hhi hkR.le
      rwa [add_div, div_div] at this
    have h123 : 1 / (oneFP : ℝ) + 2 / (oneFP : ℝ) = 3 / (oneFP : ℝ) := by ring
    linarith

private lemma briggsChain_sound {L : ℝ} (st0 : BriggsState)
    (hr0 : oneFP ≤ st0.r) (hlh0 : st0.lo ≤ st0.hi)
    (hlo0 : (st0.lo : ℝ) / (oneFP : ℝ) + Real.log ((st0.r : ℝ) / (oneFP : ℝ)) ≤ L)
    (hhi0 : L ≤ (st0.hi : ℝ) / (oneFP : ℝ) + Real.log ((st0.r : ℝ) / (oneFP : ℝ))) :
    let stf := briggsChain st0
    oneFP ≤ stf.r ∧ stf.lo ≤ stf.hi ∧
      (stf.lo : ℝ) / (oneFP : ℝ) + Real.log ((stf.r : ℝ) / (oneFP : ℝ)) ≤ L ∧
      L ≤ (stf.hi : ℝ) / (oneFP : ℝ) + Real.log ((stf.r : ℝ) / (oneFP : ℝ)) := by
  obtain ⟨_, ⟨hB2_lo, hB2_hi⟩⟩ := cLn2_and_cB2_bounds
  obtain ⟨hB3_lo, hB3_hi⟩ := cB3_bounds
  obtain ⟨hB4_lo, hB4_hi⟩ := cB4_bounds
  obtain ⟨hB5_lo, hB5_hi⟩ := cB5_bounds
  obtain ⟨hB6_lo, hB6_hi⟩ := cB6_bounds
  have hb2_eq : ((2 : ℝ) ^ (2 : ℕ) / ((3 : ℕ) : ℝ)) = (4 / 3 : ℝ) := by norm_num
  have hb3_eq : ((2 : ℝ) ^ (3 : ℕ) / ((7 : ℕ) : ℝ)) = (8 / 7 : ℝ) := by norm_num
  have hb4_eq : ((2 : ℝ) ^ (4 : ℕ) / ((15 : ℕ) : ℝ)) = (16 / 15 : ℝ) := by norm_num
  have hb5_eq : ((2 : ℝ) ^ (5 : ℕ) / ((31 : ℕ) : ℝ)) = (32 / 31 : ℝ) := by norm_num
  have hb6_eq : ((2 : ℝ) ^ (6 : ℕ) / ((63 : ℕ) : ℝ)) = (64 / 63 : ℝ) := by norm_num
  dsimp only []
  rw [briggsChain_def]
  have h1 := briggsStep_sound st0 (m := 3) (k := 2) (cLo := cB2Lo) (cHi := cB2Hi)
    (by decide) (by decide) (by rwa [hb2_eq]) (by rwa [hb2_eq]) hr0 hlh0 (by decide) hlo0 hhi0
  have h2 := briggsStep_sound _ (m := 3) (k := 2) (cLo := cB2Lo) (cHi := cB2Hi)
    (by decide) (by decide) (by rwa [hb2_eq]) (by rwa [hb2_eq])
    h1.1 h1.2.1 (by decide) h1.2.2.1 h1.2.2.2
  have h3 := briggsStep_sound _ (m := 7) (k := 3) (cLo := cB3Lo) (cHi := cB3Hi)
    (by decide) (by decide) (by rwa [hb3_eq]) (by rwa [hb3_eq])
    h2.1 h2.2.1 (by decide) h2.2.2.1 h2.2.2.2
  have h4 := briggsStep_sound _ (m := 7) (k := 3) (cLo := cB3Lo) (cHi := cB3Hi)
    (by decide) (by decide) (by rwa [hb3_eq]) (by rwa [hb3_eq])
    h3.1 h3.2.1 (by decide) h3.2.2.1 h3.2.2.2
  have h5 := briggsStep_sound _ (m := 15) (k := 4) (cLo := cB4Lo) (cHi := cB4Hi)
    (by decide) (by decide) (by rwa [hb4_eq]) (by rwa [hb4_eq])
    h4.1 h4.2.1 (by decide) h4.2.2.1 h4.2.2.2
  have h6 := briggsStep_sound _ (m := 15) (k := 4) (cLo := cB4Lo) (cHi := cB4Hi)
    (by decide) (by decide) (by rwa [hb4_eq]) (by rwa [hb4_eq])
    h5.1 h5.2.1 (by decide) h5.2.2.1 h5.2.2.2
  have h7 := briggsStep_sound _ (m := 31) (k := 5) (cLo := cB5Lo) (cHi := cB5Hi)
    (by decide) (by decide) (by rwa [hb5_eq]) (by rwa [hb5_eq])
    h6.1 h6.2.1 (by decide) h6.2.2.1 h6.2.2.2
  have h8 := briggsStep_sound _ (m := 31) (k := 5) (cLo := cB5Lo) (cHi := cB5Hi)
    (by decide) (by decide) (by rwa [hb5_eq]) (by rwa [hb5_eq])
    h7.1 h7.2.1 (by decide) h7.2.2.1 h7.2.2.2
  have h9 := briggsStep_sound _ (m := 63) (k := 6) (cLo := cB6Lo) (cHi := cB6Hi)
    (by decide) (by decide) (by rwa [hb6_eq]) (by rwa [hb6_eq])
    h8.1 h8.2.1 (by decide) h8.2.2.1 h8.2.2.2
  exact briggsStep_sound _ (m := 63) (k := 6) (cLo := cB6Lo) (cHi := cB6Hi)
    (by decide) (by decide) (by rwa [hb6_eq]) (by rwa [hb6_eq])
    h9.1 h9.2.1 (by decide) h9.2.2.1 h9.2.2.2

private lemma atanhTaylor_sound {rf : ℕ} (hrf_ge : oneFP ≤ rf) (hrf_le : 63 * rf ≤ 64 * oneFP) :
    (atanhTaylor rf : ℝ) / (oneFP : ℝ) ≤ Real.log ((rf : ℝ) / (oneFP : ℝ)) ∧
      Real.log ((rf : ℝ) / (oneFP : ℝ)) ≤ ((atanhTaylor rf + 128 : ℕ) : ℝ) / (oneFP : ℝ) := by
  set num : ℕ := rf - oneFP
  set den : ℕ := rf + oneFP
  set t0 : ℕ := (num <<< 224) / den
  have hden_pos : 0 < den := by dsimp only [den]; have := oneFP_eq_pow; omega
  have hdenR_pos : (0 : ℝ) < den := by exact_mod_cast hden_pos
  set u : ℝ := (num : ℝ) / (den : ℝ)
  set t : ℝ := (t0 : ℝ) / (oneFP : ℝ)
  have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) hdenR_pos.le
  have hu127 : u ≤ 1 / 127 := by
    dsimp only [u]
    rw [div_le_div_iff₀ hdenR_pos (by norm_num)]
    have hnum_eq : (num : ℝ) = (rf : ℝ) - (oneFP : ℝ) := by
      dsimp only [num]; exact Nat.cast_sub hrf_ge
    have hden_eq : (den : ℝ) = (rf : ℝ) + (oneFP : ℝ) := by
      dsimp only [den]; push_cast; rfl
    have h63 : 63 * (rf : ℝ) ≤ 64 * (oneFP : ℝ) := by exact_mod_cast hrf_le
    rw [hnum_eq, hden_eq]
    linarith
  have ht0_eq : t0 = (num * oneFP) / den := by
    dsimp only [t0]; rw [Nat.shiftLeft_eq, ← oneFP_eq_pow]
  have ht_lo : t ≤ u := by
    dsimp only [t, u]
    rw [div_le_div_iff₀ oneFP_pos hdenR_pos]
    have : t0 * den ≤ num * oneFP := by rw [ht0_eq]; exact Nat.div_mul_le_self _ _
    have hR : (t0 : ℝ) * (den : ℝ) ≤ (num : ℝ) * (oneFP : ℝ) := by exact_mod_cast this
    linarith
  have ht_hi : u ≤ t + 1 / (oneFP : ℝ) := by
    have : num * oneFP < (t0 + 1) * den := by
      rw [ht0_eq]; exact (Nat.div_lt_iff_lt_mul hden_pos).mp (Nat.lt_succ_self _)
    have hR : (num : ℝ) * (oneFP : ℝ) < ((t0 + 1 : ℕ) : ℝ) * (den : ℝ) := by exact_mod_cast this
    have hsum : t + 1 / (oneFP : ℝ) = ((t0 + 1 : ℕ) : ℝ) / (oneFP : ℝ) := by
      dsimp only [t]; push_cast; ring
    rw [hsum]; dsimp only [u]
    rw [div_le_div_iff₀ hdenR_pos oneFP_pos]
    linarith
  have ht0_nn : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) oneFP_pos.le
  have ht127 : t ≤ 1 / 127 := ht_lo.trans hu127
  have ht1 : t ≤ 1 := ht127.trans (by norm_num)
  have ht_lt1 : t < 1 := ht127.trans_lt (by norm_num)
  have hu_lt1 : u < 1 := hu127.trans_lt (by norm_num)
  set t2 := (t0 * t0) >>> 224
  set p3 := (t0 * t2) >>> 224
  set p5 := (p3 * t2) >>> 224
  set p7 := (p5 * t2) >>> 224
  set p9 := (p7 * t2) >>> 224
  set p11 := (p9 * t2) >>> 224
  set p13 := (p11 * t2) >>> 224
  set p15 := (p13 * t2) >>> 224
  set p17 := (p15 * t2) >>> 224
  set p19 := (p17 * t2) >>> 224
  set p21 := (p19 * t2) >>> 224
  set p23 := (p21 * t2) >>> 224
  set p25 := (p23 * t2) >>> 224
  set p27 := (p25 * t2) >>> 224
  set p29 := (p27 * t2) >>> 224
  set p31 := (p29 * t2) >>> 224
  set p33 := (p31 * t2) >>> 224
  set sLo : ℕ := 2 * (t0 + p3 / 3 + p5 / 5 + p7 / 7 + p9 / 9 + p11 / 11 + p13 / 13 +
    p15 / 15 + p17 / 17 + p19 / 19 + p21 / 21 + p23 / 23 + p25 / 25 + p27 / 27 +
    p29 / 29 + p31 / 31 + p33 / 33)
  have hsLo_def : atanhTaylor rf = sLo := rfl
  rw [hsLo_def]
  have ht0_triv : (t0 : ℝ) / (oneFP : ℝ) ≤ t ∧ t ≤ (t0 : ℝ) / (oneFP : ℝ) + 0 / (oneFP : ℝ) :=
    ⟨le_rfl, by simp [t]⟩
  have hpow_le1 : ∀ k : ℕ, 0 ≤ t ^ k ∧ t ^ k ≤ 1 :=
    fun k ↦ ⟨pow_nonneg ht0_nn k, pow_le_one₀ ht0_nn ht1⟩
  have ht2 := fp_mul_bounds ht0_nn ht1 ht0_nn ht1 ht0_triv.1 ht0_triv.2 ht0_triv.1 ht0_triv.2
    le_rfl le_rfl
  rw [show t * t = t ^ 2 by ring, show (0 : ℝ) + 0 + 1 = 1 by norm_num] at ht2
  have hp3 := fp_mul_bounds ht0_nn ht1 (hpow_le1 2).1 (hpow_le1 2).2 ht0_triv.1 ht0_triv.2
    ht2.1 ht2.2 le_rfl zero_le_one
  rw [show t * t ^ 2 = t ^ 3 by ring, show (0 : ℝ) + 1 + 1 = 2 by norm_num] at hp3
  have hp5 := fp_mul_bounds (hpow_le1 3).1 (hpow_le1 3).2 (hpow_le1 2).1 (hpow_le1 2).2
    hp3.1 hp3.2 ht2.1 ht2.2 (by norm_num) zero_le_one
  rw [show t ^ 3 * t ^ 2 = t ^ 5 by ring, show (2 : ℝ) + 1 + 1 = 4 by norm_num] at hp5
  have hp7 := fp_mul_bounds (hpow_le1 5).1 (hpow_le1 5).2 (hpow_le1 2).1 (hpow_le1 2).2
    hp5.1 hp5.2 ht2.1 ht2.2 (by norm_num) zero_le_one
  rw [show t ^ 5 * t ^ 2 = t ^ 7 by ring, show (4 : ℝ) + 1 + 1 = 6 by norm_num] at hp7
  have hp9 := fp_mul_bounds (hpow_le1 7).1 (hpow_le1 7).2 (hpow_le1 2).1 (hpow_le1 2).2
    hp7.1 hp7.2 ht2.1 ht2.2 (by norm_num) zero_le_one
  rw [show t ^ 7 * t ^ 2 = t ^ 9 by ring, show (6 : ℝ) + 1 + 1 = 8 by norm_num] at hp9
  have hp11 := fp_mul_bounds (hpow_le1 9).1 (hpow_le1 9).2 (hpow_le1 2).1 (hpow_le1 2).2
    hp9.1 hp9.2 ht2.1 ht2.2 (by norm_num) zero_le_one
  rw [show t ^ 9 * t ^ 2 = t ^ 11 by ring, show (8 : ℝ) + 1 + 1 = 10 by norm_num] at hp11
  have hp13 := fp_mul_bounds (hpow_le1 11).1 (hpow_le1 11).2 (hpow_le1 2).1 (hpow_le1 2).2
    hp11.1 hp11.2 ht2.1 ht2.2 (by norm_num) zero_le_one
  rw [show t ^ 11 * t ^ 2 = t ^ 13 by ring, show (10 : ℝ) + 1 + 1 = 12 by norm_num] at hp13
  have hp15 := fp_mul_bounds (hpow_le1 13).1 (hpow_le1 13).2 (hpow_le1 2).1 (hpow_le1 2).2
    hp13.1 hp13.2 ht2.1 ht2.2 (by norm_num) zero_le_one
  rw [show t ^ 13 * t ^ 2 = t ^ 15 by ring, show (12 : ℝ) + 1 + 1 = 14 by norm_num] at hp15
  have hp17 := fp_mul_bounds (hpow_le1 15).1 (hpow_le1 15).2 (hpow_le1 2).1 (hpow_le1 2).2
    hp15.1 hp15.2 ht2.1 ht2.2 (by norm_num) zero_le_one
  rw [show t ^ 15 * t ^ 2 = t ^ 17 by ring, show (14 : ℝ) + 1 + 1 = 16 by norm_num] at hp17
  have hp19 := fp_mul_bounds (hpow_le1 17).1 (hpow_le1 17).2 (hpow_le1 2).1 (hpow_le1 2).2
    hp17.1 hp17.2 ht2.1 ht2.2 (by norm_num) zero_le_one
  rw [show t ^ 17 * t ^ 2 = t ^ 19 by ring, show (16 : ℝ) + 1 + 1 = 18 by norm_num] at hp19
  have hp21 := fp_mul_bounds (hpow_le1 19).1 (hpow_le1 19).2 (hpow_le1 2).1 (hpow_le1 2).2
    hp19.1 hp19.2 ht2.1 ht2.2 (by norm_num) zero_le_one
  rw [show t ^ 19 * t ^ 2 = t ^ 21 by ring, show (18 : ℝ) + 1 + 1 = 20 by norm_num] at hp21
  have hp23 := fp_mul_bounds (hpow_le1 21).1 (hpow_le1 21).2 (hpow_le1 2).1 (hpow_le1 2).2
    hp21.1 hp21.2 ht2.1 ht2.2 (by norm_num) zero_le_one
  rw [show t ^ 21 * t ^ 2 = t ^ 23 by ring, show (20 : ℝ) + 1 + 1 = 22 by norm_num] at hp23
  have hp25 := fp_mul_bounds (hpow_le1 23).1 (hpow_le1 23).2 (hpow_le1 2).1 (hpow_le1 2).2
    hp23.1 hp23.2 ht2.1 ht2.2 (by norm_num) zero_le_one
  rw [show t ^ 23 * t ^ 2 = t ^ 25 by ring, show (22 : ℝ) + 1 + 1 = 24 by norm_num] at hp25
  have hp27 := fp_mul_bounds (hpow_le1 25).1 (hpow_le1 25).2 (hpow_le1 2).1 (hpow_le1 2).2
    hp25.1 hp25.2 ht2.1 ht2.2 (by norm_num) zero_le_one
  rw [show t ^ 25 * t ^ 2 = t ^ 27 by ring, show (24 : ℝ) + 1 + 1 = 26 by norm_num] at hp27
  have hp29 := fp_mul_bounds (hpow_le1 27).1 (hpow_le1 27).2 (hpow_le1 2).1 (hpow_le1 2).2
    hp27.1 hp27.2 ht2.1 ht2.2 (by norm_num) zero_le_one
  rw [show t ^ 27 * t ^ 2 = t ^ 29 by ring, show (26 : ℝ) + 1 + 1 = 28 by norm_num] at hp29
  have hp31 := fp_mul_bounds (hpow_le1 29).1 (hpow_le1 29).2 (hpow_le1 2).1 (hpow_le1 2).2
    hp29.1 hp29.2 ht2.1 ht2.2 (by norm_num) zero_le_one
  rw [show t ^ 29 * t ^ 2 = t ^ 31 by ring, show (28 : ℝ) + 1 + 1 = 30 by norm_num] at hp31
  have hp33 := fp_mul_bounds (hpow_le1 31).1 (hpow_le1 31).2 (hpow_le1 2).1 (hpow_le1 2).2
    hp31.1 hp31.2 ht2.1 ht2.2 (by norm_num) zero_le_one
  rw [show t ^ 31 * t ^ 2 = t ^ 33 by ring, show (30 : ℝ) + 1 + 1 = 32 by norm_num] at hp33
  have hd3 := fp_div_term (k := 3) (by decide) (by norm_num) hp3.1 hp3.2
  have hd5 := fp_div_term (k := 5) (by decide) (by norm_num) hp5.1 hp5.2
  have hd7 := fp_div_term (k := 7) (by decide) (by norm_num) hp7.1 hp7.2
  have hd9 := fp_div_term (k := 9) (by decide) (by norm_num) hp9.1 hp9.2
  have hd11 := fp_div_term (k := 11) (by decide) (by norm_num) hp11.1 hp11.2
  have hd13 := fp_div_term (k := 13) (by decide) (by norm_num) hp13.1 hp13.2
  have hd15 := fp_div_term (k := 15) (by decide) (by norm_num) hp15.1 hp15.2
  have hd17 := fp_div_term (k := 17) (by decide) (by norm_num) hp17.1 hp17.2
  have hd19 := fp_div_term (k := 19) (by decide) (by norm_num) hp19.1 hp19.2
  have hd21 := fp_div_term (k := 21) (by decide) (by norm_num) hp21.1 hp21.2
  have hd23 := fp_div_term (k := 23) (by decide) (by norm_num) hp23.1 hp23.2
  have hd25 := fp_div_term (k := 25) (by decide) (by norm_num) hp25.1 hp25.2
  have hd27 := fp_div_term (k := 27) (by decide) (by norm_num) hp27.1 hp27.2
  have hd29 := fp_div_term (k := 29) (by decide) (by norm_num) hp29.1 hp29.2
  have hd31 := fp_div_term (k := 31) (by decide) (by norm_num) hp31.1 hp31.2
  have hd33 := fp_div_term (k := 33) (by decide) (by norm_num) hp33.1 hp33.2
  have hsum_range : ∑ i ∈ Finset.range 17, t ^ (2 * i + 1) / (2 * (i : ℝ) + 1) =
      t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 + t ^ 11 / 11 + t ^ 13 / 13 +
      t ^ 15 / 15 + t ^ 17 / 17 + t ^ 19 / 19 + t ^ 21 / 21 + t ^ 23 / 23 + t ^ 25 / 25 +
      t ^ 27 / 27 + t ^ 29 / 29 + t ^ 31 / 31 + t ^ 33 / 33 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have hsLo_cast : (sLo : ℝ) / (oneFP : ℝ) =
      2 * ((t0 : ℝ) / (oneFP : ℝ) + ((p3 / 3 : ℕ) : ℝ) / (oneFP : ℝ) +
        ((p5 / 5 : ℕ) : ℝ) / (oneFP : ℝ) + ((p7 / 7 : ℕ) : ℝ) / (oneFP : ℝ) +
        ((p9 / 9 : ℕ) : ℝ) / (oneFP : ℝ) + ((p11 / 11 : ℕ) : ℝ) / (oneFP : ℝ) +
        ((p13 / 13 : ℕ) : ℝ) / (oneFP : ℝ) + ((p15 / 15 : ℕ) : ℝ) / (oneFP : ℝ) +
        ((p17 / 17 : ℕ) : ℝ) / (oneFP : ℝ) + ((p19 / 19 : ℕ) : ℝ) / (oneFP : ℝ) +
        ((p21 / 21 : ℕ) : ℝ) / (oneFP : ℝ) + ((p23 / 23 : ℕ) : ℝ) / (oneFP : ℝ) +
        ((p25 / 25 : ℕ) : ℝ) / (oneFP : ℝ) + ((p27 / 27 : ℕ) : ℝ) / (oneFP : ℝ) +
        ((p29 / 29 : ℕ) : ℝ) / (oneFP : ℝ) + ((p31 / 31 : ℕ) : ℝ) / (oneFP : ℝ) +
        ((p33 / 33 : ℕ) : ℝ) / (oneFP : ℝ)) := by
    dsimp only [sLo]; push_cast; ring
  have hu_div_rf : (1 + u) / (1 - u) = (rf : ℝ) / (oneFP : ℝ) := by
    dsimp only [u]
    have hnum_eq : (num : ℝ) = (rf : ℝ) - (oneFP : ℝ) := by
      dsimp only [num]; exact Nat.cast_sub hrf_ge
    have hden_eq : (den : ℝ) = (rf : ℝ) + (oneFP : ℝ) := by dsimp only [den]; push_cast; rfl
    have hrf_nn : (0 : ℝ) ≤ rf := Nat.cast_nonneg rf
    have hden_ne : (rf : ℝ) + (oneFP : ℝ) ≠ 0 := by linarith only [oneFP_pos, hrf_nn]
    rw [hnum_eq, hden_eq]
    field_simp [hden_ne, oneFP_pos.ne']
    ring
  have ht_le_u_div : (1 + t) / (1 - t) ≤ (1 + u) / (1 - u) := by
    rw [div_le_div_iff₀ (by linarith only [ht_lt1]) (by linarith only [hu_lt1])]
    nlinarith only [ht_lo]
  constructor
  · have h1 := Real.sum_range_le_log_div ht0_nn ht_lt1 17
    have h2 : Real.log ((1 + t) / (1 - t)) ≤ Real.log ((rf : ℝ) / (oneFP : ℝ)) := by
      rw [← hu_div_rf]
      exact Real.log_le_log (div_pos (by linarith only [ht0_nn]) (by linarith only [ht_lt1]))
        ht_le_u_div
    rw [hsum_range] at h1
    linarith only [h1, h2, ht0_triv.1, hd3.1, hd5.1, hd7.1, hd9.1, hd11.1, hd13.1, hd15.1,
      hd17.1, hd19.1, hd21.1, hd23.1, hd25.1, hd27.1, hd29.1, hd31.1, hd33.1, hsLo_cast]
  · have h1 := Real.log_div_le_sum_range_add ht0_nn ht_lt1 17
    rw [hsum_range] at h1
    have hrem : 2 * (t ^ 35 / (1 - t ^ 2)) ≤ 1 / (oneFP : ℝ) := by
      have ht35 : t ^ 35 ≤ (1 / 127 : ℝ) ^ 35 := pow_le_pow_left₀ ht0_nn ht127 35
      have h1_t2 : (1 - (1 / 127 : ℝ) ^ 2) ≤ 1 - t ^ 2 := by
        have hp2 := pow_le_pow_left₀ ht0_nn ht127 2
        linarith only [hp2]
      have hdiv_t : t ^ 35 / (1 - t ^ 2) ≤ (1 / 127 : ℝ) ^ 35 / (1 - (1 / 127 : ℝ) ^ 2) :=
        div_le_div₀ (by positivity) ht35 (by norm_num) h1_t2
      have hnum_rem :
          2 * ((1 / 127 : ℝ) ^ 35 / (1 - (1 / 127 : ℝ) ^ 2)) ≤
            1 / (2 : ℝ) ^ (224 : ℕ) := by norm_num
      rw [oneFP_cast_eq]
      linarith only [hdiv_t, hnum_rem]
    have hgap_tu :
        Real.log ((rf : ℝ) / (oneFP : ℝ)) - Real.log ((1 + t) / (1 - t)) ≤
          3 / (oneFP : ℝ) := by
      have h1_u : 0 < 1 - u := by linarith only [hu_lt1]
      have h1_t : 0 < 1 - t := by linarith only [ht_lt1]
      have h1p_u : 0 < 1 + u := by linarith only [hu0]
      have h1p_t : 0 < 1 + t := by linarith only [ht0_nn]
      rw [← hu_div_rf, ← Real.log_div (div_pos h1p_u h1_u).ne' (div_pos h1p_t h1_t).ne']
      have hq : ((1 + u) / (1 - u)) / ((1 + t) / (1 - t)) =
          1 + 2 * (u - t) / ((1 - u) * (1 + t)) := by
        field_simp [h1_u.ne', h1p_t.ne', h1_t.ne']; ring
      have hpos_q : 0 < ((1 + u) / (1 - u)) / ((1 + t) / (1 - t)) :=
        div_pos (div_pos h1p_u h1_u) (div_pos h1p_t h1_t)
      have hlq := Real.log_le_sub_one_of_pos hpos_q
      rw [hq] at hlq ⊢
      have hden_lb : (126 / 127 : ℝ) ≤ (1 - u) * (1 + t) := by
        have h1u : (126 / 127 : ℝ) ≤ 1 - u := by linarith only [hu127]
        nlinarith only [h1u, ht0_nn]
      have hut : 2 * (u - t) ≤ 2 / (oneFP : ℝ) := by
        have h2f : 2 * (1 / (oneFP : ℝ)) = 2 / (oneFP : ℝ) := by ring
        linarith only [ht_hi, h2f]
      have hfrac : 2 * (u - t) / ((1 - u) * (1 + t)) ≤ (2 / (oneFP : ℝ)) / (126 / 127 : ℝ) :=
        div_le_div₀ (div_nonneg zero_le_two oneFP_pos.le) hut (by norm_num) hden_lb
      have h127 : (2 / (oneFP : ℝ)) / (126 / 127 : ℝ) ≤ 3 / (oneFP : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) oneFP_pos]
        have hc2 : (2 / (oneFP : ℝ)) * (oneFP : ℝ) = 2 := div_mul_cancel₀ 2 oneFP_pos.ne'
        linarith only [hc2, oneFP_pos]
      linarith only [hlq, hfrac, h127]
    have hcast128 : ((sLo + 128 : ℕ) : ℝ) / (oneFP : ℝ) =
        (sLo : ℝ) / (oneFP : ℝ) + 128 / (oneFP : ℝ) := by push_cast; ring
    have hd_sum :
        2 * (((p3 / 3 : ℕ) : ℝ) / (oneFP : ℝ) + ((p5 / 5 : ℕ) : ℝ) / (oneFP : ℝ) +
          ((p7 / 7 : ℕ) : ℝ) / (oneFP : ℝ) + ((p9 / 9 : ℕ) : ℝ) / (oneFP : ℝ) +
          ((p11 / 11 : ℕ) : ℝ) / (oneFP : ℝ) + ((p13 / 13 : ℕ) : ℝ) / (oneFP : ℝ) +
          ((p15 / 15 : ℕ) : ℝ) / (oneFP : ℝ) + ((p17 / 17 : ℕ) : ℝ) / (oneFP : ℝ) +
          ((p19 / 19 : ℕ) : ℝ) / (oneFP : ℝ) + ((p21 / 21 : ℕ) : ℝ) / (oneFP : ℝ) +
          ((p23 / 23 : ℕ) : ℝ) / (oneFP : ℝ) + ((p25 / 25 : ℕ) : ℝ) / (oneFP : ℝ) +
          ((p27 / 27 : ℕ) : ℝ) / (oneFP : ℝ) + ((p29 / 29 : ℕ) : ℝ) / (oneFP : ℝ) +
          ((p31 / 31 : ℕ) : ℝ) / (oneFP : ℝ) + ((p33 / 33 : ℕ) : ℝ) / (oneFP : ℝ)) +
          96 / (oneFP : ℝ) ≥
        2 * (t ^ ((3 : ℕ) : ℝ) / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 + t ^ 11 / 11 +
          t ^ 13 / 13 + t ^ 15 / 15 + t ^ 17 / 17 + t ^ 19 / 19 + t ^ 21 / 21 + t ^ 23 / 23 +
          t ^ 25 / 25 + t ^ 27 / 27 + t ^ 29 / 29 + t ^ 31 / 31 + t ^ 33 / 33) := by
      norm_num
      have h96 : 2 * (16 * (3 / (oneFP : ℝ))) = 96 / (oneFP : ℝ) := by ring
      have c3 := hd3.2; have c5 := hd5.2; have c7 := hd7.2; have c9 := hd9.2
      have c11 := hd11.2; have c13 := hd13.2; have c15 := hd15.2; have c17 := hd17.2
      have c19 := hd19.2; have c21 := hd21.2; have c23 := hd23.2; have c25 := hd25.2
      have c27 := hd27.2; have c29 := hd29.2; have c31 := hd31.2; have c33 := hd33.2
      norm_num at c3 c5 c7 c9 c11 c13 c15 c17 c19 c21 c23 c25 c27 c29 c31 c33
      linarith only [c3, c5, c7, c9, c11, c13, c15, c17, c19, c21, c23, c25, c27, c29, c31, c33,
        h96]
    norm_num at hd_sum
    have h100_le128 : 96 / (oneFP : ℝ) + 1 / (oneFP : ℝ) + 3 / (oneFP : ℝ) ≤
        128 / (oneFP : ℝ) := by
      rw [show 96 / (oneFP : ℝ) + 1 / (oneFP : ℝ) + 3 / (oneFP : ℝ) =
        100 / (oneFP : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) oneFP_pos.le
    linarith only [ht0_triv.2, hsLo_cast, h1, hrem, hgap_tu, hcast128, hd_sum, h100_le128]

/-- **Main Soundness Theorem for `fpLnBounds`**:
whenever `(fpLnBounds x).ok = true`, `oneFP ≤ x`, `(fpLnBounds x).lo ≤ (fpLnBounds x).hi`, and
`((fpLnBounds x).lo : ℝ) / oneFP ≤ Real.log (x / oneFP) ≤ ((fpLnBounds x).hi : ℝ) / oneFP`. -/
theorem fpLnBounds_sound {x : ℕ} (hok : (fpLnBounds x).ok = true) :
    oneFP ≤ x ∧ (fpLnBounds x).lo ≤ (fpLnBounds x).hi ∧
      ((fpLnBounds x).lo : ℝ) / (oneFP : ℝ) ≤ Real.log ((x : ℝ) / (oneFP : ℝ)) ∧
      Real.log ((x : ℝ) / (oneFP : ℝ)) ≤ ((fpLnBounds x).hi : ℝ) / (oneFP : ℝ) := by
  rw [fpLnBounds_def] at hok ⊢
  dsimp only [] at hok ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hr0_ge, _⟩, hx_lo⟩, hx_hi⟩, hrf_ge⟩, hrf_le⟩
  set sh : ℕ := bitLen (x >>> 224) - 1
  set r0 : ℕ := x >>> sh
  set st0 : BriggsState := { r := r0, lo := sh * cLn2Lo, hi := sh * cLn2Hi + 1 }
  set stf : BriggsState := briggsChain st0
  have hx_ge_oneFP : oneFP ≤ x := by
    have : r0 * 2 ^ sh ≤ x := by rwa [Nat.shiftLeft_eq] at hx_lo
    have hp : 1 ≤ 2 ^ sh := Nat.one_le_pow sh 2 (by decide)
    exact hr0_ge.trans ((le_mul_of_one_le_right (Nat.zero_le r0) hp).trans this)
  obtain ⟨⟨hLn2_lo, hLn2_hi⟩, _⟩ := cLn2_and_cB2_bounds
  have hst0 : oneFP ≤ st0.r ∧ st0.lo ≤ st0.hi ∧
      (st0.lo : ℝ) / (oneFP : ℝ) + Real.log ((st0.r : ℝ) / (oneFP : ℝ)) ≤
        Real.log ((x : ℝ) / (oneFP : ℝ)) ∧
      Real.log ((x : ℝ) / (oneFP : ℝ)) ≤
        (st0.hi : ℝ) / (oneFP : ℝ) + Real.log ((st0.r : ℝ) / (oneFP : ℝ)) := by
    have hcLn_le : cLn2Lo ≤ cLn2Hi := by decide
    have hlh0 : st0.lo ≤ st0.hi := by
      dsimp only [st0]; exact (Nat.mul_le_mul_left sh hcLn_le).trans (Nat.le_succ _)
    have hr0_pos : (0 : ℝ) < r0 := lt_of_lt_of_le oneFP_pos (by exact_mod_cast hr0_ge)
    have h2sh_pos : (0 : ℝ) < (2 : ℝ) ^ sh := pow_pos zero_lt_two sh
    have hx_loR : (r0 : ℝ) * (2 : ℝ) ^ sh ≤ (x : ℝ) := by
      rw [Nat.shiftLeft_eq] at hx_lo; exact_mod_cast hx_lo
    have hx_hiR : (x : ℝ) < ((r0 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ sh := by
      rw [Nat.shiftLeft_eq] at hx_hi; exact_mod_cast hx_hi
    refine ⟨hr0_ge, hlh0, ?_, ?_⟩
    · have hf1_pos : 0 < (r0 : ℝ) / (oneFP : ℝ) := div_pos hr0_pos oneFP_pos
      have hdiv : ((r0 : ℝ) / (oneFP : ℝ)) * (2 : ℝ) ^ sh ≤ (x : ℝ) / (oneFP : ℝ) := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hx_loR oneFP_pos.le
      have hl := Real.log_le_log (mul_pos hf1_pos h2sh_pos) hdiv
      rw [Real.log_mul hf1_pos.ne' h2sh_pos.ne', Real.log_pow] at hl
      have hmul : ((sh * cLn2Lo : ℕ) : ℝ) / (oneFP : ℝ) ≤ (sh : ℝ) * Real.log 2 := by
        rw [Nat.cast_mul, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hLn2_lo (Nat.cast_nonneg sh)
      dsimp only [st0]; linarith
    · have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le oneFP_pos (by exact_mod_cast hx_ge_oneFP)
      have hf1_pos : 0 < (r0 : ℝ) / (oneFP : ℝ) := div_pos hr0_pos oneFP_pos
      have hf2_pos : 0 < ((r0 + 1 : ℕ) : ℝ) / (r0 : ℝ) := div_pos (by positivity) hr0_pos
      have hdiv : (x : ℝ) / (oneFP : ℝ) ≤
          ((r0 : ℝ) / (oneFP : ℝ)) * (((r0 + 1 : ℕ) : ℝ) / (r0 : ℝ)) * (2 : ℝ) ^ sh := by
        have hrhs : ((r0 : ℝ) / (oneFP : ℝ)) * (((r0 + 1 : ℕ) : ℝ) / (r0 : ℝ)) * (2 : ℝ) ^ sh =
            (((r0 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ sh) / (oneFP : ℝ) := by
          field_simp [oneFP_pos.ne', hr0_pos.ne']
        rw [hrhs]; exact div_le_div_of_nonneg_right hx_hiR.le oneFP_pos.le
      have hl := Real.log_le_log (div_pos hx_pos oneFP_pos) hdiv
      rw [Real.log_mul (mul_pos hf1_pos hf2_pos).ne' h2sh_pos.ne',
        Real.log_mul hf1_pos.ne' hf2_pos.ne', Real.log_pow] at hl
      have hmul : (sh : ℝ) * Real.log 2 ≤ ((sh * cLn2Hi : ℕ) : ℝ) / (oneFP : ℝ) := by
        rw [Nat.cast_mul, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hLn2_hi (Nat.cast_nonneg sh)
      have hstep := log_add_one_div_le hr0_ge
      have hcast : ((sh * cLn2Hi + 1 : ℕ) : ℝ) / (oneFP : ℝ) =
          ((sh * cLn2Hi : ℕ) : ℝ) / (oneFP : ℝ) + 1 / (oneFP : ℝ) := by push_cast; ring
      dsimp only [st0]; linarith
  have hstf := briggsChain_sound st0 hst0.1 hst0.2.1 hst0.2.2.1 hst0.2.2.2
  change oneFP ≤ stf.r ∧ stf.lo ≤ stf.hi ∧
    (stf.lo : ℝ) / (oneFP : ℝ) + Real.log ((stf.r : ℝ) / (oneFP : ℝ)) ≤ _ ∧
    _ ≤ (stf.hi : ℝ) / (oneFP : ℝ) + Real.log ((stf.r : ℝ) / (oneFP : ℝ)) at hstf
  obtain ⟨hlog_rf_lo, hlog_rf_hi⟩ := atanhTaylor_sound hrf_ge hrf_le
  set sLo := atanhTaylor stf.r
  have hlo_tot : ((sLo + stf.lo : ℕ) : ℝ) / (oneFP : ℝ) =
      (stf.lo : ℝ) / (oneFP : ℝ) + (sLo : ℝ) / (oneFP : ℝ) := by push_cast; ring
  have hhi_tot : ((sLo + 128 + stf.hi : ℕ) : ℝ) / (oneFP : ℝ) =
      (stf.hi : ℝ) / (oneFP : ℝ) + ((sLo + 128 : ℕ) : ℝ) / (oneFP : ℝ) := by push_cast; ring
  exact ⟨hx_ge_oneFP, by have := hstf.2.1; omega,
    by linarith [hstf.2.2.1, hlog_rf_lo, hlo_tot],
    by linarith [hstf.2.2.2, hlog_rf_hi, hhi_tot]⟩



end Papers.arxiv_2406_06191
