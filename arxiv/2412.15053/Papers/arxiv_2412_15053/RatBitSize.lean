module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Joseph S. B.
   Mitchell, Saeed Odak, Valentin Polishchuk, Thomas Shermer, "Contiguous Boundary Guarding",
   arXiv:2412.15053, https://arxiv.org/abs/2412.15053. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15053.RatGreedy
import Mathlib.Data.Nat.Size
import Mathlib.Tactic

/-!
# Projective Degree-1 Rational Bit-Size Bounds for Greedy Iteration

This module bounds the bit-length growth of intermediate rational boundary parameters produced by
iterating `ratFarthestCCW`. Because every candidate guard in `ratCandGuards verts t` is either
constant in `t` or a projective degree-1 (Möbius) function of the fractional part `t - ⌊t⌋`,
each greedy step `t ↦ ratFarthestCCW verts t` increases the reduced denominator bit-length
additively by at most `120 * ratMaxCoordSize verts + 120`, preventing exponential bit-length blowup
across all `n + 1` iterations of `ratGreedyGuardCount`.

## Main definitions

* `ratCoordSize`: binary bit-length `max q.num.natAbs.size q.den.size` of a rational number.
* `ratMaxCoordSize`: maximum coordinate bit-length across all polygon vertices (at least `1`).

## Main results

* `ratCoordSize_add_le`: additive bit-length bound for rational addition.
* `rat_add_int_den`: shifting a rational by an integer preserves its reduced denominator.
* `ratFarthestCCW_den_size_le`: additive denominator bit-length growth per CCW greedy step.
-/

public section

namespace Papers.arxiv_2412_15053

/-- Binary bit-length bound `max q.num.natAbs.size q.den.size` for a rational coordinate. -/
@[expose] def ratCoordSize (q : ℚ) : ℕ := max q.num.natAbs.size q.den.size

theorem ratCoordSize_eq (q : ℚ) : ratCoordSize q = max q.num.natAbs.size q.den.size := (rfl)

/-- Maximum coordinate bit-length across all vertices in `verts` (at least `1`). -/
@[expose] def ratMaxCoordSize (verts : List RatPt) : ℕ :=
  (verts.map fun p => max (ratCoordSize p.1) (ratCoordSize p.2)).foldl max 1

private theorem nat_size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [Nat.size_le]
  calc a * b < 2 ^ a.size * 2 ^ b.size :=
        Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)
    _ = 2 ^ (a.size + b.size) := (pow_add 2 a.size b.size).symm

private theorem nat_size_add_le (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  rw [Nat.size_le]
  have ha : a < 2 ^ max a.size b.size :=
    lt_of_lt_of_le (Nat.lt_size_self a) (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have hb : b < 2 ^ max a.size b.size :=
    lt_of_lt_of_le (Nat.lt_size_self b) (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  rw [pow_succ]; omega

private theorem int_natAbs_size_mul_le (a b : ℤ) :
    (a * b).natAbs.size ≤ a.natAbs.size + b.natAbs.size := by
  rw [Int.natAbs_mul]; exact nat_size_mul_le _ _

private theorem int_natAbs_size_add_le (a b : ℤ) :
    (a + b).natAbs.size ≤ max a.natAbs.size b.natAbs.size + 1 := by
  exact (Nat.size_le_size (Int.natAbs_add_le a b)).trans (nat_size_add_le _ _)

theorem rat_den_size_le_of_eq_divInt {q : ℚ} {N D : ℤ} (hD : D ≠ 0)
    (hq : q = (N : ℚ) / (D : ℚ)) : q.den.size ≤ D.natAbs.size := by
  have hDR : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD
  have hmul : q * (D : ℚ) = (N : ℚ) := (eq_div_iff hDR).mp hq
  have hqeq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
  have hqd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hcrossQ : (q.num : ℚ) * (D : ℚ) = (N : ℚ) * (q.den : ℚ) := by
    rw [← hqeq] at hmul
    calc (q.num : ℚ) * (D : ℚ)
        = ((q.num : ℚ) / (q.den : ℚ) * (D : ℚ)) * (q.den : ℚ) := by
          rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hqd_ne]
      _ = (N : ℚ) * (q.den : ℚ) := by rw [hmul]
  have hcrossZ : q.num * D = N * (q.den : ℤ) := by exact_mod_cast hcrossQ
  have hdvd_mul : q.den ∣ q.num.natAbs * D.natAbs := by
    rw [← Int.natAbs_mul, hcrossZ, Int.natAbs_mul, Int.natAbs_natCast]
    exact dvd_mul_left _ _
  have hdvd : q.den ∣ D.natAbs := q.reduced.symm.dvd_of_dvd_mul_left hdvd_mul
  exact Nat.size_le_size (Nat.le_of_dvd (Int.natAbs_pos.mpr hD) hdvd)

theorem rat_num_size_le_of_eq_divInt {q : ℚ} {N D : ℤ} (hD : D ≠ 0)
    (hq : q = (N : ℚ) / (D : ℚ)) : q.num.natAbs.size ≤ N.natAbs.size := by
  by_cases hN : N = 0
  · subst hN; simp [hq]
  have hDR : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD
  have hmul : q * (D : ℚ) = (N : ℚ) := (eq_div_iff hDR).mp hq
  have hqeq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
  have hqd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hcrossQ : (q.num : ℚ) * (D : ℚ) = (N : ℚ) * (q.den : ℚ) := by
    rw [← hqeq] at hmul
    calc (q.num : ℚ) * (D : ℚ)
        = ((q.num : ℚ) / (q.den : ℚ) * (D : ℚ)) * (q.den : ℚ) := by
          rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hqd_ne]
      _ = (N : ℚ) * (q.den : ℚ) := by rw [hmul]
  have hcrossZ : q.num * D = N * (q.den : ℤ) := by exact_mod_cast hcrossQ
  have hdvd_mul : q.num.natAbs ∣ N.natAbs * q.den := by
    rw [← Int.natAbs_natCast q.den, ← Int.natAbs_mul, ← hcrossZ, Int.natAbs_mul]
    exact dvd_mul_right _ _
  have hdvd : q.num.natAbs ∣ N.natAbs := q.reduced.dvd_of_dvd_mul_right hdvd_mul
  exact Nat.size_le_size (Nat.le_of_dvd (Int.natAbs_pos.mpr hN) hdvd)

private theorem ratCoordSize_pos (q : ℚ) : 1 ≤ ratCoordSize q := by
  unfold ratCoordSize
  have : 1 ≤ q.den.size := by
    have hp : 0 < q.den := q.den_pos
    by_cases h : q.den.size = 0
    · exfalso; have := Nat.size_eq_zero.mp h; omega
    · omega
  exact le_trans this (le_max_right _ _)

theorem ratCoordSize_add_le (a b : ℚ) :
    ratCoordSize (a + b) ≤ ratCoordSize a + ratCoordSize b + 1 := by
  have hD : ((a.den : ℤ) * (b.den : ℤ)) ≠ 0 := by positivity
  have hq : a + b = (((a.num * (b.den : ℤ) + b.num * (a.den : ℤ)) : ℤ) : ℚ) /
      ((((a.den : ℤ) * (b.den : ℤ)) : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
    have ha : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hb : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    push_cast; field_simp [ha, hb]
  have hnum := (rat_num_size_le_of_eq_divInt hD hq).trans (int_natAbs_size_add_le _ _)
  have h1 := int_natAbs_size_mul_le a.num (b.den : ℤ)
  have h2 := int_natAbs_size_mul_le b.num (a.den : ℤ)
  have hden := (rat_den_size_le_of_eq_divInt hD hq).trans
    (int_natAbs_size_mul_le (a.den : ℤ) (b.den : ℤ))
  simp only [Int.natAbs_natCast] at h1 h2 hden
  unfold ratCoordSize at *; omega

private theorem ratCoordSize_sub_le (a b : ℚ) :
    ratCoordSize (a - b) ≤ ratCoordSize a + ratCoordSize b + 1 := by
  rw [sub_eq_add_neg]
  have hneg : ratCoordSize (-b) = ratCoordSize b := by
    unfold ratCoordSize; simp
  rw [← hneg]; exact ratCoordSize_add_le a (-b)

private theorem ratCoordSize_mul_le (a b : ℚ) :
    ratCoordSize (a * b) ≤ ratCoordSize a + ratCoordSize b := by
  have hD : ((a.den : ℤ) * (b.den : ℤ)) ≠ 0 := by positivity
  have hq : a * b = (((a.num * b.num) : ℤ) : ℚ) /
      ((((a.den : ℤ) * (b.den : ℤ)) : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
    push_cast; ring
  have hnum := (rat_num_size_le_of_eq_divInt hD hq).trans (int_natAbs_size_mul_le a.num b.num)
  have hden := (rat_den_size_le_of_eq_divInt hD hq).trans
    (int_natAbs_size_mul_le (a.den : ℤ) (b.den : ℤ))
  simp only [Int.natAbs_natCast] at hden
  unfold ratCoordSize at *; omega

private theorem ratCoordSize_div_le (a b : ℚ) :
    ratCoordSize (a / b) ≤ ratCoordSize a + ratCoordSize b := by
  by_cases hb : b = 0
  · subst hb; simp only [div_zero]
    have h0 : ratCoordSize 0 = 1 := by decide
    have ha := ratCoordSize_pos a
    omega
  have hbn : b.num ≠ 0 := Rat.num_ne_zero.mpr hb
  have hD : ((a.den : ℤ) * b.num) ≠ 0 := mul_ne_zero (by positivity) hbn
  have hq : a / b = (((a.num * (b.den : ℤ)) : ℤ) : ℚ) /
      ((((a.den : ℤ) * b.num) : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
    have ha : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hbd : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    have hbnQ : (b.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hbn
    push_cast; field_simp [ha, hbd, hbnQ]
  have hnum := (rat_num_size_le_of_eq_divInt hD hq).trans
    (int_natAbs_size_mul_le a.num (b.den : ℤ))
  have hden := (rat_den_size_le_of_eq_divInt hD hq).trans
    (int_natAbs_size_mul_le (a.den : ℤ) b.num)
  simp only [Int.natAbs_natCast] at hnum hden
  unfold ratCoordSize at *; omega

theorem rat_add_int_den (k : ℤ) (s : ℚ) : ((k : ℚ) + s).den = s.den := by
  have hq : (k : ℚ) + s =
      (((k * (s.den : ℤ) + s.num) : ℤ) : ℚ) / ((s.den : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den s]
    have hs : (s.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_nz
    push_cast; field_simp [hs]
  have hd1 : ((k : ℚ) + s).den ∣ s.den := by
    have hDR : ((s.den : ℤ) : ℚ) ≠ 0 := by positivity
    have hmul := (eq_div_iff hDR).mp hq
    have hqeq := Rat.num_div_den ((k : ℚ) + s)
    have hqd_ne : (((k : ℚ) + s).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ((k : ℚ) + s).den_nz
    have hcrossQ : (((k : ℚ) + s).num : ℚ) * (s.den : ℚ) =
        ((k * (s.den : ℤ) + s.num : ℤ) : ℚ) * (((k : ℚ) + s).den : ℚ) := by
      rw [← hqeq] at hmul
      calc (((k : ℚ) + s).num : ℚ) * (s.den : ℚ)
          = ((((k : ℚ) + s).num : ℚ) / (((k : ℚ) + s).den : ℚ) * (s.den : ℚ)) *
              (((k : ℚ) + s).den : ℚ) := by
            rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hqd_ne]
        _ = ((k * (s.den : ℤ) + s.num : ℤ) : ℚ) * (((k : ℚ) + s).den : ℚ) := by
            have := congrArg (· * (((k : ℚ) + s).den : ℚ)) hmul
            simpa only [Int.cast_natCast] using this
    have hcrossZ : ((k : ℚ) + s).num * (s.den : ℤ) =
        (k * (s.den : ℤ) + s.num) * (((k : ℚ) + s).den : ℤ) := by exact_mod_cast hcrossQ
    have hdvd_mul : ((k : ℚ) + s).den ∣ ((k : ℚ) + s).num.natAbs * s.den := by
      rw [← Int.natAbs_natCast s.den, ← Int.natAbs_mul, hcrossZ, Int.natAbs_mul,
        Int.natAbs_natCast]
      exact dvd_mul_left _ _
    exact ((k : ℚ) + s).reduced.symm.dvd_of_dvd_mul_left hdvd_mul
  have hd2 : s.den ∣ ((k : ℚ) + s).den := by
    have hs_eq : s = ((-k : ℤ) : ℚ) + ((k : ℚ) + s) := by push_cast; ring
    have hq2 : s = (((-k * (((k : ℚ) + s).den : ℤ) + ((k : ℚ) + s).num) : ℤ) : ℚ) /
        ((((k : ℚ) + s).den : ℤ) : ℚ) := by
      conv_lhs => rw [hs_eq, ← Rat.num_div_den ((k : ℚ) + s)]
      have hqd : (((k : ℚ) + s).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ((k : ℚ) + s).den_nz
      push_cast; field_simp [hqd]
    have hDR : ((((k : ℚ) + s).den : ℤ) : ℚ) ≠ 0 := by positivity
    have hmul := (eq_div_iff hDR).mp hq2
    have hqeq := Rat.num_div_den s
    have hsd : (s.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_nz
    have hcrossQ : (s.num : ℚ) * (((k : ℚ) + s).den : ℚ) =
        ((-k * (((k : ℚ) + s).den : ℤ) + ((k : ℚ) + s).num : ℤ) : ℚ) * (s.den : ℚ) := by
      have hmul' : (s.num : ℚ) / (s.den : ℚ) * (((k : ℚ) + s).den : ℚ) =
          ((-k * (((k : ℚ) + s).den : ℤ) + ((k : ℚ) + s).num : ℤ) : ℚ) := by
        rw [hqeq]; simpa only [Int.cast_natCast] using hmul
      calc (s.num : ℚ) * (((k : ℚ) + s).den : ℚ)
          = ((s.num : ℚ) / (s.den : ℚ) * (((k : ℚ) + s).den : ℚ)) * (s.den : ℚ) := by
            rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hsd]
        _ = ((-k * (((k : ℚ) + s).den : ℤ) + ((k : ℚ) + s).num : ℤ) : ℚ) *
              (s.den : ℚ) := by
            rw [hmul']
    have hcrossZ : s.num * (((k : ℚ) + s).den : ℤ) =
        (-k * (((k : ℚ) + s).den : ℤ) + ((k : ℚ) + s).num) * (s.den : ℤ) := by
      exact_mod_cast hcrossQ
    have hdvd_mul : s.den ∣ s.num.natAbs * ((k : ℚ) + s).den := by
      rw [← Int.natAbs_natCast ((k : ℚ) + s).den, ← Int.natAbs_mul, hcrossZ, Int.natAbs_mul,
        Int.natAbs_natCast]
      exact dvd_mul_left _ _
    exact s.reduced.symm.dvd_of_dvd_mul_left hdvd_mul
  exact Nat.dvd_antisymm hd1 hd2

/-- Projective degree-1 Möbius denominator bound: for `f ∈ [0, 1]` and `c * f + d ≠ 0`,
the reduced denominator of `(a * f + b) / (c * f + d)` grows additively by
`ratCoordSize a + ratCoordSize b + ratCoordSize c + ratCoordSize d + 1`. -/
private theorem rat_mobius_den_size_le {a b c d f : ℚ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    (hden : c * f + d ≠ 0) :
    ((a * f + b) / (c * f + d)).den.size ≤
      f.den.size + ratCoordSize a + ratCoordSize b + ratCoordSize c + ratCoordSize d + 1 := by
  set K : ℤ := (a.den : ℤ) * (b.den : ℤ) * (c.den : ℤ) * (d.den : ℤ)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  set N : ℤ := a.num * (b.den : ℤ) * (c.den : ℤ) * (d.den : ℤ) * f.num +
    b.num * (a.den : ℤ) * (c.den : ℤ) * (d.den : ℤ) * (f.den : ℤ)
  set D : ℤ := c.num * (a.den : ℤ) * (b.den : ℤ) * (d.den : ℤ) * f.num +
    d.num * (a.den : ℤ) * (b.den : ℤ) * (c.den : ℤ) * (f.den : ℤ)
  have hD_eq : (D : ℚ) = (K : ℚ) * (f.den : ℚ) * (c * f + d) := by
    conv_rhs => rhs; rw [← Rat.num_div_den c, ← Rat.num_div_den d, ← Rat.num_div_den f]
    have hc : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
    have hd : (d.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.den_nz
    have hf : (f.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr f.den_nz
    dsimp only [D, K]; push_cast; field_simp [hc, hd, hf]
  have hN_eq : (N : ℚ) = (K : ℚ) * (f.den : ℚ) * (a * f + b) := by
    conv_rhs => rhs; rw [← Rat.num_div_den a, ← Rat.num_div_den b, ← Rat.num_div_den f]
    have ha : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hb : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    have hf : (f.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr f.den_nz
    dsimp only [N, K]; push_cast; field_simp [ha, hb, hf]
  have hD_ne : D ≠ 0 := by
    intro h0
    have : (K : ℚ) * (f.den : ℚ) * (c * f + d) = 0 := by rw [← hD_eq, h0, Int.cast_zero]
    have hKf : (K : ℚ) * (f.den : ℚ) ≠ 0 := by positivity
    exact hden ((mul_eq_zero.mp this).resolve_left hKf)
  have hq : (a * f + b) / (c * f + d) = (N : ℚ) / (D : ℚ) := by
    rw [hN_eq, hD_eq]
    have hKf : (K : ℚ) * (f.den : ℚ) ≠ 0 := by positivity
    exact (mul_div_mul_left _ _ hKf).symm
  have hfn_le : f.num.natAbs ≤ f.den := by
    have h1 : (f.num : ℚ) ≤ (f.den : ℚ) := by
      have := mul_le_mul_of_nonneg_right hf1 (show (0 : ℚ) ≤ (f.den : ℚ) by positivity)
      rwa [Rat.mul_den_eq_num, one_mul] at this
    have h0 : 0 ≤ f.num := Rat.num_nonneg.mpr hf0
    have h1Z : f.num ≤ (f.den : ℤ) := by exact_mod_cast h1
    omega
  have hfn_sz : f.num.natAbs.size ≤ f.den.size := Nat.size_le_size hfn_le
  have hD_sz := (rat_den_size_le_of_eq_divInt hD_ne hq).trans (int_natAbs_size_add_le _ _)
  have ht1 : (c.num * (a.den : ℤ) * (b.den : ℤ) * (d.den : ℤ) * f.num).natAbs.size ≤
      f.den.size + ratCoordSize a + ratCoordSize b + ratCoordSize c + ratCoordSize d := by
    have h1 := int_natAbs_size_mul_le (c.num * (a.den : ℤ) * (b.den : ℤ) * (d.den : ℤ)) f.num
    have h2 := int_natAbs_size_mul_le (c.num * (a.den : ℤ) * (b.den : ℤ)) (d.den : ℤ)
    have h3 := int_natAbs_size_mul_le (c.num * (a.den : ℤ)) (b.den : ℤ)
    have h4 := int_natAbs_size_mul_le c.num (a.den : ℤ)
    simp only [Int.natAbs_natCast] at h2 h3 h4
    unfold ratCoordSize at *; omega
  have ht2 : (d.num * (a.den : ℤ) * (b.den : ℤ) * (c.den : ℤ) * (f.den : ℤ)).natAbs.size ≤
      f.den.size + ratCoordSize a + ratCoordSize b + ratCoordSize c + ratCoordSize d := by
    have h1 := int_natAbs_size_mul_le
      (d.num * (a.den : ℤ) * (b.den : ℤ) * (c.den : ℤ)) (f.den : ℤ)
    have h2 := int_natAbs_size_mul_le (d.num * (a.den : ℤ) * (b.den : ℤ)) (c.den : ℤ)
    have h3 := int_natAbs_size_mul_le (d.num * (a.den : ℤ)) (b.den : ℤ)
    have h4 := int_natAbs_size_mul_le d.num (a.den : ℤ)
    simp only [Int.natAbs_natCast] at h1 h2 h3 h4
    unfold ratCoordSize at *; omega
  omega

theorem ratMaxCoordSize_ge {verts : List RatPt} {p : RatPt} (hp : p ∈ verts) :
    ratCoordSize p.1 ≤ ratMaxCoordSize verts ∧ ratCoordSize p.2 ≤ ratMaxCoordSize verts := by
  have hfold : ∀ (l : List ℕ) (init : ℕ),
      init ≤ l.foldl max init ∧ ∀ x ∈ l, x ≤ l.foldl max init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons a rest ih =>
      intro init; dsimp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max init a)
      refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hr
      · exact le_trans (le_max_right _ _) h1
      · exact h2 x hr
  have hle := (hfold (verts.map fun v => max (ratCoordSize v.1) (ratCoordSize v.2)) 1).2
    (max (ratCoordSize p.1) (ratCoordSize p.2)) (List.mem_map_of_mem hp)
  exact ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle⟩

theorem ratMaxCoordSize_pos (verts : List RatPt) : 1 ≤ ratMaxCoordSize verts := by
  have hfold : ∀ (l : List ℕ) (init : ℕ), init ≤ l.foldl max init := by
    intro l; induction l with
    | nil => intro init; exact le_rfl
    | cons a rest ih => intro init; exact le_trans (le_max_left _ _) (ih (max init a))
  exact hfold _ 1

theorem ratMaxCoordSize_le_of_forall {verts : List RatPt} {B : ℕ} (hB : 1 ≤ B)
    (h : ∀ p ∈ verts, ratCoordSize p.1 ≤ B ∧ ratCoordSize p.2 ≤ B) :
    ratMaxCoordSize verts ≤ B := by
  have hfold : ∀ (l : List ℕ) (init : ℕ), init ≤ B → (∀ x ∈ l, x ≤ B) →
      l.foldl max init ≤ B := by
    intro l; induction l with
    | nil => intro init hi _; exact hi
    | cons a rest ih =>
      intro init hi hall
      exact ih (max init a) (max_le hi (hall a List.mem_cons_self))
        fun x hx => hall x (List.mem_cons_of_mem _ hx)
  refine hfold _ 1 hB fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  exact max_le (h p hp).1 (h p hp).2

private theorem ratCoordSize_cross_le {p q : RatPt} {B₁ B₂ : ℕ}
    (hp1 : ratCoordSize p.1 ≤ B₁) (hp2 : ratCoordSize p.2 ≤ B₁)
    (hq1 : ratCoordSize q.1 ≤ B₂) (hq2 : ratCoordSize q.2 ≤ B₂) :
    ratCoordSize (ratCross p q) ≤ 2 * (B₁ + B₂) + 1 := by
  simp only [ratCross_apply]
  have hsub := ratCoordSize_sub_le (p.1 * q.2) (p.2 * q.1)
  have hm1 := ratCoordSize_mul_le p.1 q.2
  have hm2 := ratCoordSize_mul_le p.2 q.1
  omega

private theorem rat_ray_const_den_size_le {r g a b : RatPt} {M B : ℕ}
    (hr1 : ratCoordSize r.1 ≤ M) (hr2 : ratCoordSize r.2 ≤ M)
    (hba1 : ratCoordSize (ratSub b a).1 ≤ 2 * M + 1)
    (hba2 : ratCoordSize (ratSub b a).2 ≤ 2 * M + 1)
    (hra1 : ratCoordSize (ratSub r a).1 ≤ 2 * M + 1)
    (hra2 : ratCoordSize (ratSub r a).2 ≤ 2 * M + 1)
    (hg1 : ratCoordSize g.1 ≤ B) (hg2 : ratCoordSize g.2 ≤ B) :
    (ratCross (ratSub r g) (ratSub g a) / ratCross (ratSub r g) (ratSub b a)).den.size ≤
      4 * B + 12 * M + 10 := by
  have hs_rew : ratCross (ratSub r g) (ratSub g a) / ratCross (ratSub r g) (ratSub b a) =
      ratCross (ratSub r g) (ratSub r a) / ratCross (ratSub r g) (ratSub b a) := by
    congr 1; simp only [ratCross_apply, ratSub_apply]; ring
  rw [hs_rew]
  have hrg1 : ratCoordSize (ratSub r g).1 ≤ M + B + 1 :=
    (ratCoordSize_sub_le r.1 g.1).trans (by omega)
  have hrg2 : ratCoordSize (ratSub r g).2 ≤ M + B + 1 :=
    (ratCoordSize_sub_le r.2 g.2).trans (by omega)
  have hnum := ratCoordSize_cross_le hrg1 hrg2 hra1 hra2
  have hden := ratCoordSize_cross_le hrg1 hrg2 hba1 hba2
  have hdiv := ratCoordSize_div_le (ratCross (ratSub r g) (ratSub r a))
    (ratCross (ratSub r g) (ratSub b a))
  have hle_den : (ratCross (ratSub r g) (ratSub r a) /
      ratCross (ratSub r g) (ratSub b a)).den.size ≤
      ratCoordSize (ratCross (ratSub r g) (ratSub r a) /
        ratCross (ratSub r g) (ratSub b a)) := le_max_right _ _
  omega

private theorem rat_cross_linear (u1 u0 v1 v0 x y f : ℚ) :
    (u1 * f + u0) * y - (v1 * f + v0) * x =
      (u1 * y - v1 * x) * f + (u0 * y - v0 * x) := by ring

private theorem nat_four_add_le {x a b c d M B : ℕ}
    (ha : a ≤ 2 * ((2 * B + M + 1) + (2 * M + 1)) + 1)
    (hb : b ≤ 2 * ((2 * B + M + 1) + (2 * M + 1)) + 1)
    (hc : c ≤ 2 * ((2 * B + M + 1) + (2 * M + 1)) + 1)
    (hd : d ≤ 2 * ((2 * B + M + 1) + (2 * M + 1)) + 1) :
    x + a + b + c + d + 1 ≤ x + 16 * B + 24 * M + 21 := by omega

private theorem rat_ray_mobius_den_size_le {r g a b : RatPt}
    {px1 px0 py1 py0 w1 w0 f : ℚ} {M B : ℕ}
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    (hden0 : ratCross (ratSub r g) (ratSub b a) ≠ 0)
    (hW_ne : w1 * f + w0 ≠ 0)
    (hg_eq : g = ((px1 * f + px0) / (w1 * f + w0), (py1 * f + py0) / (w1 * f + w0)))
    (hr1 : ratCoordSize r.1 ≤ M) (hr2 : ratCoordSize r.2 ≤ M)
    (hba1 : ratCoordSize (ratSub b a).1 ≤ 2 * M + 1)
    (hba2 : ratCoordSize (ratSub b a).2 ≤ 2 * M + 1)
    (hra1 : ratCoordSize (ratSub r a).1 ≤ 2 * M + 1)
    (hra2 : ratCoordSize (ratSub r a).2 ≤ 2 * M + 1)
    (hpx1 : ratCoordSize px1 ≤ B) (hpx0 : ratCoordSize px0 ≤ B)
    (hpy1 : ratCoordSize py1 ≤ B) (hpy0 : ratCoordSize py0 ≤ B)
    (hw1 : ratCoordSize w1 ≤ B) (hw0 : ratCoordSize w0 ≤ B) :
    (ratCross (ratSub r g) (ratSub g a) / ratCross (ratSub r g) (ratSub b a)).den.size ≤
      f.den.size + 16 * B + 24 * M + 21 := by
  have hs_rew : ratCross (ratSub r g) (ratSub g a) / ratCross (ratSub r g) (ratSub b a) =
      ratCross (ratSub r g) (ratSub r a) / ratCross (ratSub r g) (ratSub b a) := by
    congr 1; simp only [ratCross_apply, ratSub_apply]; ring
  let W := w1 * f + w0
  let A_f := ratCross (w1 * r.1 - px1, w1 * r.2 - py1) (ratSub r a)
  let B_f := ratCross (w0 * r.1 - px0, w0 * r.2 - py0) (ratSub r a)
  let C_f := ratCross (w1 * r.1 - px1, w1 * r.2 - py1) (ratSub b a)
  let D_f := ratCross (w0 * r.1 - px0, w0 * r.2 - py0) (ratSub b a)
  have h1 : W * (r.1 - (px1 * f + px0) / W) = (w1 * r.1 - px1) * f + (w0 * r.1 - px0) := by
    rw [mul_sub, mul_div_cancel₀ _ hW_ne]; dsimp only [W]; ring
  have h2 : W * (r.2 - (py1 * f + py0) / W) = (w1 * r.2 - py1) * f + (w0 * r.2 - py0) := by
    rw [mul_sub, mul_div_cancel₀ _ hW_ne]; dsimp only [W]; ring
  have hW_num : W * ratCross (ratSub r g) (ratSub r a) = A_f * f + B_f := by
    rw [hg_eq]; simp only [A_f, B_f, ratCross_apply, ratSub_apply]
    rw [mul_sub, ← mul_assoc, ← mul_assoc, h1, h2]
    exact rat_cross_linear _ _ _ _ _ _ f
  have hW_den : W * ratCross (ratSub r g) (ratSub b a) = C_f * f + D_f := by
    rw [hg_eq]; simp only [C_f, D_f, ratCross_apply, ratSub_apply]
    rw [mul_sub, ← mul_assoc, ← mul_assoc, h1, h2]
    exact rat_cross_linear _ _ _ _ _ _ f
  have hCD_ne : C_f * f + D_f ≠ 0 := by rw [← hW_den]; exact mul_ne_zero hW_ne hden0
  have hs_mob : ratCross (ratSub r g) (ratSub g a) / ratCross (ratSub r g) (ratSub b a) =
      (A_f * f + B_f) / (C_f * f + D_f) := by
    rw [hs_rew, ← hW_num, ← hW_den, mul_div_mul_left _ _ hW_ne]
  have hv1_1 : ratCoordSize (w1 * r.1 - px1) ≤ 2 * B + M + 1 :=
    (ratCoordSize_sub_le (w1 * r.1) px1).trans <|
      (Nat.add_le_add_right (Nat.add_le_add ((ratCoordSize_mul_le w1 r.1).trans
        (Nat.add_le_add hw1 hr1)) hpx1) 1).trans (le_of_eq (by ring))
  have hv1_2 : ratCoordSize (w1 * r.2 - py1) ≤ 2 * B + M + 1 :=
    (ratCoordSize_sub_le (w1 * r.2) py1).trans <|
      (Nat.add_le_add_right (Nat.add_le_add ((ratCoordSize_mul_le w1 r.2).trans
        (Nat.add_le_add hw1 hr2)) hpy1) 1).trans (le_of_eq (by ring))
  have hv0_1 : ratCoordSize (w0 * r.1 - px0) ≤ 2 * B + M + 1 :=
    (ratCoordSize_sub_le (w0 * r.1) px0).trans <|
      (Nat.add_le_add_right (Nat.add_le_add ((ratCoordSize_mul_le w0 r.1).trans
        (Nat.add_le_add hw0 hr1)) hpx0) 1).trans (le_of_eq (by ring))
  have hv0_2 : ratCoordSize (w0 * r.2 - py0) ≤ 2 * B + M + 1 :=
    (ratCoordSize_sub_le (w0 * r.2) py0).trans <|
      (Nat.add_le_add_right (Nat.add_le_add ((ratCoordSize_mul_le w0 r.2).trans
        (Nat.add_le_add hw0 hr2)) hpy0) 1).trans (le_of_eq (by ring))
  rw [hs_mob]
  exact (rat_mobius_den_size_le (a := A_f) (b := B_f) (c := C_f) (d := D_f)
      hf0 hf1 hCD_ne).trans <|
    nat_four_add_le (ratCoordSize_cross_le hv1_1 hv1_2 hra1 hra2)
      (ratCoordSize_cross_le hv0_1 hv0_2 hra1 hra2)
      (ratCoordSize_cross_le hv1_1 hv1_2 hba1 hba2)
      (ratCoordSize_cross_le hv0_1 hv0_2 hba1 hba2)

private theorem rat_lineInter_coordSize_le {v1 v2 v3 v4 g : RatPt} {M : ℕ}
    (s1 : ratCoordSize v1.1 ≤ M ∧ ratCoordSize v1.2 ≤ M)
    (s2 : ratCoordSize v2.1 ≤ M ∧ ratCoordSize v2.2 ≤ M)
    (s3 : ratCoordSize v3.1 ≤ M ∧ ratCoordSize v3.2 ≤ M)
    (s4 : ratCoordSize v4.1 ≤ M ∧ ratCoordSize v4.2 ≤ M)
    (hli : ratLineInter v1 v2 v3 v4 = some g) :
    ratCoordSize g.1 ≤ 20 * M + 15 ∧ ratCoordSize g.2 ≤ 20 * M + 15 := by
  simp only [ratLineInter_apply] at hli
  by_cases h0 : ratCross (ratSub v2 v1) (ratSub v4 v3) = 0
  · simp [h0] at hli
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hli
  subst hli
  have hu1 : ratCoordSize (ratSub v2 v1).1 ≤ 2 * M + 1 :=
    (ratCoordSize_sub_le v2.1 v1.1).trans (by omega)
  have hu2 : ratCoordSize (ratSub v2 v1).2 ≤ 2 * M + 1 :=
    (ratCoordSize_sub_le v2.2 v1.2).trans (by omega)
  have hv1 : ratCoordSize (ratSub v4 v3).1 ≤ 2 * M + 1 :=
    (ratCoordSize_sub_le v4.1 v3.1).trans (by omega)
  have hv2 : ratCoordSize (ratSub v4 v3).2 ≤ 2 * M + 1 :=
    (ratCoordSize_sub_le v4.2 v3.2).trans (by omega)
  have hw1 : ratCoordSize (ratSub v3 v1).1 ≤ 2 * M + 1 :=
    (ratCoordSize_sub_le v3.1 v1.1).trans (by omega)
  have hw2 : ratCoordSize (ratSub v3 v1).2 ≤ 2 * M + 1 :=
    (ratCoordSize_sub_le v3.2 v1.2).trans (by omega)
  have hnum := ratCoordSize_cross_le hw1 hw2 hv1 hv2
  have hden := ratCoordSize_cross_le hu1 hu2 hv1 hv2
  have hlam := ratCoordSize_div_le (ratCross (ratSub v3 v1) (ratSub v4 v3))
    (ratCross (ratSub v2 v1) (ratSub v4 v3))
  set lam := ratCross (ratSub v3 v1) (ratSub v4 v3) / ratCross (ratSub v2 v1) (ratSub v4 v3)
  constructor
  · change ratCoordSize (v1.1 + lam * (v2.1 - v1.1)) ≤ 20 * M + 15
    have h1 := ratCoordSize_add_le v1.1 (lam * (v2.1 - v1.1))
    have h2 := ratCoordSize_mul_le lam (v2.1 - v1.1)
    change ratCoordSize (v2.1 - v1.1) ≤ 2 * M + 1 at hu1
    omega
  · change ratCoordSize (v1.2 + lam * (v2.2 - v1.2)) ≤ 20 * M + 15
    have h1 := ratCoordSize_add_le v1.2 (lam * (v2.2 - v1.2))
    have h2 := ratCoordSize_mul_le lam (v2.2 - v1.2)
    change ratCoordSize (v2.2 - v1.2) ≤ 2 * M + 1 at hu2
    omega

private theorem rat_lineInter_mobius_form {p0 p1 r1 v1 v2 g : RatPt} {f : ℚ} {M : ℕ}
    (hp0 : ratCoordSize p0.1 ≤ M ∧ ratCoordSize p0.2 ≤ M)
    (hp1 : ratCoordSize p1.1 ≤ M ∧ ratCoordSize p1.2 ≤ M)
    (hr1 : ratCoordSize r1.1 ≤ M ∧ ratCoordSize r1.2 ≤ M)
    (hv1 : ratCoordSize v1.1 ≤ M ∧ ratCoordSize v1.2 ≤ M)
    (hv2 : ratCoordSize v2.1 ≤ M ∧ ratCoordSize v2.2 ≤ M)
    (hli : ratLineInter (ratLerp p0 p1 f) r1 v1 v2 = some g) :
    ∃ px1 px0 py1 py0 w1 w0 : ℚ,
      w1 * f + w0 ≠ 0 ∧
      g = ((px1 * f + px0) / (w1 * f + w0), (py1 * f + py0) / (w1 * f + w0)) ∧
      ratCoordSize px1 ≤ 19 * M + 12 ∧ ratCoordSize px0 ≤ 19 * M + 12 ∧
      ratCoordSize py1 ≤ 19 * M + 12 ∧ ratCoordSize py0 ≤ 19 * M + 12 ∧
      ratCoordSize w1 ≤ 19 * M + 12 ∧ ratCoordSize w0 ≤ 19 * M + 12 := by
  set p := ratLerp p0 p1 f
  set dp := ratSub p1 p0
  set dv := ratSub v2 v1
  simp only [ratLineInter_apply] at hli
  by_cases hden_g : ratCross (ratSub r1 p) dv = 0
  · change (if decide (ratCross (ratSub r1 p) dv = 0) then none else _) = some g at hli
    simp [hden_g] at hli
  have hli' : ratLerp p r1 (ratCross (ratSub v1 p) dv / ratCross (ratSub r1 p) dv) = g := by
    change (if decide (ratCross (ratSub r1 p) dv = 0) then none else
      some (ratLerp p r1 (ratCross (ratSub v1 p) dv / ratCross (ratSub r1 p) dv))) = some g at hli
    simp only [hden_g, decide_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hli
    exact hli
  subst hli'
  have hp_eq : p = (p0.1 + f * dp.1, p0.2 + f * dp.2) := rfl
  refine ⟨ratCross (ratSub r1 v1) dv * dp.1 - ratCross dp dv * r1.1,
    ratCross (ratSub r1 v1) dv * p0.1 + ratCross (ratSub v1 p0) dv * r1.1,
    ratCross (ratSub r1 v1) dv * dp.2 - ratCross dp dv * r1.2,
    ratCross (ratSub r1 v1) dv * p0.2 + ratCross (ratSub v1 p0) dv * r1.2,
    -ratCross dp dv, ratCross (ratSub r1 p0) dv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hW : (-ratCross dp dv) * f + ratCross (ratSub r1 p0) dv = ratCross (ratSub r1 p) dv := by
      rw [hp_eq]; simp only [ratCross_apply, ratSub_apply, dp, dv]; ring
    rwa [hW]
  · have hW : (-ratCross dp dv) * f + ratCross (ratSub r1 p0) dv = ratCross (ratSub r1 p) dv := by
      rw [hp_eq]; simp only [ratCross_apply, ratSub_apply, dp, dv]; ring
    rw [hW]
    apply Prod.ext
    · apply mul_right_cancel₀ hden_g
      rw [div_mul_cancel₀ _ hden_g]
      simp only [ratLerp_apply, ratAdd_apply, ratSmul_apply]
      rw [add_mul, mul_right_comm _ (ratSub r1 p).1, div_mul_cancel₀ _ hden_g, hp_eq]
      simp only [ratCross_apply, ratSub_apply, dp, dv]; ring
    · apply mul_right_cancel₀ hden_g
      rw [div_mul_cancel₀ _ hden_g]
      simp only [ratLerp_apply, ratAdd_apply, ratSmul_apply]
      rw [add_mul, mul_right_comm _ (ratSub r1 p).2, div_mul_cancel₀ _ hden_g, hp_eq]
      simp only [ratCross_apply, ratSub_apply, dp, dv]; ring
  all_goals
    have hdp1 : ratCoordSize dp.1 ≤ 2 * M + 1 := (ratCoordSize_sub_le p1.1 p0.1).trans (by omega)
    have hdp2 : ratCoordSize dp.2 ≤ 2 * M + 1 := (ratCoordSize_sub_le p1.2 p0.2).trans (by omega)
    have hdv1 : ratCoordSize dv.1 ≤ 2 * M + 1 := (ratCoordSize_sub_le v2.1 v1.1).trans (by omega)
    have hdv2 : ratCoordSize dv.2 ≤ 2 * M + 1 := (ratCoordSize_sub_le v2.2 v1.2).trans (by omega)
    have hr1p0_1 : ratCoordSize (ratSub r1 p0).1 ≤ 2 * M + 1 :=
      (ratCoordSize_sub_le r1.1 p0.1).trans (by omega)
    have hr1p0_2 : ratCoordSize (ratSub r1 p0).2 ≤ 2 * M + 1 :=
      (ratCoordSize_sub_le r1.2 p0.2).trans (by omega)
    have hr1v1_1 : ratCoordSize (ratSub r1 v1).1 ≤ 2 * M + 1 :=
      (ratCoordSize_sub_le r1.1 v1.1).trans (by omega)
    have hr1v1_2 : ratCoordSize (ratSub r1 v1).2 ≤ 2 * M + 1 :=
      (ratCoordSize_sub_le r1.2 v1.2).trans (by omega)
    have hv1p0_1 : ratCoordSize (ratSub v1 p0).1 ≤ 2 * M + 1 :=
      (ratCoordSize_sub_le v1.1 p0.1).trans (by omega)
    have hv1p0_2 : ratCoordSize (ratSub v1 p0).2 ≤ 2 * M + 1 :=
      (ratCoordSize_sub_le v1.2 p0.2).trans (by omega)
    have hc_dpdv := ratCoordSize_cross_le hdp1 hdp2 hdv1 hdv2
    have hc_r1p0 := ratCoordSize_cross_le hr1p0_1 hr1p0_2 hdv1 hdv2
    have hc_r1v1 := ratCoordSize_cross_le hr1v1_1 hr1v1_2 hdv1 hdv2
    have hc_v1p0 := ratCoordSize_cross_le hv1p0_1 hv1p0_2 hdv1 hdv2
  · have := ratCoordSize_sub_le (ratCross (ratSub r1 v1) dv * dp.1) (ratCross dp dv * r1.1)
    have := ratCoordSize_mul_le (ratCross (ratSub r1 v1) dv) dp.1
    have := ratCoordSize_mul_le (ratCross dp dv) r1.1; omega
  · have := ratCoordSize_add_le (ratCross (ratSub r1 v1) dv * p0.1)
      (ratCross (ratSub v1 p0) dv * r1.1)
    have := ratCoordSize_mul_le (ratCross (ratSub r1 v1) dv) p0.1
    have := ratCoordSize_mul_le (ratCross (ratSub v1 p0) dv) r1.1; omega
  · have := ratCoordSize_sub_le (ratCross (ratSub r1 v1) dv * dp.2) (ratCross dp dv * r1.2)
    have := ratCoordSize_mul_le (ratCross (ratSub r1 v1) dv) dp.2
    have := ratCoordSize_mul_le (ratCross dp dv) r1.2; omega
  · have := ratCoordSize_add_le (ratCross (ratSub r1 v1) dv * p0.2)
      (ratCross (ratSub v1 p0) dv * r1.2)
    have := ratCoordSize_mul_le (ratCross (ratSub r1 v1) dv) p0.2
    have := ratCoordSize_mul_le (ratCross (ratSub v1 p0) dv) r1.2; omega
  · have : ratCoordSize (-ratCross dp dv) = ratCoordSize (ratCross dp dv) := by
      unfold ratCoordSize; simp
    omega
  · omega

/-- Every rational step `t ↦ ratFarthestCCW verts t` increases the reduced denominator bit-length
by at most a linear function `350 * ratMaxCoordSize verts + 250` independent of `t`. -/
theorem ratFarthestCCW_den_size_le (verts : List RatPt) (t : ℚ) :
    (ratFarthestCCW verts t).den.size ≤ t.den.size + 350 * ratMaxCoordSize verts + 250 := by
  set M := ratMaxCoordSize verts
  have hM1 : 1 ≤ M := ratMaxCoordSize_pos verts
  have hget_sz : ∀ idx : ℕ,
      ratCoordSize (verts.getD idx (0, 0)).1 ≤ M ∧
      ratCoordSize (verts.getD idx (0, 0)).2 ≤ M := fun idx => by
    by_cases hi : idx < verts.length
    · have hmem : verts.getD idx (0, 0) ∈ verts := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
      exact ratMaxCoordSize_ge hmem
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi)]
      have h0 : ratCoordSize 0 = 1 := by decide
      simp [h0, hM1]
  simp only [ratFarthestCCW_apply]
  obtain ⟨hmem1, _, _⟩ := foldl_max_rat
    ((ratCandGuards verts t).map fun g => ratGuardMaxCCW verts t g) t
  rcases hmem1 with heq1 | hmem_g
  · rw [heq1]; omega
  rw [List.mem_map] at hmem_g
  obtain ⟨g, hg_mem, hgeq⟩ := hmem_g
  rw [← hgeq]; simp only [ratGuardMaxCCW_apply]
  set res := List.foldl (fun acc w => if decide (acc < w) then w else acc) t
    ((ratFarthestCCWCandsForGuard verts t g).filter fun q => ratCoversArc verts g t q)
  change res.den.size ≤ _
  obtain ⟨hmem2, _, _⟩ := foldl_max_rat
    ((ratFarthestCCWCandsForGuard verts t g).filter fun q => ratCoversArc verts g t q) t
  change res = t ∨ res ∈ _ at hmem2
  rcases hmem2 with heq2 | hmem_f
  · rw [heq2]; omega
  have hq_cand := (List.mem_filter.mp hmem_f).1
  simp only [ratFarthestCCWCandsForGuard_apply] at hq_cand
  rcases List.mem_cons.mp hq_cand with heq_full | hrest
  · have hden : (t + (verts.length : ℚ)).den = t.den := by
      rw [add_comm]; exact_mod_cast rat_add_int_den (verts.length : ℤ) t
    rw [heq_full, hden]; omega
  have hq_app := (List.mem_filter.mp hrest).1
  rcases List.mem_append.mp hq_app with hks | hrays
  · rw [List.mem_map] at hks
    obtain ⟨k, _, hk_eq⟩ := hks
    rw [← hk_eq]
    have h1 : ((k : ℚ)).den.size = 1 := by simp
    rw [h1]; omega
  rw [List.mem_flatMap] at hrays
  obtain ⟨r, hr_mem, hr_k⟩ := hrays
  rw [List.mem_flatMap] at hr_k
  obtain ⟨k, _, hk_opt⟩ := hr_k
  set idx := ratIntMod k verts.length
  set nxt := if decide (idx + 1 < verts.length) then idx + 1 else 0
  set a := verts.getD idx (0, 0)
  set b := verts.getD nxt (0, 0)
  cases hopt : ratRayEdgeParam g r k a b with
  | none => rw [hopt] at hk_opt; simp at hk_opt
  | some q =>
    rw [hopt] at hk_opt; simp only [Option.elim_some, List.mem_singleton] at hk_opt
    rw [hk_opt]
    simp only [ratRayEdgeParam_apply] at hopt
    by_cases hden0 : ratCross (ratSub r g) (ratSub b a) = 0
    · simp [hden0] at hopt
    simp only [hden0, decide_false, Bool.false_eq_true, ↓reduceIte] at hopt
    by_cases hcond : (decide (0 < ratCross (ratSub r g) (ratSub g a) /
          ratCross (ratSub r g) (ratSub b a)) &&
        decide (ratCross (ratSub r g) (ratSub g a) /
          ratCross (ratSub r g) (ratSub b a) < 1)) = true
    · simp only [hcond, ↓reduceIte, Option.some.injEq] at hopt
      rw [← hopt, rat_add_int_den]
      set s := ratCross (ratSub r g) (ratSub g a) / ratCross (ratSub r g) (ratSub b a)
      have hr_sz : ratCoordSize r.1 ≤ M ∧ ratCoordSize r.2 ≤ M := ratMaxCoordSize_ge hr_mem
      have ha_sz : ratCoordSize a.1 ≤ M ∧ ratCoordSize a.2 ≤ M := hget_sz idx
      have hb_sz : ratCoordSize b.1 ≤ M ∧ ratCoordSize b.2 ≤ M := hget_sz nxt
      have hba_sz : ratCoordSize (ratSub b a).1 ≤ 2 * M + 1 ∧
          ratCoordSize (ratSub b a).2 ≤ 2 * M + 1 :=
        ⟨(ratCoordSize_sub_le b.1 a.1).trans (by omega),
         (ratCoordSize_sub_le b.2 a.2).trans (by omega)⟩
      have hra_sz : ratCoordSize (ratSub r a).1 ≤ 2 * M + 1 ∧
          ratCoordSize (ratSub r a).2 ≤ 2 * M + 1 :=
        ⟨(ratCoordSize_sub_le r.1 a.1).trans (by omega),
         (ratCoordSize_sub_le r.2 a.2).trans (by omega)⟩
      simp only [ratCandGuards_apply] at hg_mem
      set f := t - (t.floor : ℚ)
      have hf0 : 0 ≤ f := sub_nonneg.mpr (Int.floor_le t)
      have hf1 : f ≤ 1 := by
        have hlt : t < (t.floor : ℚ) + 1 := Int.lt_floor_add_one t
        dsimp only [f]; linarith
      have hf_den : f.den = t.den := by
        have : f = ((-t.floor : ℤ) : ℚ) + t := by dsimp only [f]; push_cast; ring
        rw [this, rat_add_int_den]
      have hconst_g : ∀ B : ℕ, ratCoordSize g.1 ≤ B → ratCoordSize g.2 ≤ B →
          s.den.size ≤ 4 * B + 12 * M + 10 := fun B hg1 hg2 =>
        rat_ray_const_den_size_le hr_sz.1 hr_sz.2 hba_sz.1 hba_sz.2 hra_sz.1 hra_sz.2 hg1 hg2
      have hlin_g : ∀ (px1 px0 py1 py0 w1 w0 : ℚ) (B : ℕ),
          w1 * f + w0 ≠ 0 →
          g = ((px1 * f + px0) / (w1 * f + w0), (py1 * f + py0) / (w1 * f + w0)) →
          ratCoordSize px1 ≤ B → ratCoordSize px0 ≤ B →
          ratCoordSize py1 ≤ B → ratCoordSize py0 ≤ B →
          ratCoordSize w1 ≤ B → ratCoordSize w0 ≤ B →
          s.den.size ≤ t.den.size + 16 * B + 24 * M + 21 := by
        intro px1 px0 py1 py0 w1 w0 B hW_ne hg_eq hpx1 hpx0 hpy1 hpy0 hw1 hw0
        have := rat_ray_mobius_den_size_le hf0 hf1 hden0 hW_ne hg_eq hr_sz.1 hr_sz.2
          hba_sz.1 hba_sz.2 hra_sz.1 hra_sz.2 hpx1 hpx0 hpy1 hpy0 hw1 hw0
        rwa [hf_den] at this
      rcases List.mem_cons.mp hg_mem with rfl | hg1
      · set i_p := ratIntMod t.floor verts.length
        set n_p := if decide (i_p + 1 < verts.length) then i_p + 1 else 0
        set p0 := verts.getD i_p (0, 0)
        set p1 := verts.getD n_p (0, 0)
        have hp0 : ratCoordSize p0.1 ≤ M ∧ ratCoordSize p0.2 ≤ M := hget_sz i_p
        have hp1 : ratCoordSize p1.1 ≤ M ∧ ratCoordSize p1.2 ≤ M := hget_sz n_p
        have h1_sz : ratCoordSize 1 = 1 := by decide
        have h0_sz : ratCoordSize 0 = 1 := by decide
        have hpx1 : ratCoordSize (p1.1 - p0.1) ≤ 2 * M + 1 :=
          (ratCoordSize_sub_le p1.1 p0.1).trans (by omega)
        have hpy1 : ratCoordSize (p1.2 - p0.2) ≤ 2 * M + 1 :=
          (ratCoordSize_sub_le p1.2 p0.2).trans (by omega)
        have hle := hlin_g (p1.1 - p0.1) p0.1 (p1.2 - p0.2) p0.2 0 1 (2 * M + 1)
          (by norm_num)
          (by simp only [ratBoundaryParam_apply, ratLerp_apply, ratAdd_apply, ratSmul_apply,
            ratSub_apply]
              simp [i_p, n_p, p0, p1, f]; ring_nf; trivial)
          hpx1 (by omega) hpy1 (by omega) (by omega) (by omega)
        omega
      rcases List.mem_append.mp hg1 with hg_v | hg2
      · have hg_sz := ratMaxCoordSize_ge hg_v
        exact (hconst_g M hg_sz.1 hg_sz.2).trans (by omega)
      rcases List.mem_append.mp hg2 with hg_ll | hg_lp
      · simp only [ratVertexLineInters_apply] at hg_ll
        rw [List.mem_flatMap] at hg_ll; obtain ⟨v1, hv1, hg_ll⟩ := hg_ll
        rw [List.mem_flatMap] at hg_ll; obtain ⟨v2, hv2, hg_ll⟩ := hg_ll
        rw [List.mem_flatMap] at hg_ll; obtain ⟨v3, hv3, hg_ll⟩ := hg_ll
        rw [List.mem_flatMap] at hg_ll; obtain ⟨v4, hv4, hg_ll⟩ := hg_ll
        cases hli : ratLineInter v1 v2 v3 v4 with
        | none => rw [hli] at hg_ll; simp at hg_ll
        | some g' =>
          rw [hli] at hg_ll; simp only [Option.elim_some, List.mem_singleton] at hg_ll
          subst hg_ll
          obtain ⟨hgx, hgy⟩ := rat_lineInter_coordSize_le (ratMaxCoordSize_ge hv1)
            (ratMaxCoordSize_ge hv2) (ratMaxCoordSize_ge hv3) (ratMaxCoordSize_ge hv4) hli
          exact (hconst_g (20 * M + 15) hgx hgy).trans (by omega)
      · rw [List.mem_flatMap] at hg_lp; obtain ⟨r1, hr1, hg_lp⟩ := hg_lp
        rw [List.mem_flatMap] at hg_lp; obtain ⟨v1, hv1, hg_lp⟩ := hg_lp
        rw [List.mem_flatMap] at hg_lp; obtain ⟨v2, hv2, hg_lp⟩ := hg_lp
        set i_p := ratIntMod t.floor verts.length
        set n_p := if decide (i_p + 1 < verts.length) then i_p + 1 else 0
        set p0 := verts.getD i_p (0, 0)
        set p1 := verts.getD n_p (0, 0)
        have hp_def : ratBoundaryParam verts t = ratLerp p0 p1 f := rfl
        rw [hp_def] at hg_lp
        cases hli : ratLineInter (ratLerp p0 p1 f) r1 v1 v2 with
        | none => rw [hli] at hg_lp; simp at hg_lp
        | some g' =>
          rw [hli] at hg_lp; simp only [Option.elim_some, List.mem_singleton] at hg_lp
          subst hg_lp
          obtain ⟨px1, px0, py1, py0, w1, w0, hW_ne, hg_eq, h1, h2, h3, h4, h5, h6⟩ :=
            rat_lineInter_mobius_form (hget_sz i_p) (hget_sz n_p)
              (ratMaxCoordSize_ge hr1) (ratMaxCoordSize_ge hv1) (ratMaxCoordSize_ge hv2) hli
          have hle := hlin_g px1 px0 py1 py0 w1 w0 (19 * M + 12) hW_ne hg_eq h1 h2 h3 h4 h5 h6
          omega
    · simp [hcond] at hopt

end Papers.arxiv_2412_15053
