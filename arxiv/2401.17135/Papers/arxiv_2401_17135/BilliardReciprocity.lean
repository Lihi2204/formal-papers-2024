module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Wästlund, "Billiards, Checkers, and
   Quadratic Reciprocity", arXiv:2401.17135, https://arxiv.org/abs/2401.17135. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17135.Billiards

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Billiard Quadratic Reciprocity (Section 4 of Wästlund, arXiv:2401.17135v1)

This module formalizes Section 4 of Johan Wästlund's paper *Billiards, Checkers, and Quadratic
Reciprocity* (`arXiv:2401.17135v1`) under standard Lean axioms, proving the Law of Quadratic
Reciprocity directly via arithmetic billiards without Gauss sums or Mathlib's quadratic
reciprocity library.

## Main declarations

* `Papers.arxiv_2401_17135.four_bounces_eq_sign`: the four-bounce symmetry lemma for odd
  rectangles with $m < n$ and $0 < 2k < m$, including unvisited zero-bounces.
* `Papers.arxiv_2401_17135.corridorTime`: corridor-excision time map embedding $(m, n - m)$
  billiard trajectories into $(m, n)$ billiard trajectories.
* `Papers.arxiv_2401_17135.billiardSym_almost_reciprocity`: the reduction
  $(m \mid n)(n \mid m) = (m \mid n - m)$ for odd $m < n$.
* `Papers.arxiv_2401_17135.billiardSym_even_denom`: evaluation of $(m \mid d)$ for odd $m$ and
  even $d > 0$ coprime to $m$.
* `Papers.arxiv_2401_17135.billiardSym_reciprocity`: general reciprocity for the billiard symbol
  $(m \mid n)(n \mid m) = (-1)^{(m - 1)(n - 1) / 4}$ on coprime odd positive integers.
* `Papers.arxiv_2401_17135.quadratic_reciprocity_via_billiards`: the Law of Quadratic
  Reciprocity for distinct odd primes $p, q$, proved via arithmetic billiards.

## Source correspondence

* Lemma 6 (and Figure 2): `four_bounces_eq_sign`.
* Proposition 7 (and Figure 3): `corridorTime`, `billiardSym_almost_reciprocity`.
* Lemma 8: `billiardSym_even_denom`.
* Theorem 2: `billiardSym_reciprocity`, `quadratic_reciprocity_via_billiards`.
-/

@[expose] public section

namespace Papers.arxiv_2401_17135

/-! ### 1. Half-Period Reflections and Four-Bounce Symmetry -/

/-- Shifting time by one side length `a > 0` reflects the 1D billiard coordinate across `a / 2`. -/
theorem billiardCoord_add_self {a : ℕ} (ha : 0 < a) (t : ℕ) :
    billiardCoord a (t + a) = a - billiardCoord a t := by
  have hdiv : (t + a) / a = t / a + 1 := Nat.add_div_right t ha
  have hmod : (t + a) % a = t % a := Nat.add_mod_right t a
  have hmod_lt : t % a < a := Nat.mod_lt t ha
  simp only [billiardCoord_def, ha.ne', ↓reduceIte, hdiv, hmod]
  split_ifs <;> omega

/-- Shifting time by one side length `a > 0` negates the 1D billiard direction sign. -/
theorem billiardDir_add_self {a : ℕ} (ha : 0 < a) (t : ℕ) :
    billiardDir a (t + a) = -billiardDir a t := by
  have hdiv : (t + a) / a = t / a + 1 := Nat.add_div_right t ha
  simp only [billiardDir_def, hdiv]
  split_ifs <;> omega

/-- The 1D billiard direction sign depends only on `t % (2 * L)`. -/
theorem billiardDir_mod_two_mul (L t : ℕ) :
    billiardDir L (t % (2 * L)) = billiardDir L t := by
  have hdiv : t = t % (2 * L) + 2 * (t / (2 * L)) * L := by
    calc
      t = t % (2 * L) + 2 * L * (t / (2 * L)) := (Nat.mod_add_div t (2 * L)).symm
      _ = t % (2 * L) + 2 * (t / (2 * L)) * L := by ring
  conv_rhs => rw [hdiv]
  exact (billiardDir_add_two_mul L (t / (2 * L)) (t % (2 * L))).symm

/-- Time-reversal symmetry negates `billiardDir` about any multiple `2 * k * L` away from
multiples of `L`. -/
theorem billiardDir_two_mul_mul_sub {L k t : ℕ} (hL : 0 < L) (ht : t ≤ 2 * k * L)
    (hndvd : ¬ L ∣ t) :
    billiardDir L (2 * k * L - t) = -billiardDir L t := by
  have h2L : 0 < 2 * L := by omega
  rw [← billiardDir_mod_two_mul L (2 * k * L - t), ← billiardDir_mod_two_mul L t]
  have hr : t % (2 * L) ≠ 0 := fun h => hndvd (dvd_trans ⟨2, by ring⟩ (Nat.dvd_of_mod_eq_zero h))
  have hlt : t % (2 * L) < 2 * L := Nat.mod_lt t h2L
  have hdm : 2 * L * (t / (2 * L)) + t % (2 * L) = t := Nat.div_add_mod t (2 * L)
  have hqk : t / (2 * L) < k := by
    by_contra hge
    have hle : 2 * k * L ≤ 2 * L * (t / (2 * L)) := by
      rw [show 2 * k * L = 2 * L * k by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  have heq : 2 * k * L - t = (2 * L - t % (2 * L)) + (k - t / (2 * L) - 1) * (2 * L) := by
    have hk_split : k = (t / (2 * L) + 1) + (k - t / (2 * L) - 1) := by omega
    have h2kL : 2 * k * L =
        2 * L * (t / (2 * L)) + 2 * L + (k - t / (2 * L) - 1) * (2 * L) := by
      conv_lhs => rw [hk_split]
      ring
    omega
  have hmod_sub : (2 * k * L - t) % (2 * L) = 2 * L - t % (2 * L) := by
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hndvd_mod : ¬ L ∣ t % (2 * L) := by
    intro hdvd
    apply hndvd
    rw [← hdm]
    exact dvd_add (dvd_mul_of_dvd_left ⟨2, by ring⟩ _) hdvd
  rw [hmod_sub]
  exact billiardDir_two_mul_sub hL hlt.le hndvd_mod

/-- Half-period reflection about an odd multiple `(2 * k + 1) * a` reflects the 1D coordinate. -/
theorem billiardCoord_odd_mul_sub {a k t : ℕ} (ha : 0 < a) (ht : t ≤ (2 * k + 1) * a) :
    billiardCoord a ((2 * k + 1) * a - t) = a - billiardCoord a t := by
  have h2k : 2 * (k + 1) * a = (2 * k + 1) * a + a := by ring
  have hadd : (2 * k + 1) * a - t + a = 2 * (k + 1) * a - t := by omega
  have ht2 : t ≤ 2 * (k + 1) * a := by omega
  have h1 := billiardCoord_add_self ha ((2 * k + 1) * a - t)
  rw [hadd, billiardCoord_two_mul_mul_sub a (k + 1) t ht2] at h1
  have hle := billiardCoord_le a ((2 * k + 1) * a - t)
  omega

/-- Half-period reflection about an odd multiple `(2 * k + 1) * a` preserves the 1D direction sign
away from multiples of `a`. -/
theorem billiardDir_odd_mul_sub {a k t : ℕ} (ha : 0 < a) (ht : t ≤ (2 * k + 1) * a)
    (hndvd : ¬ a ∣ t) :
    billiardDir a ((2 * k + 1) * a - t) = billiardDir a t := by
  have h2k : 2 * (k + 1) * a = (2 * k + 1) * a + a := by ring
  have hadd : (2 * k + 1) * a - t + a = 2 * (k + 1) * a - t := by omega
  have ht2 : t ≤ 2 * (k + 1) * a := by omega
  have h1 := billiardDir_add_self ha ((2 * k + 1) * a - t)
  rw [hadd, billiardDir_two_mul_mul_sub ha ht2 hndvd] at h1
  linarith

private lemma odd_pos {a : ℕ} (ha : Odd a) : 0 < a := by
  rcases ha with ⟨k, rfl⟩
  omega

private lemma lcm_odd_factor_left {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    ∃ k : ℕ, Nat.lcm m n = (2 * k + 1) * m := by
  have hodd_prod : Odd (m * n) := hm.mul hn
  have hodd_lcm : Odd (Nat.lcm m n) := by
    obtain ⟨c, hc⟩ := Nat.lcm_dvd_mul m n
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    rcases hev with ⟨r, hr⟩
    have hprod_ev : Even (m * n) := ⟨r * c, by rw [hc, hr]; ring⟩
    exact (Nat.not_even_iff_odd.mpr hodd_prod) hprod_ev
  obtain ⟨a, ha⟩ := Nat.dvd_lcm_left m n
  have ha_odd : a % 2 = 1 := by
    rcases hodd_lcm with ⟨r, hr⟩
    have ha_ne : a % 2 ≠ 0 := by
      intro ha0
      have hma0 : (m * a) % 2 = 0 := by
        rw [Nat.mul_mod, ha0, mul_zero, Nat.zero_mod]
      rw [← ha] at hma0
      omega
    omega
  refine ⟨a / 2, ?_⟩
  rw [ha]
  have ha_eq : a = 2 * (a / 2) + 1 := by omega
  conv_lhs => rw [ha_eq]
  ring

/-- On an odd-by-odd rectangle, time reversal about `Nat.lcm m n` corresponds to `180°` rotation
about the center of the rectangle. -/
theorem billiardPos_lcm_sub_of_odd {m n t : ℕ} (hm : Odd m) (hn : Odd n)
    (ht : t ≤ Nat.lcm m n) :
    billiardPos m n (Nat.lcm m n - t) =
      (n - (billiardPos m n t).1, m - (billiardPos m n t).2) := by
  have hm_pos : 0 < m := odd_pos hm
  have hn_pos : 0 < n := odd_pos hn
  obtain ⟨km, hLm⟩ := lcm_odd_factor_left hm hn
  obtain ⟨kn, hLn⟩ := lcm_odd_factor_left hn hm
  rw [Nat.lcm_comm] at hLn
  have hx : billiardCoord n (Nat.lcm m n - t) = n - billiardCoord n t := by
    rw [hLn] at ht ⊢
    exact billiardCoord_odd_mul_sub hn_pos ht
  have hy : billiardCoord m (Nat.lcm m n - t) = m - billiardCoord m t := by
    rw [hLm] at ht ⊢
    exact billiardCoord_odd_mul_sub hm_pos ht
  simp only [billiardPos_def, hx, hy]

/-- Rotational symmetry of the vertical sides on an odd-by-odd rectangle (including unvisited
points with sign `0`). -/
theorem rightBounceSign_sub_eq_leftBounceSign {m n y : ℕ} (hm : Odd m) (hn : Odd n)
    (hy0 : 0 < y) (hym : y < m) :
    rightBounceSign m n (m - y) = leftBounceSign m n y := by
  have hm_pos : 0 < m := odd_pos hm
  have hn_pos : 0 < n := odd_pos hn
  obtain ⟨km, hLm⟩ := lcm_odd_factor_left hm hn
  set L := Nat.lcm m n
  by_cases hex : ∃ t ∈ Finset.Ioo 0 L, billiardPos m n t = (0, y)
  · rcases hex with ⟨t, ht, hpos⟩
    rw [Finset.mem_Ioo] at ht
    have hL_sub : L - t ∈ Finset.Ioo 0 L := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
    have hpos' : billiardPos m n (L - t) = (n, m - y) := by
      rw [billiardPos_lcm_sub_of_odd hm hn ht.2.le, hpos]
      simp
    have hndvd : ¬ m ∣ t := by
      intro hdvd
      have hy_eq : billiardCoord m t = y := by simpa [billiardPos_def] using congr_arg Prod.snd hpos
      rcases (billiardCoord_eq_zero_or_self_iff hm_pos).mpr hdvd with h0 | hm' <;> omega
    have hdir : billiardDir m (L - t) = billiardDir m t := by
      have ht' : t ≤ (2 * km + 1) * m := by rw [← hLm]; exact ht.2.le
      rw [show L - t = (2 * km + 1) * m - t by rw [hLm]]
      exact billiardDir_odd_mul_sub hm_pos ht' hndvd
    rw [rightBounceSign_eq_billiardDir_of_pos hm_pos hn_pos (by omega) (by omega)
        (Finset.mem_Ioo.mp hL_sub).1 (Finset.mem_Ioo.mp hL_sub).2 hpos',
      leftBounceSign_eq_billiardDir_of_pos hm_pos hn_pos hy0 hym ht.1 ht.2 hpos, hdir]
  · have hleft0 : leftBounceSign m n y = 0 := by
      simp only [leftBounceSign_def, hy0, hym, and_self, ↓reduceIte]
      refine Finset.sum_eq_zero fun t ht => ?_
      split_ifs with h
      · exfalso
        exact hex ⟨t, ht, h⟩
      · rfl
    have hright0 : rightBounceSign m n (m - y) = 0 := by
      simp only [rightBounceSign_def, show 0 < m - y by omega, show m - y < m by omega,
        and_self, ↓reduceIte]
      refine Finset.sum_eq_zero fun s hs => ?_
      split_ifs with h
      · exfalso
        rw [Finset.mem_Ioo] at hs
        have hbounds := billiardPos_bounds m n s
        have hLs : billiardPos m n (L - s) = (0, y) := by
          rw [billiardPos_lcm_sub_of_odd hm hn hs.2.le, h]
          simp only [Prod.mk.injEq, Nat.sub_self, true_and]
          omega
        exact hex ⟨L - s, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hLs⟩
      · rfl
    rw [hleft0, hright0]

/-- Rotational symmetry of the horizontal sides on an odd-by-odd rectangle (including unvisited
points with sign `0`). -/
theorem bottomBounceSign_sub_eq_topBounceSign {m n x : ℕ} (hm : Odd m) (hn : Odd n)
    (hx0 : 0 < x) (hxn : x < n) :
    bottomBounceSign m n (n - x) = topBounceSign m n x := by
  have hx' : 0 < n - x ∧ n - x < n := ⟨by omega, by omega⟩
  have h := rightBounceSign_sub_eq_leftBounceSign hn hm hx'.1 hx'.2
  rw [show n - (n - x) = x by omega, rightBounceSign_eq_topBounceSign,
    leftBounceSign_eq_bottomBounceSign] at h
  exact h.symm

private lemma left_bounce_time_to_top {m n y t : ℕ} (hm : 0 < m) (hmn : m < n)
    (hy0 : 0 < y) (hym : y < m) (ht0 : 0 < t) (htL : t < Nat.lcm m n)
    (hpos : billiardPos m n t = (0, y)) :
    ∃ s ∈ Finset.Ioo 0 (Nat.lcm m n),
      billiardPos m n s = (m - y, m) ∧ billiardDir n s = billiardDir m t := by
  have hn : 0 < n := lt_trans hm hmn
  simp only [billiardPos_def, Prod.ext_iff] at hpos
  rcases hpos with ⟨hx0, hy_eq⟩
  obtain ⟨q, hq⟩ := (billiardCoord_eq_zero_iff hn).mp hx0
  have hq_pos : 1 ≤ q := by
    by_contra hq0
    have : q = 0 := by omega
    rw [this, mul_zero] at hq
    omega
  obtain ⟨c, hc⟩ := Nat.dvd_lcm_right m n
  have htnL : t + n ≤ Nat.lcm m n := by
    rw [hc, hq] at htL ⊢
    have hlt : 2 * q < c := by
      by_contra hge
      have : n * c ≤ 2 * n * q := by nlinarith
      omega
    nlinarith
  by_cases hpar : (t / m) % 2 = 0
  · refine ⟨t + (m - y), Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · have hdm : m * (t / m) + t % m = t := Nat.div_add_mod t m
      have hy_mod : t % m = y := by
        simpa [billiardCoord_def, hm.ne', hpar] using hy_eq
      have hs_m : t + (m - y) = m * (t / m + 1) := by
        calc
          t + (m - y) = (m * (t / m) + t % m) + (m - y) := by rw [hdm]
          _ = m * (t / m) + (y + (m - y)) := by rw [hy_mod]; ring
          _ = m * (t / m) + m := by rw [Nat.add_sub_cancel' hym.le]
          _ = m * (t / m + 1) := by ring
      have hs_coord_m : billiardCoord m (t + (m - y)) = m := by
        rw [billiardCoord_eq_self_iff hm]
        refine ⟨⟨t / m + 1, hs_m⟩, ?_⟩
        rintro ⟨r, hr⟩
        have heq : m * (t / m + 1) = m * (2 * r) := by
          rw [← hs_m, hr]
          ring
        have hcancel : t / m + 1 = 2 * r := Nat.eq_of_mul_eq_mul_left hm heq
        omega
      have hs_n : t + (m - y) = n * (2 * q) + (m - y) := by
        rw [hq]
        ring
      have hs_div_n : (t + (m - y)) / n = 2 * q := by
        rw [hs_n, Nat.mul_add_div hn, Nat.div_eq_of_lt (by omega), add_zero]
      have hs_mod_n : (t + (m - y)) % n = m - y := by
        rw [hs_n, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hs_coord_n : billiardCoord n (t + (m - y)) = m - y := by
        simp [billiardCoord_def, hn.ne', hs_div_n, hs_mod_n]
      simp [billiardPos_def, hs_coord_n, hs_coord_m]
    · have hs_n : t + (m - y) = n * (2 * q) + (m - y) := by
        rw [hq]
        ring
      have hs_div_n : (t + (m - y)) / n = 2 * q := by
        rw [hs_n, Nat.mul_add_div hn, Nat.div_eq_of_lt (by omega), add_zero]
      simp [billiardDir_def, hs_div_n, hpar]
  · have hdm : m * (t / m) + t % m = t := Nat.div_add_mod t m
    have hy_mod : m - t % m = y := by
      simpa [billiardCoord_def, hm.ne', hpar] using hy_eq
    have htm_lt : t % m < m := Nat.mod_lt t hm
    have htm_eq : t % m = m - y := by omega
    have htm_ne : t / m ≠ 0 := fun h => hpar (by simp [h])
    have htm_ge1 : 1 ≤ t / m := Nat.pos_of_ne_zero htm_ne
    have hs_m : t - (m - y) = m * (t / m) := by
      calc
        t - (m - y) = (m * (t / m) + t % m) - (m - y) := by rw [hdm]
        _ = (m * (t / m) + (m - y)) - (m - y) := by rw [htm_eq]
        _ = m * (t / m) := Nat.add_sub_cancel _ _
    refine ⟨t - (m - y), Finset.mem_Ioo.mpr ⟨by nlinarith, by omega⟩, ?_, ?_⟩
    · have hs_coord_m : billiardCoord m (t - (m - y)) = m := by
        rw [billiardCoord_eq_self_iff hm]
        refine ⟨⟨t / m, hs_m⟩, ?_⟩
        rintro ⟨r, hr⟩
        have heq : m * (t / m) = m * (2 * r) := by
          rw [← hs_m, hr]
          ring
        have hcancel : t / m = 2 * r := Nat.eq_of_mul_eq_mul_left hm heq
        omega
      have hs_n : t - (m - y) = n * (2 * q - 1) + (n - (m - y)) := by
        rw [hq]
        have h2q1 : 1 ≤ 2 * q := by omega
        have hmy_le_n : m - y ≤ n := by omega
        have hmy_le_t : m - y ≤ 2 * n * q := by nlinarith
        zify [h2q1, hmy_le_n, hmy_le_t]
        ring
      have hs_div_n : (t - (m - y)) / n = 2 * q - 1 := by
        rw [hs_n, Nat.mul_add_div hn, Nat.div_eq_of_lt (by omega), add_zero]
      have hs_mod_n : (t - (m - y)) % n = n - (m - y) := by
        rw [hs_n, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hs_coord_n : billiardCoord n (t - (m - y)) = m - y := by
        simp only [billiardCoord_def, hn.ne', ↓reduceIte, hs_div_n, hs_mod_n]
        have hodd : ¬ (2 * q - 1) % 2 = 0 := by omega
        simp only [hodd, ↓reduceIte]
        omega
      simp [billiardPos_def, hs_coord_n, hs_coord_m]
    · have hs_n : t - (m - y) = n * (2 * q - 1) + (n - (m - y)) := by
        rw [hq]
        have h2q1 : 1 ≤ 2 * q := by omega
        have hmy_le_n : m - y ≤ n := by omega
        have hmy_le_t : m - y ≤ 2 * n * q := by nlinarith
        zify [h2q1, hmy_le_n, hmy_le_t]
        ring
      have hs_div_n : (t - (m - y)) / n = 2 * q - 1 := by
        rw [hs_n, Nat.mul_add_div hn, Nat.div_eq_of_lt (by omega), add_zero]
      have hodd : ¬ (2 * q - 1) % 2 = 0 := by omega
      simp [billiardDir_def, hs_div_n, hpar, hodd]

private lemma top_bounce_time_to_left {m n y s : ℕ} (hm : 0 < m) (hmn : m < n)
    (hy0 : 0 < y) (hym : y < m) (hs0 : 0 < s) (hsL : s < Nat.lcm m n)
    (hpos : billiardPos m n s = (m - y, m)) :
    ∃ t ∈ Finset.Ioo 0 (Nat.lcm m n),
      billiardPos m n t = (0, y) ∧ billiardDir m t = billiardDir n s := by
  have hn : 0 < n := lt_trans hm hmn
  simp only [billiardPos_def, Prod.ext_iff] at hpos
  rcases hpos with ⟨hx_eq, hy_eq⟩
  obtain ⟨hm_dvd, hn2m_dvd⟩ := (billiardCoord_eq_self_iff hm).mp hy_eq
  obtain ⟨k, hk⟩ := hm_dvd
  have hk_odd : k % 2 = 1 := by
    by_contra hev
    apply hn2m_dvd
    refine ⟨k / 2, ?_⟩
    rw [hk]
    have hq : k = 2 * (k / 2) := by omega
    calc
      m * k = m * (2 * (k / 2)) := by nth_rw 1 [hq]
      _ = 2 * m * (k / 2) := by ring
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    rw [this] at hk_odd
    omega
  by_cases hpar : (s / n) % 2 = 0
  · have hsn_pos : 0 < s / n := by
      by_cases hs_div0 : s / n = 0
      · exfalso
        have hs_lt : s < n := by
          have hdm := Nat.div_add_mod s n
          have hmod := Nat.mod_lt s hn
          rw [hs_div0, mul_zero, zero_add] at hdm
          omega
        have hs_mod : s % n = s := Nat.mod_eq_of_lt hs_lt
        have hs_eq : s = m - y := by
          simpa [billiardCoord_def, hn.ne', hpar, hs_mod] using hx_eq
        have hm_dvd_my : m ∣ m - y := hs_eq ▸ ⟨k, hk⟩
        have hm_le : m ≤ m - y := Nat.le_of_dvd (by omega) hm_dvd_my
        omega
      · exact Nat.pos_of_ne_zero hs_div0
    have hs_mod_n : s % n = m - y := by
      simpa [billiardCoord_def, hn.ne', hpar] using hx_eq
    have hdm : n * (s / n) + s % n = s := Nat.div_add_mod s n
    have ht_eq : s - (m - y) = n * (s / n) := by
      calc
        s - (m - y) = (n * (s / n) + s % n) - (m - y) := by rw [hdm]
        _ = (n * (s / n) + (m - y)) - (m - y) := by rw [hs_mod_n]
        _ = n * (s / n) := Nat.add_sub_cancel _ _
    refine ⟨s - (m - y), Finset.mem_Ioo.mpr ⟨by nlinarith, by omega⟩, ?_, ?_⟩
    · have ht_coord_n : billiardCoord n (s - (m - y)) = 0 := by
        rw [billiardCoord_eq_zero_iff hn]
        refine ⟨(s / n) / 2, ?_⟩
        rw [ht_eq]
        have hq : s / n = 2 * ((s / n) / 2) := by omega
        calc
          n * (s / n) = n * (2 * ((s / n) / 2)) := by nth_rw 1 [hq]
          _ = 2 * n * ((s / n) / 2) := by ring
      have ht_m : s - (m - y) = m * (k - 1) + y := by
        rw [hk]
        have hmy_le : m - y ≤ m * k := by nlinarith
        zify [hk_pos, show y ≤ m by omega, hmy_le]
        ring
      have ht_div_m : (s - (m - y)) / m = k - 1 := by
        rw [ht_m, Nat.mul_add_div hm, Nat.div_eq_of_lt hym, add_zero]
      have ht_mod_m : (s - (m - y)) % m = y := by
        rw [ht_m, Nat.mul_add_mod, Nat.mod_eq_of_lt hym]
      have ht_coord_m : billiardCoord m (s - (m - y)) = y := by
        have hev : (k - 1) % 2 = 0 := by omega
        simp [billiardCoord_def, hm.ne', ht_div_m, ht_mod_m, hev]
      simp [billiardPos_def, ht_coord_n, ht_coord_m]
    · have ht_m : s - (m - y) = m * (k - 1) + y := by
        rw [hk]
        have hmy_le : m - y ≤ m * k := by nlinarith
        zify [hk_pos, show y ≤ m by omega, hmy_le]
        ring
      have ht_div_m : (s - (m - y)) / m = k - 1 := by
        rw [ht_m, Nat.mul_add_div hm, Nat.div_eq_of_lt hym, add_zero]
      have hev : (k - 1) % 2 = 0 := by omega
      simp [billiardDir_def, ht_div_m, hpar, hev]
  · have hsn_lt : s % n < n := Nat.mod_lt s hn
    have hs_mod_n : n - s % n = m - y := by
      simpa [billiardCoord_def, hn.ne', hpar] using hx_eq
    have hdm : n * (s / n) + s % n = s := Nat.div_add_mod s n
    have ht_eq : s + (m - y) = n * (s / n + 1) := by
      calc
        s + (m - y) = (n * (s / n) + s % n) + (n - s % n) := by rw [hdm, hs_mod_n]
        _ = n * (s / n) + (s % n + (n - s % n)) := by ring
        _ = n * (s / n) + n := by rw [Nat.add_sub_cancel' hsn_lt.le]
        _ = n * (s / n + 1) := by ring
    obtain ⟨c, hc⟩ := Nat.dvd_lcm_right m n
    have ht_le_L : s + (m - y) ≤ Nat.lcm m n := by
      rw [ht_eq, hc]
      have hsc : s / n < c := by
        by_contra hge
        have : n * c ≤ n * (s / n) := Nat.mul_le_mul_left n (by omega)
        omega
      exact Nat.mul_le_mul_left n (by omega)
    have ht_ne_L : s + (m - y) ≠ Nat.lcm m n := by
      intro heq
      have hm_dvd_L : m ∣ Nat.lcm m n := Nat.dvd_lcm_left m n
      rw [← heq] at hm_dvd_L
      have hm_dvd_my : m ∣ m - y := by
        have hsub := Nat.dvd_sub hm_dvd_L ⟨k, hk⟩
        rwa [show s + (m - y) - s = m - y by omega] at hsub
      have hm_le : m ≤ m - y := Nat.le_of_dvd (by omega) hm_dvd_my
      omega
    refine ⟨s + (m - y), Finset.mem_Ioo.mpr ⟨by omega, lt_of_le_of_ne ht_le_L ht_ne_L⟩, ?_, ?_⟩
    · have ht_coord_n : billiardCoord n (s + (m - y)) = 0 := by
        rw [billiardCoord_eq_zero_iff hn]
        refine ⟨(s / n + 1) / 2, ?_⟩
        rw [ht_eq]
        have hq : s / n + 1 = 2 * ((s / n + 1) / 2) := by omega
        calc
          n * (s / n + 1) = n * (2 * ((s / n + 1) / 2)) := by nth_rw 1 [hq]
          _ = 2 * n * ((s / n + 1) / 2) := by ring
      have ht_m : s + (m - y) = m * k + (m - y) := by rw [hk]
      have ht_div_m : (s + (m - y)) / m = k := by
        rw [ht_m, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
      have ht_mod_m : (s + (m - y)) % m = m - y := by
        rw [ht_m, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have ht_coord_m : billiardCoord m (s + (m - y)) = y := by
        simp only [billiardCoord_def, hm.ne', ↓reduceIte, ht_div_m, ht_mod_m]
        have hodd : ¬ k % 2 = 0 := by omega
        simp only [hodd, ↓reduceIte]
        omega
      simp [billiardPos_def, ht_coord_n, ht_coord_m]
    · have ht_m : s + (m - y) = m * k + (m - y) := by rw [hk]
      have ht_div_m : (s + (m - y)) / m = k := by
        rw [ht_m, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
      have hodd : ¬ k % 2 = 0 := by omega
      simp [billiardDir_def, ht_div_m, hpar, hodd]

/-- Direct diagonal segment connection between the left side `(0, y)` and the top side
`(m - y, m)` when `0 < y < m < n`. -/
theorem leftBounceSign_eq_topBounceSign_sub {m n y : ℕ} (hm : 0 < m) (hmn : m < n)
    (hy0 : 0 < y) (hym : y < m) :
    leftBounceSign m n y = topBounceSign m n (m - y) := by
  have hn : 0 < n := lt_trans hm hmn
  set L := Nat.lcm m n
  by_cases hex : ∃ t ∈ Finset.Ioo 0 L, billiardPos m n t = (0, y)
  · rcases hex with ⟨t, ht, hpos⟩
    obtain ⟨s, hs, hpos', hdir⟩ :=
      left_bounce_time_to_top hm hmn hy0 hym (Finset.mem_Ioo.mp ht).1
        (Finset.mem_Ioo.mp ht).2 hpos
    rw [Finset.mem_Ioo] at ht hs
    rw [leftBounceSign_eq_billiardDir_of_pos hm hn hy0 hym ht.1 ht.2 hpos,
      topBounceSign_eq_billiardDir_of_pos hm hn (by omega) (by omega) hs.1 hs.2 hpos', hdir]
  · have hleft0 : leftBounceSign m n y = 0 := by
      simp only [leftBounceSign_def, hy0, hym, and_self, ↓reduceIte]
      refine Finset.sum_eq_zero fun t ht => ?_
      split_ifs with h
      · exfalso
        exact hex ⟨t, ht, h⟩
      · rfl
    have htop0 : topBounceSign m n (m - y) = 0 := by
      simp only [topBounceSign_def, show 0 < m - y by omega, show m - y < n by omega,
        and_self, ↓reduceIte]
      refine Finset.sum_eq_zero fun s hs => ?_
      split_ifs with h
      · exfalso
        rw [Finset.mem_Ioo] at hs
        obtain ⟨t, ht, hpos', _⟩ :=
          top_bounce_time_to_left hm hmn hy0 hym hs.1 hs.2 h
        exact hex ⟨t, ht, hpos'⟩
      · rfl
    rw [hleft0, htop0]

/-- On an odd-by-odd rectangle with `m < n`, the four bounces `(0, 2k)`, `(m - 2k, m)`,
`(n, m - 2k)`, and `(n - m + 2k, 0)` all have the same sign for `0 < 2k < m`. -/
theorem four_bounces_eq_sign {m n k : ℕ} (hm : Odd m) (hn : Odd n) (hmn : m < n)
    (hk0 : 0 < 2 * k) (hkm : 2 * k < m) :
    leftBounceSign m n (2 * k) = topBounceSign m n (m - 2 * k) ∧
      topBounceSign m n (m - 2 * k) = rightBounceSign m n (m - 2 * k) ∧
      rightBounceSign m n (m - 2 * k) = bottomBounceSign m n (n - m + 2 * k) := by
  have hm_pos : 0 < m := odd_pos hm
  have h1 : leftBounceSign m n (2 * k) = topBounceSign m n (m - 2 * k) :=
    leftBounceSign_eq_topBounceSign_sub hm_pos hmn hk0 hkm
  have h2 : rightBounceSign m n (m - 2 * k) = leftBounceSign m n (2 * k) :=
    rightBounceSign_sub_eq_leftBounceSign hm hn hk0 hkm
  have h3 : bottomBounceSign m n (n - (m - 2 * k)) = topBounceSign m n (m - 2 * k) :=
    bottomBounceSign_sub_eq_topBounceSign hm hn (by omega) (by omega)
  have hsub : n - m + 2 * k = n - (m - 2 * k) := by omega
  refine ⟨h1, h1.symm.trans h2.symm, ?_⟩
  rw [hsub, h3, h1.symm, h2]

/-! ### 2. Corridor Excision and Almost Reciprocity -/

/-- The bottom bounce at `(n - m, 0)` in an odd-by-odd coprime `m × n` rectangle with `m < n` is
positive. -/
theorem bottomBounceSign_sub_self_eq_one {m n : ℕ} (hm : Odd m) (hn : Odd n) (hmn : m < n)
    (hcop : Nat.Coprime m n) :
    bottomBounceSign m n (n - m) = 1 := by
  have hm_pos : 0 < m := odd_pos hm
  have hn_pos : 0 < n := odd_pos hn
  have hn1_pos : 1 ≤ n - 1 := by omega
  have hn1_lt : n - 1 < n := by omega
  set t := m * (n - 1)
  have ht0 : 0 < t := Nat.mul_pos hm_pos hn1_pos
  have htL : t < Nat.lcm m n := by
    rw [hcop.lcm_eq_mul]
    exact Nat.mul_lt_mul_of_pos_left hn1_lt hm_pos
  have ht_coord_m : billiardCoord m t = 0 := by
    rw [billiardCoord_eq_zero_iff hm_pos]
    refine ⟨(n - 1) / 2, ?_⟩
    have hn_even : 2 * ((n - 1) / 2) = n - 1 := by
      rcases hn with ⟨r, rfl⟩
      omega
    calc
      t = m * (n - 1) := rfl
      _ = m * (2 * ((n - 1) / 2)) := by rw [hn_even]
      _ = 2 * m * ((n - 1) / 2) := by ring
  have ht_eq : t = n * (m - 1) + (n - m) := by
    change m * (n - 1) = n * (m - 1) + (n - m)
    zify [hm_pos, show m ≤ n by omega, show 1 ≤ n by omega]
    ring
  have ht_div_n : t / n = m - 1 := by
    have hzero : (n - m) / n = 0 := Nat.div_eq_of_lt (by omega)
    rw [ht_eq, Nat.mul_add_div hn_pos, hzero, add_zero]
  have ht_mod_n : t % n = n - m := by
    rw [ht_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hm1_even : (m - 1) % 2 = 0 := by
    rcases hm with ⟨r, rfl⟩
    omega
  have ht_coord_n : billiardCoord n t = n - m := by
    simp [billiardCoord_def, hn_pos.ne', ht_div_n, ht_mod_n, hm1_even]
  have ht_pos : billiardPos m n t = (n - m, 0) := by
    simp [billiardPos_def, ht_coord_n, ht_coord_m]
  have ht_dir : billiardDir n t = 1 := by
    simp [billiardDir_def, ht_div_n, hm1_even]
  rw [bottomBounceSign_eq_billiardDir_of_pos hm_pos hn_pos (by omega) (by omega) ht0 htL ht_pos,
    ht_dir]

/-- Corridor-excision time map sending time `s` in `m × d` billiards to the corresponding time
in `m × (d + m)` billiards by inserting `(s / d + 1) / 2` round-trips through the `m × m`
square. -/
def corridorTime (m d s : ℕ) : ℕ :=
  s + 2 * m * ((s / d + 1) / 2)

theorem corridorTime_def (m d s : ℕ) :
    corridorTime m d s = s + 2 * m * ((s / d + 1) / 2) :=
  rfl

/-- `corridorTime` preserves the vertical billiard coordinate of height `m`. -/
theorem billiardCoord_corridorTime_left (m d s : ℕ) :
    billiardCoord m (corridorTime m d s) = billiardCoord m s := by
  rw [corridorTime_def, show 2 * m * ((s / d + 1) / 2) = 2 * ((s / d + 1) / 2) * m by ring]
  exact billiardCoord_add_two_mul m ((s / d + 1) / 2) s

/-- `corridorTime` preserves the vertical billiard direction sign of height `m`. -/
theorem billiardDir_corridorTime_left (m d s : ℕ) :
    billiardDir m (corridorTime m d s) = billiardDir m s := by
  rw [corridorTime_def, show 2 * m * ((s / d + 1) / 2) = 2 * ((s / d + 1) / 2) * m by ring]
  exact billiardDir_add_two_mul m ((s / d + 1) / 2) s

/-- `corridorTime` maps the horizontal coordinate on `[0, d]` identically into `[0, d + m]`. -/
theorem billiardCoord_corridorTime_add {m d s : ℕ} (hd : 0 < d) :
    billiardCoord (d + m) (corridorTime m d s) = billiardCoord d s := by
  have hdm : d * (s / d) + s % d = s := Nat.div_add_mod s d
  have hmod_lt : s % d < d := Nat.mod_lt s hd
  have hdm_pos : 0 < d + m := by omega
  by_cases hpar : (s / d) % 2 = 0
  · have hq : 2 * ((s / d + 1) / 2) = s / d := by omega
    have hct : corridorTime m d s = (d + m) * (s / d) + s % d := by
      calc
        corridorTime m d s = s + m * (2 * ((s / d + 1) / 2)) := by
          rw [corridorTime_def]
          ring
        _ = (d * (s / d) + s % d) + m * (s / d) := by rw [hdm, hq]
        _ = (d + m) * (s / d) + s % d := by ring
    have hdiv : corridorTime m d s / (d + m) = s / d := by
      have hzero : (s % d) / (d + m) = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le hmod_lt (Nat.le_add_right d m))
      rw [hct, Nat.mul_add_div hdm_pos, hzero, add_zero]
    have hmod : corridorTime m d s % (d + m) = s % d := by
      rw [hct, Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_of_lt_of_le hmod_lt (Nat.le_add_right d m))]
    simp [billiardCoord_def, hd.ne', hdiv, hmod, hpar]
  · have hq : 2 * ((s / d + 1) / 2) = s / d + 1 := by omega
    have hct : corridorTime m d s = (d + m) * (s / d) + (m + s % d) := by
      calc
        corridorTime m d s = s + m * (2 * ((s / d + 1) / 2)) := by
          rw [corridorTime_def]
          ring
        _ = (d * (s / d) + s % d) + m * (s / d + 1) := by rw [hdm, hq]
        _ = (d + m) * (s / d) + (m + s % d) := by ring
    have hm_lt : m + s % d < d + m := by omega
    have hdiv : corridorTime m d s / (d + m) = s / d := by
      have hzero : (m + s % d) / (d + m) = 0 := Nat.div_eq_of_lt hm_lt
      rw [hct, Nat.mul_add_div hdm_pos, hzero, add_zero]
    have hmod : corridorTime m d s % (d + m) = m + s % d := by
      rw [hct, Nat.mul_add_mod, Nat.mod_eq_of_lt hm_lt]
    simp only [billiardCoord_def, hdm_pos.ne', hd.ne', ↓reduceIte, hdiv, hmod, hpar]
    omega

/-- `corridorTime` preserves the horizontal direction sign from `[0, d]` to `[0, d + m]`. -/
theorem billiardDir_corridorTime_add {m d s : ℕ} (hd : 0 < d) :
    billiardDir (d + m) (corridorTime m d s) = billiardDir d s := by
  have hdm : d * (s / d) + s % d = s := Nat.div_add_mod s d
  have hmod_lt : s % d < d := Nat.mod_lt s hd
  have hdm_pos : 0 < d + m := by omega
  by_cases hpar : (s / d) % 2 = 0
  · have hq : 2 * ((s / d + 1) / 2) = s / d := by omega
    have hct : corridorTime m d s = (d + m) * (s / d) + s % d := by
      calc
        corridorTime m d s = s + m * (2 * ((s / d + 1) / 2)) := by
          rw [corridorTime_def]
          ring
        _ = (d * (s / d) + s % d) + m * (s / d) := by rw [hdm, hq]
        _ = (d + m) * (s / d) + s % d := by ring
    have hdiv : corridorTime m d s / (d + m) = s / d := by
      have hzero : (s % d) / (d + m) = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le hmod_lt (Nat.le_add_right d m))
      rw [hct, Nat.mul_add_div hdm_pos, hzero, add_zero]
    simp [billiardDir_def, hdiv, hpar]
  · have hq : 2 * ((s / d + 1) / 2) = s / d + 1 := by omega
    have hct : corridorTime m d s = (d + m) * (s / d) + (m + s % d) := by
      calc
        corridorTime m d s = s + m * (2 * ((s / d + 1) / 2)) := by
          rw [corridorTime_def]
          ring
        _ = (d * (s / d) + s % d) + m * (s / d + 1) := by rw [hdm, hq]
        _ = (d + m) * (s / d) + (m + s % d) := by ring
    have hm_lt : m + s % d < d + m := by omega
    have hdiv : corridorTime m d s / (d + m) = s / d := by
      have hzero : (m + s % d) / (d + m) = 0 := Nat.div_eq_of_lt hm_lt
      rw [hct, Nat.mul_add_div hdm_pos, hzero, add_zero]
    simp [billiardDir_def, hdiv, hpar]

/-- For odd `m` and `0 < s < m * d`, `corridorTime m d s` lies in `(0, m * (d + m))`. -/
theorem corridorTime_pos_lt {m d s : ℕ} (hm : Odd m) (hd : 0 < d) (hs0 : 0 < s)
    (hs : s < m * d) :
    0 < corridorTime m d s ∧ corridorTime m d s < m * (d + m) := by
  rw [corridorTime_def]
  refine ⟨by omega, ?_⟩
  have hq_lt : s / d < m := (Nat.div_lt_iff_lt_mul hd).mpr hs
  have hm_eq : 2 * ((m - 1) / 2) = m - 1 := by
    rcases hm with ⟨r, rfl⟩
    omega
  have hdiv_le : (s / d + 1) / 2 ≤ (m - 1) / 2 := by
    rcases hm with ⟨r, rfl⟩
    omega
  have h2m_le : 2 * m * ((s / d + 1) / 2) ≤ m * m := by
    calc
      2 * m * ((s / d + 1) / 2) ≤ 2 * m * ((m - 1) / 2) :=
        Nat.mul_le_mul_left (2 * m) hdiv_le
      _ = m * (2 * ((m - 1) / 2)) := by ring
      _ = m * (m - 1) := by rw [hm_eq]
      _ ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le m 1)
  nlinarith

private lemma coprime_sub_right {m n : ℕ} (hmn : m ≤ n) (hcop : Nat.Coprime m n) :
    Nat.Coprime m (n - m) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.dvd_one.mp
  have h1 : Nat.gcd m (n - m) ∣ m := Nat.gcd_dvd_left m (n - m)
  have h2 : Nat.gcd m (n - m) ∣ n := by
    have hsub := Nat.gcd_dvd_right m (n - m)
    have hadd := dvd_add hsub h1
    rwa [Nat.sub_add_cancel hmn] at hadd
  have h3 := Nat.dvd_gcd h1 h2
  rwa [hcop.gcd_eq_one] at h3

/-- Corridor excision identifies every even bottom bounce sign to the left of `n - m` in `m × n`
billiards with the corresponding bounce sign in `m × (n - m)` billiards. -/
theorem bottomBounceSign_corridor_eq {m n x : ℕ} (hm : Odd m) (hn : Odd n) (hmn : m < n)
    (hcop : Nat.Coprime m n) (hx0 : 0 < x) (hxd : x < n - m) (hx_even : Even x) :
    bottomBounceSign m n x = bottomBounceSign m (n - m) x := by
  have hm_pos : 0 < m := odd_pos hm
  have hn_pos : 0 < n := odd_pos hn
  set d := n - m
  have hd_pos : 0 < d := by omega
  have hdm_eq : d + m = n := by omega
  have hcop_d : Nat.Coprime m d := coprime_sub_right hmn.le hcop
  obtain ⟨s, ⟨hs, hpos_s⟩, _⟩ := exists_bottom_bounce_of_coprime hcop_d hx0 hxd hx_even
  rw [Finset.mem_Ioo] at hs
  have hs_lt : s < m * d := by rw [← hcop_d.lcm_eq_mul]; exact hs.2
  have hct_bounds := corridorTime_pos_lt hm hd_pos hs.1 hs_lt
  set t := corridorTime m d s
  have htL : t < Nat.lcm m n := by
    rw [hcop.lcm_eq_mul, ← hdm_eq]
    exact hct_bounds.2
  have hpos_t : billiardPos m n t = (x, 0) := by
    rw [billiardPos_def, ← hdm_eq, billiardCoord_corridorTime_add hd_pos,
      billiardCoord_corridorTime_left]
    simpa [billiardPos_def] using hpos_s
  have hdir_t : billiardDir n t = billiardDir d s := by
    rw [← hdm_eq]
    exact billiardDir_corridorTime_add hd_pos
  rw [bottomBounceSign_eq_billiardDir_of_pos hm_pos hn_pos hx0 (by omega) hct_bounds.1 htL
      hpos_t,
    bottomBounceSign_eq_billiardDir_of_pos hm_pos hd_pos hx0 hxd hs.1 hs.2 hpos_s, hdir_t]

private lemma prod_Icc_add (f : ℕ → ℤ) (a b : ℕ) (ha : 1 ≤ a) :
    ∏ k ∈ Finset.Icc 1 (a + b), f k =
      (∏ k ∈ Finset.Icc 1 (a - 1), f k) * f a * ∏ j ∈ Finset.Icc 1 b, f (a + j) := by
  induction b with
  | zero =>
    simp only [add_zero, show Finset.Icc 1 0 = ∅ by decide, Finset.prod_empty, mul_one]
    have hsub : a - 1 + 1 = a := by omega
    nth_rw 1 [← hsub]
    rw [Finset.prod_Icc_succ_top (by omega), hsub]
  | succ b ih =>
    rw [show a + (b + 1) = a + b + 1 by omega, Finset.prod_Icc_succ_top (by omega), ih,
      Finset.prod_Icc_succ_top (by omega), show a + b + 1 = a + (b + 1) by omega]
    ring

/-- Almost reciprocity: for odd `m < n`, `(m | n)(n | m) = (m | n - m)`. -/
theorem billiardSym_almost_reciprocity {m n : ℕ} (hm : Odd m) (hn : Odd n) (hmn : m < n) :
    billiardSym m n * billiardSym n m = billiardSym m (n - m) := by
  have hm_pos : 0 < m := odd_pos hm
  have hn_pos : 0 < n := odd_pos hn
  set d := n - m
  have hd_pos : 0 < d := by omega
  by_cases hcop : Nat.Coprime m n
  · have hcop_d : Nat.Coprime m d := coprime_sub_right hmn.le hcop
    have hd_even : Even d := by
      rcases hm with ⟨rm, rfl⟩
      rcases hn with ⟨rn, rfl⟩
      exact ⟨rn - rm, by omega⟩
    have ha1 : 1 ≤ d / 2 := by
      rcases hd_even with ⟨r, hr⟩
      omega
    have hn_div : (n - 1) / 2 = d / 2 + (m - 1) / 2 := by
      rcases hm with ⟨rm, rfl⟩
      rcases hn with ⟨rn, rfl⟩
      omega
    have hd_div : (d - 1) / 2 = d / 2 - 1 := by
      rcases hd_even with ⟨r, hr⟩
      omega
    have hsplit := prod_Icc_add (fun k => bottomBounceSign m n (2 * k)) (d / 2) ((m - 1) / 2) ha1
    rw [← hn_div] at hsplit
    have hleft :
        ∏ k ∈ Finset.Icc 1 (d / 2 - 1), bottomBounceSign m n (2 * k) = billiardSym m d := by
      rw [billiardSym_of_pos_of_coprime hm_pos hd_pos hcop_d, hd_div]
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      exact bottomBounceSign_corridor_eq hm hn hmn hcop (by omega) (by omega) ⟨k, by omega⟩
    have hmid : bottomBounceSign m n (2 * (d / 2)) = 1 := by
      have hd2 : 2 * (d / 2) = d := by
        rcases hd_even with ⟨r, hr⟩
        omega
      rw [hd2]
      exact bottomBounceSign_sub_self_eq_one hm hn hmn hcop
    have hright :
        ∏ j ∈ Finset.Icc 1 ((m - 1) / 2), bottomBounceSign m n (2 * (d / 2 + j)) =
          billiardSym n m := by
      rw [billiardSym_of_pos_of_coprime hn_pos hm_pos hcop.symm]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hj_eq : 2 * (d / 2 + j) = n - m + 2 * j := by
        rcases hd_even with ⟨r, hr⟩
        omega
      rw [hj_eq]
      have hj0 : 0 < 2 * j := by omega
      have hjm : 2 * j < m := by
        rcases hm with ⟨rm, rfl⟩
        omega
      have h4 := four_bounces_eq_sign hm hn hmn hj0 hjm
      rw [← h4.2.2, ← h4.2.1, ← h4.1, leftBounceSign_eq_bottomBounceSign]
    have hsym_mn : billiardSym m n = billiardSym m d * billiardSym n m := by
      rw [billiardSym_of_pos_of_coprime hm_pos hn_pos hcop, hsplit, hleft, hmid, hright, mul_one]
    have hsq : billiardSym n m * billiardSym n m = 1 := by
      rcases billiardSym_eq_one_or_neg_one hn_pos hm_pos hcop.symm with h1 | hm1
      · simp [h1]
      · simp [hm1]
    calc
      billiardSym m n * billiardSym n m =
          billiardSym m d * (billiardSym n m * billiardSym n m) := by rw [hsym_mn]; ring
      _ = billiardSym m d := by rw [hsq, mul_one]
  · have hncop_d : ¬ Nat.Coprime m d := by
      intro hcop_d
      apply hcop
      rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.dvd_one.mp
      have h1 : Nat.gcd m n ∣ m := Nat.gcd_dvd_left m n
      have h2 : Nat.gcd m n ∣ d := Nat.dvd_sub (Nat.gcd_dvd_right m n) h1
      have h3 := Nat.dvd_gcd h1 h2
      rwa [hcop_d.gcd_eq_one] at h3
    rw [billiardSym_eq_zero_of_not_coprime hcop, zero_mul,
      billiardSym_eq_zero_of_not_coprime hncop_d]

/-! ### 3. Even-Denominator Reflection Formula -/

private lemma lcm_even_denom_factors {m d : ℕ} (hm : Odd m) (hd : Even d) (hd0 : 0 < d) :
    (∃ a : ℕ, Nat.lcm m d = 2 * a * m) ∧ (∃ b : ℕ, Nat.lcm m d = (2 * b + 1) * d) := by
  have hm_pos : 0 < m := odd_pos hm
  obtain ⟨a', ha'⟩ := Nat.dvd_lcm_left m d
  obtain ⟨b', hb'⟩ := Nat.dvd_lcm_right m d
  have hgm : Nat.gcd m d * Nat.lcm m d = m * d := Nat.gcd_mul_lcm m d
  have hb_mul : Nat.gcd m d * b' = m := by
    apply Nat.eq_of_mul_eq_mul_left hd0
    calc
      d * (Nat.gcd m d * b') = Nat.gcd m d * (d * b') := by ring
      _ = Nat.gcd m d * Nat.lcm m d := by rw [hb']
      _ = d * m := by rw [hgm]; ring
  have hb_odd : b' % 2 = 1 := by
    rcases hm with ⟨rm, hrm⟩
    have hne : b' % 2 ≠ 0 := by
      intro hb0
      have : (Nat.gcd m d * b') % 2 = 0 := by
        rw [Nat.mul_mod, hb0, mul_zero, Nat.zero_mod]
      omega
    omega
  have ha_mul : Nat.gcd m d * a' = d := by
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    calc
      m * (Nat.gcd m d * a') = Nat.gcd m d * (m * a') := by ring
      _ = Nat.gcd m d * Nat.lcm m d := by rw [ha']
      _ = m * d := by rw [hgm]
  have hg_odd : Nat.gcd m d % 2 = 1 := by
    obtain ⟨c, hc⟩ := Nat.gcd_dvd_left m d
    rcases hm with ⟨rm, hrm⟩
    have hne : Nat.gcd m d % 2 ≠ 0 := by
      intro hg0
      have : (Nat.gcd m d * c) % 2 = 0 := by
        rw [Nat.mul_mod, hg0, zero_mul, Nat.zero_mod]
      omega
    omega
  have ha_even : a' % 2 = 0 := by
    rcases hd with ⟨rd, hrd⟩
    by_contra ha_ne
    have ha1 : a' % 2 = 1 := by omega
    have hprod : (Nat.gcd m d * a') % 2 = 1 := by
      rw [Nat.mul_mod, hg_odd, ha1]
    omega
  refine ⟨⟨a' / 2, ?_⟩, ⟨b' / 2, ?_⟩⟩
  · have ha_eq : a' = 2 * (a' / 2) := by omega
    rw [ha']
    nth_rw 1 [ha_eq]
    ring
  · have hb_eq : b' = 2 * (b' / 2) + 1 := by omega
    rw [hb']
    nth_rw 1 [hb_eq]
    ring

/-- On an odd-by-even rectangle, time reversal about `Nat.lcm m d` reflects across the vertical
line `x = d / 2`. -/
theorem billiardPos_lcm_sub_of_even_denom {m d t : ℕ} (hm : Odd m) (hd : Even d) (hd0 : 0 < d)
    (ht : t ≤ Nat.lcm m d) :
    billiardPos m d (Nat.lcm m d - t) =
      (d - (billiardPos m d t).1, (billiardPos m d t).2) := by
  obtain ⟨⟨a, hLa⟩, ⟨b, hLb⟩⟩ := lcm_even_denom_factors hm hd hd0
  have hx : billiardCoord d (Nat.lcm m d - t) = d - billiardCoord d t := by
    rw [hLb] at ht ⊢
    exact billiardCoord_odd_mul_sub hd0 ht
  have hy : billiardCoord m (Nat.lcm m d - t) = billiardCoord m t := by
    rw [hLa] at ht ⊢
    exact billiardCoord_two_mul_mul_sub m a t ht
  simp only [billiardPos_def, hx, hy]

/-- Reflection symmetry of bottom bounce signs across `x = d / 2` when `m` is odd and `d` is
even. -/
theorem bottomBounceSign_even_denom_refl {m d x : ℕ} (hm : Odd m) (hd : Even d)
    (hx0 : 0 < x) (hxd : x < d) :
    bottomBounceSign m d (d - x) = bottomBounceSign m d x := by
  have hm_pos : 0 < m := odd_pos hm
  have hd_pos : 0 < d := lt_trans hx0 hxd
  obtain ⟨_, ⟨b, hLb⟩⟩ := lcm_even_denom_factors hm hd hd_pos
  set L := Nat.lcm m d
  by_cases hex : ∃ t ∈ Finset.Ioo 0 L, billiardPos m d t = (x, 0)
  · rcases hex with ⟨t, ht, hpos⟩
    rw [Finset.mem_Ioo] at ht
    have hL_sub : L - t ∈ Finset.Ioo 0 L := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
    have hpos' : billiardPos m d (L - t) = (d - x, 0) := by
      rw [billiardPos_lcm_sub_of_even_denom hm hd hd_pos ht.2.le, hpos]
    have hndvd : ¬ d ∣ t := by
      intro hdvd
      have hx_eq : billiardCoord d t = x := by simpa [billiardPos_def] using congr_arg Prod.fst hpos
      rcases (billiardCoord_eq_zero_or_self_iff hd_pos).mpr hdvd with h0 | hd' <;> omega
    have hdir : billiardDir d (L - t) = billiardDir d t := by
      have ht' : t ≤ (2 * b + 1) * d := by rw [← hLb]; exact ht.2.le
      rw [show L - t = (2 * b + 1) * d - t by rw [hLb]]
      exact billiardDir_odd_mul_sub hd_pos ht' hndvd
    rw [bottomBounceSign_eq_billiardDir_of_pos hm_pos hd_pos (by omega) (by omega)
        (Finset.mem_Ioo.mp hL_sub).1 (Finset.mem_Ioo.mp hL_sub).2 hpos',
      bottomBounceSign_eq_billiardDir_of_pos hm_pos hd_pos hx0 hxd ht.1 ht.2 hpos, hdir]
  · have hbot0 : bottomBounceSign m d x = 0 := by
      simp only [bottomBounceSign_def, hx0, hxd, and_self, ↓reduceIte]
      refine Finset.sum_eq_zero fun t ht => ?_
      split_ifs with h
      · exfalso
        exact hex ⟨t, ht, h⟩
      · rfl
    have hrefl0 : bottomBounceSign m d (d - x) = 0 := by
      simp only [bottomBounceSign_def, show 0 < d - x by omega, show d - x < d by omega,
        and_self, ↓reduceIte]
      refine Finset.sum_eq_zero fun s hs => ?_
      split_ifs with h
      · exfalso
        rw [Finset.mem_Ioo] at hs
        have hbounds := billiardPos_bounds m d s
        have hLs : billiardPos m d (L - s) = (x, 0) := by
          rw [billiardPos_lcm_sub_of_even_denom hm hd hd_pos hs.2.le, h]
          simp only [Prod.mk.injEq, and_true]
          omega
        exact hex ⟨L - s, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hLs⟩
      · rfl
    rw [hbot0, hrefl0]

/-- When `4 ∣ d` (`d > 0`), `m` is odd, and `Nat.Coprime m d`, the midpoint bounce `(d / 2, 0)`
occurs at `t = m * (d / 2)` with sign `(-1) ^ ((m - 1) / 2)`. -/
theorem bottomBounceSign_midpoint_eq {m d : ℕ} (hm : Odd m) (hd4 : d % 4 = 0) (hd0 : 0 < d)
    (hcop : Nat.Coprime m d) :
    bottomBounceSign m d (d / 2) = (-1 : ℤ) ^ ((m - 1) / 2) := by
  have hm_pos : 0 < m := odd_pos hm
  have hd2_pos : 0 < d / 2 := by omega
  have hd2_lt : d / 2 < d := by omega
  set t₀ := m * (d / 2)
  have ht0_pos : 0 < t₀ := by
    change 0 < m * (d / 2)
    nlinarith
  have ht0_lt : t₀ < Nat.lcm m d := by
    rw [hcop.lcm_eq_mul]
    change m * (d / 2) < m * d
    nlinarith
  have ht0_m : billiardCoord m t₀ = 0 := by
    rw [billiardCoord_eq_zero_iff hm_pos]
    refine ⟨d / 4, ?_⟩
    have hd2_eq : d / 2 = 2 * (d / 4) := by omega
    calc
      t₀ = m * (d / 2) := rfl
      _ = m * (2 * (d / 4)) := by rw [hd2_eq]
      _ = 2 * m * (d / 4) := by ring
  have hm_eq : m = 2 * ((m - 1) / 2) + 1 := by
    rcases hm with ⟨r, rfl⟩
    omega
  have hd_eq : 2 * (d / 2) = d := by omega
  have ht0_eq : t₀ = d * ((m - 1) / 2) + d / 2 := by
    change m * (d / 2) = d * ((m - 1) / 2) + d / 2
    calc
      m * (d / 2) = (2 * ((m - 1) / 2) + 1) * (d / 2) := by rw [← hm_eq]
      _ = 2 * (d / 2) * ((m - 1) / 2) + d / 2 := by ring
      _ = d * ((m - 1) / 2) + d / 2 := by rw [hd_eq]
  have ht0_div : t₀ / d = (m - 1) / 2 := by
    rw [ht0_eq, Nat.mul_add_div hd0, Nat.div_eq_of_lt hd2_lt, add_zero]
  have ht0_mod : t₀ % d = d / 2 := by
    rw [ht0_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hd2_lt]
  have ht0_d : billiardCoord d t₀ = d / 2 := by
    simp only [billiardCoord_def, hd0.ne', ↓reduceIte, ht0_div, ht0_mod]
    split_ifs <;> omega
  have ht0_pos_eq : billiardPos m d t₀ = (d / 2, 0) := by
    simp [billiardPos_def, ht0_d, ht0_m]
  rw [bottomBounceSign_eq_billiardDir_of_pos hm_pos hd0 hd2_pos hd2_lt ht0_pos ht0_lt ht0_pos_eq]
  simp only [billiardDir_def, ht0_div]
  rcases Nat.even_or_odd ((m - 1) / 2) with hev | hodd
  · have hmod0 : ((m - 1) / 2) % 2 = 0 := Nat.even_iff.mp hev
    simp [hmod0, hev.neg_one_pow]
  · have hmod1 : ((m - 1) / 2) % 2 ≠ 0 := by
      rw [Nat.odd_iff.mp hodd]
      decide
    simp [hmod1, hodd.neg_one_pow]

private lemma bottomBounceSign_sq_eq_one {m n x : ℕ} (hm : 0 < m) (hx0 : 0 < x) (hxn : x < n)
    (hx_even : Even x) (hcop : Nat.Coprime m n) :
    bottomBounceSign m n x ^ 2 = 1 := by
  obtain ⟨t, ⟨ht, hpos⟩, _⟩ := exists_bottom_bounce_of_coprime hcop hx0 hxn hx_even
  rw [Finset.mem_Ioo] at ht
  rw [bottomBounceSign_eq_billiardDir_of_pos hm (lt_trans hx0 hxn) hx0 hxn ht.1 ht.2 hpos,
    billiardDir_sq]

private lemma prod_Icc_split_right (f : ℕ → ℤ) (a b : ℕ) :
    ∏ k ∈ Finset.Icc 1 (a + b), f k =
      (∏ k ∈ Finset.Icc 1 a, f k) * ∏ j ∈ Finset.Icc 1 b, f (a + j) := by
  induction b with
  | zero =>
    simp only [add_zero, show Finset.Icc 1 0 = ∅ by decide, Finset.prod_empty, mul_one]
  | succ b ih =>
    rw [show a + (b + 1) = a + b + 1 by omega, Finset.prod_Icc_succ_top (by omega), ih,
      Finset.prod_Icc_succ_top (by omega), show a + b + 1 = a + (b + 1) by omega]
    ring

private lemma prod_Icc_refl_eq {r : ℕ} (f g : ℕ → ℤ)
    (h : ∀ j ∈ Finset.Icc 1 r, f (r + 1 - j) = g j) :
    ∏ j ∈ Finset.Icc 1 r, f j = ∏ j ∈ Finset.Icc 1 r, g j := by
  symm
  refine Finset.prod_bij (fun j _ => r + 1 - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_Icc] at hj₁ hj₂
    omega
  · intro y hy
    rw [Finset.mem_Icc] at hy
    exact ⟨r + 1 - y, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    exact (h j hj).symm

/-- Even-denominator evaluation: for odd `m` and even `d > 0` coprime to `m`, `(m | d)` equals
`1` when `d ≡ 2 (mod 4)` and `(-1) ^ ((m - 1) / 2)` when `d ≡ 0 (mod 4)`. -/
theorem billiardSym_even_denom {m d : ℕ} (hm : Odd m) (hd : Even d) (hd0 : 0 < d)
    (hcop : Nat.Coprime m d) :
    billiardSym m d = if d % 4 = 2 then 1 else (-1) ^ ((m - 1) / 2) := by
  have hm_pos : 0 < m := odd_pos hm
  rw [billiardSym_of_pos_of_coprime hm_pos hd0 hcop]
  have hd_mod2 : d % 2 = 0 := Nat.even_iff.mp hd
  have hd_mod4 : d % 4 = 2 ∨ d % 4 = 0 := by omega
  rcases hd_mod4 with hd4 | hd4
  · simp only [hd4, ↓reduceIte]
    set q := d / 4
    have hd_eq : d = 4 * q + 2 := by omega
    have hdiv_eq : (d - 1) / 2 = q + q := by omega
    rw [hdiv_eq, prod_Icc_split_right]
    have hrefl :
        ∏ j ∈ Finset.Icc 1 q, bottomBounceSign m d (2 * (q + j)) =
          ∏ j ∈ Finset.Icc 1 q, bottomBounceSign m d (2 * j) := by
      refine prod_Icc_refl_eq (fun j => bottomBounceSign m d (2 * (q + j)))
        (fun j => bottomBounceSign m d (2 * j)) fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hsub : 2 * (q + (q + 1 - j)) = d - 2 * j := by omega
      rw [hsub]
      exact bottomBounceSign_even_denom_refl hm hd (by omega) (by omega)
    rw [hrefl, ← sq, ← Finset.prod_pow]
    refine Finset.prod_eq_one fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    exact bottomBounceSign_sq_eq_one hm_pos (by omega) (by omega) ⟨k, by omega⟩ hcop
  · have hne2 : d % 4 ≠ 2 := by omega
    simp only [hne2, ↓reduceIte]
    set q := d / 4
    have hq1 : 1 ≤ q := by omega
    have hd_eq : d = 4 * q := by omega
    have hdiv_eq : (d - 1) / 2 = q + (q - 1) := by omega
    rw [hdiv_eq, prod_Icc_add _ q (q - 1) hq1]
    have hrefl :
        ∏ j ∈ Finset.Icc 1 (q - 1), bottomBounceSign m d (2 * (q + j)) =
          ∏ j ∈ Finset.Icc 1 (q - 1), bottomBounceSign m d (2 * j) := by
      refine prod_Icc_refl_eq (fun j => bottomBounceSign m d (2 * (q + j)))
        (fun j => bottomBounceSign m d (2 * j)) fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hsub : 2 * (q + ((q - 1) + 1 - j)) = d - 2 * j := by omega
      rw [hsub]
      exact bottomBounceSign_even_denom_refl hm hd (by omega) (by omega)
    have hmid : bottomBounceSign m d (2 * q) = (-1 : ℤ) ^ ((m - 1) / 2) := by
      rw [show 2 * q = d / 2 by omega]
      exact bottomBounceSign_midpoint_eq hm hd4 hd0 hcop
    have hsq : (∏ k ∈ Finset.Icc 1 (q - 1), bottomBounceSign m d (2 * k)) ^ 2 = 1 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_eq_one fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      exact bottomBounceSign_sq_eq_one hm_pos (by omega) (by omega) ⟨k, by omega⟩ hcop
    calc
      (∏ k ∈ Finset.Icc 1 (q - 1), bottomBounceSign m d (2 * k)) *
          bottomBounceSign m d (2 * q) *
          ∏ j ∈ Finset.Icc 1 (q - 1), bottomBounceSign m d (2 * (q + j)) =
          (∏ k ∈ Finset.Icc 1 (q - 1), bottomBounceSign m d (2 * k)) ^ 2 *
            (-1 : ℤ) ^ ((m - 1) / 2) := by
        rw [hrefl, hmid]
        ring
      _ = (-1 : ℤ) ^ ((m - 1) / 2) := by rw [hsq, one_mul]

/-! ### 4. Billiard Reciprocity and Law of Quadratic Reciprocity -/

private lemma neg_one_pow_quarter_mul {m n : ℕ} (hm : Odd m) (hn : Odd n) (hmn : m < n) :
    (if (n - m) % 4 = 2 then (1 : ℤ) else (-1) ^ ((m - 1) / 2)) =
      (-1) ^ ((m - 1) * (n - 1) / 4) := by
  set a := (m - 1) / 2
  set b := (n - 1) / 2
  have hm_eq : m = 2 * a + 1 := by
    rcases hm with ⟨r, rfl⟩
    omega
  have hn_eq : n = 2 * b + 1 := by
    rcases hn with ⟨r, rfl⟩
    omega
  have h4 : (m - 1) * (n - 1) = 4 * (a * b) := by
    rw [hm_eq, hn_eq, Nat.add_sub_cancel, Nat.add_sub_cancel]
    ring
  rw [h4, Nat.mul_div_right _ (by decide)]
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
  · have ha0 : a % 2 = 0 := Nat.even_iff.mp ha
    have hb0 : b % 2 = 0 := Nat.even_iff.mp hb
    have hmod : (n - m) % 4 = 0 := by omega
    have hne : (n - m) % 4 ≠ 2 := by omega
    have hab : Even (a * b) := ha.mul_right b
    simp [hne, ha.neg_one_pow, hab.neg_one_pow]
  · have ha0 : a % 2 = 0 := Nat.even_iff.mp ha
    have hb1 : b % 2 = 1 := Nat.odd_iff.mp hb
    have hmod : (n - m) % 4 = 2 := by omega
    have hab : Even (a * b) := ha.mul_right b
    simp [hmod, hab.neg_one_pow]
  · have ha1 : a % 2 = 1 := Nat.odd_iff.mp ha
    have hb0 : b % 2 = 0 := Nat.even_iff.mp hb
    have hmod : (n - m) % 4 = 2 := by omega
    have hab : Even (a * b) := hb.mul_left a
    simp [hmod, hab.neg_one_pow]
  · have ha1 : a % 2 = 1 := Nat.odd_iff.mp ha
    have hb1 : b % 2 = 1 := Nat.odd_iff.mp hb
    have hmod : (n - m) % 4 = 0 := by omega
    have hne : (n - m) % 4 ≠ 2 := by omega
    have hab : Odd (a * b) := ha.mul hb
    simp [hne, ha.neg_one_pow, hab.neg_one_pow]

/-- General billiard reciprocity: for coprime odd positive integers `m` and `n`,
`(m | n) * (n | m) = (-1) ^ ((m - 1) * (n - 1) / 4)`. -/
theorem billiardSym_reciprocity {m n : ℕ} (hm : Odd m) (hn : Odd n) (hcop : Nat.Coprime m n) :
    billiardSym m n * billiardSym n m = (-1) ^ ((m - 1) * (n - 1) / 4) := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · have hcop_d : Nat.Coprime m (n - m) := coprime_sub_right hlt.le hcop
    have hd_even : Even (n - m) := by
      rcases hm with ⟨rm, rfl⟩
      rcases hn with ⟨rn, rfl⟩
      exact ⟨rn - rm, by omega⟩
    rw [billiardSym_almost_reciprocity hm hn hlt,
      billiardSym_even_denom hm hd_even (by omega) hcop_d]
    exact neg_one_pow_quarter_mul hm hn hlt
  · have hm1 : m = 1 := (Nat.coprime_self m).mp hcop
    subst hm1
    have hcop1 : Nat.Coprime 1 1 := by decide
    rw [billiardSym_of_pos_of_coprime (by decide) (by decide) hcop1]
    simp
  · have hcop_d : Nat.Coprime n (m - n) := coprime_sub_right hgt.le hcop.symm
    have hd_even : Even (m - n) := by
      rcases hm with ⟨rm, rfl⟩
      rcases hn with ⟨rn, rfl⟩
      exact ⟨rm - rn, by omega⟩
    rw [mul_comm (billiardSym m n), billiardSym_almost_reciprocity hn hm hgt,
      billiardSym_even_denom hn hd_even (by omega) hcop_d,
      mul_comm (m - 1) (n - 1)]
    exact neg_one_pow_quarter_mul hn hm hgt

/-- Law of Quadratic Reciprocity proved via arithmetic billiards: for distinct odd primes `p`
and `q`, `legendreSym q p * legendreSym p q = (-1) ^ ((p - 1) * (q - 1) / 4)`. -/
theorem quadratic_reciprocity_via_billiards (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1) ^ ((p - 1) * (q - 1) / 4) := by
  have hp_prime : p.Prime := Fact.out
  have hq_prime : q.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp
  have hq_odd : Odd q := hq_prime.odd_of_ne_two hq
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hpq
  rw [← billiardSym_eq_legendreSym hp_prime.pos q,
    ← billiardSym_eq_legendreSym hq_prime.pos p]
  exact billiardSym_reciprocity hp_odd hq_odd hcop

/-! ### 5. Concrete Witnesses -/

/-- Concrete four-bounce symmetry witness (`m = 7, n = 11, k = 2`): the four bounces
`(0, 4)`, `(3, 7)`, `(11, 3)`, and `(8, 0)` all have sign `-1`. -/
theorem four_bounces_seven_eleven_witness :
    leftBounceSign 7 11 4 = -1 ∧
      topBounceSign 7 11 3 = -1 ∧
      rightBounceSign 7 11 3 = -1 ∧
      bottomBounceSign 7 11 8 = -1 := by
  have h4 := four_bounces_eq_sign (m := 7) (n := 11) (k := 2)
    ⟨3, by decide⟩ ⟨5, by decide⟩ (by decide) (by decide) (by decide)
  norm_num at h4
  have hpos : billiardPos 7 11 66 = (0, 4) := by decide
  have hl : leftBounceSign 7 11 4 = -1 := by
    rw [leftBounceSign_eq_billiardDir_of_pos (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hpos]
    decide
  omega

/-- Non-coprime zero-bounce witness for `four_bounces_eq_sign` (`m = 3, n = 9, k = 1`): none of
`(0, 2)`, `(1, 3)`, `(9, 1)`, `(8, 0)` are visited before `Nat.lcm 3 9 = 9`, so all four bounce
signs vanish. -/
theorem four_bounces_noncoprime_witness :
    leftBounceSign 3 9 2 = 0 ∧
      topBounceSign 3 9 1 = 0 ∧
      rightBounceSign 3 9 1 = 0 ∧
      bottomBounceSign 3 9 8 = 0 := by
  have h4 := four_bounces_eq_sign (m := 3) (n := 9) (k := 1)
    ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide) (by decide)
  norm_num at h4
  have hl : leftBounceSign 3 9 2 = 0 := by decide
  omega

/-- Almost-reciprocity witnesses: `(5 | 7)(7 | 5) = (5 | 2) = 1` and
`(3 | 7)(7 | 3) = (3 | 4) = -1`. -/
theorem almost_reciprocity_witnesses :
    (billiardSym 5 7 * billiardSym 7 5 = billiardSym 5 2 ∧ billiardSym 5 2 = 1) ∧
      (billiardSym 3 7 * billiardSym 7 3 = billiardSym 3 4 ∧ billiardSym 3 4 = -1) := by
  have h57 := billiardSym_almost_reciprocity (m := 5) (n := 7)
    ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
  have h37 := billiardSym_almost_reciprocity (m := 3) (n := 7)
    ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
  have h52 : billiardSym 5 2 = 1 := by
    rw [billiardSym_even_denom ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)]
    decide
  have h34 : billiardSym 3 4 = -1 := by
    rw [billiardSym_even_denom ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)]
    decide
  norm_num at h57 h37
  exact ⟨⟨h57, h52⟩, ⟨h37, h34⟩⟩

/-- Concrete quadratic reciprocity witnesses proved via `quadratic_reciprocity_via_billiards`:
`(5 | 7)(7 | 5) = 1` and `(3 | 7)(7 | 3) = -1`. -/
theorem quadratic_reciprocity_witnesses :
    @legendreSym 7 ⟨by decide⟩ 5 * @legendreSym 5 ⟨by decide⟩ 7 = 1 ∧
      @legendreSym 7 ⟨by decide⟩ 3 * @legendreSym 3 ⟨by decide⟩ 7 = -1 := by
  have h57 := @quadratic_reciprocity_via_billiards 5 7 ⟨by decide⟩ ⟨by decide⟩
    (by decide) (by decide) (by decide)
  have h37 := @quadratic_reciprocity_via_billiards 3 7 ⟨by decide⟩ ⟨by decide⟩
    (by decide) (by decide) (by decide)
  norm_num at h57 h37
  exact ⟨h57, h37⟩

end Papers.arxiv_2401_17135
