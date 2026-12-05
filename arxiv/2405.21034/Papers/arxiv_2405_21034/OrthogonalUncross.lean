module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. B. Mitchell, Linh Nguyen,
   "Multirobot Watchman Routes in a Simple Polygon", arXiv:2405.21034,
   https://arxiv.org/abs/2405.21034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unit-Circle Crossing Geometry and Non-Crossing Hamiltonian Cycles

This module provides the elementary planar Euclidean geometry and combinatorics used to uncross
cut-visitation permutations in the proof of **Corollary 1** (`OrthogonalCorollary1`):

1. **Regular `N`-gon crossing inequality** (`circPt_norm_lt_of_cycleCrosses`): any two strictly
   alternating chords on the regular `N`-gon on the unit circle `S¹ ⊆ ℂ` have strictly larger
   sum of Euclidean lengths than either uncrossed pairing.
2. **Combinatorial non-crossing cycle theorem** (`no_crossing_cycle_is_id_or_rev`): any
   Hamiltonian cycle on `Fin (r + 1)` rooted at `0` with no pair of strictly crossing edges
   traverses `Fin r` either in strictly increasing (`id`) or strictly decreasing (`Fin.rev`)
   order.

## Main definitions
* `circPt`: the `m`-th vertex of the regular `N`-gon on the unit circle in `ℂ`.
* `CycleCrosses`: strict cyclic alternation predicate for two chords `{a, b}` and `{c, d}` on
  `Fin N`.
* `liftPerm`: lift of `π : Equiv.Perm (Fin r)` to a bijection `Fin (r + 1) ≃ Fin (r + 1)` fixing
  `0`.

## Main results
* `circPt_norm_lt_of_cycleCrosses`: uncrossing two alternating chords strictly shortens their
  total Euclidean length on the unit circle.
* `no_crossing_cycle_is_id_or_rev`: a non-crossing rooted Hamiltonian cycle on `Fin (r + 1)`
  induces either the identity or the reversal permutation on `Fin r`.
-/

namespace Papers.arxiv_2405_21034

public section

/-- 2D determinant / cross product on `ℂ`. -/
private def cross2 (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

/-- Strict triangle inequality for non-collinear complex vectors (`cross2 u v ≠ 0`). -/
private lemma norm_add_lt_of_cross2_ne_zero {u v : ℂ} (h : cross2 u v ≠ 0) :
    ‖u + v‖ < ‖u‖ + ‖v‖ := by
  refine lt_of_le_of_ne (norm_add_le u v) fun heq ↦ ?_
  have hsq : ‖u + v‖ ^ 2 = (‖u‖ + ‖v‖) ^ 2 := by rw [heq]
  have h1 : ‖u + v‖ ^ 2 = u.re ^ 2 + u.im ^ 2 + (v.re ^ 2 + v.im ^ 2) +
      2 * (u.re * v.re + u.im * v.im) := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.add_re, Complex.add_im]; ring
  have h2 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h3 : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hdot : ‖u‖ * ‖v‖ = u.re * v.re + u.im * v.im := by nlinarith
  have hsq2 : (‖u‖ * ‖v‖) ^ 2 = (u.re * v.re + u.im * v.im) ^ 2 := by rw [hdot]
  have hprod : (‖u‖ * ‖v‖) ^ 2 = (u.re ^ 2 + u.im ^ 2) * (v.re ^ 2 + v.im ^ 2) := by
    rw [mul_pow, h2, h3]
  have hcr : (cross2 u v) ^ 2 = 0 := by unfold cross2; nlinarith
  exact h (sq_eq_zero_iff.mp hcr)

/-- The `m`-th vertex of the regular `N`-gon on the unit circle. -/
noncomputable def circPt (N : ℕ) (m : Fin N) : ℂ :=
  ⟨Real.cos (2 * Real.pi * (m : ℝ) / N), Real.sin (2 * Real.pi * (m : ℝ) / N)⟩

/-- Positive orientation of any strictly increasing triple on the unit circle. -/
private lemma cross2_circPt_pos {N : ℕ} {a b c : Fin N} (hab : a < b) (hbc : b < c) :
    0 < cross2 (circPt N b - circPt N a) (circPt N c - circPt N a) := by
  have hN : (0 : ℝ) < N :=
    Nat.cast_pos.mpr (lt_trans (Nat.zero_le a.1 |>.trans_lt (hab.trans hbc)) c.isLt)
  let θa := 2 * Real.pi * (a : ℝ) / N
  let θb := 2 * Real.pi * (b : ℝ) / N
  let θc := 2 * Real.pi * (c : ℝ) / N
  let α := Real.pi * ((b : ℝ) - (a : ℝ)) / N
  let β := Real.pi * ((c : ℝ) - (b : ℝ)) / N
  have hba : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hab)
  have hcb : (0 : ℝ) < (c : ℝ) - (b : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hbc)
  have hca_lt : (c : ℝ) - (a : ℝ) < N := by
    have hc : (c : ℝ) < N := Nat.cast_lt.mpr c.isLt
    linarith [Nat.cast_nonneg (α := ℝ) a.1]
  have hα_pos : 0 < α := div_pos (mul_pos Real.pi_pos hba) hN
  have hβ_pos : 0 < β := div_pos (mul_pos Real.pi_pos hcb) hN
  have hαβ_lt : α + β < Real.pi := by
    have heq : α + β = Real.pi * (((c : ℝ) - (a : ℝ)) / N) := by dsimp only [α, β]; ring
    rw [heq]
    exact (mul_lt_mul_of_pos_left ((div_lt_one hN).mpr hca_lt) Real.pi_pos).trans_eq (mul_one _)
  have hid : cross2 (circPt N b - circPt N a) (circPt N c - circPt N a) =
      4 * Real.sin α * Real.sin β * Real.sin (α + β) := by
    have hstep1 : cross2 (circPt N b - circPt N a) (circPt N c - circPt N a) =
        Real.sin (θc - θb) + Real.sin (θb - θa) - Real.sin (θc - θa) := by
      unfold cross2 circPt
      simp only [Complex.sub_re, Complex.sub_im]
      rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
      dsimp only [θa, θb, θc]; ring
    have h1 : θb - θa = 2 * α := by dsimp only [θa, θb, α]; ring
    have h2 : θc - θb = 2 * β := by dsimp only [θb, θc, β]; ring
    have h3 : θc - θa = 2 * α + 2 * β := by dsimp only [θa, θc, α, β]; ring
    rw [hstep1, h1, h2, h3, Real.sin_add, Real.sin_two_mul, Real.sin_two_mul,
      Real.cos_two_mul, Real.cos_two_mul, Real.sin_add]
    have hca : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
    have hcb : Real.cos β ^ 2 = 1 - Real.sin β ^ 2 := by linarith [Real.sin_sq_add_cos_sq β]
    rw [hca, hcb]; ring
  rw [hid]
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith)
  have hsβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ_pos (by linarith)
  have hsαβ : 0 < Real.sin (α + β) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hαβ_lt
  positivity

/-- Crossing chords `(a, c)` and `(b, d)` on the regular `N`-gon (`a < b < c < d`) have strictly
larger total Euclidean length than either uncrossed pairing `{(a, b), (c, d)}` or
`{(a, d), (b, c)}`. -/
private lemma circPt_crossing_norm_lt {N : ℕ} {a b c d : Fin N}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ‖circPt N a - circPt N b‖ + ‖circPt N c - circPt N d‖ <
      ‖circPt N a - circPt N c‖ + ‖circPt N b - circPt N d‖ ∧
    ‖circPt N a - circPt N d‖ + ‖circPt N b - circPt N c‖ <
      ‖circPt N a - circPt N c‖ + ‖circPt N b - circPt N d‖ := by
  let za := circPt N a
  let zb := circPt N b
  let zc := circPt N c
  let zd := circPt N d
  have hs₁_neg : cross2 (zc - za) (zb - za) < 0 := by
    have hpos := cross2_circPt_pos hab hbc
    have hskew : cross2 (zc - za) (zb - za) = -cross2 (zb - za) (zc - za) := by unfold cross2; ring
    linarith
  have hs₂_pos : 0 < cross2 (zc - za) (zd - za) := cross2_circPt_pos (hab.trans hbc) hcd
  have hu₁_pos : 0 < cross2 (zd - zb) (za - zb) := by
    have hpos := cross2_circPt_pos hab (hbc.trans hcd)
    have heq : cross2 (zd - zb) (za - zb) = cross2 (zb - za) (zd - za) := by
      unfold cross2; simp only [Complex.sub_re, Complex.sub_im]; ring
    linarith
  have hu₂_neg : cross2 (zd - zb) (zc - zb) < 0 := by
    have hpos := cross2_circPt_pos hbc hcd
    have heq : cross2 (zd - zb) (zc - zb) = -cross2 (zc - zb) (zd - zb) := by unfold cross2; ring
    linarith
  let det := cross2 (zc - za) (zd - zb)
  have hdet_s : det = cross2 (zc - za) (zd - za) - cross2 (zc - za) (zb - za) := by
    unfold det cross2; simp only [Complex.sub_re, Complex.sub_im]; ring
  have hdet_u : det = cross2 (zd - zb) (za - zb) - cross2 (zd - zb) (zc - zb) := by
    unfold det cross2; simp only [Complex.sub_re, Complex.sub_im]; ring
  have hdet_pos : 0 < det := by linarith
  let t := -cross2 (zc - za) (zb - za) / det
  let s := cross2 (zd - zb) (za - zb) / det
  have ht0 : 0 < t := div_pos (by linarith) hdet_pos
  have ht1 : t < 1 := (div_lt_one hdet_pos).mpr (by linarith)
  have hs0 : 0 < s := div_pos hu₁_pos hdet_pos
  have hs1 : s < 1 := (div_lt_one hdet_pos).mpr (by linarith)
  let p := (1 - t) • zb + t • zd
  let p' := (1 - s) • za + s • zc
  have hp_eq : p = p' := by
    have hc1 : cross2 (zc - za) (p - p') = 0 := by
      have hre : (p - p').re = (1 - t) * zb.re + t * zd.re - (1 - s) * za.re - s * zc.re := by
        dsimp only [p, p']; simp only [Complex.sub_re, Complex.add_re, Complex.real_smul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
      have him : (p - p').im = (1 - t) * zb.im + t * zd.im - (1 - s) * za.im - s * zc.im := by
        dsimp only [p, p']; simp only [Complex.sub_im, Complex.add_im, Complex.real_smul,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; ring
      unfold cross2; rw [hre, him]
      have hlin : (zc - za).re * ((1 - t) * zb.im + t * zd.im - (1 - s) * za.im - s * zc.im) -
          (zc - za).im * ((1 - t) * zb.re + t * zd.re - (1 - s) * za.re - s * zc.re) =
          (1 - t) * cross2 (zc - za) (zb - za) + t * cross2 (zc - za) (zd - za) := by
        unfold cross2; simp only [Complex.sub_re, Complex.sub_im]; ring
      rw [hlin]; dsimp only [t]; field_simp [hdet_pos.ne']; rw [hdet_s]; ring
    have hc2 : cross2 (zd - zb) (p - p') = 0 := by
      have hre : (p - p').re = (1 - t) * zb.re + t * zd.re - (1 - s) * za.re - s * zc.re := by
        dsimp only [p, p']; simp only [Complex.sub_re, Complex.add_re, Complex.real_smul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
      have him : (p - p').im = (1 - t) * zb.im + t * zd.im - (1 - s) * za.im - s * zc.im := by
        dsimp only [p, p']; simp only [Complex.sub_im, Complex.add_im, Complex.real_smul,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; ring
      unfold cross2; rw [hre, him]
      have hlin : (zd - zb).re * ((1 - t) * zb.im + t * zd.im - (1 - s) * za.im - s * zc.im) -
          (zd - zb).im * ((1 - t) * zb.re + t * zd.re - (1 - s) * za.re - s * zc.re) =
          -(1 - s) * cross2 (zd - zb) (za - zb) - s * cross2 (zd - zb) (zc - zb) := by
        unfold cross2; simp only [Complex.sub_re, Complex.sub_im]; ring
      rw [hlin]; dsimp only [s]; field_simp [hdet_pos.ne']; rw [hdet_u]; ring
    have hre0 : det * (p - p').re = 0 := by
      unfold det cross2 at hc1 hc2 ⊢; linear_combination (zd - zb).re * hc1 - (zc - za).re * hc2
    have him0 : det * (p - p').im = 0 := by
      unfold det cross2 at hc1 hc2 ⊢; linear_combination (zd - zb).im * hc1 - (zc - za).im * hc2
    exact sub_eq_zero.mp (Complex.ext ((mul_eq_zero.mp hre0).resolve_left hdet_pos.ne')
      ((mul_eq_zero.mp him0).resolve_left hdet_pos.ne'))
  have hpa : za - p = (-s) • (zc - za) := by
    rw [hp_eq]; dsimp only [p']; simp only [Complex.real_smul]; push_cast; ring
  have hpc : p - zc = (s - 1) • (zc - za) := by
    rw [hp_eq]; dsimp only [p']; simp only [Complex.real_smul]; push_cast; ring
  have hpb : p - zb = t • (zd - zb) := by
    dsimp only [p]; simp only [Complex.real_smul]; push_cast; ring
  have hpd : zd - p = (1 - t) • (zd - zb) := by
    dsimp only [p]; simp only [Complex.real_smul]; push_cast; ring
  have hac_eq : ‖za - p‖ + ‖p - zc‖ = ‖za - zc‖ := by
    rw [hpa, hpc, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_neg (by linarith), abs_of_neg (by linarith), norm_sub_rev zc za]; ring
  have hbd_eq : ‖zb - p‖ + ‖p - zd‖ = ‖zb - zd‖ := by
    rw [norm_sub_rev zb p, norm_sub_rev p zd, hpb, hpd, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos ht0, abs_of_pos (by linarith), norm_sub_rev zd zb]; ring
  have hcr_smul : ∀ (α β : ℝ), cross2 (α • (zc - za)) (β • (zd - zb)) = α * β * det := fun α β ↦ by
    dsimp only [det]; unfold cross2
    simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
  have h1 : ‖za - zb‖ < ‖za - p‖ + ‖p - zb‖ := by
    rw [show za - zb = (za - p) + (p - zb) by ring]
    apply norm_add_lt_of_cross2_ne_zero
    rw [hpa, hpb, hcr_smul]; exact mul_ne_zero (mul_ne_zero (by linarith) ht0.ne') hdet_pos.ne'
  have h2 : ‖zc - zd‖ < ‖zc - p‖ + ‖p - zd‖ := by
    rw [show zc - zd = (zc - p) + (p - zd) by ring, norm_sub_rev zc p, norm_sub_rev p zd]
    have hpc' : zc - p = (1 - s) • (zc - za) := by rw [← neg_sub, hpc, ← neg_smul]; ring_nf
    have hpd' : p - zd = (t - 1) • (zd - zb) := by rw [← neg_sub, hpd, ← neg_smul]; ring_nf
    have hlt : ‖(zc - p) + (p - zd)‖ < ‖zc - p‖ + ‖p - zd‖ := by
      apply norm_add_lt_of_cross2_ne_zero
      rw [hpc', hpd', hcr_smul]
      exact mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) hdet_pos.ne'
    simpa only [norm_sub_rev zc p, norm_sub_rev p zd] using hlt
  have h3 : ‖za - zd‖ < ‖za - p‖ + ‖p - zd‖ := by
    rw [show za - zd = (za - p) + (p - zd) by ring]
    have hpd' : p - zd = (t - 1) • (zd - zb) := by rw [← neg_sub, hpd, ← neg_smul]; ring_nf
    apply norm_add_lt_of_cross2_ne_zero
    rw [hpa, hpd', hcr_smul]
    exact mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) hdet_pos.ne'
  have h4 : ‖zb - zc‖ < ‖zb - p‖ + ‖p - zc‖ := by
    rw [show zb - zc = (zb - p) + (p - zc) by ring]
    have hpb' : zb - p = (-t) • (zd - zb) := by rw [← neg_sub, hpb, ← neg_smul]
    apply norm_add_lt_of_cross2_ne_zero
    have hskew : cross2 (zb - p) (p - zc) = -cross2 (p - zc) (zb - p) := by unfold cross2; ring
    rw [hskew, hpc, hpb', hcr_smul]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) hdet_pos.ne')
  exact ⟨by rw [← hac_eq, ← hbd_eq, norm_sub_rev p zb, norm_sub_rev zc p] at *; linarith,
    by rw [← hac_eq, ← hbd_eq] at *; linarith⟩

/-- Strict cyclic alternation (crossing) of two chords `{a, b}` and `{c, d}` on `Fin N`. -/
@[expose] def CycleCrosses {N : ℕ} (a b c d : Fin N) : Prop :=
  (min a b < min c d ∧ min c d < max a b ∧ max a b < max c d) ∨
  (min c d < min a b ∧ min a b < max c d ∧ max c d < max a b)

/-- Uncrossing two alternating chords `{a, b}` and `{c, d}` on the regular `N`-gon strictly
reduces their combined Euclidean length under both uncrossed pairings. -/
theorem circPt_norm_lt_of_cycleCrosses {N : ℕ} {a b c d : Fin N}
    (h : CycleCrosses a b c d) :
    ‖circPt N a - circPt N c‖ + ‖circPt N b - circPt N d‖ <
      ‖circPt N a - circPt N b‖ + ‖circPt N c - circPt N d‖ ∧
    ‖circPt N a - circPt N d‖ + ‖circPt N b - circPt N c‖ <
      ‖circPt N a - circPt N b‖ + ‖circPt N c - circPt N d‖ := by
  have hsym : ∀ {x₁ x₂ y₁ y₂ : Fin N},
      x₁ < y₁ → y₁ < x₂ → x₂ < y₂ →
      (‖circPt N x₁ - circPt N y₁‖ + ‖circPt N x₂ - circPt N y₂‖ <
        ‖circPt N x₁ - circPt N x₂‖ + ‖circPt N y₁ - circPt N y₂‖ ∧
       ‖circPt N x₁ - circPt N y₂‖ + ‖circPt N x₂ - circPt N y₁‖ <
        ‖circPt N x₁ - circPt N x₂‖ + ‖circPt N y₁ - circPt N y₂‖) := by
    intro x₁ x₂ y₁ y₂ h1 h2 h3
    obtain ⟨ha, hb⟩ := circPt_crossing_norm_lt h1 h2 h3
    exact ⟨ha, by simpa only [norm_sub_rev (circPt N x₂) (circPt N y₁)] using hb⟩
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
    · simp only [min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd] at h1 h2 h3
      exact hsym h1 h2 h3
    · simp only [min_eq_left hab, max_eq_right hab, min_eq_right hdc, max_eq_left hdc] at h1 h2 h3
      have ⟨ha, hb⟩ := hsym h1 h2 h3
      exact ⟨by simpa only [norm_sub_rev (circPt N c) (circPt N d)] using hb,
        by simpa only [norm_sub_rev (circPt N c) (circPt N d)] using ha⟩
    · simp only [min_eq_right hba, max_eq_left hba, min_eq_left hcd, max_eq_right hcd] at h1 h2 h3
      have ⟨ha, hb⟩ := hsym h1 h2 h3
      exact ⟨by rw [norm_sub_rev (circPt N a) (circPt N b)]; linarith,
        by rw [norm_sub_rev (circPt N a) (circPt N b)]; linarith⟩
    · simp only [min_eq_right hba, max_eq_left hba, min_eq_right hdc, max_eq_left hdc] at h1 h2 h3
      have ⟨ha, hb⟩ := hsym h1 h2 h3
      exact ⟨by
          rw [norm_sub_rev (circPt N a) (circPt N b), norm_sub_rev (circPt N c) (circPt N d)]
          linarith,
        by
          rw [norm_sub_rev (circPt N a) (circPt N b), norm_sub_rev (circPt N c) (circPt N d)]
          linarith⟩
  · rcases le_total c d with hcd | hdc <;> rcases le_total a b with hab | hba
    · simp only [min_eq_left hcd, max_eq_right hcd, min_eq_left hab, max_eq_right hab] at h1 h2 h3
      have ⟨ha, hb⟩ := hsym h1 h2 h3
      exact ⟨by simpa only [norm_sub_rev (circPt N a) (circPt N c),
          norm_sub_rev (circPt N b) (circPt N d), add_comm] using ha,
        by simpa only [norm_sub_rev (circPt N a) (circPt N d),
          norm_sub_rev (circPt N b) (circPt N c), add_comm] using hb⟩
    · simp only [min_eq_left hcd, max_eq_right hcd, min_eq_right hba, max_eq_left hba] at h1 h2 h3
      have ⟨ha, hb⟩ := hsym h1 h2 h3
      exact ⟨by simpa only [norm_sub_rev (circPt N a) (circPt N c),
          norm_sub_rev (circPt N b) (circPt N d), norm_sub_rev (circPt N a) (circPt N b),
          add_comm] using hb,
        by simpa only [norm_sub_rev (circPt N a) (circPt N d),
          norm_sub_rev (circPt N b) (circPt N c), norm_sub_rev (circPt N a) (circPt N b),
          add_comm] using ha⟩
    · simp only [min_eq_right hdc, max_eq_left hdc, min_eq_left hab, max_eq_right hab] at h1 h2 h3
      have ⟨ha, hb⟩ := hsym h1 h2 h3
      exact ⟨by simpa only [norm_sub_rev (circPt N a) (circPt N c),
          norm_sub_rev (circPt N b) (circPt N d), norm_sub_rev (circPt N c) (circPt N d),
          add_comm] using hb,
        by simpa only [norm_sub_rev (circPt N a) (circPt N d),
          norm_sub_rev (circPt N b) (circPt N c), norm_sub_rev (circPt N c) (circPt N d),
          add_comm] using ha⟩
    · simp only [min_eq_right hdc, max_eq_left hdc, min_eq_right hba, max_eq_left hba] at h1 h2 h3
      have ⟨ha, hb⟩ := hsym h1 h2 h3
      exact ⟨by simpa only [norm_sub_rev (circPt N a) (circPt N c),
          norm_sub_rev (circPt N b) (circPt N d), norm_sub_rev (circPt N a) (circPt N b),
          norm_sub_rev (circPt N c) (circPt N d), add_comm] using ha,
        by simpa only [norm_sub_rev (circPt N a) (circPt N d),
          norm_sub_rev (circPt N b) (circPt N c), norm_sub_rev (circPt N a) (circPt N b),
          norm_sub_rev (circPt N c) (circPt N d), add_comm] using hb⟩

/-- Lift a permutation `π : Equiv.Perm (Fin r)` to a bijection `Fin (r + 1) → Fin (r + 1)`
fixing `0`. -/
def liftPerm {r : ℕ} (π : Equiv.Perm (Fin r)) : Fin (r + 1) ≃ Fin (r + 1) where
  toFun j := if h : j.1 = 0 then 0 else (π ⟨j.1 - 1, by omega⟩).succ
  invFun j := if h : j.1 = 0 then 0 else (π.symm ⟨j.1 - 1, by omega⟩).succ
  left_inv j := by
    by_cases h : j.1 = 0
    · simp [h, Fin.ext_iff]
    · simp only [h, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel, Fin.eta, Equiv.symm_apply_apply]
      exact Fin.ext (by simp; omega)
  right_inv j := by
    by_cases h : j.1 = 0
    · simp [h, Fin.ext_iff]
    · simp only [h, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel, Fin.eta, Equiv.apply_symm_apply]
      exact Fin.ext (by simp; omega)

/-- Application formula for `liftPerm`. -/
theorem liftPerm_apply_eq {r : ℕ} (π : Equiv.Perm (Fin r)) (j : Fin (r + 1)) :
    liftPerm π j = if h : j.1 = 0 then 0 else (π ⟨j.1 - 1, by omega⟩).succ := by
  rfl

/-- Symmetry of chord crossing between the two chords `{a, b}` and `{c, d}`. -/
theorem cycleCrosses_symm {N : ℕ} {a b c d : Fin N} (h : CycleCrosses a b c d) :
    CycleCrosses c d a b := by
  simpa only [CycleCrosses, or_comm] using h

/-- Reflection `0 ↦ 0, x ↦ (r + 1) - x` on `Fin (r + 1)`. -/
private def revFixZero (r : ℕ) : Fin (r + 1) ≃ Fin (r + 1) where
  toFun x := if h : x.1 = 0 then 0 else ⟨r + 1 - x.1, by omega⟩
  invFun x := if h : x.1 = 0 then 0 else ⟨r + 1 - x.1, by omega⟩
  left_inv x := by
    by_cases h : x.1 = 0
    · simp [h, Fin.ext_iff]
    · have hne : r + 1 - x.1 ≠ 0 := by omega
      simp only [h, hne, ↓reduceDIte]; exact Fin.ext (by simp; omega)
  right_inv x := by
    by_cases h : x.1 = 0
    · simp [h, Fin.ext_iff]
    · have hne : r + 1 - x.1 ≠ 0 := by omega
      simp only [h, hne, ↓reduceDIte]; exact Fin.ext (by simp; omega)

private lemma cycleCrosses_swap_left {N : ℕ} {a b c d : Fin N} (h : CycleCrosses a b c d) :
    CycleCrosses b a c d := by
  simpa only [CycleCrosses, min_comm a b, max_comm a b] using h

private lemma cycleCrosses_swap_right {N : ℕ} {a b c d : Fin N} (h : CycleCrosses a b c d) :
    CycleCrosses a b d c := by
  simpa only [CycleCrosses, min_comm c d, max_comm c d] using h

private lemma cycleCrosses_comm {N : ℕ} {a b c d : Fin N} (h : CycleCrosses a b c d) :
    CycleCrosses c d a b := by
  simpa only [CycleCrosses, or_comm] using h

private lemma revFixZero_preserves_cycleCrosses {r : ℕ} {a b c d : Fin (r + 1)}
    (hcr : CycleCrosses (revFixZero r a) (revFixZero r b) (revFixZero r c) (revFixZero r d)) :
    CycleCrosses a b c d := by
  have hstep : ∀ x₁ y₁ x₂ y₂ : Fin (r + 1), x₁ < y₁ → y₁ < x₂ → x₂ < y₂ →
      CycleCrosses (revFixZero r x₁) (revFixZero r x₂) (revFixZero r y₁) (revFixZero r y₂) := by
    intro x₁ y₁ x₂ y₂ h1 h2 h3
    dsimp only [CycleCrosses, revFixZero, Equiv.coe_fn_mk]
    have hy10 : y₁.1 ≠ 0 := by omega
    have hx20 : x₂.1 ≠ 0 := by omega
    have hy20 : y₂.1 ≠ 0 := by omega
    by_cases hx0 : x₁.1 = 0
    · simp only [hx0, hy10, hx20, hy20, ↓reduceDIte]
      have hlt1 : (0 : Fin (r + 1)) < ⟨r + 1 - x₂.1, by omega⟩ :=
        Fin.lt_def.mpr (by simp; omega)
      have hlt2 : (⟨r + 1 - y₂.1, by omega⟩ : Fin (r + 1)) < ⟨r + 1 - y₁.1, by omega⟩ :=
        Fin.lt_def.mpr (by simp; omega)
      rw [min_eq_left hlt1.le, max_eq_right hlt1.le, min_eq_right hlt2.le, max_eq_left hlt2.le]
      exact Or.inl ⟨Fin.lt_def.mpr (by simp; omega), Fin.lt_def.mpr (by simp; omega),
        Fin.lt_def.mpr (by simp; omega)⟩
    · simp only [hx0, hy10, hx20, hy20, ↓reduceDIte]
      have hlt1 : (⟨r + 1 - x₂.1, by omega⟩ : Fin (r + 1)) < ⟨r + 1 - x₁.1, by omega⟩ :=
        Fin.lt_def.mpr (by simp; omega)
      have hlt2 : (⟨r + 1 - y₂.1, by omega⟩ : Fin (r + 1)) < ⟨r + 1 - y₁.1, by omega⟩ :=
        Fin.lt_def.mpr (by simp; omega)
      rw [min_eq_right hlt1.le, max_eq_left hlt1.le, min_eq_right hlt2.le, max_eq_left hlt2.le]
      exact Or.inr ⟨Fin.lt_def.mpr (by simp; omega), Fin.lt_def.mpr (by simp; omega),
        Fin.lt_def.mpr (by simp; omega)⟩
  have hinv : ∀ z : Fin (r + 1), revFixZero r (revFixZero r z) = z := (revFixZero r).left_inv
  suffices CycleCrosses (revFixZero r (revFixZero r a)) (revFixZero r (revFixZero r b))
      (revFixZero r (revFixZero r c)) (revFixZero r (revFixZero r d)) by
    rwa [hinv, hinv, hinv, hinv] at this
  rcases hcr with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rcases le_total (revFixZero r a) (revFixZero r b) with hab | hba <;>
    rcases le_total (revFixZero r c) (revFixZero r d) with hcd | hdc
    · simp only [min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd] at h1 h2 h3
      exact hstep _ _ _ _ h1 h2 h3
    · simp only [min_eq_left hab, max_eq_right hab, min_eq_right hdc, max_eq_left hdc] at h1 h2 h3
      exact cycleCrosses_swap_right (hstep _ _ _ _ h1 h2 h3)
    · simp only [min_eq_right hba, max_eq_left hba, min_eq_left hcd, max_eq_right hcd] at h1 h2 h3
      exact cycleCrosses_swap_left (hstep _ _ _ _ h1 h2 h3)
    · simp only [min_eq_right hba, max_eq_left hba, min_eq_right hdc, max_eq_left hdc] at h1 h2 h3
      exact cycleCrosses_swap_left (cycleCrosses_swap_right (hstep _ _ _ _ h1 h2 h3))
  · rcases le_total (revFixZero r c) (revFixZero r d) with hcd | hdc <;>
    rcases le_total (revFixZero r a) (revFixZero r b) with hab | hba
    · simp only [min_eq_left hcd, max_eq_right hcd, min_eq_left hab, max_eq_right hab] at h1 h2 h3
      exact cycleCrosses_comm (hstep _ _ _ _ h1 h2 h3)
    · simp only [min_eq_left hcd, max_eq_right hcd, min_eq_right hba, max_eq_left hba] at h1 h2 h3
      exact cycleCrosses_swap_left (cycleCrosses_comm (hstep _ _ _ _ h1 h2 h3))
    · simp only [min_eq_right hdc, max_eq_left hdc, min_eq_left hab, max_eq_right hab] at h1 h2 h3
      exact cycleCrosses_swap_right (cycleCrosses_comm (hstep _ _ _ _ h1 h2 h3))
    · simp only [min_eq_right hdc, max_eq_left hdc, min_eq_right hba, max_eq_left hba] at h1 h2 h3
      exact cycleCrosses_swap_left (cycleCrosses_swap_right
        (cycleCrosses_comm (hstep _ _ _ _ h1 h2 h3)))

/-- **Combinatorial Non-Crossing Cycle Theorem**: if a Hamiltonian cycle
`(0, π 0 + 1, ..., π(r-1)+1, 0)` on `Fin (r + 1)` has no two strictly crossing edges, then
`π = 1` or `π = Fin.rev`. -/
theorem no_crossing_cycle_is_id_or_rev {r : ℕ} (π : Equiv.Perm (Fin r))
    (hno : ∀ p q : Fin (r + 1),
      ¬ CycleCrosses (liftPerm π p) (liftPerm π (finRotate (r + 1) p))
          (liftPerm π q) (liftPerm π (finRotate (r + 1) q))) :
    (∀ m : Fin r, π m = m) ∨ (∀ m : Fin r, π m = Fin.rev m) := by
  let fπ := liftPerm π
  have hf0 : fπ 0 = 0 := by simp [fπ, liftPerm]
  have hrot_val : ∀ j : Fin (r + 1), (finRotate (r + 1) j).1 = (j.1 + 1) % (r + 1) := fun j ↦ by
    rw [coe_finRotate]
    split_ifs with h
    · have hj : j.1 = r := congrArg Fin.val h
      rw [hj, Nat.mod_self]
    · have hj : j.1 ≠ r := fun heq ↦ h (Fin.ext heq)
      exact (Nat.mod_eq_of_lt (by omega)).symm
  have hstep_exists : ∀ (S : Fin (r + 1) → Prop) (a b : ℕ) (hab : a < b) (hb : b ≤ r + 1),
      S (fπ ⟨a, by omega⟩) → ¬ S (fπ (if hb' : b = r + 1 then 0 else ⟨b, by omega⟩)) →
      ∃ q : Fin (r + 1), a ≤ q.1 ∧ q.1 < b ∧ S (fπ q) ∧ ¬ S (fπ (finRotate (r + 1) q)) := by
    intro S a b hab hb haS hbS
    suffices ∀ d : ℕ, ∀ x : ℕ, (hx : x + (d + 1) = b) → a ≤ x → S (fπ ⟨x, by omega⟩) →
        ∃ q : Fin (r + 1), a ≤ q.1 ∧ q.1 < b ∧ S (fπ q) ∧ ¬ S (fπ (finRotate (r + 1) q)) from
      this (b - a - 1) a (by omega) le_rfl haS
    intro d
    induction d with
    | zero =>
      intro x hx hax hxS
      let q : Fin (r + 1) := ⟨x, by omega⟩
      have hq_rot : finRotate (r + 1) q = if h : b = r + 1 then 0 else ⟨b, by omega⟩ := by
        apply Fin.ext; rw [hrot_val]
        split_ifs with h1
        · simp [q, show x + 1 = r + 1 by omega]
        · simp only [q]; rw [show x + 1 = b by omega]; exact Nat.mod_eq_of_lt (by omega)
      exact ⟨q, hax, by simp only [q]; omega, hxS, by rwa [hq_rot]⟩
    | succ d ih =>
      intro x hx hax hxS
      let q : Fin (r + 1) := ⟨x, by omega⟩
      have hx1_lt : x + 1 < r + 1 := by omega
      have hq_rot : finRotate (r + 1) q = ⟨x + 1, hx1_lt⟩ := by
        apply Fin.ext; rw [hrot_val]; simp only [q]; exact Nat.mod_eq_of_lt hx1_lt
      by_cases hnext : S (fπ (finRotate (r + 1) q))
      · exact ih (x + 1) (by omega) (by omega) (hq_rot ▸ hnext)
      · exact ⟨q, hax, by simp only [q]; omega, hxS, hnext⟩
  -- Core forward induction: if `τ 1 = 1`, then `τ k = k` for all `k : Fin (r + 1)`!
  have hfwd : ∀ (τ : Fin (r + 1) ≃ Fin (r + 1)), τ 0 = 0 →
      (∀ p q : Fin (r + 1),
        ¬ CycleCrosses (τ p) (τ (finRotate (r + 1) p)) (τ q) (τ (finRotate (r + 1) q))) →
      (∀ (hr1 : 1 < r + 1), τ ⟨1, hr1⟩ = ⟨1, hr1⟩) →
      ∀ k : Fin (r + 1), τ k = k := by
    intro τ hτ0 hτno hτ1
    have hind : ∀ m : ℕ, ∀ hm : m < r + 1, τ ⟨m, hm⟩ = ⟨m, hm⟩ := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ihm =>
        intro hm
        match m with
        | 0 => exact hτ0
        | 1 => exact hτ1 hm
        | k + 2 =>
          have hk_lt : k + 1 < r + 1 := by omega
          have hk_eq : τ ⟨k + 1, hk_lt⟩ = ⟨k + 1, hk_lt⟩ := ihm (k + 1) (by omega) hk_lt
          let c := τ ⟨k + 2, hm⟩
          have hc_ge : k + 2 ≤ c.1 := by
            by_contra hlt; push Not at hlt
            have hprev : τ ⟨c.1, by omega⟩ = c := by
              have := ihm c.1 hlt (by omega)
              exact this.trans (Fin.ext rfl)
            have hinj := τ.injective (hprev.trans rfl)
            have hval : c.1 = k + 2 := congrArg Fin.val hinj
            omega
          by_cases hceq : c.1 = k + 2
          · exact Fin.ext hceq
          · exfalso
            have hc_gt : k + 2 < c.1 := by omega
            let j := τ.symm ⟨k + 2, hm⟩
            have hj_eq : τ j = ⟨k + 2, hm⟩ := τ.apply_symm_apply _
            have hj_gt : k + 2 < j.1 := by
              by_contra hle; push Not at hle
              rcases lt_or_eq_of_le hle with hlt | heq
              · have := ihm j.1 hlt (by omega)
                have hv : (τ j).1 = j.1 := congrArg Fin.val this
                rw [hj_eq] at hv; simp at hv; omega
              · have : j = ⟨k + 2, hm⟩ := Fin.ext heq
                rw [this] at hj_eq
                have hv : c.1 = k + 2 := congrArg Fin.val hj_eq
                omega
            let S : Fin (r + 1) → Prop := fun x ↦ k + 1 < x.1 ∧ x.1 < c.1
            have hstep : ∃ q : Fin (r + 1),
                j.1 ≤ q.1 ∧ q.1 < r + 1 ∧ S (τ q) ∧ ¬ S (τ (finRotate (r + 1) q)) := by
              suffices ∀ d : ℕ, ∀ x : ℕ, (hx : x + (d + 1) = r + 1) → j.1 ≤ x →
                  S (τ ⟨x, by omega⟩) →
                  ∃ q : Fin (r + 1),
                    j.1 ≤ q.1 ∧ q.1 < r + 1 ∧ S (τ q) ∧ ¬ S (τ (finRotate (r + 1) q)) from
                this (r - j.1) j.1 (by omega) le_rfl (by
                  dsimp only [S]; rw [show (⟨j.1, _⟩ : Fin (r + 1)) = j from rfl, hj_eq]
                  simp; omega)
              intro d
              induction d with
              | zero =>
                intro x hx hjx hxS
                let q : Fin (r + 1) := ⟨x, by omega⟩
                have hq0 : finRotate (r + 1) q = 0 := by
                  apply Fin.ext; rw [hrot_val]; simp [q, show x + 1 = r + 1 by omega]
                refine ⟨q, hjx, q.isLt, hxS, ?_⟩
                rw [hq0, hτ0]; dsimp only [S]; simp
              | succ d ihd =>
                intro x hx hjx hxS
                let q : Fin (r + 1) := ⟨x, by omega⟩
                have hx1_lt : x + 1 < r + 1 := by omega
                have hq_rot : finRotate (r + 1) q = ⟨x + 1, hx1_lt⟩ := by
                  apply Fin.ext; rw [hrot_val]; simp only [q]; exact Nat.mod_eq_of_lt hx1_lt
                by_cases hnext : S (τ (finRotate (r + 1) q))
                · exact ihd (x + 1) (by omega) (by omega) (hq_rot ▸ hnext)
                · exact ⟨q, hjx, q.isLt, hxS, hnext⟩
            obtain ⟨q, hqj, _, hqS, hqnS⟩ := hstep
            let p : Fin (r + 1) := ⟨k + 1, hk_lt⟩
            have hp_rot : finRotate (r + 1) p = ⟨k + 2, hm⟩ := Fin.ext (by
              rw [hrot_val]; simp only [p]; exact Nat.mod_eq_of_lt hm)
            have hq_rot_ne_p : finRotate (r + 1) q ≠ p := fun h ↦ by
              have hv := congrArg Fin.val h; rw [hrot_val] at hv
              have hlt : q.1 + 1 ≤ r + 1 := by omega
              rcases eq_or_lt_of_le hlt with heq | hlt'
              · rw [heq, Nat.mod_self] at hv; simp [p] at hv
              · rw [Nat.mod_eq_of_lt hlt'] at hv; simp only [p] at hv; omega
            have hq_rot_ne_p1 : finRotate (r + 1) q ≠ ⟨k + 2, hm⟩ := fun h ↦ by
              have hv := congrArg Fin.val h; rw [hrot_val] at hv
              have hlt : q.1 + 1 ≤ r + 1 := by omega
              rcases eq_or_lt_of_le hlt with heq | hlt'
              · rw [heq, Nat.mod_self] at hv; simp at hv
              · rw [Nat.mod_eq_of_lt hlt'] at hv; simp at hv; omega
            have hy_ne_k : τ (finRotate (r + 1) q) ≠ ⟨k + 1, hk_lt⟩ := fun h ↦
              hq_rot_ne_p (τ.injective (h.trans hk_eq.symm))
            have hy_ne_c : τ (finRotate (r + 1) q) ≠ c := fun h ↦
              hq_rot_ne_p1 (τ.injective h)
            apply hτno p q
            rw [hk_eq, hp_rot]
            dsimp only [CycleCrosses]
            have hpc : (⟨k + 1, hk_lt⟩ : Fin (r + 1)) < c := Fin.lt_def.mpr (by simp; omega)
            rw [min_eq_left hpc.le, max_eq_right hpc.le]
            have hnot_in :
                (τ (finRotate (r + 1) q)).1 < k + 1 ∨ c.1 < (τ (finRotate (r + 1) q)).1 := by
              dsimp only [S] at hqnS
              have h1 : (τ (finRotate (r + 1) q)).1 ≠ k + 1 := fun h ↦ hy_ne_k (Fin.ext h)
              have h2 : (τ (finRotate (r + 1) q)).1 ≠ c.1 := fun h ↦ hy_ne_c (Fin.ext h)
              omega
            rcases hnot_in with hlt | hgt
            · right
              have hlt' : τ (finRotate (r + 1) q) < τ q := Fin.lt_def.mpr (by omega)
              rw [min_eq_right hlt'.le, max_eq_left hlt'.le]
              exact ⟨Fin.lt_def.mpr hlt, Fin.lt_def.mpr hqS.1, Fin.lt_def.mpr hqS.2⟩
            · left
              have hlt' : τ q < τ (finRotate (r + 1) q) := Fin.lt_def.mpr (by omega)
              rw [min_eq_left hlt'.le, max_eq_right hlt'.le]
              exact ⟨Fin.lt_def.mpr hqS.1, Fin.lt_def.mpr hqS.2, Fin.lt_def.mpr hgt⟩
    exact fun k ↦ hind k.1 k.isLt
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · left; intro m; exact Fin.elim0 m
  · have h1lt : 1 < r + 1 := by omega
    let c := fπ ⟨1, h1lt⟩
    have hc_ne0 : c.1 ≠ 0 := fun h0 ↦ by
      have : fπ ⟨1, h1lt⟩ = fπ 0 := (Fin.ext h0).trans hf0.symm
      have := congrArg Fin.val (fπ.injective this); simp at this
    have hc_end : c.1 = 1 ∨ c.1 = r := by
      by_contra hmid; push Not at hmid
      have hc_gt1 : 1 < c.1 := by omega
      have hc_ltr : c.1 < r := by omega
      let iL := fπ.symm ⟨1, h1lt⟩
      let iR := fπ.symm ⟨r, by omega⟩
      have hiL_ge2 : 2 ≤ iL.1 := by
        by_contra hlt
        have : iL.1 = 0 ∨ iL.1 = 1 := by omega
        rcases this with h0 | h1
        · have : fπ iL = 0 := by rw [show iL = 0 from Fin.ext h0, hf0]
          rw [fπ.apply_symm_apply] at this; exact absurd (congrArg Fin.val this) (by simp)
        · have : fπ iL = c := by rw [show iL = ⟨1, h1lt⟩ from Fin.ext h1]
          rw [fπ.apply_symm_apply] at this; exact hmid.1 (congrArg Fin.val this).symm
      have hiR_ge2 : 2 ≤ iR.1 := by
        by_contra hlt
        have : iR.1 = 0 ∨ iR.1 = 1 := by omega
        rcases this with h0 | h1
        · have : fπ iR = 0 := by rw [show iR = 0 from Fin.ext h0, hf0]
          rw [fπ.apply_symm_apply] at this
          have hv := congrArg Fin.val this; simp at hv; omega
        · have : fπ iR = c := by rw [show iR = ⟨1, h1lt⟩ from Fin.ext h1]
          rw [fπ.apply_symm_apply] at this; exact hmid.2 (congrArg Fin.val this).symm
      have hi_ne : iL.1 ≠ iR.1 := fun h ↦ by
        have := congrArg fπ (Fin.ext h : iL = iR)
        rw [fπ.apply_symm_apply, fπ.apply_symm_apply] at this
        have hv := congrArg Fin.val this; simp at hv; omega
      have hcross_of_jump : ∀ q : Fin (r + 1), 2 ≤ q.1 → q.1 + 1 < r + 1 →
          ((fπ q).1 < c.1 ∧ c.1 < (fπ (finRotate (r + 1) q)).1) ∨
          ((fπ (finRotate (r + 1) q)).1 < c.1 ∧ c.1 < (fπ q).1) → False := by
        intro q hq2 hqn hj
        have hq0 : (fπ q).1 ≠ 0 := fun h ↦ by
          have := congrArg Fin.val (fπ.injective ((Fin.ext h).trans hf0.symm))
          simp only [Fin.val_zero] at this; omega
        have hq1_0 : (fπ (finRotate (r + 1) q)).1 ≠ 0 := fun h ↦ by
          have := congrArg Fin.val (fπ.injective ((Fin.ext h).trans hf0.symm))
          rw [hrot_val, Nat.mod_eq_of_lt hqn] at this
          simp only [Fin.val_zero] at this; omega
        apply hno 0 q
        have hrot0 : finRotate (r + 1) 0 = ⟨1, h1lt⟩ :=
          Fin.ext (by rw [hrot_val]; simp [Nat.mod_eq_of_lt h1lt])
        rw [hf0, hrot0]
        dsimp only [CycleCrosses]
        left
        have h0c : (0 : Fin (r + 1)) < c := Fin.lt_def.mpr (by simp only [Fin.val_zero]; omega)
        rw [min_eq_left h0c.le, max_eq_right h0c.le]
        rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hlt : fπ q < fπ (finRotate (r + 1) q) := Fin.lt_def.mpr (by omega)
          rw [min_eq_left hlt.le, max_eq_right hlt.le]
          exact ⟨Fin.lt_def.mpr (by simp only [Fin.val_zero]; omega),
            Fin.lt_def.mpr h1, Fin.lt_def.mpr h2⟩
        · have hlt : fπ (finRotate (r + 1) q) < fπ q := Fin.lt_def.mpr (by omega)
          rw [min_eq_right hlt.le, max_eq_left hlt.le]
          exact ⟨Fin.lt_def.mpr (by simp only [Fin.val_zero]; omega),
            Fin.lt_def.mpr h1, Fin.lt_def.mpr h2⟩
      rcases lt_or_gt_of_ne hi_ne with hlt | hgt
      · obtain ⟨q, hq1, hq2, hqS, hqnS⟩ := hstep_exists (fun x ↦ x.1 < c.1) iL.1 iR.1 hlt iR.isLt.le
          (by rw [show (⟨iL.1, _⟩ : Fin (r + 1)) = iL from rfl, fπ.apply_symm_apply]; exact hc_gt1)
          (by
            simp only [iR.isLt.ne, ↓reduceDIte]
            rw [show (⟨iR.1, _⟩ : Fin (r + 1)) = iR from rfl, fπ.apply_symm_apply]
            dsimp only; omega)
        have hq1_lt : q.1 + 1 < r + 1 := by have := iR.isLt; omega
        have hne_c : (fπ (finRotate (r + 1) q)).1 ≠ c.1 := fun h ↦ by
          have := congrArg Fin.val
            (fπ.injective (Fin.ext h : fπ (finRotate (r + 1) q) = fπ ⟨1, h1lt⟩))
          rw [hrot_val, Nat.mod_eq_of_lt hq1_lt] at this; dsimp only at this; omega
        exact hcross_of_jump q (by omega) hq1_lt (Or.inl ⟨hqS, by omega⟩)
      · obtain ⟨q, hq1, hq2, hqS, hqnS⟩ := hstep_exists (fun x ↦ c.1 < x.1) iR.1 iL.1 hgt iL.isLt.le
          (by rw [show (⟨iR.1, _⟩ : Fin (r + 1)) = iR from rfl, fπ.apply_symm_apply]; exact hc_ltr)
          (by
            simp only [iL.isLt.ne, ↓reduceDIte]
            rw [show (⟨iL.1, _⟩ : Fin (r + 1)) = iL from rfl, fπ.apply_symm_apply]
            dsimp only; omega)
        have hq1_lt : q.1 + 1 < r + 1 := by have := iL.isLt; omega
        have hne_c : (fπ (finRotate (r + 1) q)).1 ≠ c.1 := fun h ↦ by
          have := congrArg Fin.val
            (fπ.injective (Fin.ext h : fπ (finRotate (r + 1) q) = fπ ⟨1, h1lt⟩))
          rw [hrot_val, Nat.mod_eq_of_lt hq1_lt] at this; dsimp only at this; omega
        exact hcross_of_jump q (by omega) hq1_lt (Or.inr ⟨by omega, hqS⟩)
    rcases hc_end with hc1 | hcr
    · left
      have hall := hfwd fπ hf0 hno (fun _ ↦ Fin.ext hc1)
      intro m
      have hm := hall m.succ
      simp only [fπ, liftPerm, Equiv.coe_fn_mk, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceDIte, Nat.add_sub_cancel] at hm
      exact Fin.succ_injective r hm
    · right
      have hall := hfwd (fπ.trans (revFixZero r)) (by simp [hf0, revFixZero])
        (fun p q h ↦ hno p q (revFixZero_preserves_cycleCrosses h))
        (fun _ ↦ by
          change revFixZero r c = ⟨1, h1lt⟩
          dsimp only [revFixZero, Equiv.coe_fn_mk]
          have hne : c.1 ≠ 0 := by omega
          simp only [hne, ↓reduceDIte]; exact Fin.ext (by simp; omega))
      intro m
      have hm := congrArg Fin.val (hall m.succ)
      simp only [Equiv.trans_apply, fπ, liftPerm, revFixZero, Equiv.coe_fn_mk, Fin.val_succ,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel,
        Fin.eta] at hm
      exact Fin.ext (by simp [Fin.val_rev]; omega)

end

end Papers.arxiv_2405_21034
