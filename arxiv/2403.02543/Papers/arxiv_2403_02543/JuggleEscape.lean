module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2403_02543.JuggleMix

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02543.PDQMASimCore

/-!
# Phase-Agnostic 2-State Escape Circuits for Arbitrary Complex Amplitudes

Proves the pure algebraic `2 × 2` phase-Hadamard escape lower bound `two_by_two_escape_ge`
(`≥ 1 / 100`) and lifts it to multi-qubit `escapeSubround` circuits (`≥ 1 / 200` escape probability
from smaller to larger amplitude in any arbitrary-phase 2-state block) for soundness of `DQMA`.

## Main definitions

* `Papers.arxiv_2403_02543.escapeSubround`: `2 d + 10`-gate identity roundtrip
  `H(0..d-1) · T^k(d) · H(d) · H(d) · T^{8-k}(d) · H(d-1..0)`.

## Main results

* `Papers.arxiv_2403_02543.two_by_two_escape_ge`: `≥ 1 / 100` escape on `2 × 2` blocks.
* `Papers.arxiv_2403_02543.hvTrans_escapeSubround_pair_ge`: `≥ 1 / 200` escape probability
  across all hidden-variable theories satisfying Marginalization and Indifference.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.Quantum Cslib.BitString Matrix Finset Real
open scoped BigOperators

private theorem omega8_powers_re (z : ℂ) :
    (omega8 ^ 0 * z).re = z.re ∧
    (omega8 ^ 1 * z).re = (Real.sqrt 2)⁻¹ * (z.re - z.im) ∧
    (omega8 ^ 2 * z).re = -z.im ∧
    (omega8 ^ 3 * z).re = (Real.sqrt 2)⁻¹ * (-z.re - z.im) ∧
    (omega8 ^ 4 * z).re = -z.re ∧
    (omega8 ^ 5 * z).re = (Real.sqrt 2)⁻¹ * (-z.re + z.im) ∧
    (omega8 ^ 6 * z).re = z.im ∧
    (omega8 ^ 7 * z).re = (Real.sqrt 2)⁻¹ * (z.re + z.im) := by
  have h1 : omega8 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I :=
    exp_I_pi_div_four
  have h2 : omega8 ^ 2 = Complex.I := by
    rw [h1, sq]
    have hsq : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero,
        zero_add, sub_zero, Complex.add_im]; ring
    · simp only [Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero,
        zero_add, sub_zero, Complex.add_im]; linarith
  have h3 : omega8 ^ 3 = omega8 * Complex.I := by rw [pow_succ', h2]
  have h4 : omega8 ^ 4 = -1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2]; norm_num
  have h5 : omega8 ^ 5 = -omega8 := by rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, h4]; ring
  have h6 : omega8 ^ 6 = -Complex.I := by rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, h4, h2]; ring
  have h7 : omega8 ^ 7 = -omega8 * Complex.I := by
    rw [show (7 : ℕ) = 4 + 3 by rfl, pow_add, h4, h3]; ring
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pow_one, h1]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · rw [h2]; simp
  · rw [h3, h1]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · rw [h4]; simp
  · rw [h5, h1]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    ring
  · rw [h6]; simp
  · rw [h7, h1]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    ring

/-- **Pure Algebraic `2 × 2` Phase-Hadamard Escape Lemma**: for any complex amplitudes `u, v` with
`0 < ‖u‖² ≤ ‖v‖²`, there exists a phase index `k : Fin 8` such that EVERY pair of `2 × 2`
row-stochastic matrices matching the Born marginals `(‖u‖², ‖v‖²) → (p'_k, q'_k) → (‖u‖², ‖v‖²)`
(where `p'_k = ‖(u + ω^k v) / √2‖²`, `q'_k = ‖(u - ω^k v) / √2‖²`) transitions `0 → 1` with
probability at least `1 / 100`. -/
theorem two_by_two_escape_ge (u v : ℂ) (hu : 0 < ‖u‖ ^ 2) (huv : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2) :
    ∃ k : Fin 8,
      let p' := ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (u + omega8 ^ k.val * v)‖ ^ 2
      let q' := ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (u - omega8 ^ k.val * v)‖ ^ 2
      ∀ (s10 s11 s20 s21 : ℝ),
        0 ≤ s10 → 0 ≤ s11 → s10 + s11 = 1 →
        0 ≤ s20 → s20 ≤ 1 → 0 ≤ s21 → s21 ≤ 1 →
        s11 * ‖u‖ ^ 2 ≤ q' →
        (1 - s20) * p' ≤ ‖u‖ ^ 2 →
        (1 - s21) * q' ≤ ‖u‖ ^ 2 →
        (1 / 100 : ℝ) ≤ s10 * s20 + s11 * s21 := by
  set N : ℝ := ‖u‖ ^ 2 + ‖v‖ ^ 2
  have hN_pos : 0 < N := by linarith
  set z : ℂ := star u * v
  have hre_pq (k : Fin 8) :
      ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (u + omega8 ^ k.val * v)‖ ^ 2 =
        (N + 2 * (omega8 ^ k.val * z).re) / 2 ∧
      ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (u - omega8 ^ k.val * v)‖ ^ 2 =
        (N - 2 * (omega8 ^ k.val * z).re) / 2 := by
    have hω_norm : ‖omega8 ^ k.val‖ = 1 := by
      rw [norm_pow, omega8_eq]
      have h1 : Complex.I * ((π : ℂ) / 4) = ((π / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, Complex.norm_exp_ofReal_mul_I, one_pow]
    have hinv2 : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
        Real.sq_sqrt (by norm_num), one_div]
    have hexp (w : ℂ) : ‖u + w‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 + 2 * (star u * w).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq]
      have hconj : (u * (starRingEnd ℂ) w).re = (star u * w).re := by
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      rw [hconj]
    constructor
    · rw [norm_mul, mul_pow, hinv2, hexp (omega8 ^ k.val * v), norm_mul, mul_pow, hω_norm,
        one_pow, one_mul]
      have hmul : star u * (omega8 ^ k.val * v) = omega8 ^ k.val * z := by dsimp only [z]; ring
      rw [hmul]; dsimp only [N]; ring
    · rw [norm_mul, mul_pow, hinv2, sub_eq_add_neg, hexp (-(omega8 ^ k.val * v)), norm_neg,
        norm_mul, mul_pow, hω_norm, one_pow, one_mul]
      have hmul : star u * (-(omega8 ^ k.val * v)) = -(omega8 ^ k.val * z) := by
        dsimp only [z]; ring
      rw [hmul, Complex.neg_re]; dsimp only [N]; ring
  have hz_norm : z.re ^ 2 + z.im ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    have h1 : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by simp [Complex.normSq_apply, sq]
    rw [← h1, Complex.normSq_eq_norm_sq]
    dsimp only [z]; rw [norm_mul, mul_pow, norm_star]
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := omega8_powers_re z
  by_cases hsmall : 5 * ‖u‖ ^ 2 ≤ N
  · -- Case 1: `‖u‖² ≤ N / 5`. Pick `k = 0` or `k = 2` to minimize `|(ω^k * z).re|`.
    have hmin_sq : min (z.re ^ 2) (z.im ^ 2) ≤ (2 / 25 : ℝ) * N ^ 2 := by
      have hprod : ‖u‖ ^ 2 * ‖v‖ ^ 2 ≤ (4 / 25 : ℝ) * N ^ 2 := by
        have hv_eq : ‖v‖ ^ 2 = N - ‖u‖ ^ 2 := by dsimp only [N]; ring
        rw [hv_eq]
        nlinarith
      have h2m : 2 * min (z.re ^ 2) (z.im ^ 2) ≤ z.re ^ 2 + z.im ^ 2 := by
        rcases le_total (z.re ^ 2) (z.im ^ 2) with hle | hle
        · rw [min_eq_left hle]; linarith
        · rw [min_eq_right hle]; linarith
      linarith
    have hchoose : ∃ k : Fin 8, |(omega8 ^ k.val * z).re| ≤ (29 / 100 : ℝ) * N := by
      rcases le_total (z.re ^ 2) (z.im ^ 2) with hle | hle
      · refine ⟨0, ?_⟩
        change |(omega8 ^ 0 * z).re| ≤ _
        rw [h0]
        rw [min_eq_left hle] at hmin_sq
        have hsq : z.re ^ 2 ≤ ((29 / 100 : ℝ) * N) ^ 2 := by nlinarith only [hmin_sq, hN_pos]
        exact abs_le_of_sq_le_sq hsq (by positivity)
      · refine ⟨2, ?_⟩
        change |(omega8 ^ 2 * z).re| ≤ _
        rw [h2, abs_neg]
        rw [min_eq_right hle] at hmin_sq
        have hsq : z.im ^ 2 ≤ ((29 / 100 : ℝ) * N) ^ 2 := by nlinarith only [hmin_sq, hN_pos]
        exact abs_le_of_sq_le_sq hsq (by positivity)
    obtain ⟨k, hk⟩ := hchoose
    refine ⟨k, fun s10 s11 s20 s21 hs10 hs11 hs1 hs20 _ hs21 _ _ hp20 hq21 => ?_⟩
    obtain ⟨hp', hq'⟩ := hre_pq k
    have habs := abs_le.mp hk
    have hp_ge : (21 / 100 : ℝ) * N ≤
        ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (u + omega8 ^ k.val * v)‖ ^ 2 := by rw [hp']; linarith
    have hq_ge : (21 / 100 : ℝ) * N ≤
        ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (u - omega8 ^ k.val * v)‖ ^ 2 := by rw [hq']; linarith
    have hs20_ge : (1 / 21 : ℝ) ≤ s20 := by
      have : (1 - s20) * ((21 / 100 : ℝ) * N) ≤ (1 / 5 : ℝ) * N := by
        nlinarith only [hp20, hp_ge, hs20, hsmall, hN_pos]
      nlinarith only [this, hN_pos]
    have hs21_ge : (1 / 21 : ℝ) ≤ s21 := by
      have : (1 - s21) * ((21 / 100 : ℝ) * N) ≤ (1 / 5 : ℝ) * N := by
        nlinarith only [hq21, hq_ge, hs21, hsmall, hN_pos]
      nlinarith only [this, hN_pos]
    nlinarith only [hs10, hs11, hs1, hs20_ge, hs21_ge]
  · -- Case 2: `N / 5 < ‖u‖² ≤ N / 2`. Maximize `(ω^k * z).re` over `k : Fin 8`.
    push Not at hsmall
    have hprod_ge : (4 / 25 : ℝ) * N ^ 2 ≤ z.re ^ 2 + z.im ^ 2 := by
      rw [hz_norm]
      have hv_eq : ‖v‖ ^ 2 = N - ‖u‖ ^ 2 := by dsimp only [N]; ring
      rw [hv_eq]
      nlinarith only [hsmall, huv, hv_eq, hu]
    set a := max |z.re| |z.im|
    set b := min |z.re| |z.im|
    have ha_nn : 0 ≤ a := le_trans (abs_nonneg _) (le_max_left _ _)
    have hb_nn : 0 ≤ b := le_min (abs_nonneg _) (abs_nonneg _)
    have hba : b ≤ a := min_le_max
    have hab_sq : a ^ 2 + b ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rcases le_total |z.re| |z.im| with hle | hle
      · simp [a, b, max_eq_right hle, min_eq_left hle, sq_abs]; ring
      · simp [a, b, max_eq_left hle, min_eq_right hle, sq_abs]
    have hmax_sq : (4 / 5 : ℝ) * (z.re ^ 2 + z.im ^ 2) ≤ max (a ^ 2) ((a + b) ^ 2 / 2) := by
      by_cases h2b : 2 * b ≤ a
      · refine le_trans ?_ (le_max_left _ _)
        nlinarith only [hab_sq, h2b, hb_nn, ha_nn]
      · refine le_trans ?_ (le_max_right _ _)
        nlinarith only [hab_sq, h2b, hba, hb_nn, ha_nn]
    have hM_ge : (7 / 20 : ℝ) * N ≤ max a ((Real.sqrt 2)⁻¹ * (a + b)) := by
      have hsq : ((7 / 20 : ℝ) * N) ^ 2 ≤ max (a ^ 2) ((a + b) ^ 2 / 2) := by
        nlinarith only [hprod_ge, hmax_sq, hN_pos]
      rcases le_total (a ^ 2) ((a + b) ^ 2 / 2) with hle | hle
      · rw [max_eq_right hle] at hsq
        refine le_trans ?_ (le_max_right _ _)
        have hsq' : ((7 / 20 : ℝ) * N) ^ 2 ≤ ((Real.sqrt 2)⁻¹ * (a + b)) ^ 2 := by
          have hrhs : ((Real.sqrt 2)⁻¹ * (a + b)) ^ 2 = (a + b) ^ 2 / 2 := by
            rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num), inv_mul_eq_div]
          rw [hrhs]; exact hsq
        exact le_of_sq_le_sq hsq' (by positivity)
      · rw [max_eq_left hle] at hsq
        exact (le_of_sq_le_sq hsq ha_nn).trans (le_max_left _ _)
    have hchoose : ∃ k : Fin 8, (7 / 20 : ℝ) * N ≤ (omega8 ^ k.val * z).re := by
      rcases le_total a ((Real.sqrt 2)⁻¹ * (a + b)) with hle | hle
      · rw [max_eq_right hle] at hM_ge
        have hab_sum : a + b = |z.re| + |z.im| := max_add_min _ _
        rw [hab_sum] at hM_ge
        rcases le_total 0 z.re with hxr | hxr <;> rcases le_total 0 z.im with hyr | hyr
        · refine ⟨7, ?_⟩; change _ ≤ (omega8 ^ 7 * z).re; rw [h7]
          rwa [abs_of_nonneg hxr, abs_of_nonneg hyr] at hM_ge
        · refine ⟨1, ?_⟩; change _ ≤ (omega8 ^ 1 * z).re; rw [h1]
          rw [abs_of_nonneg hxr, abs_of_nonpos hyr] at hM_ge; linarith
        · refine ⟨5, ?_⟩; change _ ≤ (omega8 ^ 5 * z).re; rw [h5]
          rw [abs_of_nonpos hxr, abs_of_nonneg hyr] at hM_ge; linarith
        · refine ⟨3, ?_⟩; change _ ≤ (omega8 ^ 3 * z).re; rw [h3]
          rw [abs_of_nonpos hxr, abs_of_nonpos hyr] at hM_ge; linarith
      · rw [max_eq_left hle] at hM_ge
        rcases le_total |z.re| |z.im| with hxy | hxy
        · rw [show a = |z.im| from max_eq_right hxy] at hM_ge
          rcases le_total 0 z.im with hyr | hyr
          · refine ⟨6, ?_⟩; change _ ≤ (omega8 ^ 6 * z).re; rw [h6]
            rwa [abs_of_nonneg hyr] at hM_ge
          · refine ⟨2, ?_⟩; change _ ≤ (omega8 ^ 2 * z).re; rw [h2]
            rwa [abs_of_nonpos hyr] at hM_ge
        · rw [show a = |z.re| from max_eq_left hxy] at hM_ge
          rcases le_total 0 z.re with hxr | hxr
          · refine ⟨0, ?_⟩; change _ ≤ (omega8 ^ 0 * z).re; rw [h0]
            rwa [abs_of_nonneg hxr] at hM_ge
          · refine ⟨4, ?_⟩; change _ ≤ (omega8 ^ 4 * z).re; rw [h4]
            rwa [abs_of_nonpos hxr] at hM_ge
    obtain ⟨k, hk⟩ := hchoose
    refine ⟨k, fun s10 s11 s20 s21 hs10 hs11 hs1 hs20 hs20_le hs21 _ hs11_le hp20 _ => ?_⟩
    obtain ⟨hp', hq'⟩ := hre_pq k
    have hp_ge : (17 / 20 : ℝ) * N ≤
        ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (u + omega8 ^ k.val * v)‖ ^ 2 := by rw [hp']; linarith
    have hq_le : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (u - omega8 ^ k.val * v)‖ ^ 2 ≤
        (3 / 20 : ℝ) * N := by rw [hq']; linarith
    have hs11_bd : s11 ≤ 3 / 4 := by
      have h1' : s11 * ((1 / 5 : ℝ) * N) ≤ (3 / 20 : ℝ) * N := by
        nlinarith only [hs11_le, hq_le, hs11, hsmall]
      nlinarith only [h1', hN_pos]
    have hs10_ge : 1 / 4 ≤ s10 := by linarith
    have hs20_ge : 7 / 17 ≤ s20 := by
      have hu_le : ‖u‖ ^ 2 ≤ (1 / 2 : ℝ) * N := by dsimp only [N]; linarith
      have h1' : (1 - s20) * ((17 / 20 : ℝ) * N) ≤ (1 / 2 : ℝ) * N := by
        nlinarith only [hp20, hp_ge, hs20_le, hu_le]
      nlinarith only [h1', hN_pos]
    have hprod_ge' : (1 / 4 : ℝ) * (7 / 17 : ℝ) ≤ s10 * s20 :=
      mul_le_mul hs10_ge hs20_ge (by norm_num) hs10
    have hs11s21 : 0 ≤ s11 * s21 := mul_nonneg hs11 hs21
    linarith


/-! ### Part 5: Phase-Agnostic Escape Subround (`≥ 1 / 200`) -/

/-- Phase-agnostic `2 d + 10`-gate identity roundtrip `H(0..d-1) · T^k(d) · H(d) · H(d) ·
T^{8-k}(d) · H(d-1..0)` on wires starting at `start`. -/
@[expose] def escapeSubround (start d k : ℕ) : List DQPGate :=
  hadamardSeq start d ++
  List.replicate k (.phaseT (start + d)) ++
  [.hadamard (start + d), .hadamard (start + d)] ++
  List.replicate (8 - k) (.phaseT (start + d)) ++
  (hadamardSeq start d).reverse

theorem escapeSubround_eq (start d k : ℕ) :
    escapeSubround start d k =
      hadamardSeq start d ++
      List.replicate k (.phaseT (start + d)) ++
      [.hadamard (start + d), .hadamard (start + d)] ++
      List.replicate (8 - k) (.phaseT (start + d)) ++
      (hadamardSeq start d).reverse := rfl

theorem length_escapeSubround (start d k : ℕ) (hk : k ≤ 8) :
    (escapeSubround start d k).length = 2 * d + 10 := by
  simp only [escapeSubround, List.length_append, length_hadamardSeq, List.length_replicate,
    List.length_cons, List.length_nil, List.length_reverse]
  omega

theorem wellFormed_escapeSubround {m start d k : ℕ} (h : start + d < m) :
    ∀ g ∈ escapeSubround start d k, g.WellFormed m := by
  intro g hg
  simp only [escapeSubround, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_reverse] at hg
  rcases hg with ((((h1 | ⟨_, rfl⟩) | (rfl | rfl)) | ⟨_, rfl⟩) | h5)
  · exact wellFormed_hadamardSeq (by omega) g h1
  · exact h
  · exact h
  · exact h
  · exact h
  · exact wellFormed_hadamardSeq (by omega) g h5

theorem stateAt_escapeSubround_self {m start d k : ℕ} (h : start + d < m) (hk : k ≤ 8)
    (ψ : Qubits m) :
    stateAt m (escapeSubround start d k) ψ (2 * d + 10) = ψ := by
  have hlen : (hadamardSeq start d ++ List.replicate k (DQPGate.phaseT (start + d)) ++
      [DQPGate.hadamard (start + d), DQPGate.hadamard (start + d)] ++
      List.replicate (8 - k) (DQPGate.phaseT (start + d))).length = d + 10 := by
    simp [length_hadamardSeq]; omega
  unfold escapeSubround
  rw [show 2 * d + 10 = (hadamardSeq start d ++ List.replicate k (DQPGate.phaseT (start + d)) ++
      [DQPGate.hadamard (start + d), DQPGate.hadamard (start + d)] ++
      List.replicate (8 - k) (DQPGate.phaseT (start + d))).length + d by rw [hlen]; omega,
    stateAt_append_right]
  have hmid :
      stateAt m (hadamardSeq start d ++ List.replicate k (DQPGate.phaseT (start + d)) ++
          [DQPGate.hadamard (start + d), DQPGate.hadamard (start + d)] ++
          List.replicate (8 - k) (DQPGate.phaseT (start + d))) ψ (d + 10) =
        stateAt m (hadamardSeq start d) ψ d := by
    rw [show d + 10 = (hadamardSeq start d ++ List.replicate k (DQPGate.phaseT (start + d)) ++
          [DQPGate.hadamard (start + d), DQPGate.hadamard (start + d)]).length + (8 - k) by
        simp [length_hadamardSeq]; omega,
      stateAt_append_right]
    have hhh :
        stateAt m (hadamardSeq start d ++ List.replicate k (DQPGate.phaseT (start + d)) ++
            [DQPGate.hadamard (start + d), DQPGate.hadamard (start + d)]) ψ (d + k + 2) =
          stateAt m (List.replicate k (DQPGate.phaseT (start + d)))
            (stateAt m (hadamardSeq start d) ψ d) k := by
      rw [show d + k + 2 =
        (hadamardSeq start d ++ List.replicate k (DQPGate.phaseT (start + d))).length + 2
          by simp [length_hadamardSeq],
        stateAt_append_right]
      simp only [stateAt_succ, stateAt_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
        hadamard_eval_involutive h]
      rw [show (hadamardSeq start d ++ List.replicate k (DQPGate.phaseT (start + d))).length =
          (hadamardSeq start d).length + k by simp [length_hadamardSeq],
        stateAt_append_right, length_hadamardSeq]
    rw [show (hadamardSeq start d ++ List.replicate k (DQPGate.phaseT (start + d)) ++
        [DQPGate.hadamard (start + d), DQPGate.hadamard (start + d)]).length = d + k + 2 by
      simp [length_hadamardSeq]; omega, hhh]
    have hcomb : stateAt m (List.replicate (8 - k) (DQPGate.phaseT (start + d)))
        (stateAt m (List.replicate k (DQPGate.phaseT (start + d)))
          (stateAt m (hadamardSeq start d) ψ d) k) (8 - k) =
        stateAt m (List.replicate k (DQPGate.phaseT (start + d)) ++
          List.replicate (8 - k) (DQPGate.phaseT (start + d)))
          (stateAt m (hadamardSeq start d) ψ d) (k + (8 - k)) := by
      rw [show k + (8 - k) = (List.replicate k (DQPGate.phaseT (start + d))).length + (8 - k)
          by simp, stateAt_append_right, List.length_replicate]
    rw [hcomb, ← List.replicate_add, show k + (8 - k) = 8 by omega, phaseT_eval_eight h]
  rw [hlen, hmid]
  exact stateAt_hadamardSeq_rev_cancel (by omega) ψ

private theorem hvTrans_escapeSubround_seg3 {T : HiddenVariableTheory}
    (hM : MarginalizationAxiom T) (hI : IndifferenceAxiom T)
    {m start d : ℕ} (hsd_le : start + d ≤ m) (hsd1_le : start + d < m)
    {x y : Fin m → Bool} (hxd_ne : x ⟨start + d, hsd1_le⟩ ≠ y ⟨start + d, hsd1_le⟩)
    {ψa : Qubits m} {σ : ℂ} {k0 : Fin 8}
    (hk0 : let p' :=
      ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψa.ofLp x + omega8 ^ k0.val * (σ * ψa.ofLp y))‖ ^ 2
      let q' := ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψa.ofLp x - omega8 ^ k0.val * (σ * ψa.ofLp y))‖ ^ 2
      ∀ (s10 s11 s20 s21 : ℝ),
        0 ≤ s10 → 0 ≤ s11 → s10 + s11 = 1 →
        0 ≤ s20 → s20 ≤ 1 → 0 ≤ s21 → s21 ≤ 1 →
        s11 * ‖ψa.ofLp x‖ ^ 2 ≤ q' →
        (1 - s20) * p' ≤ ‖ψa.ofLp x‖ ^ 2 →
        (1 - s21) * q' ≤ ‖ψa.ofLp x‖ ^ 2 →
        (1 / 100 : ℝ) ≤ s10 * s20 + s11 * s21)
    {gs : List DQPGate} {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1) {a : ℕ}
    (ha_le : a + (2 * d + 10) ≤ gs.length)
    (kFin : Fin 8)
    (hkFin_def : kFin = if x ⟨start + d, hsd1_le⟩ then
      ⟨(8 - k0.val) % 8, Nat.mod_lt _ (by norm_num)⟩ else k0)
    (hgs_eq : ∀ s : ℕ, (hs : s < 2 * d + 10) →
      gs[a + s]'(by omega) = (escapeSubround start d kFin.val)[s]'(by
        rw [length_escapeSubround _ _ _ (by omega)]; exact hs))
    (hst_slice : ∀ t ≤ 2 * d + 10,
      stateAt m gs ψ₀ (a + t) = stateAt m (escapeSubround start d kFin.val) ψa t)
    (hst_d : stateAt m gs ψ₀ (a + d) = stateAt m (hadamardSeq start d) ψa d)
    (u : Fin d → Bool)
    (hxu_yu_flip : patchBits start d hsd_le y u =
      Function.update (patchBits start d hsd_le x u) ⟨start + d, hsd1_le⟩
        (!(patchBits start d hsd_le x u) ⟨start + d, hsd1_le⟩))
    (hamp_xu : (stateAt m gs ψ₀ (a + d)).ofLp (patchBits start d hsd_le x u) =
      (((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) * hadSign start d hsd_le (patchBits start d hsd_le x u)
        (fun j => x ⟨start + j.val, by omega⟩) * ψa.ofLp x)
    (hamp_yu : (stateAt m gs ψ₀ (a + d)).ofLp (patchBits start d hsd_le y u) =
      (((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) * hadSign start d hsd_le (patchBits start d hsd_le y u)
        (fun j => y ⟨start + j.val, by omega⟩) * ψa.ofLp y)
    (hnorm_xu : ‖(stateAt m gs ψ₀ (a + d)).ofLp (patchBits start d hsd_le x u)‖ ^ 2 =
      (1 / 2 : ℝ) ^ d * ‖ψa.ofLp x‖ ^ 2)
    (hnorm_yu : ‖(stateAt m gs ψ₀ (a + d)).ofLp (patchBits start d hsd_le y u)‖ ^ 2 =
      (1 / 2 : ℝ) ^ d * ‖ψa.ofLp y‖ ^ 2)
    (huσ : hadSign start d hsd_le (patchBits start d hsd_le x u) (fun j => x ⟨start +
      j.val, by omega⟩) *
      hadSign start d hsd_le (patchBits start d hsd_le y u) (fun j => y ⟨start + j.val, by omega⟩) =
        σ) :
    (1 / 100 : ℝ) ≤ hvTrans T m gs ψ₀ (a + d + kFin.val) 2
      (BitString.equivFin m (patchBits start d hsd_le x u))
      (BitString.equivFin m (patchBits start d hsd_le y u)) := by
  let xu := fun v : Fin d → Bool => patchBits start d hsd_le x v
  let yu := fun v : Fin d → Bool => patchBits start d hsd_le y v
  have hst_dk : stateAt m gs ψ₀ (a + d + kFin.val) =
      stateAt m (List.replicate kFin.val (.phaseT (start + d)))
        (stateAt m gs ψ₀ (a + d)) kFin.val := by
    rw [show a + d + kFin.val = a + (d + kFin.val) by omega, hst_slice (d + kFin.val) (by omega),
      hst_d]
    unfold escapeSubround
    rw [stateAt_append_left m _ _ ψa (by simp [length_hadamardSeq]),
      stateAt_append_left m _ _ ψa (by simp [length_hadamardSeq]),
      stateAt_append_left m _ _ ψa (by simp [length_hadamardSeq]),
      show d + kFin.val = (hadamardSeq start d).length + kFin.val by rw [length_hadamardSeq],
      stateAt_append_right, length_hadamardSeq]
  have hg1 : gs[a + d + kFin.val]'(by omega) = .hadamard (start + d) := by
    have hgs_s : gs[a + d + kFin.val]'(by omega) =
        (escapeSubround start d kFin.val)[d + kFin.val]'(by
          rw [length_escapeSubround _ _ _ (by omega)]; omega) := by
      convert hgs_eq (d + kFin.val) (by omega) using 2; omega
    rw [hgs_s]
    unfold escapeSubround
    rw [List.getElem_append_left (by simp [length_hadamardSeq]),
      List.getElem_append_left (by simp [length_hadamardSeq]),
      List.getElem_append_right (by simp [length_hadamardSeq])]
    have h0 : d + kFin.val - (hadamardSeq start d ++
        List.replicate kFin.val (DQPGate.phaseT (start + d))).length = 0 := by
      simp [length_hadamardSeq]
    simp only [h0, List.getElem_cons_zero]
  have hg2 : gs[a + d + kFin.val + 1]'(by omega) = .hadamard (start + d) := by
    have hgs_s : gs[a + d + kFin.val + 1]'(by omega) =
        (escapeSubround start d kFin.val)[d + kFin.val + 1]'(by
          rw [length_escapeSubround _ _ _ (by omega)]; omega) := by
      convert hgs_eq (d + kFin.val + 1) (by omega) using 2; omega
    rw [hgs_s]
    unfold escapeSubround
    rw [List.getElem_append_left (by simp [length_hadamardSeq]; omega),
      List.getElem_append_left (by simp [length_hadamardSeq]; omega),
      List.getElem_append_right (by simp [length_hadamardSeq])]
    have h1 : d + kFin.val + 1 - (hadamardSeq start d ++
        List.replicate kFin.val (DQPGate.phaseT (start + d))).length = 1 := by
      simp [length_hadamardSeq]
    simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero]
  set ix := BitString.equivFin m (xu u)
  set iy := BitString.equivFin m (yu u)
  have hix_ne : ix ≠ iy := fun h => hxd_ne (by
    have := congrFun ((BitString.equivFin m).injective h) ⟨start + d, hsd1_le⟩
    simpa [xu, yu, patchBits_apply] using this)
  set ψ1 := stateAt m gs ψ₀ (a + d + kFin.val)
  set ψ2 := stateAt m gs ψ₀ (a + d + kFin.val + 1)
  set ψ3 := stateAt m gs ψ₀ (a + d + kFin.val + 2)
  have hψ2_eq : ψ2 = (DQPGate.hadamard (start + d)).eval m ψ1 := by
    simp [ψ2, ψ1, stateAt_succ, show a + d + kFin.val < gs.length by omega, hg1]
  have hψ3_eq : ψ3 = ψ1 := by
    have : ψ3 = (DQPGate.hadamard (start + d)).eval m ψ2 := by
      simp [ψ3, ψ2, stateAt_succ, show a + d + kFin.val + 1 < gs.length by omega, hg2]
    rw [this, hψ2_eq, hadamard_eval_involutive hsd1_le]
  -- Compute `‖ψ1(xu u)‖²`, `‖ψ1(yu u)‖²`, `‖ψ2(xu u)‖²`, `‖ψ2(yu u)‖²` up to common factor
  -- `(1/2)^d`.
  have hψ1_x : ψ1.ofLp (xu u) =
      (if x ⟨start + d, hsd1_le⟩ then omega8 ^ kFin.val else 1) *
        (stateAt m gs ψ₀ (a + d)).ofLp (xu u) := by
    rw [show ψ1 = stateAt m (List.replicate kFin.val (.phaseT (start + d)))
        (stateAt m gs ψ₀ (a + d)) kFin.val from hst_dk, phaseT_eval_pow hsd1_le]
    simp [xu, patchBits_apply]
  have hψ1_y : ψ1.ofLp (yu u) =
      (if y ⟨start + d, hsd1_le⟩ then omega8 ^ kFin.val else 1) *
        (stateAt m gs ψ₀ (a + d)).ofLp (yu u) := by
    rw [show ψ1 = stateAt m (List.replicate kFin.val (.phaseT (start + d)))
        (stateAt m gs ψ₀ (a + d)) kFin.val from hst_dk, phaseT_eval_pow hsd1_le]
    simp [yu, patchBits_apply]
  have hω_norm (r : ℕ) : ‖omega8 ^ r‖ = 1 := by
    rw [norm_pow, omega8_eq]
    have h1 : Complex.I * ((π : ℂ) / 4) = ((π / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hnorm_ψ1_x : ‖ψ1.ofLp (xu u)‖ ^ 2 = (1 / 2 : ℝ) ^ d * ‖ψa.ofLp x‖ ^ 2 := by
    rw [hψ1_x, norm_mul, mul_pow, hnorm_xu]
    cases x ⟨start + d, hsd1_le⟩ <;> simp [hω_norm]
  have hnorm_ψ1_y : ‖ψ1.ofLp (yu u)‖ ^ 2 = (1 / 2 : ℝ) ^ d * ‖ψa.ofLp y‖ ^ 2 := by
    rw [hψ1_y, norm_mul, mul_pow, hnorm_yu]
    cases y ⟨start + d, hsd1_le⟩ <;> simp [hω_norm]
  have hscale_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ d := by positivity
  -- Match `{ψ2(xu u), ψ2(yu u)}` to `{p', q'}` of `two_by_two_escape_ge` scaled by `(1/2)^d`.
  set p' := ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψa.ofLp x + omega8 ^ k0.val * (σ * ψa.ofLp y))‖ ^ 2
  set q' := ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψa.ofLp x - omega8 ^ k0.val * (σ * ψa.ofLp y))‖ ^ 2
  have hpq_match :
      (‖ψ2.ofLp (xu u)‖ ^ 2 = (1 / 2 : ℝ) ^ d * p' ∧
        ‖ψ2.ofLp (yu u)‖ ^ 2 = (1 / 2 : ℝ) ^ d * q') ∨
      (‖ψ2.ofLp (xu u)‖ ^ 2 = (1 / 2 : ℝ) ^ d * q' ∧
        ‖ψ2.ofLp (yu u)‖ ^ 2 = (1 / 2 : ℝ) ^ d * p') := by
    have hfx : Function.update (xu u) ⟨start + d, hsd1_le⟩ (!(xu u) ⟨start + d, hsd1_le⟩) =
        yu u := (hxu_yu_flip).symm
    have hfy : Function.update (yu u) ⟨start + d, hsd1_le⟩ (!(yu u) ⟨start + d, hsd1_le⟩) =
        xu u := by dsimp only [xu, yu]; rw [hxu_yu_flip]; simp [Function.update_idem]
    have h2x : ψ2.ofLp (xu u) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (if x ⟨start + d, hsd1_le⟩ then ψ1.ofLp (yu u) - ψ1.ofLp (xu u)
         else ψ1.ofLp (xu u) + ψ1.ofLp (yu u)) := by
      rw [hψ2_eq, DQPGate.eval_apply (g := .hadamard (start + d)) hsd1_le]
      dsimp only; rw [dite_eq_left hsd1_le, hfx]; simp [xu, patchBits_apply]
    have h2y : ψ2.ofLp (yu u) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (if y ⟨start + d, hsd1_le⟩ then ψ1.ofLp (xu u) - ψ1.ofLp (yu u)
         else ψ1.ofLp (yu u) + ψ1.ofLp (xu u)) := by
      rw [hψ2_eq, DQPGate.eval_apply (g := .hadamard (start + d)) hsd1_le]
      dsimp only; rw [dite_eq_left hsd1_le, hfy]; simp [yu, patchBits_apply]
    set s_x := hadSign start d hsd_le (xu u) (fun j => x ⟨start + j.val, by omega⟩)
    set s_y := hadSign start d hsd_le (yu u) (fun j => y ⟨start + j.val, by omega⟩)
    have hsx_sq : s_x * s_x = 1 := hadSign_sq hsd_le _ _
    have hsy_eq : s_y = s_x * σ := by
      have : s_x * (s_x * s_y) = s_x * σ := congrArg (s_x * ·) huσ
      linear_combination this - s_y * hsx_sq
    have hcs : ‖(((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) * s_x‖ ^ 2 = (1 / 2 : ℝ) ^ d := by
      rw [norm_mul, mul_pow, norm_hadSign, one_pow, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), ← pow_mul, mul_comm d 2, pow_mul, inv_pow,
        Real.sq_sqrt (by norm_num), one_div]
    cases hbx : x ⟨start + d, hsd1_le⟩ <;> cases hby : y ⟨start + d, hsd1_le⟩
    · exact absurd (hbx.trans hby.symm) hxd_ne
    · -- `x_d = false`, `y_d = true`, so `kFin = k0`.
      left
      have hkF : kFin.val = k0.val := by simp [hkFin_def, hbx]
      have h1x : ψ1.ofLp (xu u) = (((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) * s_x * ψa.ofLp x := by
        rw [hψ1_x, hbx, hamp_xu]; simp [s_x]
      have h1y : ψ1.ofLp (yu u) =
          (((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) * s_x * (omega8 ^ k0.val * (σ * ψa.ofLp y)) := by
        rw [hψ1_y, hby, hamp_yu, hkF]
        change (if true = true then omega8 ^ k0.val else 1) *
          ((((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) * s_y * ψa.ofLp y) = _
        rw [hsy_eq]; simp only [↓reduceIte]; ring
      constructor
      · rw [h2x, hbx, h1x, h1y]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hfac : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) * s_x * ψa.ofLp x +
             (((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) * s_x * (omega8 ^ k0.val * (σ * ψa.ofLp y))) =
            ((((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) * s_x) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψa.ofLp x +
                omega8 ^ k0.val * (σ * ψa.ofLp y))) := by
          ring
        rw [hfac, norm_mul, mul_pow, hcs]
      · rw [h2y, hby, h1x, h1y]; simp only [↓reduceIte]
        have hfac : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) * s_x * ψa.ofLp x -
             (((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) * s_x * (omega8 ^ k0.val * (σ * ψa.ofLp y))) =
            ((((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) * s_x) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψa.ofLp x -
                omega8 ^ k0.val * (σ * ψa.ofLp y))) := by
          ring
        rw [hfac, norm_mul, mul_pow, hcs]
    · -- `x_d = true`, `y_d = false`, so `kFin.val = (8 - k0.val) % 8`, `omega8^(kFin + k0) = 1`.
      right
      have hkF : omega8 ^ kFin.val * omega8 ^ k0.val = 1 := by
        have hkFv : kFin.val = (8 - k0.val) % 8 := by simp [hkFin_def, hbx]
        have hmod : (kFin.val + k0.val) % 8 = 0 := by rw [hkFv]; have := k0.isLt; omega
        rw [← pow_add]
        have hdiv : kFin.val + k0.val = 8 * ((kFin.val + k0.val) / 8) := by omega
        rw [hdiv, pow_mul, omega8_pow_eight, one_pow]
      have h1x : ψ1.ofLp (xu u) =
          ((((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) * s_x * omega8 ^ kFin.val) * ψa.ofLp x := by
        rw [hψ1_x, hbx, hamp_xu]; simp only [↓reduceIte]; ring
      have h1y : ψ1.ofLp (yu u) =
          ((((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) * s_x * omega8 ^ kFin.val) *
            (omega8 ^ k0.val * (σ * ψa.ofLp y)) := by
        rw [hψ1_y, hby, hamp_yu]
        change (if false = true then omega8 ^ kFin.val else 1) *
          ((((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) * s_y * ψa.ofLp y) = _
        rw [hsy_eq]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        calc (((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) * (s_x * σ) * ψa.ofLp y
            = (((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) * s_x *
                (omega8 ^ kFin.val * omega8 ^ k0.val) * (σ * ψa.ofLp y) := by rw [hkF]; ring
          _ = _ := by ring
      have hcs' : ‖(((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) * s_x * omega8 ^ kFin.val‖ ^ 2 =
          (1 / 2 : ℝ) ^ d := by
        rw [norm_mul, mul_pow, hcs, hω_norm, one_pow, mul_one]
      constructor
      · rw [h2x, hbx, h1x, h1y]; simp only [↓reduceIte]
        have hfac : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (((((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) * s_x * omega8 ^ kFin.val) *
              (omega8 ^ k0.val * (σ * ψa.ofLp y)) -
             ((((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) * s_x * omega8 ^ kFin.val) * ψa.ofLp x) =
            -((((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) * s_x * omega8 ^ kFin.val) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψa.ofLp x -
                omega8 ^ k0.val * (σ * ψa.ofLp y))) := by
          ring
        rw [hfac, norm_mul, norm_neg, mul_pow, hcs']
      · rw [h2y, hby, h1x, h1y]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hfac : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (((((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) * s_x * omega8 ^ kFin.val) *
              (omega8 ^ k0.val * (σ * ψa.ofLp y)) +
             ((((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) * s_x * omega8 ^ kFin.val) * ψa.ofLp x) =
            ((((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) * s_x * omega8 ^ kFin.val) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψa.ofLp x +
                omega8 ^ k0.val * (σ * ψa.ofLp y))) := by
          ring
        rw [hfac, norm_mul, mul_pow, hcs']
    · exact absurd (hbx.trans hby.symm) hxd_ne
  -- Apply `hk0` to the 2-element block `{ix, iy}` across the two Hadamard steps `H_1, H_2`.
  let S1 := hvStep T m gs ψ₀ (a + d + kFin.val)
  let S2 := hvStep T m gs ψ₀ (a + d + kFin.val + 1)
  have hS1_st := isRowStochastic_hvStep T m gs hψ₀ (a + d + kFin.val)
  have hS2_st := isRowStochastic_hvStep T m gs hψ₀ (a + d + kFin.val + 1)
  have hS1_blk : IsMatrixBlock S1 {ix, iy} :=
    isMatrixBlock_hvStep hI m gs hψ₀ (by omega)
      (by rw [hg1]; dsimp only [ix, iy, xu, yu]
          simpa [hxu_yu_flip] using isMatrixBlock_hadamard_pair hsd1_le (xu u))
  have hS2_blk : IsMatrixBlock S2 {ix, iy} :=
    isMatrixBlock_hvStep hI m gs hψ₀ (by omega)
      (by rw [hg2]; dsimp only [ix, iy, xu, yu]
          simpa [hxu_yu_flip] using isMatrixBlock_hadamard_pair hsd1_le (xu u))
  have hS1_sum : S1 ix ix + S1 ix iy = 1 := by
    have h := hS1_st.2 ix
    rw [← Finset.sum_subset (s₁ := {ix, iy}) (Finset.subset_univ _) fun j _ hnot =>
      hS1_blk ix j (Or.inl ⟨by simp, by simpa using hnot⟩), Finset.sum_pair hix_ne] at h
    exact h
  have hS2_x_sum : S2 ix ix + S2 ix iy = 1 := by
    have h := hS2_st.2 ix
    rw [← Finset.sum_subset (s₁ := {ix, iy}) (Finset.subset_univ _) fun j _ hnot =>
      hS2_blk ix j (Or.inl ⟨by simp, by simpa using hnot⟩), Finset.sum_pair hix_ne] at h
    exact h
  have hS2_y_sum : S2 iy ix + S2 iy iy = 1 := by
    have h := hS2_st.2 iy
    rw [← Finset.sum_subset (s₁ := {ix, iy}) (Finset.subset_univ _) fun j _ hnot =>
      hS2_blk iy j (Or.inl ⟨by simp, by simpa using hnot⟩), Finset.sum_pair hix_ne] at h
    exact h
  have htr2_eq : hvTrans T m gs ψ₀ (a + d + kFin.val) 2 ix iy =
      S1 ix ix * S2 ix iy + S1 ix iy * S2 iy iy := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, hvTrans_add, hvTrans_one, hvTrans_one, Matrix.mul_apply]
    change ∑ j : Fin (2 ^ m), S1 ix j * S2 j iy = _
    rw [← Finset.sum_subset (s₁ := {ix, iy}) (Finset.subset_univ _) fun j _ hnot => by
      rw [hS1_blk ix j (Or.inl ⟨by simp, by simpa using hnot⟩), zero_mul],
      Finset.sum_pair hix_ne]
  have hm1 (j : Fin (2 ^ m)) : S1 ix j * ‖ψ1.ofLp (xu u)‖ ^ 2 ≤
      ‖ψ2.ofLp ((BitString.equivFin m).symm j)‖ ^ 2 := by
    have hm := hvStep_marginal hM m gs hψ₀ (by omega : a + d + kFin.val < gs.length) j
    rw [← hm]
    have hle := Finset.single_le_sum
      (f := fun i => hvStep T m gs ψ₀ (a + d + kFin.val) i j *
        ‖(stateAt m gs ψ₀ (a + d + kFin.val)).ofLp ((BitString.equivFin m).symm i)‖ ^ 2)
      (fun i _ => mul_nonneg (hS1_st.1 i j) (sq_nonneg _)) (Finset.mem_univ ix)
    simpa only [ψ1, S1, ix, Equiv.symm_apply_apply] using hle
  have hm2 (i : Fin (2 ^ m)) : S2 i ix * ‖ψ2.ofLp ((BitString.equivFin m).symm i)‖ ^ 2 ≤
      ‖ψ1.ofLp (xu u)‖ ^ 2 := by
    have hm := hvStep_marginal hM m gs hψ₀ (by omega : a + d + kFin.val + 1 < gs.length) ix
    rw [show a + d + kFin.val + 1 + 1 = a + d + kFin.val + 2 by omega] at hm
    have h3x : ‖ψ3.ofLp ((BitString.equivFin m).symm ix)‖ ^ 2 = ‖ψ1.ofLp (xu u)‖ ^ 2 := by
      rw [hψ3_eq]; simp [ix]
    rw [← h3x, ← hm]
    exact Finset.single_le_sum
      (f := fun i' => hvStep T m gs ψ₀ (a + d + kFin.val + 1) i' ix *
        ‖(stateAt m gs ψ₀ (a + d + kFin.val + 1)).ofLp ((BitString.equivFin m).symm i')‖ ^ 2)
      (fun i' _ => mul_nonneg (hS2_st.1 i' ix) (sq_nonneg _)) (Finset.mem_univ i)
  rw [htr2_eq]
  rcases hpq_match with ⟨hp2x, hq2y⟩ | ⟨hq2x, hp2y⟩
  · refine hk0 (S1 ix ix) (S1 ix iy) (S2 ix iy) (S2 iy iy)
      (hS1_st.1 ix ix) (hS1_st.1 ix iy) hS1_sum
      (hS2_st.1 ix iy) (by linarith [hS2_st.1 ix ix])
      (hS2_st.1 iy iy) (by linarith [hS2_st.1 iy ix]) ?_ ?_ ?_
    · have h := hm1 iy; simp only [iy, Equiv.symm_apply_apply] at h
      rw [hnorm_ψ1_x, hq2y] at h; exact le_of_mul_le_mul_left (by linarith) hscale_pos
    · have h := hm2 ix; simp only [ix, Equiv.symm_apply_apply] at h
      rw [hnorm_ψ1_x, hp2x, show S2 ix ix = 1 - S2 ix iy by linarith] at h
      exact le_of_mul_le_mul_left (by linarith) hscale_pos
    · have h := hm2 iy; simp only [iy, Equiv.symm_apply_apply] at h
      rw [hnorm_ψ1_x, hq2y, show S2 iy ix = 1 - S2 iy iy by linarith] at h
      exact le_of_mul_le_mul_left (by linarith) hscale_pos
  · rw [add_comm]
    refine hk0 (S1 ix iy) (S1 ix ix) (S2 iy iy) (S2 ix iy)
      (hS1_st.1 ix iy) (hS1_st.1 ix ix) (by linarith)
      (hS2_st.1 iy iy) (by linarith [hS2_st.1 iy ix])
      (hS2_st.1 ix iy) (by linarith [hS2_st.1 ix ix]) ?_ ?_ ?_
    · have h := hm1 ix; simp only [ix, Equiv.symm_apply_apply] at h
      rw [hnorm_ψ1_x, hq2x] at h; exact le_of_mul_le_mul_left (by linarith) hscale_pos
    · have h := hm2 iy; simp only [iy, Equiv.symm_apply_apply] at h
      rw [hnorm_ψ1_x, hp2y, show S2 iy ix = 1 - S2 iy iy by linarith] at h
      exact le_of_mul_le_mul_left (by linarith) hscale_pos
    · have h := hm2 ix; simp only [ix, Equiv.symm_apply_apply] at h
      rw [hnorm_ψ1_x, hq2x, show S2 ix ix = 1 - S2 ix iy by linarith] at h
      exact le_of_mul_le_mul_left (by linarith) hscale_pos

/-- **Phase-Agnostic 2-State Escape Theorem**: if a 2-element block `{x, y} ⊆ B` agrees outside
`[start, start + ℓ)` with `0 < ‖ψ_a(x)‖² ≤ ‖ψ_a(y)‖²` (arbitrary complex amplitudes!), then for
the highest differing bit `d < ℓ` there exists `k < 8` such that running `escapeSubround start d k`
transitions `x → y` with probability at least `1 / 200`. -/
theorem hvTrans_escapeSubround_pair_ge {T : HiddenVariableTheory}
    (hM : MarginalizationAxiom T) (hI : IndifferenceAxiom T)
    (m start ℓ : ℕ) (hstart : start + ℓ ≤ m)
    (B : Set (Fin (2 ^ m)))
    (hB_flip : ∀ j : Fin ℓ, ∀ z : Fin m → Bool,
      BitString.equivFin m z ∈ B ↔
        BitString.equivFin m (Function.update z ⟨start + j.val, by omega⟩
          (!z ⟨start + j.val, by omega⟩)) ∈ B)
    (x y : Fin m → Bool) (hxy : x ≠ y)
    (hxB : BitString.equivFin m x ∈ B) (hyB : BitString.equivFin m y ∈ B)
    (hagree : ∀ i : Fin m, (i.val < start ∨ start + ℓ ≤ i.val) → x i = y i)
    (ψa : Qubits m)
    (hsupp : ∀ z : Fin m → Bool, BitString.equivFin m z ∈ B → z ≠ x → z ≠ y → ψa.ofLp z = 0)
    (hamp_pos : 0 < ‖ψa.ofLp x‖ ^ 2) (hamp_le : ‖ψa.ofLp x‖ ^ 2 ≤ ‖ψa.ofLp y‖ ^ 2) :
    ∃ (d : Fin ℓ) (k : Fin 8),
      ∀ (gs : List DQPGate) (ψ₀ : Qubits m) (_hψ₀ : ‖ψ₀‖ = 1) (a : ℕ),
        stateAt m gs ψ₀ a = ψa →
        (∀ s : ℕ, (hs : s < 2 * d.val + 10) →
          ∃ hlt : a + s < gs.length, gs[a + s]'hlt = (escapeSubround start d.val k.val)[s]'(by
            rw [length_escapeSubround _ _ _ (by omega)]; exact hs)) →
        (1 / 200 : ℝ) ≤
          hvTrans T m gs ψ₀ a (2 * d.val +
            10) (BitString.equivFin m x) (BitString.equivFin m y) := by
  -- Find highest differing bit `dFin : Fin ℓ`.
  have hdiff_ne : (Finset.univ.filter fun j : Fin ℓ =>
      x ⟨start + j.val, by omega⟩ ≠ y ⟨start + j.val, by omega⟩).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hxy; funext i
    by_cases hi : start ≤ i.val ∧ i.val < start + ℓ
    · by_contra hne
      have : (⟨i.val - start, by omega⟩ : Fin ℓ) ∈ Finset.univ.filter (fun j : Fin ℓ =>
          x ⟨start + j.val, by omega⟩ ≠ y ⟨start + j.val, by omega⟩) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have he : (⟨start + (i.val - start), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
        rwa [he]
      rw [hemp] at this; exact Finset.notMem_empty _ this
    · exact hagree i (by omega)
  obtain ⟨dFin, hdFin_eq⟩ : ∃ dFin, dFin = (Finset.univ.filter fun j : Fin ℓ =>
      x ⟨start + j.val, by omega⟩ ≠ y ⟨start + j.val, by omega⟩).max' hdiff_ne := ⟨_, rfl⟩
  obtain ⟨d, hd_eq⟩ : ∃ d, d = dFin.val := ⟨_, rfl⟩
  have hd_lt : d < ℓ := hd_eq ▸ dFin.isLt
  have hsd_le : start + d ≤ m := by omega
  have hsd1_le : start + d < m := by omega
  have hxd_ne : x ⟨start + d, hsd1_le⟩ ≠ y ⟨start + d, hsd1_le⟩ := by
    have hmem := (Finset.mem_filter.mp (Finset.max'_mem _ hdiff_ne)).2
    rw [← hdFin_eq] at hmem
    simpa only [hd_eq] using hmem
  have hagree_hi : ∀ i : Fin m, (i.val < start ∨ start + d < i.val) → x i = y i := by
    intro i hi
    rcases hi with hlt | hgt
    · exact hagree i (Or.inl hlt)
    · by_cases hiℓ : i.val < start + ℓ
      · by_contra hne
        have hmem : (⟨i.val - start, by omega⟩ : Fin ℓ) ∈ Finset.univ.filter (fun j : Fin ℓ =>
            x ⟨start + j.val, by omega⟩ ≠ y ⟨start + j.val, by omega⟩) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have he : (⟨start + (i.val - start), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
          rwa [he]
        have hle := Finset.le_max' _ _ hmem
        rw [← hdFin_eq] at hle
        have : i.val - start ≤ d := by rw [hd_eq]; exact hle
        omega
      · exact hagree i (Or.inr (by omega))
  -- Partition `Fin d → Bool` by the relative sign `σ(u) = hadSign(x_u, ux) * hadSign(y_u, uy) ∈
  -- {±1}`.
  let xu (u : Fin d → Bool) : Fin m → Bool := patchBits start d hsd_le x u
  let yu (u : Fin d → Bool) : Fin m → Bool := patchBits start d hsd_le y u
  let relSign (u : Fin d → Bool) : ℂ :=
    hadSign start d hsd_le (xu u) (fun j => x ⟨start + j.val, by omega⟩) *
      hadSign start d hsd_le (yu u) (fun j => y ⟨start + j.val, by omega⟩)
  have hrel_pm (u : Fin d → Bool) : relSign u = 1 ∨ relSign u = -1 := by
    have hsq : relSign u * relSign u = 1 := by
      dsimp only [relSign]
      have h1 := hadSign_sq hsd_le (xu u) (fun j => x ⟨start + j.val, by omega⟩)
      have h2 := hadSign_sq hsd_le (yu u) (fun j => y ⟨start + j.val, by omega⟩)
      linear_combination h1 * (hadSign start d hsd_le (yu u) (fun j => y ⟨start +
        j.val, by omega⟩)) ^ 2 + h2
    exact sq_eq_one_iff.mp (by rw [sq]; exact hsq)
  let Spos : Finset (Fin d → Bool) := Finset.univ.filter fun u => relSign u = 1
  let Sneg : Finset (Fin d → Bool) := Finset.univ.filter fun u => relSign u = -1
  have hcard_sum : Spos.card + Sneg.card = 2 ^ d := by
    have hdisj : Disjoint Spos Sneg := Finset.disjoint_left.mpr fun u h1 h2 => by
      have ha := (Finset.mem_filter.mp h1).2
      have hb := (Finset.mem_filter.mp h2).2
      rw [ha] at hb; norm_num at hb
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : Spos ∪ Sneg = Finset.univ := by
      ext u; simp only [Finset.mem_union, Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; exact hrel_pm u
    rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hchoose_σ : ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
      2 ^ d ≤ 2 * (Finset.univ.filter fun u : Fin d → Bool => relSign u = σ).card := by
    by_cases h : 2 ^ d ≤ 2 * Spos.card
    · exact ⟨1, Or.inl rfl, h⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩; change 2 ^ d ≤ 2 * Sneg.card; omega
  obtain ⟨σ, hσ_pm, hσ_card⟩ := hchoose_σ
  have hσ_norm : ‖σ‖ = 1 := by rcases hσ_pm with rfl | rfl <;> simp
  obtain ⟨k0, hk0⟩ := two_by_two_escape_ge (ψa.ofLp x) (σ * ψa.ofLp y) hamp_pos
    (by rw [norm_mul, hσ_norm, one_mul]; exact hamp_le)
  -- Adjust `k` if `x ⟨start + d⟩ = true` (where `T^k` acts on `x` instead of `y`).
  let kFin : Fin 8 :=
    if x ⟨start + d, hsd1_le⟩ then ⟨(8 - k0.val) % 8, Nat.mod_lt _ (by norm_num)⟩ else k0
  refine ⟨dFin, kFin, fun gs ψ₀ hψ₀ a hψa hslice => ?_⟩
  rw [← hd_eq]
  have hslice' : ∀ s : ℕ, (hs : s < 2 * d + 10) →
      ∃ hlt : a + s < gs.length, gs[a + s]'hlt = (escapeSubround start d kFin.val)[s]'(by
        rw [length_escapeSubround _ _ _ (by omega)]; exact hs) := by
    intro s hs
    have hs' : s < 2 * dFin.val + 10 := by rw [← hd_eq]; exact hs
    obtain ⟨hlt, hgt⟩ := hslice s hs'
    refine ⟨hlt, hgt.trans ?_⟩
    have hgen : ∀ (d₁ d₂ : ℕ) (h : d₁ = d₂)
        (h1 : s < (escapeSubround start d₁ kFin.val).length)
        (h2 : s < (escapeSubround start d₂ kFin.val).length),
        (escapeSubround start d₁ kFin.val)[s]'h1 =
          (escapeSubround start d₂ kFin.val)[s]'h2 := by rintro _ _ rfl _ _; rfl
    exact hgen dFin.val d hd_eq.symm _ _
  have ha_le : a + (2 * d + 10) ≤ gs.length := by
    obtain ⟨hlt, _⟩ := hslice' (2 * d + 9) (by omega); omega
  have hgs_eq : ∀ s : ℕ, (hs : s < 2 * d + 10) →
      gs[a + s]'(by omega) = (escapeSubround start d kFin.val)[s]'(by
        rw [length_escapeSubround _ _ _ (by omega)]; exact hs) := fun s hs =>
    (hslice' s hs).choose_spec
  have hst_slice : ∀ t ≤ 2 * d + 10,
      stateAt m gs ψ₀ (a + t) = stateAt m (escapeSubround start d kFin.val) ψa t := by
    intro t ht
    induction t with
    | zero => simp [hψa, stateAt_zero]
    | succ t ih =>
      rw [show a + (t + 1) = (a + t) + 1 by omega]
      have h1 : gs[a + t]? = some (gs[a + t]'(by omega)) := List.getElem?_eq_getElem (by omega)
      have h2 : (escapeSubround start d kFin.val)[t]? =
          some ((escapeSubround start d kFin.val)[t]'(by
            rw [length_escapeSubround _ _ _ (by omega)]; omega)) :=
        List.getElem?_eq_getElem (by rw [length_escapeSubround _ _ _ (by omega)]; omega)
      simp only [stateAt_succ, h1, h2, ih (by omega), hgs_eq t (by omega)]
  have hxu_yu_flip (u : Fin d → Bool) :
      yu u = Function.update (xu u) ⟨start + d, hsd1_le⟩ (!(xu u) ⟨start + d, hsd1_le⟩) := by
    funext i
    by_cases hi : start ≤ i.val ∧ i.val < start + d
    · have hne : i ≠ ⟨start + d, hsd1_le⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      simp [yu, xu, patchBits_apply, hi, Function.update_of_ne hne]
    · by_cases hid : i.val = start + d
      · have hieq : i = ⟨start + d, hsd1_le⟩ := Fin.ext hid
        rw [hieq, Function.update_self]
        simp only [yu, xu, patchBits_apply,
          show ¬ (start ≤ start + d ∧ start + d < start + d) by omega, ↓reduceDIte]
        cases hx : x ⟨start + d, hsd1_le⟩ <;> cases hy : y ⟨start + d, hsd1_le⟩
        · exact absurd (hx.trans hy.symm) hxd_ne
        · rfl
        · rfl
        · exact absurd (hx.trans hy.symm) hxd_ne
      · have hne : i ≠ ⟨start + d, hsd1_le⟩ := fun h => hid (congrArg Fin.val h)
        simp only [yu, xu, patchBits_apply, hi, ↓reduceDIte, Function.update_of_ne hne]
        exact (hagree_hi i (by omega)).symm
  have hpatch_B : ∀ (z : Fin m → Bool) (u : Fin d → Bool),
      BitString.equivFin m z ∈ B → BitString.equivFin m (patchBits start d hsd_le z u) ∈ B := by
    intro z u hzB
    have hstep : ∀ (k : ℕ) (hk : k ≤ d), BitString.equivFin m
        (fun i => if hi : start ≤ i.val ∧ i.val < start + k then u ⟨i.val - start, by omega⟩
          else z i) ∈ B := by
      intro k; induction k with
      | zero =>
        intro _
        have hfun : (fun i : Fin m => if hi : start ≤ i.val ∧ i.val < start + 0 then
            u ⟨i.val - start, by omega⟩ else z i) = z := funext fun i => dite_eq_right (by omega)
        rwa [hfun]
      | succ k ihk =>
        intro hk
        set w0 : Fin m → Bool := fun i =>
          if hi : start ≤ i.val ∧ i.val < start + k then u ⟨i.val - start, by omega⟩ else z i
        have hw0 := ihk (by omega)
        set w1 : Fin m → Bool := fun i =>
          if hi : start ≤ i.val ∧ i.val < start + (k + 1) then u ⟨i.val - start, by omega⟩ else z i
        by_cases hsame : u ⟨k, by omega⟩ = z ⟨start + k, by omega⟩
        · have heq : w1 = w0 := by
            funext i; dsimp only [w1, w0]
            by_cases h1 : start ≤ i.val ∧ i.val < start + k
            · rw [dite_eq_left (show start ≤ i.val ∧ i.val < start + (k + 1) by omega),
                dite_eq_left h1]
            · by_cases h2 : i.val = start + k
              · rw [dite_eq_left (show start ≤ i.val ∧ i.val < start + (k + 1) by omega),
                  dite_eq_right h1]
                have hi1 : (⟨i.val - start, by omega⟩ : Fin d) = ⟨k, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                have hi2 : i = ⟨start + k, by omega⟩ := Fin.ext h2
                rw [hi1, hi2, hsame]
              · rw [dite_eq_right (show ¬ (start ≤ i.val ∧ i.val < start + (k + 1)) by omega),
                  dite_eq_right h1]
          rwa [heq]
        · have heq : w1 = Function.update w0 ⟨start + k, by omega⟩ (!w0 ⟨start + k, by omega⟩) := by
            funext i; dsimp only [w1, w0]
            by_cases h1 : start ≤ i.val ∧ i.val < start + k
            · have hne : i ≠ ⟨start + k, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
              rw [Function.update_of_ne hne,
                dite_eq_left (show start ≤ i.val ∧ i.val < start + (k + 1) by omega),
                dite_eq_left h1]
            · by_cases h2 : i.val = start + k
              · have hi2 : i = ⟨start + k, by omega⟩ := Fin.ext h2
                rw [hi2, Function.update_self,
                  dite_eq_left (show start ≤ start + k ∧ start + k < start + (k + 1) by omega),
                  dite_eq_right (show ¬ (start ≤ start + k ∧ start + k < start + k) by omega)]
                have hi1 : (⟨start + k - start, by omega⟩ : Fin d) = ⟨k, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hi1]
                cases hu : u ⟨k, by omega⟩ <;> cases hz : z ⟨start + k, by omega⟩
                · exact absurd (hu.trans hz.symm) hsame
                · rfl
                · rfl
                · exact absurd (hu.trans hz.symm) hsame
              · have hne : i ≠ ⟨start + k, by omega⟩ := fun h => h2 (congrArg Fin.val h)
                rw [Function.update_of_ne hne,
                  dite_eq_right (show ¬ (start ≤ i.val ∧ i.val < start + (k + 1)) by omega),
                  dite_eq_right h1]
          rw [heq]; exact (hB_flip ⟨k, by omega⟩ w0).mp hw0
    exact hstep d le_rfl
  -- Amplitudes at `a + d` (`hadamardSeq start d`).
  have hst_d : stateAt m gs ψ₀ (a + d) = stateAt m (hadamardSeq start d) ψa d := by
    rw [hst_slice d (by omega)]
    unfold escapeSubround
    rw [List.append_assoc, List.append_assoc, List.append_assoc,
      stateAt_append_left m (hadamardSeq start d) _ ψa (by rw [length_hadamardSeq])]
  have hamp_xu (u : Fin d → Bool) :
      (stateAt m gs ψ₀ (a + d)).ofLp (xu u) =
        (((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) * hadSign start d hsd_le (xu u)
          (fun j => x ⟨start + j.val, by omega⟩) * ψa.ofLp x := by
    rw [hst_d, stateAt_hadamardSeq_apply hsd_le ψa (xu u), mul_assoc]; congr 1
    let ux : Fin d → Bool := fun j => x ⟨start + j.val, by omega⟩
    rw [Finset.sum_eq_single ux]
    · have hp : patchBits start d hsd_le (xu u) ux = x := by
        funext i; dsimp only [xu, ux]; rw [patchBits_apply, patchBits_apply]
        by_cases hi : start ≤ i.val ∧ i.val < start + d
        · rw [dite_eq_left hi]; exact congrArg x (Fin.ext (by dsimp; omega))
        · simp [hi]
      rw [hp]
    · intro v _ hne
      set w := patchBits start d hsd_le (xu u) v
      have hw_ne_x : w ≠ x := fun h => hne (funext fun j => by
        have := congrFun h ⟨start + j.val, by omega⟩
        simpa [w, patchBits_apply, j.isLt, ux] using this)
      have hw_ne_y : w ≠ y := fun h => hxd_ne (by
        have := congrFun h ⟨start + d, hsd1_le⟩; simpa [w, xu, patchBits_apply] using this)
      have hwB : BitString.equivFin m w ∈ B := hpatch_B (xu u) v (hpatch_B x u hxB)
      rw [hsupp w hwB hw_ne_x hw_ne_y, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hamp_yu (u : Fin d → Bool) :
      (stateAt m gs ψ₀ (a + d)).ofLp (yu u) =
        (((Real.sqrt 2)⁻¹ ^ d : ℝ) : ℂ) * hadSign start d hsd_le (yu u)
          (fun j => y ⟨start + j.val, by omega⟩) * ψa.ofLp y := by
    rw [hst_d, stateAt_hadamardSeq_apply hsd_le ψa (yu u), mul_assoc]; congr 1
    let uy : Fin d → Bool := fun j => y ⟨start + j.val, by omega⟩
    rw [Finset.sum_eq_single uy]
    · have hp : patchBits start d hsd_le (yu u) uy = y := by
        funext i; dsimp only [yu, uy]; rw [patchBits_apply, patchBits_apply]
        by_cases hi : start ≤ i.val ∧ i.val < start + d
        · rw [dite_eq_left hi]; exact congrArg y (Fin.ext (by dsimp; omega))
        · simp [hi]
      rw [hp]
    · intro v _ hne
      set w := patchBits start d hsd_le (yu u) v
      have hw_ne_y : w ≠ y := fun h => hne (funext fun j => by
        have := congrFun h ⟨start + j.val, by omega⟩
        simpa [w, patchBits_apply, j.isLt, uy] using this)
      have hw_ne_x : w ≠ x := fun h => hxd_ne (by
        have := congrFun h ⟨start + d, hsd1_le⟩; simpa [w, yu, patchBits_apply] using this.symm)
      have hwB : BitString.equivFin m w ∈ B := hpatch_B (yu u) v (hpatch_B y u hyB)
      rw [hsupp w hwB hw_ne_x hw_ne_y, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hnorm_xu (u : Fin d → Bool) :
      ‖(stateAt m gs ψ₀ (a + d)).ofLp (xu u)‖ ^ 2 = (1 / 2 : ℝ) ^ d * ‖ψa.ofLp x‖ ^ 2 := by
    rw [hamp_xu u, norm_mul, norm_mul, mul_pow, mul_pow, norm_hadSign, one_pow, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), ← pow_mul, mul_comm d 2, pow_mul,
      inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hnorm_yu (u : Fin d → Bool) :
      ‖(stateAt m gs ψ₀ (a + d)).ofLp (yu u)‖ ^ 2 = (1 / 2 : ℝ) ^ d * ‖ψa.ofLp y‖ ^ 2 := by
    rw [hamp_yu u, norm_mul, norm_mul, mul_pow, mul_pow, norm_hadSign, one_pow, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), ← pow_mul, mul_comm d 2, pow_mul,
      inv_pow, Real.sq_sqrt (by norm_num), one_div]
  -- Segment 1 (`[a, a + d)`): `hvTrans a d x (xu u) = (1 / 2)^d` by `hvTrans_unique_input_eq`.
  have hseg1 (u : Fin d → Bool) :
      hvTrans T m gs ψ₀ a d (BitString.equivFin m x) (BitString.equivFin m (xu u)) =
        (1 / 2 : ℝ) ^ d := by
    let Bx : Set (Fin (2 ^ m)) :=
      B ∩ {i | (BitString.equivFin m).symm i ⟨start + d, hsd1_le⟩ = x ⟨start + d, hsd1_le⟩}
    have hBx_blk : IsMatrixBlock (hvTrans T m gs ψ₀ a d) Bx := by
      refine isMatrixBlock_hvTrans hI m gs hψ₀ (by omega) fun s hs => ?_
      rw [hgs_eq s (by omega)]
      have hgw : (escapeSubround start d kFin.val)[s]'(by
          rw [length_escapeSubround _ _ _ (by omega)]; omega) = .hadamard (start + s) := by
        unfold escapeSubround
        rw [List.getElem_append_left (by simp [length_hadamardSeq]; omega),
          List.getElem_append_left (by simp [length_hadamardSeq]; omega),
          List.getElem_append_left (by simp [length_hadamardSeq]; omega),
          List.getElem_append_left (by rw [length_hadamardSeq]; exact hs)]
        simp [hadamardSeq_eq]
      rw [hgw]
      refine isMatrixBlock_inter
        (isMatrixBlock_dqpGate_of_invariant (by rw [DQPGate.wellFormed_hadamard]; omega)
          (hB_flip ⟨s, by omega⟩))
        (isMatrixBlock_dqpGate_of_invariant
          (by rw [DQPGate.wellFormed_hadamard]; omega) fun z => ?_)
      have hne : (⟨start + d, hsd1_le⟩ : Fin m) ≠ ⟨start + s, by omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      simp only [Set.mem_ofPred_eq, Equiv.symm_apply_apply, DQPGate.targetWire_hadamard]
      rw [Function.update_of_ne hne]
    have hx_in : BitString.equivFin m x ∈ Bx := ⟨hxB, by simp⟩
    have hxu_in : BitString.equivFin m (xu u) ∈ Bx :=
      ⟨hpatch_B x u hxB, by simp [xu, patchBits_apply]⟩
    have huniq : ∀ i ∈ Bx, i ≠ BitString.equivFin m x →
        (stateAt m gs ψ₀ a).ofLp ((BitString.equivFin m).symm i) = 0 := by
      intro i ⟨hiB, hiBit⟩ hine
      rw [hψa]
      have hnex : (BitString.equivFin m).symm i ≠ x :=
        fun h => hine ((BitString.equivFin m).symm.injective (by simpa))
      have hney : (BitString.equivFin m).symm i ≠ y :=
        fun h => hxd_ne (by rw [← h]; exact hiBit.symm)
      exact hsupp _ (by simpa using hiB) hnex hney
    have heq := hvTrans_unique_input_eq hM m gs hψ₀ (by omega) hBx_blk hx_in
      (by rw [hψa]; simpa using hamp_pos) huniq hxu_in
    rw [heq, hψa]; simp only [Equiv.symm_apply_apply]
    rw [hnorm_xu u, mul_div_cancel_right₀ _ hamp_pos.ne']
  -- Segment 2 (`T^{kFin}`): diagonal, so `xu u → xu u` with prob `1`.
  have hseg2 (u : Fin d → Bool) :
      hvTrans T m gs ψ₀ (a + d) kFin.val (BitString.equivFin m (xu u))
        (BitString.equivFin m (xu u)) = 1 := by
    have hblk : IsMatrixBlock (hvTrans T m gs ψ₀ (a + d) kFin.val)
        {BitString.equivFin m (xu u)} := by
      refine isMatrixBlock_hvTrans hI m gs hψ₀ (by omega) fun s hs => ?_
      have hgs_s : gs[a + d + s]'(by omega) =
          (escapeSubround start d kFin.val)[d + s]'(by
            rw [length_escapeSubround _ _ _ (by omega)]; omega) := by
        convert hgs_eq (d + s) (by omega) using 2; omega
      rw [hgs_s]
      have hgw : (escapeSubround start d kFin.val)[d + s]'(by
          rw [length_escapeSubround _ _ _ (by omega)]; omega) = .phaseT (start + d) := by
        unfold escapeSubround
        rw [List.getElem_append_left (by simp [length_hadamardSeq]; omega),
          List.getElem_append_left (by simp [length_hadamardSeq]; omega),
          List.getElem_append_left (by simp [length_hadamardSeq]; omega),
          List.getElem_append_right (by rw [length_hadamardSeq]; omega)]
        simp [List.getElem_replicate]
      rw [hgw]; exact isMatrixBlock_phaseT hsd1_le _
    have hst := isRowStochastic_hvTrans T m gs hψ₀ (a + d) kFin.val
    have hsum := hst.2 (BitString.equivFin m (xu u))
    rw [Finset.sum_eq_single (BitString.equivFin m (xu u))] at hsum
    · exact hsum
    · intro j _ hne; exact hblk _ j (Or.inl ⟨rfl, hne⟩)
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Segment 3 (`H, H` at `a + d + kFin`): `≥ 1 / 100` from `xu u` to `yu u` for `relSign u = σ`.
  have hseg3 (u : Fin d → Bool) (huσ : relSign u = σ) :
      (1 / 100 : ℝ) ≤ hvTrans T m gs ψ₀ (a + d + kFin.val) 2
        (BitString.equivFin m (xu u)) (BitString.equivFin m (yu u)) :=
    hvTrans_escapeSubround_seg3 hM hI hsd_le hsd1_le hxd_ne hk0 hψ₀ ha_le kFin rfl hgs_eq
      hst_slice hst_d u (hxu_yu_flip u) (hamp_xu u) (hamp_yu u) (hnorm_xu u) (hnorm_yu u) huσ
  -- Segment 4 (`T^{8 - kFin}`): diagonal, so `yu u → yu u` with prob `1`.
  have hseg4 (u : Fin d → Bool) :
      hvTrans T m gs ψ₀ (a + d + kFin.val + 2) (8 - kFin.val) (BitString.equivFin m (yu u))
        (BitString.equivFin m (yu u)) = 1 := by
    have hblk : IsMatrixBlock (hvTrans T m gs ψ₀ (a + d + kFin.val + 2) (8 - kFin.val))
        {BitString.equivFin m (yu u)} := by
      refine isMatrixBlock_hvTrans hI m gs hψ₀ (by omega) fun s hs => ?_
      have hgs_s : gs[a + d + kFin.val + 2 + s]'(by omega) =
          (escapeSubround start d kFin.val)[d + kFin.val + 2 + s]'(by
            rw [length_escapeSubround _ _ _ (by omega)]; omega) := by
        convert hgs_eq (d + kFin.val + 2 + s) (by omega) using 2; omega
      rw [hgs_s]
      have hgw : (escapeSubround start d kFin.val)[d + kFin.val + 2 + s]'(by
          rw [length_escapeSubround _ _ _ (by omega)]; omega) = .phaseT (start + d) := by
        unfold escapeSubround
        rw [List.getElem_append_left (by simp [length_hadamardSeq]; omega),
          List.getElem_append_right (by simp [length_hadamardSeq]; omega)]
        simp [List.getElem_replicate]
      rw [hgw]; exact isMatrixBlock_phaseT hsd1_le _
    have hst := isRowStochastic_hvTrans T m gs hψ₀ (a + d + kFin.val + 2) (8 - kFin.val)
    have hsum := hst.2 (BitString.equivFin m (yu u))
    rw [Finset.sum_eq_single (BitString.equivFin m (yu u))] at hsum
    · exact hsum
    · intro j _ hne; exact hblk _ j (Or.inl ⟨rfl, hne⟩)
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Segment 5 (`(hadamardSeq start d).reverse`): `yu u → y` with prob `1`.
  have hseg5 (u : Fin d → Bool) :
      hvTrans T m gs ψ₀ (a + d + 10) d (BitString.equivFin m (yu u)) (BitString.equivFin m y) =
        1 := by
    let By : Set (Fin (2 ^ m)) :=
      B ∩ {i | (BitString.equivFin m).symm i ⟨start + d, hsd1_le⟩ = y ⟨start + d, hsd1_le⟩}
    have hBy_blk : IsMatrixBlock (hvTrans T m gs ψ₀ (a + d + 10) d) By := by
      refine isMatrixBlock_hvTrans hI m gs hψ₀ (by omega) fun s hs => ?_
      have hgs_s : gs[a + d + 10 + s]'(by omega) =
          (escapeSubround start d kFin.val)[d + 10 + s]'(by
            rw [length_escapeSubround _ _ _ (by omega)]; omega) := by
        convert hgs_eq (d + 10 + s) (by omega) using 2; omega
      rw [hgs_s]
      have hgw : (escapeSubround start d kFin.val)[d + 10 + s]'(by
          rw [length_escapeSubround _ _ _ (by omega)]; omega) =
            .hadamard (start + (d - 1 - s)) := by
        unfold escapeSubround
        rw [List.getElem_append_right (by simp [length_hadamardSeq]; omega),
          List.getElem_reverse]
        simp only [hadamardSeq_eq, List.length_append, List.length_map, List.length_range,
          List.length_replicate, List.length_cons, List.length_nil, List.getElem_map,
          List.getElem_range]
        congr 1; omega
      rw [hgw]
      refine isMatrixBlock_inter
        (isMatrixBlock_dqpGate_of_invariant (by rw [DQPGate.wellFormed_hadamard]; omega)
          (hB_flip ⟨d - 1 - s, by omega⟩))
        (isMatrixBlock_dqpGate_of_invariant
          (by rw [DQPGate.wellFormed_hadamard]; omega) fun z => ?_)
      have hne : (⟨start + d, hsd1_le⟩ : Fin m) ≠ ⟨start + (d - 1 - s), by omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      simp only [Set.mem_ofPred_eq, Equiv.symm_apply_apply, DQPGate.targetWire_hadamard]
      rw [Function.update_of_ne hne]
    have hst_d10 : stateAt m gs ψ₀ (a + d + 10) = stateAt m gs ψ₀ (a + d) := by
      rw [show a + d + 10 = a + (d + 10) by omega, hst_slice (d + 10) (by omega), hst_d]
      unfold escapeSubround
      rw [stateAt_append_left m _ _ ψa (by simp [length_hadamardSeq]; omega)]
      have hlen_pre : (hadamardSeq start d ++ List.replicate kFin.val (DQPGate.phaseT (start +
        d)) ++
          [DQPGate.hadamard (start + d), DQPGate.hadamard (start + d)]).length =
          d + kFin.val + 2 := by
        simp [length_hadamardSeq]; omega
      rw [show d + 10 = (hadamardSeq start d ++
            List.replicate kFin.val (DQPGate.phaseT (start + d)) ++
            [DQPGate.hadamard (start + d), DQPGate.hadamard (start + d)]).length + (8 - kFin.val) by
          rw [hlen_pre]; omega, stateAt_append_right, hlen_pre]
      rw [show d + kFin.val + 2 = (hadamardSeq start d ++
            List.replicate kFin.val (DQPGate.phaseT (start + d))).length + 2 by
          simp [length_hadamardSeq], stateAt_append_right]
      simp only [stateAt_succ, stateAt_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
        hadamard_eval_involutive hsd1_le]
      rw [show (hadamardSeq start d ++ List.replicate kFin.val (DQPGate.phaseT (start +
        d))).length =
          (hadamardSeq start d).length + kFin.val by simp [length_hadamardSeq],
        stateAt_append_right, length_hadamardSeq]
      have hcomb : stateAt m (List.replicate (8 - kFin.val) (DQPGate.phaseT (start + d)))
          (stateAt m (List.replicate kFin.val (DQPGate.phaseT (start + d)))
            (stateAt m (hadamardSeq start d) ψa d) kFin.val) (8 - kFin.val) =
          stateAt m (List.replicate kFin.val (DQPGate.phaseT (start + d)) ++
            List.replicate (8 - kFin.val) (DQPGate.phaseT (start + d)))
            (stateAt m (hadamardSeq start d) ψa d) (kFin.val + (8 - kFin.val)) := by
        rw [show kFin.val + (8 - kFin.val) =
            (List.replicate kFin.val (DQPGate.phaseT (start + d))).length + (8 - kFin.val) by simp,
          stateAt_append_right, List.length_replicate]
      rw [hcomb, ← List.replicate_add, show kFin.val + (8 - kFin.val) = 8 by omega,
        phaseT_eval_eight hsd1_le]
    have hyu_pos : 0 < ‖(stateAt m gs ψ₀ (a + d + 10)).ofLp (yu u)‖ ^ 2 := by
      have hy_pos : 0 < ‖ψa.ofLp y‖ ^ 2 := lt_of_lt_of_le hamp_pos hamp_le
      rw [hst_d10, hnorm_yu u]; positivity
    refine hvTrans_unique_output_eq hM m gs hψ₀ (by omega) hBy_blk ⟨hyB, by simp⟩ ?_
      ⟨hpatch_B y u hyB, by simp [yu, patchBits_apply]⟩ (by simpa using hyu_pos)
    intro j ⟨hjB, hjBit⟩ hjne
    rw [show a + d + 10 + d = a + (2 * d + 10) by omega, hst_slice (2 * d + 10) le_rfl,
      stateAt_escapeSubround_self hsd1_le (by omega)]
    have hney : (BitString.equivFin m).symm j ≠ y :=
      fun h => hjne ((BitString.equivFin m).symm.injective (by simpa))
    have hnex : (BitString.equivFin m).symm j ≠ x := fun h => hxd_ne (by rw [← h]; exact hjBit)
    exact hsupp _ (by simpa using hjB) hnex hney
  -- Combine all 5 segments by summing lower bounds over `{u | relSign u = σ}`.
  have hxu_inj : Function.Injective xu := fun u₁ u₂ h => funext fun r => by
    have hr := congrFun h ⟨start + r.val, by omega⟩
    simpa [xu, patchBits_apply, r.isLt] using hr
  have hchain (u : Fin d → Bool) (huσ : relSign u = σ) :
      (1 / 100 : ℝ) ≤ hvTrans T m gs ψ₀ (a + d) (d + 10)
        (BitString.equivFin m (xu u)) (BitString.equivFin m y) := by
    have hst2 := isRowStochastic_hvTrans T m gs hψ₀ (a + d) kFin.val
    have hst3 := isRowStochastic_hvTrans T m gs hψ₀ (a + d + kFin.val) 2
    have hst4 := isRowStochastic_hvTrans T m gs hψ₀ (a + d + kFin.val + 2) (8 - kFin.val)
    have hst5 := isRowStochastic_hvTrans T m gs hψ₀ (a + d + 10) d
    have hst45 := isRowStochastic_hvTrans T m gs hψ₀ (a + d + kFin.val + 2) ((8 - kFin.val) + d)
    have hst345 := isRowStochastic_hvTrans T m gs hψ₀ (a + d + kFin.val) (2 + ((8 - kFin.val) + d))
    rw [show d + 10 = kFin.val + (2 + ((8 - kFin.val) + d)) by omega,
      hvTrans_add, Matrix.mul_apply]
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => mul_nonneg (hst2.1 _ j) (hst345.1 j _))
      (Finset.mem_univ (BitString.equivFin m (xu u))))
    rw [hseg2 u, one_mul, hvTrans_add, Matrix.mul_apply]
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => mul_nonneg (hst3.1 _ j) (hst45.1 j _))
      (Finset.mem_univ (BitString.equivFin m (yu u))))
    rw [hvTrans_add, Matrix.mul_apply]
    have h45_ge : (1 : ℝ) ≤ ∑ j : Fin (2 ^ m),
        hvTrans T m gs ψ₀ (a + d + kFin.val + 2) (8 - kFin.val) (BitString.equivFin m (yu u)) j *
          hvTrans T m gs ψ₀ (a + d + kFin.val + 2 +
            (8 - kFin.val)) d j (BitString.equivFin m y) := by
      refine le_trans ?_ (Finset.single_le_sum
        (fun j _ => mul_nonneg (hst4.1 _ j)
          ((isRowStochastic_hvTrans T m gs hψ₀ _ _).1 j _))
        (Finset.mem_univ (BitString.equivFin m (yu u))))
      rw [show a + d + kFin.val + 2 + (8 - kFin.val) = a + d + 10 by omega,
        hseg4 u, hseg5 u, mul_one]
    calc (1 / 100 : ℝ) = (1 / 100 : ℝ) * 1 := (mul_one _).symm
      _ ≤ hvTrans T m gs ψ₀ (a + d + kFin.val) 2 (BitString.equivFin m (xu u))
            (BitString.equivFin m (yu u)) * _ :=
          mul_le_mul (hseg3 u huσ) h45_ge (by norm_num) (hst3.1 _ _)
  rw [show 2 * d + 10 = d + (d + 10) by omega, hvTrans_add, Matrix.mul_apply]
  have hst1 := isRowStochastic_hvTrans T m gs hψ₀ a d
  have hstR := isRowStochastic_hvTrans T m gs hψ₀ (a + d) (d + 10)
  set GoodU := Finset.univ.filter fun u : Fin d → Bool => relSign u = σ
  calc (1 / 200 : ℝ) = (1 / 2 : ℝ) * (1 / 100 : ℝ) := by norm_num
    _ ≤ ((GoodU.card : ℝ) / (2 : ℝ) ^ d) * (1 / 100 : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
        rw [div_le_div_iff₀ (by norm_num) (by positivity), one_mul]
        have hcr : ((2 ^ d : ℕ) : ℝ) ≤ (2 * GoodU.card : ℕ) := by exact_mod_cast hσ_card
        push_cast at hcr; linarith
    _ = ∑ _u ∈ GoodU, (1 / 2 : ℝ) ^ d * (1 / 100 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, _root_.one_div_pow]; ring
    _ ≤ ∑ u ∈ GoodU,
          hvTrans T m gs ψ₀ a d (BitString.equivFin m x) (BitString.equivFin m (xu u)) *
            hvTrans T m gs ψ₀ (a + d) (d + 10) (BitString.equivFin m (xu u))
              (BitString.equivFin m y) := by
        refine Finset.sum_le_sum fun u hu => ?_
        rw [hseg1 u]
        exact mul_le_mul_of_nonneg_left (hchain u (Finset.mem_filter.mp hu).2) (by positivity)
    _ = ∑ k ∈ GoodU.image (fun u => BitString.equivFin m (xu u)),
          hvTrans T m gs ψ₀ a d (BitString.equivFin m x) k *
            hvTrans T m gs ψ₀ (a + d) (d + 10) k (BitString.equivFin m y) :=
        (Finset.sum_image (f := fun k =>
          hvTrans T m gs ψ₀ a d (BitString.equivFin m x) k *
            hvTrans T m gs ψ₀ (a + d) (d + 10) k (BitString.equivFin m y))
          (fun u₁ _ u₂ _ h => hxu_inj ((BitString.equivFin m).injective h))).symm
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun k => mul_nonneg (hst1.1 _ k) (hstR.1 k _)

end Papers.arxiv_2403_02543
