module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine H. Cossaboom, "Hook length biases
   for self-conjugate partitions and partitions with distinct odd parts", arXiv:2406.18480,
   https://arxiv.org/abs/2406.18480, DOI: https://doi.org/10.1016/j.jnt.2025.02.002. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18480.GeneratingAsymptotics
public import Papers.arxiv_2406_18480.MinorArcBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Companion Disproofs for Right Half-Plane, Near-Rationality, and Minor-Arc Errata

This module provides compiling Lean 4 counterexamples on the paper's canonical objects for the
compiled-source discrepancies in Sections 3 and 4.3 of `main.tex`
(recorded in `README.md#formalization-notes`).

## Main declarations

- **Section 3 (`\label{Btasymptotics}`, Proposition L540–542)**:
  `rhpPoleSeq`, `rhpPoleSeq_re_pos`, `rhpPoleSeq_outside_stolz_one`,
  `tendsto_rhpPoleSeq_zero`, `tendsto_norm_rhpPoleSeq_mul_Fabc_atTop`,
  `tendsto_norm_rhpPoleSeq_mul_oddDistinctHookRatio_atTop`,
  `fabc_rhp_isEquivalent_counterexample`, `btAsymptotics_rhp_isEquivalent_counterexample`.
- **Section 4.3**:
  `nearlyrational_denom_counterexample`, `lh3_reversed_norm_ineq_counterexample`,
  `lh3_minor_arc_isBigO_counterexample`.

## Source correspondence

Source file: `main.tex`:
- Section 3: L507–509, L540–542.
- Section 4.3: L637, L682–698, L717.

## Formalization Notes

See `README.md#formalization-notes` for the complete list of compiled-source discrepancies and
their corresponding repaired statements across the formalization.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators Finset

namespace Papers.arxiv_2406_18480

/-! ### Sections 3 & 4(b): Right Half-Plane Blowup of `F_{a,b,c}(e^{-z})` and `L_t(e^{-z})` -/

section PoleBlowupErrata

/-- Sequence `z_n = 2^{-(2n+1)^3}/(2n+1) + i π/(2n+1)` in the right half-plane outside every
Stolz sector `R_Δ`, approaching `0` as `n → ∞` while resonating with the poles of `F_{2, 3, 1}`
and `L_2`. -/
noncomputable def rhpPoleSeq (n : ℕ) : ℂ :=
  (((1 / 2 : ℝ) ^ ((2 * n + 1) ^ 3) / ((2 * n + 1 : ℕ) : ℝ) : ℝ) : ℂ) +
    (((Real.pi / ((2 * n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) * Complex.I

private lemma rhpPoleSeq_re (n : ℕ) :
    (rhpPoleSeq n).re = (1 / 2 : ℝ) ^ ((2 * n + 1) ^ 3) / ((2 * n + 1 : ℕ) : ℝ) := by
  dsimp only [rhpPoleSeq]
  rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]; ring

private lemma rhpPoleSeq_im (n : ℕ) :
    (rhpPoleSeq n).im = Real.pi / ((2 * n + 1 : ℕ) : ℝ) := by
  dsimp only [rhpPoleSeq]
  rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]; ring

/-- Every point `rhpPoleSeq n` lies in the open right half-plane `0 < z.re`. -/
theorem rhpPoleSeq_re_pos (n : ℕ) : 0 < (rhpPoleSeq n).re := by
  rw [rhpPoleSeq_re]; positivity

/-- Every point `rhpPoleSeq n` lies outside the Stolz sector `R_1` (`1 * z.re < |z.im|`). -/
theorem rhpPoleSeq_outside_stolz_one (n : ℕ) :
    ¬ (|(rhpPoleSeq n).im| ≤ 1 * (rhpPoleSeq n).re) := by
  rw [rhpPoleSeq_re, rhpPoleSeq_im, abs_of_pos (by positivity), one_mul]
  exact not_le_of_gt (div_lt_div_of_pos_right
    (lt_of_le_of_lt (pow_le_one₀ (by norm_num) (by norm_num))
      (lt_trans (by norm_num) Real.pi_gt_three)) (by positivity))

private lemma norm_rhpPoleSeq_le (n : ℕ) : ‖rhpPoleSeq n‖ ≤ 5 / ((2 * n + 1 : ℕ) : ℝ) := by
  have hm : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
  calc ‖rhpPoleSeq n‖
      ≤ ‖(((1 / 2 : ℝ) ^ ((2 * n + 1) ^ 3) / ((2 * n + 1 : ℕ) : ℝ) : ℝ) : ℂ)‖ +
          ‖(((Real.pi / ((2 * n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) * Complex.I‖ := norm_add_le _ _
    _ ≤ 1 / ((2 * n + 1 : ℕ) : ℝ) + 4 / ((2 * n + 1 : ℕ) : ℝ) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_I,
          mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact add_le_add
          (div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) hm.le)
          (div_le_div_of_nonneg_right Real.pi_lt_four.le hm.le)
    _ = 5 / ((2 * n + 1 : ℕ) : ℝ) := by ring

private lemma norm_rhpPoleSeq_ge (n : ℕ) : 3 / ((2 * n + 1 : ℕ) : ℝ) ≤ ‖rhpPoleSeq n‖ := by
  refine (div_le_div_of_nonneg_right Real.pi_gt_three.le (by positivity)).trans ?_
  rw [← rhpPoleSeq_im]; exact (le_abs_self _).trans (Complex.abs_im_le_norm _)

/-- The sequence `rhpPoleSeq n` converges to `0` as `n → ∞`. -/
theorem tendsto_rhpPoleSeq_zero : Filter.Tendsto rhpPoleSeq Filter.atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Filter.Tendsto (fun n : ℕ ↦ 5 / ((2 * n + 1 : ℕ) : ℝ)) Filter.atTop (𝓝 0) := by
    have hnat : Filter.Tendsto (fun n : ℕ ↦ ((2 * n + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_atTop_mono (fun n ↦ (by omega : n ≤ 2 * n + 1)) tendsto_id)
    simpa using tendsto_const_nhds.div_atTop hnat
  exact squeeze_zero (fun _ ↦ norm_nonneg _) norm_rhpPoleSeq_le hlim

private lemma one_third_le_norm_exp_neg_rhpPoleSeq_cube {n : ℕ} (hn : 1 ≤ n) :
    (1 / 3 : ℝ) ≤ ‖Complex.exp (-rhpPoleSeq n)‖ ^ 3 := by
  rw [Complex.norm_exp, Complex.neg_re, ← Real.exp_nat_mul]
  have hre_le : 3 * (rhpPoleSeq n).re ≤ 1 := by
    rw [rhpPoleSeq_re, mul_div_assoc', div_le_iff₀ (by positivity)]
    have hpow : (1 / 2 : ℝ) ^ ((2 * n + 1) ^ 3) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hM : (3 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ 2 * n + 1)
    linarith
  have he1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) Real.exp_one_lt_three.le
  exact he1.trans (Real.exp_le_exp.mpr (by push_cast; linarith))

private lemma sum_range_two_pow_inv_ge (L : ℕ) :
    1 + (L : ℝ) / 2 ≤ ∑ k ∈ Finset.range (2 ^ L), (1 / ((k + 1 : ℕ) : ℝ)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ', two_mul, Finset.sum_range_add]
    have hpart : (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.range (2 ^ L), (1 / ((2 ^ L + k + 1 : ℕ) : ℝ)) := by
      calc (1 / 2 : ℝ) = ∑ _k ∈ Finset.range (2 ^ L), (1 / ((2 ^ (L + 1) : ℕ) : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ']
            have h2L : ((2 ^ L : ℕ) : ℝ) ≠ 0 := by positivity
            push_cast; field_simp [h2L]
        _ ≤ ∑ k ∈ Finset.range (2 ^ L), (1 / ((2 ^ L + k + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun k hk ↦ div_le_div_of_nonneg_left zero_le_one (by positivity)
              (by exact_mod_cast
                (by have := Finset.mem_range.mp hk; omega : 2 ^ L + k + 1 ≤ 2 ^ (L + 1)))
    push_cast at ih hpart ⊢; linarith

private lemma tsum_split_mod_complex (M : ℕ) (hM : 1 ≤ M) {f : ℕ → ℂ} (hf : Summable f) :
    ∑' j : ℕ, f j = ∑ r ∈ Finset.range M, ∑' k : ℕ, f (k * M + r) := by
  have hpart : ∀ K : ℕ,
      ∑ j ∈ Finset.range (K * M), f j =
        ∑ k ∈ Finset.range K, ∑ r ∈ Finset.range M, f (k * M + r) := by
    intro K; induction K with
    | zero => simp
    | succ K ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
  have hfr : ∀ r ∈ Finset.range M, Summable fun k : ℕ ↦ f (k * M + r) := fun r _ ↦
    hf.comp_injective fun _ _ h ↦ Nat.mul_right_cancel (by omega : 0 < M) (Nat.add_right_cancel h)
  have ht1 : Filter.Tendsto (fun K : ℕ ↦ ∑ j ∈ Finset.range (K * M), f j)
      Filter.atTop (𝓝 (∑' j : ℕ, f j)) :=
    hf.hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_atTop_mono (fun K ↦ Nat.le_mul_of_pos_right K hM) tendsto_id)
  have ht2 := (hasSum_sum fun r hr ↦ (hfr r hr).hasSum).tendsto_sum_nat
  simp_rw [← hpart] at ht2
  exact tendsto_nhds_unique ht1 ht2

private lemma tsum_split_mod_real (M : ℕ) (hM : 1 ≤ M) {f : ℕ → ℝ} (hf : Summable f) :
    ∑' j : ℕ, f j = ∑ r ∈ Finset.range M, ∑' k : ℕ, f (k * M + r) := by
  have hpart : ∀ K : ℕ,
      ∑ j ∈ Finset.range (K * M), f j =
        ∑ k ∈ Finset.range K, ∑ r ∈ Finset.range M, f (k * M + r) := by
    intro K; induction K with
    | zero => simp
    | succ K ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
  have hfr : ∀ r ∈ Finset.range M, Summable fun k : ℕ ↦ f (k * M + r) := fun r _ ↦
    hf.comp_injective fun _ _ h ↦ Nat.mul_right_cancel (by omega : 0 < M) (Nat.add_right_cancel h)
  have ht1 : Filter.Tendsto (fun K : ℕ ↦ ∑ j ∈ Finset.range (K * M), f j)
      Filter.atTop (𝓝 (∑' j : ℕ, f j)) :=
    hf.hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_atTop_mono (fun K ↦ Nat.le_mul_of_pos_right K hM) tendsto_id)
  have ht2 := (hasSum_sum fun r hr ↦ (hfr r hr).hasSum).tendsto_sum_nat
  simp_rw [← hpart] at ht2
  exact tendsto_nhds_unique ht1 ht2

private lemma norm_one_add_mul_exp_I_ge_abs_sin (ρ φ : ℝ) :
    |Real.sin φ| ≤ ‖1 + (ρ : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I)‖ := by
  have hsq : Real.sin φ ^ 2 ≤ ‖1 + (ρ : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (1 + (ρ : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I)).re = 1 + ρ * Real.cos φ := by
      rw [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero,
        show -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have him : (1 + (ρ : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I)).im = -(ρ * Real.sin φ) := by
      rw [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero,
        show -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring
    rw [hre, him]
    have htrig := Real.cos_sq_add_sin_sq φ
    nlinarith [sq_nonneg (ρ + Real.cos φ)]
  exact le_of_sq_le_sq (by simpa [sq_abs] using hsq) (norm_nonneg _)

private lemma sin_pi_div_odd_ge {n s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2 * n) :
    2 / ((2 * n + 1 : ℕ) : ℝ) ≤ Real.sin ((s : ℝ) * Real.pi / ((2 * n + 1 : ℕ) : ℝ)) := by
  have hm : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have haux : ∀ u : ℕ, 1 ≤ u → u ≤ n →
      2 / ((2 * n + 1 : ℕ) : ℝ) ≤ Real.sin ((u : ℝ) * Real.pi / ((2 * n + 1 : ℕ) : ℝ)) := by
    intro u hu1 hu2
    let φ : ℝ := (u : ℝ) * Real.pi / ((2 * n + 1 : ℕ) : ℝ)
    have hhalf : φ ≤ Real.pi / 2 := by
      dsimp only [φ]; rw [div_le_div_iff₀ hm two_pos]
      have huR : 2 * (u : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : 2 * u ≤ 2 * n)
      push_cast; nlinarith
    have h2 : 2 / ((2 * n + 1 : ℕ) : ℝ) ≤ 2 / Real.pi * φ := by
      dsimp only [φ]
      rw [show 2 / Real.pi * ((u : ℝ) * Real.pi / ((2 * n + 1 : ℕ) : ℝ)) =
          2 * (u : ℝ) / ((2 * n + 1 : ℕ) : ℝ) by field_simp [hpi.ne', hm.ne']]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 2 ≤ 2 * u)) hm.le
    exact h2.trans (Real.mul_le_sin (by positivity) hhalf)
  by_cases hle : s ≤ n
  · exact haux s hs1 hle
  · have hsin_eq : Real.sin ((s : ℝ) * Real.pi / ((2 * n + 1 : ℕ) : ℝ)) =
        Real.sin (((2 * n + 1 - s : ℕ) : ℝ) * Real.pi / ((2 * n + 1 : ℕ) : ℝ)) := by
      rw [← Real.sin_pi_sub]; congr 1
      rw [Nat.cast_sub (by omega), sub_mul, sub_div, mul_div_cancel_left₀ _ hm.ne']
    rw [hsin_eq]; exact haux (2 * n + 1 - s) (by omega) (by omega)

private lemma complex_exp_neg_nat_mul_pi_mul_I (m : ℕ) :
    Complex.exp (-(m : ℂ) * (Real.pi : ℂ) * Complex.I) = if Even m then 1 else -1 := by
  rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
  · rw [ite_eq_left ⟨t, ht⟩, show -(m : ℂ) * (Real.pi : ℂ) * Complex.I =
        ((-(t : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by rw [ht]; push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ⟨t, ht⟩),
      show -(m : ℂ) * (Real.pi : ℂ) * Complex.I =
        (Real.pi : ℂ) * Complex.I + ((-(t + 1 : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by
        rw [ht]; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_pi_mul_I]

private lemma norm_Fabc_res_opaque_ge (n M L : ℕ) (hn : 1 ≤ n) (hM : M = 2 * n + 1)
    (x y : ℝ) (hy_pos : 0 < y) (hx : x = y / (M : ℝ))
    (h2L : (2 : ℝ) ^ L * y = 1) (z : ℂ)
    (hz : z = (x : ℂ) + (((Real.pi / (M : ℝ) : ℝ) : ℂ)) * Complex.I) :
    (L : ℝ) / (108 * y) ≤
      ‖∑' k : ℕ, Complex.exp (-z) ^ (2 * (k * M + (n - 1))) /
        (1 + Complex.exp (-z) ^ (2 * (k * M + (n - 1)) + 3))‖ := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_pos : 0 < x := by rw [hx]; positivity
  have hM0 : ((M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hres_term : ∀ k : ℕ,
      Complex.exp (-z) ^ (2 * (k * M + (n - 1))) /
        (1 + Complex.exp (-z) ^ (2 * (k * M + (n - 1)) + 3)) =
        Complex.exp ((-Real.pi + 3 * Real.pi / (M : ℝ) : ℝ) * Complex.I) *
          ((Real.exp (-((2 * (k * M + (n - 1)) : ℕ) : ℝ) * x) /
            (1 - Real.exp (-((2 * k + 1 : ℕ) : ℝ) * y)) : ℝ) : ℂ) := by
    intro k
    have hidx : 2 * (k * M + (n - 1)) + 3 = (2 * k + 1) * M := by
      zify [hn]; rw [hM]; push_cast; ring
    have hidx2 : 2 * (k * M + (n - 1)) = (2 * k + 1) * M - 3 := by omega
    have hden_pow : Complex.exp (-z) ^ ((2 * k + 1) * M) =
        -(Real.exp (-((2 * k + 1 : ℕ) : ℝ) * y) : ℂ) := by
      rw [← Complex.exp_nat_mul, hz]
      have hx_rel : (M : ℂ) * (x : ℂ) = (y : ℂ) := by rw [hx]; push_cast; field_simp [hM0]
      have harg : (((2 * k + 1) * M : ℕ) : ℂ) *
          -((x : ℂ) + (((Real.pi / (M : ℝ) : ℝ) : ℂ)) * Complex.I) =
          ((-((2 * k + 1 : ℕ) : ℝ) * y : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I +
            ((-(k + 1 : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        have h1 : (((2 * k + 1) * M : ℕ) : ℂ) * (x : ℂ) = ((2 * k + 1 : ℕ) : ℂ) * (y : ℂ) := by
          rw [Nat.cast_mul, mul_assoc, hx_rel]
        have h2 : (((2 * k + 1) * M : ℕ) : ℂ) * ((((Real.pi / (M : ℝ) : ℝ) : ℂ)) * Complex.I) =
            ((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I := by
          rw [Nat.cast_mul]; push_cast; field_simp [hM0]
        push_cast at h1 h2 ⊢; linear_combination -h1 - h2
      rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        Complex.exp_pi_mul_I, Complex.ofReal_exp]; ring
    have hnum_pow : Complex.exp (-z) ^ (2 * (k * M + (n - 1))) =
        Complex.exp ((-Real.pi + 3 * Real.pi / (M : ℝ) : ℝ) * Complex.I) *
          (Real.exp (-((2 * (k * M + (n - 1)) : ℕ) : ℝ) * x) : ℂ) := by
      rw [← Complex.exp_nat_mul, hz]
      have harg : ((2 * (k * M + (n - 1)) : ℕ) : ℂ) *
          -((x : ℂ) + (((Real.pi / (M : ℝ) : ℝ) : ℂ)) * Complex.I) =
          ((-((2 * (k * M + (n - 1)) : ℕ) : ℝ) * x : ℝ) : ℂ) +
            ((-Real.pi + 3 * Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I +
            ((-(k : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        have h2m : ((2 * (k * M + (n - 1)) : ℕ) : ℂ) = ((2 * k + 1 : ℕ) : ℂ) * (M : ℂ) - 3 := by
          rw [hidx2, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
        have h2 : ((2 * (k * M + (n - 1)) : ℕ) : ℂ) *
              ((((Real.pi / (M : ℝ) : ℝ) : ℂ)) * Complex.I) =
            ((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I -
              3 * (((Real.pi / (M : ℝ) : ℝ) : ℂ)) * Complex.I := by
          rw [h2m]; push_cast; field_simp [hM0]
        push_cast at h2 ⊢; linear_combination -h2
      rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        Complex.ofReal_exp]; ring
    rw [hidx, hnum_pow, hden_pow]; push_cast; ring
  have hterm_nn : ∀ k : ℕ, 0 ≤ Real.exp (-((2 * (k * M + (n - 1)) : ℕ) : ℝ) * x) /
      (1 - Real.exp (-((2 * k + 1 : ℕ) : ℝ) * y)) := fun _ ↦
    div_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (Left.neg_nonpos_iff.mpr (Nat.cast_nonneg _)) hy_pos.le)))
  have hreal_sum : Summable fun k : ℕ ↦
      Real.exp (-((2 * (k * M + (n - 1)) : ℕ) : ℝ) * x) /
        (1 - Real.exp (-((2 * k + 1 : ℕ) : ℝ) * y)) := by
    have h0 : 0 < 1 - Real.exp (-y) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy_pos))
    refine Summable.of_nonneg_of_le hterm_nn (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr
          (neg_lt_zero.mpr (mul_pos (mul_pos two_pos hM_pos) hx_pos)))).mul_right
        (1 - Real.exp (-y))⁻¹)
    rw [div_eq_mul_inv]
    refine mul_le_mul (by
        rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
        have hle : (k : ℝ) * (2 * (M : ℝ)) ≤ ((2 * (k * M + (n - 1)) : ℕ) : ℝ) := by
          exact_mod_cast (by linarith [show k * (2 * M) = 2 * (k * M) by ring] :
            k * (2 * M) ≤ 2 * (k * M + (n - 1)))
        have hxM : (M : ℝ) * x = y := by rw [hx]; exact mul_div_cancel₀ y hM_pos.ne'
        have hk_le : (k : ℝ) * (2 * (M : ℝ)) * x ≤ ((2 * (k * M + (n - 1)) : ℕ) : ℝ) * x :=
          mul_le_mul_of_nonneg_right hle hx_pos.le
        have hky : (k : ℝ) * (2 * (M : ℝ)) * x = (k : ℝ) * (2 * y) := by
          calc (k : ℝ) * (2 * (M : ℝ)) * x = 2 * (k : ℝ) * ((M : ℝ) * x) := by ring
            _ = (k : ℝ) * (2 * y) := by rw [hxM]; ring
        linarith [mul_nonneg (Nat.cast_nonneg k) hy_pos.le])
      (inv_anti₀ h0 (sub_le_sub_left (Real.exp_le_exp.mpr (by
        have hle : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
        nlinarith)) 1))
      (inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (Left.neg_nonpos_iff.mpr (Nat.cast_nonneg _)) hy_pos.le))))
      (pow_nonneg (Real.exp_pos _).le k)
  rw [show ‖∑' k : ℕ, Complex.exp (-z) ^ (2 * (k * M + (n - 1))) /
      (1 + Complex.exp (-z) ^ (2 * (k * M + (n - 1)) + 3))‖ =
      ∑' k : ℕ, Real.exp (-((2 * (k * M + (n - 1)) : ℕ) : ℝ) * x) /
        (1 - Real.exp (-((2 * k + 1 : ℕ) : ℝ) * y)) by
    simp_rw [hres_term]; rw [tsum_mul_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      ← Complex.ofReal_tsum, Complex.norm_real,
      Real.norm_of_nonneg (tsum_nonneg hterm_nn)]]
  have he3 : (1 / 27 : ℝ) ≤ Real.exp (-3) := by
    have : Real.exp 3 < 27 := by
      calc Real.exp 3 = Real.exp ((3 : ℕ) * 1) := by norm_num
        _ = Real.exp 1 ^ 3 := Real.exp_nat_mul 1 3
        _ < 3 ^ 3 := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide)
        _ = 27 := by norm_num
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 3) this.le
  have hterm_ge : ∀ k ∈ Finset.range (2 ^ L),
      (1 / (54 * y)) * (1 / ((k + 1 : ℕ) : ℝ)) ≤
        Real.exp (-((2 * (k * M + (n - 1)) : ℕ) : ℝ) * x) /
          (1 - Real.exp (-((2 * k + 1 : ℕ) : ℝ) * y)) := by
    intro k hk
    have hky : ((k + 1 : ℕ) : ℝ) * y ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hk)) hy_pos.le).trans_eq
        h2L
    have hmx : ((2 * (k * M + (n - 1)) : ℕ) : ℝ) * x ≤ 3 := by
      have hle1 : ((2 * (k * M + (n - 1)) : ℕ) : ℝ) ≤ 3 * ((k + 1 : ℕ) : ℝ) * (M : ℝ) := by
        have hnat : 2 * (k * M + (n - 1)) ≤ 3 * (k + 1) * M := by
          calc 2 * (k * M + (n - 1)) = 2 * (k * M) + 2 * (n - 1) := by ring
            _ ≤ 2 * (k * M) + 3 * M := Nat.add_le_add_left (by omega) _
            _ ≤ (3 * k + 3) * M := by
                rw [show 2 * (k * M) = (2 * k) * M by ring, ← add_mul]
                exact Nat.mul_le_mul_right M (by omega)
            _ = 3 * (k + 1) * M := by ring
        exact_mod_cast hnat
      calc ((2 * (k * M + (n - 1)) : ℕ) : ℝ) * x
          ≤ (3 * ((k + 1 : ℕ) : ℝ) * (M : ℝ)) * (y / (M : ℝ)) :=
            hx ▸ mul_le_mul_of_nonneg_right hle1 hx_pos.le
        _ = 3 * (((k + 1 : ℕ) : ℝ) * y) := by field_simp [hM_pos.ne']
        _ ≤ 3 := by linarith
    have hden_le : 1 - Real.exp (-((2 * k + 1 : ℕ) : ℝ) * y) ≤ 2 * ((k + 1 : ℕ) : ℝ) * y := by
      have h1 : 1 - Real.exp (-((2 * k + 1 : ℕ) : ℝ) * y) ≤ ((2 * k + 1 : ℕ) : ℝ) * y := by
        linarith [Real.add_one_le_exp (-((2 * k + 1 : ℕ) : ℝ) * y)]
      have h2 : ((2 * k + 1 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * (k + 1))
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hy_pos.le)
    calc (1 / (54 * y)) * (1 / ((k + 1 : ℕ) : ℝ)) =
          (1 / 27 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) * y) := by ring
      _ ≤ Real.exp (-((2 * (k * M + (n - 1)) : ℕ) : ℝ) * x) /
            (1 - Real.exp (-((2 * k + 1 : ℕ) : ℝ) * y)) :=
          div_le_div₀ (Real.exp_pos _).le (he3.trans (Real.exp_le_exp.mpr (by linarith)))
            (sub_pos.mpr (Real.exp_lt_one_iff.mpr
              (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Nat.cast_pos.mpr (by omega))) hy_pos)))
            hden_le
  have h1 : (L : ℝ) / (108 * y) ≤ (1 / (54 * y)) * (1 + (L : ℝ) / 2) := by
    have heq : (1 / (54 * y)) * (1 + (L : ℝ) / 2) = 1 / (54 * y) + (L : ℝ) / (108 * y) := by ring
    linarith [show (0 : ℝ) < 1 / (54 * y) by positivity]
  have h2 : (1 / (54 * y)) * (1 + (L : ℝ) / 2) ≤
      ∑ k ∈ Finset.range (2 ^ L), (1 / (54 * y)) * (1 / ((k + 1 : ℕ) : ℝ)) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_range_two_pow_inv_ge L) (by positivity)
  exact h1.trans (h2.trans ((Finset.sum_le_sum hterm_ge).trans
    (hreal_sum.sum_le_tsum (Finset.range (2 ^ L)) fun k _ ↦ hterm_nn k)))

private lemma exp_neg_z_pow_nonres_eq (M r k s quo : ℕ) (hM : 1 ≤ M)
    (hdiv_mod : M * quo + s = 2 * r + 3) (x : ℝ) (z : ℂ)
    (hz : z = (x : ℂ) + (((Real.pi / (M : ℝ) : ℝ) : ℂ)) * Complex.I) :
    Complex.exp (-z) ^ (2 * (k * M + r) + 3) =
      (((if Even (2 * k + quo) then
          Real.exp (-((2 * (k * M + r) + 3 : ℕ) : ℝ) * x)
        else -Real.exp (-((2 * (k * M + r) + 3 : ℕ) : ℝ) * x)) : ℝ) : ℂ) *
        Complex.exp (-(((s : ℝ) * Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_nat_mul, hz]
  have hM0 : ((M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hidx_eq : 2 * (k * M + r) + 3 = (2 * k + quo) * M + s := by
    calc 2 * (k * M + r) + 3 = 2 * k * M + (2 * r + 3) := by ring
      _ = 2 * k * M + (M * quo + s) := by rw [← hdiv_mod]
      _ = (2 * k + quo) * M + s := by ring
  have harg : ((2 * (k * M + r) + 3 : ℕ) : ℂ) *
      -((x : ℂ) + (((Real.pi / (M : ℝ) : ℝ) : ℂ)) * Complex.I) =
      ((-((2 * (k * M + r) + 3 : ℕ) : ℝ) * x : ℝ) : ℂ) +
        (-(((s : ℝ) * Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I) +
        (-((2 * k + quo : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I) := by
    have h2 : ((2 * (k * M + r) + 3 : ℕ) : ℂ) * ((((Real.pi / (M : ℝ) : ℝ) : ℂ)) * Complex.I) =
        ((2 * k + quo : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I +
          (((s : ℝ) * Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
      rw [hidx_eq]; push_cast; field_simp [hM0]
    push_cast at h2 ⊢; linear_combination -h2
  rw [harg, Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp,
    complex_exp_neg_nat_mul_pi_mul_I (2 * k + quo)]
  split_ifs <;> simp [mul_comm]

private lemma norm_one_add_exp_nonres_ge (n M r k : ℕ) (hn : 1 ≤ n) (hM : M = 2 * n + 1)
    (hr_ne : r ≠ n - 1) (hr_lt : r < M) (x : ℝ) (z : ℂ)
    (hz : z = (x : ℂ) + (((Real.pi / (M : ℝ) : ℝ) : ℂ)) * Complex.I) :
    2 / (M : ℝ) ≤ ‖1 + Complex.exp (-z) ^ (2 * (k * M + r) + 3)‖ := by
  subst hM
  have hs1 : 1 ≤ (2 * r + 3) % (2 * n + 1) := Nat.pos_of_ne_zero fun h0 ↦ by
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h0
    rcases c with _ | _ | _ | c
    · omega
    · omega
    · omega
    · nlinarith
  have hs2 : (2 * r + 3) % (2 * n + 1) ≤ 2 * n := by
    have := Nat.mod_lt (2 * r + 3) (by omega : 0 < 2 * n + 1); omega
  rw [exp_neg_z_pow_nonres_eq (2 * n + 1) r k ((2 * r + 3) % (2 * n + 1))
    ((2 * r + 3) / (2 * n + 1)) (by omega) (Nat.div_add_mod (2 * r + 3) (2 * n + 1)) x z hz]
  exact ((sin_pi_div_odd_ge hs1 hs2).trans (le_abs_self _)).trans
    (norm_one_add_mul_exp_I_ge_abs_sin _ _)

private lemma tsum_exp_neg_two_mul_le (M : ℕ) (x y : ℝ) (hy_pos : 0 < y) (hy_le : y ≤ 1)
    (hM3 : 3 ≤ M) (hx : x = y / (M : ℝ))
    (hexp_all : Summable fun j : ℕ ↦ Real.exp (-(2 * (j : ℝ)) * x))
    (hgeom_all : Summable fun j : ℕ ↦ ((Real.exp (-2 * x)) ^ j : ℝ)) :
    ∑' j : ℕ, Real.exp (-(2 * (j : ℝ)) * x) ≤ (M : ℝ) / y := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_pos : 0 < x := by rw [hx]; positivity
  have h1 : ∑' j : ℕ, Real.exp (-(2 * (j : ℝ)) * x) ≤ (1 - Real.exp (-2 * x))⁻¹ := by
    rw [← tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))]
    exact Summable.tsum_le_tsum (fun j ↦ by
      rw [← Real.exp_nat_mul (-2 * x) j]; exact Real.exp_le_exp.mpr (by ring_nf; linarith))
      hexp_all hgeom_all
  have hx_le : x ≤ 1 / 3 := by
    rw [hx]; exact div_le_div₀ zero_le_one hy_le (by norm_num) (by exact_mod_cast hM3)
  have hden : x ≤ 1 - Real.exp (-2 * x) := by
    have hinv : Real.exp (-2 * x) ≤ 1 / (1 + 2 * x) := by
      rw [show -2 * x = -(2 * x) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (2 * x)])
    have hfrac : x ≤ 1 - 1 / (1 + 2 * x) := by
      rw [one_sub_div (by linarith), add_sub_cancel_left, le_div_iff₀ (by linarith)]
      nlinarith [hx_pos]
    linarith
  exact h1.trans ((inv_anti₀ hx_pos hden).trans_eq (by rw [hx, inv_div]))

private lemma norm_Fabc_nonres_opaque_le (n M : ℕ) (hn : 1 ≤ n) (hM : M = 2 * n + 1)
    (x y : ℝ) (hy_pos : 0 < y) (hy_le : y ≤ 1) (hx : x = y / (M : ℝ)) (z : ℂ)
    (hz : z = (x : ℂ) + (((Real.pi / (M : ℝ) : ℝ) : ℂ)) * Complex.I)
    (hf_sum : Summable fun m : ℕ ↦
      Complex.exp (-z) ^ (2 * m) / (1 + Complex.exp (-z) ^ (2 * m + 3))) :
    ‖∑ r ∈ (Finset.range M).erase (n - 1),
        ∑' k : ℕ, Complex.exp (-z) ^ (2 * (k * M + r)) /
          (1 + Complex.exp (-z) ^ (2 * (k * M + r) + 3))‖ ≤
      (M : ℝ) ^ 2 / (2 * y) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_pos : 0 < x := by rw [hx]; positivity
  let f : ℕ → ℂ := fun m ↦ Complex.exp (-z) ^ (2 * m) / (1 + Complex.exp (-z) ^ (2 * m + 3))
  have hgeom_all : Summable fun j : ℕ ↦ ((Real.exp (-2 * x)) ^ j : ℝ) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hexp_all : Summable fun j : ℕ ↦ Real.exp (-(2 * (j : ℝ)) * x) :=
    Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun j ↦ by
      rw [← Real.exp_nat_mul (-2 * x) j]
      exact Real.exp_le_exp.mpr (by ring_nf; linarith)) hgeom_all
  have hr_sum_le : ∀ r ∈ (Finset.range M).erase (n - 1),
      ‖∑' k : ℕ, f (k * M + r)‖ ≤
        ((M : ℝ) / 2) * ∑' k : ℕ, Real.exp (-(2 * ((k * M + r : ℕ) : ℝ)) * x) := by
    intro r hr
    have hksum : Summable fun k : ℕ ↦
        ((M : ℝ) / 2) * Real.exp (-(2 * ((k * M + r : ℕ) : ℝ)) * x) :=
      (hexp_all.comp_injective fun _ _ h ↦
        Nat.mul_right_cancel (by omega : 0 < M) (Nat.add_right_cancel h)).mul_left _
    have hterm_le : ∀ k : ℕ, ‖f (k * M + r)‖ ≤
        ((M : ℝ) / 2) * Real.exp (-(2 * ((k * M + r : ℕ) : ℝ)) * x) := fun k ↦ by
      dsimp only [f]; rw [norm_div, norm_pow, div_eq_mul_inv]
      have hnum : ‖Complex.exp (-z)‖ ^ (2 * (k * M + r)) =
          Real.exp (-(2 * ((k * M + r : ℕ) : ℝ)) * x) := by
        rw [Complex.norm_exp, Complex.neg_re, hz]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, ← Real.exp_nat_mul]
        congr 1; push_cast; ring
      have hden := inv_anti₀ (by positivity : (0 : ℝ) < 2 / (M : ℝ))
        (norm_one_add_exp_nonres_ge n M r k hn hM (Finset.mem_erase.mp hr).1
          (Finset.mem_range.mp (Finset.mem_erase.mp hr).2) x z hz)
      rw [inv_div] at hden; rw [hnum, mul_comm]
      exact mul_le_mul hden le_rfl (by positivity) (by positivity)
    have hfinj : Function.Injective fun k : ℕ ↦ k * M + r := fun _ _ h ↦
      Nat.mul_right_cancel (by omega : 0 < M) (Nat.add_right_cancel h)
    calc ‖∑' k : ℕ, f (k * M + r)‖
        ≤ ∑' k : ℕ, ‖f (k * M + r)‖ := norm_tsum_le_tsum_norm (hf_sum.comp_injective hfinj).norm
      _ ≤ ∑' k : ℕ, ((M : ℝ) / 2) * Real.exp (-(2 * ((k * M + r : ℕ) : ℝ)) * x) :=
          Summable.tsum_le_tsum hterm_le (hf_sum.comp_injective hfinj).norm hksum
      _ = ((M : ℝ) / 2) * ∑' k : ℕ, Real.exp (-(2 * ((k * M + r : ℕ) : ℝ)) * x) := tsum_mul_left
  have hsplit_real :
      ∑ r ∈ (Finset.range M).erase (n - 1),
        ∑' k : ℕ, Real.exp (-(2 * ((k * M + r : ℕ) : ℝ)) * x) ≤
        ∑' j : ℕ, Real.exp (-(2 * (j : ℝ)) * x) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
      tsum_nonneg fun _ ↦ (Real.exp_pos _).le).trans_eq
        (tsum_split_mod_real M (by omega) hexp_all).symm
  calc ‖∑ r ∈ (Finset.range M).erase (n - 1), ∑' k : ℕ, f (k * M + r)‖
      ≤ ∑ r ∈ (Finset.range M).erase (n - 1), ‖∑' k : ℕ, f (k * M + r)‖ := norm_sum_le _ _
    _ ≤ ((M : ℝ) / 2) * ∑ r ∈ (Finset.range M).erase (n - 1),
          ∑' k : ℕ, Real.exp (-(2 * ((k * M + r : ℕ) : ℝ)) * x) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hr_sum_le
    _ ≤ ((M : ℝ) / 2) * ((M : ℝ) / y) :=
        mul_le_mul_of_nonneg_left (hsplit_real.trans
          (tsum_exp_neg_two_mul_le M x y hy_pos hy_le (by omega) hx hexp_all hgeom_all))
          (by positivity)
    _ = (M : ℝ) ^ 2 / (2 * y) := by ring

private lemma norm_Fabc_2_3_1_rhpPoleSeq_ge {n : ℕ} (hn : 40 ≤ n) :
    ((2 * n + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ ((2 * n + 1) ^ 3) / 4 ≤
      ‖Fabc 2 3 1 (Complex.exp (-rhpPoleSeq n))‖ := by
  let q : ℂ := Complex.exp (-rhpPoleSeq n)
  let M : ℕ := 2 * n + 1
  let y : ℝ := (1 / 2 : ℝ) ^ (M ^ 3)
  have hq_norm : ‖q‖ < 1 := by
    dsimp only [q]; rw [Complex.norm_exp, Complex.neg_re]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (rhpPoleSeq_re_pos n))
  let f : ℕ → ℂ := fun m ↦ q ^ (2 * m) / (1 + q ^ (2 * m + 3))
  have hfabc_eq : Fabc 2 3 1 q = ∑' m : ℕ, f m := by
    rw [Fabc_def]; exact tsum_congr fun m ↦ by simp [f, TauCeti.qPochhammer_def]
  have hf_sum : Summable f := (summable_Fabc_term (by decide : 1 ≤ 2) (by decide : 1 ≤ 3) 1
    hq_norm).congr fun m ↦ by simp [f, TauCeti.qPochhammer_def]
  have hsplit : ∑' m : ℕ, f m =
      (∑ r ∈ (Finset.range M).erase (n - 1), ∑' k : ℕ, f (k * M + r)) +
        ∑' k : ℕ, f (k * M + (n - 1)) := by
    rw [tsum_split_mod_complex M (by omega) hf_sum, add_comm]
    exact (Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by dsimp only [M]; omega))).symm
  rw [hfabc_eq]
  have htri := norm_sub_norm_le (∑' k : ℕ, f (k * M + (n - 1)))
    (-(∑ r ∈ (Finset.range M).erase (n - 1), ∑' k : ℕ, f (k * M + r)))
  rw [sub_neg_eq_add, add_comm, ← hsplit, norm_neg] at htri
  have hy_pos : 0 < y := by positivity
  have h2L : (2 : ℝ) ^ (M ^ 3) * y = 1 := by
    dsimp only [y]; rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
  have hres := norm_Fabc_res_opaque_ge n M (M ^ 3) (by omega) rfl (y / (M : ℝ)) y
    hy_pos rfl h2L (rhpPoleSeq n) rfl
  have hnonres := norm_Fabc_nonres_opaque_le n M (by omega) rfl (y / (M : ℝ)) y
    hy_pos (pow_le_one₀ (by norm_num) (by norm_num)) rfl (rhpPoleSeq n) rfl hf_sum
  have hM81 : (81 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 81 ≤ M)
  have hL_eq : ((M ^ 3 : ℕ) : ℝ) = (M : ℝ) ^ 3 := by push_cast; ring
  have h2pow : (2 : ℝ) ^ (M ^ 3) = 1 / y := by
    dsimp only [y]; rw [one_div, one_div, inv_pow, inv_inv]
  have hM3 : (M : ℝ) ^ 2 / 4 ≤ (M : ℝ) ^ 3 / 108 - (M : ℝ) ^ 2 / 2 := by
    nlinarith [sq_nonneg (M : ℝ)]
  calc (M : ℝ) ^ 2 * (2 : ℝ) ^ (M ^ 3) / 4 = ((M : ℝ) ^ 2 / 4) / y := by rw [h2pow]; ring
    _ ≤ ((M : ℝ) ^ 3 / 108 - (M : ℝ) ^ 2 / 2) / y := div_le_div_of_nonneg_right hM3 hy_pos.le
    _ = (M : ℝ) ^ 3 / (108 * y) - (M : ℝ) ^ 2 / (2 * y) := by ring
    _ ≤ ‖∑' k : ℕ, f (k * M + (n - 1))‖ -
          ‖∑ r ∈ (Finset.range M).erase (n - 1), ∑' k : ℕ, f (k * M + r)‖ := by
        rw [← hL_eq]; linarith
    _ ≤ ‖∑' m : ℕ, f m‖ := htri

/-- Along `rhpPoleSeq n`, `‖z_n * Fabc 2 3 1 (Complex.exp (-z_n))‖ → +∞` as `n → ∞`. -/
theorem tendsto_norm_rhpPoleSeq_mul_Fabc_atTop :
    Filter.Tendsto
      (fun n : ℕ ↦ ‖rhpPoleSeq n * Fabc 2 3 1 (Complex.exp (-rhpPoleSeq n))‖)
      Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' _ ?_ tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 40] with n hn
  rw [norm_mul]
  have hM : (4 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * n + 1)
  have hpow : ((2 * n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((2 * n + 1) ^ 3) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := 2 * n + 1)).le.trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_self_pow (by omega) _))
  calc (n : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * n + 1)
    _ ≤ (3 / ((2 * n + 1 : ℕ) : ℝ)) *
          (((2 * n + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ ((2 * n + 1) ^ 3) / 4) := by
        have hM0 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [show (3 / ((2 * n + 1 : ℕ) : ℝ)) *
            (((2 * n + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ ((2 * n + 1) ^ 3) / 4) =
            (3 / 4 : ℝ) * (((2 * n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((2 * n + 1) ^ 3)) by
          field_simp [hM0]]
        nlinarith
    _ ≤ ‖rhpPoleSeq n‖ * ‖Fabc 2 3 1 (Complex.exp (-rhpPoleSeq n))‖ :=
        mul_le_mul (norm_rhpPoleSeq_ge n) (norm_Fabc_2_3_1_rhpPoleSeq_ge hn)
          (by positivity) (norm_nonneg _)

/-- Along `rhpPoleSeq n`, `‖z_n * oddDistinctHookRatio 2 (Complex.exp (-z_n))‖ → +∞` as `n → ∞`. -/
theorem tendsto_norm_rhpPoleSeq_mul_oddDistinctHookRatio_atTop :
    Filter.Tendsto
      (fun n : ℕ ↦ ‖rhpPoleSeq n * oddDistinctHookRatio 2 (Complex.exp (-rhpPoleSeq n))‖)
      Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' _ ?_
    (tendsto_norm_rhpPoleSeq_mul_Fabc_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 3))
  filter_upwards [Filter.eventually_ge_atTop 40] with n hn
  have hq : ‖Complex.exp (-rhpPoleSeq n)‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (rhpPoleSeq_re_pos n)
  rw [oddDistinctHookRatio_eq_even (by decide : 2 ≤ 2) (by decide : Even 2) hq]
  simp only [Nat.reduceAdd, Nat.reduceDiv, Finset.range_zero, Finset.sum_empty, zero_add,
    Finset.range_one, Finset.sum_singleton, mul_zero, Nat.sub_zero, QAnalogue.qBinom_zero_right,
    mul_one, Nat.reducePow, add_zero]
  rw [show rhpPoleSeq n * (Complex.exp (-rhpPoleSeq n) ^ 3 *
      Fabc 2 3 1 (Complex.exp (-rhpPoleSeq n))) =
      Complex.exp (-rhpPoleSeq n) ^ 3 *
        (rhpPoleSeq n * Fabc 2 3 1 (Complex.exp (-rhpPoleSeq n))) by ring]
  conv_rhs => rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right
    (one_third_le_norm_exp_neg_rhpPoleSeq_cube (by omega)) (norm_nonneg _)

private lemma tendsto_of_isEquivalent {u v : ℕ → ℂ} {c : ℂ}
    (h : Asymptotics.IsEquivalent Filter.atTop u v)
    (hv : Filter.Tendsto v Filter.atTop (𝓝 c)) :
    Filter.Tendsto u Filter.atTop (𝓝 c) := by
  have hsub : Filter.Tendsto (fun n : ℕ ↦ u n - v n) Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hc : 0 < ‖c‖ + 1 := by positivity
    filter_upwards [h.isLittleO.bound (div_pos hε hc),
      hv.norm.eventually (gt_mem_nhds (lt_add_one ‖c‖))] with n hn hv_lt
    rw [dist_zero_right]
    exact lt_of_le_of_lt hn ((mul_lt_mul_of_pos_left hv_lt (div_pos hε hc)).trans_eq
      (div_mul_cancel₀ ε hc.ne'))
  simpa using hsub.add hv

private lemma not_tendsto_const_of_norm_tendsto_atTop {f : ℕ → ℂ}
    (hf : Filter.Tendsto (fun n : ℕ ↦ ‖f n‖) Filter.atTop Filter.atTop) (c : ℂ) :
    ¬ Filter.Tendsto f Filter.atTop (𝓝 c) := by
  intro hlim
  have hev := (hf.eventually_gt_atTop (‖c‖ + 1)).and
    (hlim.norm.eventually (Metric.ball_mem_nhds ‖c‖ zero_lt_one))
  obtain ⟨n, hgt, hball⟩ := hev.exists
  rw [Real.dist_eq, abs_lt] at hball; linarith

/-- Companion disproof for the unrestricted right half-plane `F_{a,b,c}(e^{-z})` asymptotic:
at `(a, b, c) = (2, 3, 1)`, `F_{2, 3, 1}(e^{-z})` is not equivalent to `I(2, 1) / z` as `z → 0`
in `{z : ℂ | 0 < z.re}`. -/
theorem fabc_rhp_isEquivalent_counterexample :
    ¬ Asymptotics.IsEquivalent (𝓝[{z : ℂ | 0 < z.re}] 0)
        (fun z : ℂ ↦ Fabc 2 3 1 (Complex.exp (-z)))
        (fun z : ℂ ↦ (hookBetaIntegral 2 1 : ℂ) / z) := by
  intro heq
  have hseq : Filter.Tendsto rhpPoleSeq Filter.atTop (𝓝[{z : ℂ | 0 < z.re}] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_rhpPoleSeq_zero
      (Filter.Eventually.of_forall rhpPoleSeq_re_pos)
  have hconst : Filter.Tendsto
      (fun n : ℕ ↦ rhpPoleSeq n * ((hookBetaIntegral 2 1 : ℂ) / rhpPoleSeq n))
      Filter.atTop (𝓝 (hookBetaIntegral 2 1 : ℂ)) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hz0 : rhpPoleSeq n ≠ 0 := fun h ↦ by have := rhpPoleSeq_re_pos n; simp [h] at this
    field_simp [hz0]
  exact not_tendsto_const_of_norm_tendsto_atTop tendsto_norm_rhpPoleSeq_mul_Fabc_atTop _
    (tendsto_of_isEquivalent
      ((Asymptotics.IsEquivalent.refl (u := rhpPoleSeq)).mul (heq.comp_tendsto hseq)) hconst)

/-- Companion disproof for the unrestricted right half-plane `B_t^*(e^{-z})` asymptotic:
at `t = 2` (`2 ≥ 2`), `B_2^*(e^{-z})` is not equivalent to `β_2^* ξ(e^{-z}) / z` as `z → 0`
in `{z : ℂ | 0 < z.re}`. -/
theorem btAsymptotics_rhp_isEquivalent_counterexample :
    ¬ Asymptotics.IsEquivalent (𝓝[{z : ℂ | 0 < z.re}] 0)
        (fun z : ℂ ↦ oddDistinctHookGenFun 2 (Complex.exp (-z)))
        (fun z : ℂ ↦ (betaStar 2 : ℂ) * (xi (Complex.exp (-z)) / z)) := by
  intro heq
  have hseq : Filter.Tendsto rhpPoleSeq Filter.atTop (𝓝[{z : ℂ | 0 < z.re}] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_rhpPoleSeq_zero
      (Filter.Eventually.of_forall rhpPoleSeq_re_pos)
  have hconst : Filter.Tendsto
      (fun n : ℕ ↦ (rhpPoleSeq n / xi (Complex.exp (-rhpPoleSeq n))) *
        ((betaStar 2 : ℂ) * (xi (Complex.exp (-rhpPoleSeq n)) / rhpPoleSeq n)))
      Filter.atTop (𝓝 (betaStar 2 : ℂ)) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hz0 : rhpPoleSeq n ≠ 0 := fun h ↦ by have := rhpPoleSeq_re_pos n; simp [h] at this
    have hxi0 : xi (Complex.exp (-rhpPoleSeq n)) ≠ 0 := xi_ne_zero (by
      rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]
      exact neg_lt_zero.mpr (rhpPoleSeq_re_pos n))
    field_simp [hz0, hxi0]
  have hlim := tendsto_of_isEquivalent
    ((Asymptotics.IsEquivalent.refl
      (u := fun n : ℕ ↦ rhpPoleSeq n / xi (Complex.exp (-rhpPoleSeq n)))).mul
      (heq.comp_tendsto hseq)) hconst
  refine not_tendsto_const_of_norm_tendsto_atTop
    tendsto_norm_rhpPoleSeq_mul_oddDistinctHookRatio_atTop _ (hlim.congr fun n ↦ ?_)
  have hxi0 : xi (Complex.exp (-rhpPoleSeq n)) ≠ 0 := xi_ne_zero (by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (rhpPoleSeq_re_pos n))
  dsimp only [Pi.mul_apply, Function.comp_apply]
  rw [oddDistinctHookRatio_def]; field_simp [hxi0]

end PoleBlowupErrata

/-! ### Section 4: Near-Rationality and Minor-Arc Ratio Bounds -/

section NearRationalAndLH3Errata

private lemma cancel_X_sub_neg_one (P Q : Polynomial ℂ) (hQ : Q ≠ 0) :
    ∃ P' Q' : Polynomial ℂ, Q' ≠ 0 ∧ ¬ (P'.eval (-1) = 0 ∧ Q'.eval (-1) = 0) ∧
      ∀ q : ℂ, q ≠ -1 → P.eval q / Q.eval q = P'.eval q / Q'.eval q := by
  induction hdeg : Q.natDegree using Nat.strongRecOn generalizing P Q with
  | ind d ih =>
    by_cases hboth : P.eval (-1) = 0 ∧ Q.eval (-1) = 0
    · obtain ⟨P₁, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hboth.1
      obtain ⟨Q₁, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hboth.2
      have hlin_ne : (Polynomial.X - Polynomial.C (-1 : ℂ)) ≠ 0 := Polynomial.X_sub_C_ne_zero (-1)
      have hQ₁ : Q₁ ≠ 0 := right_ne_zero_of_mul hQ
      have hlt : Q₁.natDegree < d := by
        rw [← hdeg, Polynomial.natDegree_mul hlin_ne hQ₁, Polynomial.natDegree_X_sub_C]; omega
      obtain ⟨P', Q', hQ', hnot, heq⟩ := ih Q₁.natDegree hlt P₁ Q₁ hQ₁ rfl
      refine ⟨P', Q', hQ', hnot, fun q hq ↦ ?_⟩
      rw [← heq q hq, Polynomial.eval_mul, Polynomial.eval_mul]
      refine mul_div_mul_left _ _ fun h0 ↦ hq ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
      linear_combination h0
    · exact ⟨P, Q, hQ, hboth, fun _ _ ↦ rfl⟩

private lemma factor_X_sub_neg_one (Q : Polynomial ℂ) (hQ : Q ≠ 0) :
    ∃ (m : ℕ) (Q₃ : Polynomial ℂ), Q₃.eval (-1) ≠ 0 ∧
      Q = (Polynomial.X - Polynomial.C (-1 : ℂ)) ^ m * Q₃ := by
  induction hdeg : Q.natDegree using Nat.strongRecOn generalizing Q with
  | ind d ih =>
    by_cases h0 : Q.eval (-1) = 0
    · obtain ⟨Q₁, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr h0
      have hlin_ne : (Polynomial.X - Polynomial.C (-1 : ℂ)) ≠ 0 := Polynomial.X_sub_C_ne_zero (-1)
      have hQ₁ : Q₁ ≠ 0 := right_ne_zero_of_mul hQ
      have hlt : Q₁.natDegree < d := by
        rw [← hdeg, Polynomial.natDegree_mul hlin_ne hQ₁, Polynomial.natDegree_X_sub_C]; omega
      obtain ⟨m, Q₃, hQ₃, rfl⟩ := ih Q₁.natDegree hlt Q₁ hQ₁ rfl
      exact ⟨m + 1, Q₃, hQ₃, by rw [pow_succ']; ring⟩
    · exact ⟨0, Q, h0, by simp⟩

private noncomputable def tTrueReal (r : ℝ) : ℝ :=
  ∑' j : ℕ, r ^ (3 * j + 1) / (1 - r ^ (2 * (j + 1)))

private lemma summable_tTrueReal {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable fun j : ℕ ↦ r ^ (3 * j + 1) / (1 - r ^ (2 * (j + 1))) := by
  refine Summable.of_nonneg_of_le (fun _ ↦
    div_nonneg (pow_nonneg hr0.le _) (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)))
    (fun j ↦ ?_) ((summable_geometric_of_lt_one hr0.le hr1).mul_right (1 - r)⁻¹)
  rw [div_eq_mul_inv]
  exact mul_le_mul (pow_le_pow_of_le_one hr0.le hr1.le (by omega))
    (inv_anti₀ (sub_pos.mpr hr1)
      (sub_le_sub_left (pow_le_of_le_one hr0.le hr1.le (by omega)) 1))
    (inv_nonneg.mpr (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le))) (pow_nonneg hr0.le j)

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {g : ι → ℝ}
    {l : Filter ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_one_sub_mul_tTrueReal_atTop :
    Filter.Tendsto (fun r : ℝ ↦ (1 - r) * tTrueReal r) (𝓝[<] (1 : ℝ)) Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro B
  obtain ⟨L, hL⟩ := exists_nat_gt (4 * max B 0 + 4)
  have hsum_ge : max B 0 + 1 ≤ ∑ j ∈ Finset.range (2 ^ L), (1 / (2 * ((j + 1 : ℕ) : ℝ))) := by
    have h2 : ∑ j ∈ Finset.range (2 ^ L), (1 / (2 * ((j + 1 : ℕ) : ℝ))) =
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range (2 ^ L), (1 / ((j + 1 : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h2]; have hL_real : 4 * max B 0 + 4 < (L : ℝ) := by exact_mod_cast hL
    linarith [sum_range_two_pow_inv_ge L]
  have hpart_lim : Filter.Tendsto
      (fun r : ℝ ↦ ∑ j ∈ Finset.range (2 ^ L), (1 - r) * r ^ (3 * j + 1) / (1 - r ^ (2 * (j + 1))))
      (𝓝[<] (1 : ℝ)) (𝓝 (∑ j ∈ Finset.range (2 ^ L), (1 / (2 * ((j + 1 : ℕ) : ℝ))))) := by
    refine tendsto_finset_sum_nhds _ fun j _ ↦ ?_
    have hcongr : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
        (1 - r) * r ^ (3 * j + 1) / (1 - r ^ (2 * (j + 1))) =
          r ^ (3 * j + 1) / ∑ u ∈ Finset.range (2 * (j + 1)), r ^ u := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      have hgeom : (∑ u ∈ Finset.range (2 * (j + 1)), r ^ u) * (1 - r) =
          1 - r ^ (2 * (j + 1)) := by
        have := geom_sum_mul r (2 * (j + 1)); linarith
      rw [← hgeom, mul_comm _ (1 - r), mul_div_mul_left _ _ (sub_ne_zero.mpr hr1.ne')]
    refine Filter.Tendsto.congr' (hcongr.mono fun _ h ↦ h.symm) ?_
    have hc : ContinuousAt
        (fun r : ℝ ↦ r ^ (3 * j + 1) / ∑ u ∈ Finset.range (2 * (j + 1)), r ^ u) 1 :=
      ContinuousAt.div (by fun_prop) (by fun_prop)
        (by simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
            positivity)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
    hpart_lim.eventually (lt_mem_nhds (by linarith [le_max_left B 0] :
      B < ∑ j ∈ Finset.range (2 ^ L), (1 / (2 * ((j + 1 : ℕ) : ℝ)))))] with r ⟨hr0, hr1⟩ hgt
  have hle := (summable_tTrueReal hr0 hr1).sum_le_tsum (Finset.range (2 ^ L)) fun _ _ ↦
    div_nonneg (pow_nonneg hr0.le _) (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le))
  refine hgt.le.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hr1.le)))
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma tendsto_one_sub_sq_mul_tTrueReal_zero :
    Filter.Tendsto (fun r : ℝ ↦ (1 - r) ^ 2 * tTrueReal r) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
  have hM_inv : 1 / ((M + 1 : ℕ) : ℝ) < ε / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have h1 : 2 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp (by exact_mod_cast hM)
    push_cast; nlinarith
  have h1r_lim : Filter.Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ 1 - r) := by fun_prop
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
    h1r_lim.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / (2 * ((M + 1 : ℕ) : ℝ))))]
    with r ⟨hr0, hr1⟩ hr_close
  rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hr1)] at hr_close
  have hterm_le : ∀ j : ℕ,
      (1 - r) ^ 2 * (r ^ (3 * j + 1) / (1 - r ^ (2 * (j + 1)))) ≤
        (if j < M then 1 - r else 0) + (1 - r) * r ^ j / ((M + 1 : ℕ) : ℝ) := by
    intro j
    have hgeom : (1 - r) * ∑ u ∈ Finset.range (2 * (j + 1)), r ^ u = 1 - r ^ (2 * (j + 1)) := by
      have := geom_sum_mul r (2 * (j + 1)); linarith
    have hsum_lb : ((2 * (j + 1) : ℕ) : ℝ) * r ^ (2 * j + 1) ≤
        ∑ u ∈ Finset.range (2 * (j + 1)), r ^ u := by
      calc ((2 * (j + 1) : ℕ) : ℝ) * r ^ (2 * j + 1)
          = ∑ _u ∈ Finset.range (2 * (j + 1)), r ^ (2 * j + 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ u ∈ Finset.range (2 * (j + 1)), r ^ u := Finset.sum_le_sum fun u hu ↦
            pow_le_pow_of_le_one hr0.le hr1.le (by have := Finset.mem_range.mp hu; omega)
    have hstep1 : (1 - r) ^ 2 * (r ^ (3 * j + 1) / (1 - r ^ (2 * (j + 1)))) ≤
        (1 - r) * r ^ j / ((2 * (j + 1) : ℕ) : ℝ) := by
      rw [div_eq_mul_inv]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (inv_anti₀ (by positivity)
          (hgeom ▸ mul_le_mul_of_nonneg_left hsum_lb (sub_nonneg.mpr hr1.le)))
        (pow_nonneg hr0.le _)) (sq_nonneg _)).trans_eq ?_
      have h1r0 : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
      have hr_ne : r ≠ 0 := hr0.ne'
      have hj0 : ((2 * (j + 1) : ℕ) : ℝ) ≠ 0 := by positivity
      rw [show r ^ (3 * j + 1) = r ^ j * r ^ (2 * j + 1) by rw [← pow_add]; congr 1; omega]
      field_simp [h1r0, hr_ne, hj0]
    by_cases hj : j < M
    · rw [ite_eq_left hj]
      have hle1 : (1 - r) * r ^ j / ((2 * (j + 1) : ℕ) : ℝ) ≤ 1 - r :=
        (div_le_self (mul_nonneg (sub_nonneg.mpr hr1.le) (pow_nonneg hr0.le j))
          (by exact_mod_cast (by omega : 1 ≤ 2 * (j + 1)))).trans
          (mul_le_of_le_one_right (sub_nonneg.mpr hr1.le) (pow_le_one₀ hr0.le hr1.le))
      linarith [show 0 ≤ (1 - r) * r ^ j / ((M + 1 : ℕ) : ℝ) by positivity]
    · rw [ite_eq_right hj, zero_add]
      exact hstep1.trans (div_le_div_of_nonneg_left
        (mul_nonneg (sub_nonneg.mpr hr1.le) (pow_nonneg hr0.le j)) (by positivity)
        (by exact_mod_cast (by omega : M + 1 ≤ 2 * (j + 1))))
  have hsum1 : Summable fun j : ℕ ↦ (if j < M then 1 - r else 0) :=
    summable_of_ne_finset_zero (s := Finset.range M) fun j hj ↦
      ite_eq_right fun hlt ↦ hj (Finset.mem_range.mpr hlt)
  have hsum2 : Summable fun j : ℕ ↦ (1 - r) * r ^ j / ((M + 1 : ℕ) : ℝ) := by
    have : (fun j : ℕ ↦ (1 - r) * r ^ j / ((M + 1 : ℕ) : ℝ)) =
        fun j : ℕ ↦ ((1 - r) / ((M + 1 : ℕ) : ℝ)) * r ^ j := funext fun j ↦ by ring
    rw [this]; exact (summable_geometric_of_lt_one hr0.le hr1).mul_left _
  have hs1 : ∑' j : ℕ, (if j < M then 1 - r else 0) = (M : ℝ) * (1 - r) := by
    rw [tsum_eq_sum (s := Finset.range M) fun j hj ↦
      ite_eq_right fun hlt ↦ hj (Finset.mem_range.mpr hlt),
      Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_range.mp hj),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hs2 : ∑' j : ℕ, (1 - r) * r ^ j / ((M + 1 : ℕ) : ℝ) = 1 / ((M + 1 : ℕ) : ℝ) := by
    have : (fun j : ℕ ↦ (1 - r) * r ^ j / ((M + 1 : ℕ) : ℝ)) =
        fun j : ℕ ↦ ((1 - r) / ((M + 1 : ℕ) : ℝ)) * r ^ j := funext fun j ↦ by ring
    rw [this, tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1]
    have h1r0 : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'; field_simp [h1r0]
  have htot : (1 - r) ^ 2 * tTrueReal r ≤ (M : ℝ) * (1 - r) + 1 / ((M + 1 : ℕ) : ℝ) := by
    dsimp only [tTrueReal]; rw [← tsum_mul_left, ← hs1, ← hs2, ← hsum1.tsum_add hsum2]
    exact Summable.tsum_le_tsum hterm_le ((summable_tTrueReal hr0 hr1).mul_left _) (hsum1.add hsum2)
  have hnonneg : 0 ≤ (1 - r) ^ 2 * tTrueReal r := mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ ↦
    div_nonneg (pow_nonneg hr0.le _) (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hM_mul : (M : ℝ) * (1 - r) < ε / 2 := by
    calc (M : ℝ) * (1 - r) ≤ ((M + 1 : ℕ) : ℝ) * (1 - r) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ M) (sub_nonneg.mpr hr1.le)
      _ < ((M + 1 : ℕ) : ℝ) * (ε / (2 * ((M + 1 : ℕ) : ℝ))) :=
          mul_lt_mul_of_pos_left hr_close (by positivity)
      _ = ε / 2 := by
          have hM10 : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [mul_div_assoc', mul_comm 2 _, ← div_div, mul_div_cancel_left₀ _ hM10]
  linarith

/-- Companion disproof for the `1 - q^{2j + \alpha}` denominator in the near-rationality
decomposition: at `t = 1` (`1 ≤ 1`, `¬ 3 ∣ 1`, `α = 1`), `oddDistinctHookRatio 1 q` cannot equal
`P(q)/Q(q) - q^K ∑_{j ≥ 0} (-q)^{3j+1} / (1 - q^{2j+1})` on `‖q‖ < 1` for any `K : ℕ` and
polynomials `P, Q : Polynomial ℂ` with `Q` nonvanishing on `‖q‖ < 1`. -/
theorem nearlyrational_denom_counterexample :
    ¬ ∃ (K : ℕ) (P Q : Polynomial ℂ),
      (∀ q : ℂ, ‖q‖ < 1 → Q.eval q ≠ 0) ∧
      ∀ q : ℂ, ‖q‖ < 1 →
        oddDistinctHookRatio 1 q =
          P.eval q / Q.eval q -
            q ^ K * ∑' j : ℕ, (-q) ^ (3 * j + 1) / (1 - q ^ (2 * j + 1)) := by
  rintro ⟨K, P, Q, hQ, heq⟩
  obtain ⟨P₀, Q₀, hQ₀, heq₀⟩ :=
    oddDistinctHookRatio_nearly_rational (by decide : 1 ≤ 1) (by decide : ¬ 3 ∣ 1)
  have hQ₁_ne : Q₀ * Q ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval 0) h0
    simp [hQ₀ 0 (by simp), hQ 0 (by simp)] at this
  obtain ⟨P', Q', hQ', hnot_both, hrat_eq⟩ :=
    cancel_X_sub_neg_one (P₀ * Q - P * Q₀) (Q₀ * Q) hQ₁_ne
  obtain ⟨m, Q₃, hQ₃_neg1, rfl⟩ := factor_X_sub_neg_one Q' hQ'
  let Tprint : ℝ → ℝ := fun r ↦ ∑' j : ℕ, r ^ (3 * j + 1) / (1 + r ^ (2 * j + 1))
  have hsum_print : ∀ {r : ℝ}, 0 < r → r < 1 →
      Summable fun j : ℕ ↦ r ^ (3 * j + 1) / (1 + r ^ (2 * j + 1)) := fun hr0 hr1 ↦
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦
      (div_le_self (pow_nonneg hr0.le _) (by linarith [pow_nonneg hr0.le (2 * j + 1)])).trans
        (pow_le_pow_of_le_one hr0.le hr1.le (by omega)))
      (summable_geometric_of_lt_one hr0.le hr1)
  have hid_r : ∀ {r : ℝ}, 0 < r → r < 1 →
      ((r ^ 2 * tTrueReal r : ℝ) : ℂ) - (-(r : ℂ)) ^ K * (Tprint r : ℂ) =
        P'.eval (-(r : ℂ)) / (((1 - r : ℝ) : ℂ) ^ m * Q₃.eval (-(r : ℂ))) := by
    intro r hr0 hr1
    have hnorm : ‖-(r : ℂ)‖ < 1 := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1
    have h1 := heq (-(r : ℂ)) hnorm
    have h2 := heq₀ (-(r : ℂ)) hnorm
    rw [show (1 + 2) / 3 = 1 by decide, show 2 * 1 = 2 by decide] at h2
    have hsub := h1.symm.trans h2
    have hne_neg1 : -(r : ℂ) ≠ -1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have hrat : P₀.eval (-(r : ℂ)) / Q₀.eval (-(r : ℂ)) - P.eval (-(r : ℂ)) / Q.eval (-(r : ℂ)) =
        P'.eval (-(r : ℂ)) / (((1 - r : ℝ) : ℂ) ^ m * Q₃.eval (-(r : ℂ))) := by
      have halg : P₀.eval (-(r : ℂ)) / Q₀.eval (-(r : ℂ)) -
          P.eval (-(r : ℂ)) / Q.eval (-(r : ℂ)) =
          (P₀ * Q - P * Q₀).eval (-(r : ℂ)) / (Q₀ * Q).eval (-(r : ℂ)) := by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul]
        field_simp [hQ₀ _ hnorm, hQ _ hnorm]
      rw [halg, hrat_eq _ hne_neg1]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      congr 2; push_cast; ring
    have ht1 : (∑' j : ℕ, (-(-(r : ℂ))) ^ (3 * j + 1) / (1 - (-(r : ℂ)) ^ (2 * (j + 1)))) =
        (tTrueReal r : ℂ) := by
      dsimp only [tTrueReal]; rw [Complex.ofReal_tsum]
      refine tsum_congr fun j ↦ ?_
      rw [neg_neg, neg_eq_neg_one_mul (r : ℂ), mul_pow,
        show (-1 : ℂ) ^ (2 * (j + 1)) = ((-1 : ℂ) ^ 2) ^ (j + 1) by rw [← pow_mul],
        show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_mul]; push_cast; rfl
    have ht2 : (∑' j : ℕ, (-(-(r : ℂ))) ^ (3 * j + 1) / (1 - (-(r : ℂ)) ^ (2 * j + 1))) =
        (Tprint r : ℂ) := by
      dsimp only [Tprint]; rw [Complex.ofReal_tsum]
      refine tsum_congr fun j ↦ ?_
      rw [neg_neg, neg_eq_neg_one_mul (r : ℂ), mul_pow, pow_succ (-1 : ℂ) (2 * j),
        show (-1 : ℂ) ^ (2 * j) = ((-1 : ℂ) ^ 2) ^ j by rw [← pow_mul],
        show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_mul]; push_cast; ring
    rw [ht1, ht2] at hsub
    have hrearr : (-(r : ℂ)) ^ 2 * (tTrueReal r : ℂ) - (-(r : ℂ)) ^ K * (Tprint r : ℂ) =
        P₀.eval (-(r : ℂ)) / Q₀.eval (-(r : ℂ)) - P.eval (-(r : ℂ)) / Q.eval (-(r : ℂ)) := by
      linear_combination hsub
    rw [show (-(r : ℂ)) ^ 2 = ((r ^ 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_mul] at hrearr
    exact hrearr.trans hrat
  have hprint_bdd : ∀ {r : ℝ}, 0 < r → r < 1 →
      0 ≤ (1 - r) * Tprint r ∧ (1 - r) * Tprint r ≤ 1 := by
    intro r hr0 hr1
    refine ⟨mul_nonneg (sub_nonneg.mpr hr1.le) (tsum_nonneg fun _ ↦ by positivity), ?_⟩
    have hle : Tprint r ≤ (1 - r)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hr0.le hr1]
      exact Summable.tsum_le_tsum (fun j ↦ (div_le_self (pow_nonneg hr0.le _)
        (by linarith [pow_nonneg hr0.le (2 * j + 1)])).trans
          (pow_le_pow_of_le_one hr0.le hr1.le (by omega)))
        (hsum_print hr0 hr1) (summable_geometric_of_lt_one hr0.le hr1)
    exact (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hr1.le)).trans_eq
      (mul_inv_cancel₀ (sub_ne_zero.mpr hr1.ne'))
  have hQ₃_lim : Filter.Tendsto (fun r : ℝ ↦ Q₃.eval (-(r : ℂ)))
      (𝓝[<] (1 : ℝ)) (𝓝 (Q₃.eval (-1))) := by
    have hc : Continuous (fun r : ℝ ↦ Q₃.eval (-(r : ℂ))) := by fun_prop
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hP'_lim : Filter.Tendsto (fun r : ℝ ↦ P'.eval (-(r : ℂ)))
      (𝓝[<] (1 : ℝ)) (𝓝 (P'.eval (-1))) := by
    have hc : Continuous (fun r : ℝ ↦ P'.eval (-(r : ℂ))) := by fun_prop
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  by_cases hm1 : m ≤ 1
  · have hrhs_lim : Filter.Tendsto
        (fun r : ℝ ↦ ((1 - r : ℝ) : ℂ) *
          (P'.eval (-(r : ℂ)) / (((1 - r : ℝ) : ℂ) ^ m * Q₃.eval (-(r : ℂ)))))
        (𝓝[<] (1 : ℝ))
        (𝓝 ((((1 - (1 : ℝ) : ℝ) : ℂ) ^ (1 - m)) * (P'.eval (-1) / Q₃.eval (-1)))) := by
      have h1r : Filter.Tendsto (fun r : ℝ ↦ ((1 - r : ℝ) : ℂ) ^ (1 - m)) (𝓝[<] (1 : ℝ))
          (𝓝 (((1 - (1 : ℝ) : ℝ) : ℂ) ^ (1 - m))) := by
        have hc : Continuous (fun r : ℝ ↦ ((1 - r : ℝ) : ℂ) ^ (1 - m)) := by fun_prop
        exact (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      refine (h1r.mul (hP'_lim.div hQ₃_lim hQ₃_neg1)).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨_, hr1⟩
      have h1r0 : ((1 - r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hr1.ne')
      have hm_eq : 1 = (1 - m) + m := by omega
      dsimp only [Pi.mul_apply, Pi.div_apply]
      have hpow_split : ((1 - r : ℝ) : ℂ) =
          ((1 - r : ℝ) : ℂ) ^ (1 - m) * ((1 - r : ℝ) : ℂ) ^ m := by
        rw [← pow_add, ← hm_eq, pow_one]
      rw [← mul_div_assoc, ← mul_div_assoc,
        show ((1 - r : ℝ) : ℂ) * P'.eval (-(r : ℂ)) =
          ((1 - r : ℝ) : ℂ) ^ m * (((1 - r : ℝ) : ℂ) ^ (1 - m) * P'.eval (-(r : ℂ))) by
            conv_lhs => rw [hpow_split]
            ring,
        mul_div_mul_left _ _ (pow_ne_zero m h1r0)]
    have hlhs_atTop : Filter.Tendsto
        (fun r : ℝ ↦ ‖((1 - r : ℝ) : ℂ) *
          (P'.eval (-(r : ℂ)) / (((1 - r : ℝ) : ℂ) ^ m * Q₃.eval (-(r : ℂ))))‖)
        (𝓝[<] (1 : ℝ)) Filter.atTop := by
      refine Filter.tendsto_atTop_mono' _ ?_
        ((tendsto_one_sub_mul_tTrueReal_atTop.atTop_mul_const
          (by norm_num : (0 : ℝ) < 1 / 4)).atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r ⟨hr0, hr1⟩
      have hr0' : 0 < r := by linarith
      rw [← hid_r hr0' hr1,
        show ((1 - r : ℝ) : ℂ) *
            (((r ^ 2 * tTrueReal r : ℝ) : ℂ) - (-(r : ℂ)) ^ K * (Tprint r : ℂ)) =
          (((1 - r) * (r ^ 2 * tTrueReal r) : ℝ) : ℂ) -
            ((1 - r : ℝ) : ℂ) * (-(r : ℂ)) ^ K * (Tprint r : ℂ) by push_cast; ring]
      have htri := norm_sub_norm_le (((1 - r) * (r ^ 2 * tTrueReal r) : ℝ) : ℂ)
        (((1 - r : ℝ) : ℂ) * (-(r : ℂ)) ^ K * (Tprint r : ℂ))
      have htt : 0 ≤ tTrueReal r := tsum_nonneg fun _ ↦
        div_nonneg (pow_nonneg hr0'.le _) (sub_nonneg.mpr (pow_le_one₀ hr0'.le hr1.le))
      have hn1 : ‖(((1 - r) * (r ^ 2 * tTrueReal r) : ℝ) : ℂ)‖ =
          r ^ 2 * ((1 - r) * tTrueReal r) := by
        rw [Complex.norm_real, Real.norm_of_nonneg
          (mul_nonneg (sub_nonneg.mpr hr1.le) (mul_nonneg (sq_nonneg r) htt))]
        ring
      have hn2 : ‖((1 - r : ℝ) : ℂ) * (-(r : ℂ)) ^ K * (Tprint r : ℂ)‖ ≤ 1 := by
        rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hr1.le),
          Real.norm_of_nonneg hr0'.le,
          Real.norm_of_nonneg (tsum_nonneg fun _ ↦ by positivity)]
        calc (1 - r) * r ^ K * Tprint r = r ^ K * ((1 - r) * Tprint r) := by ring
          _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ hr0'.le hr1.le) (hprint_bdd hr0' hr1).2
              (hprint_bdd hr0' hr1).1 zero_le_one
          _ = 1 := mul_one 1
      have hr2_ge : (1 / 4 : ℝ) * ((1 - r) * tTrueReal r) ≤ r ^ 2 * ((1 - r) * tTrueReal r) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg (sub_nonneg.mpr hr1.le) htt)
      linarith
    have hev := (hlhs_atTop.eventually_gt_atTop
      (‖(((1 - (1 : ℝ) : ℝ) : ℂ) ^ (1 - m)) * (P'.eval (-1) / Q₃.eval (-1))‖ + 1)).and
      (hrhs_lim.norm.eventually (Metric.ball_mem_nhds _ zero_lt_one))
    obtain ⟨r, hgt, hball⟩ := hev.exists
    rw [Real.dist_eq, abs_lt] at hball; linarith
  · push Not at hm1
    have hP'_ne : P'.eval (-1) ≠ 0 := fun hP0 ↦ hnot_both ⟨hP0, by
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, show (-1 : ℂ) - (-1) = 0 by ring, zero_pow (by omega), zero_mul]⟩
    have hrhs_lim : Filter.Tendsto
        (fun r : ℝ ↦ ((1 - r : ℝ) : ℂ) ^ m *
          (P'.eval (-(r : ℂ)) / (((1 - r : ℝ) : ℂ) ^ m * Q₃.eval (-(r : ℂ)))))
        (𝓝[<] (1 : ℝ)) (𝓝 (P'.eval (-1) / Q₃.eval (-1))) := by
      refine (hP'_lim.div hQ₃_lim hQ₃_neg1).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨_, hr1⟩
      have h1r0 : ((1 - r : ℝ) : ℂ) ^ m ≠ 0 :=
        pow_ne_zero m (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hr1.ne'))
      dsimp only [Pi.div_apply]; rw [← mul_div_assoc, mul_div_mul_left _ _ h1r0]
    have hlhs_zero : Filter.Tendsto
        (fun r : ℝ ↦ ((1 - r : ℝ) : ℂ) ^ m *
          (P'.eval (-(r : ℂ)) / (((1 - r : ℝ) : ℂ) ^ m * Q₃.eval (-(r : ℂ)))))
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have h0 : Filter.Tendsto
          (fun r : ℝ ↦ (1 - r) ^ (m - 2) * (r ^ 2 * ((1 - r) ^ 2 * tTrueReal r)) +
            (1 - r) ^ (m - 1))
          (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        have h1r : Filter.Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
          have hc : Continuous (fun r : ℝ ↦ 1 - r) := by fun_prop
          simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
        have hr_lim : Filter.Tendsto (fun r : ℝ ↦ r) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
          continuous_id.continuousWithinAt
        simpa [zero_pow (by omega : m - 1 ≠ 0)] using
          ((h1r.pow (m - 2)).mul ((hr_lim.pow 2).mul tendsto_one_sub_sq_mul_tTrueReal_zero)).add
            (h1r.pow (m - 1))
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      rw [← hid_r hr0 hr1]
      have hm_eq : ((1 - r : ℝ) : ℂ) ^ m *
          (((r ^ 2 * tTrueReal r : ℝ) : ℂ) - (-(r : ℂ)) ^ K * (Tprint r : ℂ)) =
          ((1 - r : ℝ) : ℂ) ^ (m - 2) * (((r ^ 2 * ((1 - r) ^ 2 * tTrueReal r) : ℝ) : ℂ)) -
            ((1 - r : ℝ) : ℂ) ^ (m - 1) * (-(r : ℂ)) ^ K * (((1 - r) * Tprint r : ℝ) : ℂ) := by
        have hm2_eq : m = (m - 2) + 2 := by omega
        have hm1_eq : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hm2_eq]
        rw [pow_add, mul_sub]; congr 1
        · push_cast; ring
        · rw [← pow_add, ← hm2_eq, hm1_eq, pow_add]; push_cast; ring
      rw [hm_eq]
      have htt : 0 ≤ tTrueReal r := tsum_nonneg fun _ ↦
        div_nonneg (pow_nonneg hr0.le _) (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le))
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr hr1.le),
          Real.norm_of_nonneg (mul_nonneg (sq_nonneg r) (mul_nonneg (sq_nonneg _) htt))]
      · rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, Complex.norm_real, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hr1.le),
          Real.norm_of_nonneg hr0.le,
          Real.norm_of_nonneg (hprint_bdd hr0 hr1).1]
        calc (1 - r) ^ (m - 1) * r ^ K * ((1 - r) * Tprint r)
            ≤ (1 - r) ^ (m - 1) * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ hr0.le hr1.le) (by positivity))
                (hprint_bdd hr0 hr1).2 (hprint_bdd hr0 hr1).1 (by positivity)
          _ = (1 - r) ^ (m - 1) := by ring
    exact div_ne_zero hP'_ne hQ₃_neg1 (tendsto_nhds_unique hrhs_lim hlhs_zero)

/-- Companion disproof for the reversed inequality `1 / |z|^2 ≥ 1 / (δ^2 x^2)` outside `R_Δ`:
at `Δ = 1` and `z = 1 + 2 i`, `0 < z.re` and `¬ (|z.im| ≤ 1 * z.re)`, yet
`1 / ‖z‖ ^ 2 = 1 / 5 < 1 / 2 = 1 / ((1 + 1^2) * z.re ^ 2)`. -/
theorem lh3_reversed_norm_ineq_counterexample :
    let z : ℂ := 1 + 2 * Complex.I
    0 < z.re ∧ ¬ (|z.im| ≤ 1 * z.re) ∧
      ¬ (1 / ‖z‖ ^ 2 ≥ 1 / ((1 + (1 : ℝ) ^ 2) * z.re ^ 2)) := by
  intro z
  have hre : z.re = 1 := by dsimp only [z]; simp
  have him : z.im = 2 := by dsimp only [z]; simp
  have hnorm : ‖z‖ ^ 2 = 5 := by rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; norm_num
  refine ⟨by rw [hre]; norm_num, by rw [hre, him]; norm_num, ?_⟩
  rw [hnorm, hre]; norm_num

/-- Companion disproof for the unrestricted minor-arc ratio bound: at `t = 2` (`2 ≥ 2`) and `Δ = 1`,
`L_2(e^{-z})` is not `O(‖z‖ ^ (-C))` as `z → 0` outside `R_1` for any `C : ℝ`. -/
theorem lh3_minor_arc_isBigO_counterexample :
    ¬ ∃ C : ℝ,
      (fun z : ℂ ↦ oddDistinctHookRatio 2 (Complex.exp (-z)))
        =O[𝓝[{z : ℂ | 0 < z.re ∧ ¬ (|z.im| ≤ 1 * z.re)}] 0] fun z : ℂ ↦ ‖z‖ ^ (-C) := by
  rintro ⟨C, hO⟩
  have hseq : Filter.Tendsto rhpPoleSeq Filter.atTop
      (𝓝[{z : ℂ | 0 < z.re ∧ ¬ (|z.im| ≤ 1 * z.re)}] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_rhpPoleSeq_zero
      (Filter.Eventually.of_forall fun n ↦ ⟨rhpPoleSeq_re_pos n, rhpPoleSeq_outside_stolz_one n⟩)
  obtain ⟨K, hK⟩ := (hO.comp_tendsto hseq).bound
  obtain ⟨N, hN⟩ := exists_nat_ge (max C 0)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max K 0 + 2)
  have hC_le : C ≤ (N : ℝ) := (le_max_left C 0).trans hN
  have hev := hK.and (Filter.eventually_ge_atTop (max (max 40 N) M₀))
  obtain ⟨n, hn_bd, hn_ge⟩ := hev.exists
  have hn40 : 40 ≤ n := le_trans (le_max_left 40 N) (le_trans (le_max_left _ M₀) hn_ge)
  have hnN : N ≤ n := le_trans (le_max_right 40 N) (le_trans (le_max_left _ M₀) hn_ge)
  have hnM₀ : M₀ ≤ n := le_trans (le_max_right _ M₀) hn_ge
  have hnorm_pos : 0 < ‖rhpPoleSeq n‖ := lt_of_lt_of_le (by positivity) (norm_rhpPoleSeq_ge n)
  have hnorm_le1 : ‖rhpPoleSeq n‖ ≤ 1 := (norm_rhpPoleSeq_le n).trans
    ((div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : 5 ≤ 2 * n + 1)))
  have hrpow_le : ‖rhpPoleSeq n‖ ^ (-C) ≤ (2 : ℝ) ^ (N * (2 * n + 1)) := by
    have hsplit_pow : ‖rhpPoleSeq n‖ ^ (-C) =
        ‖rhpPoleSeq n‖ ^ ((N : ℝ) - C) * ‖rhpPoleSeq n‖ ^ (-(N : ℝ)) := by
      rw [← Real.rpow_add hnorm_pos]; congr 1; ring
    have h1 : ‖rhpPoleSeq n‖ ^ ((N : ℝ) - C) ≤ 1 :=
      Real.rpow_le_one hnorm_pos.le hnorm_le1 (by linarith)
    have h2 : ‖rhpPoleSeq n‖ ^ (-(N : ℝ)) = (‖rhpPoleSeq n‖⁻¹) ^ N := by
      rw [Real.rpow_neg hnorm_pos.le, Real.rpow_natCast, inv_pow]
    have hinv : ‖rhpPoleSeq n‖⁻¹ ≤ ((2 * n + 1 : ℕ) : ℝ) := by
      have := inv_anti₀ (by positivity : (0 : ℝ) < 3 / ((2 * n + 1 : ℕ) : ℝ))
        (norm_rhpPoleSeq_ge n)
      rw [inv_div] at this; exact this.trans (div_le_self (by positivity) (by norm_num))
    have h2pow : ((2 * n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * n + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := 2 * n + 1)).le
    calc ‖rhpPoleSeq n‖ ^ (-C)
        = ‖rhpPoleSeq n‖ ^ ((N : ℝ) - C) * ‖rhpPoleSeq n‖ ^ (-(N : ℝ)) := hsplit_pow
      _ ≤ 1 * (‖rhpPoleSeq n‖⁻¹) ^ N := mul_le_mul h1 h2.le (by positivity) zero_le_one
      _ = (‖rhpPoleSeq n‖⁻¹) ^ N := one_mul _
      _ ≤ ((2 * n + 1 : ℕ) : ℝ) ^ N := pow_le_pow_left₀ (inv_nonneg.mpr hnorm_pos.le) hinv N
      _ ≤ ((2 : ℝ) ^ (2 * n + 1)) ^ N := pow_le_pow_left₀ (by positivity) h2pow N
      _ = (2 : ℝ) ^ (N * (2 * n + 1)) := by rw [← pow_mul, mul_comm]
  have hq : ‖Complex.exp (-rhpPoleSeq n)‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (rhpPoleSeq_re_pos n)
  have hodd_ge : ((2 * n + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ ((2 * n + 1) ^ 3) / 12 ≤
      ‖oddDistinctHookRatio 2 (Complex.exp (-rhpPoleSeq n))‖ := by
    rw [oddDistinctHookRatio_eq_even (by decide : 2 ≤ 2) (by decide : Even 2) hq]
    simp only [Nat.reduceAdd, Nat.reduceDiv, Finset.range_zero, Finset.sum_empty, zero_add,
      Finset.range_one, Finset.sum_singleton, mul_zero, Nat.sub_zero, QAnalogue.qBinom_zero_right,
      mul_one, norm_mul, norm_pow, Nat.reducePow, add_zero]
    calc ((2 * n + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ ((2 * n + 1) ^ 3) / 12
        = (1 / 3 : ℝ) * (((2 * n + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ ((2 * n + 1) ^ 3) / 4) := by ring
      _ ≤ ‖Complex.exp (-rhpPoleSeq n)‖ ^ 3 * ‖Fabc 2 3 1 (Complex.exp (-rhpPoleSeq n))‖ :=
          mul_le_mul (one_third_le_norm_exp_neg_rhpPoleSeq_cube (by omega))
            (norm_Fabc_2_3_1_rhpPoleSeq_ge hn40) (by positivity) (by positivity)
  have hM12 : (12 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by
    have : (4 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * n + 1)
    nlinarith
  have hpow_ge : (2 : ℝ) ^ (N * (2 * n + 1) + (2 * n + 1)) ≤ (2 : ℝ) ^ ((2 * n + 1) ^ 3) := by
    refine pow_le_pow_right₀ (by norm_num) ?_
    have hsq : N + 1 ≤ (2 * n + 1) ^ 2 := by nlinarith
    calc N * (2 * n + 1) + (2 * n + 1) = (N + 1) * (2 * n + 1) := by ring
      _ ≤ (2 * n + 1) ^ 2 * (2 * n + 1) := Nat.mul_le_mul_right _ hsq
      _ = (2 * n + 1) ^ 3 := by ring
  have hK_le : max K 0 + 2 ≤ (2 : ℝ) ^ (2 * n + 1) := by
    have h1 : max K 0 + 2 < (M₀ : ℝ) := by exact_mod_cast hM₀
    have h2 : (M₀ : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M₀ ≤ 2 * n + 1)
    have h3 : ((2 * n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * n + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := 2 * n + 1)).le
    linarith
  have hbig : (max K 0 + 1) * (2 : ℝ) ^ (N * (2 * n + 1)) <
      ‖oddDistinctHookRatio 2 (Complex.exp (-rhpPoleSeq n))‖ := by
    have hA_pos : (0 : ℝ) < (2 : ℝ) ^ (N * (2 * n + 1)) := by positivity
    have hB_le : (2 : ℝ) ^ ((2 * n + 1) ^ 3) ≤
        ((2 * n + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ ((2 * n + 1) ^ 3) / 12 := by
      have := mul_le_mul_of_nonneg_right hM12
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((2 * n + 1) ^ 3))
      linarith
    calc (max K 0 + 1) * (2 : ℝ) ^ (N * (2 * n + 1))
        < (max K 0 + 2) * (2 : ℝ) ^ (N * (2 * n + 1)) := by nlinarith
      _ ≤ (2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (N * (2 * n + 1)) :=
          mul_le_mul_of_nonneg_right hK_le hA_pos.le
      _ = (2 : ℝ) ^ (N * (2 * n + 1) + (2 * n + 1)) := by rw [← pow_add, add_comm]
      _ ≤ (2 : ℝ) ^ ((2 * n + 1) ^ 3) := hpow_ge
      _ ≤ ((2 * n + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ ((2 * n + 1) ^ 3) / 12 := hB_le
      _ ≤ ‖oddDistinctHookRatio 2 (Complex.exp (-rhpPoleSeq n))‖ := hodd_ge
  dsimp only [Function.comp_def] at hn_bd
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hnorm_pos.le _)] at hn_bd
  have hK_bd : K * ‖rhpPoleSeq n‖ ^ (-C) ≤ (max K 0 + 1) * (2 : ℝ) ^ (N * (2 * n + 1)) := by
    calc K * ‖rhpPoleSeq n‖ ^ (-C)
        ≤ (max K 0 + 1) * ‖rhpPoleSeq n‖ ^ (-C) :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_left K 0])
            (Real.rpow_nonneg hnorm_pos.le _)
      _ ≤ (max K 0 + 1) * (2 : ℝ) ^ (N * (2 * n + 1)) :=
          mul_le_mul_of_nonneg_left hrpow_le (by linarith [le_max_right K 0])
  linarith

end NearRationalAndLH3Errata

end Papers.arxiv_2406_18480

end
