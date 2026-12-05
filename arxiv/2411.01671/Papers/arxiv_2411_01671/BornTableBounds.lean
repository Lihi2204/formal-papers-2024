module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaume de Haro, Llibert Aresté Saló, Supriya
   Pan, "Gravitational reheating formulas and bounds in oscillating backgrounds",
   arXiv:2411.01671 (v1), https://arxiv.org/abs/2411.01671. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01671.Defs
public import Papers.arxiv_2411_01671.BornApproximation
public import Papers.arxiv_2411_01671.ErrataCounterexamples

import Papers.arxiv_2411_01671.QuadraticAndEmaBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section V Table I Bounds and Remaining Numerical Estimates

Formalizes the remaining numerical estimates across Sections III.A, III.B, IV.A, and V of
`arXiv:2411.01671v1` ("Gravitational reheating formulas and bounds in oscillating backgrounds"
by J. de Haro, L. Aresté Saló, and S. Pan), together with sharp certified brackets for Eqs. `(112)`,
`(113)`, and Table I (`n = 3, 4, 5, 6, 7`), under standard Lean axioms:

* Section III.A (`main.tex:578–583, 628–636`): `n = 3` and `n → ∞` numerical `Θ₁` and `T_reh^max`
  estimates at `λ = 5 × 10⁻¹¹`, `H_END = 9 × 10⁻⁷ M_pl` or `10⁻⁶ M_pl`, and `H_* = 4 × 10⁻⁶ M_pl`.
* Section III.B (`main.tex:682`) & Section IV.A (`main.tex:936`): `α`-attractor `λ` numerical
  prefactor at `N_* = 55`, and `n = 3` T-model end-of-inflation field `φ_END` and `√V_END`.
* Section V Eqs. `(112)`–`(113)` (`main.tex:1165, 1173`): exact prefactors
  `3 / (16 √2 π λ) ∈ (8.43 × 10⁸, 8.45 × 10⁸)` and
  `reheatingTempPrefactor gRehSM * (λ / 2)^(1/4) ∈ (1.207 × 10⁻³, 1.211 × 10⁻³)`.
* Section V Table I (`main.tex:1076–1116, 1182–1185`): sharp certified prefactor brackets `c_n`,
  mass-`10⁻⁷ M_pl` upper-bound brackets, strict monotonicity `T_3 < T_4 < T_5 < T_6 < T_7`, BBN
  lower thresholds `T_reh^max > 5 × 10⁻²² M_pl`, and explicit separation from Table I's rounded
  prefactors `(10⁴, 2 × 10³, 6 × 10², 4 × 10², 2 × 10²)` resulting from Erratum 4 (`main.tex:1180`).

## Source correspondence

* `main.tex` (`arXiv:2411.01671v1`), Sections III.A–B, IV.A, and V
  (`main.tex:578–583, 628–636, 682, 936, 1076–1116, 1164–1185`).

## Formalization notes

* Table I (`main.tex:1076–1116`) displays prefactors `(10⁴, 2 × 10³, 6 × 10², 4 × 10², 2 × 10²)`
  computed from the misprinted exponent `-n (n + 1) / (n - 1)` of Eq. `(113)` (`main.tex:1180`)
  rather than the exact `-n (n + 1) / (2 (n - 1))` (`bornTModelReheatingTempMax_eq`); the exact
  prefactors satisfy `c_3 < 4000 < 10⁴`, `c_4 < 730 < 2000`, `c_5 < 310 < 600`,
  `c_6 < 179 < 400`, and `c_7 < 120 < 200`.
-/

public section

namespace Papers.arxiv_2411_01671

/-! ### Private Rational-Power and Exponential Helpers -/

private lemma rpow_div_lt_of_pow_lt {x y : ℝ} {p q : ℕ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : 0 < q) (h : x ^ p < y ^ q) :
    x ^ ((p : ℝ) / q) < y := by
  have hpow : (x ^ ((p : ℝ) / q)) ^ q = x ^ p := by
    rw [← Real.rpow_natCast (x ^ ((p : ℝ) / q)) q, ← Real.rpow_mul hx,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne'), Real.rpow_natCast]
  have hlt : (x ^ ((p : ℝ) / q)) ^ q < y ^ q := hpow.symm ▸ h
  exact lt_of_pow_lt_pow_left₀ q hy hlt

private lemma lt_rpow_div_of_pow_lt {x y : ℝ} {p q : ℕ}
    (hy : 0 ≤ y) (hq : 0 < q) (h : x ^ q < y ^ p) :
    x < y ^ ((p : ℝ) / q) := by
  have hpow : (y ^ ((p : ℝ) / q)) ^ q = y ^ p := by
    rw [← Real.rpow_natCast (y ^ ((p : ℝ) / q)) q, ← Real.rpow_mul hy,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne'), Real.rpow_natCast]
  have hlt : x ^ q < (y ^ ((p : ℝ) / q)) ^ q := hpow.symm ▸ h
  exact lt_of_pow_lt_pow_left₀ q (Real.rpow_nonneg hy _) hlt

private lemma rpow_div_le_of_pow_le {x y : ℝ} {p q : ℕ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : 0 < q) (h : x ^ p ≤ y ^ q) :
    x ^ ((p : ℝ) / q) ≤ y := by
  have hpow : (x ^ ((p : ℝ) / q)) ^ q = x ^ p := by
    rw [← Real.rpow_natCast (x ^ ((p : ℝ) / q)) q, ← Real.rpow_mul hx,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne'), Real.rpow_natCast]
  have hle : (x ^ ((p : ℝ) / q)) ^ q ≤ y ^ q := hpow.symm ▸ h
  exact le_of_pow_le_pow_left₀ hq.ne' hy hle

private lemma le_rpow_div_of_pow_le {x y : ℝ} {p q : ℕ}
    (hy : 0 ≤ y) (hq : 0 < q) (h : x ^ q ≤ y ^ p) :
    x ≤ y ^ ((p : ℝ) / q) := by
  have hpow : (y ^ ((p : ℝ) / q)) ^ q = y ^ p := by
    rw [← Real.rpow_natCast (y ^ ((p : ℝ) / q)) q, ← Real.rpow_mul hy,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne'), Real.rpow_natCast]
  have hle : x ^ q ≤ (y ^ ((p : ℝ) / q)) ^ q := hpow.symm ▸ h
  exact le_of_pow_le_pow_left₀ hq.ne' (Real.rpow_nonneg hy _) hle

private lemma inv_rpow_div_bounds {x lo hi c_lo c_hi e : ℝ} {p q : ℕ}
    (hx_lo : lo < x) (hx_hi : x < hi) (hlo : 0 < lo) (hp : 0 < p) (hq : 0 < q)
    (he : e = -((p : ℝ) / q))
    (h1 : hi ^ p < (1 / c_lo) ^ q) (h2 : (1 / c_hi) ^ q < lo ^ p)
    (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi) :
    c_lo < x ^ e ∧ x ^ e < c_hi := by
  subst he
  have hx0 : 0 < x := lt_trans hlo hx_lo
  have hhi0 : 0 ≤ hi := (lt_trans hx0 hx_hi).le
  have hpq : (0 : ℝ) < (p : ℝ) / q := div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hq)
  have hxp_lt : x ^ ((p : ℝ) / q) < 1 / c_lo :=
    (Real.rpow_lt_rpow hx0.le hx_hi hpq).trans
      (rpow_div_lt_of_pow_lt hhi0 (by positivity) hq h1)
  have hxp_gt : 1 / c_hi < x ^ ((p : ℝ) / q) :=
    (lt_rpow_div_of_pow_lt hlo.le hq h2).trans
      (Real.rpow_lt_rpow hlo.le hx_lo hpq)
  have hneg : x ^ (-((p : ℝ) / q)) = (x ^ ((p : ℝ) / q))⁻¹ := Real.rpow_neg hx0.le _
  rw [hneg]
  constructor
  · rw [← inv_inv c_lo, inv_lt_inv₀ (inv_pos.mpr hc_lo) (Real.rpow_pos_of_pos hx0 _)]
    simpa [one_div] using hxp_lt
  · rw [inv_lt_comm₀ (Real.rpow_pos_of_pos hx0 _) hc_hi]
    simpa [one_div] using hxp_gt

private lemma exp_one_bounds_d4 : (2.7182 : ℝ) < Real.exp 1 ∧ Real.exp 1 < (2.7183 : ℝ) :=
  ⟨lt_trans (by norm_num) Real.exp_one_gt_d9, lt_trans Real.exp_one_lt_d9 (by norm_num)⟩

private lemma sqrt3_bounds_d5 : (1.73205 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < (1.73206 : ℝ) :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)⟩

private lemma exp_rpow_add_eq (p q : ℕ) (δ : ℝ) :
    Real.exp ((p : ℝ) / q + δ) = (Real.exp 1) ^ ((p : ℝ) / q) * Real.exp δ := by
  have hrp : (Real.exp 1) ^ ((p : ℝ) / q) = Real.exp ((p : ℝ) / q) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
  rw [Real.exp_add, hrp]

private lemma exp_lt_of_rpow_add {p q : ℕ} {δ a b c : ℝ}
    (hq : 0 < q) (hδ : δ < 1) (ha : 0 < a)
    (he : (2.7183 : ℝ) ^ p ≤ a ^ q) (hd : (1 - δ)⁻¹ ≤ b) (hab : a * b < c) :
    Real.exp ((p : ℝ) / q + δ) < c := by
  have he1 : Real.exp 1 < 2.7183 := exp_one_bounds_d4.2
  have h1 : (Real.exp 1) ^ ((p : ℝ) / q) ≤ a := by
    have hle : (Real.exp 1) ^ p ≤ (2.7183 : ℝ) ^ p :=
      pow_le_pow_left₀ (Real.exp_pos 1).le he1.le p
    exact rpow_div_le_of_pow_le (Real.exp_pos 1).le ha.le hq (hle.trans he)
  have h2 : Real.exp δ ≤ b := by
    have hsub : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
    have hinv : Real.exp δ ≤ (1 - δ)⁻¹ := by
      rw [← inv_inv (Real.exp δ), ← Real.exp_neg]
      exact inv_anti₀ (sub_pos.mpr hδ) hsub
    exact hinv.trans hd
  rw [exp_rpow_add_eq]
  exact (mul_le_mul h1 h2 (Real.exp_pos δ).le ha.le).trans_lt hab

private lemma lt_exp_of_rpow_add {p q : ℕ} {δ a b c : ℝ}
    (hq : 0 < q) (hb : 0 ≤ b)
    (he : a ^ q ≤ (2.7182 : ℝ) ^ p) (hd : b ≤ 1 + δ) (hc : c < a * b) :
    c < Real.exp ((p : ℝ) / q + δ) := by
  have he1 : (2.7182 : ℝ) < Real.exp 1 := exp_one_bounds_d4.1
  have h1 : a ≤ (Real.exp 1) ^ ((p : ℝ) / q) := by
    have hle : (2.7182 : ℝ) ^ p ≤ (Real.exp 1) ^ p :=
      pow_le_pow_left₀ (by norm_num) he1.le p
    exact le_rpow_div_of_pow_le (Real.exp_pos 1).le hq (he.trans hle)
  have h2 : b ≤ Real.exp δ := hd.trans (by linarith [Real.add_one_le_exp δ])
  rw [exp_rpow_add_eq]
  exact hc.trans_le (mul_le_mul h1 h2 hb (Real.rpow_nonneg (Real.exp_pos 1).le _))

private lemma one_sub_bornTModelRatio_bounds {n : ℝ} {lo hi : ℝ}
    (hn : 1 ≤ n) (hden : 0 < 4 * n ^ 2 - 3)
    (hlo : lo * (4 * n ^ 2 - 3) < (4 * n ^ 2 - 3) - (2 * 1.73206 * n - 3))
    (hhi : (4 * n ^ 2 - 3) - (2 * 1.73205 * n - 3) < hi * (4 * n ^ 2 - 3)) :
    lo < 1 - bornTModelRatio n ∧ 1 - bornTModelRatio n < hi := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt3_bounds_d5
  have hn0 : 0 < n := by linarith
  rw [bornTModelRatio_apply]
  have hnum_lo : 2 * 1.73205 * n - 3 < 2 * Real.sqrt 3 * n - 3 := by nlinarith
  have hnum_hi : 2 * Real.sqrt 3 * n - 3 < 2 * 1.73206 * n - 3 := by nlinarith
  constructor
  · have h1 : (2 * Real.sqrt 3 * n - 3) / (4 * n ^ 2 - 3) < 1 - lo :=
      (div_lt_iff₀ hden).mpr (by linarith)
    linarith
  · have h2 : 1 - hi < (2 * Real.sqrt 3 * n - 3) / (4 * n ^ 2 - 3) :=
      (lt_div_iff₀ hden).mpr (by linarith)
    linarith

private lemma inv_bornTModelRatio_bounds {n : ℝ} {lo hi : ℝ}
    (hn : 1 ≤ n) (hlo_nn : 0 ≤ lo)
    (hlo : lo * (2 * 1.73206 * n - 3) < 4 * n ^ 2 - 3)
    (hhi : 4 * n ^ 2 - 3 < hi * (2 * 1.73205 * n - 3)) :
    lo < 1 / bornTModelRatio n ∧ 1 / bornTModelRatio n < hi := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt3_bounds_d5
  have hn0 : 0 < n := by linarith
  have hden_lo : 0 < 2 * 1.73205 * n - 3 := by nlinarith
  have hden_act : 0 < 2 * Real.sqrt 3 * n - 3 := by nlinarith
  have hden_hi : 0 < 2 * 1.73206 * n - 3 := by nlinarith
  rw [← bornTModelRatio_inv_eq]
  constructor
  · rw [lt_div_iff₀ hden_act]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by nlinarith) hlo_nn) hlo
  · rw [div_lt_iff₀ hden_act]
    have hhi0 : 0 < hi := by
      have : 0 < 4 * n ^ 2 - 3 := by nlinarith
      nlinarith
    exact lt_of_lt_of_le hhi (mul_le_mul_of_nonneg_left (by nlinarith) hhi0.le)

/-! ### Sections III.A–III.B and IV.A Remaining Numerical Estimates -/

/-- Numerical estimates from `main.tex:578–583` (`n = 3`, `λ = 5 × 10⁻¹¹`,
`H_END = 9 × 10⁻⁷ M_pl`): `H_* = √(λ / 3) M_pl ∈ (4.08 × 10⁻⁶, 4.09 × 10⁻⁶) M_pl`,
`Θ₁ = ⟨ρ_END⟩ / (3 H_END² M_pl²) ∈ (4.11 × 10¹¹, 4.12 × 10¹¹) ⟨ρ_END⟩ / M_pl⁴`, and
`T_reh^max(3)` evaluated at `Θ₁ = 4 × 10¹¹ ⟨ρ_END⟩ / M_pl⁴` lies in
`(2.5 × 10⁵, 2.6 × 10⁵) ⟨ρ_END⟩^(3/4) / M_pl²`. -/
theorem section3_n3_numerical_estimates {Mpl ρ_END : ℝ} (hM : 0 < Mpl) (hρ : 0 < ρ_END) :
    let H_star := Real.sqrt (5 * (10 : ℝ) ^ (-11 : ℝ) / 3) * Mpl
    let H_end := 9 * (10 : ℝ) ^ (-7 : ℝ) * Mpl
    let Θ₁ := ρ_END / (3 * H_end ^ 2 * Mpl ^ 2)
    ((4.08 * (10 : ℝ) ^ (-6 : ℝ)) * Mpl < H_star ∧
      H_star < (4.09 * (10 : ℝ) ^ (-6 : ℝ)) * Mpl) ∧
    ((4.11 * (10 : ℝ) ^ (11 : ℕ)) * (ρ_END / Mpl ^ 4) < Θ₁ ∧
      Θ₁ < (4.12 * (10 : ℝ) ^ (11 : ℕ)) * (ρ_END / Mpl ^ 4)) ∧
    ((2.5 * (10 : ℝ) ^ (5 : ℕ)) * (ρ_END ^ ((3 : ℝ) / 4) / Mpl ^ 2) <
        reheatingTempMax gRehSM (4 * (10 : ℝ) ^ (11 : ℕ) * (ρ_END / Mpl ^ 4)) H_end Mpl 3 ∧
      reheatingTempMax gRehSM (4 * (10 : ℝ) ^ (11 : ℕ) * (ρ_END / Mpl ^ 4)) H_end Mpl 3 <
        (2.6 * (10 : ℝ) ^ (5 : ℕ)) * (ρ_END ^ ((3 : ℝ) / 4) / Mpl ^ 2)) := by
  intro H_star H_end Θ₁
  have hs_lo : (4.08 * (10 : ℝ) ^ (-6 : ℝ)) < Real.sqrt (5 * (10 : ℝ) ^ (-11 : ℝ) / 3) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs_hi : Real.sqrt (5 * (10 : ℝ) ^ (-11 : ℝ) / 3) < (4.09 * (10 : ℝ) ^ (-6 : ℝ)) :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hΘ_eq : Θ₁ = (1 / (3 * (9 * (10 : ℝ) ^ (-7 : ℝ)) ^ 2)) * (ρ_END / Mpl ^ 4) := by
    dsimp only [Θ₁, H_end]
    field_simp [hM.ne']
  have hΘc_lo : (4.11 * (10 : ℝ) ^ (11 : ℕ)) < 1 / (3 * (9 * (10 : ℝ) ^ (-7 : ℝ)) ^ 2) := by
    norm_num
  have hΘc_hi : 1 / (3 * (9 * (10 : ℝ) ^ (-7 : ℝ)) ^ 2) < (4.12 * (10 : ℝ) ^ (11 : ℕ)) := by
    norm_num
  have hratio_pos : 0 < ρ_END / Mpl ^ 4 := by positivity
  have hT_eq :
      reheatingTempMax gRehSM (4 * (10 : ℝ) ^ (11 : ℕ) * (ρ_END / Mpl ^ 4)) H_end Mpl 3 =
        reheatingTempPrefactor gRehSM * (4 * (10 : ℝ) ^ (11 : ℕ)) ^ ((3 : ℝ) / 4) *
          Real.sqrt (9 * (10 : ℝ) ^ (-7 : ℝ)) * (ρ_END ^ ((3 : ℝ) / 4) / Mpl ^ 2) := by
    rw [reheatingTempMax_apply, show (3 : ℝ) / (2 * (3 - 1)) = 3 / 4 by norm_num,
      Real.mul_rpow (by positivity) hratio_pos.le,
      Real.div_rpow hρ.le (pow_nonneg hM.le 4),
      ← Real.rpow_natCast Mpl 4, ← Real.rpow_mul hM.le,
      show ((4 : ℕ) : ℝ) * ((3 : ℝ) / 4) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    dsimp only [H_end]
    rw [show 9 * (10 : ℝ) ^ (-7 : ℝ) * Mpl * Mpl = 9 * (10 : ℝ) ^ (-7 : ℝ) * Mpl ^ 2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq hM.le]
    field_simp [hM.ne']
  have hc411_lo : (5.028 * (10 : ℝ) ^ (8 : ℕ)) < (4 * (10 : ℝ) ^ (11 : ℕ)) ^ ((3 : ℝ) / 4) :=
    lt_rpow_div_of_pow_lt (p := 3) (q := 4) (by positivity) (by norm_num) (by norm_num)
  have hc411_hi : (4 * (10 : ℝ) ^ (11 : ℕ)) ^ ((3 : ℝ) / 4) < (5.030 * (10 : ℝ) ^ (8 : ℕ)) :=
    rpow_div_lt_of_pow_lt (p := 3) (q := 4) (by positivity) (by positivity) (by norm_num)
      (by norm_num)
  have hsqrt9_lo : (9.486 * (10 : ℝ) ^ (-4 : ℝ)) < Real.sqrt (9 * (10 : ℝ) ^ (-7 : ℝ)) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hsqrt9_hi : Real.sqrt (9 * (10 : ℝ) ^ (-7 : ℝ)) < (9.487 * (10 : ℝ) ^ (-4 : ℝ)) :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hpre_lo := reheatingTempPrefactor_gRehSM_gt_54
  have hpre_hi := reheatingTempPrefactor_gRehSM_lt_541
  have hfac_pos : 0 < ρ_END ^ ((3 : ℝ) / 4) / Mpl ^ 2 := by positivity
  refine ⟨⟨mul_lt_mul_of_pos_right hs_lo hM, mul_lt_mul_of_pos_right hs_hi hM⟩, ?_, ?_⟩
  · rw [hΘ_eq]
    exact ⟨mul_lt_mul_of_pos_right hΘc_lo hratio_pos, mul_lt_mul_of_pos_right hΘc_hi hratio_pos⟩
  · rw [hT_eq]
    constructor
    · calc (2.5 * (10 : ℝ) ^ (5 : ℕ)) * (ρ_END ^ ((3 : ℝ) / 4) / Mpl ^ 2)
          < ((0.54 : ℝ) * (5.028 * (10 : ℝ) ^ (8 : ℕ)) * (9.486 * (10 : ℝ) ^ (-4 : ℝ))) *
              (ρ_END ^ ((3 : ℝ) / 4) / Mpl ^ 2) := by
            have hnum : (2.5 * (10 : ℝ) ^ (5 : ℕ)) <
                (0.54 : ℝ) * (5.028 * (10 : ℝ) ^ (8 : ℕ)) * (9.486 * (10 : ℝ) ^ (-4 : ℝ)) := by
              norm_num
            exact mul_lt_mul_of_pos_right hnum hfac_pos
        _ < _ := by gcongr
    · calc reheatingTempPrefactor gRehSM * (4 * (10 : ℝ) ^ (11 : ℕ)) ^ ((3 : ℝ) / 4) *
            Real.sqrt (9 * (10 : ℝ) ^ (-7 : ℝ)) * (ρ_END ^ ((3 : ℝ) / 4) / Mpl ^ 2)
          < ((0.541 : ℝ) * (5.030 * (10 : ℝ) ^ (8 : ℕ)) * (9.487 * (10 : ℝ) ^ (-4 : ℝ))) *
              (ρ_END ^ ((3 : ℝ) / 4) / Mpl ^ 2) := by gcongr
        _ < (2.6 * (10 : ℝ) ^ (5 : ℕ)) * (ρ_END ^ ((3 : ℝ) / 4) / Mpl ^ 2) := by
            have hnum : (0.541 : ℝ) * (5.030 * (10 : ℝ) ^ (8 : ℕ)) *
                (9.487 * (10 : ℝ) ^ (-4 : ℝ)) < (2.6 * (10 : ℝ) ^ (5 : ℕ)) := by norm_num
            exact mul_lt_mul_of_pos_right hnum hfac_pos

/-- Stiff-matter (`n → ∞`) Ema–Chung–Kolb intermediate `Θ₁` estimates from `main.tex:628–636`
(`H_END = 10⁻⁶ M_pl`, `H_* = 4 × 10⁻⁶ M_pl`): `10¹² / 3 ∈ (3.33 × 10¹¹, 3.34 × 10¹¹)`,
and substituting `⟨ρ_END⟩ = 2 × 10¹⁸ H_*³ m_χ (m_χ / M_pl)⁴` gives
`(4.26 × 10¹³, 4.27 × 10¹³) (m_χ / M_pl)⁵`. -/
theorem section3_infty_thetaOne_estimates {Mpl ρ_END mχ : ℝ}
    (hM : 0 < Mpl) (hρ : 0 < ρ_END) (hm : 0 < mχ) :
    let H_end := (10 : ℝ) ^ (-6 : ℝ) * Mpl
    let H_star := 4 * (10 : ℝ) ^ (-6 : ℝ) * Mpl
    let ρ_ema := 2 * (10 : ℝ) ^ (18 : ℕ) * H_star ^ 3 * mχ * (mχ / Mpl) ^ 4
    ((3.33 * (10 : ℝ) ^ (11 : ℕ)) * (ρ_END / Mpl ^ 4) < ρ_END / (3 * H_end ^ 2 * Mpl ^ 2) ∧
      ρ_END / (3 * H_end ^ 2 * Mpl ^ 2) < (3.34 * (10 : ℝ) ^ (11 : ℕ)) * (ρ_END / Mpl ^ 4)) ∧
    ((4.26 * (10 : ℝ) ^ (13 : ℕ)) * (mχ / Mpl) ^ 5 < ρ_ema / (3 * H_end ^ 2 * Mpl ^ 2) ∧
      ρ_ema / (3 * H_end ^ 2 * Mpl ^ 2) < (4.27 * (10 : ℝ) ^ (13 : ℕ)) * (mχ / Mpl) ^ 5) := by
  intro H_end H_star ρ_ema
  have h1 : ρ_END / (3 * H_end ^ 2 * Mpl ^ 2) =
      (1 / (3 * (10 : ℝ) ^ (-12 : ℝ))) * (ρ_END / Mpl ^ 4) := by
    dsimp only [H_end]
    have hc : ((10 : ℝ) ^ (-6 : ℝ)) ^ 2 = (10 : ℝ) ^ (-12 : ℝ) := by norm_num
    rw [mul_pow, ← hc]
    field_simp [hM.ne']
  have h2 : ρ_ema / (3 * H_end ^ 2 * Mpl ^ 2) =
      (2 * (10 : ℝ) ^ (18 : ℕ) * (4 * (10 : ℝ) ^ (-6 : ℝ)) ^ 3 /
        (3 * (10 : ℝ) ^ (-12 : ℝ))) * (mχ / Mpl) ^ 5 := by
    dsimp only [ρ_ema, H_star, H_end]
    have hc : ((10 : ℝ) ^ (-6 : ℝ)) ^ 2 = (10 : ℝ) ^ (-12 : ℝ) := by norm_num
    rw [mul_pow, ← hc]
    field_simp [hM.ne']
  have hr1 : 0 < ρ_END / Mpl ^ 4 := by positivity
  have hr2 : 0 < (mχ / Mpl) ^ 5 := by positivity
  have hc1_lo : (3.33 * (10 : ℝ) ^ (11 : ℕ)) < 1 / (3 * (10 : ℝ) ^ (-12 : ℝ)) := by norm_num
  have hc1_hi : 1 / (3 * (10 : ℝ) ^ (-12 : ℝ)) < (3.34 * (10 : ℝ) ^ (11 : ℕ)) := by norm_num
  have hc2_lo : (4.26 * (10 : ℝ) ^ (13 : ℕ)) <
      2 * (10 : ℝ) ^ (18 : ℕ) * (4 * (10 : ℝ) ^ (-6 : ℝ)) ^ 3 /
        (3 * (10 : ℝ) ^ (-12 : ℝ)) := by norm_num
  have hc2_hi :
      2 * (10 : ℝ) ^ (18 : ℕ) * (4 * (10 : ℝ) ^ (-6 : ℝ)) ^ 3 /
        (3 * (10 : ℝ) ^ (-12 : ℝ)) < (4.27 * (10 : ℝ) ^ (13 : ℕ)) := by norm_num
  rw [h1, h2]
  exact ⟨⟨mul_lt_mul_of_pos_right hc1_lo hr1, mul_lt_mul_of_pos_right hc1_hi hr1⟩,
    ⟨mul_lt_mul_of_pos_right hc2_lo hr2, mul_lt_mul_of_pos_right hc2_hi hr2⟩⟩

/-- `α`-attractor `λ` numerical estimate at `N_* = 55` from `main.tex:682`:
`1.17 × 10⁻¹⁰ * 6⁻ⁿ < 36 π² / (6ⁿ · 55²) × 10⁻⁹ < 1.18 × 10⁻¹⁰ * 6⁻ⁿ`. -/
theorem alphaAttractor_lambda_estimate (n : ℕ) :
    (1.17 * (10 : ℝ) ^ (-10 : ℝ)) * (6 : ℝ)⁻¹ ^ n <
        36 * Real.pi ^ 2 / ((6 : ℝ) ^ n * (55 : ℝ) ^ 2) * (10 : ℝ) ^ (-9 : ℝ) ∧
      36 * Real.pi ^ 2 / ((6 : ℝ) ^ n * (55 : ℝ) ^ 2) * (10 : ℝ) ^ (-9 : ℝ) <
        (1.18 * (10 : ℝ) ^ (-10 : ℝ)) * (6 : ℝ)⁻¹ ^ n := by
  have heq : 36 * Real.pi ^ 2 / ((6 : ℝ) ^ n * (55 : ℝ) ^ 2) * (10 : ℝ) ^ (-9 : ℝ) =
      (36 * Real.pi ^ 2 / (55 : ℝ) ^ 2 * (10 : ℝ) ^ (-9 : ℝ)) * (6 : ℝ)⁻¹ ^ n := by
    rw [inv_pow]; ring
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi2_lo : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hpi2_hi : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
  have hc_lo : (1.17 * (10 : ℝ) ^ (-10 : ℝ)) <
      36 * Real.pi ^ 2 / (55 : ℝ) ^ 2 * (10 : ℝ) ^ (-9 : ℝ) := by
    calc (1.17 * (10 : ℝ) ^ (-10 : ℝ))
        < 36 * (3.1415 : ℝ) ^ 2 / (55 : ℝ) ^ 2 * (10 : ℝ) ^ (-9 : ℝ) := by norm_num
      _ < _ := by gcongr
  have hc_hi : 36 * Real.pi ^ 2 / (55 : ℝ) ^ 2 * (10 : ℝ) ^ (-9 : ℝ) <
      (1.18 * (10 : ℝ) ^ (-10 : ℝ)) := by
    calc _ < 36 * (3.1416 : ℝ) ^ 2 / (55 : ℝ) ^ 2 * (10 : ℝ) ^ (-9 : ℝ) := by gcongr
      _ < (1.18 * (10 : ℝ) ^ (-10 : ℝ)) := by norm_num
  have h6_pos : (0 : ℝ) < (6 : ℝ)⁻¹ ^ n := by positivity
  rw [heq]
  exact ⟨mul_lt_mul_of_pos_right hc_lo h6_pos, mul_lt_mul_of_pos_right hc_hi h6_pos⟩

/-- Exact `log (1 / bornTModelRatio 3)` bounds `1.49 < log (1 / bornTModelRatio 3) < 1.50`. -/
lemma log_one_div_bornTModelRatio_three_bounds :
    (1.49 : ℝ) < Real.log (1 / bornTModelRatio 3) ∧
      Real.log (1 / bornTModelRatio 3) < (1.50 : ℝ) := by
  have hinv := inv_bornTModelRatio_bounds (n := 3) (lo := 4.464) (hi := 4.465)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr_pos : 0 < 1 / bornTModelRatio 3 := by linarith [hinv.1]
  constructor
  · rw [Real.lt_log_iff_exp_lt hr_pos]
    have hexp_lt : Real.exp ((3 : ℕ) / (2 : ℕ) + (-1 / 100 : ℝ)) < (4.464 : ℝ) :=
      exp_lt_of_rpow_add (p := 3) (q := 2) (δ := -1 / 100) (a := 4.482) (b := 100 / 101)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact lt_trans (by convert hexp_lt using 2; norm_num) hinv.1
  · rw [Real.log_lt_iff_lt_exp hr_pos]
    have hlt_exp : (4.465 : ℝ) < Real.exp ((3 : ℕ) / (2 : ℕ) + (0 : ℝ)) :=
      lt_exp_of_rpow_add (p := 3) (q := 2) (δ := 0) (a := 4.481) (b := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact lt_trans hinv.2 (by convert hlt_exp using 2; norm_num)

/-- Section IV.A (`main.tex:936`) `n = 3`, `λ = 5 × 10⁻¹¹` end-of-inflation field value and
velocity estimates: `1.82 M_pl < φ_END < 1.84 M_pl` and
`3.28 × 10⁻⁶ M_pl² < √(V_3(φ_END)) < 3.33 × 10⁻⁶ M_pl²`. -/
theorem section42_n3_phi_and_vel_estimates {Mpl : ℝ} (hM : 0 < Mpl) :
    let lam : ℝ := 5 * (10 : ℝ) ^ (-11 : ℝ)
    let φ_end : ℝ := -Real.sqrt (3 / 2) * Real.log (bornTModelRatio 3) * Mpl
    let vel : ℝ := Real.sqrt (tModelPotential lam Mpl 3 φ_end)
    ((1.82 : ℝ) * Mpl < φ_end ∧ φ_end < (1.84 : ℝ) * Mpl) ∧
      ((3.28 * (10 : ℝ) ^ (-6 : ℝ)) * Mpl ^ 2 < vel ∧
        vel < (3.33 * (10 : ℝ) ^ (-6 : ℝ)) * Mpl ^ 2) := by
  intro lam φ_end vel
  obtain ⟨hr0, _⟩ := one_sub_bornTModelRatio_mem_Ioo (n := 3) (by norm_num)
  have hr_pos : 0 < bornTModelRatio 3 := by linarith
  have hs32_lo : (1.224 : ℝ) < Real.sqrt (3 / 2) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs32_hi : Real.sqrt (3 / 2) < (1.225 : ℝ) :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  obtain ⟨hlog_lo, hlog_hi⟩ := log_one_div_bornTModelRatio_three_bounds
  have hφ_eq : φ_end = Real.sqrt (3 / 2) * Real.log (1 / bornTModelRatio 3) * Mpl := by
    dsimp only [φ_end]
    rw [one_div, Real.log_inv]; ring
  have hsq : Real.sqrt (2 / 3) * Real.sqrt (3 / 2) = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have harg : -Real.sqrt (2 / 3) * φ_end / Mpl = Real.log (bornTModelRatio 3) := by
    dsimp only [φ_end]
    calc -Real.sqrt (2 / 3) * (-Real.sqrt (3 / 2) * Real.log (bornTModelRatio 3) * Mpl) / Mpl
        = (Real.sqrt (2 / 3) * Real.sqrt (3 / 2)) * Real.log (bornTModelRatio 3) * (Mpl / Mpl) :=
          by ring
      _ = Real.log (bornTModelRatio 3) := by rw [hsq, div_self hM.ne']; ring
  have hV : tModelPotential lam Mpl 3 φ_end =
      lam * ((1 - bornTModelRatio 3) ^ 3 * Mpl ^ 2) ^ 2 := by
    rw [tModelPotential_apply, harg, Real.exp_log hr_pos]; ring
  have hvel_eq : vel = Real.sqrt lam * (1 - bornTModelRatio 3) ^ 3 * Mpl ^ 2 := by
    dsimp only [vel]
    rw [hV, Real.sqrt_mul (by dsimp only [lam]; positivity), Real.sqrt_sq (by positivity),
      mul_assoc]
  have hslam_lo : (7.071 * (10 : ℝ) ^ (-6 : ℝ)) < Real.sqrt lam :=
    (Real.lt_sqrt (by norm_num)).mpr (by dsimp only [lam]; norm_num)
  have hslam_hi : Real.sqrt lam < (7.072 * (10 : ℝ) ^ (-6 : ℝ)) :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by dsimp only [lam]; norm_num)
  have h1r := one_sub_bornTModelRatio_bounds (n := 3) (lo := 0.7759) (hi := 0.7760)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1r3_lo : (0.7759 : ℝ) ^ 3 < (1 - bornTModelRatio 3) ^ 3 :=
    pow_lt_pow_left₀ h1r.1 (by norm_num) (by norm_num)
  have h1r3_hi : (1 - bornTModelRatio 3) ^ 3 < (0.7760 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ h1r.2 hr0.le (by norm_num)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hφ_eq]
    calc (1.82 : ℝ) * Mpl < (1.224 : ℝ) * (1.49 : ℝ) * Mpl := by nlinarith
      _ < _ := by gcongr
  · rw [hφ_eq]
    calc _ < (1.225 : ℝ) * (1.50 : ℝ) * Mpl := by gcongr
      _ < (1.84 : ℝ) * Mpl := by nlinarith
  · rw [hvel_eq]
    calc (3.28 * (10 : ℝ) ^ (-6 : ℝ)) * Mpl ^ 2
        < (7.071 * (10 : ℝ) ^ (-6 : ℝ)) * (0.7759 : ℝ) ^ 3 * Mpl ^ 2 := by
          have hc : (3.28 * (10 : ℝ) ^ (-6 : ℝ)) <
              (7.071 * (10 : ℝ) ^ (-6 : ℝ)) * (0.7759 : ℝ) ^ 3 := by norm_num
          nlinarith [sq_pos_of_pos hM]
      _ < _ := by gcongr
  · rw [hvel_eq]
    calc _ < (7.072 * (10 : ℝ) ^ (-6 : ℝ)) * (0.7760 : ℝ) ^ 3 * Mpl ^ 2 := by gcongr
      _ < (3.33 * (10 : ℝ) ^ (-6 : ℝ)) * Mpl ^ 2 := by
          have hc : (7.072 * (10 : ℝ) ^ (-6 : ℝ)) * (0.7760 : ℝ) ^ 3 <
              (3.33 * (10 : ℝ) ^ (-6 : ℝ)) := by norm_num
          nlinarith [sq_pos_of_pos hM]

/-! ### Section V Eqs. (112)–(113) Prefactors and `log (1 / bornTModelRatio n)` Bounds -/

/-- Exact Eq. `(112)` (`main.tex:1165`) dimensionless prefactor bracket at `λ = 5 × 10⁻¹¹`:
`8.435 × 10⁸ < 3 / (16 √2 π λ) < 8.445 × 10⁸` (explaining `~ 10⁹`). -/
theorem eq112_prefactor_bounds :
    (8.435 * (10 : ℝ) ^ (8 : ℕ)) < 3 / (16 * Real.sqrt 2 * Real.pi * (5 * (10 : ℝ) ^ (-11 : ℝ))) ∧
      3 / (16 * Real.sqrt 2 * Real.pi * (5 * (10 : ℝ) ^ (-11 : ℝ))) <
        (8.445 * (10 : ℝ) ^ (8 : ℕ)) := by
  have hs2_lo : (1.4142 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs2_hi : Real.sqrt 2 < (1.4143 : ℝ) := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hden_pos : 0 < 16 * Real.sqrt 2 * Real.pi * (5 * (10 : ℝ) ^ (-11 : ℝ)) := by positivity
  have hden_lo : 16 * (1.4142 : ℝ) * (3.1415 : ℝ) * (5 * (10 : ℝ) ^ (-11 : ℝ)) <
      16 * Real.sqrt 2 * Real.pi * (5 * (10 : ℝ) ^ (-11 : ℝ)) := by gcongr
  have hden_hi : 16 * Real.sqrt 2 * Real.pi * (5 * (10 : ℝ) ^ (-11 : ℝ)) <
      16 * (1.4143 : ℝ) * (3.1416 : ℝ) * (5 * (10 : ℝ) ^ (-11 : ℝ)) := by gcongr
  constructor
  · rw [lt_div_iff₀ hden_pos]
    have hc : (8.435 * (10 : ℝ) ^ (8 : ℕ)) *
        (16 * (1.4143 : ℝ) * (3.1416 : ℝ) * (5 * (10 : ℝ) ^ (-11 : ℝ))) < 3 := by norm_num
    nlinarith
  · rw [div_lt_iff₀ hden_pos]
    have hc : (3 : ℝ) < (8.445 * (10 : ℝ) ^ (8 : ℕ)) *
        (16 * (1.4142 : ℝ) * (3.1415 : ℝ) * (5 * (10 : ℝ) ^ (-11 : ℝ))) := by norm_num
    nlinarith

/-- Exact Eq. `(113)` (`main.tex:1173`) leading prefactor bracket at `λ = 5 × 10⁻¹¹`:
`1.207 × 10⁻³ < reheatingTempPrefactor gRehSM * (λ / 2)^(1/4) < 1.2103 × 10⁻³`
(vs the rounded `4 × 10^(-7/2) > 1.264 × 10⁻³`). -/
theorem eq113_prefactor_bounds :
    (1.207 * (10 : ℝ) ^ (-3 : ℝ)) <
        reheatingTempPrefactor gRehSM * ((5 * (10 : ℝ) ^ (-11 : ℝ) / 2) ^ ((1 : ℝ) / 4)) ∧
      reheatingTempPrefactor gRehSM * ((5 * (10 : ℝ) ^ (-11 : ℝ) / 2) ^ ((1 : ℝ) / 4)) <
        (1.2103 * (10 : ℝ) ^ (-3 : ℝ)) := by
  have hlam_lo : (2.236 * (10 : ℝ) ^ (-3 : ℝ)) <
      (5 * (10 : ℝ) ^ (-11 : ℝ) / 2) ^ ((1 : ℝ) / 4) := by
    simpa using lt_rpow_div_of_pow_lt (x := 2.236 * (10 : ℝ) ^ (-3 : ℝ))
      (y := 5 * (10 : ℝ) ^ (-11 : ℝ) / 2) (p := 1) (q := 4)
      (by norm_num) (by norm_num) (by norm_num)
  have hlam_hi : (5 * (10 : ℝ) ^ (-11 : ℝ) / 2) ^ ((1 : ℝ) / 4) <
      (2.237 * (10 : ℝ) ^ (-3 : ℝ)) := by
    simpa using rpow_div_lt_of_pow_lt (x := 5 * (10 : ℝ) ^ (-11 : ℝ) / 2)
      (y := 2.237 * (10 : ℝ) ^ (-3 : ℝ)) (p := 1) (q := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpre_lo := reheatingTempPrefactor_gRehSM_gt_54
  have hpre_hi := reheatingTempPrefactor_gRehSM_lt_541
  have hpre_nn := (reheatingTempPrefactor_pos gRehSM_pos).le
  constructor
  · calc (1.207 * (10 : ℝ) ^ (-3 : ℝ))
        < (0.54 : ℝ) * (2.236 * (10 : ℝ) ^ (-3 : ℝ)) := by norm_num
      _ < _ := by gcongr
  · calc _ < (0.541 : ℝ) * (2.237 * (10 : ℝ) ^ (-3 : ℝ)) := by gcongr
      _ < (1.2103 * (10 : ℝ) ^ (-3 : ℝ)) := by norm_num

private lemma log_bornTModelRatio_n4 :
    (103 / 60 : ℝ) < Real.log (1 / bornTModelRatio 4) ∧
      Real.log (1 / bornTModelRatio 4) < (1.73 : ℝ) := by
  have hinv := inv_bornTModelRatio_bounds (n := 4) (lo := 5.618) (hi := 5.619)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr_pos : 0 < 1 / bornTModelRatio 4 := by linarith [hinv.1]
  constructor
  · rw [Real.lt_log_iff_exp_lt hr_pos]
    have h : Real.exp ((7 : ℕ) / (4 : ℕ) + (-1 / 30 : ℝ)) < (5.618 : ℝ) :=
      exp_lt_of_rpow_add (p := 7) (q := 4) (δ := -1 / 30) (a := 5.755) (b := 30 / 31)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact lt_trans (by convert h using 2; norm_num) hinv.1
  · rw [Real.log_lt_iff_lt_exp hr_pos]
    have h : (5.619 : ℝ) < Real.exp ((7 : ℕ) / (4 : ℕ) + (-1 / 50 : ℝ)) :=
      lt_exp_of_rpow_add (p := 7) (q := 4) (δ := -1 / 50) (a := 5.754) (b := 49 / 50)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact lt_trans hinv.2 (by convert h using 2; norm_num)

private lemma log_bornTModelRatio_n5 :
    (1.90 : ℝ) < Real.log (1 / bornTModelRatio 5) ∧
      Real.log (1 / bornTModelRatio 5) < (29 / 15 : ℝ) := by
  have hinv := inv_bornTModelRatio_bounds (n := 5) (lo := 6.773) (hi := 6.774)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr_pos : 0 < 1 / bornTModelRatio 5 := by linarith [hinv.1]
  constructor
  · rw [Real.lt_log_iff_exp_lt hr_pos]
    have h : Real.exp ((2 : ℕ) / (1 : ℕ) + (-1 / 10 : ℝ)) < (6.773 : ℝ) :=
      exp_lt_of_rpow_add (p := 2) (q := 1) (δ := -1 / 10) (a := 7.390) (b := 10 / 11)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact lt_trans (by convert h using 2; norm_num) hinv.1
  · rw [Real.log_lt_iff_lt_exp hr_pos]
    have h : (6.774 : ℝ) < Real.exp ((2 : ℕ) / (1 : ℕ) + (-1 / 15 : ℝ)) :=
      lt_exp_of_rpow_add (p := 2) (q := 1) (δ := -1 / 15) (a := 7.388) (b := 14 / 15)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact lt_trans hinv.2 (by convert h using 2; norm_num)

private lemma log_bornTModelRatio_n6 :
    (31 / 15 : ℝ) < Real.log (1 / bornTModelRatio 6) ∧
      Real.log (1 / bornTModelRatio 6) < (23 / 11 : ℝ) := by
  have hinv := inv_bornTModelRatio_bounds (n := 6) (lo := 7.928) (hi := 7.929)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr_pos : 0 < 1 / bornTModelRatio 6 := by linarith [hinv.1]
  constructor
  · rw [Real.lt_log_iff_exp_lt hr_pos]
    have h : Real.exp ((2 : ℕ) / (1 : ℕ) + (1 / 15 : ℝ)) < (7.928 : ℝ) :=
      exp_lt_of_rpow_add (p := 2) (q := 1) (δ := 1 / 15) (a := 7.390) (b := 15 / 14)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact lt_trans (by convert h using 2; norm_num) hinv.1
  · rw [Real.log_lt_iff_lt_exp hr_pos]
    have h : (7.929 : ℝ) < Real.exp ((2 : ℕ) / (1 : ℕ) + (1 / 11 : ℝ)) :=
      lt_exp_of_rpow_add (p := 2) (q := 1) (δ := 1 / 11) (a := 7.388) (b := 12 / 11)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact lt_trans hinv.2 (by convert h using 2; norm_num)

private lemma log_bornTModelRatio_n7 :
    (2.20 : ℝ) < Real.log (1 / bornTModelRatio 7) ∧
      Real.log (1 / bornTModelRatio 7) < (2.21 : ℝ) := by
  have hinv := inv_bornTModelRatio_bounds (n := 7) (lo := 9.082) (hi := 9.083)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr_pos : 0 < 1 / bornTModelRatio 7 := by linarith [hinv.1]
  constructor
  · rw [Real.lt_log_iff_exp_lt hr_pos]
    have h : Real.exp ((9 : ℕ) / (4 : ℕ) + (-1 / 20 : ℝ)) < (9.082 : ℝ) :=
      exp_lt_of_rpow_add (p := 9) (q := 4) (δ := -1 / 20) (a := 9.488) (b := 20 / 21)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact lt_trans (by convert h using 2; norm_num) hinv.1
  · rw [Real.log_lt_iff_lt_exp hr_pos]
    have h : (9.083 : ℝ) < Real.exp ((9 : ℕ) / (4 : ℕ) + (-1 / 25 : ℝ)) :=
      lt_exp_of_rpow_add (p := 9) (q := 4) (δ := -1 / 25) (a := 9.487) (b := 24 / 25)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact lt_trans hinv.2 (by convert h using 2; norm_num)

/-! ### Section V Table I (`n = 3..7`) Exact Born Reheating Prefactors and Bounds -/

/-- Exact Born `n`-model reheating coefficient `c_n` at `λ = 5 × 10⁻¹¹` (`main.tex:1172–1181`),
so that `reheatingTempMax gRehSM (bornTModelThetaOneExact 5e-11 mχ M_pl n) H_END_n M_pl n =
bornTableCoeff n * (mχ / M_pl)^(2n/(n-1)) * M_pl`. -/
@[expose] noncomputable def bornTableCoeff (n : ℝ) : ℝ :=
  let r := bornTModelRatio n
  let C₀ := 3 / (16 * Real.sqrt 2 * Real.pi * (5 * (10 : ℝ) ^ (-11 : ℝ)))
  reheatingTempPrefactor gRehSM * C₀ ^ (n / (2 * (n - 1))) *
    ((5 * (10 : ℝ) ^ (-11 : ℝ) / 2) ^ ((1 : ℝ) / 4)) * (1 / (n + 1) ^ (n / (n - 1))) *
    Real.log (1 / r) ^ (3 * n / (2 * (n - 1))) * (1 - r) ^ (-(n * (n + 1)) / (2 * (n - 1)))

/-- Exact factorization of `reheatingTempMax` at `λ = 5 × 10⁻¹¹` in terms of `bornTableCoeff`. -/
theorem bornTModelReheatingTempMax_eq_coeff {mχ Mpl n : ℝ}
    (hm : 0 ≤ mχ) (hM : 0 < Mpl) (hn : 1 < n) :
    reheatingTempMax gRehSM (bornTModelThetaOneExact (5 * (10 : ℝ) ^ (-11 : ℝ)) mχ Mpl n)
        (Real.sqrt (5 * (10 : ℝ) ^ (-11 : ℝ) / 2) * (1 - bornTModelRatio n) ^ n * Mpl) Mpl n =
      bornTableCoeff n * (mχ / Mpl) ^ (2 * n / (n - 1)) * Mpl := by
  rw [bornTModelReheatingTempMax_eq (by norm_num) hm hM hn]
  dsimp only [bornTableCoeff]
  ring

private lemma bornTableCoeff_n3_bounds :
    (3900 : ℝ) < bornTableCoeff 3 ∧ bornTableCoeff 3 < (4000 : ℝ) := by
  set C₀ : ℝ := 3 / (16 * Real.sqrt 2 * Real.pi * (5 * (10 : ℝ) ^ (-11 : ℝ)))
  obtain ⟨hC_lo, hC_hi⟩ := eq112_prefactor_bounds
  obtain ⟨hpl_lo, hpl_hi⟩ := eq113_prefactor_bounds
  obtain ⟨hlog_lo, hlog_hi⟩ := log_one_div_bornTModelRatio_three_bounds
  have hC_pos : 0 < C₀ := lt_trans (by norm_num) hC_lo
  have hC_rpow_lo : (4.94 * (10 : ℝ) ^ (6 : ℕ)) < C₀ ^ ((3 : ℝ) / 4) := by
    have hnum : (4.94 * (10 : ℝ) ^ (6 : ℕ)) < (8.435 * (10 : ℝ) ^ (8 : ℕ)) ^ ((3 : ℝ) / 4) :=
      lt_rpow_div_of_pow_lt (p := 3) (q := 4) (by positivity) (by norm_num) (by norm_num)
    exact hnum.trans (Real.rpow_lt_rpow (by norm_num) hC_lo (by norm_num))
  have hC_rpow_hi : C₀ ^ ((3 : ℝ) / 4) < (4.957 * (10 : ℝ) ^ (6 : ℕ)) := by
    have hnum : (8.445 * (10 : ℝ) ^ (8 : ℕ)) ^ ((3 : ℝ) / 4) < (4.957 * (10 : ℝ) ^ (6 : ℕ)) :=
      rpow_div_lt_of_pow_lt (p := 3) (q := 4) (by positivity) (by positivity) (by norm_num)
        (by norm_num)
    exact (Real.rpow_lt_rpow hC_pos.le hC_hi (by norm_num)).trans hnum
  have hlog_rpow_lo : (2.45 : ℝ) < Real.log (1 / bornTModelRatio 3) ^ ((9 : ℝ) / 4) := by
    have hnum : (2.45 : ℝ) < (1.49 : ℝ) ^ ((9 : ℝ) / 4) :=
      lt_rpow_div_of_pow_lt (p := 9) (q := 4) (by positivity) (by norm_num) (by norm_num)
    exact hnum.trans (Real.rpow_lt_rpow (by norm_num) hlog_lo (by norm_num))
  have hlog_rpow_hi : Real.log (1 / bornTModelRatio 3) ^ ((9 : ℝ) / 4) < (2.491 : ℝ) := by
    have hnum : (1.50 : ℝ) ^ ((9 : ℝ) / 4) < (2.491 : ℝ) :=
      rpow_div_lt_of_pow_lt (p := 9) (q := 4) (by positivity) (by positivity) (by norm_num)
        (by norm_num)
    exact (Real.rpow_lt_rpow (by linarith) hlog_hi (by norm_num)).trans hnum
  have h1r := one_sub_bornTModelRatio_bounds (n := 3) (lo := 0.7759) (hi := 0.7760)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨h1r_lo, h1r_hi⟩ := inv_rpow_div_bounds (p := 3) (q := 1) (e := -(3 : ℝ))
    h1r.1 h1r.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 2.139) (by norm_num : (0 : ℝ) < 2.1409)
  have h1r_nn : 0 ≤ (1 - bornTModelRatio 3) ^ (-(3 : ℝ)) :=
    Real.rpow_nonneg (by linarith [h1r.1]) _
  have h4_eq : (1 / ((3 : ℝ) + 1) ^ ((3 : ℝ) / (3 - 1))) = 1 / 8 := by
    rw [show (3 : ℝ) + 1 = 2 ^ 2 by norm_num, show (3 : ℝ) / (3 - 1) = (3 : ℝ) / 2 by norm_num,
      ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hc_eq : bornTableCoeff 3 =
      (reheatingTempPrefactor gRehSM * ((5 * (10 : ℝ) ^ (-11 : ℝ) / 2) ^ ((1 : ℝ) / 4))) *
        C₀ ^ ((3 : ℝ) / 4) * (1 / 8) * Real.log (1 / bornTModelRatio 3) ^ ((9 : ℝ) / 4) *
        (1 - bornTModelRatio 3) ^ (-(3 : ℝ)) := by
    dsimp only [bornTableCoeff, C₀]
    rw [show -(3 * (3 + 1 : ℝ)) / (2 * (3 - 1)) = -(3 : ℝ) by norm_num,
      show (3 : ℝ) / (2 * (3 - 1)) = 3 / 4 by norm_num,
      show 3 * (3 : ℝ) / (2 * (3 - 1)) = 9 / 4 by norm_num, h4_eq]
    ring
  rw [hc_eq]
  constructor
  · calc (3900 : ℝ)
        < (1.207 * (10 : ℝ) ^ (-3 : ℝ)) * (4.94 * (10 : ℝ) ^ (6 : ℕ)) * (1 / 8) *
            (2.45 : ℝ) * (2.139 : ℝ) := by norm_num
      _ < _ := by gcongr
  · calc _ < (1.2103 * (10 : ℝ) ^ (-3 : ℝ)) * (4.957 * (10 : ℝ) ^ (6 : ℕ)) * (1 / 8) *
            (2.491 : ℝ) * (2.1409 : ℝ) := by gcongr
      _ < (4000 : ℝ) := by norm_num

private lemma bornTableCoeff_n4_bounds :
    (710 : ℝ) < bornTableCoeff 4 ∧ bornTableCoeff 4 < (730 : ℝ) := by
  set C₀ : ℝ := 3 / (16 * Real.sqrt 2 * Real.pi * (5 * (10 : ℝ) ^ (-11 : ℝ)))
  obtain ⟨hC_lo, hC_hi⟩ := eq112_prefactor_bounds
  obtain ⟨hpl_lo, hpl_hi⟩ := eq113_prefactor_bounds
  obtain ⟨hlog_lo, hlog_hi⟩ := log_bornTModelRatio_n4
  have hC_pos : 0 < C₀ := lt_trans (by norm_num) hC_lo
  have hC_rpow_lo : (8.92 * (10 : ℝ) ^ (5 : ℕ)) < C₀ ^ ((2 : ℝ) / 3) := by
    have hnum : (8.92 * (10 : ℝ) ^ (5 : ℕ)) < (8.435 * (10 : ℝ) ^ (8 : ℕ)) ^ ((2 : ℝ) / 3) :=
      lt_rpow_div_of_pow_lt (p := 2) (q := 3) (by positivity) (by norm_num) (by norm_num)
    exact hnum.trans (Real.rpow_lt_rpow (by norm_num) hC_lo (by norm_num))
  have hC_rpow_hi : C₀ ^ ((2 : ℝ) / 3) < (8.94 * (10 : ℝ) ^ (5 : ℕ)) := by
    have hnum : (8.445 * (10 : ℝ) ^ (8 : ℕ)) ^ ((2 : ℝ) / 3) < (8.94 * (10 : ℝ) ^ (5 : ℕ)) :=
      rpow_div_lt_of_pow_lt (p := 2) (q := 3) (by positivity) (by positivity) (by norm_num)
        (by norm_num)
    exact (Real.rpow_lt_rpow hC_pos.le hC_hi (by norm_num)).trans hnum
  have h5_lo : (8.54 : ℝ) < (5 : ℝ) ^ ((4 : ℝ) / 3) :=
    lt_rpow_div_of_pow_lt (p := 4) (q := 3) (by positivity) (by norm_num) (by norm_num)
  have h5_hi : (5 : ℝ) ^ ((4 : ℝ) / 3) < (8.56 : ℝ) :=
    rpow_div_lt_of_pow_lt (p := 4) (q := 3) (by positivity) (by positivity) (by norm_num)
      (by norm_num)
  have h5_inv_lo : (1 / 8.56 : ℝ) < 1 / (5 : ℝ) ^ ((4 : ℝ) / 3) :=
    div_lt_div_of_pos_left one_pos (by positivity) h5_hi
  have h5_inv_hi : 1 / (5 : ℝ) ^ ((4 : ℝ) / 3) < (1 / 8.54 : ℝ) :=
    div_lt_div_of_pos_left one_pos (by norm_num) h5_lo
  have hlog2_lo : (2.946 : ℝ) < Real.log (1 / bornTModelRatio 4) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    calc (2.946 : ℝ) < (103 / 60 : ℝ) ^ 2 := by norm_num
      _ < _ := pow_lt_pow_left₀ hlog_lo (by norm_num) (by norm_num)
  have hlog2_hi : Real.log (1 / bornTModelRatio 4) ^ (2 : ℝ) < (2.993 : ℝ) := by
    rw [Real.rpow_two]
    calc _ < (1.73 : ℝ) ^ 2 := pow_lt_pow_left₀ hlog_hi (by linarith) (by norm_num)
      _ < (2.993 : ℝ) := by norm_num
  have h1r := one_sub_bornTModelRatio_bounds (n := 4) (lo := 0.8220) (hi := 0.8221)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨h1r_lo, h1r_hi⟩ := inv_rpow_div_bounds (p := 10) (q := 3) (e := -((10 : ℝ) / 3))
    h1r.1 h1r.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1.921) (by norm_num : (0 : ℝ) < 1.924)
  have h1r_nn : 0 ≤ (1 - bornTModelRatio 4) ^ (-((10 : ℝ) / 3)) :=
    Real.rpow_nonneg (by linarith [h1r.1]) _
  have hc_eq : bornTableCoeff 4 =
      (reheatingTempPrefactor gRehSM * ((5 * (10 : ℝ) ^ (-11 : ℝ) / 2) ^ ((1 : ℝ) / 4))) *
        C₀ ^ ((2 : ℝ) / 3) * (1 / (5 : ℝ) ^ ((4 : ℝ) / 3)) *
        Real.log (1 / bornTModelRatio 4) ^ (2 : ℝ) *
        (1 - bornTModelRatio 4) ^ (-((10 : ℝ) / 3)) := by
    dsimp only [bornTableCoeff, C₀]
    rw [show -(4 * (4 + 1 : ℝ)) / (2 * (4 - 1)) = -(10 / 3 : ℝ) by norm_num,
      show (4 : ℝ) / (2 * (4 - 1)) = 2 / 3 by norm_num,
      show (4 : ℝ) + 1 = 5 by norm_num, show (4 : ℝ) / (4 - 1) = 4 / 3 by norm_num,
      show 3 * (4 : ℝ) / (2 * (4 - 1)) = 2 by norm_num]
    ring
  rw [hc_eq]
  constructor
  · calc (710 : ℝ)
        < (1.207 * (10 : ℝ) ^ (-3 : ℝ)) * (8.92 * (10 : ℝ) ^ (5 : ℕ)) * (1 / 8.56) *
            (2.946 : ℝ) * (1.921 : ℝ) := by norm_num
      _ < _ := by gcongr
  · calc _ < (1.2103 * (10 : ℝ) ^ (-3 : ℝ)) * (8.94 * (10 : ℝ) ^ (5 : ℕ)) * (1 / 8.54) *
            (2.993 : ℝ) * (1.924 : ℝ) := by gcongr
      _ < (730 : ℝ) := by norm_num

private lemma bornTableCoeff_n5_bounds :
    (290 : ℝ) < bornTableCoeff 5 ∧ bornTableCoeff 5 < (310 : ℝ) := by
  set C₀ : ℝ := 3 / (16 * Real.sqrt 2 * Real.pi * (5 * (10 : ℝ) ^ (-11 : ℝ)))
  obtain ⟨hC_lo, hC_hi⟩ := eq112_prefactor_bounds
  obtain ⟨hpl_lo, hpl_hi⟩ := eq113_prefactor_bounds
  obtain ⟨hlog_lo, hlog_hi⟩ := log_bornTModelRatio_n5
  have hC_pos : 0 < C₀ := lt_trans (by norm_num) hC_lo
  have hC_rpow_lo : (3.78 * (10 : ℝ) ^ (5 : ℕ)) < C₀ ^ ((5 : ℝ) / 8) := by
    have hnum : (3.78 * (10 : ℝ) ^ (5 : ℕ)) < (8.435 * (10 : ℝ) ^ (8 : ℕ)) ^ ((5 : ℝ) / 8) :=
      lt_rpow_div_of_pow_lt (p := 5) (q := 8) (by positivity) (by norm_num) (by norm_num)
    exact hnum.trans (Real.rpow_lt_rpow (by norm_num) hC_lo (by norm_num))
  have hC_rpow_hi : C₀ ^ ((5 : ℝ) / 8) < (3.80 * (10 : ℝ) ^ (5 : ℕ)) := by
    have hnum : (8.445 * (10 : ℝ) ^ (8 : ℕ)) ^ ((5 : ℝ) / 8) < (3.80 * (10 : ℝ) ^ (5 : ℕ)) :=
      rpow_div_lt_of_pow_lt (p := 5) (q := 8) (by positivity) (by positivity) (by norm_num)
        (by norm_num)
    exact (Real.rpow_lt_rpow hC_pos.le hC_hi (by norm_num)).trans hnum
  have h6_lo : (9.39 : ℝ) < (6 : ℝ) ^ ((5 : ℝ) / 4) :=
    lt_rpow_div_of_pow_lt (p := 5) (q := 4) (by positivity) (by norm_num) (by norm_num)
  have h6_hi : (6 : ℝ) ^ ((5 : ℝ) / 4) < (9.40 : ℝ) :=
    rpow_div_lt_of_pow_lt (p := 5) (q := 4) (by positivity) (by positivity) (by norm_num)
      (by norm_num)
  have h6_inv_lo : (1 / 9.40 : ℝ) < 1 / (6 : ℝ) ^ ((5 : ℝ) / 4) :=
    div_lt_div_of_pos_left one_pos (by positivity) h6_hi
  have h6_inv_hi : 1 / (6 : ℝ) ^ ((5 : ℝ) / 4) < (1 / 9.39 : ℝ) :=
    div_lt_div_of_pos_left one_pos (by norm_num) h6_lo
  have hlog_rpow_lo : (3.33 : ℝ) < Real.log (1 / bornTModelRatio 5) ^ ((15 : ℝ) / 8) := by
    have hnum : (3.33 : ℝ) < (1.90 : ℝ) ^ ((15 : ℝ) / 8) :=
      lt_rpow_div_of_pow_lt (p := 15) (q := 8) (by positivity) (by norm_num) (by norm_num)
    exact hnum.trans (Real.rpow_lt_rpow (by norm_num) hlog_lo (by norm_num))
  have hlog_rpow_hi : Real.log (1 / bornTModelRatio 5) ^ ((15 : ℝ) / 8) < (3.45 : ℝ) := by
    have hnum : (29 / 15 : ℝ) ^ ((15 : ℝ) / 8) < (3.45 : ℝ) :=
      rpow_div_lt_of_pow_lt (p := 15) (q := 8) (by positivity) (by positivity) (by norm_num)
        (by norm_num)
    exact (Real.rpow_lt_rpow (by linarith) hlog_hi (by norm_num)).trans hnum
  have h1r := one_sub_bornTModelRatio_bounds (n := 5) (lo := 0.8523) (hi := 0.8524)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨h1r_lo, h1r_hi⟩ := inv_rpow_div_bounds (p := 15) (q := 4) (e := -((15 : ℝ) / 4))
    h1r.1 h1r.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1.818) (by norm_num : (0 : ℝ) < 1.822)
  have h1r_nn : 0 ≤ (1 - bornTModelRatio 5) ^ (-((15 : ℝ) / 4)) :=
    Real.rpow_nonneg (by linarith [h1r.1]) _
  have hc_eq : bornTableCoeff 5 =
      (reheatingTempPrefactor gRehSM * ((5 * (10 : ℝ) ^ (-11 : ℝ) / 2) ^ ((1 : ℝ) / 4))) *
        C₀ ^ ((5 : ℝ) / 8) * (1 / (6 : ℝ) ^ ((5 : ℝ) / 4)) *
        Real.log (1 / bornTModelRatio 5) ^ ((15 : ℝ) / 8) *
        (1 - bornTModelRatio 5) ^ (-((15 : ℝ) / 4)) := by
    dsimp only [bornTableCoeff, C₀]
    rw [show -(5 * (5 + 1 : ℝ)) / (2 * (5 - 1)) = -(15 / 4 : ℝ) by norm_num,
      show (5 : ℝ) / (2 * (5 - 1)) = 5 / 8 by norm_num,
      show (5 : ℝ) + 1 = 6 by norm_num, show (5 : ℝ) / (5 - 1) = 5 / 4 by norm_num,
      show 3 * (5 : ℝ) / (2 * (5 - 1)) = 15 / 8 by norm_num]
    ring
  rw [hc_eq]
  constructor
  · calc (290 : ℝ)
        < (1.207 * (10 : ℝ) ^ (-3 : ℝ)) * (3.78 * (10 : ℝ) ^ (5 : ℕ)) * (1 / 9.40) *
            (3.33 : ℝ) * (1.818 : ℝ) := by norm_num
      _ < _ := by gcongr
  · calc _ < (1.2103 * (10 : ℝ) ^ (-3 : ℝ)) * (3.80 * (10 : ℝ) ^ (5 : ℕ)) * (1 / 9.39) *
            (3.45 : ℝ) * (1.822 : ℝ) := by gcongr
      _ < (310 : ℝ) := by norm_num

private lemma bornTableCoeff_n6_bounds :
    (168 : ℝ) < bornTableCoeff 6 ∧ bornTableCoeff 6 < (179 : ℝ) := by
  set C₀ : ℝ := 3 / (16 * Real.sqrt 2 * Real.pi * (5 * (10 : ℝ) ^ (-11 : ℝ)))
  obtain ⟨hC_lo, hC_hi⟩ := eq112_prefactor_bounds
  obtain ⟨hpl_lo, hpl_hi⟩ := eq113_prefactor_bounds
  obtain ⟨hlog_lo, hlog_hi⟩ := log_bornTModelRatio_n6
  have hC_pos : 0 < C₀ := lt_trans (by norm_num) hC_lo
  have hC_rpow_lo : (2.26 * (10 : ℝ) ^ (5 : ℕ)) < C₀ ^ ((3 : ℝ) / 5) := by
    have hnum : (2.26 * (10 : ℝ) ^ (5 : ℕ)) < (8.435 * (10 : ℝ) ^ (8 : ℕ)) ^ ((3 : ℝ) / 5) :=
      lt_rpow_div_of_pow_lt (p := 3) (q := 5) (by positivity) (by norm_num) (by norm_num)
    exact hnum.trans (Real.rpow_lt_rpow (by norm_num) hC_lo (by norm_num))
  have hC_rpow_hi : C₀ ^ ((3 : ℝ) / 5) < (2.275 * (10 : ℝ) ^ (5 : ℕ)) := by
    have hnum : (8.445 * (10 : ℝ) ^ (8 : ℕ)) ^ ((3 : ℝ) / 5) < (2.275 * (10 : ℝ) ^ (5 : ℕ)) :=
      rpow_div_lt_of_pow_lt (p := 3) (q := 5) (by positivity) (by positivity) (by norm_num)
        (by norm_num)
    exact (Real.rpow_lt_rpow hC_pos.le hC_hi (by norm_num)).trans hnum
  have h7_lo : (10.32 : ℝ) < (7 : ℝ) ^ ((6 : ℝ) / 5) :=
    lt_rpow_div_of_pow_lt (p := 6) (q := 5) (by positivity) (by norm_num) (by norm_num)
  have h7_hi : (7 : ℝ) ^ ((6 : ℝ) / 5) < (10.35 : ℝ) :=
    rpow_div_lt_of_pow_lt (p := 6) (q := 5) (by positivity) (by positivity) (by norm_num)
      (by norm_num)
  have h7_inv_lo : (1 / 10.35 : ℝ) < 1 / (7 : ℝ) ^ ((6 : ℝ) / 5) :=
    div_lt_div_of_pos_left one_pos (by positivity) h7_hi
  have h7_inv_hi : 1 / (7 : ℝ) ^ ((6 : ℝ) / 5) < (1 / 10.32 : ℝ) :=
    div_lt_div_of_pos_left one_pos (by norm_num) h7_lo
  have hlog_rpow_lo : (3.69 : ℝ) < Real.log (1 / bornTModelRatio 6) ^ ((9 : ℝ) / 5) := by
    have hnum : (3.69 : ℝ) < (31 / 15 : ℝ) ^ ((9 : ℝ) / 5) :=
      lt_rpow_div_of_pow_lt (p := 9) (q := 5) (by positivity) (by norm_num) (by norm_num)
    exact hnum.trans (Real.rpow_lt_rpow (by norm_num) hlog_lo (by norm_num))
  have hlog_rpow_hi : Real.log (1 / bornTModelRatio 6) ^ ((9 : ℝ) / 5) < (3.79 : ℝ) := by
    have hnum : (23 / 11 : ℝ) ^ ((9 : ℝ) / 5) < (3.79 : ℝ) :=
      rpow_div_lt_of_pow_lt (p := 9) (q := 5) (by positivity) (by positivity) (by norm_num)
        (by norm_num)
    exact (Real.rpow_lt_rpow (by linarith) hlog_hi (by norm_num)).trans hnum
  have h1r := one_sub_bornTModelRatio_bounds (n := 6) (lo := 0.8738) (hi := 0.8739)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨h1r_lo, h1r_hi⟩ := inv_rpow_div_bounds (p := 21) (q := 5) (e := -((21 : ℝ) / 5))
    h1r.1 h1r.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1.754) (by norm_num : (0 : ℝ) < 1.767)
  have h1r_nn : 0 ≤ (1 - bornTModelRatio 6) ^ (-((21 : ℝ) / 5)) :=
    Real.rpow_nonneg (by linarith [h1r.1]) _
  have hc_eq : bornTableCoeff 6 =
      (reheatingTempPrefactor gRehSM * ((5 * (10 : ℝ) ^ (-11 : ℝ) / 2) ^ ((1 : ℝ) / 4))) *
        C₀ ^ ((3 : ℝ) / 5) * (1 / (7 : ℝ) ^ ((6 : ℝ) / 5)) *
        Real.log (1 / bornTModelRatio 6) ^ ((9 : ℝ) / 5) *
        (1 - bornTModelRatio 6) ^ (-((21 : ℝ) / 5)) := by
    dsimp only [bornTableCoeff, C₀]
    rw [show -(6 * (6 + 1 : ℝ)) / (2 * (6 - 1)) = -(21 / 5 : ℝ) by norm_num,
      show (6 : ℝ) / (2 * (6 - 1)) = 3 / 5 by norm_num,
      show (6 : ℝ) + 1 = 7 by norm_num, show (6 : ℝ) / (6 - 1) = 6 / 5 by norm_num,
      show 3 * (6 : ℝ) / (2 * (6 - 1)) = 9 / 5 by norm_num]
    ring
  rw [hc_eq]
  constructor
  · calc (168 : ℝ)
        < (1.207 * (10 : ℝ) ^ (-3 : ℝ)) * (2.26 * (10 : ℝ) ^ (5 : ℕ)) * (1 / 10.35) *
            (3.69 : ℝ) * (1.754 : ℝ) := by norm_num
      _ < _ := by gcongr
  · calc _ < (1.2103 * (10 : ℝ) ^ (-3 : ℝ)) * (2.275 * (10 : ℝ) ^ (5 : ℕ)) * (1 / 10.32) *
            (3.79 : ℝ) * (1.767 : ℝ) := by gcongr
      _ < (179 : ℝ) := by norm_num

private lemma bornTableCoeff_n7_bounds :
    (116 : ℝ) < bornTableCoeff 7 ∧ bornTableCoeff 7 < (120 : ℝ) := by
  set C₀ : ℝ := 3 / (16 * Real.sqrt 2 * Real.pi * (5 * (10 : ℝ) ^ (-11 : ℝ)))
  obtain ⟨hC_lo, hC_hi⟩ := eq112_prefactor_bounds
  obtain ⟨hpl_lo, hpl_hi⟩ := eq113_prefactor_bounds
  obtain ⟨hlog_lo, hlog_hi⟩ := log_bornTModelRatio_n7
  have hC_pos : 0 < C₀ := lt_trans (by norm_num) hC_lo
  have hC_rpow_lo : (1.605 * (10 : ℝ) ^ (5 : ℕ)) < C₀ ^ ((7 : ℝ) / 12) := by
    have hnum : (1.605 * (10 : ℝ) ^ (5 : ℕ)) < (8.435 * (10 : ℝ) ^ (8 : ℕ)) ^ ((7 : ℝ) / 12) :=
      lt_rpow_div_of_pow_lt (p := 7) (q := 12) (by positivity) (by norm_num) (by norm_num)
    exact hnum.trans (Real.rpow_lt_rpow (by norm_num) hC_lo (by norm_num))
  have hC_rpow_hi : C₀ ^ ((7 : ℝ) / 12) < (1.615 * (10 : ℝ) ^ (5 : ℕ)) := by
    have hnum : (8.445 * (10 : ℝ) ^ (8 : ℕ)) ^ ((7 : ℝ) / 12) < (1.615 * (10 : ℝ) ^ (5 : ℕ)) :=
      rpow_div_lt_of_pow_lt (p := 7) (q := 12) (by positivity) (by positivity) (by norm_num)
        (by norm_num)
    exact (Real.rpow_lt_rpow hC_pos.le hC_hi (by norm_num)).trans hnum
  have h8_eq : (8 : ℝ) ^ ((7 : ℝ) / 6) = 8 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
      ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * ((7 : ℝ) / 6) = (3 : ℕ) + (1 : ℝ) / 2 by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have hs2_lo : (1.4142 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs2_hi : Real.sqrt 2 < (1.4143 : ℝ) := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have h8_inv_lo : (1 / 11.3144 : ℝ) < 1 / (8 : ℝ) ^ ((7 : ℝ) / 6) := by
    rw [h8_eq]; exact div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
  have h8_inv_hi : 1 / (8 : ℝ) ^ ((7 : ℝ) / 6) < (1 / 11.3136 : ℝ) := by
    rw [h8_eq]; exact div_lt_div_of_pos_left one_pos (by norm_num) (by linarith)
  have hlog_rpow_lo : (3.97 : ℝ) < Real.log (1 / bornTModelRatio 7) ^ ((7 : ℝ) / 4) := by
    have hnum : (3.97 : ℝ) < (2.20 : ℝ) ^ ((7 : ℝ) / 4) :=
      lt_rpow_div_of_pow_lt (p := 7) (q := 4) (by positivity) (by norm_num) (by norm_num)
    exact hnum.trans (Real.rpow_lt_rpow (by norm_num) hlog_lo (by norm_num))
  have hlog_rpow_hi : Real.log (1 / bornTModelRatio 7) ^ ((7 : ℝ) / 4) < (4.01 : ℝ) := by
    have hnum : (2.21 : ℝ) ^ ((7 : ℝ) / 4) < (4.01 : ℝ) :=
      rpow_div_lt_of_pow_lt (p := 7) (q := 4) (by positivity) (by positivity) (by norm_num)
        (by norm_num)
    exact (Real.rpow_lt_rpow (by linarith) hlog_hi (by norm_num)).trans hnum
  have h1r := one_sub_bornTModelRatio_bounds (n := 7) (lo := 0.8899) (hi := 0.8900)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨h1r_lo, h1r_hi⟩ := inv_rpow_div_bounds (p := 14) (q := 3) (e := -((14 : ℝ) / 3))
    h1r.1 h1r.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1.721) (by norm_num : (0 : ℝ) < 1.725)
  have h1r_nn : 0 ≤ (1 - bornTModelRatio 7) ^ (-((14 : ℝ) / 3)) :=
    Real.rpow_nonneg (by linarith [h1r.1]) _
  have hc_eq : bornTableCoeff 7 =
      (reheatingTempPrefactor gRehSM * ((5 * (10 : ℝ) ^ (-11 : ℝ) / 2) ^ ((1 : ℝ) / 4))) *
        C₀ ^ ((7 : ℝ) / 12) * (1 / (8 : ℝ) ^ ((7 : ℝ) / 6)) *
        Real.log (1 / bornTModelRatio 7) ^ ((7 : ℝ) / 4) *
        (1 - bornTModelRatio 7) ^ (-((14 : ℝ) / 3)) := by
    dsimp only [bornTableCoeff, C₀]
    rw [show -(7 * (7 + 1 : ℝ)) / (2 * (7 - 1)) = -(14 / 3 : ℝ) by norm_num,
      show (7 : ℝ) / (2 * (7 - 1)) = 7 / 12 by norm_num,
      show (7 : ℝ) + 1 = 8 by norm_num, show (7 : ℝ) / (7 - 1) = 7 / 6 by norm_num,
      show 3 * (7 : ℝ) / (2 * (7 - 1)) = 7 / 4 by norm_num]
    ring
  rw [hc_eq]
  constructor
  · calc (116 : ℝ)
        < (1.207 * (10 : ℝ) ^ (-3 : ℝ)) * (1.605 * (10 : ℝ) ^ (5 : ℕ)) * (1 / 11.3144) *
            (3.97 : ℝ) * (1.721 : ℝ) := by norm_num
      _ < _ := by gcongr
  · calc _ < (1.2103 * (10 : ℝ) ^ (-3 : ℝ)) * (1.615 * (10 : ℝ) ^ (5 : ℕ)) * (1 / 11.3136) *
            (4.01 : ℝ) * (1.725 : ℝ) := by gcongr
      _ < (120 : ℝ) := by norm_num

/-- Sharp Table I (`main.tex:1076–1116`) exact dimensionless prefactor brackets for
`n = 3, 4, 5, 6, 7` at `λ = 5 × 10⁻¹¹`, together with strict separation from Table I's rounded
prefactors `(10⁴, 2 × 10³, 6 × 10², 4 × 10², 2 × 10²)` computed using the misprinted exponent
in Eq. `(113)` (`main.tex:1180`). -/
theorem bornTable_coeff_brackets_and_separation :
    ((3900 : ℝ) < bornTableCoeff 3 ∧ bornTableCoeff 3 < (4000 : ℝ) ∧
      bornTableCoeff 3 < 10 ^ 4) ∧
    ((710 : ℝ) < bornTableCoeff 4 ∧ bornTableCoeff 4 < (730 : ℝ) ∧
      bornTableCoeff 4 < 2 * 10 ^ 3) ∧
    ((290 : ℝ) < bornTableCoeff 5 ∧ bornTableCoeff 5 < (310 : ℝ) ∧
      bornTableCoeff 5 < 6 * 10 ^ 2) ∧
    ((168 : ℝ) < bornTableCoeff 6 ∧ bornTableCoeff 6 < (179 : ℝ) ∧
      bornTableCoeff 6 < 4 * 10 ^ 2) ∧
    ((115 : ℝ) < bornTableCoeff 7 ∧ bornTableCoeff 7 < (120 : ℝ) ∧
      bornTableCoeff 7 < 2 * 10 ^ 2) := by
  obtain ⟨h3_lo, h3_hi⟩ := bornTableCoeff_n3_bounds
  obtain ⟨h4_lo, h4_hi⟩ := bornTableCoeff_n4_bounds
  obtain ⟨h5_lo, h5_hi⟩ := bornTableCoeff_n5_bounds
  obtain ⟨h6_lo, h6_hi⟩ := bornTableCoeff_n6_bounds
  obtain ⟨h7_lo, h7_hi⟩ := bornTableCoeff_n7_bounds
  exact ⟨⟨h3_lo, h3_hi, by linarith⟩, ⟨h4_lo, h4_hi, by linarith⟩,
    ⟨h5_lo, h5_hi, by linarith⟩, ⟨h6_lo, h6_hi, by linarith⟩,
    ⟨by linarith, h7_hi, by linarith⟩⟩

/-- Certified Table I upper-bound brackets at `m_χ = 10⁻⁷ M_pl` and strict monotonicity
`T_3 < T_4 < T_5 < T_6 < T_7` (`main.tex:1076–1116, 1184–1185`), plus exact bounds for all
`0 < m_χ < 10⁻⁷ M_pl` strictly below Table I's upper bounds `(10⁻¹⁷, 3×10⁻¹⁶, 2×10⁻¹⁵, 6×10⁻¹⁵,
10⁻¹⁴) M_pl`. -/
theorem bornTable_upper_bounds_and_mono {Mpl : ℝ} (hM : 0 < Mpl) :
    let T : ℝ → ℝ → ℝ := fun n mχ ↦
      reheatingTempMax gRehSM (bornTModelThetaOneExact (5 * (10 : ℝ) ^ (-11 : ℝ)) mχ Mpl n)
        (Real.sqrt (5 * (10 : ℝ) ^ (-11 : ℝ) / 2) * (1 - bornTModelRatio n) ^ n * Mpl) Mpl n
    let m0 := (10 : ℝ) ^ (-7 : ℝ) * Mpl
    (T 3 m0 < (4 * (10 : ℝ) ^ (-18 : ℝ)) * Mpl) ∧
    ((1.5 * (10 : ℝ) ^ (-16 : ℝ)) * Mpl < T 4 m0 ∧
      T 4 m0 < (1.6 * (10 : ℝ) ^ (-16 : ℝ)) * Mpl) ∧
    ((9.1 * (10 : ℝ) ^ (-16 : ℝ)) * Mpl < T 5 m0 ∧
      T 5 m0 < (9.9 * (10 : ℝ) ^ (-16 : ℝ)) * Mpl) ∧
    ((2.6 * (10 : ℝ) ^ (-15 : ℝ)) * Mpl < T 6 m0 ∧
      T 6 m0 < (2.9 * (10 : ℝ) ^ (-15 : ℝ)) * Mpl) ∧
    ((5.3 * (10 : ℝ) ^ (-15 : ℝ)) * Mpl < T 7 m0 ∧
      T 7 m0 < (5.6 * (10 : ℝ) ^ (-15 : ℝ)) * Mpl) ∧
    (T 3 m0 < T 4 m0 ∧ T 4 m0 < T 5 m0 ∧ T 5 m0 < T 6 m0 ∧ T 6 m0 < T 7 m0) ∧
    (∀ mχ, 0 < mχ → mχ < m0 →
      T 3 mχ < (4 * (10 : ℝ) ^ (-18 : ℝ)) * Mpl ∧
      T 4 mχ < (1.6 * (10 : ℝ) ^ (-16 : ℝ)) * Mpl ∧
      T 5 mχ < (9.9 * (10 : ℝ) ^ (-16 : ℝ)) * Mpl ∧
      T 6 mχ < (2.9 * (10 : ℝ) ^ (-15 : ℝ)) * Mpl ∧
      T 7 mχ < (5.6 * (10 : ℝ) ^ (-15 : ℝ)) * Mpl) := by
  intro T m0
  have hT_eq : ∀ {n : ℝ} {mχ : ℝ}, 1 < n → 0 ≤ mχ →
      T n mχ = bornTableCoeff n * (mχ / Mpl) ^ (2 * n / (n - 1)) * Mpl :=
    fun hn hm ↦ bornTModelReheatingTempMax_eq_coeff hm hM hn
  have hm0_div : m0 / Mpl = (10 : ℝ) ^ (-7 : ℝ) := by
    dsimp only [m0]; field_simp [hM.ne']
  have hpow3 : ((10 : ℝ) ^ (-7 : ℝ)) ^ (2 * (3 : ℝ) / (3 - 1)) = (10 : ℝ) ^ (-21 : ℝ) := by
    rw [show 2 * (3 : ℝ) / (3 - 1) = (3 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have hpow4_lo : (2.154 * (10 : ℝ) ^ (-19 : ℝ)) <
      ((10 : ℝ) ^ (-7 : ℝ)) ^ (2 * (4 : ℝ) / (4 - 1)) := by
    rw [show 2 * (4 : ℝ) / (4 - 1) = (8 : ℝ) / 3 by norm_num]
    exact lt_rpow_div_of_pow_lt (p := 8) (q := 3) (by positivity) (by norm_num) (by norm_num)
  have hpow4_hi : ((10 : ℝ) ^ (-7 : ℝ)) ^ (2 * (4 : ℝ) / (4 - 1)) <
      (2.155 * (10 : ℝ) ^ (-19 : ℝ)) := by
    rw [show 2 * (4 : ℝ) / (4 - 1) = (8 : ℝ) / 3 by norm_num]
    exact rpow_div_lt_of_pow_lt (p := 8) (q := 3) (by positivity) (by positivity) (by norm_num)
      (by norm_num)
  have hpow5_lo : (3.162 * (10 : ℝ) ^ (-18 : ℝ)) <
      ((10 : ℝ) ^ (-7 : ℝ)) ^ (2 * (5 : ℝ) / (5 - 1)) := by
    rw [show 2 * (5 : ℝ) / (5 - 1) = (5 : ℝ) / 2 by norm_num]
    exact lt_rpow_div_of_pow_lt (p := 5) (q := 2) (by positivity) (by norm_num) (by norm_num)
  have hpow5_hi : ((10 : ℝ) ^ (-7 : ℝ)) ^ (2 * (5 : ℝ) / (5 - 1)) <
      (3.163 * (10 : ℝ) ^ (-18 : ℝ)) := by
    rw [show 2 * (5 : ℝ) / (5 - 1) = (5 : ℝ) / 2 by norm_num]
    exact rpow_div_lt_of_pow_lt (p := 5) (q := 2) (by positivity) (by positivity) (by norm_num)
      (by norm_num)
  have hpow6_lo : (1.584 * (10 : ℝ) ^ (-17 : ℝ)) <
      ((10 : ℝ) ^ (-7 : ℝ)) ^ (2 * (6 : ℝ) / (6 - 1)) := by
    rw [show 2 * (6 : ℝ) / (6 - 1) = (12 : ℝ) / 5 by norm_num]
    exact lt_rpow_div_of_pow_lt (p := 12) (q := 5) (by positivity) (by norm_num) (by norm_num)
  have hpow6_hi : ((10 : ℝ) ^ (-7 : ℝ)) ^ (2 * (6 : ℝ) / (6 - 1)) <
      (1.586 * (10 : ℝ) ^ (-17 : ℝ)) := by
    rw [show 2 * (6 : ℝ) / (6 - 1) = (12 : ℝ) / 5 by norm_num]
    exact rpow_div_lt_of_pow_lt (p := 12) (q := 5) (by positivity) (by positivity) (by norm_num)
      (by norm_num)
  have hpow7_lo : (4.641 * (10 : ℝ) ^ (-17 : ℝ)) <
      ((10 : ℝ) ^ (-7 : ℝ)) ^ (2 * (7 : ℝ) / (7 - 1)) := by
    rw [show 2 * (7 : ℝ) / (7 - 1) = (7 : ℝ) / 3 by norm_num]
    exact lt_rpow_div_of_pow_lt (p := 7) (q := 3) (by positivity) (by norm_num) (by norm_num)
  have hpow7_hi : ((10 : ℝ) ^ (-7 : ℝ)) ^ (2 * (7 : ℝ) / (7 - 1)) <
      (4.642 * (10 : ℝ) ^ (-17 : ℝ)) := by
    rw [show 2 * (7 : ℝ) / (7 - 1) = (7 : ℝ) / 3 by norm_num]
    exact rpow_div_lt_of_pow_lt (p := 7) (q := 3) (by positivity) (by positivity) (by norm_num)
      (by norm_num)
  obtain ⟨h3_lo, h3_hi⟩ := bornTableCoeff_n3_bounds
  obtain ⟨h4_lo, h4_hi⟩ := bornTableCoeff_n4_bounds
  obtain ⟨h5_lo, h5_hi⟩ := bornTableCoeff_n5_bounds
  obtain ⟨h6_lo, h6_hi⟩ := bornTableCoeff_n6_bounds
  obtain ⟨h7_lo, h7_hi⟩ := bornTableCoeff_n7_bounds
  have hT3_hi : T 3 m0 < (4 * (10 : ℝ) ^ (-18 : ℝ)) * Mpl := by
    rw [hT_eq (by norm_num) (by positivity), hm0_div, hpow3]
    calc bornTableCoeff 3 * (10 : ℝ) ^ (-21 : ℝ) * Mpl
        < 4000 * (10 : ℝ) ^ (-21 : ℝ) * Mpl := by gcongr
      _ = (4 * (10 : ℝ) ^ (-18 : ℝ)) * Mpl := by norm_num
  have hT4_lo : (1.5 * (10 : ℝ) ^ (-16 : ℝ)) * Mpl < T 4 m0 := by
    rw [hT_eq (by norm_num) (by positivity), hm0_div]
    calc (1.5 * (10 : ℝ) ^ (-16 : ℝ)) * Mpl
        < 710 * (2.154 * (10 : ℝ) ^ (-19 : ℝ)) * Mpl :=
          mul_lt_mul_of_pos_right (by norm_num) hM
      _ < _ := by gcongr
  have hT4_hi : T 4 m0 < (1.6 * (10 : ℝ) ^ (-16 : ℝ)) * Mpl := by
    rw [hT_eq (by norm_num) (by positivity), hm0_div]
    calc _ < 730 * (2.155 * (10 : ℝ) ^ (-19 : ℝ)) * Mpl := by gcongr
      _ < (1.6 * (10 : ℝ) ^ (-16 : ℝ)) * Mpl := mul_lt_mul_of_pos_right (by norm_num) hM
  have hT5_lo : (9.1 * (10 : ℝ) ^ (-16 : ℝ)) * Mpl < T 5 m0 := by
    rw [hT_eq (by norm_num) (by positivity), hm0_div]
    calc (9.1 * (10 : ℝ) ^ (-16 : ℝ)) * Mpl
        < 290 * (3.162 * (10 : ℝ) ^ (-18 : ℝ)) * Mpl :=
          mul_lt_mul_of_pos_right (by norm_num) hM
      _ < _ := by gcongr
  have hT5_hi : T 5 m0 < (9.9 * (10 : ℝ) ^ (-16 : ℝ)) * Mpl := by
    rw [hT_eq (by norm_num) (by positivity), hm0_div]
    calc _ < 310 * (3.163 * (10 : ℝ) ^ (-18 : ℝ)) * Mpl := by gcongr
      _ < (9.9 * (10 : ℝ) ^ (-16 : ℝ)) * Mpl := mul_lt_mul_of_pos_right (by norm_num) hM
  have hT6_lo : (2.6 * (10 : ℝ) ^ (-15 : ℝ)) * Mpl < T 6 m0 := by
    rw [hT_eq (by norm_num) (by positivity), hm0_div]
    calc (2.6 * (10 : ℝ) ^ (-15 : ℝ)) * Mpl
        < 168 * (1.584 * (10 : ℝ) ^ (-17 : ℝ)) * Mpl :=
          mul_lt_mul_of_pos_right (by norm_num) hM
      _ < _ := by gcongr
  have hT6_hi : T 6 m0 < (2.9 * (10 : ℝ) ^ (-15 : ℝ)) * Mpl := by
    rw [hT_eq (by norm_num) (by positivity), hm0_div]
    calc _ < 179 * (1.586 * (10 : ℝ) ^ (-17 : ℝ)) * Mpl := by gcongr
      _ < (2.9 * (10 : ℝ) ^ (-15 : ℝ)) * Mpl := mul_lt_mul_of_pos_right (by norm_num) hM
  have hT7_lo : (5.3 * (10 : ℝ) ^ (-15 : ℝ)) * Mpl < T 7 m0 := by
    rw [hT_eq (by norm_num) (by positivity), hm0_div]
    calc (5.3 * (10 : ℝ) ^ (-15 : ℝ)) * Mpl
        < 116 * (4.641 * (10 : ℝ) ^ (-17 : ℝ)) * Mpl :=
          mul_lt_mul_of_pos_right (by norm_num) hM
      _ < _ := by gcongr
  have hT7_hi : T 7 m0 < (5.6 * (10 : ℝ) ^ (-15 : ℝ)) * Mpl := by
    rw [hT_eq (by norm_num) (by positivity), hm0_div]
    calc _ < 120 * (4.642 * (10 : ℝ) ^ (-17 : ℝ)) * Mpl := by gcongr
      _ < (5.6 * (10 : ℝ) ^ (-15 : ℝ)) * Mpl := mul_lt_mul_of_pos_right (by norm_num) hM
  have hmono34 : T 3 m0 < T 4 m0 := lt_trans hT3_hi
    (lt_trans (by norm_num; nlinarith) hT4_lo)
  have hmono45 : T 4 m0 < T 5 m0 := lt_trans hT4_hi
    (lt_trans (by norm_num; nlinarith) hT5_lo)
  have hmono56 : T 5 m0 < T 6 m0 := lt_trans hT5_hi
    (lt_trans (by norm_num; nlinarith) hT6_lo)
  have hmono67 : T 6 m0 < T 7 m0 := lt_trans hT6_hi
    (lt_trans (by norm_num; nlinarith) hT7_lo)
  have hT_lt : ∀ {n : ℝ} {mχ : ℝ}, 1 < n → 0 < mχ → mχ < m0 → T n mχ < T n m0 := by
    intro n mχ hn hm0 hmlt
    rw [hT_eq hn hm0.le, hT_eq hn (by positivity)]
    have hc_pos : 0 < bornTableCoeff n := by
      dsimp only [bornTableCoeff]
      obtain ⟨hr0, _⟩ := one_sub_bornTModelRatio_mem_Ioo hn.le
      have hlog := log_one_div_bornTModelRatio_pos hn.le
      have hpre := reheatingTempPrefactor_pos gRehSM_pos
      positivity
    have hr_lt : mχ / Mpl < m0 / Mpl := div_lt_div_of_pos_right hmlt hM
    have hp : (mχ / Mpl) ^ (2 * n / (n - 1)) < (m0 / Mpl) ^ (2 * n / (n - 1)) :=
      Real.rpow_lt_rpow (div_nonneg hm0.le hM.le) hr_lt (div_pos (by linarith) (sub_pos.mpr hn))
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hp hc_pos) hM
  refine ⟨hT3_hi, ⟨hT4_lo, hT4_hi⟩, ⟨hT5_lo, hT5_hi⟩, ⟨hT6_lo, hT6_hi⟩, ⟨hT7_lo, hT7_hi⟩,
    ⟨hmono34, hmono45, hmono56, hmono67⟩, fun mχ hm0 hmlt ↦ ?_⟩
  exact ⟨(hT_lt (n := 3) (by norm_num) hm0 hmlt).trans hT3_hi,
    (hT_lt (n := 4) (by norm_num) hm0 hmlt).trans hT4_hi,
    (hT_lt (n := 5) (by norm_num) hm0 hmlt).trans hT5_hi,
    (hT_lt (n := 6) (by norm_num) hm0 hmlt).trans hT6_hi,
    (hT_lt (n := 7) (by norm_num) hm0 hmlt).trans hT7_hi⟩

/-- Certified Table I BBN viability thresholds (`T_reh^max > 5 × 10⁻²² M_pl`, i.e., `> 1 MeV`)
for `n = 3, 4, 5, 6, 7` at `λ = 5 × 10⁻¹¹` (`main.tex:1076–1116`), establishing explicit nonempty
mass windows below `10⁻⁷ M_pl`. -/
theorem bornTable_bbn_lower_bounds {Mpl : ℝ} (hM : 0 < Mpl) :
    let T : ℝ → ℝ → ℝ := fun n mχ ↦
      reheatingTempMax gRehSM (bornTModelThetaOneExact (5 * (10 : ℝ) ^ (-11 : ℝ)) mχ Mpl n)
        (Real.sqrt (5 * (10 : ℝ) ^ (-11 : ℝ) / 2) * (1 - bornTModelRatio n) ^ n * Mpl) Mpl n
    (∀ mχ, (5.1 * (10 : ℝ) ^ (-9 : ℝ)) * Mpl < mχ → 5 * (10 : ℝ) ^ (-22 : ℝ) * Mpl < T 3 mχ) ∧
    (∀ mχ, (8.8 * (10 : ℝ) ^ (-10 : ℝ)) * Mpl < mχ → 5 * (10 : ℝ) ^ (-22 : ℝ) * Mpl < T 4 mχ) ∧
    (∀ mχ, (3.2 * (10 : ℝ) ^ (-10 : ℝ)) * Mpl < mχ → 5 * (10 : ℝ) ^ (-22 : ℝ) * Mpl < T 5 mχ) ∧
    (∀ mχ, (1.6 * (10 : ℝ) ^ (-10 : ℝ)) * Mpl < mχ → 5 * (10 : ℝ) ^ (-22 : ℝ) * Mpl < T 6 mχ) ∧
    (∀ mχ, (9.7 * (10 : ℝ) ^ (-11 : ℝ)) * Mpl < mχ →
      5 * (10 : ℝ) ^ (-22 : ℝ) * Mpl < T 7 mχ) := by
  intro T
  obtain ⟨h3_lo, _⟩ := bornTableCoeff_n3_bounds
  obtain ⟨h4_lo, _⟩ := bornTableCoeff_n4_bounds
  obtain ⟨h5_lo, _⟩ := bornTableCoeff_n5_bounds
  obtain ⟨h6_lo, _⟩ := bornTableCoeff_n6_bounds
  obtain ⟨h7_lo, _⟩ := bornTableCoeff_n7_bounds
  refine ⟨fun mχ hm ↦ ?_, fun mχ hm ↦ ?_, fun mχ hm ↦ ?_, fun mχ hm ↦ ?_, fun mχ hm ↦ ?_⟩
  · have hm_pos : 0 < mχ := lt_trans (by positivity) hm
    dsimp only [T]
    rw [bornTModelReheatingTempMax_eq_coeff hm_pos.le hM (by norm_num)]
    have hr : (5.1 * (10 : ℝ) ^ (-9 : ℝ)) < mχ / Mpl := (lt_div_iff₀ hM).mpr hm
    have hp : (5.1 * (10 : ℝ) ^ (-9 : ℝ)) ^ 3 < (mχ / Mpl) ^ (2 * (3 : ℝ) / (3 - 1)) := by
      rw [show 2 * (3 : ℝ) / (3 - 1) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      exact pow_lt_pow_left₀ hr (by norm_num) (by norm_num)
    calc 5 * (10 : ℝ) ^ (-22 : ℝ) * Mpl
        < 3900 * (5.1 * (10 : ℝ) ^ (-9 : ℝ)) ^ 3 * Mpl :=
          mul_lt_mul_of_pos_right (by norm_num) hM
      _ < _ := by gcongr
  · have hm_pos : 0 < mχ := lt_trans (by positivity) hm
    dsimp only [T]
    rw [bornTModelReheatingTempMax_eq_coeff hm_pos.le hM (by norm_num)]
    have hr : (8.8 * (10 : ℝ) ^ (-10 : ℝ)) < mχ / Mpl := (lt_div_iff₀ hM).mpr hm
    have hnum : (7.05 * (10 : ℝ) ^ (-25 : ℝ)) <
        (8.8 * (10 : ℝ) ^ (-10 : ℝ)) ^ (2 * (4 : ℝ) / (4 - 1)) := by
      rw [show 2 * (4 : ℝ) / (4 - 1) = (8 : ℝ) / 3 by norm_num]
      exact lt_rpow_div_of_pow_lt (p := 8) (q := 3) (by positivity) (by norm_num) (by norm_num)
    have hp : (7.05 * (10 : ℝ) ^ (-25 : ℝ)) < (mχ / Mpl) ^ (2 * (4 : ℝ) / (4 - 1)) :=
      hnum.trans (Real.rpow_lt_rpow (by norm_num) hr (by norm_num))
    calc 5 * (10 : ℝ) ^ (-22 : ℝ) * Mpl
        < 710 * (7.05 * (10 : ℝ) ^ (-25 : ℝ)) * Mpl :=
          mul_lt_mul_of_pos_right (by norm_num) hM
      _ < _ := by gcongr
  · have hm_pos : 0 < mχ := lt_trans (by positivity) hm
    dsimp only [T]
    rw [bornTModelReheatingTempMax_eq_coeff hm_pos.le hM (by norm_num)]
    have hr : (3.2 * (10 : ℝ) ^ (-10 : ℝ)) < mχ / Mpl := (lt_div_iff₀ hM).mpr hm
    have hnum : (1.83 * (10 : ℝ) ^ (-24 : ℝ)) <
        (3.2 * (10 : ℝ) ^ (-10 : ℝ)) ^ (2 * (5 : ℝ) / (5 - 1)) := by
      rw [show 2 * (5 : ℝ) / (5 - 1) = (5 : ℝ) / 2 by norm_num]
      exact lt_rpow_div_of_pow_lt (p := 5) (q := 2) (by positivity) (by norm_num) (by norm_num)
    have hp : (1.83 * (10 : ℝ) ^ (-24 : ℝ)) < (mχ / Mpl) ^ (2 * (5 : ℝ) / (5 - 1)) :=
      hnum.trans (Real.rpow_lt_rpow (by norm_num) hr (by norm_num))
    calc 5 * (10 : ℝ) ^ (-22 : ℝ) * Mpl
        < 290 * (1.83 * (10 : ℝ) ^ (-24 : ℝ)) * Mpl :=
          mul_lt_mul_of_pos_right (by norm_num) hM
      _ < _ := by gcongr
  · have hm_pos : 0 < mχ := lt_trans (by positivity) hm
    dsimp only [T]
    rw [bornTModelReheatingTempMax_eq_coeff hm_pos.le hM (by norm_num)]
    have hr : (1.6 * (10 : ℝ) ^ (-10 : ℝ)) < mχ / Mpl := (lt_div_iff₀ hM).mpr hm
    have hnum : (3.08 * (10 : ℝ) ^ (-24 : ℝ)) <
        (1.6 * (10 : ℝ) ^ (-10 : ℝ)) ^ (2 * (6 : ℝ) / (6 - 1)) := by
      rw [show 2 * (6 : ℝ) / (6 - 1) = (12 : ℝ) / 5 by norm_num]
      exact lt_rpow_div_of_pow_lt (p := 12) (q := 5) (by positivity) (by norm_num) (by norm_num)
    have hp : (3.08 * (10 : ℝ) ^ (-24 : ℝ)) < (mχ / Mpl) ^ (2 * (6 : ℝ) / (6 - 1)) :=
      hnum.trans (Real.rpow_lt_rpow (by norm_num) hr (by norm_num))
    calc 5 * (10 : ℝ) ^ (-22 : ℝ) * Mpl
        < 168 * (3.08 * (10 : ℝ) ^ (-24 : ℝ)) * Mpl :=
          mul_lt_mul_of_pos_right (by norm_num) hM
      _ < _ := by gcongr
  · have hm_pos : 0 < mχ := lt_trans (by positivity) hm
    dsimp only [T]
    rw [bornTModelReheatingTempMax_eq_coeff hm_pos.le hM (by norm_num)]
    have hr : (9.7 * (10 : ℝ) ^ (-11 : ℝ)) < mχ / Mpl := (lt_div_iff₀ hM).mpr hm
    have hnum : (4.323 * (10 : ℝ) ^ (-24 : ℝ)) <
        (9.7 * (10 : ℝ) ^ (-11 : ℝ)) ^ (2 * (7 : ℝ) / (7 - 1)) := by
      rw [show 2 * (7 : ℝ) / (7 - 1) = (7 : ℝ) / 3 by norm_num]
      exact lt_rpow_div_of_pow_lt (p := 7) (q := 3) (by positivity) (by norm_num) (by norm_num)
    have hp : (4.323 * (10 : ℝ) ^ (-24 : ℝ)) < (mχ / Mpl) ^ (2 * (7 : ℝ) / (7 - 1)) :=
      hnum.trans (Real.rpow_lt_rpow (by norm_num) hr (by norm_num))
    calc 5 * (10 : ℝ) ^ (-22 : ℝ) * Mpl
        < 116 * (4.323 * (10 : ℝ) ^ (-24 : ℝ)) * Mpl :=
          mul_lt_mul_of_pos_right (by norm_num) hM
      _ < _ := by gcongr

end Papers.arxiv_2411_01671
