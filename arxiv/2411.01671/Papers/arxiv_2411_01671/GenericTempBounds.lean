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
import Papers.arxiv_2411_01671.ModeEnergyBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Generic Maximum Reheating Temperature Upper Bounds

Formalizes the cancellation of `H_END`, uniform `n ≥ 2` upper bound, `n → ∞` convergence, and
numerical `≤ 2e-9 * M_pl` upper bound on the maximum gravitational reheating temperature from
Section IV of `arXiv:2411.01671v1` ("Gravitational reheating formulas and bounds in oscillating
backgrounds" by J. de Haro, L. Aresté Saló, and S. Pan), under standard Lean axioms.

## Main results

* `thetaOneUpper_rpow_mul_sqrt_eq`, `reheatingTempMax_hubble_cancel`,
  `reheatingTempMax_le_hubble_cancel`: exact cancellation of `H_END` when substituting the
  generic upper bound on `Θ₁`.
* `reheatingTempMax_approx_le_twenty`, `reheatingTempMax_gRehSM_le_twenty`: uniform `n ≥ 2`
  bound `≤ 20 * (10 ^ 4 * mχ / M_pl) ^ ((n + 1) / (2 * (n - 1))) * mχ`.
* `tendsto_reheatingTempUpper_atTop`, `reheatingTempMax_approx_le_infty_le_numerical`,
  `reheatingTempMax_gRehSM_le_infty_le_numerical`: `n → ∞` limit and `≤ 2e-9 * M_pl` bound for
  `0 < mχ ≤ 1e-7 * M_pl`. Exact `(90 / (π ^ 2 * g_reh)) ^ (1 / 4)` bounds are kept distinct from
  `5e-1` approximations since `(90 / (π ^ 2 * 106.75)) ^ (1 / 4) ≈ 0.5406 > 0.5`.
-/

public section

namespace Papers.arxiv_2411_01671

/-- Exact algebraic cancellation of `H_END` when substituting the `Θ₁` upper bound into
`Θ₁ ^ (n / (2 * (n - 1))) * √(H_END * M_pl)` for `n > 1`. -/
lemma thetaOneUpper_rpow_mul_sqrt_eq {mχ H_END Mpl n : ℝ}
    (hn : 1 < n) (hm : 0 < mχ) (hHE : 0 < H_END) (hM : 0 < Mpl) :
    ((1 / (96 * Real.pi ^ 2)) * (10 : ℝ) ^ (7 * (n + 1) / n) *
        mχ ^ ((3 * n - 1) / n) * H_END ^ ((1 - n) / n) / Mpl ^ 2) ^ (n / (2 * (n - 1))) *
        Real.sqrt (H_END * Mpl) =
      ((1 / (96 * Real.pi ^ 2)) ^ n * (10 ^ 7 * mχ / Mpl) ^ (n + 1)) ^ (1 / (2 * (n - 1))) *
        mχ := by
  have hn0 : n ≠ 0 := by linarith
  have hnm1 : n - 1 ≠ 0 := by linarith
  have hc_pos : 0 < (1 : ℝ) / (96 * Real.pi ^ 2) := by positivity
  have h10_pos : 0 < (10 : ℝ) ^ (7 * (n + 1) / n) := Real.rpow_pos_of_pos (by norm_num) _
  have hm_pow_pos : 0 < mχ ^ ((3 * n - 1) / n) := Real.rpow_pos_of_pos hm _
  have hH_pow_pos : 0 < H_END ^ ((1 - n) / n) := Real.rpow_pos_of_pos hHE _
  have hM2_pos : 0 < Mpl ^ 2 := sq_pos_of_pos hM
  let p : ℝ := n / (2 * (n - 1))
  let q : ℝ := 1 / (2 * (n - 1))
  have hp_eq : p = n * q := by simp only [p, q]; ring
  rw [Real.div_rpow (by positivity) hM2_pos.le,
    Real.mul_rpow (by positivity) hH_pow_pos.le,
    Real.mul_rpow (by positivity) hm_pow_pos.le,
    Real.mul_rpow hc_pos.le h10_pos.le]
  have hc_term : (1 / (96 * Real.pi ^ 2)) ^ p = ((1 / (96 * Real.pi ^ 2)) ^ n) ^ q := by
    rw [← Real.rpow_mul hc_pos.le, hp_eq, mul_comm n q]
  have h10_term : ((10 : ℝ) ^ (7 * (n + 1) / n)) ^ p =
      ((10 : ℝ) ^ 7) ^ ((n + 1) * q) := by
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (10 : ℝ) 7,
      ← Real.rpow_mul (by norm_num)]
    congr 1
    simp only [p, q]
    field_simp [hn0, hnm1]
    ring
  have hm_term : (mχ ^ ((3 * n - 1) / n)) ^ p = mχ ^ ((n + 1) * q) * mχ := by
    rw [← Real.rpow_mul hm.le, ← Real.rpow_add_one hm.ne']
    congr 1
    simp only [p, q]
    field_simp [hn0, hnm1]
    ring
  have hH_term : (H_END ^ ((1 - n) / n)) ^ p * Real.sqrt H_END = 1 := by
    rw [← Real.rpow_mul hHE.le, Real.sqrt_eq_rpow, ← Real.rpow_add hHE]
    have hexp : (1 - n) / n * p + (1 / 2 : ℝ) = 0 := by
      simp only [p]
      field_simp [hn0, hnm1]
      ring
    rw [hexp, Real.rpow_zero]
  have hM_term : Real.sqrt Mpl / (Mpl ^ 2) ^ p = (Mpl ^ ((n + 1) * q))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast Mpl 2, ← Real.rpow_mul hM.le,
      ← Real.rpow_sub hM, ← Real.rpow_neg hM.le]
    congr 1
    simp only [p, q]
    field_simp [hnm1]
    ring
  rw [Real.sqrt_mul hHE.le, hc_term, h10_term, hm_term]
  have hcomb :
      ((1 / (96 * Real.pi ^ 2)) ^ n) ^ q * ((10 : ℝ) ^ 7) ^ ((n + 1) * q) *
          (mχ ^ ((n + 1) * q) * mχ) *
          ((H_END ^ ((1 - n) / n)) ^ p) / (Mpl ^ 2) ^ p *
          (Real.sqrt H_END * Real.sqrt Mpl) =
        ((1 / (96 * Real.pi ^ 2)) ^ n) ^ q *
          (((10 : ℝ) ^ 7) ^ ((n + 1) * q) * mχ ^ ((n + 1) * q) *
            (Real.sqrt Mpl / (Mpl ^ 2) ^ p)) *
          ((H_END ^ ((1 - n) / n)) ^ p * Real.sqrt H_END) * mχ := by
    ring
  rw [hcomb, hH_term, mul_one, hM_term]
  have hfrac_term : ((10 : ℝ) ^ 7) ^ ((n + 1) * q) * mχ ^ ((n + 1) * q) *
      (Mpl ^ ((n + 1) * q))⁻¹ = ((10 ^ 7 * mχ / Mpl) ^ (n + 1)) ^ q := by
    have h10m_pos : 0 < (10 : ℝ) ^ 7 * mχ := by positivity
    rw [← Real.mul_rpow (by positivity) hm.le, ← div_eq_mul_inv,
      ← Real.div_rpow h10m_pos.le hM.le, ← Real.rpow_mul (by positivity)]
  rw [hfrac_term,
    ← Real.mul_rpow (Real.rpow_nonneg hc_pos.le _) (Real.rpow_nonneg (by positivity) _)]

/-- Exact cancellation of `H_END` in `reheatingTempMax` at the `Θ₁` upper bound. -/
lemma reheatingTempMax_hubble_cancel {gReh mχ H_END Mpl n : ℝ}
    (hn : 1 < n) (hm : 0 < mχ) (hHE : 0 < H_END) (hM : 0 < Mpl) :
    reheatingTempMax gReh
        ((1 / (96 * Real.pi ^ 2)) * (10 : ℝ) ^ (7 * (n + 1) / n) *
          mχ ^ ((3 * n - 1) / n) * H_END ^ ((1 - n) / n) / Mpl ^ 2)
        H_END Mpl n =
      reheatingTempPrefactor gReh *
        ((1 / (96 * Real.pi ^ 2)) ^ n * (10 ^ 7 * mχ / Mpl) ^ (n + 1)) ^ (1 / (2 * (n - 1))) *
        mχ := by
  rw [reheatingTempMax_apply, mul_assoc, thetaOneUpper_rpow_mul_sqrt_eq hn hm hHE hM, mul_assoc]

/-- Upper bound on `reheatingTempMax` whenever `0 ≤ Θ₁` is bounded by the `Θ₁` upper bound,
with `H_END` cancelling completely. -/
lemma reheatingTempMax_le_hubble_cancel {gReh Θ₁ mχ H_END Mpl n : ℝ}
    (hn : 1 < n) (hg : 0 < gReh) (hm : 0 < mχ) (hHE : 0 < H_END) (hM : 0 < Mpl)
    (hΘ_nn : 0 ≤ Θ₁)
    (hΘ_le : Θ₁ ≤ (1 / (96 * Real.pi ^ 2)) * (10 : ℝ) ^ (7 * (n + 1) / n) *
      mχ ^ ((3 * n - 1) / n) * H_END ^ ((1 - n) / n) / Mpl ^ 2) :
    reheatingTempMax gReh Θ₁ H_END Mpl n ≤
      reheatingTempPrefactor gReh *
        ((1 / (96 * Real.pi ^ 2)) ^ n * (10 ^ 7 * mχ / Mpl) ^ (n + 1)) ^ (1 / (2 * (n - 1))) *
        mχ := by
  have hexp_nn : 0 ≤ n / (2 * (n - 1)) := by positivity
  have hrpow_le := Real.rpow_le_rpow hΘ_nn hΘ_le hexp_nn
  have hpre_nn : 0 ≤ reheatingTempPrefactor gReh := (reheatingTempPrefactor_pos hg).le
  have hsqrt_nn : 0 ≤ Real.sqrt (H_END * Mpl) := Real.sqrt_nonneg _
  rw [reheatingTempMax_apply]
  calc
    reheatingTempPrefactor gReh * Θ₁ ^ (n / (2 * (n - 1))) * Real.sqrt (H_END * Mpl)
        ≤ reheatingTempPrefactor gReh *
            ((1 / (96 * Real.pi ^ 2)) * (10 : ℝ) ^ (7 * (n + 1) / n) *
              mχ ^ ((3 * n - 1) / n) * H_END ^ ((1 - n) / n) / Mpl ^ 2) ^ (n / (2 * (n - 1))) *
            Real.sqrt (H_END * Mpl) := by
          gcongr
    _ = reheatingTempPrefactor gReh *
          ((1 / (96 * Real.pi ^ 2)) ^ n * (10 ^ 7 * mχ / Mpl) ^ (n + 1)) ^ (1 / (2 * (n - 1))) *
          mχ := by
        rw [← reheatingTempMax_apply, reheatingTempMax_hubble_cancel hn hm hHE hM]

/-- Monotonicity bound on the `(n)`-dependent constant for all `n ≥ 2`:
`((1 / (96 * π ^ 2)) ^ n * (10 ^ 7 * mχ / M_pl) ^ (n + 1)) ^ (1 / (2 * (n - 1)))`
`≤ (10 ^ (9 / 2) / (96 * π ^ 2)) * (10 ^ 4 * mχ / M_pl) ^ ((n + 1) / (2 * (n - 1)))`. -/
lemma rpow_prefactor_le_of_two_le {mχ Mpl n : ℝ}
    (hn : 2 ≤ n) (hm : 0 < mχ) (hM : 0 < Mpl) :
    ((1 / (96 * Real.pi ^ 2)) ^ n * (10 ^ 7 * mχ / Mpl) ^ (n + 1)) ^ (1 / (2 * (n - 1))) ≤
      ((10 : ℝ) ^ ((9 : ℝ) / 2) / (96 * Real.pi ^ 2)) *
        (10 ^ 4 * mχ / Mpl) ^ ((n + 1) / (2 * (n - 1))) := by
  have hc_pos : 0 < (1 : ℝ) / (96 * Real.pi ^ 2) := by positivity
  have ha_pos : 0 < (10 : ℝ) ^ 4 * mχ / Mpl := by positivity
  have h10_7 : (10 : ℝ) ^ 7 * mχ / Mpl = (10 : ℝ) ^ 3 * (10 ^ 4 * mχ / Mpl) := by ring
  have hnm1_pos : 0 < n - 1 := by linarith
  let u : ℝ := 1 / (n - 1)
  have hu_pos : 0 < u := by positivity
  have hu_le : u ≤ 1 := by simp only [u]; rw [div_le_one hnm1_pos]; linarith
  have hexp_c : n / (2 * (n - 1)) = 1 / 2 + u / 2 := by
    simp only [u]; field_simp [hnm1_pos.ne']; ring
  have hexp_10 : 3 * (n + 1) / (2 * (n - 1)) = 3 / 2 + 3 * u := by
    simp only [u]; field_simp [hnm1_pos.ne']; ring
  have hsplit :
      ((1 / (96 * Real.pi ^ 2)) ^ n * (10 ^ 7 * mχ / Mpl) ^ (n + 1)) ^ (1 / (2 * (n - 1))) =
        (1 / (96 * Real.pi ^ 2)) ^ (n / (2 * (n - 1))) *
          (10 : ℝ) ^ (3 * (n + 1) / (2 * (n - 1))) *
          (10 ^ 4 * mχ / Mpl) ^ ((n + 1) / (2 * (n - 1))) := by
    have hA : ((1 / (96 * Real.pi ^ 2)) ^ n) ^ (1 / (2 * (n - 1))) =
        (1 / (96 * Real.pi ^ 2)) ^ (n / (2 * (n - 1))) := by
      rw [← Real.rpow_mul hc_pos.le]
      congr 1
      ring
    have hB : ((10 : ℝ) ^ 3 * (10 ^ 4 * mχ / Mpl)) ^ (n + 1) =
        (10 : ℝ) ^ (3 * (n + 1)) * (10 ^ 4 * mχ / Mpl) ^ (n + 1) := by
      rw [Real.mul_rpow (by positivity) ha_pos.le,
        ← Real.rpow_natCast (10 : ℝ) 3, Nat.cast_ofNat, ← Real.rpow_mul (by norm_num)]
    have hC : ((10 : ℝ) ^ (3 * (n + 1))) ^ (1 / (2 * (n - 1))) =
        (10 : ℝ) ^ (3 * (n + 1) / (2 * (n - 1))) := by
      rw [← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    have hD : ((10 ^ 4 * mχ / Mpl) ^ (n + 1)) ^ (1 / (2 * (n - 1))) =
        (10 ^ 4 * mχ / Mpl) ^ ((n + 1) / (2 * (n - 1))) := by
      rw [← Real.rpow_mul ha_pos.le]
      congr 1
      ring
    rw [h10_7, hB,
      Real.mul_rpow (Real.rpow_nonneg hc_pos.le _)
        (mul_nonneg (by positivity) (Real.rpow_nonneg ha_pos.le _)),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg ha_pos.le _),
      hA, hC, hD, ← mul_assoc]
  rw [hsplit]
  have hconst_eq :
      (1 / (96 * Real.pi ^ 2)) ^ (n / (2 * (n - 1))) * (10 : ℝ) ^ (3 * (n + 1) / (2 * (n - 1))) =
        ((1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) * (10 : ℝ) ^ ((3 : ℝ) / 2)) *
          ((1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) * (10 : ℝ) ^ 3) ^ u := by
    have hrhs3 : ((10 : ℝ) ^ 3) ^ u = (10 : ℝ) ^ (3 * u) := by
      rw [← Real.rpow_natCast (10 : ℝ) 3, Nat.cast_ofNat, ← Real.rpow_mul (by norm_num)]
    rw [hexp_c, hexp_10, Real.rpow_add hc_pos, Real.rpow_add (by norm_num),
      Real.mul_rpow (Real.rpow_nonneg hc_pos.le _) (by positivity),
      ← Real.rpow_mul hc_pos.le, show (1 / 2 : ℝ) * u = u / 2 by ring, hrhs3]
    ring
  have hbase_ge_one : 1 ≤ (1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) * (10 : ℝ) ^ 3 := by
    rw [← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv, inv_mul_eq_div,
      le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)), one_mul]
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hsq : 96 * Real.pi ^ 2 ≤ ((10 : ℝ) ^ 3) ^ 2 := by nlinarith [Real.pi_pos]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have hmono_u : ((1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) * (10 : ℝ) ^ 3) ^ u ≤
      (1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) * (10 : ℝ) ^ 3 := by
    calc
      ((1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) * (10 : ℝ) ^ 3) ^ u
          ≤ ((1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) * (10 : ℝ) ^ 3) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hbase_ge_one hu_le
      _ = (1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) * (10 : ℝ) ^ 3 := Real.rpow_one _
  have hconst_le :
      (1 / (96 * Real.pi ^ 2)) ^ (n / (2 * (n - 1))) * (10 : ℝ) ^ (3 * (n + 1) / (2 * (n - 1))) ≤
        (10 : ℝ) ^ ((9 : ℝ) / 2) / (96 * Real.pi ^ 2) := by
    rw [hconst_eq]
    have h1 :
        ((1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) * (10 : ℝ) ^ ((3 : ℝ) / 2)) *
            ((1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) * (10 : ℝ) ^ 3) ^ u ≤
          ((1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) * (10 : ℝ) ^ ((3 : ℝ) / 2)) *
            ((1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) * (10 : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hmono_u (by positivity)
    have hid :
        ((1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) * (10 : ℝ) ^ ((3 : ℝ) / 2)) *
            ((1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) * (10 : ℝ) ^ 3) =
          (10 : ℝ) ^ ((9 : ℝ) / 2) / (96 * Real.pi ^ 2) := by
      have hc_half : (1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) *
          (1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) = 1 / (96 * Real.pi ^ 2) := by
        rw [← Real.rpow_add hc_pos]
        norm_num
      have h10_half : (10 : ℝ) ^ ((3 : ℝ) / 2) * (10 : ℝ) ^ 3 = (10 : ℝ) ^ ((9 : ℝ) / 2) := by
        rw [← Real.rpow_natCast (10 : ℝ) 3, ← Real.rpow_add (by norm_num)]
        norm_num
      calc
        ((1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) * (10 : ℝ) ^ ((3 : ℝ) / 2)) *
            ((1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) * (10 : ℝ) ^ 3)
            = ((1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) *
                (1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2)) *
                ((10 : ℝ) ^ ((3 : ℝ) / 2) * (10 : ℝ) ^ 3) := by ring
        _ = (1 / (96 * Real.pi ^ 2)) * (10 : ℝ) ^ ((9 : ℝ) / 2) := by rw [hc_half, h10_half]
        _ = (10 : ℝ) ^ ((9 : ℝ) / 2) / (96 * Real.pi ^ 2) := by ring
    exact h1.trans_eq hid
  exact mul_le_mul_of_nonneg_right hconst_le (Real.rpow_nonneg ha_pos.le _)

/-- Numerical inequality `(5e-1) * (10 ^ (9 / 2) / (96 * π ^ 2)) ≤ 20`. -/
lemma half_mul_tenPow_div_96piSq_le_twenty :
    (5 * (10 : ℝ) ^ (-1 : ℝ)) * ((10 : ℝ) ^ ((9 : ℝ) / 2) / (96 * Real.pi ^ 2)) ≤ 20 := by
  have hhalf : (5 * (10 : ℝ) ^ (-1 : ℝ)) = 1 / 2 := by norm_num
  rw [hhalf, div_mul_div_comm, one_mul, div_le_iff₀ (by positivity)]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hpow9 : ((10 : ℝ) ^ ((9 : ℝ) / 2)) ^ 2 = (10 : ℝ) ^ (9 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hrhs_sq : (10 : ℝ) ^ (9 : ℕ) ≤ (20 * (2 * (96 * Real.pi ^ 2))) ^ 2 := by
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    have h9 : (10 : ℝ) ^ (9 : ℕ) ≤ (20 * (2 * (96 * (9 : ℝ)))) ^ 2 := by norm_num
    nlinarith [sq_nonneg Real.pi]
  nlinarith [sq_nonneg ((10 : ℝ) ^ ((9 : ℝ) / 2) - 20 * (2 * (96 * Real.pi ^ 2))),
    Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 10) ((9 : ℝ) / 2)]

/-- Numerical inequality `reheatingTempPrefactor gRehSM * (10 ^ (9 / 2) / (96 * π ^ 2)) ≤ 20`.
-/
lemma prefactorSM_mul_tenPow_div_96piSq_le_twenty :
    reheatingTempPrefactor gRehSM * ((10 : ℝ) ^ ((9 : ℝ) / 2) / (96 * Real.pi ^ 2)) ≤ 20 := by
  have hpre : reheatingTempPrefactor gRehSM < 0.55 := reheatingTempPrefactor_gRehSM_lt
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  have hfrac_nn : 0 ≤ (10 : ℝ) ^ ((9 : ℝ) / 2) / (96 * Real.pi ^ 2) := by positivity
  have h1 :
      reheatingTempPrefactor gRehSM * ((10 : ℝ) ^ ((9 : ℝ) / 2) / (96 * Real.pi ^ 2)) ≤
        0.55 * ((10 : ℝ) ^ ((9 : ℝ) / 2) / (96 * Real.pi ^ 2)) :=
    mul_le_mul_of_nonneg_right hpre.le hfrac_nn
  have h2 : 0.55 * ((10 : ℝ) ^ ((9 : ℝ) / 2) / (96 * Real.pi ^ 2)) ≤ 20 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have hpow9 : ((10 : ℝ) ^ ((9 : ℝ) / 2)) ^ 2 = (10 : ℝ) ^ (9 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hsq_pi : 3.14 ^ 2 < Real.pi ^ 2 := by nlinarith
    have hrhs_sq : (0.55 * (10 : ℝ) ^ ((9 : ℝ) / 2)) ^ 2 ≤ (20 * (96 * Real.pi ^ 2)) ^ 2 := by
      have hnum : (0.55 : ℝ) ^ 2 * (10 : ℝ) ^ (9 : ℕ) ≤ (20 * (96 * (3.14 : ℝ) ^ 2)) ^ 2 := by
        norm_num
      have hrhs_mono : (20 * (96 * (3.14 : ℝ) ^ 2)) ^ 2 ≤ (20 * (96 * Real.pi ^ 2)) ^ 2 := by
        nlinarith
      calc
        (0.55 * (10 : ℝ) ^ ((9 : ℝ) / 2)) ^ 2 = (0.55 : ℝ) ^ 2 * (10 : ℝ) ^ (9 : ℕ) := by
          rw [mul_pow, hpow9]
        _ ≤ (20 * (96 * (3.14 : ℝ) ^ 2)) ^ 2 := hnum
        _ ≤ (20 * (96 * Real.pi ^ 2)) ^ 2 := hrhs_mono
    nlinarith [sq_nonneg (0.55 * (10 : ℝ) ^ ((9 : ℝ) / 2) - 20 * (96 * Real.pi ^ 2)),
      Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 10) ((9 : ℝ) / 2)]
  exact h1.trans h2

/-- Generic `5e-1`-prefactor upper bound for all `n ≥ 2`:
`5e-1 * ((1 / (96 * π ^ 2)) ^ n * (10 ^ 7 * mχ / M_pl) ^ (n + 1)) ^ (1 / (2 * (n - 1))) * mχ`
`≤ 20 * (10 ^ 4 * mχ / M_pl) ^ ((n + 1) / (2 * (n - 1))) * mχ`. -/
lemma reheatingTempMax_approx_le_twenty {mχ Mpl n : ℝ}
    (hn : 2 ≤ n) (hm : 0 < mχ) (hM : 0 < Mpl) :
    (5 * (10 : ℝ) ^ (-1 : ℝ)) *
        ((1 / (96 * Real.pi ^ 2)) ^ n * (10 ^ 7 * mχ / Mpl) ^ (n + 1)) ^ (1 / (2 * (n - 1))) *
        mχ ≤
      20 * (10 ^ 4 * mχ / Mpl) ^ ((n + 1) / (2 * (n - 1))) * mχ := by
  have h1 := rpow_prefactor_le_of_two_le hn hm hM
  have h2 := half_mul_tenPow_div_96piSq_le_twenty
  have ha_nn : 0 ≤ (10 ^ 4 * mχ / Mpl) ^ ((n + 1) / (2 * (n - 1))) :=
    Real.rpow_nonneg (by positivity) _
  calc
    (5 * (10 : ℝ) ^ (-1 : ℝ)) *
        ((1 / (96 * Real.pi ^ 2)) ^ n * (10 ^ 7 * mχ / Mpl) ^ (n + 1)) ^ (1 / (2 * (n - 1))) *
        mχ
        ≤ (5 * (10 : ℝ) ^ (-1 : ℝ)) *
            (((10 : ℝ) ^ ((9 : ℝ) / 2) / (96 * Real.pi ^ 2)) *
              (10 ^ 4 * mχ / Mpl) ^ ((n + 1) / (2 * (n - 1)))) * mχ := by gcongr
    _ = ((5 * (10 : ℝ) ^ (-1 : ℝ)) * ((10 : ℝ) ^ ((9 : ℝ) / 2) / (96 * Real.pi ^ 2))) *
          (10 ^ 4 * mχ / Mpl) ^ ((n + 1) / (2 * (n - 1))) * mχ := by ring
    _ ≤ 20 * (10 ^ 4 * mχ / Mpl) ^ ((n + 1) / (2 * (n - 1))) * mχ := by gcongr

/-- Exact-prefactor Standard Model upper bound for all `n ≥ 2`:
`reheatingTempMax gRehSM Θ₁ H_END M_pl n`
`≤ 20 * (10 ^ 4 * mχ / M_pl) ^ ((n + 1) / (2 * (n - 1))) * mχ`. -/
lemma reheatingTempMax_gRehSM_le_twenty {Θ₁ mχ H_END Mpl n : ℝ}
    (hn : 2 ≤ n) (hm : 0 < mχ) (hHE : 0 < H_END) (hM : 0 < Mpl)
    (hΘ_nn : 0 ≤ Θ₁)
    (hΘ_le : Θ₁ ≤ (1 / (96 * Real.pi ^ 2)) * (10 : ℝ) ^ (7 * (n + 1) / n) *
      mχ ^ ((3 * n - 1) / n) * H_END ^ ((1 - n) / n) / Mpl ^ 2) :
    reheatingTempMax gRehSM Θ₁ H_END Mpl n ≤
      20 * (10 ^ 4 * mχ / Mpl) ^ ((n + 1) / (2 * (n - 1))) * mχ := by
  have hn1 : 1 < n := by linarith
  have h1 := reheatingTempMax_le_hubble_cancel hn1 gRehSM_pos hm hHE hM hΘ_nn hΘ_le
  have h2 := rpow_prefactor_le_of_two_le hn hm hM
  have h3 := prefactorSM_mul_tenPow_div_96piSq_le_twenty
  have hpre_nn : 0 ≤ reheatingTempPrefactor gRehSM :=
    (reheatingTempPrefactor_pos gRehSM_pos).le
  have ha_nn : 0 ≤ (10 ^ 4 * mχ / Mpl) ^ ((n + 1) / (2 * (n - 1))) :=
    Real.rpow_nonneg (by positivity) _
  calc
    reheatingTempMax gRehSM Θ₁ H_END Mpl n
        ≤ reheatingTempPrefactor gRehSM *
            ((1 / (96 * Real.pi ^ 2)) ^ n * (10 ^ 7 * mχ / Mpl) ^ (n + 1)) ^
              (1 / (2 * (n - 1))) * mχ := h1
    _ ≤ reheatingTempPrefactor gRehSM *
          (((10 : ℝ) ^ ((9 : ℝ) / 2) / (96 * Real.pi ^ 2)) *
            (10 ^ 4 * mχ / Mpl) ^ ((n + 1) / (2 * (n - 1)))) * mχ := by gcongr
    _ = (reheatingTempPrefactor gRehSM * ((10 : ℝ) ^ ((9 : ℝ) / 2) / (96 * Real.pi ^ 2))) *
          (10 ^ 4 * mχ / Mpl) ^ ((n + 1) / (2 * (n - 1))) * mχ := by ring
    _ ≤ 20 * (10 ^ 4 * mχ / Mpl) ^ ((n + 1) / (2 * (n - 1))) * mχ := by gcongr

/-- For `0 ≤ Θ₁ ≤ 1` and `n > 1`, `reheatingTempMax` is bounded above by the stiff-matter
`n → ∞` limit `reheatingTempMaxInfty`. -/
lemma reheatingTempMax_le_reheatingTempMaxInfty {gReh Θ₁ H_END Mpl n : ℝ}
    (hn : 1 < n) (hg : 0 < gReh) (hΘ0 : 0 ≤ Θ₁) (hΘ1 : Θ₁ ≤ 1) :
    reheatingTempMax gReh Θ₁ H_END Mpl n ≤ reheatingTempMaxInfty gReh Θ₁ H_END Mpl := by
  rw [reheatingTempMax_apply, reheatingTempMaxInfty_apply]
  have hexp_ge : (1 : ℝ) / 2 ≤ n / (2 * (n - 1)) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hrpow_le : Θ₁ ^ (n / (2 * (n - 1))) ≤ Θ₁ ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge' hΘ0 hΘ1 (by norm_num) hexp_ge
  rw [← Real.sqrt_eq_rpow] at hrpow_le
  have hsqrt_split : Real.sqrt (Θ₁ * H_END * Mpl) = Real.sqrt Θ₁ * Real.sqrt (H_END * Mpl) := by
    rw [mul_assoc, Real.sqrt_mul hΘ0]
  rw [hsqrt_split]
  have hpre_nn : 0 ≤ reheatingTempPrefactor gReh := (reheatingTempPrefactor_pos hg).le
  have hHM_nn : 0 ≤ Real.sqrt (H_END * Mpl) := Real.sqrt_nonneg _
  calc
    reheatingTempPrefactor gReh * Θ₁ ^ (n / (2 * (n - 1))) * Real.sqrt (H_END * Mpl)
        ≤ reheatingTempPrefactor gReh * Real.sqrt Θ₁ * Real.sqrt (H_END * Mpl) := by gcongr
    _ = reheatingTempPrefactor gReh * (Real.sqrt Θ₁ * Real.sqrt (H_END * Mpl)) := by ring

/-- Exact algebraic form of the `n → ∞` temperature upper bound:
`5e-1 * √(Θ₁_inf * H_END * M_pl) = (5 / (4 * π)) * 10 ^ 2 * √(5 * mχ / (3 * M_pl)) * mχ`. -/
lemma reheatingTempInfty_approx_eq {mχ H_END Mpl : ℝ}
    (hm : 0 ≤ mχ) (hHE : 0 < H_END) (hM : 0 < Mpl) :
    (5 * (10 : ℝ) ^ (-1 : ℝ)) *
        Real.sqrt (((1 / (96 * Real.pi ^ 2)) * 10 ^ 7 * mχ ^ 3 / (H_END * Mpl ^ 2)) *
          H_END * Mpl) =
      (5 / (4 * Real.pi)) * 10 ^ 2 * Real.sqrt (5 * mχ / (3 * Mpl)) * mχ := by
  have hrad_eq :
      ((1 / (96 * Real.pi ^ 2)) * 10 ^ 7 * mχ ^ 3 / (H_END * Mpl ^ 2)) * H_END * Mpl =
        (10 ^ 3 / (4 * Real.pi) * mχ) ^ 2 * (5 * mχ / (3 * Mpl)) := by
    field_simp [hHE.ne', hM.ne', Real.pi_ne_zero]
    ring
  rw [hrad_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  norm_num
  ring

/-- Exact prefactor form of the `n → ∞` temperature upper bound:
`reheatingTempMaxInfty gReh Θ₁_inf H_END M_pl =`
`reheatingTempPrefactor gReh * (1 / (4 * π)) * 10 ^ 3 * √(5 * mχ / (3 * M_pl)) * mχ`. -/
lemma reheatingTempMaxInfty_exact_eq {gReh mχ H_END Mpl : ℝ}
    (hm : 0 ≤ mχ) (hHE : 0 < H_END) (hM : 0 < Mpl) :
    reheatingTempMaxInfty gReh
        ((1 / (96 * Real.pi ^ 2)) * 10 ^ 7 * mχ ^ 3 / (H_END * Mpl ^ 2)) H_END Mpl =
      reheatingTempPrefactor gReh * (1 / (4 * Real.pi)) * 10 ^ 3 *
        Real.sqrt (5 * mχ / (3 * Mpl)) * mχ := by
  rw [reheatingTempMaxInfty_apply]
  have hrad_eq :
      ((1 / (96 * Real.pi ^ 2)) * 10 ^ 7 * mχ ^ 3 / (H_END * Mpl ^ 2)) * H_END * Mpl =
        (10 ^ 3 / (4 * Real.pi) * mχ) ^ 2 * (5 * mχ / (3 * Mpl)) := by
    field_simp [hHE.ne', hM.ne', Real.pi_ne_zero]
    ring
  rw [hrad_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  ring

/-- Convergence of the `H_END`-independent upper bound as `n → ∞` to the stiff-matter bound
`(1 / (4 * π)) * 10 ^ 3 * √(5 * mχ / (3 * M_pl)) * mχ` (before multiplying by `5e-1` or
`reheatingTempPrefactor gReh`). -/
lemma tendsto_reheatingTempCore_atTop {mχ Mpl : ℝ} (hm : 0 < mχ) (hM : 0 < Mpl) :
    Filter.Tendsto
      (fun n : ℝ ↦
        ((1 / (96 * Real.pi ^ 2)) ^ n * (10 ^ 7 * mχ / Mpl) ^ (n + 1)) ^ (1 / (2 * (n - 1))) *
          mχ)
      Filter.atTop
      (nhds ((1 / (4 * Real.pi)) * 10 ^ 3 * Real.sqrt (5 * mχ / (3 * Mpl)) * mχ)) := by
  have hc_pos : 0 < (1 : ℝ) / (96 * Real.pi ^ 2) := by positivity
  have ha_pos : 0 < (10 : ℝ) ^ 7 * mχ / Mpl := by positivity
  have ht1 : Filter.Tendsto (fun n : ℝ ↦ n / (2 * (n - 1))) Filter.atTop (nhds ((1 : ℝ) / 2)) := by
    have hinv : Filter.Tendsto (fun n : ℝ ↦ (1 : ℝ) - 1 / n) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Filter.tendsto_id)
    have hdiv : Filter.Tendsto (fun n : ℝ ↦ (1 : ℝ) / (2 * (1 - 1 / n)))
        Filter.atTop (nhds (1 / (2 * (1 - 0)))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.mul hinv) (by norm_num)
    rw [show (1 : ℝ) / (2 * (1 - 0)) = 1 / 2 by norm_num] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with n hn
    have hn0 : n ≠ 0 := by linarith
    have hnm1 : n - 1 ≠ 0 := by linarith
    field_simp [hn0, hnm1]
  have ht2 : Filter.Tendsto (fun n : ℝ ↦ (n + 1) / (2 * (n - 1)))
      Filter.atTop (nhds ((1 : ℝ) / 2)) := by
    have hinv1 : Filter.Tendsto (fun n : ℝ ↦ (1 : ℝ) + 1 / n) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)
    have hinv2 : Filter.Tendsto (fun n : ℝ ↦ (1 : ℝ) - 1 / n) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Filter.tendsto_id)
    have hdiv : Filter.Tendsto (fun n : ℝ ↦ (1 + 1 / n) / (2 * (1 - 1 / n)))
        Filter.atTop (nhds ((1 + 0) / (2 * (1 - 0)))) :=
      hinv1.div (tendsto_const_nhds.mul hinv2) (by norm_num)
    rw [show (1 + 0 : ℝ) / (2 * (1 - 0)) = 1 / 2 by norm_num] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with n hn
    have hn0 : n ≠ 0 := by linarith
    have hnm1 : n - 1 ≠ 0 := by linarith
    field_simp [hn0, hnm1]
  have hr1 : Filter.Tendsto (fun n : ℝ ↦ (1 / (96 * Real.pi ^ 2)) ^ (n / (2 * (n - 1))))
      Filter.atTop (nhds ((1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2))) :=
    tendsto_const_nhds.rpow ht1 (Or.inl hc_pos.ne')
  have hr2 : Filter.Tendsto (fun n : ℝ ↦ (10 ^ 7 * mχ / Mpl) ^ ((n + 1) / (2 * (n - 1))))
      Filter.atTop (nhds ((10 ^ 7 * mχ / Mpl) ^ ((1 : ℝ) / 2))) :=
    tendsto_const_nhds.rpow ht2 (Or.inl ha_pos.ne')
  have hprod := (hr1.mul hr2).mul_const mχ
  have hlim_eq :
      (1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) * (10 ^ 7 * mχ / Mpl) ^ ((1 : ℝ) / 2) * mχ =
        (1 / (4 * Real.pi)) * 10 ^ 3 * Real.sqrt (5 * mχ / (3 * Mpl)) * mχ := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hc_pos.le]
    have hrad : (1 / (96 * Real.pi ^ 2)) * (10 ^ 7 * mχ / Mpl) =
        (10 ^ 3 / (4 * Real.pi)) ^ 2 * (5 * mχ / (3 * Mpl)) := by
      field_simp [Real.pi_ne_zero, hM.ne']
      ring
    rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with n hn
  have hnm1 : n - 1 > 0 := by linarith
  rw [Real.mul_rpow (Real.rpow_nonneg hc_pos.le _) (Real.rpow_nonneg ha_pos.le _),
    ← Real.rpow_mul hc_pos.le, ← Real.rpow_mul ha_pos.le]
  congr 2 <;> ring

/-- Convergence of the `5e-1`-prefactor `T_reh^max(n)` upper bound to
`(5 / (4 * π)) * 10 ^ 2 * √(5 * mχ / (3 * M_pl)) * mχ` as `n → ∞`. -/
lemma tendsto_reheatingTempUpper_atTop {mχ Mpl : ℝ} (hm : 0 < mχ) (hM : 0 < Mpl) :
    Filter.Tendsto
      (fun n : ℝ ↦ (5 * (10 : ℝ) ^ (-1 : ℝ)) *
        ((1 / (96 * Real.pi ^ 2)) ^ n * (10 ^ 7 * mχ / Mpl) ^ (n + 1)) ^ (1 / (2 * (n - 1))) *
          mχ)
      Filter.atTop
      (nhds ((5 / (4 * Real.pi)) * 10 ^ 2 * Real.sqrt (5 * mχ / (3 * Mpl)) * mχ)) := by
  have h := (tendsto_const_nhds (x := 5 * (10 : ℝ) ^ (-1 : ℝ))).mul
    (tendsto_reheatingTempCore_atTop hm hM)
  have hlim : (5 * (10 : ℝ) ^ (-1 : ℝ)) *
      ((1 / (4 * Real.pi)) * 10 ^ 3 * Real.sqrt (5 * mχ / (3 * Mpl)) * mχ) =
      (5 / (4 * Real.pi)) * 10 ^ 2 * Real.sqrt (5 * mχ / (3 * Mpl)) * mχ := by
    norm_num
    ring
  rw [hlim] at h
  refine h.congr (fun n ↦ ?_)
  ring

/-- For all `n > 1` and `0 < mχ ≤ 1e-7 * M_pl`, the `H_END`-independent bound is bounded by its
`n → ∞` limit `(1 / (4 * π)) * 10 ^ 3 * √(5 * mχ / (3 * M_pl)) * mχ`. -/
lemma reheatingTempCore_le_infty_bound {mχ Mpl n : ℝ}
    (hn : 1 < n) (hm : 0 < mχ) (hM : 0 < Mpl) (hm_le : mχ ≤ (10 : ℝ) ^ (-7 : ℝ) * Mpl) :
    ((1 / (96 * Real.pi ^ 2)) ^ n * (10 ^ 7 * mχ / Mpl) ^ (n + 1)) ^ (1 / (2 * (n - 1))) * mχ ≤
      (1 / (4 * Real.pi)) * 10 ^ 3 * Real.sqrt (5 * mχ / (3 * Mpl)) * mχ := by
  have hc_pos : 0 < (1 : ℝ) / (96 * Real.pi ^ 2) := by positivity
  have ha_pos : 0 < (10 : ℝ) ^ 7 * mχ / Mpl := by positivity
  have hnm1_pos : 0 < n - 1 := by linarith
  let u : ℝ := 1 / (n - 1)
  have hu_pos : 0 < u := by positivity
  have hexp_c : n / (2 * (n - 1)) = 1 / 2 + u / 2 := by
    simp only [u]; field_simp [hnm1_pos.ne']; ring
  have hexp_a : (n + 1) / (2 * (n - 1)) = 1 / 2 + u := by
    simp only [u]; field_simp [hnm1_pos.ne']; ring
  have hsplit :
      ((1 / (96 * Real.pi ^ 2)) ^ n * (10 ^ 7 * mχ / Mpl) ^ (n + 1)) ^ (1 / (2 * (n - 1))) =
        ((1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) * (10 ^ 7 * mχ / Mpl) ^ ((1 : ℝ) / 2)) *
          ((1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) * (10 ^ 7 * mχ / Mpl)) ^ u := by
    rw [Real.mul_rpow (Real.rpow_nonneg hc_pos.le _) (Real.rpow_nonneg ha_pos.le _),
      ← Real.rpow_mul hc_pos.le, ← Real.rpow_mul ha_pos.le]
    have hc_eq : n * (1 / (2 * (n - 1))) = 1 / 2 + u / 2 := by
      rw [← hexp_c]; ring
    have ha_eq : (n + 1) * (1 / (2 * (n - 1))) = 1 / 2 + u := by
      rw [← hexp_a]; ring
    rw [hc_eq, ha_eq, Real.rpow_add hc_pos, Real.rpow_add ha_pos,
      Real.mul_rpow (Real.rpow_nonneg hc_pos.le _) ha_pos.le,
      ← Real.rpow_mul hc_pos.le]
    ring_nf
  have hbase_le_one : (1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) * (10 ^ 7 * mχ / Mpl) ≤ 1 := by
    have hc_le : (1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) ≤ 1 := by
      rw [← Real.sqrt_eq_rpow]
      apply Real.sqrt_le_one.mpr
      have hpi : 3 < Real.pi := Real.pi_gt_three
      rw [div_le_one (by positivity)]
      nlinarith
    have ha_le : (10 : ℝ) ^ 7 * mχ / Mpl ≤ 1 := by
      rw [div_le_one hM]
      calc
        (10 : ℝ) ^ 7 * mχ ≤ (10 : ℝ) ^ 7 * ((10 : ℝ) ^ (-7 : ℝ) * Mpl) :=
          mul_le_mul_of_nonneg_left hm_le (by positivity)
        _ = ((10 : ℝ) ^ 7 * (10 : ℝ) ^ (-7 : ℝ)) * Mpl := by ring
        _ = 1 * Mpl := by norm_num
        _ = Mpl := one_mul Mpl
    calc
      (1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) * (10 ^ 7 * mχ / Mpl)
          ≤ 1 * (10 ^ 7 * mχ / Mpl) := mul_le_mul_of_nonneg_right hc_le ha_pos.le
      _ = 10 ^ 7 * mχ / Mpl := one_mul _
      _ ≤ 1 := ha_le
  have hbase_nn : 0 ≤ (1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) * (10 ^ 7 * mχ / Mpl) :=
    mul_nonneg (Real.rpow_nonneg hc_pos.le _) ha_pos.le
  have hrpow_le_one :
      ((1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) * (10 ^ 7 * mχ / Mpl)) ^ u ≤ 1 :=
    Real.rpow_le_one hbase_nn hbase_le_one hu_pos.le
  have hlim_eq :
      (1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) * (10 ^ 7 * mχ / Mpl) ^ ((1 : ℝ) / 2) * mχ =
        (1 / (4 * Real.pi)) * 10 ^ 3 * Real.sqrt (5 * mχ / (3 * Mpl)) * mχ := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hc_pos.le]
    have hrad : (1 / (96 * Real.pi ^ 2)) * (10 ^ 7 * mχ / Mpl) =
        (10 ^ 3 / (4 * Real.pi)) ^ 2 * (5 * mχ / (3 * Mpl)) := by
      field_simp [Real.pi_ne_zero, hM.ne']
      ring
    rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  calc
    ((1 / (96 * Real.pi ^ 2)) ^ n * (10 ^ 7 * mχ / Mpl) ^ (n + 1)) ^ (1 / (2 * (n - 1))) * mχ
        = ((1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) * (10 ^ 7 * mχ / Mpl) ^ ((1 : ℝ) / 2)) *
            ((1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) * (10 ^ 7 * mχ / Mpl)) ^ u * mχ := by
          rw [hsplit]
    _ ≤ ((1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) * (10 ^ 7 * mχ / Mpl) ^ ((1 : ℝ) / 2)) * 1 *
          mχ := by gcongr
    _ = (1 / (96 * Real.pi ^ 2)) ^ ((1 : ℝ) / 2) * (10 ^ 7 * mχ / Mpl) ^ ((1 : ℝ) / 2) * mχ := by
        ring
    _ = (1 / (4 * Real.pi)) * 10 ^ 3 * Real.sqrt (5 * mχ / (3 * Mpl)) * mχ := hlim_eq

/-- For `n > 1` and `0 < mχ ≤ 1e-7 * M_pl`, the `5e-1` reheating temperature bound satisfies
`≤ (5 / (4 * π)) * 10 ^ 2 * √(5 * mχ / (3 * M_pl)) * mχ ≤ 2e-9 * M_pl`. -/
lemma reheatingTempMax_approx_le_infty_le_numerical {mχ Mpl n : ℝ}
    (hn : 1 < n) (hm : 0 < mχ) (hM : 0 < Mpl) (hm_le : mχ ≤ (10 : ℝ) ^ (-7 : ℝ) * Mpl) :
    (5 * (10 : ℝ) ^ (-1 : ℝ)) *
        ((1 / (96 * Real.pi ^ 2)) ^ n * (10 ^ 7 * mχ / Mpl) ^ (n + 1)) ^ (1 / (2 * (n - 1))) *
        mχ ≤
      (5 / (4 * Real.pi)) * 10 ^ 2 * Real.sqrt (5 * mχ / (3 * Mpl)) * mχ ∧
    (5 / (4 * Real.pi)) * 10 ^ 2 * Real.sqrt (5 * mχ / (3 * Mpl)) * mχ ≤
      2 * (10 : ℝ) ^ (-9 : ℝ) * Mpl := by
  have h1 := mul_le_mul_of_nonneg_left (reheatingTempCore_le_infty_bound hn hm hM hm_le)
    (by norm_num : (0 : ℝ) ≤ 5 * (10 : ℝ) ^ (-1 : ℝ))
  have hid :
      (5 * (10 : ℝ) ^ (-1 : ℝ)) *
          ((1 / (4 * Real.pi)) * 10 ^ 3 * Real.sqrt (5 * mχ / (3 * Mpl)) * mχ) =
        (5 / (4 * Real.pi)) * 10 ^ 2 * Real.sqrt (5 * mχ / (3 * Mpl)) * mχ := by
    norm_num
    ring
  have hpart1 :
      (5 * (10 : ℝ) ^ (-1 : ℝ)) *
          ((1 / (96 * Real.pi ^ 2)) ^ n * (10 ^ 7 * mχ / Mpl) ^ (n + 1)) ^ (1 / (2 * (n - 1))) *
          mχ ≤
        (5 / (4 * Real.pi)) * 10 ^ 2 * Real.sqrt (5 * mχ / (3 * Mpl)) * mχ := by
    calc
      (5 * (10 : ℝ) ^ (-1 : ℝ)) *
          ((1 / (96 * Real.pi ^ 2)) ^ n * (10 ^ 7 * mχ / Mpl) ^ (n + 1)) ^ (1 / (2 * (n - 1))) *
          mχ
          = (5 * (10 : ℝ) ^ (-1 : ℝ)) *
              (((1 / (96 * Real.pi ^ 2)) ^ n * (10 ^ 7 * mχ / Mpl) ^ (n + 1)) ^
                (1 / (2 * (n - 1))) * mχ) := by ring
      _ ≤ (5 * (10 : ℝ) ^ (-1 : ℝ)) *
            ((1 / (4 * Real.pi)) * 10 ^ 3 * Real.sqrt (5 * mχ / (3 * Mpl)) * mχ) := h1
      _ = (5 / (4 * Real.pi)) * 10 ^ 2 * Real.sqrt (5 * mχ / (3 * Mpl)) * mχ := hid
  refine ⟨hpart1, ?_⟩
  have hmono :
      (5 / (4 * Real.pi)) * 10 ^ 2 * Real.sqrt (5 * mχ / (3 * Mpl)) * mχ ≤
        (5 / (4 * Real.pi)) * 10 ^ 2 * Real.sqrt (5 * ((10 : ℝ) ^ (-7 : ℝ) * Mpl) / (3 * Mpl)) *
          ((10 : ℝ) ^ (-7 : ℝ) * Mpl) := by
    gcongr
  have hsimp : 5 * ((10 : ℝ) ^ (-7 : ℝ) * Mpl) / (3 * Mpl) = (5 / 3 : ℝ) * (10 : ℝ) ^ (-7 : ℝ) := by
    field_simp [hM.ne']
  have hconst : (5 / (4 * Real.pi)) * 10 ^ 2 * Real.sqrt ((5 / 3 : ℝ) * (10 : ℝ) ^ (-7 : ℝ)) *
      (10 : ℝ) ^ (-7 : ℝ) ≤ 2 * (10 : ℝ) ^ (-9 : ℝ) := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hdiv_pi : (5 / (4 * Real.pi)) ≤ 5 / 12 := by
      gcongr
      linarith
    have hsqrt_le :
        Real.sqrt ((5 / 3 : ℝ) * (10 : ℝ) ^ (-7 : ℝ)) ≤ (4.8 : ℝ) * (10 : ℝ) ^ (-4 : ℝ) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      norm_num
    calc
      (5 / (4 * Real.pi)) * 10 ^ 2 * Real.sqrt ((5 / 3 : ℝ) * (10 : ℝ) ^ (-7 : ℝ)) *
          (10 : ℝ) ^ (-7 : ℝ)
          ≤ (5 / 12 : ℝ) * 10 ^ 2 * ((4.8 : ℝ) * (10 : ℝ) ^ (-4 : ℝ)) * (10 : ℝ) ^ (-7 : ℝ) := by
            gcongr
      _ = 2 * (10 : ℝ) ^ (-9 : ℝ) := by norm_num
  rw [hsimp] at hmono
  calc
    (5 / (4 * Real.pi)) * 10 ^ 2 * Real.sqrt (5 * mχ / (3 * Mpl)) * mχ
        ≤ ((5 / (4 * Real.pi)) * 10 ^ 2 * Real.sqrt ((5 / 3 : ℝ) * (10 : ℝ) ^ (-7 : ℝ)) *
            (10 : ℝ) ^ (-7 : ℝ)) * Mpl := by
          linarith [hmono]
    _ ≤ (2 * (10 : ℝ) ^ (-9 : ℝ)) * Mpl := mul_le_mul_of_nonneg_right hconst hM.le

/-- Exact Standard Model (`gRehSM = 106.75`) version of the `n → ∞` bound: for all `n > 1`
and `0 < mχ ≤ 1e-7 * M_pl`,
`reheatingTempMax gRehSM Θ₁ H_END M_pl n`
`≤ reheatingTempPrefactor gRehSM * (1 / (4 * π)) * 10 ^ 3 * √(5 * mχ / (3 * M_pl)) * mχ`
`≤ 2e-9 * M_pl`. -/
lemma reheatingTempMax_gRehSM_le_infty_le_numerical {Θ₁ mχ H_END Mpl n : ℝ}
    (hn : 1 < n) (hm : 0 < mχ) (hHE : 0 < H_END) (hM : 0 < Mpl)
    (hm_le : mχ ≤ (10 : ℝ) ^ (-7 : ℝ) * Mpl)
    (hΘ_nn : 0 ≤ Θ₁)
    (hΘ_le : Θ₁ ≤ (1 / (96 * Real.pi ^ 2)) * (10 : ℝ) ^ (7 * (n + 1) / n) *
      mχ ^ ((3 * n - 1) / n) * H_END ^ ((1 - n) / n) / Mpl ^ 2) :
    reheatingTempMax gRehSM Θ₁ H_END Mpl n ≤
        reheatingTempPrefactor gRehSM * (1 / (4 * Real.pi)) * 10 ^ 3 *
          Real.sqrt (5 * mχ / (3 * Mpl)) * mχ ∧
      reheatingTempPrefactor gRehSM * (1 / (4 * Real.pi)) * 10 ^ 3 *
          Real.sqrt (5 * mχ / (3 * Mpl)) * mχ ≤
        2 * (10 : ℝ) ^ (-9 : ℝ) * Mpl := by
  have h1 := reheatingTempMax_le_hubble_cancel hn gRehSM_pos hm hHE hM hΘ_nn hΘ_le
  have h2 := reheatingTempCore_le_infty_bound hn hm hM hm_le
  have hpre_nn : 0 ≤ reheatingTempPrefactor gRehSM :=
    (reheatingTempPrefactor_pos gRehSM_pos).le
  have hpart1 :
      reheatingTempMax gRehSM Θ₁ H_END Mpl n ≤
        reheatingTempPrefactor gRehSM * (1 / (4 * Real.pi)) * 10 ^ 3 *
          Real.sqrt (5 * mχ / (3 * Mpl)) * mχ := by
    calc
      reheatingTempMax gRehSM Θ₁ H_END Mpl n
          ≤ reheatingTempPrefactor gRehSM *
              (((1 / (96 * Real.pi ^ 2)) ^ n * (10 ^ 7 * mχ / Mpl) ^ (n + 1)) ^
                (1 / (2 * (n - 1))) * mχ) := by
            linarith [h1]
      _ ≤ reheatingTempPrefactor gRehSM *
            ((1 / (4 * Real.pi)) * 10 ^ 3 * Real.sqrt (5 * mχ / (3 * Mpl)) * mχ) :=
          mul_le_mul_of_nonneg_left h2 hpre_nn
      _ = reheatingTempPrefactor gRehSM * (1 / (4 * Real.pi)) * 10 ^ 3 *
            Real.sqrt (5 * mχ / (3 * Mpl)) * mχ := by ring
  refine ⟨hpart1, ?_⟩
  have hpre_lt : reheatingTempPrefactor gRehSM < 0.55 := reheatingTempPrefactor_gRehSM_lt
  have hmono :
      reheatingTempPrefactor gRehSM * (1 / (4 * Real.pi)) * 10 ^ 3 *
          Real.sqrt (5 * mχ / (3 * Mpl)) * mχ ≤
        0.55 * (1 / (4 * Real.pi)) * 10 ^ 3 *
          Real.sqrt (5 * ((10 : ℝ) ^ (-7 : ℝ) * Mpl) / (3 * Mpl)) *
          ((10 : ℝ) ^ (-7 : ℝ) * Mpl) := by
    gcongr
  have hsimp : 5 * ((10 : ℝ) ^ (-7 : ℝ) * Mpl) / (3 * Mpl) = (5 / 3 : ℝ) * (10 : ℝ) ^ (-7 : ℝ) := by
    field_simp [hM.ne']
  have hconst : 0.55 * (1 / (4 * Real.pi)) * 10 ^ 3 *
      Real.sqrt ((5 / 3 : ℝ) * (10 : ℝ) ^ (-7 : ℝ)) * (10 : ℝ) ^ (-7 : ℝ) ≤
      2 * (10 : ℝ) ^ (-9 : ℝ) := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hdiv_pi : (1 / (4 * Real.pi)) ≤ 1 / 12 := by
      gcongr
      linarith
    have hsqrt_le :
        Real.sqrt ((5 / 3 : ℝ) * (10 : ℝ) ^ (-7 : ℝ)) ≤ (4.2 : ℝ) * (10 : ℝ) ^ (-4 : ℝ) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      norm_num
    calc
      0.55 * (1 / (4 * Real.pi)) * 10 ^ 3 *
          Real.sqrt ((5 / 3 : ℝ) * (10 : ℝ) ^ (-7 : ℝ)) * (10 : ℝ) ^ (-7 : ℝ)
          ≤ 0.55 * (1 / 12 : ℝ) * 10 ^ 3 * ((4.2 : ℝ) * (10 : ℝ) ^ (-4 : ℝ)) *
              (10 : ℝ) ^ (-7 : ℝ) := by
            gcongr
      _ ≤ 2 * (10 : ℝ) ^ (-9 : ℝ) := by norm_num
  rw [hsimp] at hmono
  calc
    reheatingTempPrefactor gRehSM * (1 / (4 * Real.pi)) * 10 ^ 3 *
        Real.sqrt (5 * mχ / (3 * Mpl)) * mχ
        ≤ (0.55 * (1 / (4 * Real.pi)) * 10 ^ 3 *
            Real.sqrt ((5 / 3 : ℝ) * (10 : ℝ) ^ (-7 : ℝ)) * (10 : ℝ) ^ (-7 : ℝ)) * Mpl := by
          linarith [hmono]
    _ ≤ (2 * (10 : ℝ) ^ (-9 : ℝ)) * Mpl := mul_le_mul_of_nonneg_right hconst hM.le

end Papers.arxiv_2411_01671
