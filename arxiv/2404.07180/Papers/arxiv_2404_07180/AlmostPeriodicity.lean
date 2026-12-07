module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Milićević, "Good bounds for sets
   lacking skew corners", arXiv:2404.07180, https://arxiv.org/abs/2404.07180v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07180.AlmostPeriodicityChang

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Almost-Periodicity for Convolutions on Regular Chordal Bohr Sets

This module establishes the almost-periodicity theorem for indicator convolutions on regular
chordal Bohr sets in `ZMod N` for Luka Milićević's paper *Good bounds for sets lacking skew
corners* (`arXiv:2404.07180v2`) under standard Lean axioms:

1. **Almost-periodicity (`apConst`, `almost_periodicity`, `exists_almost_periodicity_const`,
   `almost_periodicity_sub`, `exists_almost_periodicity_sub_const`)**: combining Croot–Sisask
   iterated-difference sampling (`AlmostPeriodicitySampling`) and smooth relative Chang spectral
   spanning (`AlmostPeriodicityChang`) to construct a regular sub-Bohr set `B' ⊆ B₂` with explicit
   rank increment constant `apConst = 2 ^ 44` and existential wrappers for both `z - y + b ∈ D`
   and `y - z + w ∈ D` orientations.
2. **Sharpness counterexamples (`not_almost_periodicity_unbounded_eps`,
   `not_almost_periodicity_unbounded_radius`)**: explicit `ZMod 5` witnesses showing that neither
   `ε ≤ 1` nor `B₂.radius ≤ 2` can be omitted when bounding `B'.radius` from below while requiring
   `B'.carrier ⊆ B₂.carrier` and expectation error at most `ε * β * γ`.

## Main declarations

* `Papers.arxiv_2404_07180.BohrSet.relDensity`
* `Papers.arxiv_2404_07180.apConst`, `Papers.arxiv_2404_07180.apConst_def`,
  `Papers.arxiv_2404_07180.one_le_apConst`
* `Papers.arxiv_2404_07180.ap_exponent_eq`
* `Papers.arxiv_2404_07180.almost_periodicity`,
  `Papers.arxiv_2404_07180.exists_almost_periodicity_const`
* `Papers.arxiv_2404_07180.almost_periodicity_sub`,
  `Papers.arxiv_2404_07180.exists_almost_periodicity_sub_const`
* `Papers.arxiv_2404_07180.not_almost_periodicity_unbounded_eps`,
  `Papers.arxiv_2404_07180.not_almost_periodicity_unbounded_radius`

## Source correspondence

* Section 2.2, Theorem 7 (`main.tex` lines 371–388): `apConst`, `almost_periodicity`,
  `exists_almost_periodicity_const`.
* Section 3, Step 5 (`main.tex` lines 710–713): `almost_periodicity_sub`,
  `exists_almost_periodicity_sub_const`.

## Formalization Notes

* In Section 2.2, Theorem 7 (`main.tex` lines 371–376), the simultaneous conclusions
  `B' ⊆ B^{(2)}`, `B'.radius ≥ ρ ε β / (24 d^3 d')`, and expectation error at most `ε β γ` with
  `d' = O(ε^{-4} log^3(2 β^{-1}) log(2 γ^{-1}))` require bounded error parameter `ε ≤ 1` and
  bounded chordal radius `ρ ≤ 2` (in `main.tex` Step 5, `ε = c_3 = 2^{-12} ≤ 1` and `ρ ≤ 2`);
  `not_almost_periodicity_unbounded_eps` and `not_almost_periodicity_unbounded_radius` construct
  explicit counterexamples on `ZMod 5` for arbitrary `C` when either bound is omitted, and
  `almost_periodicity` requires `Y` and `Z` to be nonempty so `β⁻¹` and `γ⁻¹` are non-totalized.
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_07180

/-! ### 1. Almost-Periodicity Constant and Quantitative Parameter Bounds -/

section AlmostPeriodicityTheorem

/-- Relative density `#S / #B.carrier` of a finite subset `S ⊆ ZMod N` inside a Bohr set `B`. -/
noncomputable abbrev BohrSet.relDensity {N : ℕ} [NeZero N] (B : BohrSet N)
    (S : Finset (ZMod N)) : ℝ :=
  (#S : ℝ) / (#B.carrier : ℝ)

/-- Absolute constant `2 ^ 44` appearing in the rank increment bound of almost-periodicity
(`almost_periodicity` and `almost_periodicity_sub`). -/
def apConst : ℝ := (2 : ℝ) ^ 44

/-- Definitional unfolding of `apConst`. -/
theorem apConst_def : apConst = (2 : ℝ) ^ 44 := by
  rfl

/-- Positivity and lower bound `1 ≤ apConst`. -/
theorem one_le_apConst : 1 ≤ apConst := by
  rw [apConst_def]
  norm_num

/-- Equivalence between the negative exponent `ε ^ (-4 : ℤ)` and `ε⁻¹ ^ 4`. -/
theorem ap_exponent_eq (ε : ℝ) : ε ^ (-4 : ℤ) = ε⁻¹ ^ 4 := by
  rw [zpow_neg, zpow_ofNat, ← inv_pow]

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hlog_eq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    calc
      Real.log x = Real.log (Real.sqrt x ^ 2) := by rw [Real.sq_sqrt hx.le]
      _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow]; norm_num
  linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)]

private lemma ap_parameter_bounds {β γ ε : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ p m k M_max : ℕ,
      1 ≤ p ∧ 1 ≤ m ∧ p ≤ k ∧ 1 ≤ k ∧ 1 ≤ M_max ∧
      (4 : ℝ) / β ≤ (2 : ℝ) ^ (2 * p) ∧
      (576 : ℝ) / (β * ε ^ 2) ≤ (2 : ℝ) ^ (8 * m) ∧
      6 * (p : ℝ) / (k : ℝ) ≤ (ε / (24 * (m : ℝ))) ^ 2 ∧
      32 * (Real.log 8 + (k : ℝ) * Real.log (2 / γ)) ≤ (M_max : ℝ) ∧
      110592 * ((M_max + 1 : ℕ) : ℝ) ≤
        apConst * ε ^ (-4 : ℤ) * (Real.log (2 * β⁻¹)) ^ 3 * Real.log (2 * γ⁻¹) := by
  let p : ℕ := ⌈Real.log (2 / β) / Real.log 2⌉₊ + 1
  let m : ℕ := ⌈Real.log (1024 / (β * ε ^ 2)) / Real.log 256⌉₊ + 1
  let k : ℕ := ⌈3456 * (p : ℝ) * (m : ℝ) ^ 2 / ε ^ 2⌉₊ + 1
  let M_max : ℕ := ⌈32 * (Real.log 8 + (k : ℝ) * Real.log (2 / γ))⌉₊
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hlog2β_ge : Real.log 2 ≤ Real.log (2 / β) :=
    Real.log_le_log zero_lt_two ((le_div_iff₀ hβ0).mpr (by linarith))
  have hlog2γ_ge : Real.log 2 ≤ Real.log (2 / γ) :=
    Real.log_le_log zero_lt_two ((le_div_iff₀ hγ0).mpr (by linarith))
  have hlog2ε_ge : Real.log 2 ≤ Real.log (2 / ε) :=
    Real.log_le_log zero_lt_two ((le_div_iff₀ hε0).mpr (by linarith))
  have hp1 : 1 ≤ p := by dsimp only [p]; omega
  have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have hp_pow : (4 : ℝ) / β ≤ (2 : ℝ) ^ (2 * p) := by
    have hceil : Real.log (2 / β) / Real.log 2 ≤ ((p - 1 : ℕ) : ℝ) := Nat.le_ceil _
    have hlog_ge : Real.log (4 / β) ≤ (p : ℝ) * Real.log 2 := by
      rw [show 4 / β = (2 / β) * 2 by ring, Real.log_mul (by positivity) two_ne_zero,
        show (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 by dsimp only [p]; push_cast; ring, add_mul, one_mul]
      linarith [(div_le_iff₀ hlog2_pos).mp hceil]
    have hexp := Real.exp_le_exp.mpr hlog_ge
    rw [Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log zero_lt_two] at hexp
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 4 / β) hexp 2
    rw [← pow_mul, mul_comm p 2] at hsq
    have h1_le : (1 : ℝ) ≤ 4 / β := (one_le_div hβ0).mpr (by linarith)
    exact (le_self_pow₀ h1_le (by norm_num)).trans hsq
  have hm_pow : (576 : ℝ) / (β * ε ^ 2) ≤ (2 : ℝ) ^ (8 * m) := by
    have hceil : Real.log (1024 / (β * ε ^ 2)) / Real.log 256 ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [m]; push_cast; linarith)
    have hexp := Real.exp_le_exp.mpr ((div_le_iff₀ (Real.log_pos (by norm_num))).mp hceil)
    rw [Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log (by norm_num),
      show (256 : ℝ) ^ m = (2 : ℝ) ^ (8 * m) by
        rw [show (256 : ℝ) = (2 : ℝ) ^ 8 by norm_num, ← pow_mul]] at hexp
    exact (by gcongr; norm_num : (576 : ℝ) / (β * ε ^ 2) ≤ (1024 : ℝ) / (β * ε ^ 2)).trans hexp
  have hk_bound : 6 * (p : ℝ) / (k : ℝ) ≤ (ε / (24 * (m : ℝ))) ^ 2 := by
    have hk_pos : (0 : ℝ) < k := by dsimp only [k]; positivity
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hceil : 3456 * (p : ℝ) * (m : ℝ) ^ 2 / ε ^ 2 ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [k]; push_cast; linarith)
    rw [div_pow, div_le_div_iff₀ hk_pos (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hceil (sq_nonneg ε)
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hε0).ne'] at hmul
    linarith [show 6 * (p : ℝ) * (24 * (m : ℝ)) ^ 2 = 3456 * (p : ℝ) * (m : ℝ) ^ 2 by ring]
  have hpm_ge1 : (1 : ℝ) ≤ (p : ℝ) * (m : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hp1)
      (one_le_pow₀ (Nat.one_le_cast.mpr hm1))
  have hε_sq_le1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
  have hpk : p ≤ k := by
    have hp_ge1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp1
    have hm_sq_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr hm1)
    have hle : (p : ℝ) ≤ 3456 * (p : ℝ) * (m : ℝ) ^ 2 / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε0)]
      calc
        (p : ℝ) * ε ^ 2 ≤ (p : ℝ) * 1 := mul_le_mul_of_nonneg_left hε_sq_le1 (by positivity)
        _ = (p : ℝ) * 1 := rfl
        _ ≤ 3456 * (p : ℝ) * (m : ℝ) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hm_sq_ge1 (by positivity : 0 ≤ 3456 * (p : ℝ))
            linarith
    have hle' : (p : ℝ) ≤ (k : ℝ) :=
      hle.trans ((Nat.le_ceil _).trans (by dsimp only [k]; push_cast; linarith))
    exact Nat.cast_le.mp hle'
  have hk1 : 1 ≤ k := hp1.trans hpk
  have hMmax_ge : 32 * (Real.log 8 + (k : ℝ) * Real.log (2 / γ)) ≤ (M_max : ℝ) := Nat.le_ceil _
  have hMmax1 : 1 ≤ M_max := Nat.ceil_pos.mpr (by
    have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
    have hlogγ : 0 < Real.log (2 / γ) := lt_of_lt_of_le hlog2_pos hlog2γ_ge
    have hk_ge1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
    positivity)
  have hp_ub : (p : ℝ) ≤ 5 * Real.log (2 / β) := by
    have hceil_lt := Nat.ceil_lt_add_one (div_nonneg (hlog2_pos.le.trans hlog2β_ge) hlog2_pos.le)
    have h1_le : 1 ≤ Real.log (2 / β) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog2β_ge
    have hp_lt : (p : ℝ) < 3 * (Real.log (2 / β) / Real.log 2) := by
      dsimp only [p]; push_cast; linarith
    have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hlog2_pos).mpr (by linarith) :
      3 / Real.log 2 ≤ 5) (hlog2_pos.le.trans hlog2β_ge)
    linarith [show 3 / Real.log 2 * Real.log (2 / β) = 3 * (Real.log (2 / β) / Real.log 2) by ring]
  have hm_sq_ub : (m : ℝ) ^ 2 ≤ 96 * (Real.log (2 / β)) ^ 2 / ε := by
    have h1024_nn : 0 ≤ Real.log (1024 / (β * ε ^ 2)) / Real.log 256 :=
      div_nonneg (Real.log_nonneg ((one_le_div (by positivity)).mpr
        (by linarith [mul_le_mul hβ1 hε_sq_le1 (sq_nonneg ε) zero_le_one])))
        (Real.log_nonneg (by norm_num))
    have hm_lt : (m : ℝ) < Real.log (1024 / (β * ε ^ 2)) / Real.log 256 + 2 := by
      dsimp only [m]; push_cast; linarith [Nat.ceil_lt_add_one h1024_nn]
    have hlog256_eq : Real.log 256 = 8 * Real.log 2 := by
      rw [show (256 : ℝ) = (2 : ℝ) ^ 8 by norm_num, Real.log_pow]; norm_num
    have hlog1024_eq : Real.log 1024 = 10 * Real.log 2 := by
      rw [show (1024 : ℝ) = (2 : ℝ) ^ 10 by norm_num, Real.log_pow]; norm_num
    have hlog_split : Real.log (1024 / (β * ε ^ 2)) =
        10 * Real.log 2 + Real.log (1 / β) + 2 * Real.log (1 / ε) := by
      rw [Real.log_div (by norm_num) (by positivity), hlog1024_eq,
        Real.log_mul hβ0.ne' (sq_pos_of_pos hε0).ne', Real.log_pow,
        Real.log_div one_ne_zero hβ0.ne', Real.log_div one_ne_zero hε0.ne', Real.log_one]
      ring
    have hlogβ_le : Real.log (1 / β) ≤ Real.log (2 / β) :=
      Real.log_le_log (by positivity) (by rw [div_le_div_iff_of_pos_right hβ0]; norm_num)
    have hlogε_le : Real.log (1 / ε) ≤ Real.log (2 / ε) :=
      Real.log_le_log (by positivity) (by rw [div_le_div_iff_of_pos_right hε0]; norm_num)
    rw [hlog_split, hlog256_eq] at hm_lt
    have hdiv1 : (10 * Real.log 2 + Real.log (1 / β) + 2 * Real.log (1 / ε)) / (8 * Real.log 2) =
        10 / 8 + Real.log (1 / β) / (8 * Real.log 2) + Real.log (1 / ε) / (4 * Real.log 2) := by
      field_simp [hlog2_pos.ne']; ring
    rw [hdiv1] at hm_lt
    have hpart1 : 13 / 4 + Real.log (2 / β) / (8 * Real.log 2) ≤ 6 * Real.log (2 / β) := by
      have h13 : (13 / 4 : ℝ) ≤ (13 / 4) * (Real.log (2 / β) / Real.log 2) :=
        le_mul_of_one_le_right (by norm_num) ((one_le_div hlog2_pos).mpr hlog2β_ge)
      have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hlog2_pos).mpr (by linarith) :
        (27 / 8 : ℝ) / Real.log 2 ≤ 6) (hlog2_pos.le.trans hlog2β_ge)
      linarith [show (13 / 4) * (Real.log (2 / β) / Real.log 2) +
        Real.log (2 / β) / (8 * Real.log 2) =
          (27 / 8 : ℝ) / Real.log 2 * Real.log (2 / β) by ring]
    have hpart2 : Real.log (2 / ε) / (4 * Real.log 2) ≤ 2 / Real.sqrt ε := by
      have hlog_sq := log_le_two_sqrt (show 0 < 2 / ε by positivity)
      rw [Real.sqrt_div zero_le_two ε] at hlog_sq
      have hsqrt2_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      have hdiv_le : Real.sqrt 2 / Real.sqrt ε ≤ 2 / Real.sqrt ε :=
        div_le_div_of_nonneg_right hsqrt2_le (Real.sqrt_nonneg ε)
      have hlog_4 : Real.log (2 / ε) ≤ 4 / Real.sqrt ε := by
        linarith [show 2 * (2 / Real.sqrt ε) = 4 / Real.sqrt ε by ring]
      have h1 : Real.log (2 / ε) / (4 * Real.log 2) ≤ (4 / Real.sqrt ε) / (4 * Real.log 2) :=
        div_le_div_of_nonneg_right hlog_4 (by positivity)
      rw [show (4 / Real.sqrt ε) / (4 * Real.log 2) =
        (4 / (4 * Real.log 2)) / Real.sqrt ε by ring] at h1
      have h4_le2 : 4 / (4 * Real.log 2) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      exact h1.trans (div_le_div_of_nonneg_right h4_le2 (Real.sqrt_nonneg ε))
    have hm_le_sum : (m : ℝ) ≤ 6 * Real.log (2 / β) + 2 / Real.sqrt ε := by
      linarith [div_le_div_of_nonneg_right hlogβ_le (by positivity : 0 ≤ 8 * Real.log 2),
        div_le_div_of_nonneg_right hlogε_le (by positivity : 0 ≤ 4 * Real.log 2)]
    have hm_sq1 : (m : ℝ) ^ 2 ≤ 72 * (Real.log (2 / β)) ^ 2 + 8 / ε := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le_sum 2
      have hsqrt_sq : (2 / Real.sqrt ε) ^ 2 = 4 / ε := by
        rw [div_pow, Real.sq_sqrt hε0.le]; norm_num
      have hexp2 : (6 * Real.log (2 / β) + 2 / Real.sqrt ε) ^ 2 ≤
          72 * (Real.log (2 / β)) ^ 2 + 2 * (2 / Real.sqrt ε) ^ 2 := by
        linarith [sq_nonneg (6 * Real.log (2 / β) - 2 / Real.sqrt ε)]
      rw [hsqrt_sq] at hexp2
      exact hsq.trans (hexp2.trans_eq (by ring))
    have h1_le_logβ_sq : 1 ≤ 3 * (Real.log (2 / β)) ^ 2 := by
      have hlog_sq := pow_le_pow_left₀ hlog2_pos.le hlog2β_ge 2
      have hgt_sq : (0.69 : ℝ) ^ 2 ≤ (Real.log 2) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 2
      linarith [show (1 : ℝ) ≤ 3 * (0.69 : ℝ) ^ 2 by norm_num]
    have h72 : 72 * (Real.log (2 / β)) ^ 2 ≤ 72 * (Real.log (2 / β)) ^ 2 / ε :=
      (le_div_iff₀ hε0).mpr (mul_le_of_le_one_right (by positivity) hε1)
    have h8_le : 8 / ε ≤ 24 * (Real.log (2 / β)) ^ 2 / ε :=
      div_le_div_of_nonneg_right (by linarith) hε0.le
    linarith [show 72 * (Real.log (2 / β)) ^ 2 / ε + 24 * (Real.log (2 / β)) ^ 2 / ε =
      96 * (Real.log (2 / β)) ^ 2 / ε by ring]
  have hk_ub : (k : ℝ) ≤ 1659840 * (Real.log (2 / β)) ^ 3 * ε ^ (-4 : ℤ) := by
    have hk_lt : (k : ℝ) < 3456 * ((p : ℝ) * (m : ℝ) ^ 2 / ε ^ 2) + 2 := by
      dsimp only [k]; push_cast
      have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 3456 * (p : ℝ) * (m : ℝ) ^ 2 / ε ^ 2)
      linarith [show 3456 * (p : ℝ) * (m : ℝ) ^ 2 / ε ^ 2 =
        3456 * ((p : ℝ) * (m : ℝ) ^ 2 / ε ^ 2) by ring]
    have h1_le_term : 1 ≤ (p : ℝ) * (m : ℝ) ^ 2 / ε ^ 2 :=
      (one_le_div (sq_pos_of_pos hε0)).mpr (hε_sq_le1.trans hpm_ge1)
    have hk_le_3458 : (k : ℝ) ≤ 3458 * ((p : ℝ) * (m : ℝ) ^ 2 / ε ^ 2) := by linarith
    have hlogβ_nn : 0 ≤ Real.log (2 / β) := hlog2_pos.le.trans hlog2β_ge
    have hpm : (p : ℝ) * (m : ℝ) ^ 2 / ε ^ 2 ≤ 480 * (Real.log (2 / β)) ^ 3 / ε ^ 3 :=
      (div_le_div_of_nonneg_right (mul_le_mul hp_ub hm_sq_ub (by positivity) (by positivity))
        (sq_nonneg ε)).trans_eq (by ring)
    have hε3_le4 : (1 : ℝ) / ε ^ 3 ≤ ε ^ (-4 : ℤ) := by
      rw [ap_exponent_eq, inv_pow, one_div]
      exact inv_anti₀ (pow_pos hε0 4) (pow_le_pow_of_le_one hε0.le hε1 (by omega))
    have hprod_le : (480 : ℝ) * (Real.log (2 / β)) ^ 3 / ε ^ 3 ≤
        480 * (Real.log (2 / β)) ^ 3 * ε ^ (-4 : ℤ) := by
      rw [show (480 : ℝ) * (Real.log (2 / β)) ^ 3 / ε ^ 3 =
        (480 * (Real.log (2 / β)) ^ 3) * (1 / ε ^ 3) by ring]
      exact mul_le_mul_of_nonneg_left hε3_le4 (by positivity)
    exact (hk_le_3458.trans (mul_le_mul_of_nonneg_left (hpm.trans hprod_le)
      (by norm_num))).trans_eq (by ring)
  refine ⟨p, m, k, M_max, hp1, hm1, hpk, hk1, hMmax1, hp_pow, hm_pow, hk_bound, hMmax_ge, ?_⟩
  have hk_ge3456 : (3456 : ℝ) ≤ k := by
    have h3456 : (3456 : ℝ) ≤ 3456 * (p : ℝ) * (m : ℝ) ^ 2 / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε0)]
      have h1 := mul_le_mul_of_nonneg_left hε_sq_le1 (by norm_num : (0 : ℝ) ≤ 3456)
      have h2 := mul_le_mul_of_nonneg_left hpm_ge1 (by norm_num : (0 : ℝ) ≤ 3456)
      linarith
    exact h3456.trans ((Nat.le_ceil _).trans (by dsimp only [k]; push_cast; linarith))
  have hlog8_le : Real.log 8 ≤ (k : ℝ) * Real.log (2 / γ) := by
    have hlog8_eq : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]; norm_num
    rw [hlog8_eq]
    exact mul_le_mul (by linarith) hlog2γ_ge hlog2_pos.le (by positivity)
  have hMmax_lt : ((M_max + 1 : ℕ) : ℝ) ≤ 65 * (k : ℝ) * Real.log (2 / γ) := by
    have hlt := Nat.ceil_lt_add_one (by
      have : 0 < Real.log 8 := Real.log_pos (by norm_num)
      have : 0 < Real.log (2 / γ) := hlog2_pos.trans_le hlog2γ_ge
      positivity : 0 ≤ 32 * (Real.log 8 + (k : ℝ) * Real.log (2 / γ)))
    have hkγ_ge2 : 2 ≤ (k : ℝ) * Real.log (2 / γ) := by
      have h1 := mul_le_mul hk_ge3456 (hlog2_gt.le.trans hlog2γ_ge) (by norm_num) (by positivity)
      linarith
    push_cast; dsimp only [M_max]; linarith
  have hlogβ_nn : 0 ≤ Real.log (2 / β) := hlog2_pos.le.trans hlog2β_ge
  have hlogγ_nn : 0 ≤ Real.log (2 / γ) := hlog2_pos.le.trans hlog2γ_ge
  have hstep : 110592 * ((M_max + 1 : ℕ) : ℝ) ≤
      (110592 * 65 * 1659840 : ℝ) * (Real.log (2 / β)) ^ 3 * Real.log (2 / γ) * ε ^ (-4 : ℤ) := by
    calc
      110592 * ((M_max + 1 : ℕ) : ℝ) ≤ 110592 * (65 * (k : ℝ) * Real.log (2 / γ)) := by gcongr
      _ ≤ 110592 *
          (65 * (1659840 * (Real.log (2 / β)) ^ 3 * ε ^ (-4 : ℤ)) * Real.log (2 / γ)) := by
        gcongr
      _ = (110592 * 65 * 1659840 : ℝ) *
          (Real.log (2 / β)) ^ 3 * Real.log (2 / γ) * ε ^ (-4 : ℤ) := by
        ring
  have hconst_le : (110592 * 65 * 1659840 : ℝ) ≤ apConst := by
    rw [apConst_def]; norm_num
  have hlog_inv_β : Real.log (2 / β) = Real.log (2 * β⁻¹) := by rw [div_eq_mul_inv]
  have hlog_inv_γ : Real.log (2 / γ) = Real.log (2 * γ⁻¹) := by rw [div_eq_mul_inv]
  rw [← hlog_inv_β, ← hlog_inv_γ]
  have hnn_rhs : 0 ≤ (Real.log (2 / β)) ^ 3 * Real.log (2 / γ) * ε ^ (-4 : ℤ) :=
    mul_nonneg (mul_nonneg (pow_nonneg hlogβ_nn 3) hlogγ_nn) (zpow_nonneg hε0.le _)
  have hmul_const := mul_le_mul_of_nonneg_right hconst_le hnn_rhs
  linarith [hstep, show apConst * ε ^ (-4 : ℤ) * (Real.log (2 / β)) ^ 3 * Real.log (2 / γ) =
    apConst * ((Real.log (2 / β)) ^ 3 * Real.log (2 / γ) * ε ^ (-4 : ℤ)) by ring,
    show (110592 * 65 * 1659840 : ℝ) * (Real.log (2 / β)) ^ 3 * Real.log (2 / γ) * ε ^ (-4 : ℤ) =
      (110592 * 65 * 1659840 : ℝ) *
        ((Real.log (2 / β)) ^ 3 * Real.log (2 / γ) * ε ^ (-4 : ℤ)) by ring]

private lemma exists_regular_nondeg_bohr {N : ℕ} [NeZero N] {d : ℕ} (hd : 1 ≤ d)
    (B₂ : BohrSet N) (hB₂_reg : B₂.IsRegular) (hB₂_rank : B₂.rank ≤ d) :
    ∃ B₂tilde : BohrSet N,
      B₂tilde.IsRegular ∧ 1 ≤ B₂tilde.rank ∧ B₂tilde.rank ≤ d ∧
      B₂tilde.radius = B₂.radius ∧ B₂tilde.carrier = B₂.carrier := by
  let B₂tilde : BohrSet N :=
    if B₂.rank = 0 then ⟨{0}, B₂.radius, B₂.radius_nonneg⟩ else B₂
  have hB₂tilde_rank1 : 1 ≤ B₂tilde.rank := by
    dsimp only [B₂tilde]
    split_ifs with h0
    · simp [BohrSet.rank_def]
    · exact Nat.one_le_iff_ne_zero.mpr h0
  have hB₂tilde_rankd : B₂tilde.rank ≤ d := by
    dsimp only [B₂tilde]
    split_ifs
    · exact hd
    · exact hB₂_rank
  have hB₂tilde_rad : B₂tilde.radius = B₂.radius := by
    dsimp only [B₂tilde]; split_ifs <;> rfl
  have hzero_univ : ∀ B : BohrSet N, B.freqs = {0} → B.carrier = Finset.univ := fun B hB ↦ by
    ext x
    simp [BohrSet.mem_carrier_iff, hB, B.radius_nonneg]
  have hB₂tilde_dilate : ∀ δ : ℝ, 0 ≤ δ → (B₂tilde.dilate δ).carrier = (B₂.dilate δ).carrier := by
    intro δ _
    dsimp only [B₂tilde]
    split_ifs with h0
    · have hempty : B₂.freqs = ∅ := Finset.card_eq_zero.mp h0
      rw [hzero_univ _ (by simp [BohrSet.freqs_dilate])]
      ext x
      simp [BohrSet.mem_carrier_iff, BohrSet.freqs_dilate, hempty]
    · rfl
  have hB₂tilde_carrier : B₂tilde.carrier = B₂.carrier := by
    have h1 := hB₂tilde_dilate 1 zero_le_one
    rwa [BohrSet.dilate_one, BohrSet.dilate_one] at h1
  have hB₂tilde_reg : B₂tilde.IsRegular := by
    dsimp only [B₂tilde]
    split_ifs with h0
    · rw [BohrSet.isRegular_def]
      intro δ _ _
      rw [hzero_univ _ (by simp), hzero_univ _ (by simp)]
      have hnn : 0 ≤ 12 * ((⟨{0}, B₂.radius, B₂.radius_nonneg⟩ : BohrSet N).rank : ℝ) * |δ| *
          (#(Finset.univ : Finset (ZMod N)) : ℝ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (abs_nonneg _))
          (Nat.cast_nonneg _)
      constructor <;> linarith
    · exact hB₂_reg
  exact ⟨B₂tilde, hB₂tilde_reg, hB₂tilde_rank1, hB₂tilde_rankd, hB₂tilde_rad, hB₂tilde_carrier⟩

private lemma exists_smooth_periods_and_spectrum {N : ℕ} [NeZero N] {d : ℕ} (hd : 1 ≤ d)
    (B₂ : BohrSet N) (hB₂_reg : B₂.IsRegular) (hB₂_rank : B₂.rank ≤ d) (hB₂_rad : B₂.radius ≤ 2)
    {γ ε : ℝ} (hγ0 : 0 < γ) (hε0 : 0 < ε)
    {Z D : Finset (ZMod N)} (hZ_sub : Z ⊆ B₂.carrier) (hZ_ne : Z.Nonempty)
    (hZ_eq : (#Z : ℝ) = γ * (#B₂.carrier : ℝ))
    {p m k k_c : ℕ} (hp1 : 1 ≤ p) (hm1 : 1 ≤ m) (hpk : p ≤ k) (hkc2 : 2 ≤ k_c)
    (hk_bound : 6 * (p : ℝ) / (k : ℝ) ≤ (ε / (24 * (m : ℝ))) ^ 2)
    (hMmax_ge : 32 * (Real.log 8 + (k : ℝ) * Real.log (2 / γ)) ≤ ((k_c - 1 : ℕ) : ℝ)) :
    ∃ (B₂tilde Bstar : BohrSet N) (T₀ Λ : Finset (ZMod N)),
      B₂tilde.carrier = B₂.carrier ∧ B₂tilde.rank ≤ d ∧
      Bstar.IsRegular ∧ Bstar.freqs = B₂tilde.freqs ∧ Bstar.rank ≤ d ∧
      Bstar.radius ≤ B₂tilde.radius ∧
      B₂.radius / (1152 * (d : ℝ) ^ 2 * (k_c : ℝ)) ≤ Bstar.radius ∧
      Bstar.radius ≤ 1 / (144 * (k_c : ℝ) * (d : ℝ) ^ 2) ∧
      T₀.Nonempty ∧
      (∀ t ∈ iteratedSub T₀ (2 * m),
        ∑ w : ZMod N, (convDensity (-Z) D (w + t) - convDensity (-Z) D w) ^ (2 * p) ≤
          2 * ((ε / 3) / 2) ^ (2 * p) * (#D : ℝ)) ∧
      #Λ ≤ k_c - 1 ∧
      (∀ r : ZMod N, (1 / 2 : ℝ) * (#T₀ : ℝ) ≤ ‖setDFT T₀ r‖ →
        ∃ c : ZMod N → ℤ, (∀ s ∈ Λ, c s ∈ ({-1, 0, 1} : Set ℤ)) ∧
          (1 / 4 : ℝ) * (#Bstar.carrier : ℝ) ≤
            ‖setDFT Bstar.carrier (r - ∑ s ∈ Λ, (c s : ZMod N) * s)‖) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hB₂_rad_nn : 0 ≤ B₂.radius := B₂.radius_nonneg
  obtain ⟨B₂tilde, hB₂tilde_reg, hB₂tilde_rank1, hB₂tilde_rankd, hB₂tilde_rad, hB₂tilde_carrier⟩ :=
    exists_regular_nondeg_bohr hd B₂ hB₂_reg hB₂_rank
  obtain ⟨δ_S, hδ_S_mem, hS_reg⟩ :=
    BohrSet.exists_isRegular_dilate (B₂tilde.dilate (1 / (12 * (d : ℝ))))
  let lam_S : ℝ := δ_S * (1 / (12 * (d : ℝ)))
  have hlam_S_lb : 1 / (24 * (d : ℝ)) ≤ lam_S := by
    dsimp only [lam_S]
    have h1 := mul_le_mul_of_nonneg_right hδ_S_mem.1 (by positivity : 0 ≤ 1 / (12 * (d : ℝ)))
    linarith [show (1 / 2 : ℝ) * (1 / (12 * (d : ℝ))) = 1 / (24 * (d : ℝ)) by ring]
  have hlam_S_ub : lam_S ≤ 1 / (12 * (d : ℝ)) := by
    dsimp only [lam_S]
    exact mul_le_of_le_one_left (by positivity) hδ_S_mem.2
  have hlam_S_pos : 0 < lam_S := lt_of_lt_of_le (by positivity) hlam_S_lb
  have hlam_S_le1 : lam_S ≤ 1 := hlam_S_ub.trans ((div_le_one (by positivity)).mpr (by
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; linarith))
  have hlam_S_12 : 12 * (B₂tilde.rank : ℝ) * lam_S ≤ 1 := by
    have hrank_le : (B₂tilde.rank : ℝ) ≤ d := Nat.cast_le.mpr hB₂tilde_rankd
    have h1 : 12 * (B₂tilde.rank : ℝ) * lam_S ≤ 12 * (d : ℝ) * (1 / (12 * (d : ℝ))) :=
      mul_le_mul (by linarith) hlam_S_ub hlam_S_pos.le (by positivity)
    have h2 : 12 * (d : ℝ) * (1 / (12 * (d : ℝ))) = 1 := by field_simp [hd_pos.ne']
    linarith
  set S_bohr : BohrSet N := (B₂tilde.dilate (1 / (12 * (d : ℝ)))).dilate δ_S
  have hS_bohr_eq : S_bohr = B₂tilde.dilate lam_S :=
    B₂tilde.dilate_dilate (by positivity) (by linarith [hδ_S_mem.1])
  clear_value S_bohr
  have hS_rank1 : 1 ≤ S_bohr.rank := by rw [hS_bohr_eq, BohrSet.rank_dilate]; exact hB₂tilde_rank1
  have hS_rankd : S_bohr.rank ≤ d := by rw [hS_bohr_eq, BohrSet.rank_dilate]; exact hB₂tilde_rankd
  have hS_rad : S_bohr.radius = lam_S * B₂.radius := by
    rw [hS_bohr_eq, BohrSet.radius_dilate_of_nonneg _ hlam_S_pos.le, hB₂tilde_rad]
  have hZ_neg_sub : -Z ⊆ B₂tilde.carrier := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_neg.mp hw
    rw [hB₂tilde_carrier, B₂.neg_mem_carrier_iff]
    exact hZ_sub hz
  have hZ_neg_ne : (-Z).Nonempty :=
    ⟨-hZ_ne.choose, Finset.mem_neg.mpr ⟨_, hZ_ne.choose_spec, rfl⟩⟩
  have hZ_neg_card : (#(-Z) : ℝ) = γ * (#B₂tilde.carrier : ℝ) := by
    rw [Finset.card_neg, hB₂tilde_carrier, hZ_eq]
  have hkp_cs : 6 * (p : ℝ) / (k : ℝ) ≤ ((ε / 3) / (8 * (m : ℝ))) ^ 2 := by
    refine hk_bound.trans_eq ?_; congr 1; ring
  obtain ⟨T₀, hT₀_sub, hT₀_card, hT₀_ap⟩ := exists_smooth_almost_periods hB₂tilde_reg hZ_neg_sub
    hZ_neg_ne hZ_neg_card hlam_S_pos hlam_S_le1 hlam_S_12 (by positivity : 0 < ε / 3)
    hm1 hp1 hpk hkp_cs
  rw [← hS_bohr_eq] at hT₀_sub hT₀_card
  have hT₀_ne : T₀.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le
    (mul_pos (mul_pos (by norm_num) (zpow_pos (div_pos zero_lt_two hγ0) _))
      (Nat.cast_pos.mpr S_bohr.card_carrier_pos)) hT₀_card))
  obtain ⟨δ_star, hδ_star_mem, hBstar_reg⟩ :=
    BohrSet.exists_isRegular_dilate (S_bohr.dilate (1 / (24 * (k_c : ℝ) * (d : ℝ))))
  let lam_Bstar : ℝ := δ_star * (1 / (24 * (k_c : ℝ) * (d : ℝ)))
  have hkc_pos : (0 : ℝ) < k_c := Nat.cast_pos.mpr (by omega)
  have hlam_Bstar_lb : 1 / (48 * (k_c : ℝ) * (d : ℝ)) ≤ lam_Bstar := by
    dsimp only [lam_Bstar]
    have h1 := mul_le_mul_of_nonneg_right hδ_star_mem.1
      (by positivity : 0 ≤ 1 / (24 * (k_c : ℝ) * (d : ℝ)))
    linarith [show (1 / 2 : ℝ) * (1 / (24 * (k_c : ℝ) * (d : ℝ))) =
      1 / (48 * (k_c : ℝ) * (d : ℝ)) by ring]
  have hlam_Bstar_ub : lam_Bstar ≤ 1 / (24 * (k_c : ℝ) * (d : ℝ)) := by
    dsimp only [lam_Bstar]
    exact mul_le_of_le_one_left (by positivity) hδ_star_mem.2
  have hlam_Bstar_pos : 0 < lam_Bstar := lt_of_lt_of_le (by positivity) hlam_Bstar_lb
  set Bstar : BohrSet N := (S_bohr.dilate (1 / (24 * (k_c : ℝ) * (d : ℝ)))).dilate δ_star
  have hBstar_eq : Bstar = S_bohr.dilate lam_Bstar :=
    S_bohr.dilate_dilate (by positivity) (by linarith [hδ_star_mem.1])
  clear_value Bstar
  have hBstar_freqs : Bstar.freqs = B₂tilde.freqs := by
    rw [hBstar_eq, BohrSet.freqs_dilate, hS_bohr_eq, BohrSet.freqs_dilate]
  have hBstar_rankd : Bstar.rank ≤ d := by rw [hBstar_eq, BohrSet.rank_dilate]; exact hS_rankd
  have hBstar_rad_le : Bstar.radius ≤ B₂tilde.radius := by
    rw [hBstar_eq, BohrSet.radius_dilate_of_nonneg _ hlam_Bstar_pos.le, hS_rad, hB₂tilde_rad]
    have hlam1 : lam_Bstar ≤ 1 := hlam_Bstar_ub.trans ((div_le_one (by positivity)).mpr (by
      have hk1 : (1 : ℝ) ≤ k_c := Nat.one_le_cast.mpr (by omega)
      have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
      nlinarith))
    have hprod1 : lam_Bstar * lam_S ≤ 1 :=
      (mul_le_of_le_one_left hlam_S_pos.le hlam1).trans hlam_S_le1
    nlinarith
  have hBstar_rad_lb : B₂.radius / (1152 * (d : ℝ) ^ 2 * (k_c : ℝ)) ≤ Bstar.radius := by
    rw [hBstar_eq, BohrSet.radius_dilate_of_nonneg _ hlam_Bstar_pos.le, hS_rad]
    have h1 : (1 / (48 * (k_c : ℝ) * (d : ℝ))) * ((1 / (24 * (d : ℝ))) * B₂.radius) ≤
        lam_Bstar * (lam_S * B₂.radius) :=
      mul_le_mul hlam_Bstar_lb (mul_le_mul_of_nonneg_right hlam_S_lb hB₂_rad_nn)
        (by positivity) hlam_Bstar_pos.le
    linarith [show (1 / (48 * (k_c : ℝ) * (d : ℝ))) * ((1 / (24 * (d : ℝ))) * B₂.radius) =
      B₂.radius / (1152 * (d : ℝ) ^ 2 * (k_c : ℝ)) by ring]
  have hBstar_rad_ub : Bstar.radius ≤ 1 / (144 * (k_c : ℝ) * (d : ℝ) ^ 2) := by
    rw [hBstar_eq, BohrSet.radius_dilate_of_nonneg _ hlam_Bstar_pos.le, hS_rad]
    have h1 : lam_Bstar * (lam_S * B₂.radius) ≤
        (1 / (24 * (k_c : ℝ) * (d : ℝ))) * ((1 / (12 * (d : ℝ))) * 2) :=
      mul_le_mul hlam_Bstar_ub (mul_le_mul hlam_S_ub hB₂_rad hB₂_rad_nn (by positivity))
        (by positivity) (by positivity)
    linarith [show (1 / (24 * (k_c : ℝ) * (d : ℝ))) * ((1 / (12 * (d : ℝ))) * 2) =
      1 / (144 * (k_c : ℝ) * (d : ℝ) ^ 2) by ring]
  let lam_star : ℝ := 1 / (12 * (S_bohr.rank : ℝ))
  have hS_rank_pos : (0 : ℝ) < S_bohr.rank := Nat.cast_pos.mpr hS_rank1
  have hlam_star_pos : 0 < lam_star := div_pos zero_lt_one (mul_pos (by norm_num) hS_rank_pos)
  set S' : Finset (ZMod N) := (S_bohr.dilate (1 + lam_star)).carrier
  have hsupp : ∀ y ∈ T₀, ∀ x : ZMod N,
      x ∈ (Bstar.dilate ((2 * k_c : ℕ) : ℝ)).carrier → y - x ∈ S' := by
    intro y hy x hx
    have hx_S : x ∈ (S_bohr.dilate lam_star).carrier := by
      have hmul_le : ((2 * k_c : ℕ) : ℝ) * lam_Bstar ≤ lam_star := by
        have h1 : ((2 * k_c : ℕ) : ℝ) * lam_Bstar ≤
            2 * (k_c : ℝ) * (1 / (24 * (k_c : ℝ) * (d : ℝ))) := by
          push_cast; exact mul_le_mul_of_nonneg_left hlam_Bstar_ub (by positivity)
        have h2 : 2 * (k_c : ℝ) * (1 / (24 * (k_c : ℝ) * (d : ℝ))) = 1 / (12 * (d : ℝ)) := by
          field_simp [hkc_pos.ne', hd_pos.ne']; ring
        have h3 : 1 / (12 * (d : ℝ)) ≤ lam_star := by
          dsimp only [lam_star]
          have hrank_le : (S_bohr.rank : ℝ) ≤ d := Nat.cast_le.mpr hS_rankd
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        exact h1.trans (h2.symm ▸ h3)
      rw [hBstar_eq, S_bohr.dilate_dilate hlam_Bstar_pos.le (by positivity)] at hx
      exact S_bohr.carrier_dilate_mono hmul_le hx
    have hy1 : y ∈ (S_bohr.dilate 1).carrier := by rw [BohrSet.dilate_one]; exact hT₀_sub hy
    exact S_bohr.mem_dilate_sub zero_le_one hlam_star_pos.le hy1 hx_S
  have hS'_card : (#S' : ℝ) ≤ 2 * (#S_bohr.carrier : ℝ) := by
    have hlam_le1 : lam_star ≤ 1 := by
      dsimp only [lam_star]
      have hS_ge1 : (1 : ℝ) ≤ S_bohr.rank := Nat.one_le_cast.mpr hS_rank1
      exact (div_le_one (by positivity)).mpr (by linarith)
    have h12 : 12 * (S_bohr.rank : ℝ) * lam_star ≤ 1 := by
      dsimp only [lam_star]
      field_simp [hS_rank_pos.ne']; exact le_rfl
    have hreg_u := (hS_reg lam_star (by rwa [abs_of_pos hlam_star_pos])
      (by rwa [abs_of_pos hlam_star_pos])).2
    rw [abs_of_pos hlam_star_pos] at hreg_u
    exact hreg_u.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  clear_value S'
  have hMmax_cond : 32 * Real.log (2 * (#S' : ℝ) / (#T₀ : ℝ)) ≤ ((k_c - 1 : ℕ) : ℝ) := by
    have hratio : 2 * (#S' : ℝ) / (#T₀ : ℝ) ≤ 8 * (2 / γ) ^ k := by
      have hT₀_pos : (0 : ℝ) < #T₀ := Nat.cast_pos.mpr hT₀_ne.card_pos
      have h2γ_pos : 0 < 2 / γ := by positivity
      have hzpow : (2 / γ) ^ (-(k : ℤ)) = ((2 / γ) ^ k)⁻¹ := by rw [zpow_neg, zpow_natCast]
      rw [div_le_iff₀ hT₀_pos]
      have h1 : 2 * (#S' : ℝ) ≤ 4 * (#S_bohr.carrier : ℝ) := by linarith
      have h2 : 4 * (#S_bohr.carrier : ℝ) =
          (8 * (2 / γ) ^ k) * ((2 : ℝ)⁻¹ * (2 / γ) ^ (-(k : ℤ)) * (#S_bohr.carrier : ℝ)) := by
        rw [hzpow, ← mul_assoc, ← mul_assoc]
        have hcancel : (8 * (2 / γ) ^ k) * (2 : ℝ)⁻¹ * ((2 / γ) ^ k)⁻¹ = 4 := by
          field_simp [pow_ne_zero k h2γ_pos.ne']; ring
        rw [hcancel]
      exact h1.trans (h2.symm ▸ mul_le_mul_of_nonneg_left hT₀_card (by positivity))
    have hT₀_pos : (0 : ℝ) < #T₀ := Nat.cast_pos.mpr hT₀_ne.card_pos
    have hS'_pos : (0 : ℝ) < #S' := by
      have h0 : hT₀_ne.choose ∈ S' := by
        have hmem := hsupp _ hT₀_ne.choose_spec 0 (Bstar.dilate _).zero_mem_carrier
        rwa [sub_zero] at hmem
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, h0⟩)
    have hlog := Real.log_le_log (div_pos (mul_pos zero_lt_two hS'_pos) hT₀_pos) hratio
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
    exact (mul_le_mul_of_nonneg_left hlog (by norm_num)).trans hMmax_ge
  obtain ⟨Λ, hΛ_card, hΛ_cov⟩ :=
    exists_maximal_dissoc_spectrum hT₀_ne (by omega) hsupp hMmax_cond
  exact ⟨B₂tilde, Bstar, T₀, Λ, hB₂tilde_carrier, hB₂tilde_rankd, hBstar_reg, hBstar_freqs,
    hBstar_rankd, hBstar_rad_le, hBstar_rad_lb, hBstar_rad_ub, hT₀_ne, hT₀_ap, hΛ_card, hΛ_cov⟩

private lemma exists_almost_periodicity_bohr_of_spectrum {N : ℕ} [NeZero N] {d k_c : ℕ}
    (hd : 1 ≤ d) (hkc1 : 1 ≤ k_c)
    {B₂ B₂tilde Bstar : BohrSet N}
    (hB₂tilde_carrier : B₂tilde.carrier = B₂.carrier) (hB₂tilde_rankd : B₂tilde.rank ≤ d)
    (hBstar_reg : Bstar.IsRegular) (hBstar_freqs : Bstar.freqs = B₂tilde.freqs)
    (hBstar_rankd : Bstar.rank ≤ d) (hBstar_rad_le : Bstar.radius ≤ B₂tilde.radius)
    (hBstar_rad_lb : B₂.radius / (1152 * (d : ℝ) ^ 2 * (k_c : ℝ)) ≤ Bstar.radius)
    (hBstar_rad_ub : Bstar.radius ≤ 1 / (144 * (k_c : ℝ) * (d : ℝ) ^ 2))
    {β ε : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {T₀ Λ : Finset (ZMod N)} (hΛ_card : #Λ ≤ k_c - 1)
    (hΛ_cov : ∀ r : ZMod N, (1 / 2 : ℝ) * (#T₀ : ℝ) ≤ ‖setDFT T₀ r‖ →
      ∃ c : ZMod N → ℤ, (∀ s ∈ Λ, c s ∈ ({-1, 0, 1} : Set ℤ)) ∧
        (1 / 4 : ℝ) * (#Bstar.carrier : ℝ) ≤
          ‖setDFT Bstar.carrier (r - ∑ s ∈ Λ, (c s : ZMod N) * s)‖) :
    let d' : ℕ := 110592 * k_c
    ∃ B' : BohrSet N,
      B'.IsRegular ∧ B'.carrier ⊆ B₂.carrier ∧ B'.rank ≤ d + d' ∧
      B₂.radius * ε * β / (24 * (d : ℝ) ^ 3 * (d' : ℝ)) ≤ B'.radius ∧
      (∀ b ∈ B'.carrier, ∀ r : ZMod N,
        (1 / 2 : ℝ) * (#T₀ : ℝ) ≤ ‖setDFT T₀ r‖ →
        ‖BohrSet.freqCharEmb r b - 1‖ ≤ ε * Real.sqrt β / 6) := by
  intro d'
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hkc_pos : (0 : ℝ) < k_c := Nat.cast_pos.mpr hkc1
  have hBstar_rad_nn : 0 ≤ Bstar.radius := Bstar.radius_nonneg
  have hB₂_rad_nn : 0 ≤ B₂.radius := B₂.radius_nonneg
  let δ_x : ℝ := ε * Real.sqrt β / (1152 * (d : ℝ))
  have hδ_x_nn : 0 ≤ δ_x := by dsimp only [δ_x]; positivity
  have hδ_x_le1 : δ_x ≤ 1 := by
    dsimp only [δ_x]
    have hsqrt1 : Real.sqrt β ≤ 1 := Real.sqrt_le_one.mpr hβ1
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    exact (div_le_one (by positivity)).mpr (by nlinarith)
  have hcand_rad_nn : 0 ≤ δ_x * Bstar.radius := mul_nonneg hδ_x_nn hBstar_rad_nn
  let B_cand : BohrSet N := ⟨B₂tilde.freqs ∪ Λ, δ_x * Bstar.radius, hcand_rad_nn⟩
  obtain ⟨δ', hδ'_mem, hB'_reg⟩ := BohrSet.exists_isRegular_dilate B_cand
  let B' : BohrSet N := B_cand.dilate δ'
  have hB'_sub : B'.carrier ⊆ B₂.carrier := fun b hb ↦ by
    rw [← hB₂tilde_carrier, BohrSet.mem_carrier_iff]
    intro r hr
    have hrB' : r ∈ B'.freqs := by
      dsimp only [B', B_cand]; rw [BohrSet.freqs_dilate]; exact Finset.mem_union_left _ hr
    have hb_mem := BohrSet.mem_carrier_iff.mp hb r hrB'
    have hrad_le : B'.radius ≤ B₂tilde.radius := by
      dsimp only [B', B_cand]
      rw [BohrSet.radius_dilate_of_nonneg _ (by linarith [hδ'_mem.1])]
      calc
        δ' * (δ_x * Bstar.radius) ≤ 1 * (1 * Bstar.radius) :=
          mul_le_mul hδ'_mem.2 (mul_le_mul_of_nonneg_right hδ_x_le1 hBstar_rad_nn)
            hcand_rad_nn zero_le_one
        _ ≤ B₂tilde.radius := by linarith
    exact hb_mem.trans hrad_le
  have hB'_rank : B'.rank ≤ d + d' := by
    have hr1 : B'.rank ≤ B₂tilde.rank + #Λ := by
      dsimp only [B', B_cand]; rw [BohrSet.rank_dilate, BohrSet.rank_def]
      exact Finset.card_union_le _ _
    have hΛ_d' : #Λ ≤ d' := hΛ_card.trans (by dsimp only [d']; omega)
    omega
  have hB'_rad : B₂.radius * ε * β / (24 * (d : ℝ) ^ 3 * (d' : ℝ)) ≤ B'.radius := by
    have hsqrt_ge : β ≤ Real.sqrt β := by
      calc
        β = Real.sqrt β * Real.sqrt β := (Real.mul_self_sqrt hβ0.le).symm
        _ ≤ 1 * Real.sqrt β := mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hβ1)
          (Real.sqrt_nonneg β)
        _ = Real.sqrt β := one_mul _
    have h1 : B₂.radius * ε * Real.sqrt β / (24 * (d : ℝ) ^ 3 * (d' : ℝ)) ≤ B'.radius := by
      dsimp only [B', B_cand]
      rw [BohrSet.radius_dilate_of_nonneg _ (by linarith [hδ'_mem.1])]
      have hmul := mul_le_mul hδ'_mem.1 (mul_le_mul_of_nonneg_left hBstar_rad_lb hδ_x_nn)
        (by positivity) (by linarith [hδ'_mem.1])
      refine le_trans ?_ hmul
      dsimp only [δ_x, d']
      rw [show ((110592 * k_c : ℕ) : ℝ) = 110592 * (k_c : ℝ) by push_cast; ring]
      field_simp [hd_pos.ne', hkc_pos.ne']
      apply le_of_eq; ring
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_ge
      (mul_nonneg hB₂_rad_nn hε0.le)) (by positivity)).trans h1
  refine ⟨B', hB'_reg, hB'_sub, hB'_rank, hB'_rad, ?_⟩
  let δ_spec : ℝ := ε * Real.sqrt β / 6
  intro b hb r hr
  obtain ⟨c, hc_mem, hc_spec⟩ := hΛ_cov r hr
  let u : ZMod N := r - ∑ s ∈ Λ, (c s : ZMod N) * s
  have hb_Bstar : b ∈ (Bstar.dilate δ_x).carrier := by
    rw [BohrSet.mem_carrier_iff]
    intro s hs
    have hsB' : s ∈ B'.freqs := by
      rw [BohrSet.freqs_dilate, hBstar_freqs] at hs
      dsimp only [B', B_cand]; rw [BohrSet.freqs_dilate]
      exact Finset.mem_union_left _ hs
    have hbm := BohrSet.mem_carrier_iff.mp hb s hsB'
    have hrad : B'.radius ≤ (Bstar.dilate δ_x).radius := by
      rw [BohrSet.radius_dilate_of_nonneg _ hδ_x_nn]
      dsimp only [B', B_cand]
      rw [BohrSet.radius_dilate_of_nonneg _ (by linarith [hδ'_mem.1])]
      exact mul_le_of_le_one_left hcand_rad_nn hδ'_mem.2
    exact hbm.trans hrad
  have hδ_x_12 : 12 * (Bstar.rank : ℝ) * δ_x ≤ 1 := by
    have hrank_le : (Bstar.rank : ℝ) ≤ d := Nat.cast_le.mpr hBstar_rankd
    have h1 : 12 * (Bstar.rank : ℝ) * δ_x ≤ 12 * (d : ℝ) * δ_x := by nlinarith [hδ_x_nn]
    have h2 : 12 * (d : ℝ) * δ_x = ε * Real.sqrt β / 96 := by
      dsimp only [δ_x]; field_simp [hd_pos.ne']; ring
    have hsqrt1 : Real.sqrt β ≤ 1 := Real.sqrt_le_one.mpr hβ1
    nlinarith
  have hu_bound : ‖BohrSet.freqCharEmb u b - 1‖ ≤ δ_spec / 2 := by
    have h1 := norm_freqCharEmb_sub_one_of_largeSpectrum_bohr hBstar_reg hδ_x_nn hδ_x_le1
      hδ_x_12 hb_Bstar hc_spec
    have hrank_le : (Bstar.rank : ℝ) ≤ d := Nat.cast_le.mpr hBstar_rankd
    have h2 : 96 * (Bstar.rank : ℝ) * δ_x ≤ 96 * (d : ℝ) * δ_x := by nlinarith [hδ_x_nn]
    have h3 : 96 * (d : ℝ) * δ_x = δ_spec / 2 := by
      dsimp only [δ_x, δ_spec]; field_simp [hd_pos.ne']; ring
    linarith
  have hΛ_sum_bound : ∑ s ∈ Λ, ‖BohrSet.freqCharEmb ((c s : ZMod N) * s) b - 1‖ ≤
      (#Λ : ℝ) * B'.radius := by
    have hterm : ∀ s ∈ Λ, ‖BohrSet.freqCharEmb ((c s : ZMod N) * s) b - 1‖ ≤ B'.radius := by
      intro s hs
      have hsB' : s ∈ B'.freqs := by
        dsimp only [B', B_cand]; rw [BohrSet.freqs_dilate]; exact Finset.mem_union_right _ hs
      have hsb := BohrSet.mem_carrier_iff.mp hb s hsB'
      rw [← BohrSet.freqCharEmb_apply] at hsb
      have hcs := hc_mem s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcs
      rcases hcs with hn1 | h0 | h1
      · rw [hn1]; simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
        rwa [norm_freqCharEmb_neg_sub_one]
      · rw [h0]; simp [B'.radius_nonneg]
      · rw [h1]; simpa using hsb
    exact (Finset.sum_le_sum hterm).trans_eq (by simp)
  have hΛ_rad_le : (#Λ : ℝ) * B'.radius ≤ δ_spec / 2 := by
    have hΛ_le : (#Λ : ℝ) ≤ k_c := by
      exact_mod_cast hΛ_card.trans (by omega)
    have hrad_le : B'.radius ≤ δ_x * (1 / (144 * (k_c : ℝ) * (d : ℝ) ^ 2)) := by
      dsimp only [B', B_cand]; rw [BohrSet.radius_dilate_of_nonneg _ (by linarith [hδ'_mem.1])]
      exact (mul_le_of_le_one_left hcand_rad_nn hδ'_mem.2).trans
        (mul_le_mul_of_nonneg_left hBstar_rad_ub hδ_x_nn)
    have h1 : (#Λ : ℝ) * B'.radius ≤
        (k_c : ℝ) * (δ_x * (1 / (144 * (k_c : ℝ) * (d : ℝ) ^ 2))) :=
      mul_le_mul hΛ_le hrad_le B'.radius_nonneg (by positivity)
    have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    have h2 : (k_c : ℝ) * (δ_x * (1 / (144 * (k_c : ℝ) * (d : ℝ) ^ 2))) =
        ε * Real.sqrt β / (165888 * (d : ℝ) ^ 3) := by
      dsimp only [δ_x]; field_simp [hkc_pos.ne', hd_pos.ne']; ring
    have h3 : ε * Real.sqrt β / (165888 * (d : ℝ) ^ 3) ≤ δ_spec / 2 := by
      dsimp only [δ_spec]
      rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd_ge1
      nlinarith [mul_nonneg hε0.le (Real.sqrt_nonneg β)]
    linarith
  have hr_eq : r = u + ∑ s ∈ Λ, (c s : ZMod N) * s := by dsimp only [u]; ring
  change ‖BohrSet.freqCharEmb r b - 1‖ ≤ δ_spec
  rw [hr_eq]
  exact (norm_freqCharEmb_add_sub_one_le _ _ b).trans
    (by linarith [norm_freqCharEmb_sum_sub_one_le Λ (fun s ↦ (c s : ZMod N) * s) b])

private lemma almost_periodicity_expectation_le {N : ℕ} [NeZero N]
    (B₁ B₂ B' : BohrSet N) {Y Z D T₀ : Finset (ZMod N)}
    (hY_sub : Y ⊆ B₁.carrier) (hZ_sub : Z ⊆ B₂.carrier)
    (hY_ne : Y.Nonempty) (hZ_ne : Z.Nonempty) (hT₀_ne : T₀.Nonempty)
    (hDB₁ : #D ≤ 2 * #B₁.carrier)
    {β γ ε : ℝ} (hβ0 : 0 < β) (hγ0 : 0 < γ) (hε0 : 0 < ε)
    (hY_eq : (#Y : ℝ) = β * (#B₁.carrier : ℝ))
    (hβ_inv : (#B₁.carrier : ℝ)⁻¹ = β * (#Y : ℝ)⁻¹)
    (hγ_inv : (#B₂.carrier : ℝ)⁻¹ = γ * (#Z : ℝ)⁻¹)
    {p m : ℕ} (hp1 : 1 ≤ p)
    (hp_pow : (4 : ℝ) / β ≤ (2 : ℝ) ^ (2 * p))
    (hm_pow : (576 : ℝ) / (β * ε ^ 2) ≤ (2 : ℝ) ^ (8 * m))
    (hT₀_ap : ∀ t ∈ iteratedSub T₀ (2 * m),
      ∑ w : ZMod N, (convDensity (-Z) D (w + t) - convDensity (-Z) D w) ^ (2 * p) ≤
        2 * ((ε / 3) / 2) ^ (2 * p) * (#D : ℝ))
    (hB'_spec : ∀ b ∈ B'.carrier, ∀ r : ZMod N,
      (1 / 2 : ℝ) * (#T₀ : ℝ) ≤ ‖setDFT T₀ r‖ →
      ‖BohrSet.freqCharEmb r b - 1‖ ≤ ε * Real.sqrt β / 6) :
    |finAvg B'.carrier (fun b ↦ finAvg B₁.carrier (fun y ↦ finAvg B₂.carrier (fun z ↦
        (if z - y + b ∈ D then (1 : ℝ) else 0) *
        (if y ∈ Y then (1 : ℝ) else 0) *
        (if z ∈ Z then (1 : ℝ) else 0)))) -
      finAvg B₁.carrier (fun y ↦ finAvg B₂.carrier (fun z ↦
        (if z - y ∈ D then (1 : ℝ) else 0) *
        (if y ∈ Y then (1 : ℝ) else 0) *
        (if z ∈ Z then (1 : ℝ) else 0)))| ≤ ε * β * γ := by
  have hY_pos : (0 : ℝ) < #Y := Nat.cast_pos.mpr hY_ne.card_pos
  have hZ_neg_ne : (-Z).Nonempty :=
    ⟨-hZ_ne.choose, Finset.mem_neg.mpr ⟨_, hZ_ne.choose_spec, rfl⟩⟩
  let δ_spec : ℝ := ε * Real.sqrt β / 6
  let f : ZMod N → ℝ := convDensity (-Z) D
  let g : ZMod N → ℝ := smoothConv (-Z) D T₀ m
  have hgf : ∑ w : ZMod N, (g w - f w) ^ (2 * p) ≤ 2 * ((ε / 3) / 2) ^ (2 * p) * (#D : ℝ) :=
    sum_pow_smoothConv_sub_convDensity_le hT₀_ne hT₀_ap
  have hDY_le : (#D : ℝ) / (#Y : ℝ) ≤ 2 / β := by
    have hDB : (#D : ℝ) ≤ 2 * (#B₁.carrier : ℝ) := by exact_mod_cast hDB₁
    rw [div_le_div_iff₀ hY_pos hβ0, hY_eq]
    nlinarith [hβ0]
  have herr_fg_shift : ∀ b : ZMod N,
      (#Y : ℝ)⁻¹ * ∑ y ∈ Y, |f (y + b) - g (y + b)| ≤ ε / 3 := fun b ↦ by
    have hj := (convexOn_pow (2 * p)).map_sum_le (t := Y) (w := fun _ ↦ (#Y : ℝ)⁻¹)
      (p := fun y ↦ |f (y + b) - g (y + b)|) (fun _ _ ↦ inv_nonneg.mpr hY_pos.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hY_pos.ne'])
      (fun _ _ ↦ abs_nonneg _)
    simp only [smul_eq_mul, ← Finset.mul_sum, Even.pow_abs (even_two_mul p)] at hj
    have hsum_le : ∑ y ∈ Y, (f (y + b) - g (y + b)) ^ (2 * p) ≤
        ∑ w : ZMod N, (g w - f w) ^ (2 * p) := by
      have h1 : ∑ y ∈ Y, (f (y + b) - g (y + b)) ^ (2 * p) ≤
          ∑ w : ZMod N, (f (w + b) - g (w + b)) ^ (2 * p) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Even.pow_nonneg (even_two_mul p) _
      have h2 : ∑ w : ZMod N, (f (w + b) - g (w + b)) ^ (2 * p) =
          ∑ u : ZMod N, (g u - f u) ^ (2 * p) :=
        Fintype.sum_equiv (Equiv.addRight b) _ _ fun w ↦ by
          change (f (w + b) - g (w + b)) ^ (2 * p) = (g (w + b) - f (w + b)) ^ (2 * p)
          rw [← Even.pow_abs (even_two_mul p) (f (w + b) - g (w + b)), abs_sub_comm,
            Even.pow_abs (even_two_mul p)]
      exact h1.trans_eq h2
    have hpow_le : ((#Y : ℝ)⁻¹ * ∑ y ∈ Y, |f (y + b) - g (y + b)|) ^ (2 * p) ≤
        (ε / 3) ^ (2 * p) := by
      calc
        ((#Y : ℝ)⁻¹ * ∑ y ∈ Y, |f (y + b) - g (y + b)|) ^ (2 * p)
          ≤ (#Y : ℝ)⁻¹ * ∑ y ∈ Y, (f (y + b) - g (y + b)) ^ (2 * p) := hj
        _ ≤ (#Y : ℝ)⁻¹ * (2 * ((ε / 3) / 2) ^ (2 * p) * (#D : ℝ)) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans hgf) (inv_nonneg.mpr hY_pos.le)
        _ = (2 * ((#D : ℝ) / (#Y : ℝ))) * ((ε / 3) / 2) ^ (2 * p) := by ring
        _ ≤ (2 : ℝ) ^ (2 * p) * ((ε / 3) / 2) ^ (2 * p) :=
          mul_le_mul_of_nonneg_right (by linarith [show 2 * (2 / β) = 4 / β by ring])
            (by positivity)
        _ = (ε / 3) ^ (2 * p) := by rw [← mul_pow]; congr 1; ring
    exact le_of_pow_le_pow_left₀ (by omega) (by positivity) hpow_le
  have herr_gf : (#Y : ℝ)⁻¹ * ∑ y ∈ Y, |g y - f y| ≤ ε / 3 := by
    simpa only [add_zero, abs_sub_comm] using herr_fg_shift 0
  have herr_gg : ∀ b ∈ B'.carrier, (#Y : ℝ)⁻¹ * ∑ y ∈ Y, |g (y + b) - g y| ≤ ε / 3 :=
      fun b hb ↦ by
    have hj := (convexOn_pow 2).map_sum_le (t := Y) (w := fun _ ↦ (#Y : ℝ)⁻¹)
      (p := fun y ↦ |g (y + b) - g y|) (fun _ _ ↦ inv_nonneg.mpr hY_pos.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hY_pos.ne'])
      (fun _ _ ↦ abs_nonneg _)
    simp only [smul_eq_mul, ← Finset.mul_sum, sq_abs] at hj
    have hsum_le : ∑ y ∈ Y, (g (y + b) - g y) ^ 2 ≤ ∑ w : ZMod N, (g (w + b) - g w) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have hL2 := sum_sq_smoothConv_shift_le (L := D) hZ_neg_ne hT₀_ne m (hB'_spec b hb)
    have h2m_le : 4 * (1 / 2 : ℝ) ^ (8 * m) ≤ β * ε ^ 2 / 144 := by
      have hpow_le : (1 / 2 : ℝ) ^ (8 * m) ≤ β * ε ^ 2 / 576 := by
        rw [one_div, inv_pow]
        exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by
          have h1 := mul_le_mul_of_nonneg_right hm_pow (by positivity : 0 ≤ β * ε ^ 2 / 576)
          have h2 : (576 : ℝ) / (β * ε ^ 2) * (β * ε ^ 2 / 576) = 1 := by
            field_simp [hβ0.ne', hε0.ne']
          linarith)
      linarith
    have hδ_sq : δ_spec ^ 2 = ε ^ 2 * β / 36 := by
      dsimp only [δ_spec]; rw [div_pow, mul_pow, Real.sq_sqrt hβ0.le]; ring
    have hsq_le : ((#Y : ℝ)⁻¹ * ∑ y ∈ Y, |g (y + b) - g y|) ^ 2 ≤ (ε / 3) ^ 2 := by
      calc
        ((#Y : ℝ)⁻¹ * ∑ y ∈ Y, |g (y + b) - g y|) ^ 2
          ≤ (#Y : ℝ)⁻¹ * ∑ y ∈ Y, (g (y + b) - g y) ^ 2 := hj
        _ ≤ (#Y : ℝ)⁻¹ * ((δ_spec ^ 2 + 4 * (1 / 2 : ℝ) ^ (8 * m)) * (#D : ℝ)) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans hL2) (inv_nonneg.mpr hY_pos.le)
        _ = ((#D : ℝ) / (#Y : ℝ)) * (δ_spec ^ 2 + 4 * (1 / 2 : ℝ) ^ (8 * m)) := by ring
        _ ≤ (2 / β) * (ε ^ 2 * β / 36 + β * ε ^ 2 / 144) :=
          mul_le_mul hDY_le (by linarith [hδ_sq, h2m_le]) (by positivity) (by positivity)
        _ = 5 * ε ^ 2 / 72 := by field_simp [hβ0.ne']; ring
        _ ≤ (ε / 3) ^ 2 := by nlinarith [sq_nonneg ε]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq_le
  have herr_ff : ∀ b ∈ B'.carrier, (#Y : ℝ)⁻¹ * ∑ y ∈ Y, |f (y + b) - f y| ≤ ε := fun b hb ↦ by
    have hpt : ∀ y ∈ Y, |f (y + b) - f y| ≤ |f (y + b) - g (y + b)| + |g (y + b) - g y| +
        |g y - f y| := fun y _ ↦ by
      calc
        |f (y + b) - f y| = |(f (y + b) - g (y + b)) + (g (y + b) - g y) + (g y - f y)| := by
          congr 1; ring
        _ ≤ |(f (y + b) - g (y + b)) + (g (y + b) - g y)| + |g y - f y| := abs_add_le _ _
        _ ≤ |f (y + b) - g (y + b)| + |g (y + b) - g y| + |g y - f y| :=
          add_le_add (abs_add_le _ _) le_rfl
    have hsum := Finset.sum_le_sum hpt
    simp only [Finset.sum_add_distrib] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hY_pos.le)
    rw [mul_add, mul_add] at hmul
    linarith [herr_fg_shift b, herr_gg b hb, herr_gf]
  let E : ZMod N → ℝ := fun b ↦ finAvg B₁.carrier (fun y ↦ finAvg B₂.carrier (fun z ↦
    (if z - y + b ∈ D then (1 : ℝ) else 0) * (if y ∈ Y then (1 : ℝ) else 0) *
      (if z ∈ Z then (1 : ℝ) else 0)))
  have hE_eq : ∀ b : ZMod N, E b = γ * (#B₁.carrier : ℝ)⁻¹ * ∑ y ∈ Y, f (y - b) := fun b ↦ by
    dsimp only [E, f]
    rw [finAvg_def]
    have hinner : ∀ y ∈ B₁.carrier, finAvg B₂.carrier (fun z ↦
        (if z - y + b ∈ D then (1 : ℝ) else 0) * (if y ∈ Y then (1 : ℝ) else 0) *
          (if z ∈ Z then (1 : ℝ) else 0)) =
        if y ∈ Y then γ * convDensity (-Z) D (y - b) else 0 := fun y _ ↦ by
      by_cases hy : y ∈ Y
      · simp only [hy, ↓reduceIte, mul_one, finAvg_def, convDensity_neg]
        have hsumZ : ∑ z ∈ B₂.carrier,
            (if z - y + b ∈ D then (1 : ℝ) else 0) * (if z ∈ Z then (1 : ℝ) else 0) =
            ∑ z ∈ Z, if z - (y - b) ∈ D then (1 : ℝ) else 0 := by
          have h1 : ∀ z ∈ B₂.carrier,
              (if z - y + b ∈ D then (1 : ℝ) else 0) * (if z ∈ Z then (1 : ℝ) else 0) =
              if z ∈ Z then (if z - (y - b) ∈ D then (1 : ℝ) else 0) else 0 := fun z _ ↦ by
            by_cases hz : z ∈ Z <;> simp [hz, show z - y + b = z - (y - b) by ring]
          rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr hZ_sub]
        rw [hsumZ, hγ_inv, mul_assoc]
      · simp [hy, finAvg_def]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hY_sub, ← Finset.mul_sum]
    ring
  have hE_neg : finAvg B'.carrier E = finAvg B'.carrier (fun b ↦ E (-b)) := by
    rw [finAvg_def, finAvg_def]
    congr 1
    have hcard : B'.carrier = (-B'.carrier) := B'.neg_carrier.symm
    conv_lhs => rw [hcard, Finset.neg_def, Finset.sum_image neg_injective.injOn]
  have hE0_eq : finAvg B₁.carrier (fun y ↦ finAvg B₂.carrier (fun z ↦
      (if z - y ∈ D then (1 : ℝ) else 0) * (if y ∈ Y then (1 : ℝ) else 0) *
        (if z ∈ Z then (1 : ℝ) else 0))) = E 0 := by
    dsimp only [E]; simp
  change |finAvg B'.carrier E - _| ≤ ε * β * γ
  rw [hE0_eq, hE_neg]
  have hB'_pos : (0 : ℝ) < #B'.carrier := Nat.cast_pos.mpr B'.card_carrier_pos
  have hdiff_b : ∀ b ∈ B'.carrier, |E (-b) - E 0| ≤ ε * β * γ := fun b hb ↦ by
    rw [hE_eq (-b), hE_eq 0]
    simp only [sub_zero, sub_neg_eq_add]
    have hB₁_pos : (0 : ℝ) < #B₁.carrier := Nat.cast_pos.mpr B₁.card_carrier_pos
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
    calc
      γ * (#B₁.carrier : ℝ)⁻¹ * |∑ y ∈ Y, (f (y + b) - f y)|
        ≤ γ * (#B₁.carrier : ℝ)⁻¹ * ∑ y ∈ Y, |f (y + b) - f y| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = γ * β * ((#Y : ℝ)⁻¹ * ∑ y ∈ Y, |f (y + b) - f y|) := by
          rw [hβ_inv]; ring
      _ ≤ γ * β * ε := mul_le_mul_of_nonneg_left (herr_ff b hb) (by positivity)
      _ = ε * β * γ := by ring
  rw [finAvg_def, show E 0 = (#B'.carrier : ℝ)⁻¹ * ∑ _b ∈ B'.carrier, E 0 by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hB'_pos.ne', one_mul],
    ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hB'_pos.le)]
  calc
    (#B'.carrier : ℝ)⁻¹ * |∑ b ∈ B'.carrier, (E (-b) - E 0)|
      ≤ (#B'.carrier : ℝ)⁻¹ * ∑ b ∈ B'.carrier, |E (-b) - E 0| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hB'_pos.le)
    _ ≤ (#B'.carrier : ℝ)⁻¹ * ∑ _b ∈ B'.carrier, (ε * β * γ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hdiff_b) (inv_nonneg.mpr hB'_pos.le)
    _ = ε * β * γ := by simp [hB'_pos.ne']

/-- **Almost-periodicity for indicator convolutions on regular chordal Bohr sets**:
given `1 ≤ d`, Bohr sets `B₁, B₂` on `ZMod N` with `B₂` regular of rank at most `d` and
`B₂.radius ≤ 2`, error `0 < ε ≤ 1`, nonempty `Y ⊆ B₁.carrier` and `Z ⊆ B₂.carrier` of relative
densities `β = B₁.relDensity Y` and `γ = B₂.relDensity Z`, and `D` with `#D ≤ 2 * #B₁.carrier`
(generalizing Theorem 7 by not requiring regularity or rank bound on `B₁` or `#Y ≤ #D`), there
exist a regular Bohr set `B'` with `B'.carrier ⊆ B₂.carrier` and `1 ≤ d'` with `B'.rank ≤ d + d'`,
`B'.radius ≥ B₂.radius * ε * β / (24 * d ^ 3 * d')`, and
`d' ≤ apConst * ε ^ (-4 : ℤ) * (Real.log (2 * β⁻¹)) ^ 3 * Real.log (2 * γ⁻¹)`, such that
`|𝔼_{b ∈ B', y ∈ B₁, z ∈ B₂} 1_D(z - y + b) 1_Y(y) 1_Z(z) -
  𝔼_{y ∈ B₁, z ∈ B₂} 1_D(z - y) 1_Y(y) 1_Z(z)| ≤ ε * β * γ`. -/
theorem almost_periodicity {N : ℕ} [NeZero N] {d : ℕ} (hd : 1 ≤ d)
    (B₁ B₂ : BohrSet N) (hB₂_reg : B₂.IsRegular)
    (hB₂_rank : B₂.rank ≤ d) (hB₂_rad : B₂.radius ≤ 2)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {Y Z D : Finset (ZMod N)} (hY_sub : Y ⊆ B₁.carrier) (hZ_sub : Z ⊆ B₂.carrier)
    (hY_ne : Y.Nonempty) (hZ_ne : Z.Nonempty)
    (hDB₁ : #D ≤ 2 * #B₁.carrier) :
    ∃ (B' : BohrSet N) (d' : ℕ),
      B'.IsRegular ∧ B'.carrier ⊆ B₂.carrier ∧ 1 ≤ d' ∧ B'.rank ≤ d + d' ∧
      B₂.radius * ε * B₁.relDensity Y / (24 * (d : ℝ) ^ 3 * (d' : ℝ)) ≤ B'.radius ∧
      (d' : ℝ) ≤ apConst * ε ^ (-4 : ℤ) *
        (Real.log (2 * (B₁.relDensity Y)⁻¹)) ^ 3 * Real.log (2 * (B₂.relDensity Z)⁻¹) ∧
      |finAvg B'.carrier (fun b ↦ finAvg B₁.carrier (fun y ↦ finAvg B₂.carrier (fun z ↦
          (if z - y + b ∈ D then (1 : ℝ) else 0) *
          (if y ∈ Y then (1 : ℝ) else 0) *
          (if z ∈ Z then (1 : ℝ) else 0)))) -
        finAvg B₁.carrier (fun y ↦ finAvg B₂.carrier (fun z ↦
          (if z - y ∈ D then (1 : ℝ) else 0) *
          (if y ∈ Y then (1 : ℝ) else 0) *
          (if z ∈ Z then (1 : ℝ) else 0)))| ≤ ε * B₁.relDensity Y * B₂.relDensity Z := by
  set β : ℝ := B₁.relDensity Y
  set γ : ℝ := B₂.relDensity Z
  have hB₁_pos : (0 : ℝ) < #B₁.carrier := Nat.cast_pos.mpr B₁.card_carrier_pos
  have hB₂_pos : (0 : ℝ) < #B₂.carrier := Nat.cast_pos.mpr B₂.card_carrier_pos
  have hY_pos : (0 : ℝ) < #Y := Nat.cast_pos.mpr hY_ne.card_pos
  have hZ_pos : (0 : ℝ) < #Z := Nat.cast_pos.mpr hZ_ne.card_pos
  have hβ0 : 0 < β := div_pos hY_pos hB₁_pos
  have hβ1 : β ≤ 1 := (div_le_one hB₁_pos).mpr (Nat.cast_le.mpr (Finset.card_le_card hY_sub))
  have hγ0 : 0 < γ := div_pos hZ_pos hB₂_pos
  have hγ1 : γ ≤ 1 := (div_le_one hB₂_pos).mpr (Nat.cast_le.mpr (Finset.card_le_card hZ_sub))
  have hY_eq : (#Y : ℝ) = β * (#B₁.carrier : ℝ) := (div_mul_cancel₀ _ hB₁_pos.ne').symm
  have hZ_eq : (#Z : ℝ) = γ * (#B₂.carrier : ℝ) := (div_mul_cancel₀ _ hB₂_pos.ne').symm
  clear_value β γ
  have hβ_inv : (#B₁.carrier : ℝ)⁻¹ = β * (#Y : ℝ)⁻¹ := by
    rw [hY_eq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hβ0.ne', one_mul]
  have hγ_inv : (#B₂.carrier : ℝ)⁻¹ = γ * (#Z : ℝ)⁻¹ := by
    rw [hZ_eq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hγ0.ne', one_mul]
  obtain ⟨p, m, k, M_max, hp1, hm1, hpk, _, hMmax1, hp_pow, hm_pow, hk_bound, hMmax_ge, hd'_ub⟩ :=
    ap_parameter_bounds hβ0 hβ1 hγ0 hγ1 hε0 hε1
  obtain ⟨B₂tilde, Bstar, T₀, Λ, hB₂tilde_carrier, hB₂tilde_rankd, hBstar_reg, hBstar_freqs,
      hBstar_rankd, hBstar_rad_le, hBstar_rad_lb, hBstar_rad_ub, hT₀_ne, hT₀_ap, hΛ_card,
      hΛ_cov⟩ :=
    exists_smooth_periods_and_spectrum hd B₂ hB₂_reg hB₂_rank hB₂_rad hγ0 hε0 hZ_sub hZ_ne hZ_eq
      hp1 hm1 hpk (k_c := M_max + 1) (by omega) hk_bound (by simpa using hMmax_ge)
  obtain ⟨B', hB'_reg, hB'_sub, hB'_rank, hB'_rad, hB'_spec⟩ :=
    exists_almost_periodicity_bohr_of_spectrum hd (k_c := M_max + 1) (by omega)
      hB₂tilde_carrier hB₂tilde_rankd hBstar_reg hBstar_freqs hBstar_rankd hBstar_rad_le
      hBstar_rad_lb hBstar_rad_ub hβ0 hβ1 hε0 hε1 hΛ_card hΛ_cov
  have hd'_real_ub : ((110592 * (M_max + 1) : ℕ) : ℝ) ≤
      apConst * ε ^ (-4 : ℤ) * (Real.log (2 * β⁻¹)) ^ 3 * Real.log (2 * γ⁻¹) := by
    rwa [Nat.cast_mul, Nat.cast_ofNat]
  exact ⟨B', 110592 * (M_max + 1), hB'_reg, hB'_sub, by omega, hB'_rank, hB'_rad, hd'_real_ub,
    almost_periodicity_expectation_le B₁ B₂ B' hY_sub hZ_sub hY_ne hZ_ne hT₀_ne hDB₁
      hβ0 hγ0 hε0 hY_eq hβ_inv hγ_inv hp1 hp_pow hm_pow hT₀_ap hB'_spec⟩

/-- Existential-constant form of Theorem 7 (`almost_periodicity`) with uniform rank-increment
constant `1 ≤ C`. -/
theorem exists_almost_periodicity_const :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {N : ℕ} [NeZero N] {d : ℕ}, 1 ≤ d →
        ∀ (B₁ B₂ : BohrSet N), B₁.IsRegular → B₂.IsRegular →
          B₁.rank ≤ d → B₂.rank ≤ d → B₂.radius ≤ 2 →
          ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
            ∀ {Y Z D : Finset (ZMod N)}, Y ⊆ B₁.carrier → Z ⊆ B₂.carrier →
              Y.Nonempty → Z.Nonempty → #Y ≤ #D → #D ≤ 2 * #B₁.carrier →
                ∃ (B' : BohrSet N) (d' : ℕ),
                  B'.IsRegular ∧ B'.carrier ⊆ B₂.carrier ∧ 1 ≤ d' ∧ B'.rank ≤ d + d' ∧
                  B₂.radius * ε * B₁.relDensity Y / (24 * (d : ℝ) ^ 3 * (d' : ℝ)) ≤ B'.radius ∧
                  (d' : ℝ) ≤ C * ε ^ (-4 : ℤ) *
                    (Real.log (2 * (B₁.relDensity Y)⁻¹)) ^ 3 *
                      Real.log (2 * (B₂.relDensity Z)⁻¹) ∧
                  |finAvg B'.carrier (fun b ↦ finAvg B₁.carrier (fun y ↦
                      finAvg B₂.carrier (fun z ↦
                        (if z - y + b ∈ D then (1 : ℝ) else 0) *
                        (if y ∈ Y then (1 : ℝ) else 0) *
                        (if z ∈ Z then (1 : ℝ) else 0)))) -
                    finAvg B₁.carrier (fun y ↦ finAvg B₂.carrier (fun z ↦
                      (if z - y ∈ D then (1 : ℝ) else 0) *
                      (if y ∈ Y then (1 : ℝ) else 0) *
                      (if z ∈ Z then (1 : ℝ) else 0)))| ≤
                        ε * B₁.relDensity Y * B₂.relDensity Z := by
  refine ⟨apConst, one_le_apConst, ?_⟩
  intro N _ d hd B₁ B₂ _ hB₂_reg _ hB₂_rank hB₂_rad ε hε0 hε1 Y Z D hY_sub hZ_sub hY_ne hZ_ne _ hDB₁
  exact almost_periodicity hd B₁ B₂ hB₂_reg hB₂_rank hB₂_rad hε0 hε1 hY_sub hZ_sub hY_ne hZ_ne hDB₁

/-- Difference-orientation form of `almost_periodicity` (`y - z + w ∈ D`), deduced from
`almost_periodicity` applied to `-D` and negation symmetry `B'.neg_carrier`. -/
theorem almost_periodicity_sub {N : ℕ} [NeZero N] {d : ℕ} (hd : 1 ≤ d)
    (B₁ B₂ : BohrSet N) (hB₂_reg : B₂.IsRegular)
    (hB₂_rank : B₂.rank ≤ d) (hB₂_rad : B₂.radius ≤ 2)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {Y Z D : Finset (ZMod N)} (hY_sub : Y ⊆ B₁.carrier) (hZ_sub : Z ⊆ B₂.carrier)
    (hY_ne : Y.Nonempty) (hZ_ne : Z.Nonempty)
    (hDB₁ : #D ≤ 2 * #B₁.carrier) :
    ∃ (B' : BohrSet N) (d' : ℕ),
      B'.IsRegular ∧ B'.carrier ⊆ B₂.carrier ∧ 1 ≤ d' ∧ B'.rank ≤ d + d' ∧
      B₂.radius * ε * B₁.relDensity Y / (24 * (d : ℝ) ^ 3 * (d' : ℝ)) ≤ B'.radius ∧
      (d' : ℝ) ≤ apConst * ε ^ (-4 : ℤ) *
        (Real.log (2 * (B₁.relDensity Y)⁻¹)) ^ 3 * Real.log (2 * (B₂.relDensity Z)⁻¹) ∧
      |finAvg B'.carrier (fun w ↦ finAvg B₁.carrier (fun y ↦ finAvg B₂.carrier (fun z ↦
          (if y - z + w ∈ D then (1 : ℝ) else 0) *
          (if y ∈ Y then (1 : ℝ) else 0) *
          (if z ∈ Z then (1 : ℝ) else 0)))) -
        finAvg B₁.carrier (fun y ↦ finAvg B₂.carrier (fun z ↦
          (if y - z ∈ D then (1 : ℝ) else 0) *
          (if y ∈ Y then (1 : ℝ) else 0) *
          (if z ∈ Z then (1 : ℝ) else 0)))| ≤ ε * B₁.relDensity Y * B₂.relDensity Z := by
  obtain ⟨B', d', hreg', hsub', hd'1, hrank', hrad', hd'ub, herr⟩ :=
    almost_periodicity hd B₁ B₂ hB₂_reg hB₂_rank hB₂_rad hε0 hε1
      hY_sub hZ_sub hY_ne hZ_ne (by simpa [Finset.card_neg] using hDB₁) (D := -D)
  refine ⟨B', d', hreg', hsub', hd'1, hrank', hrad', hd'ub, ?_⟩
  have h1 :
      finAvg B'.carrier (fun w ↦ finAvg B₁.carrier (fun y ↦ finAvg B₂.carrier (fun z ↦
        (if y - z + w ∈ D then (1 : ℝ) else 0) *
        (if y ∈ Y then (1 : ℝ) else 0) *
        (if z ∈ Z then (1 : ℝ) else 0)))) =
      finAvg B'.carrier (fun b ↦ finAvg B₁.carrier (fun y ↦ finAvg B₂.carrier (fun z ↦
        (if z - y + b ∈ -D then (1 : ℝ) else 0) *
        (if y ∈ Y then (1 : ℝ) else 0) *
        (if z ∈ Z then (1 : ℝ) else 0)))) := by
    rw [finAvg_def, finAvg_def]
    congr 1
    conv_rhs => rw [← B'.neg_carrier, Finset.neg_def, Finset.sum_image neg_injective.injOn]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    congr 1; ext y; congr 1; ext z
    simp [show -(z - y + -w) = y - z + w by ring]
  have h2 :
      finAvg B₁.carrier (fun y ↦ finAvg B₂.carrier (fun z ↦
        (if y - z ∈ D then (1 : ℝ) else 0) *
        (if y ∈ Y then (1 : ℝ) else 0) *
        (if z ∈ Z then (1 : ℝ) else 0))) =
      finAvg B₁.carrier (fun y ↦ finAvg B₂.carrier (fun z ↦
        (if z - y ∈ -D then (1 : ℝ) else 0) *
        (if y ∈ Y then (1 : ℝ) else 0) *
        (if z ∈ Z then (1 : ℝ) else 0))) := by
    congr 1; ext y; congr 1; ext z
    simp [show -(z - y) = y - z by ring]
  rwa [h1, h2]

/-- Existential-constant form of `almost_periodicity_sub` with uniform rank-increment constant
`1 ≤ C`. -/
theorem exists_almost_periodicity_sub_const :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {N : ℕ} [NeZero N] {d : ℕ}, 1 ≤ d →
        ∀ (B₁ B₂ : BohrSet N), B₁.IsRegular → B₂.IsRegular →
          B₁.rank ≤ d → B₂.rank ≤ d → B₂.radius ≤ 2 →
          ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
            ∀ {Y Z D : Finset (ZMod N)}, Y ⊆ B₁.carrier → Z ⊆ B₂.carrier →
              Y.Nonempty → Z.Nonempty → #Y ≤ #D → #D ≤ 2 * #B₁.carrier →
                ∃ (B' : BohrSet N) (d' : ℕ),
                  B'.IsRegular ∧ B'.carrier ⊆ B₂.carrier ∧ 1 ≤ d' ∧ B'.rank ≤ d + d' ∧
                  B₂.radius * ε * B₁.relDensity Y / (24 * (d : ℝ) ^ 3 * (d' : ℝ)) ≤ B'.radius ∧
                  (d' : ℝ) ≤ C * ε ^ (-4 : ℤ) *
                    (Real.log (2 * (B₁.relDensity Y)⁻¹)) ^ 3 *
                      Real.log (2 * (B₂.relDensity Z)⁻¹) ∧
                  |finAvg B'.carrier (fun w ↦ finAvg B₁.carrier (fun y ↦
                      finAvg B₂.carrier (fun z ↦
                        (if y - z + w ∈ D then (1 : ℝ) else 0) *
                        (if y ∈ Y then (1 : ℝ) else 0) *
                        (if z ∈ Z then (1 : ℝ) else 0)))) -
                    finAvg B₁.carrier (fun y ↦ finAvg B₂.carrier (fun z ↦
                      (if y - z ∈ D then (1 : ℝ) else 0) *
                      (if y ∈ Y then (1 : ℝ) else 0) *
                      (if z ∈ Z then (1 : ℝ) else 0)))| ≤
                        ε * B₁.relDensity Y * B₂.relDensity Z := by
  refine ⟨apConst, one_le_apConst, ?_⟩
  intro N _ d hd B₁ B₂ _ hB₂_reg _ hB₂_rank hB₂_rad ε hε0 hε1 Y Z D hY_sub hZ_sub hY_ne hZ_ne _ hDB₁
  exact almost_periodicity_sub hd B₁ B₂ hB₂_reg hB₂_rank hB₂_rad hε0 hε1
    hY_sub hZ_sub hY_ne hZ_ne hDB₁

end AlmostPeriodicityTheorem

/-! ### 2. Sharpness Counterexamples on `ZMod 5` -/

section Counterexamples

private lemma norm_stdAddChar_five_gt_of_ne_zero {x : ZMod 5} (hx : x ≠ 0) :
    (13 : ℝ) / 12 < ‖(ZMod.stdAddChar x : ℂ) - 1‖ := by
  have hsin1 : (13 : ℝ) / 12 < 2 * Real.sin (Real.pi / 5) := by
    have hcube := Real.sin_gt_sub_cube (x := Real.pi / 5) (by positivity)
    have hpow : (Real.pi / 5) ^ 3 ≤ (3.15 / 5 : ℝ) ^ 3 := by gcongr; exact Real.pi_lt_d2.le
    linarith [Real.pi_gt_d2]
  have hsin2 : 2 * Real.sin (Real.pi / 5) < 2 * Real.sin (2 * Real.pi / 5) := by
    linarith [Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_pos] : Real.pi / 5 < 2 * Real.pi / 5)]
  have hval : ∀ m : ℤ, ‖(ZMod.stdAddChar (m : ZMod 5) : ℂ) - 1‖ =
      2 * |Real.sin ((m : ℝ) * Real.pi / 5)| := fun m ↦ by
    rw [ZMod.stdAddChar_coe, show (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / ((5 : ℕ) : ℂ)) =
      Complex.I * ((2 * (m : ℝ) * Real.pi / 5 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
      show |(2 : ℝ)| = 2 by norm_num]
    congr 3; ring
  have hcases : x = ((1 : ℤ) : ZMod 5) ∨ x = ((2 : ℤ) : ZMod 5) ∨
      x = ((-2 : ℤ) : ZMod 5) ∨ x = ((-1 : ℤ) : ZMod 5) := by revert x hx; decide
  have hpos1 : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hpos2 : 0 < Real.sin (2 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  rcases hcases with rfl | rfl | rfl | rfl
  · rw [hval 1, Int.cast_one, one_mul, abs_of_pos hpos1]; exact hsin1
  · rw [hval 2, Int.cast_ofNat, abs_of_pos hpos2]; exact hsin1.trans hsin2
  · rw [hval (-2), Int.cast_neg, Int.cast_ofNat, neg_mul, neg_div, Real.sin_neg, abs_neg,
      abs_of_pos hpos2]; exact hsin1.trans hsin2
  · rw [hval (-1), Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_div, Real.sin_neg,
      abs_neg, abs_of_pos hpos1]; exact hsin1

private lemma bohr_five_unit_carrier {r : ℝ} (hr0 : 0 ≤ r) (hr13 : r ≤ 13 / 12) :
    (⟨{1}, r, hr0⟩ : BohrSet 5).carrier = {0} := by
  ext x
  simp only [BohrSet.mem_carrier_iff, Finset.mem_singleton, forall_eq, one_mul]
  refine ⟨fun hx ↦ ?_, fun h ↦ by subst h; simp [hr0]⟩
  by_contra hx0
  linarith [norm_stdAddChar_five_gt_of_ne_zero hx0]

private lemma bohr_five_unit_isRegular : (⟨{1}, 1, zero_le_one⟩ : BohrSet 5).IsRegular := by
  let B : BohrSet 5 := ⟨{1}, 1, zero_le_one⟩
  rw [BohrSet.isRegular_def, show B.rank = 1 by decide]
  intro δ _ h12; norm_num at h12
  have habs := abs_le.mp (by linarith : |δ| ≤ 1 / 12)
  have hB0 : B.carrier = {0} := bohr_five_unit_carrier zero_le_one (by norm_num)
  have hdil0 : (B.dilate (1 + δ)).carrier = {0} := by
    have hBdil : B.dilate (1 + δ) = ⟨{1}, 1 + δ, by linarith⟩ :=
      BohrSet.ext (BohrSet.freqs_dilate B (1 + δ))
        (by rw [BohrSet.radius_dilate_of_nonneg B (by linarith)]; dsimp only [B]; ring)
    rw [hBdil]
    exact bohr_five_unit_carrier (by linarith) (by linarith)
  rw [hB0, hdil0]; simp only [Finset.card_singleton, Nat.cast_one, mul_one]
  exact ⟨by linarith [abs_nonneg δ], by linarith [abs_nonneg δ]⟩

private lemma carrier_eq_univ_of_two_le_radius {N : ℕ} [NeZero N] {B : BohrSet N}
    (hB : 2 ≤ B.radius) : B.carrier = Finset.univ := by
  ext x
  simp only [BohrSet.mem_carrier_iff, Finset.mem_univ, iff_true]
  intro r _
  have hnorm : ‖(ZMod.stdAddChar (r * x) : ℂ) - 1‖ ≤ 2 := by
    rw [← BohrSet.freqCharEmb_apply]
    exact (norm_sub_le _ _).trans_eq (by
      rw [(BohrSet.freqCharEmb r).norm_apply, norm_one]; norm_num)
  exact hnorm.trans hB

private lemma bohr_five_large_isRegular {ρ : ℝ} (hρ : 3 ≤ ρ) :
    (⟨{1}, ρ, by linarith⟩ : BohrSet 5).IsRegular := by
  let B : BohrSet 5 := ⟨{1}, ρ, by linarith⟩
  rw [BohrSet.isRegular_def, show B.rank = 1 by simp [B, BohrSet.rank_def]]
  intro δ _ h12; norm_num at h12
  have habs := abs_le.mp (by linarith : |δ| ≤ 1 / 12)
  have hB_univ : B.carrier = Finset.univ :=
    carrier_eq_univ_of_two_le_radius (by dsimp only [B]; linarith)
  have hdil_univ : (B.dilate (1 + δ)).carrier = Finset.univ := by
    refine carrier_eq_univ_of_two_le_radius ?_
    rw [BohrSet.radius_dilate_of_nonneg B (by linarith)]
    dsimp only [B]; nlinarith
  rw [hB_univ, hdil_univ]
  have hnn : 0 ≤ 12 * ((1 : ℕ) : ℝ) * |δ| * (#(Finset.univ : Finset (ZMod 5)) : ℝ) := by
    positivity
  constructor <;> linarith

/-- Counterexample on `ZMod 5` showing that `ε ≤ 1` cannot be omitted in `almost_periodicity`:
for arbitrary `C : ℝ`, taking `B₁ = B₂ = Bohr({1}, 1)`, `Y = Z = D = {0}`, and
`ε = 48 * max 1 C + 2` forces `B'.radius ≥ 2`, hence
`B'.carrier = Finset.univ ⊈ {0} = B₂.carrier`. -/
theorem not_almost_periodicity_unbounded_eps (C : ℝ) :
    ∃ (B₁ B₂ : BohrSet 5) (ε : ℝ) (Y Z D : Finset (ZMod 5)),
      B₁.IsRegular ∧ B₂.IsRegular ∧ B₁.rank ≤ 1 ∧ B₂.rank ≤ 1 ∧ B₂.radius ≤ 2 ∧
      0 < ε ∧ Y ⊆ B₁.carrier ∧ Z ⊆ B₂.carrier ∧ Y.Nonempty ∧ Z.Nonempty ∧
      #Y ≤ #D ∧ #D ≤ 2 * #B₁.carrier ∧
      ¬ ∃ (B' : BohrSet 5) (d' : ℕ),
        B'.IsRegular ∧ B'.carrier ⊆ B₂.carrier ∧ 1 ≤ d' ∧ B'.rank ≤ 1 + d' ∧
        B₂.radius * ε * B₁.relDensity Y / (24 * ((1 : ℕ) : ℝ) ^ 3 * (d' : ℝ)) ≤ B'.radius ∧
        (d' : ℝ) ≤ C * ε ^ (-4 : ℤ) *
          (Real.log (2 * (B₁.relDensity Y)⁻¹)) ^ 3 * Real.log (2 * (B₂.relDensity Z)⁻¹) ∧
        |finAvg B'.carrier (fun b ↦ finAvg B₁.carrier (fun y ↦ finAvg B₂.carrier (fun z ↦
            (if z - y + b ∈ D then (1 : ℝ) else 0) *
            (if y ∈ Y then (1 : ℝ) else 0) *
            (if z ∈ Z then (1 : ℝ) else 0)))) -
          finAvg B₁.carrier (fun y ↦ finAvg B₂.carrier (fun z ↦
            (if z - y ∈ D then (1 : ℝ) else 0) *
            (if y ∈ Y then (1 : ℝ) else 0) *
            (if z ∈ Z then (1 : ℝ) else 0)))| ≤ ε * B₁.relDensity Y * B₂.relDensity Z := by
  let B₀ : BohrSet 5 := ⟨{1}, 1, zero_le_one⟩
  let C' : ℝ := max 1 C
  let ε : ℝ := 48 * C' + 2
  have hB₀_car : B₀.carrier = {0} := bohr_five_unit_carrier zero_le_one (by norm_num)
  have hC' : 1 ≤ C' := le_max_left _ _
  refine ⟨B₀, B₀, ε, {0}, {0}, {0}, bohr_five_unit_isRegular, bohr_five_unit_isRegular,
    by decide, by decide, by norm_num, by dsimp only [ε]; linarith,
    by rw [hB₀_car], by rw [hB₀_car], ⟨0, by simp⟩, ⟨0, by simp⟩,
    le_rfl, by rw [hB₀_car]; norm_num, ?_⟩
  rintro ⟨B', d', _, hsub, hd'1, _, hrad, hd'ub, _⟩
  have hβ1 : B₀.relDensity {0} = 1 := by simp [BohrSet.relDensity, hB₀_car]
  rw [hβ1, show B₀.radius = 1 from rfl] at hrad
  rw [hβ1, inv_one, mul_one] at hd'ub
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hd'_pos : (0 : ℝ) < d' := Nat.cast_pos.mpr hd'1
  have hd'_le : (d' : ℝ) ≤ C' * ε ^ (-4 : ℤ) := by
    have hlog4 : (Real.log 2) ^ 3 * Real.log 2 ≤ 1 := by
      have h4 := pow_le_one₀ hlog2_pos.le hlog2_lt.le (n := 4)
      linarith [show (Real.log 2) ^ 3 * Real.log 2 = (Real.log 2) ^ 4 by ring]
    have hC_le : C ≤ C' := le_max_right _ _
    calc
      (d' : ℝ) ≤ C * ε ^ (-4 : ℤ) * (Real.log 2) ^ 3 * Real.log 2 := hd'ub
      _ ≤ C' * ε ^ (-4 : ℤ) * ((Real.log 2) ^ 3 * Real.log 2) := by
          rw [mul_assoc (C * ε ^ (-4 : ℤ))]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_le (by positivity)) (by positivity)
      _ ≤ C' * ε ^ (-4 : ℤ) * 1 := mul_le_mul_of_nonneg_left hlog4 (by positivity)
      _ = C' * ε ^ (-4 : ℤ) := mul_one _
  have hrad2 : 2 ≤ B'.radius := by
    have h1 : ε / (24 * (d' : ℝ)) ≤ B'.radius := by simpa using hrad
    have h2 : 2 * (24 * (d' : ℝ)) ≤ ε := by
      have hpow : (d' : ℝ) ≤ C' / ε ^ 4 := by
        rwa [ap_exponent_eq, inv_pow, ← div_eq_mul_inv] at hd'_le
      have hmul := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 48)
      have hε4 : 48 * (C' / ε ^ 4) ≤ ε := by
        have hε_ge48 : 48 * C' ≤ ε := by dsimp only [ε]; linarith
        have hε_ge1 : (1 : ℝ) ≤ ε ^ 4 := one_le_pow₀ (by dsimp only [ε]; linarith)
        rw [mul_div_assoc', div_le_iff₀ (pow_pos hε_pos 4)]
        nlinarith
      linarith
    exact ((le_div_iff₀ (by positivity : 0 < 24 * (d' : ℝ))).mpr h2).trans h1
  have hB'_univ := carrier_eq_univ_of_two_le_radius hrad2
  have hcard := Finset.card_le_card hsub
  rw [hB'_univ, hB₀_car, Finset.card_univ, ZMod.card, Finset.card_singleton] at hcard
  omega

/-- Counterexample on `ZMod 5` showing that `B₂.radius ≤ 2` cannot be omitted in
`almost_periodicity`: for arbitrary `C : ℝ`, taking `B₁ = Bohr({1}, 1)`, `B₂ = Bohr({1}, ρ)` with
large `ρ ≥ 3`, `ε = 1 / 2`, and `Y = Z = D = {0}` forces `B'.radius ≥ 2`, hence
`B'.carrier = Finset.univ`, giving expectation error `(4 / 5) * β * γ > ε * β * γ`. -/
theorem not_almost_periodicity_unbounded_radius (C : ℝ) :
    ∃ (B₁ B₂ : BohrSet 5) (ε : ℝ) (Y Z D : Finset (ZMod 5)),
      B₁.IsRegular ∧ B₂.IsRegular ∧ B₁.rank ≤ 1 ∧ B₂.rank ≤ 1 ∧
      0 < ε ∧ ε ≤ 1 ∧ Y ⊆ B₁.carrier ∧ Z ⊆ B₂.carrier ∧ Y.Nonempty ∧ Z.Nonempty ∧
      #Y ≤ #D ∧ #D ≤ 2 * #B₁.carrier ∧
      ¬ ∃ (B' : BohrSet 5) (d' : ℕ),
        B'.IsRegular ∧ B'.carrier ⊆ B₂.carrier ∧ 1 ≤ d' ∧ B'.rank ≤ 1 + d' ∧
        B₂.radius * ε * B₁.relDensity Y / (24 * ((1 : ℕ) : ℝ) ^ 3 * (d' : ℝ)) ≤ B'.radius ∧
        (d' : ℝ) ≤ C * ε ^ (-4 : ℤ) *
          (Real.log (2 * (B₁.relDensity Y)⁻¹)) ^ 3 * Real.log (2 * (B₂.relDensity Z)⁻¹) ∧
        |finAvg B'.carrier (fun b ↦ finAvg B₁.carrier (fun y ↦ finAvg B₂.carrier (fun z ↦
            (if z - y + b ∈ D then (1 : ℝ) else 0) *
            (if y ∈ Y then (1 : ℝ) else 0) *
            (if z ∈ Z then (1 : ℝ) else 0)))) -
          finAvg B₁.carrier (fun y ↦ finAvg B₂.carrier (fun z ↦
            (if z - y ∈ D then (1 : ℝ) else 0) *
            (if y ∈ Y then (1 : ℝ) else 0) *
            (if z ∈ Z then (1 : ℝ) else 0)))| ≤ ε * B₁.relDensity Y * B₂.relDensity Z := by
  let B₁ : BohrSet 5 := ⟨{1}, 1, zero_le_one⟩
  let C' : ℝ := max 1 C
  let ρ : ℝ := max 3 (15360 * C' + 1)
  have hC' : 1 ≤ C' := le_max_left _ _
  have hρ3 : 3 ≤ ρ := le_max_left _ _
  let B₂ : BohrSet 5 := ⟨{1}, ρ, by linarith⟩
  have hB₁_car : B₁.carrier = {0} := bohr_five_unit_carrier zero_le_one (by norm_num)
  have hB₂_car : B₂.carrier = Finset.univ :=
    carrier_eq_univ_of_two_le_radius (by dsimp only [B₂]; linarith)
  refine ⟨B₁, B₂, 1 / 2, {0}, {0}, {0}, bohr_five_unit_isRegular, bohr_five_large_isRegular hρ3,
    by decide, by simp [B₂, BohrSet.rank_def], by norm_num, by norm_num,
    by rw [hB₁_car], by rw [hB₂_car]; simp, ⟨0, by simp⟩, ⟨0, by simp⟩,
    le_rfl, by rw [hB₁_car]; norm_num, ?_⟩
  rintro ⟨B', d', _, _, hd'1, _, hrad, hd'ub, herr⟩
  have hβ : B₁.relDensity {0} = 1 := by simp [BohrSet.relDensity, hB₁_car]
  have hγ : B₂.relDensity {0} = 1 / 5 := by
    simp [BohrSet.relDensity, hB₂_car]
  rw [hβ] at hrad
  rw [hβ, hγ] at hd'ub herr
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog10_lt : Real.log 10 ≤ 10 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
  have hd'_pos : (0 : ℝ) < d' := Nat.cast_pos.mpr hd'1
  have hd'_le : (d' : ℝ) ≤ 160 * C' := by
    have hpow : (1 / 2 : ℝ) ^ (-4 : ℤ) = 16 := by norm_num
    have h2 : (2 : ℝ) * (1 / 5)⁻¹ = 10 := by norm_num
    rw [hpow, inv_one, mul_one, h2] at hd'ub
    have hlog3 : (Real.log 2) ^ 3 ≤ 1 := pow_le_one₀ hlog2_pos.le hlog2_lt.le
    have hlog10_nn : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
    have hC_le : C ≤ C' := le_max_right _ _
    have hmul := mul_le_mul hlog3 hlog10_lt hlog10_nn zero_le_one
    have hd'_C' : (d' : ℝ) ≤ C' * 16 * ((Real.log 2) ^ 3 * Real.log 10) := by
      nlinarith [mul_nonneg (pow_nonneg hlog2_pos.le 3) hlog10_nn]
    nlinarith
  have hrad2 : 2 ≤ B'.radius := by
    have h1 : ρ / (48 * (d' : ℝ)) ≤ B'.radius := by
      rw [show B₂.radius = ρ from rfl] at hrad
      refine le_trans ?_ hrad
      apply le_of_eq; ring
    have h2 : 2 * (48 * (d' : ℝ)) ≤ ρ := by
      have hρ_ge : 15360 * C' + 1 ≤ ρ := le_max_right _ _
      nlinarith
    exact ((le_div_iff₀ (by positivity : 0 < 48 * (d' : ℝ))).mpr h2).trans h1
  have hB'_univ := carrier_eq_univ_of_two_le_radius hrad2
  have hinner0 : ∀ b : ZMod 5,
      finAvg B₁.carrier (fun y ↦ finAvg B₂.carrier (fun z ↦
        (if z - y + b ∈ ({0} : Finset (ZMod 5)) then (1 : ℝ) else 0) *
        (if y ∈ ({0} : Finset (ZMod 5)) then (1 : ℝ) else 0) *
        (if z ∈ ({0} : Finset (ZMod 5)) then (1 : ℝ) else 0))) =
      if b = 0 then (1 / 5 : ℝ) else 0 := fun b ↦ by
    rw [hB₁_car, hB₂_car, finAvg_def]
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, inv_one, one_mul,
      finAvg_def, Finset.card_univ, ZMod.card, sub_zero, Finset.mem_singleton,
      ↓reduceIte, mul_one]
    have hsum : ∑ z : ZMod 5,
        (if z + b = 0 then (1 : ℝ) else 0) * (if z = 0 then (1 : ℝ) else 0) =
        if b = 0 then (1 : ℝ) else 0 := by
      rw [Finset.sum_eq_single (0 : ZMod 5) (fun z _ hz ↦ by simp [hz]) (fun h ↦ by simp at h)]
      simp
    rw [hsum]; split_ifs <;> norm_num
  have hsh : finAvg B'.carrier (fun b ↦ finAvg B₁.carrier (fun y ↦ finAvg B₂.carrier (fun z ↦
      (if z - y + b ∈ ({0} : Finset (ZMod 5)) then (1 : ℝ) else 0) *
      (if y ∈ ({0} : Finset (ZMod 5)) then (1 : ℝ) else 0) *
      (if z ∈ ({0} : Finset (ZMod 5)) then (1 : ℝ) else 0)))) = 1 / 25 := by
    simp_rw [hinner0]
    rw [hB'_univ, finAvg_def, Finset.card_univ, ZMod.card]
    have hsum : ∑ b : ZMod 5, (if b = 0 then (1 / 5 : ℝ) else 0) = 1 / 5 := by
      rw [Finset.sum_eq_single (0 : ZMod 5) (fun b _ hb ↦ by simp [hb]) (fun h ↦ by simp at h)]
      simp
    rw [hsum]; norm_num
  have hunsh : finAvg B₁.carrier (fun y ↦ finAvg B₂.carrier (fun z ↦
      (if z - y ∈ ({0} : Finset (ZMod 5)) then (1 : ℝ) else 0) *
      (if y ∈ ({0} : Finset (ZMod 5)) then (1 : ℝ) else 0) *
      (if z ∈ ({0} : Finset (ZMod 5)) then (1 : ℝ) else 0))) = 1 / 5 := by
    simpa using hinner0 0
  rw [hsh, hunsh] at herr
  norm_num at herr

end Counterexamples

end Papers.arxiv_2404_07180
