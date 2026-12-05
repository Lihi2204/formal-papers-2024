module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André LeClair, "Thermodynamic formulation
   of vacuum energy density in flat spacetime and potential implications for the cosmological
   constant", arXiv:2404.02350 (v1), https://arxiv.org/abs/2404.02350. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02350.HeatKernel

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Exact All-`r` Schlömilch/Poisson Summation Identities in `D = 2` (Section IV.B)

This module proves the exact all-`r` Schlömilch/Poisson summation identities for `D = 2` Bessel
sums from Section IV.B of André LeClair, *Thermodynamic formulation of vacuum energy density in
flat spacetime and potential implications for the cosmological constant* (`arXiv:2404.02350v1`,
JHEP 2024):

- Poisson theta identity and `ε → 0^+` dominated convergence yielding the exact all-`r`
  Schlömilch identity `tsum_besselK_zero_schlomilch` for `∑_{n=1}^∞ K_0(n r)`.
- Exact alternating Schlömilch identity `tsum_alt_besselK_zero_schlomilch` for
  `∑_{n=1}^∞ (-1)^{n+1} K_0(n r)`.
- Exact fermionic-to-bosonic reflection relation `cBessel_two_neg_one_eq`.

## Main declarations

* `summable_inv_nat_add_sq`, `summable_exp_neg_mul_nat_add_one_sq`,
  `tsum_exp_neg_mul_int_sq_split`, `poisson_theta_identity`.
* `schlomilch_piece3_term_bound`, `tsum_sub_double_half`, `sqrt_add_two_mul_sq`.
* `tsum_besselK_zero_schlomilch`, `tsum_alt_besselK_zero_schlomilch`, `cBessel_two_neg_one_eq`.

## Source correspondence

* `CCDefined.tex`, Section IV.B (lines 811–858):
  background Poisson/Schlömilch sums underlying eqs. `dcr` and `cofr`.
-/

public section

namespace Papers.arxiv_2404_02350

open Asymptotics Filter MeasureTheory Set Real
open scoped Topology

/-- Summability of `1 / (l + a)^2` for `a ≥ 1 / 2`. -/
theorem summable_inv_nat_add_sq (a : ℝ) (ha : 1 / 2 ≤ a) :
    Summable fun l : ℕ ↦ (1 : ℝ) / (l + a : ℝ) ^ 2 := by
  have hb0 : Summable fun l : ℕ ↦ (1 : ℝ) / (l : ℝ) ^ 2 := by simp [one_div]
  have h1 : Summable fun l : ℕ ↦ (1 : ℝ) / (l + 1 : ℝ) ^ 2 :=
    ((summable_nat_add_iff 1).2 hb0).congr fun l ↦ by push_cast; ring
  refine (h1.mul_left 4).of_nonneg_of_le (fun _ ↦ by positivity) fun l ↦ ?_
  have hsq : ((l + 1 : ℝ) / 2) ^ 2 ≤ (l + a) ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]; linarith)
  exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hsq).trans_eq (by field_simp; ring)

private lemma nat_add_one_le_sqrt (l : ℕ) (a : ℝ) :
    (l + 1 : ℝ) ≤ √((l + 1 : ℝ) ^ 2 + a ^ 2) :=
  (Real.sqrt_sq (by linarith [l.cast_nonneg (α := ℝ)])).symm.trans_le
    (Real.sqrt_le_sqrt (by linarith [sq_nonneg a]))

/-- Summability of `exp(-π t (n + 1)^2)` for `t > 0`. -/
theorem summable_exp_neg_mul_nat_add_one_sq {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ ↦ Real.exp (-π * t * (n + 1 : ℝ) ^ 2) := by
  have hgeom : Summable fun n : ℕ ↦ (Real.exp (-π * t)) ^ (n + 1) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith [mul_pos Real.pi_pos ht]))).comp_injective
      Nat.succ_injective
  refine hgeom.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun n ↦ ?_
  rw [← Real.exp_nat_mul]
  have hsq : ((n + 1 : ℕ) : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by push_cast; nlinarith
  exact Real.exp_le_exp.mpr (by nlinarith [mul_pos Real.pi_pos ht])

private lemma aestronglyMeasurable_heatKernel_eps (a ε : ℝ) :
    AEStronglyMeasurable (fun t : ℝ ↦ t⁻¹ * Real.exp (-π * a ^ 2 / t - ε * π * t) *
        (2 * ∑' n : ℕ, Real.exp (-π * t * (n + 1 : ℝ) ^ 2)))
      (volume.restrict (Set.Ioi 0)) := by
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ) (fun N ↦ (by fun_prop :
    Measurable fun t : ℝ ↦ t⁻¹ * Real.exp (-π * a ^ 2 / t - ε * π * t) *
      (2 * ∑ n ∈ Finset.range N, Real.exp (-π * t * (n + 1 : ℝ) ^ 2))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact ((summable_exp_neg_mul_nat_add_one_sq ht).hasSum.tendsto_sum_nat.const_mul 2).const_mul _

/-- Splitting the symmetric Gaussian theta sum over `ℤ` into `1 + 2 ∑_{n=0}^∞ exp(-π t (n+1)^2)`. -/
theorem tsum_exp_neg_mul_int_sq_split {t : ℝ} (ht : 0 < t) :
    (∑' n : ℤ, Real.exp (-π * t * (n : ℝ) ^ 2)) =
      1 + 2 * ∑' n : ℕ, Real.exp (-π * t * (n + 1 : ℝ) ^ 2) := by
  have hnat : Summable fun n : ℕ ↦ Real.exp (-π * t * (n : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mp (by
      simpa [Nat.cast_add, Nat.cast_one] using summable_exp_neg_mul_nat_add_one_sq ht)
  have hint : Summable fun n : ℤ ↦ Real.exp (-π * t * (n : ℝ) ^ 2) :=
    Summable.of_nat_of_neg hnat (by simpa using hnat)
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (fun _ ↦ by simp) hint]
  have hpnat : (∑' n : ℕ+, Real.exp (-π * t * ((n : ℕ) : ℝ) ^ 2)) =
      ∑' n : ℕ, Real.exp (-π * t * (n + 1 : ℝ) ^ 2) := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ Real.exp (-π * t * (n : ℝ) ^ 2))]
    simp [Nat.cast_add, Nat.cast_one]
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero, Int.cast_natCast, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hpnat]

/-- Poisson theta identity for `2 ∑_{n=0}^∞ exp(-π t (n+1)^2)` with `t > 0`. -/
theorem poisson_theta_identity {t : ℝ} (ht : 0 < t) :
    2 * ∑' n : ℕ, Real.exp (-π * t * (n + 1 : ℝ) ^ 2) =
      t ^ (-1 / 2 : ℝ) - 1 +
        2 * t ^ (-1 / 2 : ℝ) * ∑' l : ℕ, Real.exp (-π * (l + 1 : ℝ) ^ 2 / t) := by
  have hp := Real.tsum_exp_neg_mul_int_sq ht
  rw [tsum_exp_neg_mul_int_sq_split ht,
    show ∑' n : ℤ, Real.exp (-π / t * (n : ℝ) ^ 2) =
        ∑' n : ℤ, Real.exp (-π * t⁻¹ * (n : ℝ) ^ 2) from tsum_congr fun _ ↦ by ring_nf,
    tsum_exp_neg_mul_int_sq_split (inv_pos.mpr ht)] at hp
  have hpow : (1 : ℝ) / t ^ (1 / 2 : ℝ) = t ^ (-1 / 2 : ℝ) := by
    rw [one_div, ← Real.rpow_neg ht.le]; ring_nf
  have hsum : (∑' l : ℕ, Real.exp (-π * t⁻¹ * (l + 1 : ℝ) ^ 2)) =
      ∑' l : ℕ, Real.exp (-π * (l + 1 : ℝ) ^ 2 / t) := tsum_congr fun _ ↦ by ring_nf
  rw [hpow, hsum] at hp; linarith

/-- Uniform `O((l + 1)^(-2))` bound on the difference terms in the Schlömilch series. -/
theorem schlomilch_piece3_term_bound {a x : ℝ} (hx : 0 ≤ x) (l : ℕ) :
    |Real.exp (-x * √((l + 1 : ℝ) ^ 2 + a ^ 2)) / √((l + 1 : ℝ) ^ 2 + a ^ 2) -
        Real.exp (-x * (l + 1 : ℝ)) / (l + 1 : ℝ)| ≤ a ^ 2 / (l + 1 : ℝ) ^ 2 := by
  let m : ℝ := l + 1
  let u : ℝ := √(m ^ 2 + a ^ 2)
  have hm : 1 ≤ m := by dsimp [m]; linarith [l.cast_nonneg (α := ℝ)]
  have hm_pos : 0 < m := by positivity
  have hu_ge : m ≤ u := nat_add_one_le_sqrt l a
  have hu_pos : 0 < u := hm_pos.trans_le hu_ge
  have hu_sub_m : u - m = a ^ 2 / (u + m) := by
    have hsq : u ^ 2 - m ^ 2 = a ^ 2 := by dsimp [u]; rw [Real.sq_sqrt (by positivity)]; ring
    field_simp [(by positivity : 0 < u + m).ne']; linarith
  have hdiff1 : |Real.exp (-x * u) * (1 / u - 1 / m)| ≤ a ^ 2 / (2 * m ^ 3) := by
    have hinv : 0 ≤ 1 / m - 1 / u := sub_nonneg.mpr (one_div_le_one_div_of_le hm_pos hu_ge)
    have hinv_le : 1 / m - 1 / u ≤ a ^ 2 / (2 * m ^ 3) := by
      rw [show 1 / m - 1 / u = (u - m) / (m * u) by field_simp [hm_pos.ne', hu_pos.ne'],
        hu_sub_m, div_div]
      refine div_le_div_of_nonneg_left (sq_nonneg a) (by positivity) ?_
      have h1 : m ^ 2 ≤ m * u := by nlinarith
      have h2 : 2 * m ≤ u + m := by linarith
      calc 2 * m ^ 3 = (2 * m) * m ^ 2 := by ring
        _ ≤ (u + m) * (m * u) := by gcongr
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm, abs_of_nonneg hinv]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith)) hinv_le hinv zero_le_one).trans_eq
      (one_mul _)
  have hdiff2 : |(Real.exp (-x * u) - Real.exp (-x * m)) / m| ≤ a ^ 2 / (2 * m ^ 3) := by
    have hxm : x * Real.exp (-x * m) ≤ 1 / m := by
      have hexp : x * m ≤ Real.exp (x * m) := by linarith [Real.add_one_le_exp (x * m)]
      rw [show -x * m = -(x * m) by ring, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
      calc x = (1 / m) * (x * m) := by field_simp [hm_pos.ne']
        _ ≤ 1 / m * Real.exp (x * m) := mul_le_mul_of_nonneg_left hexp (by positivity)
    have hexp_diff : 0 ≤ Real.exp (-x * m) - Real.exp (-x * u) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
    have hexp_le : Real.exp (-x * m) - Real.exp (-x * u) ≤ x * Real.exp (-x * m) * (u - m) := by
      rw [show Real.exp (-x * m) - Real.exp (-x * u) =
          Real.exp (-x * m) * (1 - Real.exp (-x * (u - m))) by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring]
      have h1 : 1 - Real.exp (-x * (u - m)) ≤ x * (u - m) := by
        linarith [Real.add_one_le_exp (-x * (u - m))]
      exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq (by ring)
    have hum : u - m ≤ a ^ 2 / (2 * m) := by
      rw [hu_sub_m]; exact div_le_div_of_nonneg_left (sq_nonneg a) (by positivity) (by linarith)
    rw [abs_div, abs_of_pos hm_pos, abs_sub_comm, abs_of_nonneg hexp_diff]
    calc (Real.exp (-x * m) - Real.exp (-x * u)) / m
        ≤ (x * Real.exp (-x * m) * (u - m)) / m := div_le_div_of_nonneg_right hexp_le hm_pos.le
      _ ≤ ((1 / m) * (a ^ 2 / (2 * m))) / m := by gcongr
      _ = a ^ 2 / (2 * m ^ 3) := by ring_nf
  rw [show √((l + 1 : ℝ) ^ 2 + a ^ 2) = u by rfl, show (l + 1 : ℝ) = m by rfl,
    show Real.exp (-x * u) / u - Real.exp (-x * m) / m =
      Real.exp (-x * u) * (1 / u - 1 / m) + (Real.exp (-x * u) - Real.exp (-x * m)) / m by
      field_simp [hu_pos.ne', hm_pos.ne']; ring]
  calc |Real.exp (-x * u) * (1 / u - 1 / m) + (Real.exp (-x * u) - Real.exp (-x * m)) / m|
      ≤ |Real.exp (-x * u) * (1 / u - 1 / m)| + |(Real.exp (-x * u) - Real.exp (-x * m)) / m| :=
        abs_add_le _ _
    _ ≤ a ^ 2 / (2 * m ^ 3) + a ^ 2 / (2 * m ^ 3) := add_le_add hdiff1 hdiff2
    _ ≤ a ^ 2 / m ^ 2 := by
        rw [show a ^ 2 / (2 * m ^ 3) + a ^ 2 / (2 * m ^ 3) = a ^ 2 / m ^ 3 by ring_nf]
        exact div_le_div_of_nonneg_left (sq_nonneg a) (by positivity) (by nlinarith)

private lemma integral_rpow_neg_three_halves_exp_neg_div_sub_mul {B ε : ℝ}
    (hB : 0 < B) (hε : 0 < ε) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ ((-1 / 2 : ℝ) - 1) * Real.exp (-π * B ^ 2 / t - ε * π * t) =
      (1 / B) * Real.exp (-2 * π * √ε * B) := by
  have hint := integral_rpow_mul_exp_neg_div_sub_mul (-1 / 2)
    (A := π * B ^ 2) (B := ε * π) (by positivity) (by positivity)
  have hcongr : (∫ t in Set.Ioi (0 : ℝ),
        t ^ ((-1 / 2 : ℝ) - 1) * Real.exp (-π * B ^ 2 / t - ε * π * t)) =
      ∫ t in Set.Ioi (0 : ℝ),
        t ^ ((-1 / 2 : ℝ) - 1) * Real.exp (-(π * B ^ 2) / t - ε * π * t) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring_nf
  have hsqrt_ab : 2 * √(π * B ^ 2 * (ε * π)) = 2 * π * √ε * B := by
    rw [show π * B ^ 2 * (ε * π) = (π * √ε * B) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt hε.le]; ring, Real.sqrt_sq (by positivity)]; ring
  have hpow_ab : (π * B ^ 2 / (ε * π)) ^ ((-1 / 2 : ℝ) / 2) = ε ^ (1 / 4 : ℝ) / √B := by
    rw [show π * B ^ 2 / (ε * π) = B ^ 2 / ε by field_simp [Real.pi_ne_zero],
      show (-1 / 2 : ℝ) / 2 = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg (by positivity),
      ← Real.inv_rpow (by positivity), inv_div, Real.div_rpow hε.le (sq_nonneg B),
      ← Real.rpow_natCast B 2, ← Real.rpow_mul hB.le,
      show ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hKn : Real.besselK (-1 / 2) (2 * π * √ε * B) =
      √(π / (2 * (2 * π * √ε * B))) * Real.exp (-(2 * π * √ε * B)) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.besselK_neg_left]
    exact Real.besselK_one_half (by positivity)
  have hsqrt_K : √(π / (2 * (2 * π * √ε * B))) = 1 / (2 * ε ^ (1 / 4 : ℝ) * √B) := by
    rw [show π / (2 * (2 * π * √ε * B)) = (1 / (2 * ε ^ (1 / 4 : ℝ) * √B)) ^ 2 by
      rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt hB.le,
        ← Real.rpow_natCast (ε ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hε.le,
        show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      field_simp [Real.pi_ne_zero], Real.sqrt_sq (by positivity)]
  rw [hcongr, hint, hsqrt_ab, hpow_ab, hKn, hsqrt_K]
  have he4 : ε ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  calc 2 * (ε ^ (1 / 4 : ℝ) / √B) *
        (1 / (2 * ε ^ (1 / 4 : ℝ) * √B) * Real.exp (-(2 * π * √ε * B)))
      = (1 / (√B * √B)) * Real.exp (-2 * π * √ε * B) := by field_simp [he4, hB.ne']
    _ = (1 / B) * Real.exp (-2 * π * √ε * B) := by rw [Real.mul_self_sqrt hB.le]

private lemma heatKernel_zero_sum_eval {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t⁻¹ * Real.exp (-r ^ 2 / (4 * π * t)) *
        (2 * ∑' n : ℕ, Real.exp (-π * t * (n + 1 : ℝ) ^ 2))) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), t⁻¹ * Real.exp (-r ^ 2 / (4 * π * t)) *
          (2 * ∑' n : ℕ, Real.exp (-π * t * (n + 1 : ℝ) ^ 2)) =
        4 * ∑' n : ℕ, Real.besselK 0 ((n + 1 : ℝ) * r) := by
  let F : ℕ → ℝ → ℝ := fun n t ↦
    2 * (t ^ ((0 : ℝ) - 1) * Real.exp (-π * t * (n + 1 : ℝ) ^ 2 - r ^ 2 / (4 * π * t)))
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioi 0)) := fun n ↦ by
    have h0 : IntegrableOn (fun t : ℝ ↦ 2 * (t ^ ((0 : ℝ) - 1) *
        Real.exp (-(r ^ 2 / (4 * π)) / t - π * (n + 1 : ℝ) ^ 2 * t))) (Set.Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_div_sub_mul 0 (A := r ^ 2 / (4 * π))
        (B := π * (n + 1 : ℝ) ^ 2) (by positivity) (by positivity)).const_mul 2
    exact h0.congr_fun (fun _ _ ↦ by dsimp only [F]; congr 2; ring_nf) measurableSet_Ioi
  have hF_eval : ∀ n : ℕ,
      ∫ t in Set.Ioi (0 : ℝ), F n t = 4 * Real.besselK 0 ((n + 1 : ℝ) * r) := fun n ↦ by
    have hb := besselK_div_rpow_eq_heatKernel (ν := 0) (n := n + 1) (by omega) hr
    simp only [Real.rpow_zero, div_one, zero_sub] at hb; push_cast at hb
    rw [show ∫ t in Set.Ioi (0 : ℝ), F n t = 2 * ∫ t in Set.Ioi (0 : ℝ),
        t ^ (-1 : ℝ) * Real.exp (-π * t * (n + 1 : ℝ) ^ 2 - r ^ 2 / (4 * π * t)) by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [F]]
    linarith
  have hF_sum : Summable fun n : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ := by
    refine ((summable_cBessel_term_of_order 0 0 (s := (1 : ℝ)) (by norm_num) hr).mul_left 4).congr
      fun n ↦ ?_
    rw [integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun _ (ht : 0 < _) ↦
        Real.norm_of_nonneg (by dsimp only [F]; positivity)), hF_eval n]; simp
  have htsum_eq : ∀ t ∈ Set.Ioi (0 : ℝ), t⁻¹ * Real.exp (-r ^ 2 / (4 * π * t)) *
      (2 * ∑' n : ℕ, Real.exp (-π * t * (n + 1 : ℝ) ^ 2)) = ∑' n : ℕ, F n t := fun t _ ↦ by
    rw [← mul_assoc, ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    dsimp only [F]
    rw [zero_sub, Real.rpow_neg_one, show -π * t * (n + 1 : ℝ) ^ 2 - r ^ 2 / (4 * π * t) =
      -r ^ 2 / (4 * π * t) + (-π * t * (n + 1 : ℝ) ^ 2) by ring, Real.exp_add]; ring
  have hmeas_sum : AEStronglyMeasurable (fun t : ℝ ↦ t⁻¹ * Real.exp (-r ^ 2 / (4 * π * t)) *
      (2 * ∑' n : ℕ, Real.exp (-π * t * (n + 1 : ℝ) ^ 2))) (volume.restrict (Set.Ioi 0)) :=
    (aestronglyMeasurable_heatKernel_eps (r / (2 * π)) 0).congr (Eventually.of_forall fun t ↦ by
      simp only [zero_mul, sub_zero]
      rw [show -π * (r / (2 * π)) ^ 2 / t = -r ^ 2 / (4 * π * t) by
        field_simp [Real.pi_ne_zero]; ring])
  have hfinite : HasFiniteIntegral (fun t : ℝ ↦ t⁻¹ * Real.exp (-r ^ 2 / (4 * π * t)) *
      (2 * ∑' n : ℕ, Real.exp (-π * t * (n + 1 : ℝ) ^ 2))) (volume.restrict (Set.Ioi 0)) := by
    rw [hasFiniteIntegral_iff_norm]
    have hlint_eq : (∫⁻ t, ENNReal.ofReal ‖t⁻¹ * Real.exp (-r ^ 2 / (4 * π * t)) *
          (2 * ∑' n : ℕ, Real.exp (-π * t * (n + 1 : ℝ) ^ 2))‖ ∂(volume.restrict (Set.Ioi 0))) =
        ∫⁻ t, ∑' n : ℕ, ‖F n t‖ₑ ∂(volume.restrict (Set.Ioi 0)) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [htsum_eq t ht, Real.norm_of_nonneg (tsum_nonneg fun n ↦ by dsimp [F]; positivity),
        ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by dsimp [F]; positivity)
          ((summable_exp_neg_mul_nat_add_one_sq ht).mul_left
            (2 * (t⁻¹ * Real.exp (-r ^ 2 / (4 * π * t)))) |>.congr fun n ↦ by
            dsimp only [F]
            rw [zero_sub, Real.rpow_neg_one, show -π * t * (n + 1 : ℝ) ^ 2 - r ^ 2 / (4 * π * t) =
              -r ^ 2 / (4 * π * t) + (-π * t * (n + 1 : ℝ) ^ 2) by ring, Real.exp_add]; ring)]
      exact tsum_congr fun n ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by dsimp [F]; positivity)]
    rw [hlint_eq, lintegral_tsum fun n ↦ (hF_int n).aestronglyMeasurable.eNorm]
    simp_rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hF_int _),
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_sum]
    exact ENNReal.ofReal_lt_top
  refine ⟨⟨hmeas_sum, hfinite⟩, ?_⟩
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  calc ∫ t in Set.Ioi (0 : ℝ), t⁻¹ * Real.exp (-r ^ 2 / (4 * π * t)) *
        (2 * ∑' n : ℕ, Real.exp (-π * t * (n + 1 : ℝ) ^ 2))
      = ∫ t in Set.Ioi (0 : ℝ), ∑' n : ℕ, F n t :=
        setIntegral_congr_fun measurableSet_Ioi htsum_eq
    _ = ∑' n : ℕ, ∫ t in Set.Ioi (0 : ℝ), F n t := hswap.symm
    _ = 4 * ∑' n : ℕ, Real.besselK 0 ((n + 1 : ℝ) * r) := by
        rw [← tsum_mul_left]; exact tsum_congr hF_eval

private lemma schlomilch_eps_eval {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    (∫ t in Set.Ioi (0 : ℝ), t⁻¹ * Real.exp (-π * (r / (2 * π)) ^ 2 / t - ε * π * t) *
        (2 * ∑' n : ℕ, Real.exp (-π * t * (n + 1 : ℝ) ^ 2))) =
      (2 * π / r) * Real.exp (-r * √ε) - 2 * Real.besselK 0 (r * √ε) +
        2 * ∑' l : ℕ, Real.exp (-2 * π * √ε * √((l + 1 : ℝ) ^ 2 + (r / (2 * π)) ^ 2)) /
          √((l + 1 : ℝ) ^ 2 + (r / (2 * π)) ^ 2) := by
  let a : ℝ := r / (2 * π)
  have ha : 0 < a := by positivity
  let g : ℝ → ℝ := fun t ↦ t⁻¹ * Real.exp (-π * a ^ 2 / t - ε * π * t) *
    (2 * ∑' n : ℕ, Real.exp (-π * t * (n + 1 : ℝ) ^ 2))
  let p1 : ℝ → ℝ := fun t ↦ t ^ ((-1 / 2 : ℝ) - 1) * Real.exp (-π * a ^ 2 / t - ε * π * t)
  let p2 : ℝ → ℝ := fun t ↦ t ^ ((0 : ℝ) - 1) * Real.exp (-π * a ^ 2 / t - ε * π * t)
  let p3 : ℕ → ℝ → ℝ := fun l t ↦
    2 * (t ^ ((-1 / 2 : ℝ) - 1) * Real.exp (-π * ((l + 1 : ℝ) ^ 2 + a ^ 2) / t - ε * π * t))
  have hp1_int : Integrable p1 (volume.restrict (Set.Ioi 0)) :=
    (integrableOn_rpow_mul_exp_neg_div_sub_mul (-1 / 2) (A := π * a ^ 2) (B := ε * π)
      (by positivity) (by positivity)).congr_fun
      (fun _ _ ↦ by dsimp [p1]; ring_nf) measurableSet_Ioi
  have hp2_int : Integrable p2 (volume.restrict (Set.Ioi 0)) :=
    (integrableOn_rpow_mul_exp_neg_div_sub_mul 0 (A := π * a ^ 2) (B := ε * π)
      (by positivity) (by positivity)).congr_fun
      (fun _ _ ↦ by dsimp [p2]; ring_nf) measurableSet_Ioi
  have hp3_int : ∀ l : ℕ, Integrable (p3 l) (volume.restrict (Set.Ioi 0)) := fun l ↦ by
    have h0 : IntegrableOn (fun t : ℝ ↦ 2 * (t ^ ((-1 / 2 : ℝ) - 1) *
        Real.exp (-(π * ((l + 1 : ℝ) ^ 2 + a ^ 2)) / t - ε * π * t))) (Set.Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_div_sub_mul (-1 / 2)
        (A := π * ((l + 1 : ℝ) ^ 2 + a ^ 2)) (B := ε * π)
        (by positivity) (by positivity)).const_mul 2
    exact h0.congr_fun (fun _ _ ↦ by dsimp [p3]; ring_nf) measurableSet_Ioi
  have h2pa : 2 * π * a * √ε = r * √ε := by dsimp [a]; field_simp [Real.pi_ne_zero]
  have hp1_eval : ∫ t in Set.Ioi (0 : ℝ), p1 t = (2 * π / r) * Real.exp (-r * √ε) := by
    have hi := integral_rpow_neg_three_halves_exp_neg_div_sub_mul ha hε
    rw [show (1 : ℝ) / a = 2 * π / r by dsimp [a]; rw [one_div, inv_div],
      show -2 * π * √ε * a = -(2 * π * a * √ε) by ring, h2pa,
      show -(r * √ε) = -r * √ε by ring] at hi
    exact hi
  have hp2_eval : ∫ t in Set.Ioi (0 : ℝ), p2 t = 2 * Real.besselK 0 (r * √ε) := by
    have hi := integral_rpow_mul_exp_neg_div_sub_mul 0 (A := π * a ^ 2) (B := ε * π)
      (by positivity) (by positivity)
    have hcongr : (∫ t in Set.Ioi (0 : ℝ), p2 t) = ∫ t in Set.Ioi (0 : ℝ),
        t ^ ((0 : ℝ) - 1) * Real.exp (-(π * a ^ 2) / t - ε * π * t) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp [p2]; ring_nf
    have hsqrt_ab : 2 * √(π * a ^ 2 * (ε * π)) = r * √ε := by
      rw [show π * a ^ 2 * (ε * π) = (π * a * √ε) ^ 2 by
        rw [mul_pow, mul_pow, Real.sq_sqrt hε.le]; ring, Real.sqrt_sq (by positivity)]
      linarith [h2pa]
    rw [hcongr, hi, hsqrt_ab, zero_div, Real.rpow_zero, mul_one]
  have hp3_eval : ∀ l : ℕ, ∫ t in Set.Ioi (0 : ℝ), p3 l t =
      2 * Real.exp (-2 * π * √ε * √((l + 1 : ℝ) ^ 2 + a ^ 2)) /
        √((l + 1 : ℝ) ^ 2 + a ^ 2) := fun l ↦ by
    let B : ℝ := √((l + 1 : ℝ) ^ 2 + a ^ 2)
    have hi := integral_rpow_neg_three_halves_exp_neg_div_sub_mul (B := B) (by positivity) hε
    rw [show ∫ t in Set.Ioi (0 : ℝ), p3 l t = 2 * ∫ t in Set.Ioi (0 : ℝ),
        t ^ ((-1 / 2 : ℝ) - 1) * Real.exp (-π * B ^ 2 / t - ε * π * t) by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
        dsimp [p3, B]; rw [Real.sq_sqrt (by positivity)], hi]
    ring
  have hp3_sum : Summable fun l : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖p3 l t‖ := by
    have hexp_lt : Real.exp (-(2 * π * √ε)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
    have hgeom : Summable fun l : ℕ ↦ 2 * (Real.exp (-(2 * π * √ε))) ^ (l + 1) :=
      ((summable_geometric_of_lt_one (Real.exp_pos _).le hexp_lt).comp_injective
        Nat.succ_injective).mul_left 2
    refine hgeom.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun l ↦ ?_
    rw [integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun _ (ht : 0 < _) ↦
        Real.norm_of_nonneg (by dsimp [p3]; positivity)), hp3_eval l]
    have hl_le : (l + 1 : ℝ) ≤ √((l + 1 : ℝ) ^ 2 + a ^ 2) := nat_add_one_le_sqrt l a
    have hden : 1 ≤ √((l + 1 : ℝ) ^ 2 + a ^ 2) :=
      le_trans (by linarith [l.cast_nonneg (α := ℝ)]) hl_le
    have hexp_le : Real.exp (-2 * π * √ε * √((l + 1 : ℝ) ^ 2 + a ^ 2)) ≤
        (Real.exp (-(2 * π * √ε))) ^ (l + 1) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have h1 : (l + 1 : ℝ) * (2 * π * √ε) ≤ 2 * π * √ε * √((l + 1 : ℝ) ^ 2 + a ^ 2) := by
        calc (l + 1 : ℝ) * (2 * π * √ε) = 2 * π * √ε * (l + 1 : ℝ) := by ring
          _ ≤ 2 * π * √ε * √((l + 1 : ℝ) ^ 2 + a ^ 2) := by gcongr
      rw [show ((l + 1 : ℕ) : ℝ) = l + 1 by push_cast; rfl]; linarith
    calc 2 * Real.exp (-2 * π * √ε * √((l + 1 : ℝ) ^ 2 + a ^ 2)) / √((l + 1 : ℝ) ^ 2 + a ^ 2)
        ≤ 2 * Real.exp (-2 * π * √ε * √((l + 1 : ℝ) ^ 2 + a ^ 2)) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hden
      _ ≤ 2 * (Real.exp (-(2 * π * √ε))) ^ (l + 1) := by rw [div_one]; gcongr
  have hsplit_t : ∀ t ∈ Set.Ioi (0 : ℝ), g t = (p1 t - p2 t) + ∑' l : ℕ, p3 l t := fun t ht ↦ by
    have hpow : t⁻¹ * t ^ (-1 / 2 : ℝ) = t ^ ((-1 / 2 : ℝ) - 1) := by
      rw [Real.rpow_sub ht, Real.rpow_one, div_eq_mul_inv]; ring
    have hp3_pull : (∑' l : ℕ, p3 l t) = t⁻¹ * Real.exp (-π * a ^ 2 / t - ε * π * t) *
        (2 * t ^ (-1 / 2 : ℝ) * ∑' l : ℕ, Real.exp (-π * (l + 1 : ℝ) ^ 2 / t)) := by
      rw [← mul_assoc, ← mul_assoc, ← tsum_mul_left]; refine tsum_congr fun l ↦ ?_; dsimp only [p3]
      rw [show Real.exp (-π * ((l + 1 : ℝ) ^ 2 + a ^ 2) / t - ε * π * t) =
        Real.exp (-π * a ^ 2 / t - ε * π * t) * Real.exp (-π * (l + 1 : ℝ) ^ 2 / t) by
        rw [← Real.exp_add]; congr 1; ring, ← hpow]; ring
    dsimp only [g, p1, p2]
    rw [poisson_theta_identity ht, hp3_pull, ← hpow, zero_sub, Real.rpow_neg_one]; ring
  obtain ⟨hg0_int', _⟩ := heatKernel_zero_sum_eval hr
  have hg_int : Integrable g (volume.restrict (Set.Ioi 0)) := by
    refine hg0_int'.mono' (aestronglyMeasurable_heatKernel_eps a ε) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hnn : 0 ≤ g t := mul_nonneg (by positivity)
      (mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ (Real.exp_pos _).le))
    have hexp : Real.exp (-π * a ^ 2 / t - ε * π * t) ≤ Real.exp (-r ^ 2 / (4 * π * t)) :=
      Real.exp_le_exp.mpr (by
        rw [show -π * a ^ 2 / t = -r ^ 2 / (4 * π * t) by
          dsimp [a]; field_simp [Real.pi_ne_zero]; ring]
        nlinarith [mul_pos Real.pi_pos ht, hε])
    rw [Real.norm_of_nonneg hnn]; dsimp only [g]; gcongr
  have hp12 : Integrable (fun t ↦ p1 t - p2 t) (volume.restrict (Set.Ioi 0)) := hp1_int.sub hp2_int
  have hp3_tsum_int : Integrable (fun t ↦ ∑' l : ℕ, p3 l t) (volume.restrict (Set.Ioi 0)) := by
    refine (hg_int.sub hp12).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [Pi.sub_apply]; linarith [hsplit_t t ht]
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hp3_int hp3_sum
  calc ∫ t in Set.Ioi (0 : ℝ), g t
      = ∫ t in Set.Ioi (0 : ℝ), ((p1 t - p2 t) + ∑' l : ℕ, p3 l t) :=
        setIntegral_congr_fun measurableSet_Ioi hsplit_t
    _ = (∫ t in Set.Ioi (0 : ℝ), p1 t) - (∫ t in Set.Ioi (0 : ℝ), p2 t) +
          ∑' l : ℕ, ∫ t in Set.Ioi (0 : ℝ), p3 l t := by
        rw [integral_add hp12 hp3_tsum_int, integral_sub hp1_int hp2_int, ← hswap]
    _ = _ := by
        rw [hp1_eval, hp2_eval, ← tsum_mul_left]
        congr 1; exact tsum_congr fun l ↦ by rw [hp3_eval l]; ring

private lemma schlomilch_rhs_tendsto {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ ↦ (2 * π / r) * Real.exp (-(r / (2 * π)) * x) -
        2 * Real.besselK 0 ((r / (2 * π)) * x) +
        2 * ∑' l : ℕ, Real.exp (-x * √((l + 1 : ℝ) ^ 2 + (r / (2 * π)) ^ 2)) /
          √((l + 1 : ℝ) ^ 2 + (r / (2 * π)) ^ 2))
      (𝓝[>] 0) (𝓝 (2 * π / r + 2 * (Real.eulerMascheroniConstant + Real.log (r / (4 * π))) +
        2 * ∑' l : ℕ, (1 / √((l + 1 : ℝ) ^ 2 + (r / (2 * π)) ^ 2) - 1 / (l + 1 : ℝ)))) := by
  let a : ℝ := r / (2 * π)
  have ha : 0 < a := by positivity
  let F : ℝ → ℝ := fun x ↦ (2 * π / r) * Real.exp (-a * x) - 2 * Real.besselK 0 (a * x) +
    2 * ∑' l : ℕ, Real.exp (-x * √((l + 1 : ℝ) ^ 2 + a ^ 2)) / √((l + 1 : ℝ) ^ 2 + a ^ 2)
  have hF_split : ∀ {x : ℝ}, 0 < x → F x = (2 * π / r) * Real.exp (-a * x) -
      2 * (Real.besselK 0 (a * x) + Real.log (a * x) - Real.log 2 +
        Real.eulerMascheroniConstant) +
      2 * (Real.eulerMascheroniConstant + Real.log (r / (4 * π)) -
        Real.log ((1 - Real.exp (-x)) / x)) +
      2 * ∑' l : ℕ, (Real.exp (-x * √((l + 1 : ℝ) ^ 2 + a ^ 2)) / √((l + 1 : ℝ) ^ 2 + a ^ 2) -
          Real.exp (-x * (l + 1 : ℝ)) / (l + 1 : ℝ)) := by
    intro x hx
    have hs1 : Summable fun l : ℕ ↦
        Real.exp (-x * √((l + 1 : ℝ) ^ 2 + a ^ 2)) / √((l + 1 : ℝ) ^ 2 + a ^ 2) := by
      have hgeom : Summable fun l : ℕ ↦ (Real.exp (-x)) ^ (l + 1) :=
        (summable_geometric_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))).comp_injective Nat.succ_injective
      refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun l ↦ ?_
      have hl_le : (l + 1 : ℝ) ≤ √((l + 1 : ℝ) ^ 2 + a ^ 2) := nat_add_one_le_sqrt l a
      have hden : 1 ≤ √((l + 1 : ℝ) ^ 2 + a ^ 2) :=
        le_trans (by linarith [l.cast_nonneg (α := ℝ)]) hl_le
      calc Real.exp (-x * √((l + 1 : ℝ) ^ 2 + a ^ 2)) / √((l + 1 : ℝ) ^ 2 + a ^ 2)
          ≤ Real.exp (-x * (l + 1 : ℝ)) / 1 :=
            div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by nlinarith [hl_le]))
              zero_lt_one hden
        _ = (Real.exp (-x)) ^ (l + 1) := by
            rw [div_one, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hs2 : HasSum (fun l : ℕ ↦ Real.exp (-x * (l + 1 : ℝ)) / (l + 1 : ℝ))
        (-Real.log (1 - Real.exp (-x))) := by
      have habs : |Real.exp (-x)| < 1 := by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith
      exact (Real.hasSum_pow_div_log_of_abs_lt_one habs).congr_fun fun l ↦ by
        rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
    have htsum_split : (∑' l : ℕ, Real.exp (-x * √((l + 1 : ℝ) ^ 2 + a ^ 2)) /
          √((l + 1 : ℝ) ^ 2 + a ^ 2)) = -Real.log (1 - Real.exp (-x)) +
        ∑' l : ℕ, (Real.exp (-x * √((l + 1 : ℝ) ^ 2 + a ^ 2)) / √((l + 1 : ℝ) ^ 2 + a ^ 2) -
          Real.exp (-x * (l + 1 : ℝ)) / (l + 1 : ℝ)) := by
      rw [← hs2.tsum_eq, Summable.tsum_sub hs1 hs2.summable]; ring
    have h1me_pos : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hlog_eq :
        Real.log (1 - Real.exp (-x)) = Real.log ((1 - Real.exp (-x)) / x) + Real.log x := by
      rw [Real.log_div h1me_pos.ne' hx.ne']; ring
    have h4 : Real.log (4 * π) = 2 * Real.log 2 + Real.log π := by
      rw [show (4 * π : ℝ) = 2 ^ 2 * π by ring, Real.log_mul (by positivity) Real.pi_ne_zero,
        Real.log_pow]; push_cast; ring
    have hlog_ax : Real.log (a * x) - Real.log 2 - Real.log x = Real.log (r / (4 * π)) := by
      rw [Real.log_mul ha.ne' hx.ne', show a = r / (2 * π) by rfl,
        Real.log_div hr.ne' (by positivity : 2 * π ≠ 0),
        Real.log_div hr.ne' (by positivity : 4 * π ≠ 0),
        Real.log_mul two_ne_zero Real.pi_ne_zero, h4]; ring
    dsimp only [F]; rw [htsum_split, hlog_eq]; linear_combination 2 * hlog_ax
  have h1 : Tendsto (fun x : ℝ ↦ (2 * π / r) * Real.exp (-a * x)) (𝓝[>] 0) (𝓝 (2 * π / r)) := by
    simpa using ((by fun_prop : Continuous fun x : ℝ ↦
      (2 * π / r) * Real.exp (-a * x)).tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x : ℝ ↦ 2 * (Real.besselK 0 (a * x) + Real.log (a * x) - Real.log 2 +
      Real.eulerMascheroniConstant)) (𝓝[>] 0) (𝓝 0) := by
    have hax : Tendsto (fun x : ℝ ↦ a * x) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using ((continuous_const_mul a).tendsto 0).mono_left nhdsWithin_le_nhds,
        eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ mul_pos ha hx⟩
    have h0 : Tendsto (fun y : ℝ ↦ Real.besselK 0 y -
        (-(Real.log y - Real.log 2 + Real.eulerMascheroniConstant))) (𝓝[>] 0) (𝓝 0) := by
      obtain ⟨C, hC⟩ := besselK_zero_small_isBigO.bound
      refine squeeze_zero_norm' ?_
        (by simpa using ((continuous_const_mul C).tendsto 0).mono_left nhdsWithin_le_nhds)
      filter_upwards [hC, self_mem_nhdsWithin] with y hy (hy0 : 0 < y)
      simpa [Real.norm_of_nonneg hy0.le] using hy
    have h0c : Tendsto (fun x : ℝ ↦ Real.besselK 0 (a * x) + Real.log (a * x) - Real.log 2 +
        Real.eulerMascheroniConstant) (𝓝[>] 0) (𝓝 0) :=
      (h0.comp hax).congr fun x ↦ by dsimp only [Function.comp_apply]; ring
    simpa using h0c.const_mul 2
  have h3 : Tendsto (fun x : ℝ ↦ 2 * (Real.eulerMascheroniConstant + Real.log (r / (4 * π)) -
      Real.log ((1 - Real.exp (-x)) / x))) (𝓝[>] 0)
      (𝓝 (2 * (Real.eulerMascheroniConstant + Real.log (r / (4 * π))))) := by
    have hsl : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x)) / x) (𝓝[>] 0) (𝓝 1) := by
      have hd : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).neg.exp.const_sub 1
      exact hd.tendsto_slope_zero_right.congr fun _ ↦ by simp; ring
    have hlog_sl : Tendsto (fun x : ℝ ↦ Real.log ((1 - Real.exp (-x)) / x)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.log_one, Function.comp_def] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hsl
    simpa using ((tendsto_const_nhds (x := Real.eulerMascheroniConstant +
      Real.log (r / (4 * π)))).sub hlog_sl).const_mul 2
  have h4 : Tendsto (fun x : ℝ ↦ 2 * ∑' l : ℕ,
      (Real.exp (-x * √((l + 1 : ℝ) ^ 2 + a ^ 2)) / √((l + 1 : ℝ) ^ 2 + a ^ 2) -
        Real.exp (-x * (l + 1 : ℝ)) / (l + 1 : ℝ))) (𝓝[>] 0)
      (𝓝 (2 * ∑' l : ℕ, (1 / √((l + 1 : ℝ) ^ 2 + a ^ 2) - 1 / (l + 1 : ℝ)))) := by
    have hbound_sum : Summable fun l : ℕ ↦ a ^ 2 / (l + 1 : ℝ) ^ 2 :=
      ((summable_inv_nat_add_sq 1 (by norm_num)).mul_left (a ^ 2)).congr fun _ ↦ by ring
    have hpt : ∀ l : ℕ, Tendsto (fun x : ℝ ↦ Real.exp (-x * √((l + 1 : ℝ) ^ 2 + a ^ 2)) /
        √((l + 1 : ℝ) ^ 2 + a ^ 2) - Real.exp (-x * (l + 1 : ℝ)) / (l + 1 : ℝ)) (𝓝[>] 0)
        (𝓝 (1 / √((l + 1 : ℝ) ^ 2 + a ^ 2) - 1 / (l + 1 : ℝ))) := fun l ↦ by
      simpa [one_div] using ((by fun_prop : Continuous fun x : ℝ ↦
        Real.exp (-x * √((l + 1 : ℝ) ^ 2 + a ^ 2)) / √((l + 1 : ℝ) ^ 2 + a ^ 2) -
          Real.exp (-x * (l + 1 : ℝ)) / (l + 1 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    exact (tendsto_tsum_of_dominated_convergence hbound_sum hpt (by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x) l
      rw [Real.norm_eq_abs]; exact schlomilch_piece3_term_bound hx.le l)).const_mul 2
  have hcomb : Tendsto (fun x : ℝ ↦ (2 * π / r) * Real.exp (-a * x) -
      2 * (Real.besselK 0 (a * x) + Real.log (a * x) - Real.log 2 +
        Real.eulerMascheroniConstant) +
      2 * (Real.eulerMascheroniConstant + Real.log (r / (4 * π)) -
        Real.log ((1 - Real.exp (-x)) / x)) +
      2 * ∑' l : ℕ, (Real.exp (-x * √((l + 1 : ℝ) ^ 2 + a ^ 2)) / √((l + 1 : ℝ) ^ 2 + a ^ 2) -
          Real.exp (-x * (l + 1 : ℝ)) / (l + 1 : ℝ))) (𝓝[>] 0)
      (𝓝 (2 * π / r + 2 * (Real.eulerMascheroniConstant + Real.log (r / (4 * π))) +
        2 * ∑' l : ℕ, (1 / √((l + 1 : ℝ) ^ 2 + a ^ 2) - 1 / (l + 1 : ℝ)))) := by
    simpa only [sub_zero] using ((h1.sub h2).add h3).add h4
  have hF_lim := hcomb.congr' (eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ (hF_split hx).symm)
  simpa only [F, a] using hF_lim

/-- Exact all-`r` Schlömilch/Poisson summation identity (Section IV.B): for all `r > 0`,
`∑_{n=0}^∞ K_0((n + 1) r) = π / (2 r) + (γ_E + log(r / (4 π))) / 2 +
(1 / 2) ∑_{l=0}^∞ (1 / √((l + 1)^2 + (r / (2 π))^2) - 1 / (l + 1))`. -/
theorem tsum_besselK_zero_schlomilch {r : ℝ} (hr : 0 < r) :
    (∑' n : ℕ, Real.besselK 0 ((n + 1 : ℝ) * r)) =
      π / (2 * r) + (Real.eulerMascheroniConstant + Real.log (r / (4 * π))) / 2 +
        (1 / 2 : ℝ) * ∑' l : ℕ,
          (1 / √((l + 1 : ℝ) ^ 2 + (r / (2 * π)) ^ 2) - 1 / (l + 1 : ℝ)) := by
  let a : ℝ := r / (2 * π)
  let g : ℝ → ℝ → ℝ := fun ε t ↦ t⁻¹ * Real.exp (-π * a ^ 2 / t - ε * π * t) *
    (2 * ∑' n : ℕ, Real.exp (-π * t * (n + 1 : ℝ) ^ 2))
  have ha2_eq : ∀ t : ℝ, -π * a ^ 2 / t = -r ^ 2 / (4 * π * t) := fun t ↦ by
    dsimp [a]; field_simp [Real.pi_ne_zero]; ring
  obtain ⟨hg0_int', h0_eval'⟩ := heatKernel_zero_sum_eval hr
  have hg0_int : Integrable (g 0) (volume.restrict (Set.Ioi 0)) :=
    hg0_int'.congr_fun (fun t _ ↦ by dsimp [g]; rw [zero_mul, zero_mul, sub_zero, ha2_eq t])
      measurableSet_Ioi
  have h0_eval : ∫ t in Set.Ioi (0 : ℝ), g 0 t =
      4 * ∑' n : ℕ, Real.besselK 0 ((n + 1 : ℝ) * r) := by
    rw [← h0_eval']; exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      dsimp [g]; rw [zero_mul, zero_mul, sub_zero, ha2_eq t]
  have hg_bound : ∀ {ε : ℝ}, 0 < ε → ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ‖g ε t‖ ≤ g 0 t := by
    intro ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hsum_nn : 0 ≤ 2 * ∑' n : ℕ, Real.exp (-π * t * (n + 1 : ℝ) ^ 2) :=
      mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
    have hpos_t : 0 ≤ ε * π * t := by positivity
    have hexp : Real.exp (-π * a ^ 2 / t - ε * π * t) ≤ Real.exp (-π * a ^ 2 / t - 0 * π * t) :=
      Real.exp_le_exp.mpr (by rw [zero_mul, zero_mul, sub_zero]; linarith)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hsum_nn)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) hsum_nn
  have hLHS_lim : Tendsto (fun ε : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), g ε t)
      (𝓝[>] 0) (𝓝 (4 * ∑' n : ℕ, Real.besselK 0 ((n + 1 : ℝ) * r))) := by
    rw [← h0_eval]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (g 0)
      (eventually_of_mem self_mem_nhdsWithin fun ε _ ↦ aestronglyMeasurable_heatKernel_eps a ε)
      (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ hg_bound hε) hg0_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    exact ((by dsimp [g]; fun_prop : Continuous fun ε : ℝ ↦ g ε t).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hx_tend : Tendsto (fun ε : ℝ ↦ 2 * π * √ε) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using ((by fun_prop :
      Continuous fun ε : ℝ ↦ 2 * π * √ε).tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_of_mem self_mem_nhdsWithin fun _ hε ↦
        mul_pos (by positivity) (Real.sqrt_pos.mpr hε)⟩
  have hRHS_lim : Tendsto (fun ε : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), g ε t) (𝓝[>] 0) (𝓝
      (2 * π / r + 2 * (Real.eulerMascheroniConstant + Real.log (r / (4 * π))) +
        2 * ∑' l : ℕ, (1 / √((l + 1 : ℝ) ^ 2 + a ^ 2) - 1 / (l + 1 : ℝ)))) := by
    refine ((schlomilch_rhs_tendsto hr).comp hx_tend).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    dsimp only [Function.comp_apply, g, a]
    rw [schlomilch_eps_eval hr hε,
      show -(r / (2 * π)) * (2 * π * √ε) = -r * √ε by field_simp [Real.pi_ne_zero],
      show (r / (2 * π)) * (2 * π * √ε) = r * √ε by field_simp [Real.pi_ne_zero],
      show (fun l : ℕ ↦ Real.exp (-(2 * π * √ε) * √((l + 1 : ℝ) ^ 2 + (r / (2 * π)) ^ 2)) /
          √((l + 1 : ℝ) ^ 2 + (r / (2 * π)) ^ 2)) =
        fun l : ℕ ↦ Real.exp (-2 * π * √ε * √((l + 1 : ℝ) ^ 2 + (r / (2 * π)) ^ 2)) /
          √((l + 1 : ℝ) ^ 2 + (r / (2 * π)) ^ 2) from funext fun _ ↦ by ring_nf]
  have heq := tendsto_nhds_unique hLHS_lim hRHS_lim
  dsimp only [a] at heq
  rw [show ∑' n : ℕ, Real.besselK 0 ((n + 1 : ℝ) * r) =
      (4 * ∑' n : ℕ, Real.besselK 0 ((n + 1 : ℝ) * r)) / 4 by ring, heq]; ring

private lemma tsum_neg_one_pow_add_two_mul {f : ℕ → ℝ} (hf : Summable f) :
    (∑' n : ℕ, (-1 : ℝ) ^ (n + 2) * f n) = (∑' n : ℕ, f n) - 2 * ∑' m : ℕ, f (2 * m + 1) := by
  have hf_alt : Summable fun n : ℕ ↦ (-1 : ℝ) ^ (n + 2) * f n :=
    hf.abs.of_norm_bounded fun n ↦ by simp [Real.norm_eq_abs]
  have hf_odd : Summable fun m : ℕ ↦ f (2 * m + 1) := hf.comp_injective fun _ _ h ↦ by omega
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (2 * N), (-1 : ℝ) ^ (n + 2) * f n =
      (∑ n ∈ Finset.range (2 * N), f n) - 2 * ∑ m ∈ Finset.range N, f (2 * m + 1) := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        show (-1 : ℝ) ^ (2 * N + 2) = 1 by
          rw [show 2 * N + 2 = 2 * (N + 1) by ring, pow_mul]; norm_num,
        show (-1 : ℝ) ^ (2 * N + 1 + 2) = -1 by
          rw [show 2 * N + 1 + 2 = 2 * (N + 1) + 1 by ring, pow_succ, pow_mul]; norm_num]
      ring
  have h2N : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    tendsto_atTop_mono (fun N ↦ by dsimp; omega) tendsto_id
  exact tendsto_nhds_unique ((hf_alt.hasSum.tendsto_sum_nat.comp h2N).congr hpart)
    ((hf.hasSum.tendsto_sum_nat.comp h2N).sub (hf_odd.hasSum.tendsto_sum_nat.const_mul 2))

/-- Integer-versus-half-integer splitting identity for convergent series over `ℕ`. -/
theorem tsum_sub_double_half {h : ℝ → ℝ}
    (hs1 : Summable fun l : ℕ ↦ h (l + 1 : ℝ))
    (hs2 : Summable fun m : ℕ ↦ h (((m + 1 : ℕ) : ℝ) / 2)) :
    (∑' l : ℕ, h (l + 1 : ℝ)) - ∑' m : ℕ, h (((m + 1 : ℕ) : ℝ) / 2) =
      -∑' l : ℕ, h (l + 1 / 2 : ℝ) := by
  have hs3 : Summable fun l : ℕ ↦ h (l + 1 / 2 : ℝ) :=
    (hs2.comp_injective (i := fun l : ℕ ↦ 2 * l) fun _ _ h ↦ by dsimp at h; omega).congr
      fun l ↦ by dsimp only [Function.comp_apply]; congr 1; push_cast; ring
  have hpart : ∀ N : ℕ,
      (∑ l ∈ Finset.range N, h (l + 1 : ℝ)) -
          ∑ m ∈ Finset.range (2 * N), h (((m + 1 : ℕ) : ℝ) / 2) =
        -∑ l ∈ Finset.range N, h (l + 1 / 2 : ℝ) := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ,
        show (((2 * N + 1 : ℕ) : ℝ) / 2) = (N : ℝ) + 1 / 2 by push_cast; ring,
        show (((2 * N + 1 + 1 : ℕ) : ℝ) / 2) = (N : ℝ) + 1 by push_cast; ring]
      linarith
  have h2N : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    tendsto_atTop_mono (fun N ↦ by dsimp; omega) tendsto_id
  exact tendsto_nhds_unique
    ((hs1.hasSum.tendsto_sum_nat.sub (hs2.hasSum.tendsto_sum_nat.comp h2N)).congr hpart)
    hs3.hasSum.tendsto_sum_nat.neg

/-- Scaling identity relating `√((m + 1)^2 + (2 r / (2 π))^2)` to half-integer levels. -/
theorem sqrt_add_two_mul_sq (r : ℝ) (m : ℕ) :
    √((m + 1 : ℝ) ^ 2 + (2 * r / (2 * π)) ^ 2) =
      2 * √((((m + 1 : ℕ) : ℝ) / 2) ^ 2 + (r / (2 * π)) ^ 2) := by
  rw [show (m + 1 : ℝ) ^ 2 + (2 * r / (2 * π)) ^ 2 =
    2 ^ 2 * ((((m + 1 : ℕ) : ℝ) / 2) ^ 2 + (r / (2 * π)) ^ 2) by push_cast; ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]

/-- Exact alternating Schlömilch/Poisson summation identity (Section IV.B): for all `r > 0`,
`∑_{n=0}^∞ (-1)^{n+2} K_0((n + 1) r) = -(γ_E + log(r / π)) / 2 -
(1 / 2) ∑_{l=0}^∞ (1 / √((l + 1 / 2)^2 + (r / (2 π))^2) - 1 / (l + 1 / 2))`. -/
theorem tsum_alt_besselK_zero_schlomilch {r : ℝ} (hr : 0 < r) :
    (∑' n : ℕ, (-1 : ℝ) ^ (n + 2) * Real.besselK 0 ((n + 1 : ℝ) * r)) =
      -(Real.eulerMascheroniConstant + Real.log (r / π)) / 2 -
        (1 / 2 : ℝ) * ∑' l : ℕ,
          (1 / √((l + 1 / 2 : ℝ) ^ 2 + (r / (2 * π)) ^ 2) - 1 / (l + 1 / 2 : ℝ)) := by
  have hs_k : Summable fun n : ℕ ↦ Real.besselK 0 ((n + 1 : ℝ) * r) :=
    (summable_cBessel_term_of_order 0 0 (s := (1 : ℝ)) (by norm_num) hr).congr fun _ ↦ by simp
  have h2m : (∑' m : ℕ, Real.besselK 0 (((2 * m + 1 : ℕ) + 1 : ℝ) * r)) =
      ∑' m : ℕ, Real.besselK 0 ((m + 1 : ℝ) * (2 * r)) :=
    tsum_congr fun m ↦ by congr 1; push_cast; ring
  rw [tsum_neg_one_pow_add_two_mul hs_k, h2m, tsum_besselK_zero_schlomilch hr,
    tsum_besselK_zero_schlomilch (by positivity)]
  have hlog : Real.log (2 * r / (4 * π)) = Real.log (r / π) - Real.log 2 := by
    rw [show 2 * r / (4 * π) = (r / π) / 2 by ring, Real.log_div (by positivity) two_ne_zero]
  have hlog4 : Real.log (r / (4 * π)) = Real.log (r / π) - 2 * Real.log 2 := by
    rw [show r / (4 * π) = (r / π) / 2 ^ 2 by ring, Real.log_div (by positivity) (by positivity),
      Real.log_pow]; push_cast; ring
  let h : ℝ → ℝ := fun u ↦ 1 / √(u ^ 2 + (r / (2 * π)) ^ 2) - 1 / u
  have hb1 : Summable fun l : ℕ ↦ (r / (2 * π)) ^ 2 / (l + 1 : ℝ) ^ 2 :=
    ((summable_inv_nat_add_sq 1 (by norm_num)).mul_left ((r / (2 * π)) ^ 2)).congr fun _ ↦ by ring
  have hs_h1 : Summable fun l : ℕ ↦ h (l + 1 : ℝ) := hb1.of_norm_bounded fun l ↦ by
    simpa [h, Real.norm_eq_abs] using
      schlomilch_piece3_term_bound (a := r / (2 * π)) (x := 0) le_rfl l
  have hs_h2 : Summable fun m : ℕ ↦ h (((m + 1 : ℕ) : ℝ) / 2) := by
    have hb2 : Summable fun m : ℕ ↦ (2 * r / (2 * π)) ^ 2 / (m + 1 : ℝ) ^ 2 :=
      ((summable_inv_nat_add_sq 1 (by norm_num)).mul_left ((2 * r / (2 * π)) ^ 2)).congr
        fun _ ↦ by ring
    have hs2r : Summable fun m : ℕ ↦
        (1 / √((m + 1 : ℝ) ^ 2 + (2 * r / (2 * π)) ^ 2) - 1 / (m + 1 : ℝ)) :=
      hb2.of_norm_bounded fun m ↦ by
        simpa [Real.norm_eq_abs] using
          schlomilch_piece3_term_bound (a := 2 * r / (2 * π)) (x := 0) le_rfl m
    exact (hs2r.mul_left 2).congr fun m ↦ by
      dsimp only [h]; rw [sqrt_add_two_mul_sq r m]; push_cast; field_simp
  have hsum2r : (∑' m : ℕ, (1 / √((m + 1 : ℝ) ^ 2 + (2 * r / (2 * π)) ^ 2) - 1 / (m + 1 : ℝ))) =
      (1 / 2 : ℝ) * ∑' m : ℕ, h (((m + 1 : ℕ) : ℝ) / 2) := by
    rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by
      dsimp only [h]; rw [sqrt_add_two_mul_sq r m]; push_cast; field_simp
  have hsum_comb :
      (1 / 2 : ℝ) * (∑' l : ℕ, h (l + 1 : ℝ)) -
          2 * ((1 / 2 : ℝ) *
            ∑' m : ℕ, (1 / √((m + 1 : ℝ) ^ 2 + (2 * r / (2 * π)) ^ 2) - 1 / (m + 1 : ℝ))) =
        -(1 / 2 : ℝ) * ∑' l : ℕ, h (l + 1 / 2 : ℝ) := by
    rw [hsum2r]; linarith [tsum_sub_double_half hs_h1 hs_h2]
  rw [hlog, hlog4]; linear_combination hsum_comb

private lemma cBessel_two_eq (s r : ℝ) :
    cBessel 2 s r = (6 * r / π ^ 2) *
      ∑' n : ℕ, (s ^ (n + 2) / (n + 1 : ℝ)) * Real.besselK 1 ((n + 1 : ℝ) * r) := by
  rw [cBessel_apply, show ((2 : ℕ) : ℝ) = 2 by norm_num, chiReal_two]
  simp only [show (2 : ℝ) / 2 = 1 by norm_num, show -(2 : ℝ) / 2 = -1 by norm_num,
    show ((2 : ℝ) - 2) / 2 = 0 by norm_num, Real.rpow_one, Real.rpow_neg_one, Real.rpow_zero]
  field_simp [Real.pi_ne_zero]

/-- Exact fermionic-to-bosonic reflection relation in `D = 2`: for all `r > 0`,
`c_2(-1, r) = c_2(1, r) - (1 / 2) c_2(1, 2 r)`. -/
theorem cBessel_two_neg_one_eq {r : ℝ} (hr : 0 < r) :
    cBessel 2 (-1) r = cBessel 2 1 r - (1 / 2 : ℝ) * cBessel 2 1 (2 * r) := by
  have hs' : Summable fun n : ℕ ↦ (1 / (n + 1 : ℝ)) * Real.besselK 1 ((n + 1 : ℝ) * r) :=
    (summable_cBessel_term 2 (s := (1 : ℝ)) (by norm_num) hr).congr fun n ↦ by norm_num
  have h2m : (2 * ∑' m : ℕ,
        (1 / ((2 * m + 1 : ℕ) + 1 : ℝ)) * Real.besselK 1 (((2 * m + 1 : ℕ) + 1 : ℝ) * r)) =
      ∑' m : ℕ, (1 / (m + 1 : ℝ)) * Real.besselK 1 ((m + 1 : ℝ) * (2 * r)) := by
    rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
    rw [← mul_assoc, show 2 * (1 / (((2 * m + 1 : ℕ) + 1 : ℝ))) = 1 / (m + 1 : ℝ) by
      push_cast; field_simp; ring,
      show (((2 * m + 1 : ℕ) + 1 : ℝ) * r) = (m + 1 : ℝ) * (2 * r) by push_cast; ring]
  rw [cBessel_two_eq (-1), cBessel_two_eq 1 r, cBessel_two_eq 1 (2 * r)]
  have h1 : (∑' n : ℕ, ((-1 : ℝ) ^ (n + 2) / (n + 1 : ℝ)) * Real.besselK 1 ((n + 1 : ℝ) * r)) =
      ∑' n : ℕ, (-1 : ℝ) ^ (n + 2) * ((1 / (n + 1 : ℝ)) * Real.besselK 1 ((n + 1 : ℝ) * r)) :=
    tsum_congr fun _ ↦ by ring
  have h2 : (∑' n : ℕ, ((1 : ℝ) ^ (n + 2) / (n + 1 : ℝ)) * Real.besselK 1 ((n + 1 : ℝ) * r)) =
      ∑' n : ℕ, (1 / (n + 1 : ℝ)) * Real.besselK 1 ((n + 1 : ℝ) * r) := tsum_congr fun _ ↦ by simp
  have h3 : (∑' m : ℕ, ((1 : ℝ) ^ (m + 2) / (m + 1 : ℝ)) *
        Real.besselK 1 ((m + 1 : ℝ) * (2 * r))) =
      ∑' m : ℕ, (1 / (m + 1 : ℝ)) * Real.besselK 1 ((m + 1 : ℝ) * (2 * r)) :=
    tsum_congr fun _ ↦ by simp
  rw [h1, h2, h3, tsum_neg_one_pow_add_two_mul hs', h2m]; ring

end Papers.arxiv_2404_02350
