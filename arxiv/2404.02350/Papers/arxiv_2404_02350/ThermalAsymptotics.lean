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

public import Papers.arxiv_2404_02350.SchlomilchTwoD

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Thermal-Channel `D = 2` and `D = 4` Small-`r` Asymptotics and Vacuum Energy (Section IV.B)

This module formalizes the exact `D = 2` scaling series and the sharp `D = 2` and `D = 4`
thermal-channel small-`r` asymptotics from Section IV.B of André LeClair, *Thermodynamic
formulation of vacuum energy density in flat spacetime and potential implications for the
cosmological constant* (`arXiv:2404.02350v1`, JHEP 2024):

- Exact all-`r` closed series formulas `cBessel_two_boson_eq` and `cBessel_two_fermion_eq`.
- Sharp small-`r` asymptotics `O(r^4)` in `D = 2` (`cBessel_two_boson_isBigO`,
  `cBessel_two_fermion_isBigO`) and `O(r^6)` in `D = 4` (`cBessel_four_boson_isBigO`,
  `cBessel_four_fermion_isBigO`) obtained by integrating `hasDerivAt_cBessel_add_two`.
- Extracted vacuum energy densities `ρ_vac` in `D = 2` and `D = 4` (eqs. `cofr`, `rhovac2D`,
  `c4D`, `c4D2`, `rhovac4D`).

## Main declarations

* `termT_shifted_bound`, `summable_termT_shifted`, `abs_tsum_termT_shifted_le`,
  `tendsto_pow_mul_log_nhdsGT_zero`, `tendsto_pow_mul_log_div_nhdsGT_zero`.
* `cBessel_two_boson_eq`, `cBessel_two_fermion_eq`,
  `cBessel_two_boson_isBigO`, `cBessel_two_fermion_isBigO`,
  `rhovac_two_boson_eq`, `rhovac_two_fermion_eq`, `rhovac_two_cutoff_log_opposite`.
* `cBessel_four_eq`, `cBessel_four_boson_isBigO`, `cBessel_four_fermion_isBigO`,
  `rhovac_four_boson_eq`, `rhovac_four_fermion_eq`, `rhovac_four_cutoff_log_opposite`.

## Source correspondence

* `CCDefined.tex`, Section IV.B (lines 848–858 and 913–947):
  eqs. `cofr`, `rhovac2D`, `c4D`, `K2`, `c4D2`, `rhovac4D`.

## Formalization Notes

1. In `arXiv:2404.02350v1` eq. `cofr` (line 851) and eq. `c4D2` (line 933), the bosonic
   (`s = 1`) scaling functions contain a genuine linear term `-3 r / π` in `D = 2` (noted in
   footnote 1 regarding Mussardo's formula) and an induced cubic term `+15 r^3 / (2 π^3)` in
   `D = 4`, both absent for fermions (`s = -1`).
2. Because fermion regularization uses `dirichletEta` (`-η'(0) = (1 / 2) log(2 / π)`) rather than
   `-ζ'(0)`, the fermionic logarithms in eqs. `cofr`, `rhovac2D`, `c4D2`, `rhovac4D` contain
   `log(π / r)` rather than `log(4 π / r)`.
-/

public section

namespace Papers.arxiv_2404_02350

open Asymptotics Filter MeasureTheory Set Real
open scoped Topology

private lemma termT_abs_le (c r : ℝ) (hc : 0 < c) :
    |√(c ^ 2 + (r / (2 * π)) ^ 2) - c - (r / (2 * π)) ^ 2 / (2 * c)| ≤
      r ^ 4 / (128 * π ^ 4 * c ^ 3) := by
  let u : ℝ := r / (2 * π)
  let s : ℝ := √(c ^ 2 + u ^ 2)
  have hs_ge : c ≤ s :=
    (Real.sqrt_sq hc.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg u]))
  have hden_pos : 0 < s + c + u ^ 2 / (2 * c) := by positivity
  have hdiff : (s - c - u ^ 2 / (2 * c)) * (s + c + u ^ 2 / (2 * c)) = -(u ^ 4 / (4 * c ^ 2)) := by
    have hs2 : s ^ 2 = c ^ 2 + u ^ 2 := Real.sq_sqrt (by positivity)
    calc (s - c - u ^ 2 / (2 * c)) * (s + c + u ^ 2 / (2 * c))
        = s ^ 2 - (c + u ^ 2 / (2 * c)) ^ 2 := by ring
      _ = -(u ^ 4 / (4 * c ^ 2)) := by rw [hs2]; field_simp [hc.ne']; ring
  have heq : s - c - u ^ 2 / (2 * c) = -(u ^ 4 / (4 * c ^ 2 * (s + c + u ^ 2 / (2 * c)))) := by
    rw [eq_div_of_mul_eq hden_pos.ne' hdiff]; field_simp [hc.ne', hden_pos.ne']
  have hden_ge : 2 * c ≤ s + c + u ^ 2 / (2 * c) := by
    linarith [show 0 ≤ u ^ 2 / (2 * c) by positivity]
  rw [show √(c ^ 2 + (r / (2 * π)) ^ 2) - c - (r / (2 * π)) ^ 2 / (2 * c) =
      s - c - u ^ 2 / (2 * c) by rfl, heq, abs_neg, abs_of_nonneg (by positivity)]
  calc u ^ 4 / (4 * c ^ 2 * (s + c + u ^ 2 / (2 * c)))
      ≤ u ^ 4 / (4 * c ^ 2 * (2 * c)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
    _ = r ^ 4 / (128 * π ^ 4 * c ^ 3) := by dsimp [u]; field_simp [Real.pi_ne_zero, hc.ne']; ring

/-- Termwise `O(r^4 / (l + a)^2)` bound for the shifted Schlömilch energy remainder. -/
theorem termT_shifted_bound {a : ℝ} (ha : 1 / 2 ≤ a) (r : ℝ) (l : ℕ) :
    ‖√((l + a : ℝ) ^ 2 + (r / (2 * π)) ^ 2) - (l + a : ℝ) -
        (r / (2 * π)) ^ 2 / (2 * (l + a : ℝ))‖ ≤
      (r ^ 4 / (128 * π ^ 4 * a)) * (1 / (l + a : ℝ) ^ 2) := by
  have hc_pos : 0 < (l + a : ℝ) := by linarith [l.cast_nonneg (α := ℝ)]
  have ha_le : a ≤ l + a := by linarith [l.cast_nonneg (α := ℝ)]
  have hden : a * (l + a : ℝ) ^ 2 ≤ (l + a : ℝ) ^ 3 :=
    (mul_le_mul_of_nonneg_right ha_le (by positivity)).trans_eq (by ring)
  rw [Real.norm_eq_abs, show (r ^ 4 / (128 * π ^ 4 * a)) * (1 / (l + a : ℝ) ^ 2) =
    r ^ 4 / (128 * π ^ 4 * (a * (l + a : ℝ) ^ 2)) by field_simp]
  exact (termT_abs_le (l + a : ℝ) r hc_pos).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr))

/-- Summability of the shifted Schlömilch energy remainder series for `a ≥ 1 / 2`. -/
theorem summable_termT_shifted {a : ℝ} (ha : 1 / 2 ≤ a) (r : ℝ) :
    Summable fun l : ℕ ↦ √((l + a : ℝ) ^ 2 + (r / (2 * π)) ^ 2) - (l + a : ℝ) -
      (r / (2 * π)) ^ 2 / (2 * (l + a : ℝ)) :=
  ((summable_inv_nat_add_sq a ha).mul_left (r ^ 4 / (128 * π ^ 4 * a))).of_norm_bounded
    (termT_shifted_bound ha r)

/-- Uniform `O(r^4)` bound on the sum of shifted Schlömilch energy remainders for `a ≥ 1 / 2`. -/
theorem abs_tsum_termT_shifted_le {a : ℝ} (ha : 1 / 2 ≤ a) (r : ℝ) :
    |∑' l : ℕ, (√((l + a : ℝ) ^ 2 + (r / (2 * π)) ^ 2) - (l + a : ℝ) -
        (r / (2 * π)) ^ 2 / (2 * (l + a : ℝ)))| ≤
      ((∑' l : ℕ, (1 : ℝ) / (l + a : ℝ) ^ 2) / (128 * π ^ 4 * a)) * r ^ 4 := by
  have hs := summable_termT_shifted ha r
  have htsum := Summable.tsum_le_tsum (termT_shifted_bound ha r) hs.norm
    ((summable_inv_nat_add_sq a ha).mul_left _)
  rw [tsum_mul_left] at htsum
  exact (norm_tsum_le_tsum_norm hs.norm).trans (htsum.trans_eq (by ring))

/-- Limit `r^k * log r → 0` as `r → 0^+` for `k ≥ 1`. -/
theorem tendsto_pow_mul_log_nhdsGT_zero {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun r : ℝ ↦ r ^ k * Real.log r) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by simpa using (((Real.continuous_sqrt.tendsto 0).const_mul
    2).mono_left nhdsWithin_le_nhds))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
  have hneg_log : -Real.log r ≤ 2 * r ^ (-1 / 2 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr0 (-1 / 2))
    rw [Real.log_rpow hr0] at h1; linarith
  have hrk : r ^ k ≤ r := (pow_le_pow_of_le_one hr0.le hr1.le hk).trans_eq (pow_one r)
  have hr_sq : r * r ^ (-1 / 2 : ℝ) = √r := by
    calc r * r ^ (-1 / 2 : ℝ) = r ^ (1 : ℝ) * r ^ (-1 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ ((1 : ℝ) + (-1 / 2)) := (Real.rpow_add hr0 _ _).symm
      _ = √r := by norm_num [Real.sqrt_eq_rpow]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr0 k),
    abs_of_nonpos (Real.log_nonpos hr0.le hr1.le)]
  calc r ^ k * -Real.log r ≤ r * (2 * r ^ (-1 / 2 : ℝ)) :=
        mul_le_mul hrk hneg_log (neg_nonneg.mpr (Real.log_nonpos hr0.le hr1.le)) hr0.le
    _ = 2 * √r := by rw [← hr_sq]; ring

/-- Limit `c * r^k * (log(K / r) + C) → 0` as `r → 0^+` for `k ≥ 1` and `K > 0`. -/
theorem tendsto_pow_mul_log_div_nhdsGT_zero {k : ℕ} (hk : 1 ≤ k) {K : ℝ} (hK : 0 < K)
    (C c : ℝ) :
    Tendsto (fun r : ℝ ↦ c * r ^ k * (Real.log (K / r) + C)) (𝓝[>] 0) (𝓝 0) := by
  have hk0 : k ≠ 0 := by omega
  have h1 : Tendsto (fun r : ℝ ↦ r ^ k * (Real.log K + C)) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow hk0] using ((by fun_prop : Continuous fun r : ℝ ↦
      r ^ k * (Real.log K + C)).tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun r : ℝ ↦ c * (r ^ k * (Real.log K + C) - r ^ k * Real.log r))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_zero, mul_zero] using (h1.sub (tendsto_pow_mul_log_nhdsGT_zero hk)).const_mul c
  refine h2.congr' (eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ ?_)
  dsimp only; rw [Real.log_div hK.ne' hr.ne']; ring

private lemma hasDerivAt_log_div_add_const (K C r : ℝ) (hK : 0 < K) (hr : 0 < r) :
    HasDerivAt (fun z : ℝ ↦ Real.log (K / z) + C) (-r⁻¹) r := by
  have hdiv : HasDerivAt (fun z : ℝ ↦ K / z) (-K / r ^ 2) r :=
    (((hasDerivAt_id' r).inv hr.ne').const_mul K).congr_deriv (by field_simp [hr.ne'])
  exact ((hdiv.log (div_pos hK hr).ne').add_const C).congr_deriv (by field_simp [hK.ne', hr.ne'])

/-- Exact all-`r` series formula for the `D = 2` bosonic scaling function `c_2(1, r)`. -/
theorem cBessel_two_boson_eq {r : ℝ} (hr : 0 < r) :
    cBessel 2 1 r =
      1 - 3 / π * r + 3 * r ^ 2 / (2 * π ^ 2) *
          (Real.log (4 * π / r) + 1 / 2 - Real.eulerMascheroniConstant) -
        12 * ∑' l : ℕ, (√((l + 1 : ℝ) ^ 2 + (r / (2 * π)) ^ 2) - (l + 1 : ℝ) -
          (r / (2 * π)) ^ 2 / (2 * (l + 1 : ℝ))) := by
  let T : ℕ → ℝ → ℝ := fun l y ↦
    √((l + 1 : ℝ) ^ 2 + (y / (2 * π)) ^ 2) - (l + 1 : ℝ) - (y / (2 * π)) ^ 2 / (2 * (l + 1 : ℝ))
  let F : ℝ → ℝ := fun y ↦ 1 - 3 / π * y + 3 * y ^ 2 / (2 * π ^ 2) *
      (Real.log (4 * π / y) + 1 / 2 - Real.eulerMascheroniConstant) - 12 * ∑' l : ℕ, T l y
  have hT_deriv : ∀ {y : ℝ}, 0 < y → HasDerivAt (fun z : ℝ ↦ ∑' l : ℕ, T l z)
      (y / (4 * π ^ 2) * ∑' l : ℕ,
        (1 / √((l + 1 : ℝ) ^ 2 + (y / (2 * π)) ^ 2) - 1 / (l + 1 : ℝ))) y := by
    intro y hy
    let R : ℝ := y + 1
    let g' : ℕ → ℝ → ℝ := fun l z ↦
      (z / (4 * π ^ 2)) * (1 / √((l + 1 : ℝ) ^ 2 + (z / (2 * π)) ^ 2) - 1 / (l + 1 : ℝ))
    have hu : Summable fun l : ℕ ↦ (R ^ 3 / (16 * π ^ 4)) / (l + 1 : ℝ) ^ 2 :=
      ((summable_inv_nat_add_sq 1 (by norm_num)).mul_left (R ^ 3 / (16 * π ^ 4))).congr
        fun _ ↦ by ring
    have hg : ∀ l z, z ∈ Set.Ioo 0 R → HasDerivAt (T l) (g' l z) z := fun l z _ ↦ by
      have hm_pos : (0 : ℝ) < l + 1 := by positivity
      have hs_pos : 0 < (l + 1 : ℝ) ^ 2 + (z / (2 * π)) ^ 2 := by positivity
      have hsq : HasDerivAt (fun w : ℝ ↦ (l + 1 : ℝ) ^ 2 + (w / (2 * π)) ^ 2)
          (z / (2 * π ^ 2)) z := by
        have h1 := ((hasDerivAt_id' z).div_const (2 * π)).pow 2 |>.const_add ((l + 1 : ℝ) ^ 2)
        refine h1.congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
        field_simp [Real.pi_ne_zero]
      have hsqrt : HasDerivAt (fun w : ℝ ↦ √((l + 1 : ℝ) ^ 2 + (w / (2 * π)) ^ 2))
          ((1 / 2 : ℝ) * ((l + 1 : ℝ) ^ 2 + (z / (2 * π)) ^ 2) ^ (-(1 / 2 : ℝ)) *
            (z / (2 * π ^ 2))) z := by
        simp_rw [Real.sqrt_eq_rpow]
        exact (hsq.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hs_pos.ne')).congr_deriv
          (by norm_num; ring)
      have hquad : HasDerivAt (fun w : ℝ ↦ (w / (2 * π)) ^ 2 / (2 * (l + 1 : ℝ)))
          (z / (4 * π ^ 2 * (l + 1 : ℝ))) z := by
        have h1 := (((hasDerivAt_id' z).div_const (2 * π)).pow 2).div_const (2 * (l + 1 : ℝ))
        refine h1.congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
        field_simp [Real.pi_ne_zero]; ring
      refine ((hsqrt.sub_const (l + 1 : ℝ)).sub hquad).congr_deriv ?_
      rw [Real.rpow_neg hs_pos.le, ← Real.sqrt_eq_rpow]; dsimp only [g']
      field_simp [Real.pi_ne_zero, hm_pos.ne', (Real.sqrt_pos.mpr hs_pos).ne']; ring
    have hg' : ∀ l z, z ∈ Set.Ioo 0 R → ‖g' l z‖ ≤ (R ^ 3 / (16 * π ^ 4)) / (l + 1 : ℝ) ^ 2 := by
      intro l z hz
      have hbd := schlomilch_piece3_term_bound (a := z / (2 * π)) (x := 0) le_rfl l
      simp only [neg_zero, zero_mul, Real.exp_zero] at hbd
      have hz0 : 0 < z := hz.1
      have hzR : z < R := hz.2
      dsimp only [g']; rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      calc (z / (4 * π ^ 2)) * |1 / √((l + 1 : ℝ) ^ 2 + (z / (2 * π)) ^ 2) - 1 / (l + 1 : ℝ)|
          ≤ (R / (4 * π ^ 2)) * ((z / (2 * π)) ^ 2 / (l + 1 : ℝ) ^ 2) :=
            mul_le_mul (by gcongr) hbd (abs_nonneg _) (by positivity)
        _ ≤ (R / (4 * π ^ 2)) * ((R / (2 * π)) ^ 2 / (l + 1 : ℝ) ^ 2) := by gcongr
        _ = (R ^ 3 / (16 * π ^ 4)) / (l + 1 : ℝ) ^ 2 := by ring
    have hy_mem : y ∈ Set.Ioo 0 R := ⟨hy, by dsimp [R]; linarith⟩
    refine (hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo 0 R).isPreconnected
      hg hg' hy_mem (summable_termT_shifted (by norm_num) y) hy_mem).congr_deriv ?_
    dsimp only [g']; rw [tsum_mul_left]
  have hderiv_eq : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun z : ℝ ↦ cBessel 2 1 z - F z) 0 y := by
    intro y (hy : 0 < y)
    have hc := hasDerivAt_cBessel_two (s := (1 : ℝ)) (by norm_num) hy
    have hz2 : (riemannZeta 2).re = π ^ 2 / 6 := by norm_cast; rw [riemannZeta_two]; norm_cast
    have hs1 : (∑' n : ℕ, (1 : ℝ) ^ (n + 2) * Real.besselK 0 ((n + 1 : ℝ) * y)) =
        ∑' n : ℕ, Real.besselK 0 ((n + 1 : ℝ) * y) := tsum_congr fun _ ↦ by simp
    rw [hz2, hs1, tsum_besselK_zero_schlomilch hy] at hc
    have hF1 : HasDerivAt (fun z : ℝ ↦ 1 - 3 / π * z) (-3 / π) y :=
      (((hasDerivAt_id' y).const_mul (3 / π)).const_sub 1).congr_deriv (by ring)
    have hp1 : HasDerivAt (fun z : ℝ ↦ 3 * z ^ 2 / (2 * π ^ 2)) (3 * y / π ^ 2) y :=
      ((((hasDerivAt_id' y).pow 2).const_mul 3).div_const (2 * π ^ 2)).congr_deriv (by ring)
    have hp2 := hasDerivAt_log_div_add_const (4 * π) (1 / 2 - Real.eulerMascheroniConstant) y
      (by positivity) hy
    have hF2 : HasDerivAt (fun z : ℝ ↦ 3 * z ^ 2 / (2 * π ^ 2) *
          (Real.log (4 * π / z) + 1 / 2 - Real.eulerMascheroniConstant))
        (3 * y / π ^ 2 * (Real.log (4 * π / y) - Real.eulerMascheroniConstant)) y :=
      ((hp1.mul hp2).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)).congr_deriv
        (by field_simp [Real.pi_ne_zero, hy.ne']; ring)
    refine (hc.sub ((hF1.add hF2).sub ((hT_deriv hy).const_mul 12))).congr_deriv ?_
    rw [show Real.log (4 * π / y) = -Real.log (y / (4 * π)) by
      rw [Real.log_div (by positivity) hy.ne', Real.log_div hy.ne' (by positivity)]; ring]
    field_simp [Real.pi_ne_zero, hy.ne']; ring
  have hconst : ∀ y ∈ Set.Ioi (0 : ℝ), cBessel 2 1 y - F y = cBessel 2 1 r - F r :=
    fun y hy ↦ isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (fun z hz ↦ (hderiv_eq z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hderiv_eq z hz).deriv) hy hr
  have hlim_c : Tendsto (cBessel 2 1) (𝓝[>] 0) (𝓝 1) := by
    simpa [cFreeUV_one] using tendsto_cBessel_uv (D := 2) le_rfl (Or.inl rfl)
  have hlim_F : Tendsto F (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun y : ℝ ↦ 1 - 3 / π * y) (𝓝[>] 0) (𝓝 1) := by
      simpa using ((by fun_prop : Continuous fun y : ℝ ↦ 1 - 3 / π * y).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun y : ℝ ↦ 3 * y ^ 2 / (2 * π ^ 2) *
        (Real.log (4 * π / y) + 1 / 2 - Real.eulerMascheroniConstant)) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_pow_mul_log_div_nhdsGT_zero (k := 2) (by norm_num) (K := 4 * π) (by positivity)
        (1 / 2 - Real.eulerMascheroniConstant) (3 / (2 * π ^ 2))).congr fun _ ↦ by ring
    have h3 : Tendsto (fun y : ℝ ↦ 12 * ∑' l : ℕ, T l y) (𝓝[>] 0) (𝓝 0) := by
      let C : ℝ := (∑' l : ℕ, (1 : ℝ) / (l + 1 : ℝ) ^ 2) / (128 * π ^ 4 * 1)
      have hc : Tendsto (fun y : ℝ ↦ C * y ^ 4) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((by fun_prop : Continuous fun y : ℝ ↦ C * y ^ 4).tendsto 0).mono_left
          nhdsWithin_le_nhds
      have h0 : Tendsto (fun y : ℝ ↦ ∑' l : ℕ, T l y) (𝓝[>] 0) (𝓝 0) :=
        squeeze_zero_norm' (Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs]; exact abs_tsum_termT_shifted_le (by norm_num) y) hc
      simpa using h0.const_mul 12
    have hall : Tendsto (fun y : ℝ ↦ (1 - 3 / π * y) + 3 * y ^ 2 / (2 * π ^ 2) *
        (Real.log (4 * π / y) + 1 / 2 - Real.eulerMascheroniConstant) -
        12 * ∑' l : ℕ, T l y) (𝓝[>] 0) (𝓝 1) := by simpa using (h1.add h2).sub h3
    exact hall.congr fun y ↦ by dsimp only [F]
  have hlim_zero :
      Tendsto (fun y : ℝ ↦ cBessel 2 1 y - F y) (𝓝[>] 0) (𝓝 (cBessel 2 1 r - F r)) :=
    tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (hconst y hy).symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim_zero (by simpa using hlim_c.sub hlim_F))

/-- Exact all-`r` series formula for the `D = 2` fermionic scaling function `c_2(-1, r)`. -/
theorem cBessel_two_fermion_eq {r : ℝ} (hr : 0 < r) :
    cBessel 2 (-1) r =
      1 / 2 - 3 * r ^ 2 / (2 * π ^ 2) *
          (Real.log (π / r) + 1 / 2 - Real.eulerMascheroniConstant) +
        12 * ∑' l : ℕ, (√((l + 1 / 2 : ℝ) ^ 2 + (r / (2 * π)) ^ 2) - (l + 1 / 2 : ℝ) -
          (r / (2 * π)) ^ 2 / (2 * (l + 1 / 2 : ℝ))) := by
  rw [cBessel_two_neg_one_eq hr, cBessel_two_boson_eq hr, cBessel_two_boson_eq (by positivity)]
  let h : ℝ → ℝ := fun u ↦ √(u ^ 2 + (r / (2 * π)) ^ 2) - u - (r / (2 * π)) ^ 2 / (2 * u)
  have hs1 : Summable fun l : ℕ ↦ h (l + 1 : ℝ) := summable_termT_shifted (by norm_num) r
  have hs2 : Summable fun m : ℕ ↦ h (((m + 1 : ℕ) : ℝ) / 2) :=
    ((summable_termT_shifted (a := 1) (by norm_num) (2 * r)).mul_left (1 / 2 : ℝ)).congr
      fun m ↦ by dsimp only [h]; rw [sqrt_add_two_mul_sq r m]; push_cast; field_simp
  have hm2 : (∑' m : ℕ, (√((m + 1 : ℝ) ^ 2 + (2 * r / (2 * π)) ^ 2) - (m + 1 : ℝ) -
        (2 * r / (2 * π)) ^ 2 / (2 * (m + 1 : ℝ)))) =
      2 * ∑' m : ℕ, h (((m + 1 : ℕ) : ℝ) / 2) := by
    rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by
      dsimp only [h]; rw [sqrt_add_two_mul_sq r m]; push_cast; field_simp
  have hlog : Real.log (4 * π / (2 * r)) = Real.log (π / r) + Real.log 2 := by
    rw [show 4 * π / (2 * r) = (π / r) * 2 by ring, Real.log_mul (by positivity) two_ne_zero]
  have hlog4 : Real.log (4 * π / r) = Real.log (π / r) + 2 * Real.log 2 := by
    rw [show 4 * π / r = (π / r) * 2 ^ 2 by ring, Real.log_mul (by positivity) (by positivity),
      Real.log_pow]; push_cast; ring
  have hsum_comb :
      -12 * ∑' l : ℕ, h (l + 1 : ℝ) -
          (1 / 2 : ℝ) * (-12 * (2 * ∑' m : ℕ, h (((m + 1 : ℕ) : ℝ) / 2))) =
        12 * ∑' l : ℕ, h (l + 1 / 2 : ℝ) := by
    linarith [tsum_sub_double_half hs1 hs2]
  rw [hm2, hlog, hlog4]; linear_combination hsum_comb

/-- Sharp small-`r` asymptotic expansion for the `D = 2` boson (`s = 1`, eq. `cofr` with the
exact `-3 r / π` linear term):
`c_2(1, r) = 1 - 3 r / π + 3 r^2 / (2 π^2) (log(4 π / r) + 1 / 2 - γ_E) + O(r^4)` as `r → 0^+`. -/
theorem cBessel_two_boson_isBigO :
    (fun r : ℝ ↦ cBessel 2 1 r -
      (1 - 3 / π * r + 3 * r ^ 2 / (2 * π ^ 2) *
        (Real.log (4 * π / r) + 1 / 2 - Real.eulerMascheroniConstant)))
      =O[𝓝[>] 0] fun r : ℝ ↦ r ^ 4 := by
  let Z : ℝ := ∑' l : ℕ, (1 : ℝ) / (l + 1 : ℝ) ^ 2
  refine Asymptotics.IsBigO.of_bound (12 * (Z / (128 * π ^ 4 * 1))) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [cBessel_two_boson_eq hr, sub_sub_cancel_left, norm_neg, norm_mul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 12), Real.norm_of_nonneg (pow_nonneg hr.le 4),
    Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (abs_tsum_termT_shifted_le (by norm_num) r)
    (by norm_num)).trans_eq (by ring)

/-- Sharp small-`r` asymptotic expansion for the `D = 2` fermion (`s = -1`, eq. `cofr` with the
exact `log(π / r)` logarithm):
`c_2(-1, r) = 1 / 2 - 3 r^2 / (2 π^2) (log(π / r) + 1 / 2 - γ_E) + O(r^4)` as `r → 0^+`. -/
theorem cBessel_two_fermion_isBigO :
    (fun r : ℝ ↦ cBessel 2 (-1) r -
      (1 / 2 - 3 * r ^ 2 / (2 * π ^ 2) *
        (Real.log (π / r) + 1 / 2 - Real.eulerMascheroniConstant)))
      =O[𝓝[>] 0] fun r : ℝ ↦ r ^ 4 := by
  let Z : ℝ := ∑' l : ℕ, (1 : ℝ) / (l + 1 / 2 : ℝ) ^ 2
  refine Asymptotics.IsBigO.of_bound (12 * (Z / (128 * π ^ 4 * (1 / 2)))) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [cBessel_two_fermion_eq hr, add_sub_cancel_left, norm_mul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 12), Real.norm_of_nonneg (pow_nonneg hr.le 4),
    Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (abs_tsum_termT_shifted_le le_rfl r)
    (by norm_num)).trans_eq (by ring)

/-- Bosonic vacuum energy density in `D = 2` extracted from the `r^2` coefficient
(Section IV.B, eq. `rhovac2D` for `s = 1`). -/
theorem rhovac_two_boson_eq (m r : ℝ) :
    vacuumEnergy 2
        (3 / (2 * π ^ 2) * (Real.log (4 * π / r) + 1 / 2 - Real.eulerMascheroniConstant)) m =
      -(m ^ 2 / (4 * π)) * (Real.log (4 * π / r) + 1 / 2 - Real.eulerMascheroniConstant) := by
  rw [vacuumEnergy_apply, show (2 : ℕ) = (2 : ℝ) by norm_num, chiReal_two]
  norm_cast; field_simp [Real.pi_ne_zero]; ring

/-- Fermionic vacuum energy density in `D = 2` extracted from the `r^2` coefficient, carrying
`log(π / r)` (Section IV.B, eq. `rhovac2D` corrected for `s = -1`). -/
theorem rhovac_two_fermion_eq (m r : ℝ) :
    vacuumEnergy 2
        (-(3 / (2 * π ^ 2)) * (Real.log (π / r) + 1 / 2 - Real.eulerMascheroniConstant)) m =
      m ^ 2 / (4 * π) * (Real.log (π / r) + 1 / 2 - Real.eulerMascheroniConstant) := by
  rw [vacuumEnergy_apply, show (2 : ℕ) = (2 : ℝ) by norm_num, chiReal_two]
  norm_cast; field_simp [Real.pi_ne_zero]; ring

/-- Explicit `D = 4` Bessel `K_2` series representation of `cBessel 4 s r`
(Section IV.B, eq. `c4D`). -/
theorem cBessel_four_eq (s r : ℝ) :
    cBessel 4 s r =
      45 * r ^ 2 / π ^ 4 *
        ∑' n : ℕ, (s ^ (n + 2) / (n + 1 : ℝ) ^ 2) * Real.besselK 2 ((n + 1 : ℝ) * r) := by
  have hpi : π ^ (-(4 : ℝ) / 2) = (π ^ 2)⁻¹ := by
    rw [show -(4 : ℝ) / 2 = (-2 : ℤ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two, sq]
  rw [cBessel_apply, show ((4 : ℕ) : ℝ) = 4 by norm_num, chiReal_four, hpi]
  simp only [show (4 : ℝ) / 2 = 2 by norm_num, show ((4 : ℝ) - 2) / 2 = 1 by norm_num,
    Real.rpow_two, Real.rpow_one]
  field_simp [Real.pi_ne_zero]; ring

private lemma isBigO_rpow_six_of_cBessel_two {s : ℝ} (hs : |s| ≤ 1) {p g : ℝ → ℝ}
    (hlim : Tendsto (fun r : ℝ ↦ cBessel 4 s r - g r) (𝓝[>] 0) (𝓝 0))
    (hderiv_g : ∀ r : ℝ, 0 < r → HasDerivAt g (-(15 / (2 * π ^ 2)) * r * p r) r)
    (hbound : (fun r : ℝ ↦ cBessel 2 s r - p r) =O[𝓝[>] 0] fun r : ℝ ↦ r ^ 4) :
    (fun r : ℝ ↦ cBessel 4 s r - g r) =O[𝓝[>] 0] fun r : ℝ ↦ r ^ 6 := by
  obtain ⟨C, hC_ev⟩ := hbound.bound
  rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset] at hC_ev
  obtain ⟨R, hR, hC⟩ := hC_ev
  let C0 : ℝ := max C 0
  let M : ℝ := (15 / (2 * π ^ 2)) * C0
  let h : ℝ → ℝ := fun r ↦ cBessel 4 s r - g r
  let B : ℝ → ℝ := fun r ↦ (M / 6) * r ^ 6
  have hM : 0 ≤ M := by positivity
  have hderiv_c4 : ∀ t : ℝ, 0 < t →
      HasDerivAt (cBessel 4 s) (-(15 / (2 * π ^ 2)) * t * cBessel 2 s t) t := fun t ht ↦ by
    have hd := hasDerivAt_cBessel_add_two (D := 2) le_rfl hs ht
    push_cast at hd
    rw [chiReal_two, show (2 : ℝ) + 2 = 4 by norm_num, chiReal_four] at hd
    exact hd.congr_deriv (by field_simp [Real.pi_ne_zero]; ring)
  have hderiv_h : ∀ t ∈ Set.Ioo (0 : ℝ) R,
      HasDerivAt h (-(15 / (2 * π ^ 2)) * t * (cBessel 2 s t - p t)) t := fun t ht ↦
    ((hderiv_c4 t ht.1).sub (hderiv_g t ht.1)).congr_deriv (by ring)
  have hderiv_B : ∀ t : ℝ, HasDerivAt B (M * t ^ 5) t := fun t ↦
    ((hasDerivAt_pow 6 t).const_mul (M / 6)).congr_deriv (by ring)
  have h_abs_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) R,
      |-(15 / (2 * π ^ 2)) * t * (cBessel 2 s t - p t)| ≤ M * t ^ 5 := fun t ht ↦ by
    have ht0 : 0 < t := ht.1
    have hle : |cBessel 2 s t - p t| ≤ C * t ^ 4 := by
      have hC' : ‖cBessel 2 s t - p t‖ ≤ C * ‖t ^ 4‖ := hC ht
      rwa [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg ht0.le 4)] at hC'
    have hle0 : |cBessel 2 s t - p t| ≤ C0 * t ^ 4 :=
      hle.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg ht0.le 4))
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 15 / (2 * π ^ 2)),
      abs_of_pos ht0]
    calc (15 / (2 * π ^ 2)) * t * |cBessel 2 s t - p t|
        ≤ (15 / (2 * π ^ 2)) * t * (C0 * t ^ 4) := mul_le_mul_of_nonneg_left hle0 (by positivity)
      _ = M * t ^ 5 := by dsimp [M]; ring
  have hmono : ∀ σ : ℝ, |σ| = 1 → MonotoneOn (fun t : ℝ ↦ B t + σ * h t) (Set.Ioo 0 R) := by
    intro σ hσ
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 R)
      (fun t ht ↦
        ((hderiv_B t).fun_add ((hderiv_h t ht).const_mul σ)).continuousAt.continuousWithinAt)
      (fun t ht ↦ ((hderiv_B t).fun_add
        ((hderiv_h t (interior_subset ht)).const_mul σ)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht' : t ∈ Set.Ioo 0 R := interior_subset ht
    rw [((hderiv_B t).fun_add ((hderiv_h t ht').const_mul σ)).deriv]
    have hbd : |σ * (-(15 / (2 * π ^ 2)) * t * (cBessel 2 s t - p t))| ≤ M * t ^ 5 := by
      rw [abs_mul, hσ, one_mul]; exact h_abs_deriv t ht'
    linarith [(abs_le.mp hbd).1]
  have hB0 : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    simpa [B] using ((by dsimp [B]; fun_prop : Continuous B).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have h_pos : ∀ σ : ℝ, |σ| = 1 → ∀ r ∈ Set.Ioo (0 : ℝ) R, 0 ≤ B r + σ * h r := by
    intro σ hσ r hr
    have hlimσ : Tendsto (fun t : ℝ ↦ B t + σ * h t) (𝓝[>] 0) (𝓝 0) := by
      simpa only [add_zero, mul_zero] using hB0.add (hlim.const_mul σ)
    exact le_of_tendsto hlimσ (eventually_of_mem (Ioo_mem_nhdsGT hr.1) fun _ hδ ↦
      hmono σ hσ ⟨hδ.1, hδ.2.trans hr.2⟩ hr hδ.2.le)
  refine Asymptotics.IsBigO.of_bound (M / 6) ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hadd := h_pos 1 abs_one r hr
  have hsub := h_pos (-1) (by norm_num) r hr
  dsimp only [B, h] at hadd hsub
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hr.1.le 6)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma hasDerivAt_four_log_term (K r : ℝ) (hK : 0 < K) (hr : 0 < r) :
    HasDerivAt (fun z : ℝ ↦ 45 * z ^ 4 / (16 * π ^ 4) *
        (Real.log (K / z) + 3 / 4 - Real.eulerMascheroniConstant))
      (45 * r ^ 3 / (4 * π ^ 4) *
        (Real.log (K / r) + 1 / 2 - Real.eulerMascheroniConstant)) r := by
  have h3a : HasDerivAt (fun z : ℝ ↦ 45 * z ^ 4 / (16 * π ^ 4)) (45 * r ^ 3 / (4 * π ^ 4)) r :=
    (((hasDerivAt_pow 4 r).const_mul 45).div_const (16 * π ^ 4)).congr_deriv (by ring)
  refine ((h3a.mul (hasDerivAt_log_div_add_const K (3 / 4 - Real.eulerMascheroniConstant)
    r hK hr)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)).congr_deriv ?_
  field_simp [Real.pi_ne_zero, hr.ne']; ring

private lemma tendsto_four_poly_log (c₀ c₂ c₃ c₄ K C : ℝ) (hK : 0 < K) :
    Tendsto (fun r : ℝ ↦ c₀ + c₂ * r ^ 2 + c₃ * r ^ 3 + c₄ * r ^ 4 * (Real.log (K / r) + C))
      (𝓝[>] 0) (𝓝 c₀) := by
  have hp : Tendsto (fun r : ℝ ↦ c₀ + c₂ * r ^ 2 + c₃ * r ^ 3) (𝓝[>] 0) (𝓝 c₀) := by
    simpa using ((by fun_prop : Continuous fun r : ℝ ↦
      c₀ + c₂ * r ^ 2 + c₃ * r ^ 3).tendsto 0).mono_left nhdsWithin_le_nhds
  simpa only [add_zero] using hp.add (tendsto_pow_mul_log_div_nhdsGT_zero (k := 4)
    (by norm_num) hK C c₄)

/-- Sharp small-`r` asymptotic expansion for the `D = 4` boson (`s = 1`, eq. `c4D2` with the
exact `+15 r^3 / (2 π^3)` cubic term):
`c_4(1, r) = 1 - 15 r^2 / (4 π^2) + 15 r^3 / (2 π^3) -
45 r^4 / (16 π^4) (log(4 π / r) + 3 / 4 - γ_E) + O(r^6)` as `r → 0^+`. -/
theorem cBessel_four_boson_isBigO :
    (fun r : ℝ ↦ cBessel 4 1 r -
      (1 - 15 * r ^ 2 / (4 * π ^ 2) + 15 * r ^ 3 / (2 * π ^ 3) -
        45 * r ^ 4 / (16 * π ^ 4) *
          (Real.log (4 * π / r) + 3 / 4 - Real.eulerMascheroniConstant)))
      =O[𝓝[>] 0] fun r : ℝ ↦ r ^ 6 := by
  let p : ℝ → ℝ := fun r ↦ 1 - 3 / π * r + 3 * r ^ 2 / (2 * π ^ 2) *
    (Real.log (4 * π / r) + 1 / 2 - Real.eulerMascheroniConstant)
  let g : ℝ → ℝ := fun r ↦ 1 - 15 * r ^ 2 / (4 * π ^ 2) + 15 * r ^ 3 / (2 * π ^ 3) -
    45 * r ^ 4 / (16 * π ^ 4) * (Real.log (4 * π / r) + 3 / 4 - Real.eulerMascheroniConstant)
  have hlim_c4 : Tendsto (cBessel 4 1) (𝓝[>] 0) (𝓝 1) := by
    simpa [cFreeUV_one] using tendsto_cBessel_uv (D := 4) (by norm_num) (Or.inl rfl)
  have hlim_g : Tendsto g (𝓝[>] 0) (𝓝 1) :=
    (tendsto_four_poly_log 1 (-15 / (4 * π ^ 2)) (15 / (2 * π ^ 3)) (-45 / (16 * π ^ 4))
      (4 * π) (3 / 4 - Real.eulerMascheroniConstant) (by positivity)).congr fun _ ↦ by
      dsimp [g]; ring
  have hderiv_g : ∀ r : ℝ, 0 < r → HasDerivAt g (-(15 / (2 * π ^ 2)) * r * p r) r := fun r hr ↦ by
    have h1 := ((hasDerivAt_pow 2 r).const_mul (15 / (4 * π ^ 2))).const_sub 1
    have h2 := (hasDerivAt_pow 3 r).const_mul (15 / (2 * π ^ 3))
    refine (((h1.add h2).sub (hasDerivAt_four_log_term (4 * π) r
      (by positivity) hr)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp [g]; ring)).congr_deriv ?_
    dsimp [p]; field_simp [Real.pi_ne_zero, hr.ne']; ring
  exact isBigO_rpow_six_of_cBessel_two (s := (1 : ℝ)) (by norm_num)
    (by simpa using hlim_c4.sub hlim_g) hderiv_g cBessel_two_boson_isBigO

/-- Sharp small-`r` asymptotic expansion for the `D = 4` fermion (`s = -1`, eq. `c4D2` with the
exact `log(π / r)` logarithm):
`c_4(-1, r) = 7 / 8 - 15 r^2 / (8 π^2) +
45 r^4 / (16 π^4) (log(π / r) + 3 / 4 - γ_E) + O(r^6)` as `r → 0^+`. -/
theorem cBessel_four_fermion_isBigO :
    (fun r : ℝ ↦ cBessel 4 (-1) r -
      (7 / 8 - 15 * r ^ 2 / (8 * π ^ 2) +
        45 * r ^ 4 / (16 * π ^ 4) *
          (Real.log (π / r) + 3 / 4 - Real.eulerMascheroniConstant)))
      =O[𝓝[>] 0] fun r : ℝ ↦ r ^ 6 := by
  let p : ℝ → ℝ := fun r ↦ 1 / 2 - 3 * r ^ 2 / (2 * π ^ 2) *
    (Real.log (π / r) + 1 / 2 - Real.eulerMascheroniConstant)
  let g : ℝ → ℝ := fun r ↦ 7 / 8 - 15 * r ^ 2 / (8 * π ^ 2) +
    45 * r ^ 4 / (16 * π ^ 4) * (Real.log (π / r) + 3 / 4 - Real.eulerMascheroniConstant)
  have hlim_c4 : Tendsto (cBessel 4 (-1)) (𝓝[>] 0) (𝓝 (7 / 8 : ℝ)) := by
    have h := tendsto_cBessel_uv (D := 4) (by norm_num) (Or.inr rfl)
    rw [cFreeUV_neg_one] at h; norm_num at h; exact h
  have hlim_g : Tendsto g (𝓝[>] 0) (𝓝 (7 / 8 : ℝ)) :=
    (tendsto_four_poly_log (7 / 8) (-15 / (8 * π ^ 2)) 0 (45 / (16 * π ^ 4))
      π (3 / 4 - Real.eulerMascheroniConstant) Real.pi_pos).congr fun _ ↦ by dsimp [g]; ring
  have hderiv_g : ∀ r : ℝ, 0 < r → HasDerivAt g (-(15 / (2 * π ^ 2)) * r * p r) r := fun r hr ↦ by
    have h1 := ((hasDerivAt_pow 2 r).const_mul (15 / (8 * π ^ 2))).const_sub (7 / 8)
    refine ((h1.add (hasDerivAt_four_log_term π r Real.pi_pos hr)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp [g]; ring)).congr_deriv ?_
    dsimp [p]; field_simp [Real.pi_ne_zero, hr.ne']; ring
  exact isBigO_rpow_six_of_cBessel_two (s := (-1 : ℝ)) (by norm_num)
    (by simpa using hlim_c4.sub hlim_g) hderiv_g cBessel_two_fermion_isBigO

/-- Bosonic vacuum energy density in `D = 4` extracted from the `r^4` coefficient
(Section IV.B, eq. `rhovac4D` for `s = 1`). -/
theorem rhovac_four_boson_eq (m r : ℝ) :
    vacuumEnergy 4
        (-(45 / (16 * π ^ 4)) * (Real.log (4 * π / r) + 3 / 4 - Real.eulerMascheroniConstant)) m =
      m ^ 4 / (32 * π ^ 2) * (Real.log (4 * π / r) + 3 / 4 - Real.eulerMascheroniConstant) := by
  rw [vacuumEnergy_apply, show ((4 : ℕ) : ℝ) = 4 by norm_num, chiReal_four]
  field_simp [Real.pi_ne_zero]; ring

/-- Fermionic vacuum energy density in `D = 4` extracted from the `r^4` coefficient, carrying
`log(π / r)` (Section IV.B, eq. `rhovac4D` corrected for `s = -1`). -/
theorem rhovac_four_fermion_eq (m r : ℝ) :
    vacuumEnergy 4
        (45 / (16 * π ^ 4) * (Real.log (π / r) + 3 / 4 - Real.eulerMascheroniConstant)) m =
      -(m ^ 4 / (32 * π ^ 2)) * (Real.log (π / r) + 3 / 4 - Real.eulerMascheroniConstant) := by
  rw [vacuumEnergy_apply, show ((4 : ℕ) : ℝ) = 4 by norm_num, chiReal_four]
  field_simp [Real.pi_ne_zero]; ring

/-- Comparison between the regularized `D = 2` vacuum energy density and the logarithmic term
`s m^2 / (4 π) log(2 k_c / m)` of `naiveCutoffRadial 1` under `k_c ↦ 2 / β` (`r = m β`,
Section IV.B Remark): both `s = ±1` flip the sign of the `log(4 / r)` term up to an additive
constant. -/
theorem rhovac_two_cutoff_log_opposite (s : ℝ) {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) :
    let r : ℝ := m * β
    s * (m ^ 2 / (4 * π) * Real.log (2 * (2 / β) / m)) =
        s * (m ^ 2 / (4 * π) * Real.log (4 / r)) ∧
      vacuumEnergy 2
          (3 / (2 * π ^ 2) * (Real.log (4 * π / r) + 1 / 2 - Real.eulerMascheroniConstant)) m =
        -(1 * (m ^ 2 / (4 * π) * Real.log (4 / r))) -
          m ^ 2 / (4 * π) * (Real.log π + 1 / 2 - Real.eulerMascheroniConstant) ∧
      vacuumEnergy 2
          (-(3 / (2 * π ^ 2)) * (Real.log (π / r) + 1 / 2 - Real.eulerMascheroniConstant)) m =
        -((-1 : ℝ) * (m ^ 2 / (4 * π) * Real.log (4 / r))) +
          m ^ 2 / (4 * π) * (Real.log (π / 4) + 1 / 2 - Real.eulerMascheroniConstant) := by
  intro r
  have hr : 0 < r := mul_pos hm hβ
  have hlog_eq : 2 * (2 / β) / m = 4 / r := by dsimp [r]; field_simp [hm.ne', hβ.ne']; norm_num
  have hlog4pi : Real.log (4 * π / r) = Real.log (4 / r) + Real.log π := by
    rw [show 4 * π / r = (4 / r) * π by ring, Real.log_mul (by positivity) Real.pi_pos.ne']
  have hlogpi : Real.log (π / r) = Real.log (4 / r) + Real.log (π / 4) := by
    rw [show π / r = (4 / r) * (π / 4) by ring, Real.log_mul (by positivity) (by positivity)]
  refine ⟨by rw [hlog_eq], ?_, ?_⟩
  · rw [rhovac_two_boson_eq, hlog4pi]; ring
  · rw [rhovac_two_fermion_eq, hlogpi]; ring

/-- Comparison between the regularized `D = 4` vacuum energy density and the logarithmic term
`-s m^4 / (32 π^2) log(2 k_c / m)` of `naiveCutoffRadial 3` under `k_c ↦ 2 / β` (`r = m β`,
Section IV.B Remark): both `s = ±1` flip the sign of the `log(4 / r)` term up to an additive
constant. -/
theorem rhovac_four_cutoff_log_opposite (s : ℝ) {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) :
    let r : ℝ := m * β
    s * (-(m ^ 4 / (32 * π ^ 2) * Real.log (2 * (2 / β) / m))) =
        s * (-(m ^ 4 / (32 * π ^ 2) * Real.log (4 / r))) ∧
      vacuumEnergy 4
          (-(45 / (16 * π ^ 4)) * (Real.log (4 * π / r) + 3 / 4 - Real.eulerMascheroniConstant))
          m =
        -(1 * (-(m ^ 4 / (32 * π ^ 2) * Real.log (4 / r)))) +
          m ^ 4 / (32 * π ^ 2) * (Real.log π + 3 / 4 - Real.eulerMascheroniConstant) ∧
      vacuumEnergy 4
          (45 / (16 * π ^ 4) * (Real.log (π / r) + 3 / 4 - Real.eulerMascheroniConstant)) m =
        -((-1 : ℝ) * (-(m ^ 4 / (32 * π ^ 2) * Real.log (4 / r)))) -
          m ^ 4 / (32 * π ^ 2) * (Real.log (π / 4) + 3 / 4 - Real.eulerMascheroniConstant) := by
  intro r
  have hr : 0 < r := mul_pos hm hβ
  have hlog_eq : 2 * (2 / β) / m = 4 / r := by dsimp [r]; field_simp [hm.ne', hβ.ne']; norm_num
  have hlog4pi : Real.log (4 * π / r) = Real.log (4 / r) + Real.log π := by
    rw [show 4 * π / r = (4 / r) * π by ring, Real.log_mul (by positivity) Real.pi_pos.ne']
  have hlogpi : Real.log (π / r) = Real.log (4 / r) + Real.log (π / 4) := by
    rw [show π / r = (4 / r) * (π / 4) by ring, Real.log_mul (by positivity) (by positivity)]
  refine ⟨by rw [hlog_eq], ?_, ?_⟩
  · rw [rhovac_four_boson_eq, hlog4pi]; ring
  · rw [rhovac_four_fermion_eq, hlogpi]; ring

end Papers.arxiv_2404_02350
