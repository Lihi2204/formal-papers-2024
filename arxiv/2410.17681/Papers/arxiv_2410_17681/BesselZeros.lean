module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan L. Acosta Babb, "A partial converse to
   the Riemann--Lebesgue lemma for Bessel--Fourier series of order zero", arXiv:2410.17681 (v1),
   https://arxiv.org/abs/2410.17681. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero

import PaperLib.Analysis.SpecialFunctions.BesselIntegral
import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Positive Zeros `j_m`, McMahon Asymptotics, and Critical Values `J_1(j_m)`

Formalization of order-zero Bessel zero bounds, McMahon asymptotics, and `J_1(j_m)` bounds from
`bg.tex`, `KMbounds.tex`, `sdthm.tex`, and `conc.tex` of Acosta Babb (`arXiv:2410.17681v1`), proved
under standard Lean axioms via Prüfer-angle and Sonin-energy methods.

## Main declarations (`Papers.arxiv_2410_17681`)

* `pi_mul_sub_pi_div_four_lt_besselJZero`, `natCast_lt_besselJZero`, `besselJZero_le_mul`,
  `exists_besselJZero_sub_linear_le`, `exists_besselJZero_succ_sub_sub_pi_le`: zero bounds and
  McMahon asymptotics (`\label{lem:zeros}`, `KMbounds.tex`).
* `exists_abs_besselJ_one_besselJZero_le`, `exists_le_abs_besselJ_one_besselJZero`,
  `besselJ_one_besselJZero_alternating`, `abs_besselJ_one_besselJZero_lt_of_lt`: two-sided
  bounds, alternating signs, and strict modulus decrease for `J_1(j_m)` (`\label{eqn:jmJ1jmasym}`,
  `bg.tex`, `sdthm.tex`, `conc.tex`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_17681

open Filter Set MeasureTheory Real
open scoped Topology Real

/-! ### Positive zeros `j_m`, McMahon asymptotics, and `J_1(j_m)` bounds -/

private def prueferU (x : ℝ) : ℝ := sqrt x * besselJ 0 x
private def prueferU' (x : ℝ) : ℝ := 1 / (2 * sqrt x) * besselJ 0 x - sqrt x * besselJ 1 x
private def prueferE (x : ℝ) : ℝ := prueferU x ^ 2 + prueferU' x ^ 2
private def prueferR (x : ℝ) : ℝ := sqrt (prueferE x)
private def prueferPhi (x : ℝ) : ℝ := 1 + prueferU x ^ 2 / (4 * x ^ 2 * prueferE x)
private def prueferTheta (x : ℝ) : ℝ := π + ∫ t in (besselJZero 1)..x, prueferPhi t

private lemma mem_Ioi_of_mem_uIcc {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ uIcc a b) :
    0 < t := lt_of_lt_of_le (lt_min ha hb) ht.1

private lemma hasDerivAt_prueferU {x : ℝ} (hx : 0 < x) :
    HasDerivAt prueferU (prueferU' x) x := by
  have hJ0 : DifferentiableAt ℝ (besselJ 0) x := by
    simpa using (analyticAt_besselJ_natCast 0 x).differentiableAt
  refine ((hasDerivAt_sqrt hx.ne').fun_mul hJ0.hasDerivAt).congr_deriv ?_
  dsimp only [prueferU']; rw [deriv_besselJ_zero]; ring

private lemma hasDerivAt_prueferU' {x : ℝ} (hx : 0 < x) :
    HasDerivAt prueferU' (-(1 + 1 / (4 * x ^ 2)) * prueferU x) x := by
  have hs : sqrt x ≠ 0 := (sqrt_pos.mpr hx).ne'
  have hJ0 : DifferentiableAt ℝ (besselJ 0) x := by
    simpa using (analyticAt_besselJ_natCast 0 x).differentiableAt
  have hJ1 : DifferentiableAt ℝ (besselJ 1) x := by
    simpa using (analyticAt_besselJ_natCast 1 x).differentiableAt
  have hd_inv : HasDerivAt (fun y : ℝ ↦ 1 / (2 * sqrt y)) (-(1 / (4 * x * sqrt x))) x := by
    refine ((((hasDerivAt_sqrt hx.ne').const_mul 2).inv (mul_ne_zero two_ne_zero hs)
      ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ one_div (2 * sqrt y))).congr_deriv ?_
    field_simp [hx.ne', hs]; rw [sq_sqrt hx.le]; ring
  have h1 := (hd_inv.fun_mul hJ0.hasDerivAt).congr_deriv (by rw [deriv_besselJ_zero])
  have h2 := (hasDerivAt_sqrt hx.ne').fun_mul hJ1.hasDerivAt
  have hd1_eq : deriv (besselJ 1) x = besselJ 0 x - besselJ 1 x / x := by
    have hmul := (hasDerivAt_mul_besselJ_one x).unique ((hasDerivAt_id' x).fun_mul hJ1.hasDerivAt)
    field_simp [hx.ne']; linarith
  refine (h1.fun_sub h2).congr_deriv ?_
  dsimp only [prueferU]; rw [hd1_eq]; field_simp [hx.ne', hs]; rw [sq_sqrt hx.le]; ring

private lemma prueferE_pos {x : ℝ} (hx : 0 < x) : 0 < prueferE x := by
  by_contra! hle
  have hE_eq : prueferU x ^ 2 + prueferU' x ^ 2 ≤ 0 := hle
  have hU : prueferU x = 0 :=
    sq_eq_zero_iff.mp (by linarith [sq_nonneg (prueferU x), sq_nonneg (prueferU' x)])
  have hU' : prueferU' x = 0 :=
    sq_eq_zero_iff.mp (by linarith [sq_nonneg (prueferU x), sq_nonneg (prueferU' x)])
  have hs : sqrt x ≠ 0 := (sqrt_pos.mpr hx).ne'
  have hJ0 : besselJ 0 x = 0 := (mul_eq_zero.mp hU).resolve_left hs
  have hJ1 : besselJ 1 x = 0 := by
    dsimp only [prueferU'] at hU'; rw [hJ0, mul_zero, zero_sub, neg_eq_zero] at hU'
    exact (mul_eq_zero.mp hU').resolve_left hs
  have hne := deriv_besselJ_zero_ne_zero_of_eq_zero hx hJ0
  rw [deriv_besselJ_zero, hJ1, neg_zero] at hne; exact hne rfl

private lemma hasDerivAt_prueferE {x : ℝ} (hx : 0 < x) :
    HasDerivAt prueferE (-prueferU x * prueferU' x / (2 * x ^ 2)) x :=
  (((hasDerivAt_prueferU hx).pow 2).fun_add ((hasDerivAt_prueferU' hx).pow 2)).congr_deriv
    (by field_simp [hx.ne']; ring)

private lemma prueferR_pos {x : ℝ} (hx : 0 < x) : 0 < prueferR x := sqrt_pos.mpr (prueferE_pos hx)

private lemma hasDerivAt_prueferR {x : ℝ} (hx : 0 < x) :
    HasDerivAt prueferR (-prueferU x * prueferU' x / (4 * x ^ 2 * prueferR x)) x :=
  ((hasDerivAt_prueferE hx).sqrt (prueferE_pos hx).ne').congr_deriv
    (by dsimp only [prueferR]; field_simp [hx.ne', (prueferR_pos hx).ne']; ring)

private lemma continuousOn_prueferPhi : ContinuousOn prueferPhi (Ioi 0) := by
  have hU : ContinuousOn prueferU (Ioi 0) :=
    fun _ hx ↦ (hasDerivAt_prueferU hx).continuousAt.continuousWithinAt
  have hE : ContinuousOn prueferE (Ioi 0) :=
    fun _ hx ↦ (hasDerivAt_prueferE hx).continuousAt.continuousWithinAt
  exact continuousOn_const.add <| ContinuousOn.div (hU.pow 2)
    ((continuousOn_const.mul (continuousOn_id.pow 2)).mul hE)
    fun _ (hx : 0 < _) ↦ mul_ne_zero (by positivity) (prueferE_pos hx).ne'

private lemma hasDerivAt_prueferTheta {x : ℝ} (hx : 0 < x) :
    HasDerivAt prueferTheta (prueferPhi x) x := by
  have hint : IntervalIntegrable prueferPhi volume (besselJZero 1) x :=
    (continuousOn_prueferPhi.mono fun _ ht ↦
      mem_Ioi_of_mem_uIcc (besselJZero_pos le_rfl) hx ht).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter prueferPhi (𝓝 x) :=
    ⟨Ioi 0, isOpen_Ioi.mem_nhds hx, continuousOn_prueferPhi.aestronglyMeasurable measurableSet_Ioi⟩
  exact (intervalIntegral.integral_hasDerivAt_right hint hmeas
    (continuousOn_prueferPhi.continuousAt (isOpen_Ioi.mem_nhds hx))).const_add π

private lemma besselJ_one_besselJZero_one_pos : 0 < besselJ 1 (besselJZero 1) := by
  have hj1_lt : besselJZero 1 < 5 / 2 :=
    besselJOrderZero_zero_one_eq_besselJZero ▸ besselJOrderZero_zero_one_lt_five_div_two
  have h52_lt : (5 / 2 : ℝ) < besselJOrderZero 1 1 :=
    lt_trans (by
      rw [show (5 / 2 : ℝ) = 2 * (5 / 4) by norm_num, mul_lt_mul_iff_right₀ two_pos,
        lt_sqrt (by norm_num)]; norm_num)
      (two_mul_sqrt_lt_besselJOrderZero_one (ν := 1) (by norm_num))
  exact besselJ_pos_of_pos_of_lt_first_zero (ν := 1) (by norm_num)
    (besselJZero_pos le_rfl) (hj1_lt.trans h52_lt)

private lemma pruefer_rotation {x : ℝ} (hx : 0 < x) :
    prueferU x = prueferR x * sin (prueferTheta x) ∧
      prueferU' x = prueferR x * cos (prueferTheta x) := by
  let D : ℝ → ℝ := fun t ↦
    (prueferU t / prueferR t - sin (prueferTheta t)) ^ 2 +
      (prueferU' t / prueferR t - cos (prueferTheta t)) ^ 2
  have hD_deriv : ∀ t ∈ uIcc (besselJZero 1) x, HasDerivAt D 0 t := fun t ht ↦ by
    have ht0 : 0 < t := mem_Ioi_of_mem_uIcc (besselJZero_pos le_rfl) hx ht
    have hRt : prueferR t ≠ 0 := (prueferR_pos ht0).ne'
    have hEt : prueferE t = prueferR t ^ 2 := (sq_sqrt (prueferE_pos ht0).le).symm
    have hR2 : prueferU t ^ 2 + prueferU' t ^ 2 = prueferR t ^ 2 := hEt
    have h1 : HasDerivAt (fun y ↦ prueferU y / prueferR y)
        (prueferPhi t * (prueferU' t / prueferR t)) t := by
      refine ((hasDerivAt_prueferU ht0).fun_div (hasDerivAt_prueferR ht0) hRt).congr_deriv ?_
      dsimp only [prueferPhi]; rw [hEt]; field_simp [ht0.ne', hRt]; ring
    have h2 : HasDerivAt (fun y ↦ prueferU' y / prueferR y)
        (-prueferPhi t * (prueferU t / prueferR t)) t := by
      refine ((hasDerivAt_prueferU' ht0).fun_div (hasDerivAt_prueferR ht0) hRt).congr_deriv ?_
      dsimp only [prueferPhi]; rw [hEt]; field_simp [ht0.ne', hRt]
      linear_combination (prueferU t) * hR2
    have hsin : HasDerivAt (fun y ↦ sin (prueferTheta y))
        (prueferPhi t * cos (prueferTheta t)) t :=
      ((hasDerivAt_prueferTheta ht0).sin).congr_deriv (mul_comm _ _)
    have hcos : HasDerivAt (fun y ↦ cos (prueferTheta y))
        (-prueferPhi t * sin (prueferTheta t)) t :=
      ((hasDerivAt_prueferTheta ht0).cos).congr_deriv (by ring)
    exact (((h1.fun_sub hsin).pow 2).fun_add ((h2.fun_sub hcos).pow 2)).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hD_deriv
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume (besselJZero 1) x)
  rw [intervalIntegral.integral_zero] at hftc
  have hj1 : D (besselJZero 1) = 0 := by
    have hU0 : prueferU (besselJZero 1) = 0 := by
      dsimp only [prueferU]; rw [besselJ_besselJZero le_rfl, mul_zero]
    have hU'_neg : prueferU' (besselJZero 1) < 0 := by
      dsimp only [prueferU']; rw [besselJ_besselJZero le_rfl, mul_zero, zero_sub]
      exact neg_neg_iff_pos.mpr
        (mul_pos (sqrt_pos.mpr (besselJZero_pos le_rfl)) besselJ_one_besselJZero_one_pos)
    have hR_eq : prueferR (besselJZero 1) = -prueferU' (besselJZero 1) := by
      rw [prueferR, prueferE, hU0, zero_pow two_ne_zero, zero_add,
        sqrt_sq_eq_abs, abs_of_neg hU'_neg]
    dsimp only [D]
    rw [hU0, zero_div, show prueferTheta (besselJZero 1) = π by simp [prueferTheta], sin_pi,
      sub_zero, zero_pow two_ne_zero, zero_add, hR_eq, div_neg_eq_neg_div, div_self hU'_neg.ne,
      cos_pi, sub_self, zero_pow two_ne_zero]
  have hDx : D x = 0 := by linarith
  have hR_ne : prueferR x ≠ 0 := (prueferR_pos hx).ne'
  have ha : prueferU x / prueferR x = sin (prueferTheta x) :=
    sub_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      nlinarith [sq_nonneg (prueferU x / prueferR x - sin (prueferTheta x)),
        sq_nonneg (prueferU' x / prueferR x - cos (prueferTheta x))]
  have hb : prueferU' x / prueferR x = cos (prueferTheta x) :=
    sub_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      nlinarith [sq_nonneg (prueferU x / prueferR x - sin (prueferTheta x)),
        sq_nonneg (prueferU' x / prueferR x - cos (prueferTheta x))]
  exact ⟨(div_eq_iff hR_ne).mp ha |>.trans (mul_comm _ _),
    (div_eq_iff hR_ne).mp hb |>.trans (mul_comm _ _)⟩

private lemma prueferTheta_strictMono : StrictMonoOn prueferTheta (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx ↦ (hasDerivAt_prueferTheta hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_prueferTheta hx).deriv]
  dsimp only [prueferPhi]
  linarith [div_nonneg (sq_nonneg (prueferU x))
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * x ^ 2) (prueferE_pos hx).le)]

private lemma prueferTheta_besselJZero {m : ℕ} (hm : 1 ≤ m) :
    prueferTheta (besselJZero m) = m * π := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm; rw [add_comm 1 k]
  induction k with
  | zero => simp [prueferTheta]
  | succ k hk_eq =>
    have hkm : 1 ≤ k + 1 := Nat.succ_pos k
    have hkm2 : 1 ≤ k + 1 + 1 := by omega
    have hlt_j : besselJZero (k + 1) < besselJZero (k + 1 + 1) :=
      strictMono_besselJZero (Nat.lt_succ_self (k + 1))
    have hlt_θ : prueferTheta (besselJZero (k + 1)) < prueferTheta (besselJZero (k + 1 + 1)) :=
      prueferTheta_strictMono (besselJZero_pos hkm) (besselJZero_pos hkm2) hlt_j
    have hsin0 : sin (prueferTheta (besselJZero (k + 1 + 1))) = 0 := by
      have hU0 : prueferU (besselJZero (k + 1 + 1)) = 0 := by
        dsimp only [prueferU]; rw [besselJ_besselJZero hkm2, mul_zero]
      rw [(pruefer_rotation (besselJZero_pos hkm2)).1] at hU0
      exact (mul_eq_zero.mp hU0).resolve_left (prueferR_pos (besselJZero_pos hkm2)).ne'
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin0
    have hn_gt : ((k + 1 : ℕ) : ℝ) < (n : ℝ) :=
      (mul_lt_mul_iff_left₀ pi_pos).mp (by rw [← hk_eq, hn]; exact hlt_θ)
    have hn_int_gt : (k + 1 : ℤ) < n := by exact_mod_cast hn_gt
    have hn_ge : ((k + 1 + 1 : ℕ) : ℝ) * π ≤ prueferTheta (besselJZero (k + 1 + 1)) := by
      rw [← hn]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show (k + 1 + 1 : ℤ) ≤ n by omega)) pi_pos.le
    rcases eq_or_lt_of_le hn_ge with h_eq | h_lt
    · exact h_eq.symm
    · exfalso
      have hcont : ContinuousOn prueferTheta
          (Icc (besselJZero (k + 1)) (besselJZero (k + 1 + 1))) :=
        fun x hx ↦ (hasDerivAt_prueferTheta
          ((besselJZero_pos hkm).trans_le hx.1)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hcθ⟩ := intermediate_value_Ioo hlt_j.le hcont
        ⟨by rw [hk_eq]; push_cast; linarith [pi_pos], h_lt⟩
      have hc_pos : 0 < c := (besselJZero_pos hkm).trans hc.1
      have hcU : prueferU c = 0 := by
        rw [(pruefer_rotation hc_pos).1, hcθ, sin_nat_mul_pi, mul_zero]
      have hcJ0 : besselJ 0 c = 0 := (mul_eq_zero.mp hcU).resolve_left (sqrt_pos.mpr hc_pos).ne'
      obtain ⟨r, _, rfl⟩ := (besselJ_zero_eq_zero_iff_exists_besselJZero hc_pos).mp hcJ0
      have hr1 := strictMono_besselJZero.lt_iff_lt.mp hc.1
      have hr2 := strictMono_besselJZero.lt_iff_lt.mp hc.2
      omega

private lemma tendsto_sqrt_mul_besselJ_one_sub :
    Tendsto (fun x : ℝ ↦ sqrt x * besselJ 1 x - sqrt (2 / π) * sin (x - π / 4)) atTop (𝓝 0) := by
  obtain ⟨C₁, _, hbd⟩ := exists_abs_besselJ_sub_hankelCosApprox_le (ν := 1) (by norm_num) 1
  have hlim : Tendsto (fun x : ℝ ↦ C₁ * x ^ (-(2 : ℝ)) + sqrt (2 / π) * (3 / 8) * x⁻¹)
      atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).const_mul C₁).add
      (tendsto_inv_atTop_zero.const_mul (sqrt (2 / π) * (3 / 8)))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hcos_eq : hankelCosApprox 1 1 x = sqrt (2 / π) * sin (x - π / 4) / sqrt x +
      sqrt (2 / π) * cos (x - π / 4) * (3 / 8 * x⁻¹) / sqrt x := by
    rw [hankelCosApprox_def, hankelPhase_def, hankelEvenPoly_def, hankelOddPoly_def,
      Finset.sum_range_one, Finset.sum_range_one]
    simp only [one_mul, mul_zero, pow_zero, hankelCoeff_zero, inv_one,
      mul_one, zero_add, pow_one, hankelCoeff_one]
    rw [show x - π / 2 - π / 4 = (x - π / 4) - π / 2 by ring, cos_sub_pi_div_two,
      sin_sub_pi_div_two, show 2 / (π * x) = (2 / π) / x by ring, sqrt_div (by positivity)]
    norm_num; ring
  have hdiff : sqrt x * besselJ 1 x - sqrt (2 / π) * sin (x - π / 4) =
      sqrt x * (besselJ 1 x - hankelCosApprox 1 1 x) +
        sqrt (2 / π) * cos (x - π / 4) * (3 / 8 * x⁻¹) := by
    rw [hcos_eq]; field_simp [(sqrt_pos.mpr hx0).ne']; ring
  have hbd' := hbd x hx; norm_num at hbd'
  have h1 : |sqrt x * (besselJ 1 x - hankelCosApprox 1 1 x)| ≤ C₁ * x ^ (-(2 : ℝ)) := by
    rw [abs_mul, abs_of_pos (sqrt_pos.mpr hx0)]
    exact (mul_le_mul_of_nonneg_left hbd' (sqrt_nonneg x)).trans_eq
      (by rw [sqrt_eq_rpow, mul_left_comm, ← rpow_add hx0]; norm_num)
  have h2 : |sqrt (2 / π) * cos (x - π / 4) * (3 / 8 * x⁻¹)| ≤
      sqrt (2 / π) * (3 / 8) * x⁻¹ := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _),
      abs_of_pos (by positivity : 0 < 3 / 8 * x⁻¹)]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (sqrt_nonneg _)) (by positivity)).trans_eq
      (by ring)
  rw [Real.norm_eq_abs, hdiff]; exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma tendsto_prueferU_sub :
    Tendsto (fun x : ℝ ↦ prueferU x - sqrt (2 / π) * cos (x - π / 4)) atTop (𝓝 0) := by
  obtain ⟨C₁, _, hbd⟩ := exists_abs_besselJ_sub_hankelCosApprox_le (ν := 0) (by norm_num) 1
  have hlim : Tendsto (fun x : ℝ ↦ C₁ * x ^ (-(2 : ℝ)) + sqrt (2 / π) / 8 * x⁻¹)
      atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).const_mul C₁).add
      (tendsto_inv_atTop_zero.const_mul (sqrt (2 / π) / 8))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hcos_eq : hankelCosApprox 0 1 x = sqrt (2 / π) * cos (x - π / 4) / sqrt x +
      sqrt (2 / π) * sin (x - π / 4) / (8 * x * sqrt x) := by
    rw [hankelCosApprox_def, hankelPhase_def, hankelEvenPoly_def, hankelOddPoly_def,
      Finset.sum_range_one, Finset.sum_range_one]
    simp only [zero_mul, mul_zero, pow_zero, hankelCoeff_zero, one_mul, inv_one,
      mul_one, zero_add, pow_one, hankelCoeff_one, zero_pow two_ne_zero, zero_div, sub_zero]
    rw [show 2 / (π * x) = (2 / π) / x by ring, sqrt_div (by positivity)]; ring
  have hdiff : prueferU x - sqrt (2 / π) * cos (x - π / 4) =
      sqrt x * (besselJ 0 x - hankelCosApprox 0 1 x) +
        sqrt (2 / π) * sin (x - π / 4) / (8 * x) := by
    dsimp only [prueferU]; rw [hcos_eq]; field_simp [(sqrt_pos.mpr hx0).ne']; ring
  have hbd' := hbd x hx; norm_num at hbd'
  have h1 : |sqrt x * (besselJ 0 x - hankelCosApprox 0 1 x)| ≤ C₁ * x ^ (-(2 : ℝ)) := by
    rw [abs_mul, abs_of_pos (sqrt_pos.mpr hx0)]
    exact (mul_le_mul_of_nonneg_left hbd' (sqrt_nonneg x)).trans_eq
      (by rw [sqrt_eq_rpow, mul_left_comm, ← rpow_add hx0]; norm_num)
  have h2 : |sqrt (2 / π) * sin (x - π / 4) / (8 * x)| ≤ sqrt (2 / π) / 8 * x⁻¹ := by
    rw [abs_div, abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_of_pos (by positivity : 0 < 8 * x)]
    exact (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (sqrt_nonneg _) (abs_sin_le_one _)) (by positivity)).trans_eq
      (by ring)
  rw [Real.norm_eq_abs, hdiff]; exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma tendsto_prueferU'_sub :
    Tendsto (fun x : ℝ ↦ prueferU' x + sqrt (2 / π) * sin (x - π / 4)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ 1 / (2 * sqrt x) * besselJ 0 x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x : ℝ ↦ (2 * sqrt x)⁻¹) ?_
      (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.const_mul_atTop two_pos))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_mul, one_div, abs_of_pos (inv_pos.mpr (by positivity))]
    exact mul_le_of_le_one_right (by positivity) (by simpa using abs_besselJ_natCast_le_one 0 x)
  have heq : (fun x : ℝ ↦ prueferU' x + sqrt (2 / π) * sin (x - π / 4)) =
      fun x ↦ 1 / (2 * sqrt x) * besselJ 0 x -
        (sqrt x * besselJ 1 x - sqrt (2 / π) * sin (x - π / 4)) := by
    ext x; dsimp only [prueferU']; ring
  rw [heq]; simpa using h0.sub tendsto_sqrt_mul_besselJ_one_sub

private lemma tendsto_prueferE_atTop : Tendsto prueferE atTop (𝓝 (2 / π)) := by
  let e1 : ℝ → ℝ := fun x ↦ prueferU x - sqrt (2 / π) * cos (x - π / 4)
  let e2 : ℝ → ℝ := fun x ↦ prueferU' x + sqrt (2 / π) * sin (x - π / 4)
  have hbound : ∀ x : ℝ, |prueferE x - 2 / π| ≤
      |e1 x| * (|e1 x| + 2 * sqrt (2 / π)) + |e2 x| * (|e2 x| + 2 * sqrt (2 / π)) := fun x ↦ by
    set c := sqrt (2 / π) * cos (x - π / 4)
    set s := -sqrt (2 / π) * sin (x - π / 4)
    have hcs : c ^ 2 + s ^ 2 = 2 / π := by
      calc (sqrt (2 / π) * cos (x - π / 4)) ^ 2 + (-sqrt (2 / π) * sin (x - π / 4)) ^ 2
          = sqrt (2 / π) ^ 2 * (cos (x - π / 4) ^ 2 + sin (x - π / 4) ^ 2) := by ring
        _ = 2 / π := by rw [cos_sq_add_sin_sq, mul_one, sq_sqrt (by positivity)]
    have hc_le : |c| ≤ sqrt (2 / π) := by
      dsimp only [c]; rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_cos_le_one _)
    have hs_le : |s| ≤ sqrt (2 / π) := by
      dsimp only [s]; rw [abs_mul, abs_neg, abs_of_nonneg (sqrt_nonneg _)]
      exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_sin_le_one _)
    have hdiff : prueferE x - 2 / π = e1 x * (e1 x + 2 * c) + e2 x * (e2 x + 2 * s) := by
      have he1 : prueferU x = e1 x + c := by dsimp only [e1, c]; ring
      have he2 : prueferU' x = e2 x + s := by dsimp only [e2, s]; ring
      rw [prueferE, he1, he2]; linear_combination hcs
    have hA : |e1 x * (e1 x + 2 * c)| ≤ |e1 x| * (|e1 x| + 2 * sqrt (2 / π)) := by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_two]; linarith)
    have hB : |e2 x * (e2 x + 2 * s)| ≤ |e2 x| * (|e2 x| + 2 * sqrt (2 / π)) := by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_two]; linarith)
    rw [hdiff]; exact (abs_add_le _ _).trans (add_le_add hA hB)
  have he1_lim : Tendsto (fun x ↦ |e1 x| * (|e1 x| + 2 * sqrt (2 / π))) atTop (𝓝 0) := by
    simpa only [e1, abs_zero, zero_add, zero_mul] using tendsto_prueferU_sub.abs.mul
      (tendsto_prueferU_sub.abs.add (tendsto_const_nhds (x := 2 * sqrt (2 / π))))
  have he2_lim : Tendsto (fun x ↦ |e2 x| * (|e2 x| + 2 * sqrt (2 / π))) atTop (𝓝 0) := by
    simpa only [e2, abs_zero, zero_add, zero_mul] using tendsto_prueferU'_sub.abs.mul
      (tendsto_prueferU'_sub.abs.add (tendsto_const_nhds (x := 2 * sqrt (2 / π))))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun x ↦ by simpa only [Real.norm_eq_abs] using hbound x)
    (by simpa only [add_zero] using he1_lim.add he2_lim)

private lemma integrableOn_pruefer_rem {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ sin (prueferTheta t) ^ 2 / (4 * t ^ 2)) (Ioi x) := by
  have hinv2 : IntegrableOn (fun t : ℝ ↦ (4 : ℝ)⁻¹ * t ^ (-2 : ℝ)) (Ioi x) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hx).const_mul _
  refine hinv2.mono' ?_ ?_
  · have hθ_cont : ContinuousOn prueferTheta (Ioi x) := fun t (ht : x < t) ↦
      (hasDerivAt_prueferTheta (hx.trans ht)).continuousAt.continuousWithinAt
    refine (ContinuousOn.div ((continuous_sin.comp_continuousOn hθ_cont).pow 2) (by fun_prop)
      fun t (ht : x < t) ↦ mul_ne_zero four_ne_zero (pow_ne_zero 2 (hx.trans ht).ne')
      ).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x < t)
    have ht0 : 0 < t := hx.trans ht
    have hden : 0 < 4 * t ^ 2 := by positivity
    rw [norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos hden,
      show (4 : ℝ)⁻¹ * t ^ (-2 : ℝ) = 1 / (4 * t ^ 2) by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg ht0.le, rpow_natCast]; ring]
    exact div_le_div_of_nonneg_right (sin_sq_le_one _) hden.le

private lemma setIntegral_pruefer_rem_le {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi x, sin (prueferTheta t) ^ 2 / (4 * t ^ 2) ≤ 1 / (4 * x) := by
  have hinv2 : ∫ t in Ioi x, (4 : ℝ)⁻¹ * t ^ (-2 : ℝ) = 1 / (4 * x) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hx,
      show (-2 : ℝ) + 1 = -1 by norm_num, rpow_neg_one]; field_simp [hx.ne']
  refine (setIntegral_mono_on (integrableOn_pruefer_rem hx)
    ((integrableOn_Ioi_rpow_of_lt (by norm_num) hx).const_mul _) measurableSet_Ioi
    fun t (ht : x < t) ↦ ?_).trans_eq hinv2
  have ht0 : 0 < t := hx.trans ht
  rw [show (4 : ℝ)⁻¹ * t ^ (-2 : ℝ) = 1 / (4 * t ^ 2) by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg ht0.le, rpow_natCast]; ring]
  exact div_le_div_of_nonneg_right (sin_sq_le_one _) (by positivity)

private lemma prueferTheta_sub_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (prueferTheta b - b) - (prueferTheta a - a) =
      ∫ t in a..b, sin (prueferTheta t) ^ 2 / (4 * t ^ 2) := by
  have hθ_cont : ContinuousOn prueferTheta (uIcc a b) := fun t ht ↦
    (hasDerivAt_prueferTheta (mem_Ioi_of_mem_uIcc ha hb ht)).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun t : ℝ ↦ sin (prueferTheta t) ^ 2 / (4 * t ^ 2)) (uIcc a b) :=
    ContinuousOn.div ((continuous_sin.comp_continuousOn hθ_cont).pow 2) (by fun_prop)
      fun t ht ↦ mul_ne_zero four_ne_zero (pow_ne_zero 2 (mem_Ioi_of_mem_uIcc ha hb ht).ne')
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun y : ℝ ↦ prueferTheta y - y) (sin (prueferTheta t) ^ 2 / (4 * t ^ 2)) t :=
    fun t ht ↦ by
      have ht0 : 0 < t := mem_Ioi_of_mem_uIcc ha hb ht
      refine ((hasDerivAt_prueferTheta ht0).sub (hasDerivAt_id' t)).congr_deriv ?_
      dsimp only [prueferPhi]
      rw [(pruefer_rotation ht0).1, mul_pow, prueferR, sq_sqrt (prueferE_pos ht0).le]
      field_simp [ht0.ne', (prueferE_pos ht0).ne']; ring
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable).symm

private lemma prueferTheta_sub_id_limit :
    ∀ x : ℝ, 0 < x →
      0 < π / 4 - (prueferTheta x - x) ∧
        π / 4 - (prueferTheta x - x) ≤ 1 / (4 * x) := by
  set j₁ := besselJZero 1
  have hj₁ : 0 < j₁ := besselJZero_pos le_rfl
  set L : ℝ := (prueferTheta j₁ - j₁) + ∫ t in Ioi j₁, sin (prueferTheta t) ^ 2 / (4 * t ^ 2)
  have hdiff_eq : ∀ x : ℝ, 0 < x →
      L - (prueferTheta x - x) =
        ∫ t in Ioi x, sin (prueferTheta t) ^ 2 / (4 * t ^ 2) := fun x hx ↦ by
    have hsplit : ∀ {a b : ℝ}, 0 < a → a ≤ b →
        (∫ t in Ioi a, sin (prueferTheta t) ^ 2 / (4 * t ^ 2)) -
          (∫ t in Ioi b, sin (prueferTheta t) ^ 2 / (4 * t ^ 2)) =
        ∫ t in a..b, sin (prueferTheta t) ^ 2 / (4 * t ^ 2) := fun {a b} ha hab ↦ by
      have hi := integrableOn_pruefer_rem ha
      rw [← Ioc_union_Ioi_eq_Ioi hab, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hab)),
        intervalIntegral.integral_of_le hab]; ring
    rcases le_total x j₁ with hxj | hjx
    · linarith [hsplit hx hxj, prueferTheta_sub_eq hx hj₁]
    · linarith [hsplit hj₁ hjx, prueferTheta_sub_eq hj₁ hx]
  have htend_L : Tendsto (fun x : ℝ ↦ prueferTheta x - x) atTop (𝓝 L) := by
    have htail0 : Tendsto (fun x : ℝ ↦ ∫ t in Ioi x, sin (prueferTheta t) ^ 2 / (4 * t ^ 2))
        atTop (𝓝 0) := by
      have h14 : Tendsto (fun x : ℝ ↦ 1 / (4 * x)) atTop (𝓝 0) := by
        simpa [one_div, mul_inv_rev] using tendsto_inv_atTop_zero.mul_const (4⁻¹ : ℝ)
      refine squeeze_zero_norm' (a := fun x : ℝ ↦ 1 / (4 * x)) ?_ h14
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg
        (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ div_nonneg (sq_nonneg _) (by positivity))]
      exact setIntegral_pruefer_rem_le hx
    have hev : (fun x : ℝ ↦ prueferTheta x - x) =ᶠ[atTop]
        fun x ↦ L - ∫ t in Ioi x, sin (prueferTheta t) ^ 2 / (4 * t ^ 2) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; linarith [hdiff_eq x hx]
    rw [tendsto_congr' hev]; simpa using tendsto_const_nhds.sub htail0
  have hcos1 : cos (L - π / 4) = 1 := by
    have hR : Tendsto prueferR atTop (𝓝 (sqrt (2 / π))) :=
      continuous_sqrt.continuousAt.tendsto.comp tendsto_prueferE_atTop
    have hR_pos : 0 < sqrt (2 / π) := sqrt_pos.mpr (by positivity)
    have hsin_diff :
        Tendsto (fun x : ℝ ↦ sin (prueferTheta x) - cos (x - π / 4)) atTop (𝓝 0) := by
      have hev : (fun x : ℝ ↦ sin (prueferTheta x) - cos (x - π / 4)) =ᶠ[atTop]
          fun x ↦ ((prueferU x - sqrt (2 / π) * cos (x - π / 4)) +
            cos (x - π / 4) * (sqrt (2 / π) - prueferR x)) / prueferR x := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [(pruefer_rotation hx).1]; field_simp [(prueferR_pos hx).ne']; ring
      rw [tendsto_congr' hev]
      have hR_sub0 : Tendsto (fun x : ℝ ↦ |sqrt (2 / π) - prueferR x|) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := sqrt (2 / π))).sub hR).abs
      have hprod : Tendsto (fun x : ℝ ↦ cos (x - π / 4) * (sqrt (2 / π) - prueferR x))
          atTop (𝓝 0) := squeeze_zero_norm
        (fun x ↦ by rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
                    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)) hR_sub0
      have hdiv := Tendsto.div (tendsto_prueferU_sub.add hprod) hR hR_pos.ne'
      rw [add_zero, zero_div] at hdiv; exact hdiv
    have hcos_diff :
        Tendsto (fun x : ℝ ↦ cos (prueferTheta x) + sin (x - π / 4)) atTop (𝓝 0) := by
      have hev : (fun x : ℝ ↦ cos (prueferTheta x) + sin (x - π / 4)) =ᶠ[atTop]
          fun x ↦ ((prueferU' x + sqrt (2 / π) * sin (x - π / 4)) +
            sin (x - π / 4) * (prueferR x - sqrt (2 / π))) / prueferR x := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [(pruefer_rotation hx).2]; field_simp [(prueferR_pos hx).ne']; ring
      rw [tendsto_congr' hev]
      have hR_sub0 : Tendsto (fun x : ℝ ↦ |prueferR x - sqrt (2 / π)|) atTop (𝓝 0) := by
        simpa using (hR.sub (tendsto_const_nhds (x := sqrt (2 / π)))).abs
      have hprod : Tendsto (fun x : ℝ ↦ sin (x - π / 4) * (prueferR x - sqrt (2 / π)))
          atTop (𝓝 0) := squeeze_zero_norm
        (fun x ↦ by rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
                    exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)) hR_sub0
      have hdiv := Tendsto.div (tendsto_prueferU'_sub.add hprod) hR hR_pos.ne'
      rw [add_zero, zero_div] at hdiv; exact hdiv
    have h1 : Tendsto (fun x : ℝ ↦ cos ((prueferTheta x - x) - π / 4))
        atTop (𝓝 (cos (L - π / 4))) :=
      continuous_cos.continuousAt.tendsto.comp (htend_L.sub tendsto_const_nhds)
    have h2 : Tendsto (fun x : ℝ ↦ cos ((prueferTheta x - x) - π / 4)) atTop (𝓝 1) := by
      have heq : (fun x : ℝ ↦ cos ((prueferTheta x - x) - π / 4)) =
          fun x ↦ -(cos (prueferTheta x) + sin (x - π / 4)) * sin (x - π / 4) +
            (sin (prueferTheta x) - cos (x - π / 4)) * cos (x - π / 4) + 1 := funext fun x ↦ by
        rw [show (prueferTheta x - x) - π / 4 = prueferTheta x - (x + π / 4) by ring,
          cos_sub, show x + π / 4 = (x - π / 4) + π / 2 by ring,
          cos_add_pi_div_two, sin_add_pi_div_two]
        linear_combination cos_sq_add_sin_sq (x - π / 4)
      rw [heq]
      have hcd0 : Tendsto (fun x : ℝ ↦ |cos (prueferTheta x) + sin (x - π / 4)|) atTop (𝓝 0) := by
        simpa [abs_zero] using hcos_diff.abs
      have hsd0 : Tendsto (fun x : ℝ ↦ |sin (prueferTheta x) - cos (x - π / 4)|) atTop (𝓝 0) := by
        simpa [abs_zero] using hsin_diff.abs
      have ha := squeeze_zero_norm
        (f := fun x : ℝ ↦ -(cos (prueferTheta x) + sin (x - π / 4)) * sin (x - π / 4))
        (fun x ↦ by rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
                    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)) hcd0
      have hb := squeeze_zero_norm
        (f := fun x : ℝ ↦ (sin (prueferTheta x) - cos (x - π / 4)) * cos (x - π / 4))
        (fun x ↦ by rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
                    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)) hsd0
      simpa using (ha.add hb).add tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hL_eq : L = π / 4 := by
    have hj1_lo : 2 < j₁ := by
      dsimp only [j₁]; rw [← besselJOrderZero_zero_one_eq_besselJZero]
      exact two_lt_besselJOrderZero_zero_one
    have hj1_hi : j₁ < 5 / 2 := by
      dsimp only [j₁]; rw [← besselJOrderZero_zero_one_eq_besselJZero]
      exact besselJOrderZero_zero_one_lt_five_div_two
    have hθj1 : prueferTheta j₁ = π := by simp [prueferTheta, j₁]
    have htail_nn : 0 ≤ ∫ t in Ioi j₁, sin (prueferTheta t) ^ 2 / (4 * t ^ 2) :=
      setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ div_nonneg (sq_nonneg _) (by positivity)
    have htail_le := setIntegral_pruefer_rem_le hj₁
    have h4j1 : 1 / (4 * j₁) < 1 / 8 :=
      (one_div_lt_one_div (by positivity) (by norm_num)).mpr (by linarith)
    linarith [(Real.cos_eq_one_iff_of_lt_of_lt
      (by dsimp only [L] at *; rw [hθj1] at *; linarith [pi_gt_three, pi_lt_four])
      (by dsimp only [L] at *; rw [hθj1] at *; linarith [pi_gt_three, pi_lt_four])).mp hcos1]
  rw [hL_eq] at hdiff_eq
  intro x hx; rw [hdiff_eq x hx]; refine ⟨?_, setIntegral_pruefer_rem_le hx⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (eventually_besselJ_zero_ne_zero (x + 1)))
  obtain ⟨t₀, ht₀_mem, ht₀_ne⟩ : ∃ t₀ ∈ Ioo x (x + 1), besselJ 0 t₀ ≠ 0 := by
    let δ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    exact ⟨x + 1 - δ, ⟨by linarith [min_le_right (ε / 2) (1 / 2)], by linarith⟩,
      hball
        (by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [min_le_left (ε / 2) (1 / 2)])
        (show x + 1 - δ ≠ x + 1 by linarith)⟩
  have ht₀_pos : 0 < t₀ := hx.trans ht₀_mem.1
  have hsin_pos : 0 < sin (prueferTheta t₀) ^ 2 / (4 * t₀ ^ 2) := by
    have hU : prueferU t₀ ≠ 0 := mul_ne_zero (sqrt_pos.mpr ht₀_pos).ne' ht₀_ne
    rw [(pruefer_rotation ht₀_pos).1] at hU
    exact div_pos (sq_pos_of_ne_zero (right_ne_zero_of_mul hU)) (by positivity)
  have hcont_t0 : ContinuousAt (fun t : ℝ ↦ sin (prueferTheta t) ^ 2 / (4 * t ^ 2)) t₀ :=
    (((Real.continuous_sin.continuousAt.comp
      (hasDerivAt_prueferTheta ht₀_pos).continuousAt)).pow 2).div (by fun_prop) (by positivity)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hcont_t0.tendsto
      ((sin (prueferTheta t₀) ^ 2 / (4 * t₀ ^ 2)) / 2) (half_pos hsin_pos))
  let a := max x (t₀ - δ / 2)
  let b := min (x + 1) (t₀ + δ / 2)
  have hab : a < b := lt_min (max_lt (lt_add_one x) (by linarith [ht₀_mem.2]))
    (max_lt (by linarith [ht₀_mem.1]) (by linarith))
  have ha_gt : x ≤ a := le_max_left _ _
  have hsub_set : Ioc a b ⊆ Ioi x := fun _ ht ↦ ha_gt.trans_lt ht.1
  have hc : (sin (prueferTheta t₀) ^ 2 / (4 * t₀ ^ 2)) / 2 * (b - a) ≤
      ∫ t in Ioc a b, sin (prueferTheta t) ^ 2 / (4 * t ^ 2) := by
    have hconst : ∫ _ in Ioc a b, ((sin (prueferTheta t₀) ^ 2 / (4 * t₀ ^ 2)) / 2) =
        (sin (prueferTheta t₀) ^ 2 / (4 * t₀ ^ 2)) / 2 * (b - a) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab.le]; ring
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      ((integrableOn_pruefer_rem hx).mono_set hsub_set) measurableSet_Ioc fun t ht ↦ ?_
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1, le_max_right x (t₀ - δ / 2)],
        by linarith [ht.2, min_le_right (x + 1) (t₀ + δ / 2)]⟩
    linarith [(abs_le.mp (Real.dist_eq _ _ ▸ (hδ_sub hdist).le)).1]
  exact (mul_pos (half_pos hsin_pos) (sub_pos.mpr hab)).trans_le <| hc.trans <|
    setIntegral_mono_set (integrableOn_pruefer_rem hx)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦
        div_nonneg (sq_nonneg _) (by positivity)) hsub_set.eventuallySubset

/-- **Hethcote's lower bound** (`bg.tex` line 39): `(m : ℝ) * π - π / 4 < Real.besselJZero m`
for every `m ≥ 1`. -/
theorem pi_mul_sub_pi_div_four_lt_besselJZero {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * π - π / 4 < besselJZero m := by
  have h := (prueferTheta_sub_id_limit (besselJZero m) (besselJZero_pos hm)).1
  rw [prueferTheta_besselJZero hm] at h; linarith

/-- Lower bound `m < j_m` for every `m ≥ 1`. -/
theorem natCast_lt_besselJZero {m : ℕ} (hm : 1 ≤ m) : (m : ℝ) < besselJZero m := by
  have h1 := pi_mul_sub_pi_div_four_lt_besselJZero hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  nlinarith [pi_gt_three, pi_lt_four]

/-- Linear upper bound on `j_m`: there exists `C > 0` such that `besselJZero m ≤ C * m` for all
`m ≥ 1`. -/
theorem besselJZero_le_mul :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m → besselJZero m ≤ C * (m : ℝ) := by
  refine ⟨π, pi_pos, fun m hm ↦ ?_⟩
  have h2 := (prueferTheta_sub_id_limit (besselJZero m) (besselJZero_pos hm)).2
  rw [prueferTheta_besselJZero hm] at h2
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h4j : 1 / (4 * besselJZero m) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [natCast_lt_besselJZero hm])
  linarith [pi_gt_three]

/-- **McMahon first-order asymptotic** for `j_m`: there exists `C > 0` such that
`|j_m - (m * π - π / 4)| ≤ C / m` for all `m ≥ 1`. -/
theorem exists_besselJZero_sub_linear_le :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m → |besselJZero m - ((m : ℝ) * π - π / 4)| ≤ C / (m : ℝ) := by
  refine ⟨1 / 4, by norm_num, fun m hm ↦ ?_⟩
  have h1 := (prueferTheta_sub_id_limit (besselJZero m) (besselJZero_pos hm)).1
  have h2 := (prueferTheta_sub_id_limit (besselJZero m) (besselJZero_pos hm)).2
  rw [prueferTheta_besselJZero hm] at h1 h2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h4j : 1 / (4 * besselJZero m) ≤ (1 / 4 : ℝ) / (m : ℝ) := by
    rw [show (1 / 4 : ℝ) / (m : ℝ) = 1 / (4 * (m : ℝ)) by ring]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [natCast_lt_besselJZero hm])
  rw [abs_of_pos (by linarith)]; linarith

/-- Consecutive-zero gap asymptotic (`KMbounds.tex` line 95): there exists `C > 0` such that
`|(j_{m + 1} - j_m) - π| ≤ C / m^2` for all `m ≥ 1`. -/
theorem exists_besselJZero_succ_sub_sub_pi_le :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m →
      |(besselJZero (m + 1) - besselJZero m) - π| ≤ C / (m : ℝ) ^ 2 := by
  refine ⟨π / 4, by positivity, fun m hm ↦ ?_⟩
  have hm_pos : 0 < besselJZero m := besselJZero_pos hm
  have hm1_pos : 0 < besselJZero (m + 1) := besselJZero_pos (by omega)
  have hle_j : besselJZero m ≤ besselJZero (m + 1) :=
    (strictMono_besselJZero (Nat.lt_succ_self m)).le
  have hsub := prueferTheta_sub_eq hm_pos hm1_pos
  rw [prueferTheta_besselJZero hm, prueferTheta_besselJZero (by omega : 1 ≤ m + 1),
    show ((m + 1 : ℕ) : ℝ) * π - besselJZero (m + 1) - ((m : ℝ) * π - besselJZero m) =
      π - (besselJZero (m + 1) - besselJZero m) by push_cast; ring] at hsub
  have hnn : 0 ≤ π - (besselJZero (m + 1) - besselJZero m) :=
    hsub ▸ intervalIntegral.integral_nonneg hle_j
      fun _ _ ↦ div_nonneg (sq_nonneg _) (by positivity)
  have hθ_cont : ContinuousOn prueferTheta (uIcc (besselJZero m) (besselJZero (m + 1))) :=
    fun _ ht ↦ (hasDerivAt_prueferTheta (mem_Ioi_of_mem_uIcc hm_pos hm1_pos ht)
      ).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun t : ℝ ↦ sin (prueferTheta t) ^ 2 / (4 * t ^ 2))
      (uIcc (besselJZero m) (besselJZero (m + 1))) :=
    ContinuousOn.div ((continuous_sin.comp_continuousOn hθ_cont).pow 2) (by fun_prop) fun _ ht ↦
      mul_ne_zero four_ne_zero (pow_ne_zero 2 (mem_Ioi_of_mem_uIcc hm_pos hm1_pos ht).ne')
  have hupper : π - (besselJZero (m + 1) - besselJZero m) ≤
      (besselJZero (m + 1) - besselJZero m) / (4 * besselJZero m ^ 2) := by
    rw [hsub]
    refine (intervalIntegral.integral_mono_on (μ := volume)
      (g := fun _ : ℝ ↦ 1 / (4 * besselJZero m ^ 2)) hle_j hcont.intervalIntegrable
      intervalIntegrable_const fun t ht ↦ ?_).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
    exact (div_le_div_of_nonneg_right (sin_sq_le_one _) (by positivity)).trans
      (one_div_le_one_div_of_le (by positivity) (by nlinarith [ht.1, hm_pos]))
  have hm_cast_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_sq_le : (m : ℝ) ^ 2 ≤ besselJZero m ^ 2 := by nlinarith [natCast_lt_besselJZero hm]
  rw [abs_sub_comm, abs_of_nonneg hnn]
  exact hupper.trans <| (div_le_div₀ pi_pos.le (by linarith) (by positivity)
    (by nlinarith : 4 * (m : ℝ) ^ 2 ≤ 4 * besselJZero m ^ 2)).trans_eq (by ring)

private def soninEnergy0 (x : ℝ) : ℝ :=
  (1 + 1 / (4 * x ^ 2)) * prueferU x ^ 2 + prueferU' x ^ 2

private lemma hasDerivAt_soninEnergy0 {y : ℝ} (hy0 : 0 < y) :
    HasDerivAt soninEnergy0 (-(1 / (2 * y ^ 3)) * prueferU y ^ 2) y := by
  have hp : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 2) (8 * y) y :=
    ((hasDerivAt_pow 2 y).const_mul 4).congr_deriv (by ring)
  have hq : HasDerivAt (fun t : ℝ ↦ 1 + 1 / (4 * t ^ 2)) (-(1 / (2 * y ^ 3))) y := by
    refine (((hp.inv (by positivity)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ one_div _)).const_add 1).congr_deriv ?_
    field_simp [hy0.ne']; ring
  exact ((hq.fun_mul ((hasDerivAt_prueferU hy0).pow 2)).fun_add
    ((hasDerivAt_prueferU' hy0).pow 2)).congr_deriv (by dsimp only [Pi.pow_apply]; ring)

private lemma soninEnergy0_antitoneOn : AntitoneOn soninEnergy0 (Ioi 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (fun _ hy ↦ (hasDerivAt_soninEnergy0 hy).continuousAt.continuousWithinAt)
    (fun _ hy ↦ (hasDerivAt_soninEnergy0 (interior_subset hy)).hasDerivWithinAt)
    fun y hy ↦ by
      have hy0 : 0 < y := interior_subset hy
      linarith [show 0 ≤ (1 / (2 * y ^ 3)) * prueferU y ^ 2 by positivity]

private lemma soninEnergy0_at_besselJZero {m : ℕ} (hm : 1 ≤ m) :
    soninEnergy0 (besselJZero m) = besselJZero m * besselJ 1 (besselJZero m) ^ 2 := by
  dsimp only [soninEnergy0, prueferU, prueferU']
  rw [besselJ_besselJZero hm, mul_zero, zero_pow two_ne_zero, mul_zero, zero_add, mul_zero,
    zero_sub, neg_sq, mul_pow, sq_sqrt (besselJZero_pos hm).le]

private lemma two_div_pi_le_soninEnergy0 {x : ℝ} (hx : 0 < x) :
    2 / π ≤ soninEnergy0 x := by
  have hU_bdd : ∀ᶠ y in atTop, prueferU y ^ 2 ≤ 2 / π + 1 := by
    filter_upwards [tendsto_prueferE_atTop.eventually
      (Iio_mem_nhds (by linarith : 2 / π < 2 / π + 1))] with y hy
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hy.le
  have htend_rem : Tendsto (fun y : ℝ ↦ (1 / (4 * y ^ 2)) * prueferU y ^ 2) atTop (𝓝 0) := by
    have hdom : Tendsto (fun y : ℝ ↦ (2 / π + 1) / (4 * y ^ 2)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num : (0 : ℝ) < 4))
        ).const_mul (2 / π + 1)
    refine squeeze_zero_norm' (a := fun y : ℝ ↦ (2 / π + 1) / (4 * y ^ 2)) ?_ hdom
    filter_upwards [hU_bdd, eventually_gt_atTop (0 : ℝ)] with y hy hy0
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / (4 * y ^ 2)),
      abs_of_nonneg (sq_nonneg _), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hy (by positivity)
  have htend_E0 : Tendsto soninEnergy0 atTop (𝓝 (2 / π)) := by
    rw [show soninEnergy0 = fun y ↦ prueferE y + (1 / (4 * y ^ 2)) * prueferU y ^ 2 from
      funext fun y ↦ by dsimp only [soninEnergy0, prueferE]; ring]
    simpa using tendsto_prueferE_atTop.add htend_rem
  exact le_of_tendsto_of_tendsto htend_E0 tendsto_const_nhds <| by
    filter_upwards [eventually_ge_atTop x] with y hy
    exact soninEnergy0_antitoneOn hx (hx.trans_le hy) hy

/-- Upper bound `|J_1(j_m)| ≤ C / √j_m` for all `m ≥ 1`. -/
theorem exists_abs_besselJ_one_besselJZero_le :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m → |besselJ 1 (besselJZero m)| ≤ C / sqrt (besselJZero m) := by
  have hj1_pos : 0 < besselJZero 1 := besselJZero_pos le_rfl
  have hE1_pos : 0 < soninEnergy0 (besselJZero 1) :=
    lt_of_lt_of_le (by positivity) (two_div_pi_le_soninEnergy0 hj1_pos)
  refine ⟨sqrt (soninEnergy0 (besselJZero 1)), sqrt_pos.mpr hE1_pos, fun m hm ↦ ?_⟩
  have hm_pos : 0 < besselJZero m := besselJZero_pos hm
  have hle_E := soninEnergy0_at_besselJZero hm ▸
    soninEnergy0_antitoneOn hj1_pos hm_pos (strictMono_besselJZero.monotone hm)
  have hrt := sqrt_le_sqrt (by
    rwa [mul_pow, sq_sqrt hm_pos.le, sq_abs] :
      (sqrt (besselJZero m) * |besselJ 1 (besselJZero m)|) ^ 2 ≤ soninEnergy0 (besselJZero 1))
  rw [sqrt_sq (mul_nonneg (sqrt_nonneg _) (abs_nonneg _))] at hrt
  exact (le_div_iff₀' (sqrt_pos.mpr hm_pos)).mpr hrt

/-- Lower bound `c / √j_m ≤ |J_1(j_m)|` for all `m ≥ 1` (`\label{eqn:jmJ1jmasym}` / `conc.tex`). -/
theorem exists_le_abs_besselJ_one_besselJZero :
    ∃ c > 0, ∀ m : ℕ, 1 ≤ m → c / sqrt (besselJZero m) ≤ |besselJ 1 (besselJZero m)| := by
  refine ⟨sqrt (2 / π), sqrt_pos.mpr (by positivity), fun m hm ↦ ?_⟩
  have hm_pos : 0 < besselJZero m := besselJZero_pos hm
  have hge : 2 / π ≤ (sqrt (besselJZero m) * |besselJ 1 (besselJZero m)|) ^ 2 := by
    have h0 := soninEnergy0_at_besselJZero hm ▸ two_div_pi_le_soninEnergy0 hm_pos
    rwa [mul_pow, sq_sqrt hm_pos.le, sq_abs]
  have hrt := sqrt_le_sqrt hge
  rw [sqrt_sq (mul_nonneg (sqrt_nonneg _) (abs_nonneg _))] at hrt
  exact (div_le_iff₀' (sqrt_pos.mpr hm_pos)).mpr hrt

/-- Alternating signs of `J_1(j_m)` for `m ≥ 1` (`conc.tex` lines 69--71): `J_1(j_{2k}) < 0` and
`0 < J_1(j_{2k + 1})`. -/
theorem besselJ_one_besselJZero_alternating :
    ∀ m : ℕ, 1 ≤ m →
      (Even m → besselJ 1 (besselJZero m) < 0) ∧
      (Odd m → 0 < besselJ 1 (besselJZero m)) := fun m hm ↦ by
  have hm_pos : 0 < besselJZero m := besselJZero_pos hm
  have hrot := (pruefer_rotation hm_pos).2
  rw [prueferTheta_besselJZero hm, cos_nat_mul_pi,
    show prueferU' (besselJZero m) = -sqrt (besselJZero m) * besselJ 1 (besselJZero m) by
      dsimp only [prueferU']; rw [besselJ_besselJZero hm, mul_zero, zero_sub, neg_mul]] at hrot
  have hR_pos : 0 < prueferR (besselJZero m) := prueferR_pos hm_pos
  have hs_pos : 0 < sqrt (besselJZero m) := sqrt_pos.mpr hm_pos
  exact ⟨fun hev ↦ by rw [hev.neg_one_pow, mul_one] at hrot; nlinarith,
    fun hodd ↦ by rw [hodd.neg_one_pow, mul_neg_one] at hrot; nlinarith⟩

/-- Strict decrease `|J_1(j_n)| < |J_1(j_m)|` for `1 ≤ m < n`, proved via Sonin's energy
functional `j * J_1(j)^2` (settling the decreasing-modulus observation in `bg.tex` Remark
and `sdthm.tex` Remark). -/
theorem abs_besselJ_one_besselJZero_lt_of_lt {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    |besselJ 1 (besselJZero n)| < |besselJ 1 (besselJZero m)| := by
  have hn : 1 ≤ n := hm.trans hmn.le
  have hm_pos : 0 < besselJZero m := besselJZero_pos hm
  have hn_pos : 0 < besselJZero n := besselJZero_pos hn
  have hlt_j : besselJZero m < besselJZero n := strictMono_besselJZero hmn
  have hle_E : besselJZero n * besselJ 1 (besselJZero n) ^ 2 ≤
      besselJZero m * besselJ 1 (besselJZero m) ^ 2 := by
    rw [← soninEnergy0_at_besselJZero hm, ← soninEnergy0_at_besselJZero hn]
    exact soninEnergy0_antitoneOn hm_pos hn_pos hlt_j.le
  have hJ1_ne : besselJ 1 (besselJZero m) ≠ 0 := by
    have hne := deriv_besselJ_zero_ne_zero_of_eq_zero hm_pos (besselJ_besselJZero hm)
    rw [deriv_besselJ_zero, neg_ne_zero] at hne
    exact hne
  have hsq_lt : besselJ 1 (besselJZero n) ^ 2 < besselJ 1 (besselJZero m) ^ 2 := by
    nlinarith [sq_pos_of_ne_zero hJ1_ne, sq_nonneg (besselJ 1 (besselJZero n))]
  rw [← sq_abs (besselJ 1 (besselJZero n)), ← sq_abs (besselJ 1 (besselJZero m))] at hsq_lt
  exact (sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _)).mp hsq_lt

end Papers.arxiv_2410_17681

end
