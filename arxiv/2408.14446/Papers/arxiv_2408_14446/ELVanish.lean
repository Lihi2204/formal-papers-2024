module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim Gorin, Richard Kenyon, "Six-vertex
   model with rare corners and random restricted permutations", arXiv:2408.14446,
   https://arxiv.org/abs/2408.14446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14446.BlockApprox
public import Papers.arxiv_2408_14446.SmoothPotential

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Quadratic-Linear KL Bounds, Product Bounds, and Euler–Lagrange Vanishing (Lemmas 3.17–3.18)

This module formalizes in Lean with standard axioms the analytic estimates and first-variation
vanishing identities in Section 3.4 (`6v_perm4.tex:590-670`) of Gorin–Kenyon (`arXiv:2408.14446`):

1. **Quantitative quadratic-linear lower bound on `klFun`** (`6v_perm4.tex:614`):
   `klFun_one_add_ge` proves
   `(1 + z) log(1 + z) - z ≥ (z² / 4) 1_{|z| ≤ 1/2} + (|z| / 10) 1_{|z| > 1/2}` for all `z ≥ -1`.
2. **Lemma 3.17 (`Lemma_product_bound`, `6v_perm4.tex:605-608`)**: `lemma_product_bound` and
   `lemma_weighted_product_bound` bound `|∫ f ν|` and `|∫ ĝ f ν|` by quadratic (`|ν| ≤ 1/2`) plus
   linear (`|ν| > 1/2`) integral terms.
3. **Lemma 3.18 (`Lemma_EL_vanish`, `eq_EL_integral_form`, `6v_perm4.tex:652-657`)**:
   `integral_heightFun_comm`, `bilinear_deriv_heightFun`, `lemma_EL_vanish`, and
   `lemma_EL_vanish_of_isConvexArray`.

## Main declarations

* `Papers.arxiv_2408_14446.klFun_one_add_ge`: quantitative lower bound on `klFun (1 + z)`.
* `Papers.arxiv_2408_14446.lemma_product_bound`,
  `Papers.arxiv_2408_14446.lemma_weighted_product_bound`: Lemma 3.17 (`Lemma_product_bound`).
* `Papers.arxiv_2408_14446.lemma_EL_vanish`,
  `Papers.arxiv_2408_14446.lemma_EL_vanish_of_isConvexArray`: Lemma 3.18 (`Lemma_EL_vanish`).

## Source correspondence

Corresponds to `6v_perm4.tex` (`arXiv:2408.14446v1`):
* `\label{Lemma_product_bound}` (`6v_perm4.tex:605-608`): `lemma_product_bound`,
  `lemma_weighted_product_bound`.
* `\label{Lemma_EL_vanish}`, `\label{eq_EL_integral_form}` (`6v_perm4.tex:652-657`):
  `lemma_EL_vanish`, `lemma_EL_vanish_of_isConvexArray`.

## Formalization Notes

In the proof of Lemma 3.18 (`6v_perm4.tex:662`), `ln ĝ(x, y)` is decomposed via `ĝ(0, 0)`,
`ĝ(x, 0)`, `ĝ(0, y)`, which requires `HasAdditiveELPotential` (guaranteed whenever
`IsConvexArray I` by `IsSmoothELSolution.hasAdditiveELPotential_of_isConvexArray`).
-/

@[expose] public section

noncomputable section

open Filter Function InformationTheory Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2408_14446

/-! ### 1. Quantitative Quadratic-Linear Lower Bound on `klFun` (`6v_perm4.tex:614`) -/

/-- On `[0, 1 / 2]`, `x ^ 2 / 4 ≤ klFun (1 + x)`. -/
private lemma klFun_one_add_ge_sq_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    x ^ 2 / 4 ≤ klFun (1 + x) := by
  have hmem : x ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hx0, hx1⟩
  refine image_le_of_deriv_right_le_deriv_boundary
    (f := fun t : ℝ ↦ t ^ 2 / 4) (f' := fun t : ℝ ↦ t / 2)
    (B := fun t : ℝ ↦ klFun (1 + t)) (B' := fun t : ℝ ↦ Real.log (1 + t))
    ((continuous_pow 2).div_const 4).continuousOn
    (fun t _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 4) (t / 2) t := by
        convert (hasDerivAt_pow 2 t).div_const 4 using 1; ring
      exact hd.hasDerivWithinAt)
    (by simp [klFun_one])
    (continuous_klFun.comp (continuous_const.add continuous_id)).continuousOn
    (fun t ht ↦ by
      have hne : 1 + t ≠ 0 := by linarith [ht.1]
      have h1 : Real.log (1 + t) = Real.log (1 + t) * (0 + 1) := by ring
      rw [h1]
      exact ((hasDerivAt_klFun hne).comp t
        ((hasDerivAt_const t 1).add (hasDerivAt_id t))).hasDerivWithinAt)
    (fun t ht ↦ ?_) hmem
  have h1t_pos : 0 < 1 + t := by linarith [ht.1]
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t_pos)
  rw [Real.log_inv] at hlog
  have hge : t / (1 + t) ≤ Real.log (1 + t) := by
    have heq : (1 + t)⁻¹ - 1 = -(t / (1 + t)) := by field_simp [h1t_pos.ne']; ring
    linarith
  have hle_two : 1 + t ≤ 2 := by linarith [ht.2]
  exact (div_le_div_of_nonneg_left ht.1 h1t_pos hle_two).trans hge

/-- On `[0, 1 / 2]`, `x ^ 2 / 4 ≤ klFun (1 - x)`. -/
private lemma klFun_one_sub_ge_sq_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    x ^ 2 / 4 ≤ klFun (1 - x) := by
  have hmem : x ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hx0, hx1⟩
  refine image_le_of_deriv_right_le_deriv_boundary
    (f := fun t : ℝ ↦ t ^ 2 / 4) (f' := fun t : ℝ ↦ t / 2)
    (B := fun t : ℝ ↦ klFun (1 - t)) (B' := fun t : ℝ ↦ -Real.log (1 - t))
    ((continuous_pow 2).div_const 4).continuousOn
    (fun t _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 4) (t / 2) t := by
        convert (hasDerivAt_pow 2 t).div_const 4 using 1; ring
      exact hd.hasDerivWithinAt)
    (by simp [klFun_one])
    (continuous_klFun.comp (continuous_const.sub continuous_id)).continuousOn
    (fun t ht ↦ by
      have hne : 1 - t ≠ 0 := by linarith [ht.2]
      have h1 : -Real.log (1 - t) = Real.log (1 - t) * (0 - 1) := by ring
      rw [h1]
      exact ((hasDerivAt_klFun hne).comp t
        ((hasDerivAt_const t 1).sub (hasDerivAt_id t))).hasDerivWithinAt)
    (fun t ht ↦ ?_) hmem
  have h1t_pos : 0 < 1 - t := by linarith [ht.2]
  have hlog := Real.log_le_sub_one_of_pos h1t_pos
  linarith [ht.1]

/-- Elementary quadratic-linear lower bound (`6v_perm4.tex:614`): for every `z ≥ -1`,
`klFun (1 + z) = (1 + z) log(1 + z) - z ≥ (z² / 4) 1_{|z| ≤ 1/2} + (|z| / 10) 1_{|z| > 1/2}`. -/
theorem klFun_one_add_ge {z : ℝ} (hz : -1 ≤ z) :
    (if |z| ≤ 1 / 2 then z ^ 2 / 4 else |z| / 10) ≤ klFun (1 + z) := by
  by_cases habs : |z| ≤ 1 / 2
  · rw [ite_eq_left habs]
    obtain ⟨hlo, hhi⟩ := abs_le.mp habs
    rcases le_or_gt 0 z with hz0 | hz0
    · exact klFun_one_add_ge_sq_nonneg hz0 hhi
    · have h := klFun_one_sub_ge_sq_nonneg (by linarith : 0 ≤ -z) (by linarith : -z ≤ 1 / 2)
      have heq1 : (-z) ^ 2 / 4 = z ^ 2 / 4 := by ring
      have heq2 : 1 - (-z) = 1 + z := by ring
      rwa [heq1, heq2] at h
  · rw [ite_eq_right habs]
    push Not at habs
    rcases lt_abs.mp habs with hgt | hlt
    · -- Case `z > 1 / 2`: convexity of `klFun` between `1` and `1 + z` at `3 / 2`.
      have hz_pos : 0 < z := by linarith
      have h2z_pos : 0 < 2 * z := by linarith
      have h32 : (1 / 16 : ℝ) ≤ klFun (3 / 2) := by
        have h := klFun_one_add_ge_sq_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl
        norm_num at h
        exact h
      let a := 1 - 1 / (2 * z)
      let b := 1 / (2 * z)
      have hb0 : 0 ≤ b := by dsimp [b]; positivity
      have ha0 : 0 ≤ a := by
        dsimp [a]
        have h1 : 1 / (2 * z) ≤ 1 := (div_le_one h2z_pos).mpr (by linarith)
        linarith
      have hab : a + b = 1 := by dsimp [a, b]; ring
      have hcomb : a • (1 : ℝ) + b • (1 + z) = 3 / 2 := by
        change a * 1 + b * (1 + z) = 3 / 2
        dsimp [a, b]; field_simp [hz_pos.ne']; ring
      have hconv := convexOn_klFun.2 (Set.mem_Ici.mpr zero_le_one)
        (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ 1 + z)) ha0 hb0 hab
      rw [hcomb, klFun_one, smul_zero, zero_add, smul_eq_mul] at hconv
      have hle_kl : z / 8 ≤ klFun (1 + z) := by
        have hm := mul_le_mul_of_nonneg_left (h32.trans hconv) h2z_pos.le
        have hrhs : (2 * z) * (b * klFun (1 + z)) = klFun (1 + z) := by
          dsimp [b]; field_simp [hz_pos.ne']
        rw [hrhs] at hm
        linarith
      rw [abs_of_pos hz_pos]
      linarith
    · -- Case `-1 ≤ z < -1 / 2`: convexity of `klFun` between `1` and `1 + z` at `1 / 2`.
      set u := -z
      have hu_gt : 1 / 2 < u := by dsimp [u]; linarith
      have hu_le1 : u ≤ 1 := by dsimp [u]; linarith
      have hu_pos : 0 < u := by linarith
      have h2u_pos : 0 < 2 * u := by linarith
      have h12 : (1 / 16 : ℝ) ≤ klFun (1 / 2) := by
        have h := klFun_one_sub_ge_sq_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl
        norm_num at h
        exact h
      let a := 1 - 1 / (2 * u)
      let b := 1 / (2 * u)
      have hb0 : 0 ≤ b := by dsimp [b]; positivity
      have ha0 : 0 ≤ a := by
        dsimp [a]
        have h1 : 1 / (2 * u) ≤ 1 := (div_le_one h2u_pos).mpr (by linarith)
        linarith
      have hab : a + b = 1 := by dsimp [a, b]; ring
      have hcomb : a • (1 : ℝ) + b • (1 + z) = 1 / 2 := by
        change a * 1 + b * (1 + z) = 1 / 2
        have hz_ne : z ≠ 0 := by linarith
        dsimp [a, b, u]; field_simp [hz_ne]; ring
      have hconv := convexOn_klFun.2 (Set.mem_Ici.mpr zero_le_one)
        (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ 1 + z)) ha0 hb0 hab
      rw [hcomb, klFun_one, smul_zero, zero_add, smul_eq_mul] at hconv
      have hle_kl : u / 8 ≤ klFun (1 + z) := by
        have hm := mul_le_mul_of_nonneg_left (h12.trans hconv) h2u_pos.le
        have hrhs : (2 * u) * (b * klFun (1 + z)) = klFun (1 + z) := by
          dsimp [b]; field_simp [hu_pos.ne']
        rw [hrhs] at hm
        linarith
      have habs_z : |z| = u := by dsimp [u]; rw [abs_of_neg (by linarith)]
      rw [habs_z]
      linarith

/-! ### 2. Lemma 3.17 (`Lemma_product_bound`, `6v_perm4.tex:605-608`) -/

/-- Core quadratic-linear `L¹` splitting inequality on `Permuton.indep.toMeasure`: if `ν` is
integrable with `∫ |ν| ≤ 2 / c` (`0 < c`, `0 ≤ K`) and `|w p| ≤ (K * ∫ |ν|) * |ν p|` a.e., then
`|∫ w| ≤ K * ∫_{|ν| ≤ 1/2} ν² + (4 K / c) * ∫_{|ν| > 1/2} |ν|`. -/
theorem abs_integral_le_quad_lin_split {ν w : ℝ × ℝ → ℝ} {c K : ℝ} (_hc : 0 < c) (hK : 0 ≤ K)
    (hν_meas : Measurable ν) (hν_int : Integrable ν Permuton.indep.toMeasure)
    (hν_l1 : ∫ p, |ν p| ∂Permuton.indep.toMeasure ≤ 2 / c)
    (hw_meas : AEStronglyMeasurable w Permuton.indep.toMeasure)
    (hw_bound : ∀ᵐ p ∂Permuton.indep.toMeasure,
      |w p| ≤ (K * ∫ q, |ν q| ∂Permuton.indep.toMeasure) * |ν p|) :
    |∫ p, w p ∂Permuton.indep.toMeasure| ≤
      K * (∫ p in {p | |ν p| ≤ 1 / 2}, (ν p) ^ 2 ∂Permuton.indep.toMeasure) +
        (4 * K / c) * (∫ p in {p | 1 / 2 < |ν p|}, |ν p| ∂Permuton.indep.toMeasure) := by
  let lam2 := Permuton.indep.toMeasure
  let S_le : Set (ℝ × ℝ) := {p | |ν p| ≤ 1 / 2}
  let S_gt : Set (ℝ × ℝ) := {p | 1 / 2 < |ν p|}
  have hS_le : MeasurableSet S_le :=
    measurableSet_le (continuous_abs.measurable.comp hν_meas) measurable_const
  have hS_gt : MeasurableSet S_gt :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hν_meas)
  let ν_le : ℝ × ℝ → ℝ := S_le.indicator fun p ↦ |ν p|
  let ν_gt : ℝ × ℝ → ℝ := S_gt.indicator fun p ↦ |ν p|
  have hν_abs_int : Integrable (fun p ↦ |ν p|) lam2 := hν_int.abs
  have hν_le_int : Integrable ν_le lam2 := hν_abs_int.indicator hS_le
  have hν_gt_int : Integrable ν_gt lam2 := hν_abs_int.indicator hS_gt
  have hν_sq_le_int : Integrable (S_le.indicator fun p ↦ (ν p) ^ 2) lam2 := by
    refine Integrable.of_bound (((hν_meas.pow_const 2).indicator hS_le).aestronglyMeasurable)
      (1 / 4) (ae_of_all _ fun p ↦ ?_)
    by_cases hp : p ∈ S_le
    · rw [Set.indicator_of_mem hp, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |ν p| ≤ 1 / 2 := hp
      have h2 := sq_le_sq.mpr (show |ν p| ≤ |1 / 2| by simpa using h1)
      linarith
    · rw [Set.indicator_of_notMem hp, norm_zero]; norm_num
  have hsplit_pt : (fun p ↦ |ν p|) = fun p ↦ ν_le p + ν_gt p := by
    ext p
    by_cases hp : |ν p| ≤ 1 / 2
    · have hn : ¬ 1 / 2 < |ν p| := not_lt.mpr hp
      change |ν p| = S_le.indicator (fun q ↦ |ν q|) p + S_gt.indicator (fun q ↦ |ν q|) p
      rw [Set.indicator_of_mem hp, Set.indicator_of_notMem hn, add_zero]
    · have hgt : 1 / 2 < |ν p| := lt_of_not_ge hp
      change |ν p| = S_le.indicator (fun q ↦ |ν q|) p + S_gt.indicator (fun q ↦ |ν q|) p
      rw [Set.indicator_of_notMem hp, Set.indicator_of_mem hgt, zero_add]
  set I_tot := ∫ p, |ν p| ∂lam2
  set I_le := ∫ p, ν_le p ∂lam2
  set I_gt := ∫ p, ν_gt p ∂lam2
  have hI_le_nn : 0 ≤ I_le :=
    integral_nonneg fun p ↦ Set.indicator_nonneg (fun q _ ↦ abs_nonneg _) p
  have hI_gt_nn : 0 ≤ I_gt :=
    integral_nonneg fun p ↦ Set.indicator_nonneg (fun q _ ↦ abs_nonneg _) p
  have hI_tot_nn : 0 ≤ I_tot := integral_nonneg fun p ↦ abs_nonneg _
  have hI_sum : I_tot = I_le + I_gt := by
    dsimp only [I_tot, I_le, I_gt]
    rw [hsplit_pt, integral_add hν_le_int hν_gt_int]
  -- Variance nonnegativity `0 ≤ ∫ (ν_le - I_le)²` on the probability space `lam2` gives
  -- `I_le² ≤ ∫_{S_le} ν²`.
  have hI_le_sq : I_le ^ 2 ≤ ∫ p in S_le, (ν p) ^ 2 ∂lam2 := by
    have hsq_eq : ∀ p, (ν_le p) ^ 2 = S_le.indicator (fun q ↦ (ν q) ^ 2) p := fun p ↦ by
      by_cases hp : p ∈ S_le
      · dsimp only [ν_le]; rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, sq_abs]
      · dsimp only [ν_le]; rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]; ring
    have hvar_int1 : Integrable (fun p ↦ (ν_le p) ^ 2) lam2 :=
      hν_sq_le_int.congr (ae_of_all _ fun p ↦ (hsq_eq p).symm)
    have hvar_int2 : Integrable (fun p ↦ 2 * I_le * ν_le p) lam2 := hν_le_int.const_mul (2 * I_le)
    have hvar_nn : 0 ≤ ∫ p, (ν_le p - I_le) ^ 2 ∂lam2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hexpand : (fun p ↦ (ν_le p - I_le) ^ 2) =
        fun p ↦ ((ν_le p) ^ 2 - 2 * I_le * ν_le p) + I_le ^ 2 := by
      ext p; ring
    have hs1 := integral_add (hvar_int1.sub hvar_int2) (integrable_const (I_le ^ 2))
    have hs2 := integral_sub hvar_int1 hvar_int2
    dsimp only [Pi.add_apply, Pi.sub_apply] at hs1 hs2
    rw [hexpand, hs1, hs2, integral_const_mul, integral_const] at hvar_nn
    have huniv : lam2.real Set.univ = 1 := by simp [lam2]
    rw [huniv, smul_eq_mul, one_mul] at hvar_nn
    have hsq_int : ∫ p, (ν_le p) ^ 2 ∂lam2 = ∫ p in S_le, (ν p) ^ 2 ∂lam2 := by
      simp_rw [hsq_eq]; exact integral_indicator hS_le
    rw [hsq_int] at hvar_nn
    dsimp only [I_le] at hvar_nn ⊢
    nlinarith
  have hI_gt_eq : I_gt = ∫ p in S_gt, |ν p| ∂lam2 := integral_indicator hS_gt
  have h2le_gt : 2 * I_le + I_gt ≤ 4 / c := by
    calc 2 * I_le + I_gt ≤ 2 * (I_le + I_gt) := by linarith
      _ = 2 * I_tot := by rw [hI_sum]
      _ ≤ 2 * (2 / c) := mul_le_mul_of_nonneg_left hν_l1 zero_le_two
      _ = 4 / c := by ring
  have hw_int : Integrable w lam2 := by
    refine (hν_abs_int.const_mul (K * I_tot)).mono' hw_meas ?_
    filter_upwards [hw_bound] with p hp
    rwa [Real.norm_eq_abs]
  calc |∫ p, w p ∂lam2|
      ≤ ∫ p, |w p| ∂lam2 := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm w
    _ ≤ ∫ p, (K * I_tot) * |ν p| ∂lam2 :=
        integral_mono_ae hw_int.abs (hν_abs_int.const_mul _) hw_bound
    _ = K * I_tot ^ 2 := by
        rw [integral_const_mul]; dsimp only [I_tot]; ring
    _ = K * I_le ^ 2 + K * (2 * I_le + I_gt) * I_gt := by
        rw [hI_sum]; ring
    _ ≤ K * (∫ p in S_le, (ν p) ^ 2 ∂lam2) + (4 * K / c) * I_gt := by
        have h1 : K * I_le ^ 2 ≤ K * ∫ p in S_le, (ν p) ^ 2 ∂lam2 :=
          mul_le_mul_of_nonneg_left hI_le_sq hK
        have h2 : K * (2 * I_le + I_gt) * I_gt ≤ (4 * K / c) * I_gt := by
          have h2a : K * (2 * I_le + I_gt) ≤ 4 * K / c := by
            have := mul_le_mul_of_nonneg_left h2le_gt hK
            linarith [show K * (4 / c) = 4 * K / c by ring]
          exact mul_le_mul_of_nonneg_right h2a hI_gt_nn
        linarith
    _ = K * (∫ p in S_le, (ν p) ^ 2 ∂lam2) +
          (4 * K / c) * (∫ p in S_gt, |ν p| ∂lam2) := by rw [hI_gt_eq]

/-- **Lemma 3.17 (`Lemma_product_bound`, `6v_perm4.tex:605-608`)**: for `f(x, y) =
-∫_0^y ∫_x^1 ν(s, t) h₀_{xy}(s, t) ds dt = ∫_0^y ∫_x^1 ν(s, t) ĝ(s, t) ds dt` on `[0, 1]²`,
where `0 < c`, `0 ≤ ĝ ≤ C` a.e., and `∫ |ν| ≤ 2 / c`,
`|∫_0^1 ∫_0^1 f(x, y) ν(x, y) dx dy| ≤ C ∫_{|ν| ≤ 1/2} ν² + (4 C / c) ∫_{|ν| > 1/2} |ν|`. -/
theorem lemma_product_bound {ĝ ν : ℝ × ℝ → ℝ} {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hĝ0 : ∀ p, 0 ≤ ĝ p) (hĝ_meas : Measurable ĝ)
    (hĝ_le : ∀ᵐ p ∂Permuton.indep.toMeasure, ĝ p ≤ C)
    (hν_meas : Measurable ν) (hν_int : Integrable ν Permuton.indep.toMeasure)
    (hν_l1 : ∫ p, |ν p| ∂Permuton.indep.toMeasure ≤ 2 / c) :
    let f : ℝ → ℝ → ℝ := fun x₀ y₀ ↦ ∫ t in (0 : ℝ)..y₀, ∫ s in x₀..1, ν (s, t) * ĝ (s, t)
    |∫ y₀ in (0 : ℝ)..1, ∫ x₀ in (0 : ℝ)..1, f x₀ y₀ * ν (x₀, y₀)| ≤
      C * (∫ p in {p | |ν p| ≤ 1 / 2}, (ν p) ^ 2 ∂Permuton.indep.toMeasure) +
        (4 * C / c) * (∫ p in {p | 1 / 2 < |ν p|}, |ν p| ∂Permuton.indep.toMeasure) := by
  intro f
  let lam2 := Permuton.indep.toMeasure
  have hprod_int : Integrable (fun p ↦ ν p * ĝ p) lam2 := by
    refine (hν_int.abs.const_mul C).mono' (hν_meas.mul hĝ_meas).aestronglyMeasurable ?_
    filter_upwards [hĝ_le] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hĝ0 p), mul_comm]
    exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)
  have hf_eq : ∀ x₀ ∈ Set.Icc (0 : ℝ) 1, ∀ y₀ ∈ Set.Icc (0 : ℝ) 1,
      f x₀ y₀ = ∫ p in Set.Icc x₀ 1 ×ˢ Set.Icc 0 y₀, ν p * ĝ p ∂lam2 := fun x₀ hx₀ y₀ hy₀ ↦
    (setIntegral_rect_indep hprod_int hx₀.1 hx₀.2 le_rfl le_rfl hy₀.1 hy₀.2).symm
  have hf_bound : ∀ x₀ ∈ Set.Icc (0 : ℝ) 1, ∀ y₀ ∈ Set.Icc (0 : ℝ) 1,
      |f x₀ y₀| ≤ C * ∫ q, |ν q| ∂lam2 := fun x₀ hx₀ y₀ hy₀ ↦ by
    rw [hf_eq x₀ hx₀ y₀ hy₀]
    calc |∫ p in Set.Icc x₀ 1 ×ˢ Set.Icc 0 y₀, ν p * ĝ p ∂lam2|
        ≤ ∫ p in Set.Icc x₀ 1 ×ˢ Set.Icc 0 y₀, |ν p * ĝ p| ∂lam2 := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (f := fun p ↦ ν p * ĝ p)
        _ ≤ ∫ p, |ν p * ĝ p| ∂lam2 :=
          setIntegral_le_integral hprod_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
        _ ≤ ∫ p, C * |ν p| ∂lam2 := by
          refine integral_mono_ae hprod_int.abs (hν_int.abs.const_mul C) ?_
          filter_upwards [hĝ_le] with p hp
          rw [abs_mul, abs_of_nonneg (hĝ0 p), mul_comm]
          exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)
        _ = C * ∫ q, |ν q| ∂lam2 := integral_const_mul C _
  -- Express `(x₀, y₀) ↦ f x₀ y₀` on `[0, 1]²` as a Fubini section so it is a.e.-measurable.
  let F_kl : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun pq ↦
    if pq.1.1 ≤ pq.2.1 ∧ pq.2.1 ≤ 1 ∧ 0 ≤ pq.2.2 ∧ pq.2.2 ≤ pq.1.2 then
      ν pq.2 * ĝ pq.2 else 0
  have hF_meas : Measurable F_kl :=
    Measurable.ite
      ((measurableSet_le (measurable_fst.comp measurable_fst)
          (measurable_fst.comp measurable_snd)).inter
        ((measurableSet_le (measurable_fst.comp measurable_snd) measurable_const).inter
          ((measurableSet_le measurable_const (measurable_snd.comp measurable_snd)).inter
            (measurableSet_le (measurable_snd.comp measurable_snd)
              (measurable_snd.comp measurable_fst)))))
      ((hν_meas.mul hĝ_meas).comp measurable_snd) measurable_const
  let φ : ℝ × ℝ → ℝ := fun p ↦ ∫ q, F_kl (p, q) ∂lam2
  have hφ_meas : Measurable φ := hF_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hφ_ae : ∀ᵐ p ∂lam2, φ p = f p.1 p.2 := by
    filter_upwards [Permuton.indep.isPermuton.ae_mem_Icc] with p ⟨hp1, hp2⟩
    rw [hf_eq p.1 hp1 p.2 hp2, ← integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    dsimp only [F_kl]
    by_cases hq : q ∈ Set.Icc p.1 1 ×ˢ Set.Icc 0 p.2
    · have hc : p.1 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ p.2 := ⟨hq.1.1, hq.1.2, hq.2.1, hq.2.2⟩
      rw [ite_eq_left hc, Set.indicator_of_mem hq]
    · have hn : ¬ (p.1 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ p.2) :=
        fun ⟨h1, h2, h3, h4⟩ ↦ hq ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      rw [ite_eq_right hn, Set.indicator_of_notMem hq]
  let w : ℝ × ℝ → ℝ := fun p ↦ f p.1 p.2 * ν p
  have hw_ae : (fun p ↦ φ p * ν p) =ᵐ[lam2] w := by
    filter_upwards [hφ_ae] with p hp; dsimp only [w]; rw [hp]
  have hw_meas : AEStronglyMeasurable w lam2 :=
    ((hφ_meas.mul hν_meas).aestronglyMeasurable).congr hw_ae
  have hw_bound : ∀ᵐ p ∂lam2, |w p| ≤ (C * ∫ q, |ν q| ∂lam2) * |ν p| := by
    filter_upwards [Permuton.indep.isPermuton.ae_mem_Icc] with p ⟨hp1, hp2⟩
    dsimp only [w]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hf_bound p.1 hp1 p.2 hp2) (abs_nonneg _)
  have hw_int : Integrable w lam2 := by
    refine (hν_int.abs.const_mul (C * ∫ q, |ν q| ∂lam2)).mono' hw_meas ?_
    filter_upwards [hw_bound] with p hp
    rwa [Real.norm_eq_abs]
  have hdbl : (∫ y₀ in (0 : ℝ)..1, ∫ x₀ in (0 : ℝ)..1, f x₀ y₀ * ν (x₀, y₀)) = ∫ p, w p ∂lam2 := by
    have hw_prod : Integrable w (unitUniformMeasure.prod unitUniformMeasure) :=
      Permuton.indep_def ▸ hw_int
    dsimp only [lam2]
    rw [Permuton.indep_def, integral_prod_symm w hw_prod]
    simp_rw [integral_unitUniformMeasure]
    rfl
  rw [hdbl]
  exact abs_integral_le_quad_lin_split hc hC hν_meas hν_int hν_l1 hw_meas hw_bound

/-- Weighted companion to Lemma 3.17 (`6v_perm4.tex:601-621`): multiplying the integrand by
`0 ≤ ĝ ≤ C` a.e. replaces `C` by `C ^ 2`
(`|∫ ĝ f ν| ≤ C² ∫_{|ν| ≤ 1/2} ν² + (4 C² / c) ∫_{|ν| > 1/2} |ν|`). -/
theorem lemma_weighted_product_bound {ĝ ν : ℝ × ℝ → ℝ} {c C : ℝ} (hc : 0 < c) (_hC : 0 ≤ C)
    (hĝ0 : ∀ p, 0 ≤ ĝ p) (hĝ_meas : Measurable ĝ)
    (hĝ_le : ∀ᵐ p ∂Permuton.indep.toMeasure, ĝ p ≤ C)
    (hν_meas : Measurable ν) (hν_int : Integrable ν Permuton.indep.toMeasure)
    (hν_l1 : ∫ p, |ν p| ∂Permuton.indep.toMeasure ≤ 2 / c)
    {f : ℝ → ℝ → ℝ} (hf_cont : Continuous (Function.uncurry f))
    (hf_eq : ∀ x₀ ∈ Set.Icc (0 : ℝ) 1, ∀ y₀ ∈ Set.Icc (0 : ℝ) 1,
      f x₀ y₀ = ∫ t in (0 : ℝ)..y₀, ∫ s in x₀..1, ν (s, t) * ĝ (s, t)) :
    |∫ p, ĝ p * f p.1 p.2 * ν p ∂Permuton.indep.toMeasure| ≤
      C ^ 2 * (∫ p in {p | |ν p| ≤ 1 / 2}, (ν p) ^ 2 ∂Permuton.indep.toMeasure) +
        (4 * C ^ 2 / c) * (∫ p in {p | 1 / 2 < |ν p|}, |ν p| ∂Permuton.indep.toMeasure) := by
  let lam2 := Permuton.indep.toMeasure
  have hprod_int : Integrable (fun p ↦ ν p * ĝ p) lam2 := by
    refine (hν_int.abs.const_mul C).mono' (hν_meas.mul hĝ_meas).aestronglyMeasurable ?_
    filter_upwards [hĝ_le] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hĝ0 p), mul_comm]
    exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)
  have hf_bound : ∀ x₀ ∈ Set.Icc (0 : ℝ) 1, ∀ y₀ ∈ Set.Icc (0 : ℝ) 1,
      |f x₀ y₀| ≤ C * ∫ q, |ν q| ∂lam2 := fun x₀ hx₀ y₀ hy₀ ↦ by
    rw [hf_eq x₀ hx₀ y₀ hy₀,
      ← setIntegral_rect_indep hprod_int hx₀.1 hx₀.2 le_rfl le_rfl hy₀.1 hy₀.2]
    calc |∫ p in Set.Icc x₀ 1 ×ˢ Set.Icc 0 y₀, ν p * ĝ p ∂lam2|
        ≤ ∫ p in Set.Icc x₀ 1 ×ˢ Set.Icc 0 y₀, |ν p * ĝ p| ∂lam2 := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (f := fun p ↦ ν p * ĝ p)
        _ ≤ ∫ p, |ν p * ĝ p| ∂lam2 :=
          setIntegral_le_integral hprod_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
        _ ≤ ∫ p, C * |ν p| ∂lam2 := by
          refine integral_mono_ae hprod_int.abs (hν_int.abs.const_mul C) ?_
          filter_upwards [hĝ_le] with p hp
          rw [abs_mul, abs_of_nonneg (hĝ0 p), mul_comm]
          exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)
        _ = C * ∫ q, |ν q| ∂lam2 := integral_const_mul C _
  have hw_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ĝ p * f p.1 p.2 * ν p) lam2 :=
    ((hĝ_meas.mul hf_cont.measurable).mul hν_meas).aestronglyMeasurable
  have hw_bound : ∀ᵐ p ∂lam2,
      |ĝ p * f p.1 p.2 * ν p| ≤ (C ^ 2 * ∫ q, |ν q| ∂lam2) * |ν p| := by
    filter_upwards [Permuton.indep.isPermuton.ae_mem_Icc, hĝ_le] with p ⟨hp1, hp2⟩ hgp
    rw [abs_mul, abs_mul, abs_of_nonneg (hĝ0 p)]
    have h1 : ĝ p * |f p.1 p.2| ≤ C * (C * ∫ q, |ν q| ∂lam2) :=
      mul_le_mul hgp (hf_bound p.1 hp1 p.2 hp2) (abs_nonneg _) ((hĝ0 p).trans hgp)
    calc ĝ p * |f p.1 p.2| * |ν p|
        ≤ (C * (C * ∫ q, |ν q| ∂lam2)) * |ν p| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = (C ^ 2 * ∫ q, |ν q| ∂lam2) * |ν p| := by ring
  exact abs_integral_le_quad_lin_split hc (sq_nonneg C) hν_meas hν_int hν_l1 hw_meas hw_bound

/-! ### 3. Bilinear Height Identities and Lemma 3.18 (`Lemma_EL_vanish`, `6v_perm4.tex:652-657`) -/

/-- Symmetry of the height-permuton pairing: for any two height functions `h₁, h₂ : HeightFun`,
`∫ p, h₁ p.1 p.2 ∂μ_{h₂} = ∫ q, h₂ q.1 q.2 ∂μ_{h₁}`. -/
theorem integral_heightFun_comm (h₁ h₂ : HeightFun) :
    ∫ p, h₁ p.1 p.2 ∂h₂.toPermuton.toMeasure =
      ∫ q, h₂ q.1 q.2 ∂h₁.toPermuton.toMeasure := by
  let μ₁ := h₁.toPermuton.toMeasure
  let μ₂ := h₂.toPermuton.toMeasure
  let K : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun pq ↦
    if pq.1.1 ≤ pq.2.1 ∧ pq.2.2 ≤ pq.1.2 then 1 else 0
  have hK_meas : Measurable K :=
    Measurable.ite
      ((measurableSet_le (measurable_fst.comp measurable_fst)
          (measurable_fst.comp measurable_snd)).inter
        (measurableSet_le (measurable_snd.comp measurable_snd)
          (measurable_snd.comp measurable_fst)))
      measurable_const measurable_const
  have hK_int : Integrable K (μ₁.prod μ₂) := by
    refine Integrable.of_bound hK_meas.aestronglyMeasurable 1 (ae_of_all _ fun pq ↦ ?_)
    dsimp only [K]; split_ifs <;> simp
  -- Section along `p` gives `h₂ p.1 p.2` for `μ₁`-a.e. `p`.
  have hsec_p : ∫ p, (∫ q, K (p, q) ∂μ₂) ∂μ₁ = ∫ p, h₂ p.1 p.2 ∂μ₁ := by
    refine integral_congr_ae ?_
    filter_upwards [h₁.toPermuton.ae_mem_Icc] with p ⟨hp1, hp2⟩
    have hind : (fun q : ℝ × ℝ ↦ K (p, q)) =
        (Set.Ici p.1 ×ˢ Set.Iic p.2).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ⟨a, b⟩; simp [K, Set.indicator]
    rw [hind, integral_indicator (measurableSet_Ici.prod measurableSet_Iic), setIntegral_const,
      smul_eq_mul, mul_one]
    have heq_m : μ₂ (Set.Ici p.1 ×ˢ Set.Iic p.2) = μ₂ (Set.Icc p.1 1 ×ˢ Set.Icc 0 p.2) := by
      have hsub : Set.Icc p.1 1 ×ˢ Set.Icc 0 p.2 ⊆ Set.Ici p.1 ×ˢ Set.Iic p.2 :=
        Set.prod_mono (fun _ ha ↦ ha.1) (fun _ hb ↦ hb.2)
      have hdiff : (Set.Ici p.1 ×ˢ Set.Iic p.2) \ (Set.Icc p.1 1 ×ˢ Set.Icc 0 p.2) ⊆
          (Set.Icc 0 1 ×ˢ Set.Icc 0 1)ᶜ := by
        rintro z ⟨hz1, hz2⟩ hz_sq
        exact hz2 ⟨⟨hz1.1, hz_sq.1.2⟩, ⟨hz_sq.2.1, hz1.2⟩⟩
      have hnull := measure_mono_null hdiff h₂.toPermuton.isPermuton.measure_compl_Icc_prod_Icc
      rw [← Set.union_sdiff_cancel hsub,
        measure_union disjoint_sdiff_self_right
          ((measurableSet_Ici.prod measurableSet_Iic).diff
            (measurableSet_Icc.prod measurableSet_Icc)), hnull, add_zero]
    rw [measureReal_def, heq_m, ← measureReal_def]
    exact h₂.measureReal_Icc_one_prod_zero_toPermuton hp1 hp2
  -- Section along `q` gives `q.1 - q.2 + h₁ q.1 q.2` for `μ₂`-a.e. `q`, whose `μ₂`-integral is
  -- `∫ q, h₁ q.1 q.2 ∂μ₂` by uniform marginals.
  have hsec_q : ∫ q, (∫ p, K (p, q) ∂μ₁) ∂μ₂ = ∫ q, h₁ q.1 q.2 ∂μ₂ := by
    have hae : ∀ᵐ q ∂μ₂, ∫ p, K (p, q) ∂μ₁ = (q.1 - q.2) + h₁ q.1 q.2 := by
      filter_upwards [h₂.toPermuton.ae_mem_Icc] with q ⟨hq1, hq2⟩
      have hind : (fun p : ℝ × ℝ ↦ K (p, q)) =
          (Set.Iic q.1 ×ˢ Set.Ici q.2).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ⟨a, b⟩; simp [K, Set.indicator]
      rw [hind, integral_indicator (measurableSet_Iic.prod measurableSet_Ici), setIntegral_const,
        smul_eq_mul, mul_one]
      have heq_m : μ₁ (Set.Iic q.1 ×ˢ Set.Ici q.2) = μ₁ (Set.Icc 0 q.1 ×ˢ Set.Icc q.2 1) := by
        have hsub : Set.Icc 0 q.1 ×ˢ Set.Icc q.2 1 ⊆ Set.Iic q.1 ×ˢ Set.Ici q.2 :=
          Set.prod_mono (fun _ ha ↦ ha.2) (fun _ hb ↦ hb.1)
        have hdiff : (Set.Iic q.1 ×ˢ Set.Ici q.2) \ (Set.Icc 0 q.1 ×ˢ Set.Icc q.2 1) ⊆
            (Set.Icc 0 1 ×ˢ Set.Icc 0 1)ᶜ := by
          rintro z ⟨hz1, hz2⟩ hz_sq
          exact hz2 ⟨⟨hz_sq.1.1, hz1.1⟩, ⟨hz1.2, hz_sq.2.2⟩⟩
        have hnull := measure_mono_null hdiff h₁.toPermuton.isPermuton.measure_compl_Icc_prod_Icc
        rw [← Set.union_sdiff_cancel hsub,
          measure_union disjoint_sdiff_self_right
            ((measurableSet_Iic.prod measurableSet_Ici).diff
              (measurableSet_Icc.prod measurableSet_Icc)), hnull, add_zero]
      rw [measureReal_def, heq_m, ← measureReal_def,
        h₁.measureReal_rect_toPermuton le_rfl hq1.1 hq1.2 hq2.1 hq2.2 le_rfl,
        h₁.zero_left q.2 hq2, h₁.one_right q.1 hq1, h₁.zero_left 1 ⟨zero_le_one, le_rfl⟩]
      ring
    rw [integral_congr_ae hae]
    have hfst_int : Integrable Prod.fst μ₂ := by
      refine Integrable.of_bound measurable_fst.aestronglyMeasurable 1 ?_
      filter_upwards [h₂.toPermuton.ae_mem_Icc] with q ⟨hq1, _⟩
      rw [Real.norm_eq_abs, abs_of_nonneg hq1.1]; exact hq1.2
    have hsnd_int : Integrable Prod.snd μ₂ := by
      refine Integrable.of_bound measurable_snd.aestronglyMeasurable 1 ?_
      filter_upwards [h₂.toPermuton.ae_mem_Icc] with q ⟨_, hq2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg hq2.1]; exact hq2.2
    have hh1_int : Integrable (fun q : ℝ × ℝ ↦ h₁ q.1 q.2) μ₂ := by
      refine Integrable.of_bound h₁.continuous_uncurry.aestronglyMeasurable 1
        (ae_of_all _ fun q ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (h₁.mem_Icc_zero_one q.1 q.2).1]
      exact (h₁.mem_Icc_zero_one q.1 q.2).2
    have hs1 := integral_add (hfst_int.sub hsnd_int) hh1_int
    have hs2 := integral_sub hfst_int hsnd_int
    dsimp only [Pi.add_apply, Pi.sub_apply] at hs1 hs2
    rw [hs1, hs2]
    have hfst_val : ∫ q, q.1 ∂μ₂ = 1 / 2 := by
      have hm := integral_map (μ := μ₂) measurable_fst.aemeasurable
        (f := id) measurable_id.aestronglyMeasurable
      dsimp only [id_eq] at hm
      rw [← hm, show μ₂.map Prod.fst = unitUniformMeasure from h₂.toPermuton.fst_toMeasure,
        integral_unitUniformMeasure, integral_id]
      norm_num
    have hsnd_val : ∫ q, q.2 ∂μ₂ = 1 / 2 := by
      have hm := integral_map (μ := μ₂) measurable_snd.aemeasurable
        (f := id) measurable_id.aestronglyMeasurable
      dsimp only [id_eq] at hm
      rw [← hm, show μ₂.map Prod.snd = unitUniformMeasure from h₂.toPermuton.snd_toMeasure,
        integral_unitUniformMeasure, integral_id]
      norm_num
    rw [hfst_val, hsnd_val]; ring
  exact hsec_q.symm.trans ((integral_prod_symm K hK_int).symm.trans
    ((integral_prod K hK_int).trans hsec_p))

private lemma deriv_fst_bounds (h : HeightFun) (x y : ℝ) :
    -1 ≤ deriv (fun s ↦ h s y) x ∧ deriv (fun s ↦ h s y) x ≤ 0 := by
  have hnorm : ‖deriv (fun s ↦ h s y) x‖ ≤ (1 : NNReal) :=
    norm_deriv_le_of_lipschitz (h.lipschitz_fst y)
  rw [Real.norm_eq_abs, NNReal.coe_one] at hnorm
  exact ⟨(abs_le.mp hnorm).1, (h.antitone_fst y).deriv_nonpos⟩

private lemma deriv_snd_bounds (h : HeightFun) (x y : ℝ) :
    0 ≤ deriv (fun t ↦ h x t) y ∧ deriv (fun t ↦ h x t) y ≤ 1 := by
  have hnorm : ‖deriv (fun t ↦ h x t) y‖ ≤ (1 : NNReal) :=
    norm_deriv_le_of_lipschitz (h.lipschitz_snd x)
  rw [Real.norm_eq_abs, NNReal.coe_one] at hnorm
  exact ⟨(h.monotone_snd x).deriv_nonneg, (abs_le.mp hnorm).2⟩

/-- Bilinear integration-by-parts identity generalizing `heightQuadTerm_eq_half_sub_integral`:
for any `h_a, h_b : HeightFun`,
`∫_0^1 ∫_0^1 (-∂_x h_a(x, y) ∂_y h_b(x, y)) dx dy = 1 / 2 - ∫ p, h_a p.1 p.2 ∂μ_{h_b}`. -/
theorem bilinear_deriv_heightFun (h_a h_b : HeightFun) :
    (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
      -deriv (fun s ↦ h_a s y) x * deriv (fun t ↦ h_b x t) y) =
      1 / 2 - ∫ p, h_a p.1 p.2 ∂h_b.toPermuton.toMeasure := by
  let μ := h_b.toPermuton.toMeasure
  let lam1 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hlam1_prob : IsProbabilityMeasure lam1 :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]; simp⟩
  have hmeas_x : Measurable (fun p : ℝ × ℝ ↦ deriv (fun s ↦ h_a s p.2) p.1) := by
    have hf : Continuous (Function.uncurry fun y x ↦ h_a x y) :=
      h_a.continuous_uncurry.comp continuous_swap
    exact (measurable_deriv_with_param hf).comp measurable_swap
  have hmeas_y : Measurable (fun p : ℝ × ℝ ↦ deriv (fun t ↦ h_b p.1 t) p.2) :=
    measurable_deriv_with_param h_b.continuous_uncurry
  have hnu_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (μ.restrict (Set.Ici x ×ˢ Set.univ)).map Prod.snd =
        lam1.withDensity (fun y ↦ ENNReal.ofReal (deriv (fun v ↦ h_b x v) y)) := fun x hx ↦ by
    let νx := (μ.restrict (Set.Ici x ×ˢ Set.univ)).map Prod.snd
    let σx := lam1.withDensity (fun y ↦ ENNReal.ofReal (deriv (fun v ↦ h_b x v) y))
    have hd_meas : Measurable (fun y ↦ deriv (fun v ↦ h_b x v) y) :=
      hmeas_y.comp (measurable_const.prodMk measurable_id)
    have hν_fin : IsFiniteMeasure νx := Measure.isFiniteMeasure_map _ _
    have hσ_fin : IsFiniteMeasure σx := by
      refine ⟨?_⟩
      calc σx Set.univ
          = ∫⁻ y, ENNReal.ofReal (deriv (fun v ↦ h_b x v) y) ∂lam1 :=
            withDensity_apply _ MeasurableSet.univ |>.trans (by rw [Measure.restrict_univ])
        _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂lam1 :=
            lintegral_mono fun y ↦ by
              simpa using ENNReal.ofReal_le_ofReal (deriv_snd_bounds h_b x y).2
        _ = 1 := by simp
        _ < ⊤ := ENNReal.one_lt_top
    refine Measure.ext_of_Iic νx σx fun y₀ ↦ ?_
    have hν_apply : ∀ c : ℝ, νx (Set.Iic c) = μ (Set.Ici x ×ˢ Set.Iic c) := fun c ↦ by
      rw [Measure.map_apply measurable_snd measurableSet_Iic,
        Measure.restrict_apply (measurableSet_Iic.preimage measurable_snd)]
      congr 1; ext ⟨s, t⟩; simp [and_comm]
    by_cases hy0 : y₀ < 0
    · have h1 : νx (Set.Iic y₀) = 0 := by
        rw [hν_apply y₀]
        refine measure_mono_null (fun p hp ↦ ?_)
          h_b.toPermuton.isPermuton.measure_compl_Icc_prod_Icc
        intro hmem
        simp only [Set.mem_prod, Set.mem_Ici, Set.mem_Iic, Set.mem_Icc] at hp hmem
        linarith
      have h2 : σx (Set.Iic y₀) = 0 := by
        rw [withDensity_apply _ measurableSet_Iic]
        have hemp : Set.Icc (0 : ℝ) 1 ∩ Set.Iic y₀ = ∅ :=
          Set.eq_empty_of_forall_notMem fun t ⟨ht0, hty⟩ ↦ by
            linarith [(Set.mem_Icc.mp ht0).1, Set.mem_Iic.mp hty]
        have hres : lam1.restrict (Set.Iic y₀) = 0 := by
          rw [Measure.restrict_restrict measurableSet_Iic, Set.inter_comm, hemp,
            Measure.restrict_empty]
        simp [hres]
      rw [h1, h2]
    · push Not at hy0
      have hclamp : ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
          νx.real (Set.Iic b) = h_b x b ∧ σx.real (Set.Iic b) = h_b x b := fun b hb0 hb1 ↦ by
        have hν_b : νx.real (Set.Iic b) = h_b x b := by
          have heq_meas : μ (Set.Ici x ×ˢ Set.Iic b) = μ (Set.Icc x 1 ×ˢ Set.Icc 0 b) := by
            have hsub : Set.Icc x 1 ×ˢ Set.Icc 0 b ⊆ Set.Ici x ×ˢ Set.Iic b :=
              Set.prod_mono (fun _ ha ↦ ha.1) (fun _ ht ↦ ht.2)
            have hdiff : (Set.Ici x ×ˢ Set.Iic b) \ (Set.Icc x 1 ×ˢ Set.Icc 0 b) ⊆
                (Set.Icc 0 1 ×ˢ Set.Icc 0 1)ᶜ := by
              rintro p ⟨hp1, hp2⟩ hmem
              exact hp2 ⟨⟨hp1.1, hmem.1.2⟩, ⟨hmem.2.1, hp1.2⟩⟩
            have hnull :=
              measure_mono_null hdiff h_b.toPermuton.isPermuton.measure_compl_Icc_prod_Icc
            rw [← Set.union_sdiff_cancel hsub,
              measure_union disjoint_sdiff_self_right
                ((measurableSet_Ici.prod measurableSet_Iic).diff
                  (measurableSet_Icc.prod measurableSet_Icc)), hnull, add_zero]
          rw [measureReal_def, hν_apply b, heq_meas, ← measureReal_def]
          exact h_b.measureReal_Icc_one_prod_zero_toPermuton hx ⟨hb0, hb1⟩
        have hσ_b : σx.real (Set.Iic b) = h_b x b := by
          have hinter : Set.Iic b ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 b := by
            ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
            exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hb1⟩⟩
          have hac_y : AbsolutelyContinuousOnInterval (fun v ↦ h_b x v) 0 b :=
            ((h_b.lipschitz_snd x).lipschitzOnWith).absolutelyContinuousOnInterval
          have hftc := hac_y.integral_deriv_eq_sub
          rw [h_b.apply_zero_right x, sub_zero, intervalIntegral.integral_of_le hb0,
            ← integral_Icc_eq_integral_Ioc] at hftc
          have hint_d : IntegrableOn (deriv (fun v ↦ h_b x v)) (Set.Icc 0 b) volume := by
            refine IntegrableOn.of_bound (by simp) hd_meas.aestronglyMeasurable 1
              (ae_of_all _ fun t ↦ ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (deriv_snd_bounds h_b x t).1]
            exact (deriv_snd_bounds h_b x t).2
          rw [measureReal_def, withDensity_apply _ measurableSet_Iic,
            Measure.restrict_restrict measurableSet_Iic, hinter,
            ← ofReal_integral_eq_lintegral_ofReal hint_d
              (ae_of_all _ fun t ↦ (deriv_snd_bounds h_b x t).1),
            hftc, ENNReal.toReal_ofReal (h_b.mem_Icc_zero_one x b).1]
        exact ⟨hν_b, hσ_b⟩
      by_cases hy1 : y₀ ≤ 1
      · obtain ⟨h1, h2⟩ := hclamp y₀ hy0 hy1
        rw [← ENNReal.ofReal_toReal (measure_ne_top νx _),
          ← ENNReal.ofReal_toReal (measure_ne_top σx _)]
        exact congrArg ENNReal.ofReal (h1.trans h2.symm)
      · push Not at hy1
        have hν1 : νx (Set.Iic y₀) = νx (Set.Iic 1) := by
          rw [hν_apply y₀, hν_apply 1]
          have hsub : Set.Ici x ×ˢ Set.Iic 1 ⊆ Set.Ici x ×ˢ Set.Iic y₀ :=
            Set.prod_mono Subset.rfl (Set.Iic_subset_Iic.mpr hy1.le)
          have hdiff : (Set.Ici x ×ˢ Set.Iic y₀) \ (Set.Ici x ×ˢ Set.Iic 1) ⊆
              (Set.Icc 0 1 ×ˢ Set.Icc 0 1)ᶜ := by
            rintro p ⟨hp1, hp2⟩ hmem
            exact hp2 ⟨hp1.1, hmem.2.2⟩
          have hnull := measure_mono_null hdiff h_b.toPermuton.isPermuton.measure_compl_Icc_prod_Icc
          rw [← Set.union_sdiff_cancel hsub,
            measure_union disjoint_sdiff_self_right
              ((measurableSet_Ici.prod measurableSet_Iic).diff
                (measurableSet_Ici.prod measurableSet_Iic)), hnull, add_zero]
        have hσ1 : σx (Set.Iic y₀) = σx (Set.Iic 1) := by
          rw [withDensity_apply _ measurableSet_Iic, withDensity_apply _ measurableSet_Iic,
            Measure.restrict_restrict measurableSet_Iic,
            Measure.restrict_restrict measurableSet_Iic]
          have hi1 : Set.Iic y₀ ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 1 :=
            Set.inter_eq_right.mpr fun t ht ↦ ht.2.trans hy1.le
          have hi2 : Set.Iic 1 ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 1 :=
            Set.inter_eq_right.mpr fun t ht ↦ ht.2
          rw [hi1, hi2]
        obtain ⟨h1, h2⟩ := hclamp 1 zero_le_one le_rfl
        rw [hν1, hσ1, ← ENNReal.ofReal_toReal (measure_ne_top νx _),
          ← ENNReal.ofReal_toReal (measure_ne_top σx _)]
        exact congrArg ENNReal.ofReal (h1.trans h2.symm)
  let F : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
    if q.2 ≤ q.1.1 then -deriv (fun u ↦ h_a u q.1.2) q.2 else 0
  have hF_meas : Measurable F := by
    refine Measurable.ite (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
      ?_ measurable_const
    exact (hmeas_x.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).neg
  have hF_bnd : ∀ q, 0 ≤ F q ∧ F q ≤ 1 := fun q ↦ by
    dsimp only [F]
    split_ifs
    · obtain ⟨h1, h2⟩ := deriv_fst_bounds h_a q.2 q.1.2; exact ⟨by linarith, by linarith⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hF_int : Integrable F (μ.prod lam1) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hF_bnd q).1]; exact (hF_bnd q).2
  have h_lhs : ∫ p, (∫ x, F (p, x) ∂lam1) ∂μ = 1 / 2 - ∫ p, h_a p.1 p.2 ∂μ := by
    have hae : ∀ᵐ p ∂μ, ∫ x, F (p, x) ∂lam1 = p.2 - h_a p.1 p.2 := by
      filter_upwards [h_b.toPermuton.ae_mem_Icc] with p ⟨hp1, hp2⟩
      have h_ind : ∀ x : ℝ, F (p, x) =
          (Set.Iic p.1).indicator (fun x ↦ -deriv (fun u ↦ h_a u p.2) x) x := fun x ↦ by
        simp [F, Set.indicator]
      simp_rw [h_ind]
      rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
      have hinter : Set.Iic p.1 ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 p.1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hp1.2⟩⟩
      rw [hinter, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hp1.1,
        intervalIntegral.integral_neg]
      have hac_x : AbsolutelyContinuousOnInterval (fun u ↦ h_a u p.2) 0 p.1 :=
        ((h_a.lipschitz_fst p.2).lipschitzOnWith).absolutelyContinuousOnInterval
      rw [hac_x.integral_deriv_eq_sub, h_a.zero_left p.2 hp2]
      ring
    rw [integral_congr_ae hae]
    have hp2_int : Integrable Prod.snd μ := by
      refine Integrable.of_bound measurable_snd.aestronglyMeasurable 1 ?_
      filter_upwards [h_b.toPermuton.ae_mem_Icc] with p ⟨_, hp2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg hp2.1]; exact hp2.2
    have hha_int : Integrable (fun p : ℝ × ℝ ↦ h_a p.1 p.2) μ := by
      refine Integrable.of_bound h_a.continuous_uncurry.aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (h_a.mem_Icc_zero_one p.1 p.2).1]
      exact (h_a.mem_Icc_zero_one p.1 p.2).2
    rw [integral_sub hp2_int hha_int]
    have hsnd : ∫ p, p.2 ∂μ = 1 / 2 := by
      have hmap : ∫ p, p.2 ∂μ = ∫ y, y ∂(μ.map Prod.snd) :=
        (integral_map measurable_snd.aemeasurable measurable_id.aestronglyMeasurable).symm
      rw [hmap, show μ.map Prod.snd = unitUniformMeasure from h_b.toPermuton.snd_toMeasure,
        integral_unitUniformMeasure, integral_id]
      norm_num
    rw [hsnd]
  have h_rhs : ∫ x, (∫ p, F (p, x) ∂μ) ∂lam1 =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
        -deriv (fun s ↦ h_a s y) x * deriv (fun t ↦ h_b x t) y := by
    have hx_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        ∫ p, F (p, x) ∂μ =
          ∫ y in (0 : ℝ)..1, -deriv (fun u ↦ h_a u y) x * deriv (fun v ↦ h_b x v) y :=
      fun x hx ↦ by
        have h_ind : (fun p : ℝ × ℝ ↦ F (p, x)) =
            (Set.Ici x ×ˢ Set.univ).indicator (fun p : ℝ × ℝ ↦ -deriv (fun u ↦ h_a u p.2) x) := by
          ext ⟨s, t⟩; simp [F, Set.indicator]
        rw [h_ind, integral_indicator (measurableSet_Ici.prod MeasurableSet.univ)]
        have hfx_meas : Measurable (fun y : ℝ ↦ -deriv (fun u ↦ h_a u y) x) :=
          (hmeas_x.comp (measurable_const.prodMk measurable_id)).neg
        rw [← integral_map measurable_snd.aemeasurable hfx_meas.aestronglyMeasurable,
          hnu_eq x hx]
        have hd_meas : Measurable (fun y ↦ deriv (fun v ↦ h_b x v) y) :=
          hmeas_y.comp (measurable_const.prodMk measurable_id)
        have hwd := integral_withDensity_eq_integral_toReal_smul (μ := lam1)
          (f := fun y ↦ ENNReal.ofReal (deriv (fun v ↦ h_b x v) y))
          (ENNReal.measurable_ofReal.comp hd_meas) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
          (fun y ↦ -deriv (fun u ↦ h_a u y) x)
        rw [hwd]
        have hcongr_y : ∀ y : ℝ,
            (ENNReal.ofReal (deriv (fun v ↦ h_b x v) y)).toReal • (-deriv (fun u ↦ h_a u y) x) =
              -deriv (fun u ↦ h_a u y) x * deriv (fun v ↦ h_b x v) y := fun y ↦ by
          rw [ENNReal.toReal_ofReal (deriv_snd_bounds h_b x y).1, smul_eq_mul, mul_comm]
        simp_rw [hcongr_y]
        rw [show lam1 = volume.restrict (Set.Icc (0 : ℝ) 1) from rfl,
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    rw [show lam1 = volume.restrict (Set.Icc (0 : ℝ) 1) from rfl,
      setIntegral_congr_fun measurableSet_Icc hx_eq, integral_Icc_eq_integral_Ioc]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine integral_integral_swap ?_
    have : IsFiniteMeasure ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
        (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]; simp⟩
      infer_instance
    refine Integrable.of_bound (hmeas_x.neg.mul hmeas_y).aestronglyMeasurable
      1 (ae_of_all _ fun p ↦ ?_)
    obtain ⟨hx1, hx2⟩ := deriv_fst_bounds h_a p.1 p.2
    obtain ⟨hy1, hy2⟩ := deriv_snd_bounds h_b p.1 p.2
    have h0 : 0 ≤ -deriv (fun s ↦ h_a s p.2) p.1 * deriv (fun t ↦ h_b p.1 t) p.2 :=
      mul_nonneg (by linarith) hy1
    have h1 : -deriv (fun s ↦ h_a s p.2) p.1 * deriv (fun t ↦ h_b p.1 t) p.2 ≤ 1 := by nlinarith
    change ‖-deriv (fun s ↦ h_a s p.2) p.1 * deriv (fun t ↦ h_b p.1 t) p.2‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  exact h_rhs.symm.trans ((integral_prod_symm F hF_int).symm.trans
    ((integral_prod F hF_int).trans h_lhs))

/-- Any Lebesgue density `g` of `h ∈ restrictedHeightSet x y I` vanishes a.e. outside
`openCellDomain x y I`. -/
theorem ae_zero_outside_openCellDomain_of_mem_restrictedHeightSet {k l : ℕ}
    (x : UnitGrid k) (y : UnitGrid l) (I : Matrix (Fin k) (Fin l) Bool) {h : HeightFun}
    (hh : h ∈ restrictedHeightSet x y I) {g : ℝ × ℝ → ℝ} (hg0 : ∀ p, 0 ≤ g p)
    (hg_meas : Measurable g)
    (hdens : h.toPermuton.toMeasure =
      Permuton.indep.toMeasure.withDensity (fun p ↦ ENNReal.ofReal (g p))) :
    ∀ᵐ p ∂Permuton.indep.toMeasure, p ∉ openCellDomain x y I → g p = 0 := by
  let lam2 := Permuton.indep.toMeasure
  have hcell0 : ∀ (u : Fin k) (v : Fin l), I u v = false →
      ∀ᵐ p ∂lam2, p ∈ cellIoo x y u v → g p = 0 := fun u v hIf ↦ by
    have hm0 : h.toPermuton.toMeasure (cellIcc x y u v) = 0 :=
      (mem_restrictedHeightSet_iff_measure_cellIcc_eq_zero x y I h).mp hh u v hIf
    rw [hdens, withDensity_apply _ (measurableSet_cellIcc x y u v),
      lintegral_eq_zero_iff (by fun_prop)] at hm0
    have hae_cc : ∀ᵐ p ∂lam2, p ∈ cellIcc x y u v → g p = 0 := by
      filter_upwards [(ae_restrict_iff' (measurableSet_cellIcc x y u v)).mp hm0] with p hp hmem
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp (hp hmem)) (hg0 p)
    filter_upwards [hae_cc] with p hp hmem
    exact hp (cellIoo_subset_cellIcc x y u v hmem)
  have hall_cells : ∀ᵐ p ∂lam2, ∀ (u : Fin k) (v : Fin l),
      I u v = false → p ∈ cellIoo x y u v → g p = 0 :=
    ae_all_iff.mpr fun u ↦ ae_all_iff.mpr fun v ↦ by
      cases hI : I u v
      · exact (hcell0 u v hI).mono fun _ h _ ↦ h
      · exact ae_of_all _ fun _ h ↦ absurd h Bool.false_ne_true.symm
  filter_upwards [IsCellContinuousDensity.ae_mem_iUnion_cellIoo x y, hall_cells]
    with p ⟨u, v, hp_uv⟩ hall hnot_open
  cases hI : I u v
  · exact hall u v hI hp_uv
  · exact absurd (mem_openCellDomain.mpr ⟨u, v, hI, hp_uv⟩) hnot_open

/-- Core Euler–Lagrange identity pairing `log ĝ` against `g₁ - g₂` for any two densities
`g₁, g₂` of height functions in `restrictedHeightSet x y I`:
`∫ p, (g₁ p - g₂ p) * log (ĝ p) ∂lam2 = -2 * r * ∫ p, h₀ p.1 p.2 * (g₁ p - g₂ p) ∂lam2`. -/
theorem integral_diff_mul_log_eq_neg_two_r_integral_height {k l : ℕ}
    (x : UnitGrid k) (y : UnitGrid l) (I : Matrix (Fin k) (Fin l) Bool) {r c C : ℝ} (_hc : 0 < c)
    {h₀ h₁ h₂ : HeightFun} {ĝ g₁ g₂ : ℝ × ℝ → ℝ} {gCell : Fin k → Fin l → ℝ → ℝ → ℝ}
    (hĝ : IsCellContinuousDensity x y I c C h₀ ĝ gCell)
    (hpot : HasAdditiveELPotential x y I r ĝ)
    (hh₁ : h₁ ∈ restrictedHeightSet x y I) (hh₂ : h₂ ∈ restrictedHeightSet x y I)
    (hg₁0 : ∀ p, 0 ≤ g₁ p) (hg₁_meas : Measurable g₁)
    (hdens₁ : h₁.toPermuton.toMeasure =
      Permuton.indep.toMeasure.withDensity (fun p ↦ ENNReal.ofReal (g₁ p)))
    (hg₂0 : ∀ p, 0 ≤ g₂ p) (hg₂_meas : Measurable g₂)
    (hdens₂ : h₂.toPermuton.toMeasure =
      Permuton.indep.toMeasure.withDensity (fun p ↦ ENNReal.ofReal (g₂ p))) :
    Integrable (fun p ↦ (g₁ p - g₂ p) * Real.log (ĝ p)) Permuton.indep.toMeasure ∧
      (∫ p, (g₁ p - g₂ p) * Real.log (ĝ p) ∂Permuton.indep.toMeasure) =
        -2 * r * ∫ p, h₀ p.1 p.2 * (g₁ p - g₂ p) ∂Permuton.indep.toMeasure := by
  let lam2 := Permuton.indep.toMeasure
  obtain ⟨f₁, f₂, hlog_eq, hf₁_int, hf₂_int⟩ := hpot
  -- Identify `s * t - ∫_0^t ∫_0^s (1 - ĝ)` with `t - h₀ s t` on `[0, 1]²`.
  have h1mĝ_int : Integrable (fun p : ℝ × ℝ ↦ 1 - ĝ p) lam2 :=
    (integrable_const 1).sub hĝ.integrable
  have hq_height : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      s * t - (∫ b in (0 : ℝ)..t, ∫ a in (0 : ℝ)..s, (1 - ĝ (a, b))) = t - h₀ s t := by
    intro s hs t ht
    rw [← setIntegral_rect_indep h1mĝ_int le_rfl hs.1 hs.2 le_rfl ht.1 ht.2,
      integral_sub (integrableOn_const (hs := measure_ne_top _ _)) hĝ.integrable.integrableOn,
      setIntegral_const, smul_eq_mul, mul_one]
    have hvol : lam2.real (Set.Icc 0 s ×ˢ Set.Icc 0 t) = s * t := by
      dsimp only [lam2]
      rw [measureReal_def, Permuton.indep_def, Measure.prod_prod, unitUniformMeasure_def,
        Measure.restrict_apply measurableSet_Icc, Measure.restrict_apply measurableSet_Icc,
        Set.inter_eq_left.mpr (Set.Icc_subset_Icc le_rfl hs.2),
        Set.inter_eq_left.mpr (Set.Icc_subset_Icc le_rfl ht.2),
        Real.volume_Icc, Real.volume_Icc, sub_zero, sub_zero, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hs.1, ENNReal.toReal_ofReal ht.1]
    have hwd : ∫ p in Set.Icc 0 s ×ˢ Set.Icc 0 t, ĝ p ∂lam2 =
        h₀.toPermuton.toMeasure.real (Set.Icc 0 s ×ˢ Set.Icc 0 t) := by
      rw [hĝ.toMeasure_eq_withDensity, measureReal_def,
        withDensity_apply _ (measurableSet_Icc.prod measurableSet_Icc),
        ← ofReal_integral_eq_lintegral_ofReal hĝ.integrable.integrableOn (ae_of_all _ hĝ.1),
        ENNReal.toReal_ofReal
          (setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦ hĝ.1 p)]
    rw [hvol, hwd, h₀.measureReal_rect_toPermuton le_rfl hs.1 hs.2 le_rfl ht.1 ht.2,
      h₀.apply_zero_right, h₀.apply_zero_right, h₀.zero_left t ht]
    ring
  -- Marginal helper: for any density `g` of a permuton `h_g`, `g * (f₁ ∘ fst)` and `g * (f₂ ∘ snd)`
  -- are integrable on `lam2` with integrals independent of `h_g`!
  have hmarg_fst : ∀ {h_g : HeightFun} {g : ℝ × ℝ → ℝ}, (∀ p, 0 ≤ g p) → Measurable g →
      h_g.toPermuton.toMeasure = lam2.withDensity (fun p ↦ ENNReal.ofReal (g p)) →
      Integrable (fun p ↦ g p * f₁ p.1) lam2 ∧
        ∫ p, g p * f₁ p.1 ∂lam2 = ∫ s, f₁ s ∂unitUniformMeasure := by
    intro h_g g hg0 hg_m hdens_g
    have hf₁_u : Integrable f₁ unitUniformMeasure := by rwa [unitUniformMeasure_def]
    have hmap_fst : h_g.toPermuton.toMeasure.map Prod.fst = unitUniformMeasure :=
      h_g.toPermuton.fst_toMeasure
    have hf₁_map : Integrable f₁ (h_g.toPermuton.toMeasure.map Prod.fst) := hmap_fst ▸ hf₁_u
    have h_mu_int : Integrable (fun p : ℝ × ℝ ↦ f₁ p.1) h_g.toPermuton.toMeasure :=
      (integrable_map_measure hf₁_map.aestronglyMeasurable measurable_fst.aemeasurable).mp hf₁_map
    have h_mu_val : ∫ p, f₁ p.1 ∂h_g.toPermuton.toMeasure = ∫ s, f₁ s ∂unitUniformMeasure := by
      have hm := integral_map (μ := h_g.toPermuton.toMeasure) measurable_fst.aemeasurable
        (f := f₁) hf₁_map.aestronglyMeasurable
      rw [← hm, hmap_fst]
    rw [hdens_g] at h_mu_int h_mu_val
    have hgm : Measurable fun p ↦ ENNReal.ofReal (g p) := by fun_prop
    have h_smul := (integrable_withDensity_iff_integrable_smul'
      hgm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp h_mu_int
    have h_eq_fn : (fun p : ℝ × ℝ ↦ (ENNReal.ofReal (g p)).toReal • f₁ p.1) =
        fun p ↦ g p * f₁ p.1 := by
      ext p; rw [ENNReal.toReal_ofReal (hg0 p), smul_eq_mul]
    rw [h_eq_fn] at h_smul
    rw [integral_withDensity_eq_integral_toReal_smul hgm
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), h_eq_fn] at h_mu_val
    exact ⟨h_smul, h_mu_val⟩
  have hmarg_snd : ∀ {h_g : HeightFun} {g : ℝ × ℝ → ℝ}, (∀ p, 0 ≤ g p) → Measurable g →
      h_g.toPermuton.toMeasure = lam2.withDensity (fun p ↦ ENNReal.ofReal (g p)) →
      Integrable (fun p ↦ g p * f₂ p.2) lam2 ∧
        ∫ p, g p * f₂ p.2 ∂lam2 = ∫ t, f₂ t ∂unitUniformMeasure := by
    intro h_g g hg0 hg_m hdens_g
    have hf₂_u : Integrable f₂ unitUniformMeasure := by rwa [unitUniformMeasure_def]
    have hmap_snd : h_g.toPermuton.toMeasure.map Prod.snd = unitUniformMeasure :=
      h_g.toPermuton.snd_toMeasure
    have hf₂_map : Integrable f₂ (h_g.toPermuton.toMeasure.map Prod.snd) := hmap_snd ▸ hf₂_u
    have h_mu_int : Integrable (fun p : ℝ × ℝ ↦ f₂ p.2) h_g.toPermuton.toMeasure :=
      (integrable_map_measure hf₂_map.aestronglyMeasurable measurable_snd.aemeasurable).mp hf₂_map
    have h_mu_val : ∫ p, f₂ p.2 ∂h_g.toPermuton.toMeasure = ∫ t, f₂ t ∂unitUniformMeasure := by
      have hm := integral_map (μ := h_g.toPermuton.toMeasure) measurable_snd.aemeasurable
        (f := f₂) hf₂_map.aestronglyMeasurable
      rw [← hm, hmap_snd]
    rw [hdens_g] at h_mu_int h_mu_val
    have hgm : Measurable fun p ↦ ENNReal.ofReal (g p) := by fun_prop
    have h_smul := (integrable_withDensity_iff_integrable_smul'
      hgm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp h_mu_int
    have h_eq_fn : (fun p : ℝ × ℝ ↦ (ENNReal.ofReal (g p)).toReal • f₂ p.2) =
        fun p ↦ g p * f₂ p.2 := by
      ext p; rw [ENNReal.toReal_ofReal (hg0 p), smul_eq_mul]
    rw [h_eq_fn] at h_smul
    rw [integral_withDensity_eq_integral_toReal_smul hgm
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), h_eq_fn] at h_mu_val
    exact ⟨h_smul, h_mu_val⟩
  have hg_int_basic : ∀ {h_g : HeightFun} {g : ℝ × ℝ → ℝ}, (∀ p, 0 ≤ g p) → Measurable g →
      h_g.toPermuton.toMeasure = lam2.withDensity (fun p ↦ ENNReal.ofReal (g p)) →
      Integrable g lam2 ∧ ∫ p, g p * p.2 ∂lam2 = 1 / 2 := by
    intro h_g g hg0 hg_m hdens_g
    have h1_int : Integrable (fun _ : ℝ × ℝ ↦ (1 : ℝ)) h_g.toPermuton.toMeasure :=
      integrable_const 1
    rw [hdens_g] at h1_int
    have hgm : Measurable fun p ↦ ENNReal.ofReal (g p) := by fun_prop
    have hg_i := (integrable_withDensity_iff_integrable_smul'
      hgm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp h1_int
    have heq1 : (fun p : ℝ × ℝ ↦ (ENNReal.ofReal (g p)).toReal • (1 : ℝ)) = g := by
      ext p; rw [ENNReal.toReal_ofReal (hg0 p), smul_eq_mul, mul_one]
    rw [heq1] at hg_i
    have hsnd_val : ∫ p, p.2 ∂h_g.toPermuton.toMeasure = 1 / 2 := by
      have hm := integral_map (μ := h_g.toPermuton.toMeasure) measurable_snd.aemeasurable
        (f := id) measurable_id.aestronglyMeasurable
      dsimp only [id_eq] at hm
      rw [← hm, show h_g.toPermuton.toMeasure.map Prod.snd = unitUniformMeasure from
          h_g.toPermuton.snd_toMeasure,
        integral_unitUniformMeasure, integral_id]
      norm_num
    rw [hdens_g, integral_withDensity_eq_integral_toReal_smul hgm
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hsnd_val
    have heq2 : (fun p : ℝ × ℝ ↦ (ENNReal.ofReal (g p)).toReal • p.2) = fun p ↦ g p * p.2 := by
      ext p; rw [ENNReal.toReal_ofReal (hg0 p), smul_eq_mul]
    rw [heq2] at hsnd_val
    exact ⟨hg_i, hsnd_val⟩
  obtain ⟨hg₁_f₁_int, hg₁_f₁_val⟩ := hmarg_fst hg₁0 hg₁_meas hdens₁
  obtain ⟨hg₂_f₁_int, hg₂_f₁_val⟩ := hmarg_fst hg₂0 hg₂_meas hdens₂
  obtain ⟨hg₁_f₂_int, hg₁_f₂_val⟩ := hmarg_snd hg₁0 hg₁_meas hdens₁
  obtain ⟨hg₂_f₂_int, hg₂_f₂_val⟩ := hmarg_snd hg₂0 hg₂_meas hdens₂
  obtain ⟨hg₁_int, hg₁_y_val⟩ := hg_int_basic hg₁0 hg₁_meas hdens₁
  obtain ⟨hg₂_int, hg₂_y_val⟩ := hg_int_basic hg₂0 hg₂_meas hdens₂
  have hdiff_int : Integrable (fun p ↦ g₁ p - g₂ p) lam2 := hg₁_int.sub hg₂_int
  have hdiff_y_int : Integrable (fun p ↦ (g₁ p - g₂ p) * (p.2 - h₀ p.1 p.2)) lam2 := by
    refine hdiff_int.abs.mono'
      ((hg₁_meas.sub hg₂_meas).mul
        (measurable_snd.sub h₀.continuous_uncurry.measurable)).aestronglyMeasurable ?_
    filter_upwards [Permuton.indep.isPermuton.ae_mem_Icc] with p ⟨_, hp2⟩
    rw [Real.norm_eq_abs, abs_mul]
    have hb : |p.2 - h₀ p.1 p.2| ≤ 1 := by
      obtain ⟨hh0, hh1⟩ := h₀.mem_Icc_zero_one p.1 p.2
      exact abs_le.mpr ⟨by linarith [hp2.1], by linarith [hp2.2]⟩
    exact mul_le_of_le_one_right (abs_nonneg _) hb
  have hg₁_y_int : Integrable (fun p ↦ g₁ p * p.2) lam2 := by
    refine hg₁_int.abs.mono' (hg₁_meas.mul measurable_snd).aestronglyMeasurable ?_
    filter_upwards [Permuton.indep.isPermuton.ae_mem_Icc] with p ⟨_, hp2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp2.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hp2.2
  have hg₂_y_int : Integrable (fun p ↦ g₂ p * p.2) lam2 := by
    refine hg₂_int.abs.mono' (hg₂_meas.mul measurable_snd).aestronglyMeasurable ?_
    filter_upwards [Permuton.indep.isPermuton.ae_mem_Icc] with p ⟨_, hp2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp2.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hp2.2
  have hh₀_diff_int : Integrable (fun p ↦ h₀ p.1 p.2 * (g₁ p - g₂ p)) lam2 := by
    refine hdiff_int.abs.mono'
      (h₀.continuous_uncurry.measurable.mul (hg₁_meas.sub hg₂_meas)).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h₀.mem_Icc_zero_one p.1 p.2).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (h₀.mem_Icc_zero_one p.1 p.2).2
  -- Pointwise a.e. identity:
  -- `(g₁ - g₂) * log ĝ = (g₁ - g₂)*f₁ + (g₁ - g₂)*f₂ + 2*r*(g₁ - g₂)*(y - h₀)`.
  have hae_log : (fun p ↦ (g₁ p - g₂ p) * Real.log (ĝ p)) =ᵐ[lam2]
      fun p ↦ ((g₁ p * f₁ p.1 - g₂ p * f₁ p.1) + (g₁ p * f₂ p.2 - g₂ p * f₂ p.2)) +
        (2 * r * (g₁ p * p.2 - g₂ p * p.2) - 2 * r * (h₀ p.1 p.2 * (g₁ p - g₂ p))) := by
    filter_upwards [Permuton.indep.isPermuton.ae_mem_Icc,
      ae_zero_outside_openCellDomain_of_mem_restrictedHeightSet x y I hh₁ hg₁0 hg₁_meas hdens₁,
      ae_zero_outside_openCellDomain_of_mem_restrictedHeightSet x y I hh₂ hg₂0 hg₂_meas hdens₂]
      with p ⟨hp1, hp2⟩ hz₁ hz₂
    by_cases hp_open : p ∈ openCellDomain x y I
    · rw [hlog_eq p.1 p.2 hp_open, hq_height p.1 hp1 p.2 hp2]
      ring
    · rw [hz₁ hp_open, hz₂ hp_open]
      ring
  have hrhs_int : Integrable
      (fun p ↦ ((g₁ p * f₁ p.1 - g₂ p * f₁ p.1) + (g₁ p * f₂ p.2 - g₂ p * f₂ p.2)) +
        (2 * r * (g₁ p * p.2 - g₂ p * p.2) - 2 * r * (h₀ p.1 p.2 * (g₁ p - g₂ p)))) lam2 :=
    (((hg₁_f₁_int.sub hg₂_f₁_int).add (hg₁_f₂_int.sub hg₂_f₂_int)).add
      (((hg₁_y_int.sub hg₂_y_int).const_mul (2 * r)).sub (hh₀_diff_int.const_mul (2 * r))))
  have hlhs_int : Integrable (fun p ↦ (g₁ p - g₂ p) * Real.log (ĝ p)) lam2 :=
    hrhs_int.congr hae_log.symm
  refine ⟨hlhs_int, ?_⟩
  rw [integral_congr_ae hae_log]
  have s1 := integral_add ((hg₁_f₁_int.sub hg₂_f₁_int).add (hg₁_f₂_int.sub hg₂_f₂_int))
    (((hg₁_y_int.sub hg₂_y_int).const_mul (2 * r)).sub (hh₀_diff_int.const_mul (2 * r)))
  have s2 := integral_add (hg₁_f₁_int.sub hg₂_f₁_int) (hg₁_f₂_int.sub hg₂_f₂_int)
  have s3 := integral_sub hg₁_f₁_int hg₂_f₁_int
  have s4 := integral_sub hg₁_f₂_int hg₂_f₂_int
  have s5 := integral_sub ((hg₁_y_int.sub hg₂_y_int).const_mul (2 * r))
    (hh₀_diff_int.const_mul (2 * r))
  have s6 := integral_sub hg₁_y_int hg₂_y_int
  dsimp only [Pi.add_apply, Pi.sub_apply] at s1 s2 s3 s4 s5 s6
  rw [s1, s2, s3, s4, s5, integral_const_mul, integral_const_mul, s6,
    hg₁_f₁_val, hg₂_f₁_val, hg₁_f₂_val, hg₂_f₂_val, hg₁_y_val, hg₂_y_val]
  ring

/-- **Lemma 3.18 (`Lemma_EL_vanish`, `eq_EL_integral_form`, `6v_perm4.tex:652-657`)**:
if `f = h₁ - h₂` is the difference of two height functions `h₁, h₂ ∈ restrictedHeightSet x y I`
with densities `g₁, g₂` (`f_{xy} = -(g₁ - g₂)` since `g_i = -(h_i)_{xy}`), and `h₀` has
`IsCellContinuousDensity x y I c C h₀ ĝ gCell` (`0 < c`) with `HasAdditiveELPotential x y I r ĝ`,
then `∫_0^1 ∫_0^1 [f_{xy} ln ĝ + f_{xy} - r h₀_x f_y - r f_x h₀_y] dx dy = 0`. -/
theorem lemma_EL_vanish {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool)
    {r c C : ℝ} (hc : 0 < c) {h₀ h₁ h₂ : HeightFun} {ĝ g₁ g₂ : ℝ × ℝ → ℝ}
    {gCell : Fin k → Fin l → ℝ → ℝ → ℝ}
    (hĝ : IsCellContinuousDensity x y I c C h₀ ĝ gCell)
    (hpot : HasAdditiveELPotential x y I r ĝ)
    (hh₁ : h₁ ∈ restrictedHeightSet x y I) (hh₂ : h₂ ∈ restrictedHeightSet x y I)
    (hg₁0 : ∀ p, 0 ≤ g₁ p) (hg₁_meas : Measurable g₁)
    (hdens₁ : h₁.toPermuton.toMeasure =
      Permuton.indep.toMeasure.withDensity (fun p ↦ ENNReal.ofReal (g₁ p)))
    (hg₂0 : ∀ p, 0 ≤ g₂ p) (hg₂_meas : Measurable g₂)
    (hdens₂ : h₂.toPermuton.toMeasure =
      Permuton.indep.toMeasure.withDensity (fun p ↦ ENNReal.ofReal (g₂ p))) :
    let f : ℝ → ℝ → ℝ := fun s t ↦ h₁ s t - h₂ s t
    let f_xy : ℝ × ℝ → ℝ := fun p ↦ -(g₁ p - g₂ p)
    (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
      (f_xy (s, t) * Real.log (ĝ (s, t)) + f_xy (s, t) -
        r * deriv (fun u ↦ h₀ u t) s * deriv (fun v ↦ f s v) t -
        r * deriv (fun u ↦ f u t) s * deriv (fun v ↦ h₀ s v) t)) = 0 := by
  intro f f_xy
  let lam2 := Permuton.indep.toMeasure
  obtain ⟨hlog_int, hlog_val⟩ := integral_diff_mul_log_eq_neg_two_r_integral_height x y I hc hĝ
    hpot hh₁ hh₂ hg₁0 hg₁_meas hdens₁ hg₂0 hg₂_meas hdens₂
  -- Total mass of `g₁` and `g₂` is `1`, so `∫ f_xy = 0`.
  have hmass : ∀ {h_g : HeightFun} {g : ℝ × ℝ → ℝ}, (∀ p, 0 ≤ g p) → Measurable g →
      h_g.toPermuton.toMeasure = lam2.withDensity (fun p ↦ ENNReal.ofReal (g p)) →
      Integrable g lam2 ∧ ∫ p, g p ∂lam2 = 1 := by
    intro h_g g hg0 hg_m hdens_g
    have h1_int : Integrable (fun _ : ℝ × ℝ ↦ (1 : ℝ)) h_g.toPermuton.toMeasure :=
      integrable_const 1
    have h1_val : ∫ _, (1 : ℝ) ∂h_g.toPermuton.toMeasure = 1 := by simp
    rw [hdens_g] at h1_int h1_val
    have hgm : Measurable fun p ↦ ENNReal.ofReal (g p) := by fun_prop
    have hg_i := (integrable_withDensity_iff_integrable_smul'
      hgm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp h1_int
    have heq : (fun p : ℝ × ℝ ↦ (ENNReal.ofReal (g p)).toReal • (1 : ℝ)) = g := by
      ext p; rw [ENNReal.toReal_ofReal (hg0 p), smul_eq_mul, mul_one]
    rw [heq] at hg_i
    rw [integral_withDensity_eq_integral_toReal_smul hgm
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), heq] at h1_val
    exact ⟨hg_i, h1_val⟩
  obtain ⟨hg₁_int, hg₁_m⟩ := hmass hg₁0 hg₁_meas hdens₁
  obtain ⟨hg₂_int, hg₂_m⟩ := hmass hg₂0 hg₂_meas hdens₂
  -- Express `∫ p, h₀ p.1 p.2 * gᵢ p ∂lam2` as `∫ p, h₀ p.1 p.2 ∂μ_{hᵢ}`.
  have hh₀_pair : ∀ {h_g : HeightFun} {g : ℝ × ℝ → ℝ}, (∀ p, 0 ≤ g p) → Measurable g →
      h_g.toPermuton.toMeasure = lam2.withDensity (fun p ↦ ENNReal.ofReal (g p)) →
      ∫ p, h₀ p.1 p.2 * g p ∂lam2 = ∫ p, h₀ p.1 p.2 ∂h_g.toPermuton.toMeasure := by
    intro h_g g hg0 hg_m hdens_g
    have hgm : Measurable fun p ↦ ENNReal.ofReal (g p) := by fun_prop
    rw [hdens_g, integral_withDensity_eq_integral_toReal_smul
      hgm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hg0 p), smul_eq_mul, mul_comm]
  -- Evaluate the two derivative integrals via `bilinear_deriv_heightFun` and `ae_differentiableAt`.
  have hmeas_hx : ∀ h_g : HeightFun, Measurable (fun p : ℝ × ℝ ↦ deriv (fun u ↦ h_g u p.2) p.1) :=
    fun h_g ↦ by
      have hf : Continuous (Function.uncurry fun y x ↦ h_g x y) :=
        h_g.continuous_uncurry.comp continuous_swap
      exact (measurable_deriv_with_param hf).comp measurable_swap
  have hmeas_hy : ∀ h_g : HeightFun, Measurable (fun p : ℝ × ℝ ↦ deriv (fun v ↦ h_g p.1 v) p.2) :=
    fun h_g ↦ measurable_deriv_with_param h_g.continuous_uncurry
  have hprod_d_int : ∀ (h_a h_b : HeightFun),
      Integrable (fun p : ℝ × ℝ ↦ -deriv (fun u ↦ h_a u p.2) p.1 * deriv (fun v ↦ h_b p.1 v) p.2)
        lam2 := fun h_a h_b ↦ by
    refine Integrable.of_bound ((hmeas_hx h_a).neg.mul (hmeas_hy h_b)).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ ?_)
    obtain ⟨hx1, hx2⟩ := deriv_fst_bounds h_a p.1 p.2
    obtain ⟨hy1, hy2⟩ := deriv_snd_bounds h_b p.1 p.2
    have h0 : 0 ≤ -deriv (fun u ↦ h_a u p.2) p.1 * deriv (fun v ↦ h_b p.1 v) p.2 :=
      mul_nonneg (by linarith) hy1
    have h1 : -deriv (fun u ↦ h_a u p.2) p.1 * deriv (fun v ↦ h_b p.1 v) p.2 ≤ 1 := by nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have hderiv_fy_ae : ∀ᵐ p ∂lam2, deriv (fun v ↦ f p.1 v) p.2 =
      deriv (fun v ↦ h₁ p.1 v) p.2 - deriv (fun v ↦ h₂ p.1 v) p.2 := by
    have hprod_eq : lam2 = (volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      dsimp only [lam2]; rw [Permuton.indep_def, unitUniformMeasure_def]
    have hf_cont : Continuous (Function.uncurry f) :=
      h₁.continuous_uncurry.sub h₂.continuous_uncurry
    have hm_rhs_y : Measurable (fun p : ℝ × ℝ ↦
        deriv (fun v ↦ h₁ p.1 v) p.2 - deriv (fun v ↦ h₂ p.1 v) p.2) :=
      (hmeas_hy h₁).sub (hmeas_hy h₂)
    rw [hprod_eq, Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (measurable_deriv_with_param hf_cont) hm_rhs_y)]
    refine ae_of_all _ fun s ↦ ?_
    have hac1 : AbsolutelyContinuousOnInterval (fun v ↦ h₁ s v) 0 1 :=
      ((h₁.lipschitz_snd s).lipschitzOnWith).absolutelyContinuousOnInterval
    have hac2 : AbsolutelyContinuousOnInterval (fun v ↦ h₂ s v) 0 1 :=
      ((h₂.lipschitz_snd s).lipschitzOnWith).absolutelyContinuousOnInterval
    have hae1 := hac1.ae_differentiableAt
    have hae2 := hac2.ae_differentiableAt
    rw [Set.uIcc_of_le zero_le_one] at hae1 hae2
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae1, hae2] with t ht1 ht2 ht_cc
    exact ((ht1 ht_cc).hasDerivAt.sub (ht2 ht_cc).hasDerivAt).deriv
  have hderiv_fx_ae : ∀ᵐ p ∂lam2, deriv (fun u ↦ f u p.2) p.1 =
      deriv (fun u ↦ h₁ u p.2) p.1 - deriv (fun u ↦ h₂ u p.2) p.1 := by
    have hprod_eq : lam2 = (volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      dsimp only [lam2]; rw [Permuton.indep_def, unitUniformMeasure_def]
    have hmeas_fx : Measurable (fun p : ℝ × ℝ ↦ deriv (fun u ↦ f u p.2) p.1) := by
      have hf_sw : Continuous (Function.uncurry fun y x ↦ f x y) :=
        (h₁.continuous_uncurry.sub h₂.continuous_uncurry).comp continuous_swap
      exact (measurable_deriv_with_param hf_sw).comp measurable_swap
    -- Use `ae_prod_iff_ae_ae` after swapping coordinates.
    have hae_swapped : ∀ᵐ q ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (volume.restrict (Set.Icc (0 : ℝ) 1))),
        deriv (fun u ↦ f u q.1) q.2 =
          deriv (fun u ↦ h₁ u q.1) q.2 - deriv (fun u ↦ h₂ u q.1) q.2 := by
      have hm_lhs : Measurable (fun q : ℝ × ℝ ↦ deriv (fun u ↦ f u q.1) q.2) :=
        hmeas_fx.comp measurable_swap
      have hm_rhs : Measurable (fun q : ℝ × ℝ ↦
          deriv (fun u ↦ h₁ u q.1) q.2 - deriv (fun u ↦ h₂ u q.1) q.2) :=
        ((hmeas_hx h₁).sub (hmeas_hx h₂)).comp measurable_swap
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm_lhs hm_rhs)]
      refine ae_of_all _ fun t ↦ ?_
      have hac1 : AbsolutelyContinuousOnInterval (fun u ↦ h₁ u t) 0 1 :=
        ((h₁.lipschitz_fst t).lipschitzOnWith).absolutelyContinuousOnInterval
      have hac2 : AbsolutelyContinuousOnInterval (fun u ↦ h₂ u t) 0 1 :=
        ((h₂.lipschitz_fst t).lipschitzOnWith).absolutelyContinuousOnInterval
      have hae1 := hac1.ae_differentiableAt
      have hae2 := hac2.ae_differentiableAt
      rw [Set.uIcc_of_le zero_le_one] at hae1 hae2
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hae1, hae2] with s hs1 hs2 hs_cc
      exact ((hs1 hs_cc).hasDerivAt.sub (hs2 hs_cc).hasDerivAt).deriv
    rw [hprod_eq]
    have hmp := (Measure.measurePreserving_swap
      (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
      (ν := volume.restrict (Set.Icc (0 : ℝ) 1))).quasiMeasurePreserving.ae hae_swapped
    filter_upwards [hmp] with p hp
    exact hp
  -- Combine all four terms on `lam2` and rewrite iterated integral via `integral_prod_symm`.
  let G : ℝ × ℝ → ℝ := fun p ↦
    f_xy p * Real.log (ĝ p) + f_xy p -
      r * deriv (fun u ↦ h₀ u p.2) p.1 * deriv (fun v ↦ f p.1 v) p.2 -
      r * deriv (fun u ↦ f u p.2) p.1 * deriv (fun v ↦ h₀ p.1 v) p.2
  let G' : ℝ × ℝ → ℝ := fun p ↦
    ((-(g₁ p - g₂ p) * Real.log (ĝ p)) + (-(g₁ p - g₂ p))) +
      (r * (-deriv (fun u ↦ h₀ u p.2) p.1 * deriv (fun v ↦ h₁ p.1 v) p.2 -
            (-deriv (fun u ↦ h₀ u p.2) p.1 * deriv (fun v ↦ h₂ p.1 v) p.2)) +
       r * (-deriv (fun u ↦ h₁ u p.2) p.1 * deriv (fun v ↦ h₀ p.1 v) p.2 -
            (-deriv (fun u ↦ h₂ u p.2) p.1 * deriv (fun v ↦ h₀ p.1 v) p.2)))
  have hGG' : G =ᵐ[lam2] G' := by
    filter_upwards [hderiv_fy_ae, hderiv_fx_ae] with p hfy hfx
    dsimp only [G, G', f_xy]
    rw [hfy, hfx]
    ring
  have hi_l : Integrable (fun p ↦ -(g₁ p - g₂ p) * Real.log (ĝ p)) lam2 :=
    hlog_int.neg.congr (ae_of_all _ fun p ↦ by dsimp only [Pi.neg_apply]; ring)
  have hi_f : Integrable (fun p ↦ -(g₁ p - g₂ p)) lam2 :=
    (hg₁_int.sub hg₂_int).neg.congr (ae_of_all _ fun p ↦ by dsimp only [Pi.neg_apply, Pi.sub_apply])
  have hi_d1 := ((hprod_d_int h₀ h₁).sub (hprod_d_int h₀ h₂)).const_mul r
  have hi_d2 := ((hprod_d_int h₁ h₀).sub (hprod_d_int h₂ h₀)).const_mul r
  have hG'_int : Integrable G' lam2 := (hi_l.add hi_f).add (hi_d1.add hi_d2)
  have hG_int : Integrable G lam2 := hG'_int.congr hGG'.symm
  have hdbl : (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, G (s, t)) = ∫ p, G p ∂lam2 := by
    have hG_prod : Integrable G (unitUniformMeasure.prod unitUniformMeasure) :=
      Permuton.indep_def ▸ hG_int
    dsimp only [lam2]
    rw [Permuton.indep_def, integral_prod_symm G hG_prod]
    simp_rw [integral_unitUniformMeasure]
  change (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, G (s, t)) = 0
  rw [hdbl, integral_congr_ae hGG']
  have hdbl_b : ∀ (h_a h_b : HeightFun),
      ∫ p, (-deriv (fun u ↦ h_a u p.2) p.1 * deriv (fun v ↦ h_b p.1 v) p.2) ∂lam2 =
        1 / 2 - ∫ p, h_a p.1 p.2 ∂h_b.toPermuton.toMeasure := fun h_a h_b ↦ by
    have hp_int : Integrable
        (fun p : ℝ × ℝ ↦ -deriv (fun u ↦ h_a u p.2) p.1 * deriv (fun v ↦ h_b p.1 v) p.2)
        (unitUniformMeasure.prod unitUniformMeasure) :=
      Permuton.indep_def ▸ hprod_d_int h_a h_b
    dsimp only [lam2]
    rw [Permuton.indep_def, integral_prod_symm _ hp_int]
    simp_rw [integral_unitUniformMeasure]
    exact bilinear_deriv_heightFun h_a h_b
  have s1 := integral_add (hi_l.add hi_f) (hi_d1.add hi_d2)
  have s2 := integral_add hi_l hi_f
  have s3 := integral_add hi_d1 hi_d2
  have s4 := integral_sub (hprod_d_int h₀ h₁) (hprod_d_int h₀ h₂)
  have s5 := integral_sub (hprod_d_int h₁ h₀) (hprod_d_int h₂ h₀)
  dsimp only [G', Pi.add_apply, Pi.sub_apply] at s1 s2 s3 s4 s5 ⊢
  rw [s1, s2, s3, integral_const_mul, integral_const_mul, s4, s5]
  have hl_val : ∫ p, -(g₁ p - g₂ p) * Real.log (ĝ p) ∂lam2 =
      2 * r * ∫ p, h₀ p.1 p.2 * (g₁ p - g₂ p) ∂lam2 := by
    have heq : (fun p ↦ -(g₁ p - g₂ p) * Real.log (ĝ p)) =
        fun p ↦ -((g₁ p - g₂ p) * Real.log (ĝ p)) := by ext; ring
    rw [heq, integral_neg, hlog_val]; ring
  have hf_val : ∫ p, -(g₁ p - g₂ p) ∂lam2 = 0 := by
    rw [integral_neg, integral_sub hg₁_int hg₂_int, hg₁_m, hg₂_m]; ring
  have hh_diff : ∫ p, h₀ p.1 p.2 * (g₁ p - g₂ p) ∂lam2 =
      (∫ p, h₀ p.1 p.2 ∂h₁.toPermuton.toMeasure) -
        (∫ p, h₀ p.1 p.2 ∂h₂.toPermuton.toMeasure) := by
    have hg1h_int : Integrable (fun p ↦ h₀ p.1 p.2 * g₁ p) lam2 := by
      refine hg₁_int.abs.mono'
        (h₀.continuous_uncurry.measurable.mul hg₁_meas).aestronglyMeasurable ?_
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h₀.mem_Icc_zero_one p.1 p.2).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (h₀.mem_Icc_zero_one p.1 p.2).2
    have hg2h_int : Integrable (fun p ↦ h₀ p.1 p.2 * g₂ p) lam2 := by
      refine hg₂_int.abs.mono'
        (h₀.continuous_uncurry.measurable.mul hg₂_meas).aestronglyMeasurable ?_
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h₀.mem_Icc_zero_one p.1 p.2).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (h₀.mem_Icc_zero_one p.1 p.2).2
    have heq : (fun p ↦ h₀ p.1 p.2 * (g₁ p - g₂ p)) =
        fun p ↦ h₀ p.1 p.2 * g₁ p - h₀ p.1 p.2 * g₂ p := by ext; ring
    rw [heq, integral_sub hg1h_int hg2h_int, hh₀_pair hg₁0 hg₁_meas hdens₁,
      hh₀_pair hg₂0 hg₂_meas hdens₂]
  rw [hl_val, hf_val, hh_diff, hdbl_b h₀ h₁, hdbl_b h₀ h₂, hdbl_b h₁ h₀, hdbl_b h₂ h₀,
    integral_heightFun_comm h₁ h₀, integral_heightFun_comm h₂ h₀]
  ring

/-- **Lemma 3.18 for Convex Arrays (`Lemma_EL_vanish`, `6v_perm4.tex:652-657`)**: when
`IsConvexArray I` holds, every smooth EL solution `IsSmoothELSolution x y I r c C h₀` (`0 < c`)
satisfies `eq_EL_integral_form`. -/
theorem lemma_EL_vanish_of_isConvexArray {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) (hI : IsConvexArray I) {r c C : ℝ} (hc : 0 < c)
    {h₀ h₁ h₂ : HeightFun} {ĝ g₁ g₂ : ℝ × ℝ → ℝ} {gCell : Fin k → Fin l → ℝ → ℝ → ℝ}
    (hĝ : IsCellContinuousDensity x y I c C h₀ ĝ gCell)
    (hel : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 < x₁ → x₁ ≤ x₂ → x₂ < 1 → 0 < y₁ → y₁ ≤ y₂ → y₂ < 1 →
      0 < quadLimLL ĝ x₁ y₁ → 0 < quadLimRR ĝ x₂ y₂ →
      0 < quadLimLR ĝ x₁ y₂ → 0 < quadLimRL ĝ x₂ y₁ →
      Real.log ((quadLimLL ĝ x₁ y₁ * quadLimRR ĝ x₂ y₂) /
        (quadLimLR ĝ x₁ y₂ * quadLimRL ĝ x₂ y₁)) -
          2 * r * ∫ t in y₁..y₂, ∫ s in x₁..x₂, ĝ (s, t) = 0)
    (hh₁ : h₁ ∈ restrictedHeightSet x y I) (hh₂ : h₂ ∈ restrictedHeightSet x y I)
    (hg₁0 : ∀ p, 0 ≤ g₁ p) (hg₁_meas : Measurable g₁)
    (hdens₁ : h₁.toPermuton.toMeasure =
      Permuton.indep.toMeasure.withDensity (fun p ↦ ENNReal.ofReal (g₁ p)))
    (hg₂0 : ∀ p, 0 ≤ g₂ p) (hg₂_meas : Measurable g₂)
    (hdens₂ : h₂.toPermuton.toMeasure =
      Permuton.indep.toMeasure.withDensity (fun p ↦ ENNReal.ofReal (g₂ p))) :
    let f : ℝ → ℝ → ℝ := fun s t ↦ h₁ s t - h₂ s t
    let f_xy : ℝ × ℝ → ℝ := fun p ↦ -(g₁ p - g₂ p)
    (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
      (f_xy (s, t) * Real.log (ĝ (s, t)) + f_xy (s, t) -
        r * deriv (fun u ↦ h₀ u t) s * deriv (fun v ↦ f s v) t -
        r * deriv (fun u ↦ f u t) s * deriv (fun v ↦ h₀ s v) t)) = 0 :=
  lemma_EL_vanish x y I hc hĝ
    (IsSmoothELSolution.hasAdditiveELPotential_of_isConvexArray hI hc hĝ hel)
    hh₁ hh₂ hg₁0 hg₁_meas hdens₁ hg₂0 hg₂_meas hdens₂

end Papers.arxiv_2408_14446
end
