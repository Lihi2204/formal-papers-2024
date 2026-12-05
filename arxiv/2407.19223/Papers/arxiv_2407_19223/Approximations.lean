module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iaroslav V. Blagouchine, "On a
   generalization of Watson's trigonometric sum (on Dowker's sum of order one half)",
   arXiv:2407.19223, https://arxiv.org/abs/2407.19223, DOI:
   https://doi.org/10.5281/zenodo.15091086. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2407_19223.Defs

import PaperLib.Analysis.SpecialFunctions.FermiDiracMoments
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2407_19223.Asymptotics
import Papers.arxiv_2407_19223.BasicProperties
import Papers.arxiv_2407_19223.WatsonAsymptotics

/-!
# Asymptotic Approximations and Cosecant-Free Expansions for Generalized Watson Sums

This module formalizes Section VI Theorems 6–8 and the supporting Section VI enveloping/series
identities `\eqref{68v76ugi}`
and `\eqref{8uyb098yb}` of Blagouchine (2024/2025), `arXiv:2407.19223`, together with explicit
concrete witnesses confirming joint non-vacuity of the main theorems on intended-domain parameters.

## Main declarations

* `exists_genWatsonSum_three_term_expansion`: Section VI enveloping expansion (`\eqref{68v76ugi}`)
  with `0 < λ < 1`.
* `upperBoundTermB_gap_asymptotics`: Section VI asymptotic expansion `\eqref{8uyb098yb}` of
  `B(n, ν) - A(n, ν) = (7π³/(1440 n³)) (1 + 2 cos²(πν/n)) csc⁴(πν/n)` to order `O(n⁻⁵)`.
* `genWatsonSum_asymptotics_cosecant_free_isBigO`, `genWatsonSum_asymptotics_cosecant_free`:
  **Theorem 8**, proving the cosecant-free asymptotic expansion of `C_n(ν)`
  with `O(n⁻⁵)` (and hence `o(n⁻³)`) remainder via `g(ν)`.
* `genWatsonSum_asymptotics_accurate_isBigO`, `genWatsonSum_asymptotics_accurate`:
  **Theorem 7**, proving the cosecant-retained asymptotic expansion of
  `C_n(ν)` with `O(n⁻⁵)` (and hence `o(n⁻³)`) remainder via `f(ν)`.
* `simpleApprox_isEquivalent`, `genWatsonSum_sub_simpleApprox_isEquivalent`,
  `tendsto_abs_genWatsonSum_sub_simpleApprox_atTop`,
  `not_tendsto_genWatsonSum_sub_simpleApprox_zero`: **Theorem 6**, proving
  `simpleApprox n ν ~ C_n(ν)` as `n → ∞`, exact linear growth of the approximation error
  `(f(ν) - 7 / (480 π ν⁴)) n`, divergence of its absolute value to `+∞`, and non-convergence to
  zero.
* `genWatsonSum_four_one`, `altWatsonSum_four_bounds_witness`, `errApproxF_one_bounds_witness`:
  concrete intended-domain values and hypothesis-inhabitation witnesses.

## Source correspondence

* `article.tex`, Section VI:
  - Eq. `\eqref{68v76ugi}`: `exists_genWatsonSum_three_term_expansion`.
  - Eq. `\eqref{8uyb098yb}`: `upperBoundTermB_gap_asymptotics`.
  - Theorem 6: `simpleApprox_isEquivalent`,
    `genWatsonSum_sub_simpleApprox_isEquivalent`,
    `tendsto_abs_genWatsonSum_sub_simpleApprox_atTop`,
    `not_tendsto_genWatsonSum_sub_simpleApprox_zero`.
  - Theorem 7: `genWatsonSum_asymptotics_accurate_isBigO`,
    `genWatsonSum_asymptotics_accurate`.
  - Theorem 8: `genWatsonSum_asymptotics_cosecant_free_isBigO`,
    `genWatsonSum_asymptotics_cosecant_free`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2407_19223

/-! ### Elementary Taylor bounds on `(0, 1]` and harmonic-odd power sums -/

private lemma hasDerivAt_fun_add {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ f t + g t) (f' + g') x :=
  hf.add hg

private lemma hasDerivAt_fun_sub {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ f t - g t) (f' - g') x :=
  hf.sub hg

private lemma hasDerivAt_fun_neg {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ -f t) (-f') x :=
  hf.neg

private lemma hasDerivAt_one_sub_sq_div_two (t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2 / 2) (-t) t := by
  convert hasDerivAt_fun_sub (hasDerivAt_const t (1 : ℝ))
    ((hasDerivAt_pow 2 t).div_const 2) using 1
  ring

private lemma hasDerivAt_sub_cube_div_six (t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y - y ^ 3 / 6) (1 - t ^ 2 / 2) t := by
  convert hasDerivAt_fun_sub (hasDerivAt_id t) ((hasDerivAt_pow 3 t).div_const 6) using 1
  · rfl
  · ring

private lemma hasDerivAt_neg_sub_sq_div_two (t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -y - y ^ 2 / 2) (-1 - t) t := by
  convert hasDerivAt_fun_sub (hasDerivAt_fun_neg (hasDerivAt_id t))
    ((hasDerivAt_pow 2 t).div_const 2) using 1
  · rfl
  · ring

private lemma hasDerivAt_log_one_sub {t : ℝ} (ht : 1 - t ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-(1 - t)⁻¹) t := by
  convert (Real.hasDerivAt_log ht).comp t
    (hasDerivAt_fun_sub (hasDerivAt_const t (1 : ℝ)) (hasDerivAt_id t)) using 1
  · rfl
  · ring

private lemma nonneg_on_Ici_of_hasDerivAt {g g' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg0 : 0 ≤ g 0)
    (hpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ g' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g x := by
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ ↦ (hg y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hg y).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by
        rw [(hg y).deriv]
        have hy0 : 0 < y := by simpa [interior_Ici] using hy
        exact hpos y hy0.le)
  exact hg0.trans (hmono (by simp : (0 : ℝ) ∈ Ici 0) hx hx)

private lemma sin_le_self_on_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have hg : ∀ t, HasDerivAt (fun y ↦ y - Real.sin y) (1 - Real.cos t) t := fun t ↦
    hasDerivAt_fun_sub (hasDerivAt_id t) (Real.hasDerivAt_sin t)
  have hnn := nonneg_on_Ici_of_hasDerivAt hg (by norm_num)
    (fun t _ ↦ sub_nonneg.mpr (Real.cos_le_one t)) hx
  linarith

private lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hg : ∀ t, HasDerivAt (fun y ↦ Real.cos y - (1 - y ^ 2 / 2)) (t - Real.sin t) t :=
    fun t ↦ by
      convert hasDerivAt_fun_sub (Real.hasDerivAt_cos t) (hasDerivAt_one_sub_sq_div_two t) using 1
      ring
  have hnn := nonneg_on_Ici_of_hasDerivAt hg (by norm_num)
    (fun t ht ↦ sub_nonneg.mpr (sin_le_self_on_nonneg ht)) hx
  linarith

private lemma sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have hg :
      ∀ t, HasDerivAt (fun y ↦ Real.sin y - (y - y ^ 3 / 6)) (Real.cos t - (1 - t ^ 2 / 2)) t :=
    fun t ↦ hasDerivAt_fun_sub (Real.hasDerivAt_sin t) (hasDerivAt_sub_cube_div_six t)
  have hnn := nonneg_on_Ici_of_hasDerivAt hg (by norm_num)
    (fun t ht ↦ sub_nonneg.mpr (one_sub_sq_div_two_le_cos ht)) hx
  linarith

private lemma cos_le_poly4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hg :
      ∀ t, HasDerivAt (fun y ↦ (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y)
        (Real.sin t - (t - t ^ 3 / 6)) t := fun t ↦ by
    have hb : HasDerivAt (fun y : ℝ ↦ y ^ 4 / 24) (t ^ 3 / 6) t := by
      convert (hasDerivAt_pow 4 t).div_const 24 using 1
      ring
    convert hasDerivAt_fun_sub
      (hasDerivAt_fun_add (hasDerivAt_one_sub_sq_div_two t) hb)
      (Real.hasDerivAt_cos t) using 1
    ring
  have hnn := nonneg_on_Ici_of_hasDerivAt hg (by norm_num)
    (fun t ht ↦ sub_nonneg.mpr (sub_cube_div_six_le_sin ht)) hx
  linarith

private lemma sin_le_poly5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hg :
      ∀ t, HasDerivAt (fun y ↦ (y - y ^ 3 / 6 + y ^ 5 / 120) - Real.sin y)
        ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t := fun t ↦ by
    have hb : HasDerivAt (fun y : ℝ ↦ y ^ 5 / 120) (t ^ 4 / 24) t := by
      convert (hasDerivAt_pow 5 t).div_const 120 using 1
      ring
    exact hasDerivAt_fun_sub
      (hasDerivAt_fun_add (hasDerivAt_sub_cube_div_six t) hb) (Real.hasDerivAt_sin t)
  have hnn := nonneg_on_Ici_of_hasDerivAt hg (by norm_num)
    (fun t ht ↦ sub_nonneg.mpr (cos_le_poly4 ht)) hx
  linarith

private lemma poly6_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have hg :
      ∀ t, HasDerivAt (fun y ↦ Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720))
        ((t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) t := fun t ↦ by
    have ha2 : HasDerivAt (fun y : ℝ ↦ y ^ 4 / 24) (t ^ 3 / 6) t := by
      convert (hasDerivAt_pow 4 t).div_const 24 using 1
      ring
    have hb : HasDerivAt (fun y : ℝ ↦ y ^ 6 / 720) (t ^ 5 / 120) t := by
      convert (hasDerivAt_pow 6 t).div_const 720 using 1
      ring
    convert hasDerivAt_fun_sub (Real.hasDerivAt_cos t)
      (hasDerivAt_fun_sub (hasDerivAt_fun_add (hasDerivAt_one_sub_sq_div_two t) ha2) hb)
      using 1
    ring
  have hnn := nonneg_on_Ici_of_hasDerivAt hg (by norm_num)
    (fun t ht ↦ sub_nonneg.mpr (sin_le_poly5 ht)) hx
  linarith

private lemma poly7_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have hg :
      ∀ t, HasDerivAt (fun y ↦ Real.sin y - (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040))
        (Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) t := fun t ↦ by
    have ha2 : HasDerivAt (fun y : ℝ ↦ y ^ 5 / 120) (t ^ 4 / 24) t := by
      convert (hasDerivAt_pow 5 t).div_const 120 using 1
      ring
    have hb : HasDerivAt (fun y : ℝ ↦ y ^ 7 / 5040) (t ^ 6 / 720) t := by
      convert (hasDerivAt_pow 7 t).div_const 5040 using 1
      ring
    exact hasDerivAt_fun_sub (Real.hasDerivAt_sin t)
      (hasDerivAt_fun_sub (hasDerivAt_fun_add (hasDerivAt_sub_cube_div_six t) ha2) hb)
  have hnn := nonneg_on_Ici_of_hasDerivAt hg (by norm_num)
    (fun t ht ↦ sub_nonneg.mpr (poly6_le_cos ht)) hx
  linarith

private lemma half_mul_le_sin_on_unit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.sin x := by
  have hxpi : x ≤ Real.pi / 2 := hx1.trans (by linarith [Real.two_le_pi])
  have hj := Real.mul_le_sin hx0 hxpi
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have h2pi : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
    rw [div_le_div_iff₀ two_pos Real.pi_pos]; linarith
  have hmul : (1 / 2 : ℝ) * x ≤ 2 / Real.pi * x := mul_le_mul_of_nonneg_right h2pi hx0
  linarith

private lemma log_one_sub_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -u - u ^ 2 / 2 - (2 / 3 : ℝ) * u ^ 3 ≤ Real.log (1 - u) ∧
      Real.log (1 - u) ≤ -u - u ^ 2 / 2 := by
  have hmono_upper :
      MonotoneOn (fun t : ℝ ↦ -t - t ^ 2 / 2 - Real.log (1 - t)) (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
    · refine ContinuousOn.sub (by fun_prop) ?_
      refine Real.continuousOn_log.comp (by fun_prop) fun t ht ↦ ?_
      exact ne_of_gt (by linarith [ht.2])
    · intro t ht
      have ht_mem : t ∈ Icc (0 : ℝ) (1 / 2) := interior_subset ht
      have h1t : 1 - t ≠ 0 := by linarith [ht_mem.2]
      exact (hasDerivAt_fun_sub (hasDerivAt_neg_sub_sq_div_two t)
        (hasDerivAt_log_one_sub h1t)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht_mem : t ∈ Icc (0 : ℝ) (1 / 2) := interior_subset ht
      have h1t : 0 < 1 - t := by linarith [ht_mem.2]
      rw [(hasDerivAt_fun_sub (hasDerivAt_neg_sub_sq_div_two t)
        (hasDerivAt_log_one_sub h1t.ne')).deriv]
      have heq : -1 - t - -(1 - t)⁻¹ = t ^ 2 / (1 - t) := by
        field_simp [h1t.ne']; ring
      rw [heq]
      positivity
  have hmono_lower :
      MonotoneOn (fun t : ℝ ↦ Real.log (1 - t) - (-t - t ^ 2 / 2 - (2 / 3 : ℝ) * t ^ 3))
        (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ (by fun_prop)
      refine Real.continuousOn_log.comp (by fun_prop) fun t ht ↦ ?_
      exact ne_of_gt (by linarith [ht.2])
    · intro t ht
      have ht_mem : t ∈ Icc (0 : ℝ) (1 / 2) := interior_subset ht
      have h1t : 1 - t ≠ 0 := by linarith [ht_mem.2]
      have h2 : HasDerivAt (fun y : ℝ ↦ (2 / 3 : ℝ) * y ^ 3) (2 * t ^ 2) t := by
        convert (hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ) using 1
        ring
      have hd2 := hasDerivAt_fun_sub (hasDerivAt_neg_sub_sq_div_two t) h2
      exact (hasDerivAt_fun_sub (hasDerivAt_log_one_sub h1t) hd2).differentiableAt
        |>.differentiableWithinAt
    · intro t ht
      have ht_mem : t ∈ Icc (0 : ℝ) (1 / 2) := interior_subset ht
      have h1t : 0 < 1 - t := by linarith [ht_mem.2]
      have h12t : 0 ≤ 1 - 2 * t := by linarith [ht_mem.2]
      have h2 : HasDerivAt (fun y : ℝ ↦ (2 / 3 : ℝ) * y ^ 3) (2 * t ^ 2) t := by
        convert (hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ) using 1
        ring
      have hd2 := hasDerivAt_fun_sub (hasDerivAt_neg_sub_sq_div_two t) h2
      rw [(hasDerivAt_fun_sub (hasDerivAt_log_one_sub h1t.ne') hd2).deriv]
      have heq : -(1 - t)⁻¹ - (-1 - t - 2 * t ^ 2) = t ^ 2 * (1 - 2 * t) / (1 - t) := by
        field_simp [h1t.ne']; ring
      rw [heq]
      exact div_nonneg (mul_nonneg (sq_nonneg t) h12t) h1t.le
  have h0 : (0 : ℝ) ∈ Icc 0 (1 / 2) := ⟨le_rfl, by norm_num⟩
  have hu : u ∈ Icc 0 (1 / 2) := ⟨hu0, hu1⟩
  have hu_hi := hmono_upper h0 hu hu0
  have hu_lo := hmono_lower h0 hu hu0
  simp only [neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, Real.log_one, mul_zero] at hu_hi hu_lo
  exact ⟨by linarith, by linarith⟩

private lemma abs_log_sin_div_add_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    |Real.log (Real.sin x / x) + x ^ 2 / 6 + x ^ 4 / 180| ≤ x ^ 6 := by
  let u : ℝ := 1 - Real.sin x / x
  have hsin_lo : x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := poly7_le_sin hx0.le
  have hsin_hi : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := sin_le_poly5 hx0.le
  have hdiv_lo : 1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040 ≤ Real.sin x / x := by
    rw [le_div_iff₀ hx0]
    linarith [show (1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040) * x =
      x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 by ring]
  have hdiv_hi : Real.sin x / x ≤ 1 - x ^ 2 / 6 + x ^ 4 / 120 := by
    rw [div_le_iff₀ hx0]
    linarith [show (1 - x ^ 2 / 6 + x ^ 4 / 120) * x = x - x ^ 3 / 6 + x ^ 5 / 120 by ring]
  have hu_lo : x ^ 2 / 6 - x ^ 4 / 120 ≤ u := by dsimp only [u]; linarith
  have hu_hi : u ≤ x ^ 2 / 6 - x ^ 4 / 120 + x ^ 6 / 5040 := by dsimp only [u]; linarith
  have hx2_le1 : x ^ 2 ≤ 1 := pow_le_one₀ hx0.le hx1
  have hx4_le2 : x ^ 4 ≤ x ^ 2 := pow_le_pow_of_le_one hx0.le hx1 (by decide)
  have hx6_le4 : x ^ 6 ≤ x ^ 4 := pow_le_pow_of_le_one hx0.le hx1 (by decide)
  have hu_nn : 0 ≤ u := by
    have : 0 ≤ x ^ 2 / 6 - x ^ 4 / 120 := by linarith
    linarith
  have hu_le_sq : u ≤ x ^ 2 / 6 := by linarith
  have hu_le_half : u ≤ 1 / 2 := by linarith
  obtain ⟨hlog_lo, hlog_hi⟩ := log_one_sub_bounds hu_nn hu_le_half
  have hlog_eq : Real.log (1 - u) = Real.log (Real.sin x / x) := by
    dsimp only [u]; ring_nf
  rw [hlog_eq] at hlog_lo hlog_hi
  have hu2_lo : (x ^ 2 / 6 - x ^ 4 / 120) ^ 2 ≤ u ^ 2 :=
    pow_le_pow_left₀ (by linarith) hu_lo 2
  have hu2_hi : u ^ 2 ≤ (x ^ 2 / 6) ^ 2 := pow_le_pow_left₀ hu_nn hu_le_sq 2
  have hu3_hi : u ^ 3 ≤ (x ^ 2 / 6) ^ 3 := pow_le_pow_left₀ hu_nn hu_le_sq 3
  have hx8_le6 : x ^ 8 ≤ x ^ 6 := pow_le_pow_of_le_one hx0.le hx1 (by decide)
  have hupper : Real.log (Real.sin x / x) + x ^ 2 / 6 + x ^ 4 / 180 ≤ x ^ 6 := by
    have hcalc :
        -(x ^ 2 / 6 - x ^ 4 / 120) - (x ^ 2 / 6 - x ^ 4 / 120) ^ 2 / 2 +
            x ^ 2 / 6 + x ^ 4 / 180 =
          x ^ 6 / 720 - x ^ 8 / 28800 := by ring
    nlinarith [pow_nonneg hx0.le 6, pow_nonneg hx0.le 8]
  have hlower : -x ^ 6 ≤ Real.log (Real.sin x / x) + x ^ 2 / 6 + x ^ 4 / 180 := by
    have hcalc :
        -(x ^ 2 / 6 - x ^ 4 / 120 + x ^ 6 / 5040) - (x ^ 2 / 6) ^ 2 / 2 -
            2 / 3 * (x ^ 2 / 6) ^ 3 + x ^ 2 / 6 + x ^ 4 / 180 =
          -(149 / 45360 : ℝ) * x ^ 6 := by ring
    nlinarith [pow_nonneg hx0.le 6]
  exact abs_le.mpr ⟨hlower, hupper⟩

private lemma abs_cot_sub_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    |Real.cot x - (1 / x - x / 3 - x ^ 3 / 45)| ≤ x ^ 5 := by
  have hsin_ge : x / 2 ≤ Real.sin x := half_mul_le_sin_on_unit hx0.le hx1
  have hsin_pos : 0 < Real.sin x := lt_of_lt_of_le (half_pos hx0) hsin_ge
  let N : ℝ := 45 * x * Real.cos x - (45 - 15 * x ^ 2 - x ^ 4) * Real.sin x
  have hsplit : Real.cot x - (1 / x - x / 3 - x ^ 3 / 45) = N / (45 * x * Real.sin x) := by
    dsimp only [N]
    rw [Real.cot_eq_cos_div_sin]
    field_simp [hx0.ne', hsin_pos.ne']
    ring
  have hx2_le1 : x ^ 2 ≤ 1 := pow_le_one₀ hx0.le hx1
  have hx4_le1 : x ^ 4 ≤ 1 := pow_le_one₀ hx0.le hx1
  have hcoef_nn : 0 ≤ 45 - 15 * x ^ 2 - x ^ 4 := by linarith
  have hcos_lo := poly6_le_cos hx0.le
  have hcos_hi := cos_le_poly4 hx0.le
  have hsin_lo := poly7_le_sin hx0.le
  have hsin_hi := sin_le_poly5 hx0.le
  have hx9_le7 : x ^ 9 ≤ x ^ 7 := pow_le_pow_of_le_one hx0.le hx1 (by decide)
  have hx11_nonneg : 0 ≤ x ^ 11 := pow_nonneg hx0.le 11
  have hx9_nonneg : 0 ≤ x ^ 9 := pow_nonneg hx0.le 9
  have hx7_nonneg : 0 ≤ x ^ 7 := pow_nonneg hx0.le 7
  have hN_hi : N ≤ x ^ 7 := by
    have hbd : N ≤ 45 * x * (1 - x ^ 2 / 2 + x ^ 4 / 24) -
        (45 - 15 * x ^ 2 - x ^ 4) * (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) := by
      dsimp only [N]
      nlinarith
    have hid :
        45 * x * (1 - x ^ 2 / 2 + x ^ 4 / 24) -
            (45 - 15 * x ^ 2 - x ^ 4) * (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) =
          -(11 / 336 : ℝ) * x ^ 7 + (3 / 560 : ℝ) * x ^ 9 - (1 / 5040 : ℝ) * x ^ 11 := by
      ring
    linarith
  have hN_lo : -x ^ 7 ≤ N := by
    have hbd : 45 * x * (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) -
        (45 - 15 * x ^ 2 - x ^ 4) * (x - x ^ 3 / 6 + x ^ 5 / 120) ≤ N := by
      dsimp only [N]
      nlinarith
    have hid :
        45 * x * (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) -
            (45 - 15 * x ^ 2 - x ^ 4) * (x - x ^ 3 / 6 + x ^ 5 / 120) =
          -(5 / 48 : ℝ) * x ^ 7 + (1 / 120 : ℝ) * x ^ 9 := by
      ring
    linarith
  have hN_abs : |N| ≤ x ^ 7 := abs_le.mpr ⟨hN_lo, hN_hi⟩
  have hden_ge : x ^ 2 ≤ 45 * x * Real.sin x := by nlinarith
  rw [hsplit, abs_div, abs_of_pos (by positivity : 0 < 45 * x * Real.sin x)]
  calc
    |N| / (45 * x * Real.sin x) ≤ x ^ 7 / x ^ 2 := by
      exact div_le_div₀ hx7_nonneg hN_abs (sq_pos_of_pos hx0) hden_ge
    _ = x ^ 5 := by field_simp [hx0.ne']

private lemma abs_sin_sq_sub_poly6_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |Real.sin x ^ 2 - (x ^ 2 - x ^ 4 / 3 + 2 / 45 * x ^ 6)| ≤ x ^ 8 / 100 := by
  let q : ℝ := x - x ^ 3 / 6 + x ^ 5 / 120
  let p : ℝ := q - x ^ 7 / 5040
  have hx3_le1 : x ^ 3 ≤ x := by simpa using pow_le_pow_of_le_one hx0 hx1 (by decide : 1 ≤ 3)
  have hx5_le1 : x ^ 5 ≤ x := by simpa using pow_le_pow_of_le_one hx0 hx1 (by decide : 1 ≤ 5)
  have hp_nn : 0 ≤ p := by
    dsimp only [p, q]
    have hx2_le1 : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1 (n := 2)
    have h1 : 0 ≤ x * (1 - x ^ 2 / 6) := mul_nonneg hx0 (by linarith)
    have h2 : 0 ≤ x ^ 5 * (1 / 120 - x ^ 2 / 5040) :=
      mul_nonneg (pow_nonneg hx0 5) (by linarith)
    linarith [show x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 =
      x * (1 - x ^ 2 / 6) + x ^ 5 * (1 / 120 - x ^ 2 / 5040) by ring]
  have hp_le : p ≤ Real.sin x := poly7_le_sin hx0
  have hq_ge : Real.sin x ≤ q := sin_le_poly5 hx0
  have hq_le : q ≤ x * (1 + 1 / 120) := by
    dsimp only [q]
    nlinarith [pow_nonneg hx0 3]
  have hp2_le : p ^ 2 ≤ Real.sin x ^ 2 := pow_le_pow_left₀ hp_nn hp_le 2
  have hq2_ge : Real.sin x ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (hp_nn.trans hp_le) hq_ge 2
  have hq_err : |q ^ 2 - (x ^ 2 - x ^ 4 / 3 + 2 / 45 * x ^ 6)| ≤ x ^ 8 / 360 := by
    have hid :
        q ^ 2 - (x ^ 2 - x ^ 4 / 3 + 2 / 45 * x ^ 6) =
          -(1 / 360 : ℝ) * x ^ 8 + (1 / 14400 : ℝ) * x ^ 10 := by
      dsimp only [q]; ring
    have hx10_le8 : x ^ 10 ≤ x ^ 8 := pow_le_pow_of_le_one hx0 hx1 (by decide)
    rw [hid, abs_le]
    constructor <;> nlinarith [pow_nonneg hx0 8, pow_nonneg hx0 10]
  have hqp_err : 0 ≤ q ^ 2 - p ^ 2 ∧ q ^ 2 - p ^ 2 ≤ x ^ 8 / 2400 := by
    have hid : q ^ 2 - p ^ 2 = (2 * q - x ^ 7 / 5040) * (x ^ 7 / 5040) := by
      dsimp only [p]; ring
    have hnonneg : 0 ≤ 2 * q - x ^ 7 / 5040 := by
      dsimp only [p, q] at hp_nn ⊢
      linarith [pow_nonneg hx0 7]
    have hle : q ^ 2 - p ^ 2 ≤ 2 * (x * (1 + 1 / 120)) * (x ^ 7 / 5040) := by
      rw [hid]
      refine mul_le_mul (by linarith [pow_nonneg hx0 7]) le_rfl (by positivity) (by positivity)
    have hnorm : 2 * (x * (1 + 1 / 120)) * (x ^ 7 / 5040) ≤ x ^ 8 / 2400 := by
      have heq : 2 * (x * (1 + 1 / 120)) * (x ^ 7 / 5040) = (121 / 302400 : ℝ) * x ^ 8 := by ring
      nlinarith [pow_nonneg hx0 8]
    exact ⟨by rw [hid]; exact mul_nonneg hnonneg (by positivity), hle.trans hnorm⟩
  rw [abs_le] at hq_err ⊢
  constructor <;> linarith

private lemma abs_inv_sin_sq_sub_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    |(Real.sin x ^ 2)⁻¹ - (1 / x ^ 2 + 1 / 3 + x ^ 2 / 15)| ≤ 2 * x ^ 4 := by
  have hsin_ge : x / 2 ≤ Real.sin x := half_mul_le_sin_on_unit hx0.le hx1
  have hsin_pos : 0 < Real.sin x := lt_of_lt_of_le (half_pos hx0) hsin_ge
  let S2 : ℝ := x ^ 2 - x ^ 4 / 3 + 2 / 45 * x ^ 6
  let δ : ℝ := Real.sin x ^ 2 - S2
  have hδ : |δ| ≤ x ^ 8 / 100 := abs_sin_sq_sub_poly6_le hx0.le hx1
  let M : ℝ := 15 * x ^ 2 - (15 + 5 * x ^ 2 + x ^ 4) * Real.sin x ^ 2
  have hsplit : (Real.sin x ^ 2)⁻¹ - (1 / x ^ 2 + 1 / 3 + x ^ 2 / 15) =
      M / (15 * x ^ 2 * Real.sin x ^ 2) := by
    dsimp only [M]
    field_simp [hx0.ne', hsin_pos.ne']
    ring
  have hM_eq : M = (1 / 9 : ℝ) * x ^ 8 - (2 / 45 : ℝ) * x ^ 10 -
      (15 + 5 * x ^ 2 + x ^ 4) * δ := by
    have hsin2 : Real.sin x ^ 2 = S2 + δ := by dsimp only [δ]; ring
    dsimp only [M]; rw [hsin2]; dsimp only [S2]; ring
  have hx10_le8 : x ^ 10 ≤ x ^ 8 := pow_le_pow_of_le_one hx0.le hx1 (by decide)
  have hpoly_le : 15 + 5 * x ^ 2 + x ^ 4 ≤ 21 := by
    nlinarith [pow_le_one₀ hx0.le hx1 (n := 2), pow_le_one₀ hx0.le hx1 (n := 4)]
  have hM_abs : |M| ≤ 2 * x ^ 8 := by
    rw [hM_eq, abs_le] at *
    have h1 : (15 + 5 * x ^ 2 + x ^ 4) * |δ| ≤ 21 * (x ^ 8 / 100) := by
      exact mul_le_mul hpoly_le (abs_le.mpr hδ) (abs_nonneg _) (by norm_num)
    have h2 : -(21 * (x ^ 8 / 100)) ≤ (15 + 5 * x ^ 2 + x ^ 4) * δ ∧
        (15 + 5 * x ^ 2 + x ^ 4) * δ ≤ 21 * (x ^ 8 / 100) := by
      have hab : |(15 + 5 * x ^ 2 + x ^ 4) * δ| ≤ 21 * (x ^ 8 / 100) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 15 + 5 * x ^ 2 + x ^ 4)]
        exact h1
      exact abs_le.mp hab
    constructor <;> linarith [pow_nonneg hx0.le 8, pow_nonneg hx0.le 10]
  have hden_ge : x ^ 4 ≤ 15 * x ^ 2 * Real.sin x ^ 2 := by
    have hsin2 : x ^ 2 / 4 ≤ Real.sin x ^ 2 := by nlinarith
    nlinarith
  rw [hsplit, abs_div, abs_of_pos (by positivity : 0 < 15 * x ^ 2 * Real.sin x ^ 2)]
  calc
    |M| / (15 * x ^ 2 * Real.sin x ^ 2) ≤ (2 * x ^ 8) / x ^ 4 :=
      div_le_div₀ (by positivity) hM_abs (pow_pos hx0 4) hden_ge
    _ = 2 * x ^ 4 := by field_simp [hx0.ne']

private lemma abs_one_add_two_cos_sq_div_sin_pow_sub_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    |(1 + 2 * Real.cos x ^ 2) / Real.sin x ^ 4 - (3 / x ^ 4 + 1 / 15)| ≤ 200 * x ^ 2 := by
  have hsin_ge : x / 2 ≤ Real.sin x := half_mul_le_sin_on_unit hx0.le hx1
  have hsin_pos : 0 < Real.sin x := lt_of_lt_of_le (half_pos hx0) hsin_ge
  let S2 : ℝ := x ^ 2 - x ^ 4 / 3 + 2 / 45 * x ^ 6
  let S4 : ℝ := x ^ 4 - 2 / 3 * x ^ 6 + 1 / 5 * x ^ 8
  let δ : ℝ := Real.sin x ^ 2 - S2
  have hδ : |δ| ≤ x ^ 8 / 100 := abs_sin_sq_sub_poly6_le hx0.le hx1
  have hx6_le4 : x ^ 6 ≤ x ^ 4 := pow_le_pow_of_le_one hx0.le hx1 (by decide)
  have hx4_le2 : x ^ 4 ≤ x ^ 2 := pow_le_pow_of_le_one hx0.le hx1 (by decide)
  have hS2_le : S2 ≤ x ^ 2 := by
    dsimp only [S2]
    linarith [pow_nonneg hx0.le 4]
  have hS2_nn : 0 ≤ S2 := by
    dsimp only [S2]
    linarith [pow_nonneg hx0.le 6]
  have hsin2_le : Real.sin x ^ 2 ≤ x ^ 2 :=
    pow_le_pow_left₀
      (Real.sin_nonneg_of_nonneg_of_le_pi hx0.le (hx1.trans (by linarith [Real.two_le_pi])))
      (sin_le_self_on_nonneg hx0.le) 2
  let ε : ℝ := Real.sin x ^ 4 - S4
  have hε_bound : |ε| ≤ 2 * x ^ 10 := by
    have hdiff : Real.sin x ^ 4 - S2 ^ 2 = (Real.sin x ^ 2 + S2) * δ := by
      dsimp only [δ]; ring
    have hsum_le : Real.sin x ^ 2 + S2 ≤ 2 * x ^ 2 := by linarith
    have hS2_sq : S2 ^ 2 - S4 = -(4 / 135 : ℝ) * x ^ 10 + (4 / 2025 : ℝ) * x ^ 12 := by
      dsimp only [S2, S4]; ring
    have hx12_le10 : x ^ 12 ≤ x ^ 10 := pow_le_pow_of_le_one hx0.le hx1 (by decide)
    have h1 : |Real.sin x ^ 4 - S2 ^ 2| ≤ 2 * x ^ 2 * (x ^ 8 / 100) := by
      rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sin x ^ 2 + S2)]
      exact mul_le_mul hsum_le hδ (abs_nonneg _) (by positivity)
    have h2 : |S2 ^ 2 - S4| ≤ x ^ 10 := by
      rw [hS2_sq, abs_le]; constructor <;> nlinarith [pow_nonneg hx0.le 10, pow_nonneg hx0.le 12]
    have htri : |ε| ≤ |Real.sin x ^ 4 - S2 ^ 2| + |S2 ^ 2 - S4| := by
      dsimp only [ε]
      rw [show Real.sin x ^ 4 - S4 = (Real.sin x ^ 4 - S2 ^ 2) + (S2 ^ 2 - S4) by ring]
      exact abs_add_le _ _
    have hbound : 2 * x ^ 2 * (x ^ 8 / 100) + x ^ 10 ≤ 2 * x ^ 10 := by
      nlinarith [pow_nonneg hx0.le 10]
    exact htri.trans ((add_le_add h1 h2).trans hbound)
  let R : ℝ :=
    45 * (x ^ 4 - Real.sin x ^ 4) - 30 * x ^ 4 * Real.sin x ^ 2 - x ^ 4 * Real.sin x ^ 4
  have hsplit : (1 + 2 * Real.cos x ^ 2) / Real.sin x ^ 4 - (3 / x ^ 4 + 1 / 15) =
      R / (15 * x ^ 4 * Real.sin x ^ 4) := by
    have hpyth := Real.sin_sq_add_cos_sq x
    have hcos : 1 + 2 * Real.cos x ^ 2 = 3 - 2 * Real.sin x ^ 2 := by linarith
    dsimp only [R]
    rw [hcos]
    field_simp [hx0.ne', hsin_pos.ne']
    ring
  have hR_eq : R = -(2 / 3 : ℝ) * x ^ 10 - (1 / 5 : ℝ) * x ^ 12 -
      (45 + x ^ 4) * ε - 30 * x ^ 4 * δ := by
    have hsin2 : Real.sin x ^ 2 = S2 + δ := by dsimp only [δ]; ring
    have hsin4 : Real.sin x ^ 4 = S4 + ε := by dsimp only [ε]; ring
    dsimp only [R]; rw [hsin2, hsin4]; dsimp only [S2, S4]; ring
  have hx12_le10 : x ^ 12 ≤ x ^ 10 := pow_le_pow_of_le_one hx0.le hx1 (by decide)
  have hx4_le1 : x ^ 4 ≤ 1 := pow_le_one₀ hx0.le hx1
  have hR_abs : |R| ≤ 100 * x ^ 10 := by
    have h1 : |(45 + x ^ 4) * ε| ≤ 46 * (2 * x ^ 10) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 45 + x ^ 4)]
      exact mul_le_mul (by linarith) hε_bound (abs_nonneg _) (by norm_num)
    have h2 : |30 * x ^ 4 * δ| ≤ 30 * x ^ 4 * (x ^ 8 / 100) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 30 * x ^ 4)]
      exact mul_le_mul_of_nonneg_left hδ (by positivity)
    rw [hR_eq]
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    rw [abs_le]
    constructor <;> nlinarith [pow_nonneg hx0.le 10, pow_nonneg hx0.le 12]
  have hden_ge : (1 / 2 : ℝ) * x ^ 8 ≤ 15 * x ^ 4 * Real.sin x ^ 4 := by
    have hsin4 : x ^ 4 / 16 ≤ Real.sin x ^ 4 := by
      calc
        x ^ 4 / 16 = (x / 2) ^ 4 := by ring
        _ ≤ Real.sin x ^ 4 := pow_le_pow_left₀ (by positivity) hsin_ge 4
    nlinarith [pow_nonneg hx0.le 4]
  rw [hsplit, abs_div, abs_of_pos (by positivity : 0 < 15 * x ^ 4 * Real.sin x ^ 4)]
  calc
    |R| / (15 * x ^ 4 * Real.sin x ^ 4) ≤ (100 * x ^ 10) / ((1 / 2 : ℝ) * x ^ 8) :=
      div_le_div₀ (by positivity) hR_abs (by positivity) hden_ge
    _ = 200 * x ^ 2 := by field_simp [hx0.ne']; ring

private lemma sum_inv_two_mul_sub_one (ν : ℕ) :
    ∑ l ∈ Finset.Icc 1 ν, (1 : ℝ) / (2 * (l : ℝ) - 1) =
      (harmonic (2 * ν) : ℝ) - (harmonic ν : ℝ) / 2 := by
  induction ν with
  | zero => simp
  | succ ν ih =>
    have h1 : (ν : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 2 * (ν : ℝ) + 1 ≠ 0 := by positivity
    have h3 : 2 * ((ν : ℝ) + 1) ≠ 0 := by positivity
    have hlhs : (1 : ℝ) / (2 * ((ν + 1 : ℕ) : ℝ) - 1) = (2 * (ν : ℝ) + 1)⁻¹ := by
      push_cast; rw [one_div]; congr 1; ring
    have hrhs : (harmonic (2 * (ν + 1)) : ℝ) - (harmonic (ν + 1) : ℝ) / 2 =
        ((harmonic (2 * ν) : ℝ) + (2 * (ν : ℝ) + 1)⁻¹ + (2 * ((ν : ℝ) + 1))⁻¹) -
          ((harmonic ν : ℝ) + ((ν : ℝ) + 1)⁻¹) / 2 := by
      rw [show 2 * (ν + 1) = (2 * ν + 1) + 1 by omega, harmonic_succ, harmonic_succ, harmonic_succ]
      push_cast
      rw [show 2 * (ν : ℝ) + 1 + 1 = 2 * ((ν : ℝ) + 1) by ring]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ ν + 1), ih, hlhs, hrhs]
    field_simp [h1, h2, h3]
    ring

private lemma sum_two_mul_sub_one (ν : ℕ) :
    ∑ l ∈ Finset.Icc 1 ν, (2 * (l : ℝ) - 1) = (ν : ℝ) ^ 2 := by
  induction ν with
  | zero => simp
  | succ ν ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ ν + 1), ih]
    push_cast
    ring

private lemma sum_two_mul_sub_one_cubed (ν : ℕ) :
    ∑ l ∈ Finset.Icc 1 ν, (2 * (l : ℝ) - 1) ^ 3 = (ν : ℝ) ^ 2 * (2 * (ν : ℝ) ^ 2 - 1) := by
  induction ν with
  | zero => simp
  | succ ν ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ ν + 1), ih]
    push_cast
    ring

private lemma isLittleO_neg_five_neg_three :
    (fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℤ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-3 : ℤ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / c)
  filter_upwards [eventually_ge_atTop (max 1 N)] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1c : 1 / c ≤ (n : ℝ) := hN.trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hcn : 1 ≤ c * (n : ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hc).mp h1c
  have hcn2 : 1 ≤ c * (n : ℝ) ^ 2 :=
    by nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast le_trans (le_max_left _ _) hn]
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (zpow_pos hn_pos (-5 : ℤ)), abs_of_pos (zpow_pos hn_pos (-3 : ℤ)),
    show (-5 : ℤ) = -((5 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
    show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_nonneg hn_pos.le 3]

/-! ### Section VI supporting enveloping and gap asymptotic identities -/

/-- **Section VI enveloping three-term expansion (`\eqref{68v76ugi}`)**: for all `n ≥ 2` and
`1 ≤ ν < n`, there exists `λ ∈ (0, 1)` such that
`C_n(ν) = -(2 n / π) log (2 sin (π ν / n)) - (π / (12 n)) csc² (π ν / n)
  + (7 λ π³ / (1440 n³)) (1 + 2 cos² (π ν / n)) csc⁴ (π ν / n)`. -/
theorem exists_genWatsonSum_three_term_expansion {n ν : ℕ} (hn : 2 ≤ n) (hν1 : 1 ≤ ν)
    (hνn : ν < n) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1,
      genWatsonSum n (ν : ℤ) =
        -(2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) -
          Real.pi / (12 * (n : ℝ)) * (Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 2)⁻¹ +
          7 * lam * Real.pi ^ 3 / (1440 * (n : ℝ) ^ 3) *
            (1 + 2 * Real.cos (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 2) *
            (Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 4)⁻¹ := by
  obtain ⟨lam, hlam, hexp⟩ := exists_genWatsonSum_expansion hn hν1 hνn (N := 2) (by decide)
  rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton] at hexp
  have hsin : Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)) ≠ 0 :=
    (sin_pi_mul_div_pos hν1 (by omega)).ne'
  have hcot1 : cotOddDeriv 1 ((ν : ℝ) / (n : ℝ)) =
      -(Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 2)⁻¹ := by
    rw [cotOddDeriv_def, show 2 * 1 - 1 = 1 by rfl, ← mul_div_assoc,
      Real.iteratedDeriv_cot_one hsin, show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg,
      zpow_natCast]
  have hcot2 : cotOddDeriv 2 ((ν : ℝ) / (n : ℝ)) =
      -2 * (1 + 2 * Real.cos (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 2) /
        Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 4 := by
    rw [cotOddDeriv_def, show 2 * 2 - 1 = 3 by rfl, ← mul_div_assoc,
      Real.iteratedDeriv_cot_three hsin]
  have hb2 : bernoulli 2 = 1 / 6 := by rw [bernoulli_two]; norm_num
  have hb4 : bernoulli 4 = -1 / 30 := by
    have h5 := sum_bernoulli 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
      bernoulli_zero, bernoulli_one, bernoulli_two,
      bernoulli_eq_zero_of_odd (⟨1, rfl⟩ : Odd 3) (by omega)] at h5
    norm_num at h5; linarith
  have hf2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  have hf4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  have hz1 : (2 : ℝ) ^ (1 - 2 * ((1 : ℕ) : ℤ)) = 1 / 2 := by norm_num
  have hz2 : (2 : ℝ) ^ (1 - 2 * ((2 : ℕ) : ℤ)) = 1 / 8 := by norm_num
  refine ⟨lam, hlam, ?_⟩
  rw [hexp, hcot1, hcot2]
  simp only [show 2 * (1 : ℕ) = 2 by rfl, show 2 * (2 : ℕ) = 4 by rfl,
    show 2 - 1 = 1 by rfl, show 4 - 1 = 3 by rfl, pow_one, hf2, hf4, hb2, hb4, hz1, hz2]
  ring

/-- **Section VI gap expansion (`\eqref{8uyb098yb}`)**: for every fixed `ν ≥ 1`,
`(7 π³ / (1440 n³)) (1 + 2 cos² (π ν / n)) csc⁴ (π ν / n) =
7 n / (480 π ν⁴) + 7 π³ / (21600 n³) + O(n⁻⁵)`. -/
theorem upperBoundTermB_gap_asymptotics {ν : ℕ} (hν : 1 ≤ ν) :
    (fun n : ℕ ↦
      (upperBoundTermB n (ν : ℤ) - lowerBoundTermA n (ν : ℤ)) -
        (7 * (n : ℝ) / (480 * Real.pi * (ν : ℝ) ^ 4) +
          7 * Real.pi ^ 3 / (21600 * (n : ℝ) ^ 3)))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℤ)) := by
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
  let C : ℝ := 7 * Real.pi ^ 3 / 1440 * (200 * (Real.pi * (ν : ℝ)) ^ 2)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (4 * ν + 1)] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let x : ℝ := Real.pi * (ν : ℝ) / (n : ℝ)
  have hx0 : 0 < x := by dsimp only [x]; positivity
  have hx1 : x ≤ 1 := by
    dsimp only [x]
    rw [div_le_one hn_pos]
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hn4 : 4 * (ν : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 * ν ≤ n)
    nlinarith
  have hgap := abs_one_add_two_cos_sq_div_sin_pow_sub_le hx0 hx1
  have hmain :
      (upperBoundTermB n (ν : ℤ) - lowerBoundTermA n (ν : ℤ)) -
          (7 * (n : ℝ) / (480 * Real.pi * (ν : ℝ) ^ 4) +
            7 * Real.pi ^ 3 / (21600 * (n : ℝ) ^ 3)) =
        (7 * Real.pi ^ 3 / (1440 * (n : ℝ) ^ 3)) *
          ((1 + 2 * Real.cos x ^ 2) / Real.sin x ^ 4 - (3 / x ^ 4 + 1 / 15)) := by
    rw [upperBoundTermB_sub_lowerBoundTermA, Int.cast_natCast]
    dsimp only [x]
    field_simp [Real.pi_ne_zero, hν_pos.ne', hn_pos.ne']
    ring
  rw [hmain, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < 7 * Real.pi ^ 3 / (1440 * (n : ℝ) ^ 3)),
    abs_of_pos (zpow_pos hn_pos (-5 : ℤ)),
    show (-5 : ℤ) = -((5 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  calc
    7 * Real.pi ^ 3 / (1440 * (n : ℝ) ^ 3) *
        |(1 + 2 * Real.cos x ^ 2) / Real.sin x ^ 4 - (3 / x ^ 4 + 1 / 15)|
      ≤ 7 * Real.pi ^ 3 / (1440 * (n : ℝ) ^ 3) * (200 * x ^ 2) := by gcongr
    _ = C * ((n : ℝ) ^ 5)⁻¹ := by
      dsimp only [C, x]
      field_simp [hn_pos.ne']

/-! ### Theorems 8 and 7: Asymptotic expansions of `C_n(ν)` -/

/-- **Theorem 8, sharp `O(n⁻⁵)` form**: for every fixed `ν ≥ 1`,
`C_n(ν) = -(2 n / π) log (2 sin (π ν / n)) + n g(ν) - π / (36 n) -
((120 ν² - 7) π³ / (21600 n³)) + O(n⁻⁵)` as `n → ∞`. -/
theorem genWatsonSum_asymptotics_cosecant_free_isBigO {ν : ℕ} (hν : 1 ≤ ν) :
    (fun n : ℕ ↦
      genWatsonSum n (ν : ℤ) -
        (-(2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) +
          (n : ℝ) * errApproxG ν - Real.pi / (36 * (n : ℝ)) -
          (120 * (ν : ℝ) ^ 2 - 7) * Real.pi ^ 3 / (21600 * (n : ℝ) ^ 3)))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℤ)) := by
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
  let Err_cot : ℕ → ℝ := fun n ↦
    (-2 * ∑ l ∈ Finset.Icc 1 ν, Real.cot ((2 * (l : ℝ) - 1) * Real.pi / (2 * (n : ℝ)))) -
      (-(4 * (n : ℝ) / Real.pi) * ((harmonic (2 * ν) : ℝ) - (harmonic ν : ℝ) / 2) +
        Real.pi * (ν : ℝ) ^ 2 / (3 * (n : ℝ)) +
        Real.pi ^ 3 * (ν : ℝ) ^ 2 * (2 * (ν : ℝ) ^ 2 - 1) / (180 * (n : ℝ) ^ 3))
  let Err_log : ℕ → ℝ := fun n ↦
    (2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) -
      ((2 * (n : ℝ) / Real.pi) *
          (Real.log 2 + Real.log Real.pi + Real.log (ν : ℝ) - Real.log (n : ℝ)) -
        Real.pi * (ν : ℝ) ^ 2 / (3 * (n : ℝ)) -
        Real.pi ^ 3 * (ν : ℝ) ^ 4 / (90 * (n : ℝ) ^ 3))
  have hcot_O : Err_cot =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℤ)) := by
    let C1 : ℝ := 2 * (ν : ℝ) * (Real.pi * (ν : ℝ)) ^ 5
    refine Asymptotics.IsBigO.of_bound C1 ?_
    filter_upwards [eventually_ge_atTop (4 * ν + 1)] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsum1 :
        ∑ l ∈ Finset.Icc 1 ν, ((2 * (n : ℝ)) / ((2 * (l : ℝ) - 1) * Real.pi)) =
          (2 * (n : ℝ) / Real.pi) * ((harmonic (2 * ν) : ℝ) - (harmonic ν : ℝ) / 2) := by
      rw [← sum_inv_two_mul_sub_one ν, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hl).1
      have h2l : 2 * (l : ℝ) - 1 ≠ 0 := by linarith
      field_simp [Real.pi_ne_zero, h2l]
    have hsum2 :
        ∑ l ∈ Finset.Icc 1 ν, ((2 * (l : ℝ) - 1) * Real.pi / (2 * (n : ℝ)) / 3) =
          Real.pi * (ν : ℝ) ^ 2 / (6 * (n : ℝ)) := by
      have h : ∑ l ∈ Finset.Icc 1 ν, ((2 * (l : ℝ) - 1) * Real.pi / (2 * (n : ℝ)) / 3) =
          (Real.pi / (6 * (n : ℝ))) * ∑ l ∈ Finset.Icc 1 ν, (2 * (l : ℝ) - 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h, sum_two_mul_sub_one ν]; ring
    have hsum3 :
        ∑ l ∈ Finset.Icc 1 ν, (((2 * (l : ℝ) - 1) * Real.pi / (2 * (n : ℝ))) ^ 3 / 45) =
          Real.pi ^ 3 * (ν : ℝ) ^ 2 * (2 * (ν : ℝ) ^ 2 - 1) / (360 * (n : ℝ) ^ 3) := by
      have h : ∑ l ∈ Finset.Icc 1 ν, (((2 * (l : ℝ) - 1) * Real.pi / (2 * (n : ℝ))) ^ 3 / 45) =
          (Real.pi ^ 3 / (360 * (n : ℝ) ^ 3)) *
            ∑ l ∈ Finset.Icc 1 ν, (2 * (l : ℝ) - 1) ^ 3 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h, sum_two_mul_sub_one_cubed ν]; ring
    have hErr :
        Err_cot n =
          -2 * ∑ l ∈ Finset.Icc 1 ν,
            (Real.cot ((2 * (l : ℝ) - 1) * Real.pi / (2 * (n : ℝ))) -
              (1 / ((2 * (l : ℝ) - 1) * Real.pi / (2 * (n : ℝ))) -
                ((2 * (l : ℝ) - 1) * Real.pi / (2 * (n : ℝ))) / 3 -
                ((2 * (l : ℝ) - 1) * Real.pi / (2 * (n : ℝ))) ^ 3 / 45)) := by
      dsimp only [Err_cot]
      simp_rw [Finset.sum_sub_distrib, one_div_div]
      rw [hsum1, hsum2, hsum3]
      ring
    have hterm_bd : ∀ l ∈ Finset.Icc 1 ν,
        |Real.cot ((2 * (l : ℝ) - 1) * Real.pi / (2 * (n : ℝ))) -
          (1 / ((2 * (l : ℝ) - 1) * Real.pi / (2 * (n : ℝ))) -
            ((2 * (l : ℝ) - 1) * Real.pi / (2 * (n : ℝ))) / 3 -
            ((2 * (l : ℝ) - 1) * Real.pi / (2 * (n : ℝ))) ^ 3 / 45)| ≤
          (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 5 := fun l hl ↦ by
      obtain ⟨hl1, hlν⟩ := Finset.mem_Icc.mp hl
      have hl1R : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl1
      have hlνR : (l : ℝ) ≤ ν := by exact_mod_cast hlν
      let xl : ℝ := (2 * (l : ℝ) - 1) * Real.pi / (2 * (n : ℝ))
      have hxl0 : 0 < xl := by
        dsimp only [xl]; exact div_pos (mul_pos (by linarith) Real.pi_pos) (by positivity)
      have hxl_le : xl ≤ Real.pi * (ν : ℝ) / (n : ℝ) := by
        dsimp only [xl]
        rw [div_le_div_iff₀ (by positivity) hn_pos]
        have hpin : 0 < Real.pi * (n : ℝ) := mul_pos Real.pi_pos hn_pos
        nlinarith
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hn4 : 4 * (ν : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 * ν ≤ n)
      have hx_le1 : Real.pi * (ν : ℝ) / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]; nlinarith
      exact (abs_cot_sub_le hxl0 (hxl_le.trans hx_le1)).trans
        (pow_le_pow_left₀ hxl0.le hxl_le 5)
    rw [hErr, Real.norm_eq_abs, abs_mul, abs_neg, abs_two,
      Real.norm_eq_abs, abs_of_pos (zpow_pos hn_pos (-5 : ℤ)),
      show (-5 : ℤ) = -((5 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
    have hsum_bd := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_bd)
    rw [Finset.sum_const, Nat.card_Icc, show ν + 1 - 1 = ν by omega, nsmul_eq_mul] at hsum_bd
    calc
      2 * |∑ l ∈ Finset.Icc 1 ν, _| ≤ 2 * ((ν : ℝ) * (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 5) :=
        mul_le_mul_of_nonneg_left hsum_bd zero_le_two
      _ = C1 * ((n : ℝ) ^ 5)⁻¹ := by
        dsimp only [C1]; field_simp [hn_pos.ne']
  have hlog_O : Err_log =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℤ)) := by
    let C2 : ℝ := 2 / Real.pi * (Real.pi * (ν : ℝ)) ^ 6
    refine Asymptotics.IsBigO.of_bound C2 ?_
    filter_upwards [eventually_ge_atTop (4 * ν + 1)] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    let y : ℝ := Real.pi * (ν : ℝ) / (n : ℝ)
    have hy0 : 0 < y := by dsimp only [y]; positivity
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hn4 : 4 * (ν : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 * ν ≤ n)
    have hy1 : y ≤ 1 := by dsimp only [y]; rw [div_le_one hn_pos]; nlinarith
    have hsin_pos : 0 < Real.sin y :=
      Real.sin_pos_of_pos_of_lt_pi hy0 (hy1.trans_lt (by linarith [Real.two_le_pi]))
    have h2sin : 2 * Real.sin y = (2 * y) * (Real.sin y / y) := by field_simp [hy0.ne']
    have hlog_split :
        Real.log (2 * Real.sin y) =
          (Real.log 2 + Real.log Real.pi + Real.log (ν : ℝ) - Real.log (n : ℝ)) +
            Real.log (Real.sin y / y) := by
      have hlog2y :
          Real.log (2 * y) = Real.log 2 + Real.log Real.pi + Real.log (ν : ℝ) - Real.log (n : ℝ) :=
        by
          dsimp only [y]
          rw [show 2 * (Real.pi * (ν : ℝ) / (n : ℝ)) = 2 * Real.pi * (ν : ℝ) / (n : ℝ) by ring,
            Real.log_div (by positivity) hn_pos.ne',
            Real.log_mul (by positivity) hν_pos.ne',
            Real.log_mul two_ne_zero Real.pi_ne_zero]
      rw [h2sin, Real.log_mul (by positivity) (div_pos hsin_pos hy0).ne', hlog2y]
    have hErr : Err_log n = (2 * (n : ℝ) / Real.pi) *
        (Real.log (Real.sin y / y) + y ^ 2 / 6 + y ^ 4 / 180) := by
      dsimp only [Err_log]
      change (2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin y) - _ = _
      rw [hlog_split]
      dsimp only [y]
      field_simp [Real.pi_ne_zero, hn_pos.ne']
      ring
    rw [hErr, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * (n : ℝ) / Real.pi),
      Real.norm_eq_abs, abs_of_pos (zpow_pos hn_pos (-5 : ℤ)),
      show (-5 : ℤ) = -((5 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
    calc
      2 * (n : ℝ) / Real.pi * |Real.log (Real.sin y / y) + y ^ 2 / 6 + y ^ 4 / 180|
        ≤ 2 * (n : ℝ) / Real.pi * y ^ 6 := by
          gcongr; exact abs_log_sin_div_add_le hy0 hy1
      _ = C2 * ((n : ℝ) ^ 5)⁻¹ := by
          dsimp only [C2, y]; field_simp [Real.pi_ne_zero, hn_pos.ne']
  have hcomb := (watsonSum_asymptotics_order_five.add hcot_O).add hlog_O
  refine hcomb.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog2n : Real.log (2 * (n : ℝ) / Real.pi) =
      Real.log 2 + Real.log (n : ℝ) - Real.log Real.pi := by
    rw [Real.log_div (by positivity) Real.pi_ne_zero, Real.log_mul two_ne_zero hn0]
  rw [genWatsonSum_eq_watsonSum_sub_two_sum_cot hn ν, errApproxG_def]
  dsimp only [Err_cot, Err_log]
  rw [hlog2n]
  generalize watsonSum n = W
  generalize ∑ l ∈ Finset.Icc 1 ν, Real.cot ((2 * (l : ℝ) - 1) * Real.pi / (2 * (n : ℝ))) = Scot
  generalize Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) = Lsin
  field_simp [Real.pi_ne_zero, hn0]
  ring

/-- **Theorem 8, paper `o(n⁻³)` form**: for every fixed `ν ≥ 1`,
`C_n(ν) = -(2 n / π) log (2 sin (π ν / n)) + n g(ν) - π / (36 n) -
((120 ν² - 7) π³ / (21600 n³)) + o(n⁻³)` as `n → ∞`. -/
theorem genWatsonSum_asymptotics_cosecant_free {ν : ℕ} (hν : 1 ≤ ν) :
    (fun n : ℕ ↦
      genWatsonSum n (ν : ℤ) -
        (-(2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) +
          (n : ℝ) * errApproxG ν - Real.pi / (36 * (n : ℝ)) -
          (120 * (ν : ℝ) ^ 2 - 7) * Real.pi ^ 3 / (21600 * (n : ℝ) ^ 3)))
      =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-3 : ℤ)) :=
  (genWatsonSum_asymptotics_cosecant_free_isBigO hν).trans_isLittleO isLittleO_neg_five_neg_three

/-- **Theorem 7, sharp `O(n⁻⁵)` form**: for every fixed `ν ≥ 1`,
`C_n(ν) = -(2 n / π) log (2 sin (π ν / n)) - (π / (12 n)) csc² (π ν / n) + n f(ν) +
7 π³ / (21600 n³) + O(n⁻⁵)` as `n → ∞`. -/
theorem genWatsonSum_asymptotics_accurate_isBigO {ν : ℕ} (hν : 1 ≤ ν) :
    (fun n : ℕ ↦
      genWatsonSum n (ν : ℤ) -
        (-(2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) -
          Real.pi / (12 * (n : ℝ)) * (Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 2)⁻¹ +
          (n : ℝ) * errApproxF ν + 7 * Real.pi ^ 3 / (21600 * (n : ℝ) ^ 3)))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℤ)) := by
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
  let Err_csc : ℕ → ℝ := fun n ↦
    Real.pi / (12 * (n : ℝ)) *
      ((Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 2)⁻¹ -
        (1 / (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 2 + 1 / 3 +
          (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 2 / 15))
  have hcsc_O : Err_csc =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℤ)) := by
    let C : ℝ := Real.pi / 12 * (2 * (Real.pi * (ν : ℝ)) ^ 4)
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop (4 * ν + 1)] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    let x : ℝ := Real.pi * (ν : ℝ) / (n : ℝ)
    have hx0 : 0 < x := by dsimp only [x]; positivity
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hn4 : 4 * (ν : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 * ν ≤ n)
    have hx1 : x ≤ 1 := by dsimp only [x]; rw [div_le_one hn_pos]; nlinarith
    dsimp only [Err_csc]
    change |Real.pi / (12 * (n : ℝ)) *
        ((Real.sin x ^ 2)⁻¹ - (1 / x ^ 2 + 1 / 3 + x ^ 2 / 15))| ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / (12 * (n : ℝ))),
      abs_of_pos (zpow_pos hn_pos (-5 : ℤ)),
      show (-5 : ℤ) = -((5 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
    calc
      Real.pi / (12 * (n : ℝ)) * |(Real.sin x ^ 2)⁻¹ - (1 / x ^ 2 + 1 / 3 + x ^ 2 / 15)|
        ≤ Real.pi / (12 * (n : ℝ)) * (2 * x ^ 4) := by
          gcongr; exact abs_inv_sin_sq_sub_le hx0 hx1
      _ = C * ((n : ℝ) ^ 5)⁻¹ := by
          dsimp only [C, x]; field_simp [hn_pos.ne']
  have hcomb := (genWatsonSum_asymptotics_cosecant_free_isBigO hν).add hcsc_O
  refine hcomb.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [errApproxF_eq_errApproxG_add]
  dsimp only [Err_csc]
  field_simp [Real.pi_ne_zero, hν_pos.ne', hn0]
  ring

/-- **Theorem 7, paper `o(n⁻³)` form**: for every fixed `ν ≥ 1`,
`C_n(ν) = -(2 n / π) log (2 sin (π ν / n)) - (π / (12 n)) csc² (π ν / n) + n f(ν) +
7 π³ / (21600 n³) + o(n⁻³)` as `n → ∞`. -/
theorem genWatsonSum_asymptotics_accurate {ν : ℕ} (hν : 1 ≤ ν) :
    (fun n : ℕ ↦
      genWatsonSum n (ν : ℤ) -
        (-(2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) -
          Real.pi / (12 * (n : ℝ)) * (Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 2)⁻¹ +
          (n : ℝ) * errApproxF ν + 7 * Real.pi ^ 3 / (21600 * (n : ℝ) ^ 3)))
      =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-3 : ℤ)) :=
  (genWatsonSum_asymptotics_accurate_isBigO hν).trans_isLittleO isLittleO_neg_five_neg_three

/-! ### Theorem 6: Simple approximation, asymptotic equivalence, and linear error divergence -/

/-- **Theorem 6, linear approximation error**: for every fixed `ν ≥ 1`,
`C_n(ν) - simpleApprox n ν ~ (f(ν) - 7 / (480 π ν⁴)) n` as `n → ∞` (a non-zero linear bias since
`f(ν) < 7 / (480 π ν⁴)`). -/
theorem genWatsonSum_sub_simpleApprox_isEquivalent {ν : ℕ} (hν : 1 ≤ ν) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ genWatsonSum n (ν : ℤ) - simpleApprox n ν)
      (fun n : ℕ ↦ (errApproxF ν - 7 / (480 * Real.pi * (ν : ℝ) ^ 4)) * (n : ℝ)) := by
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
  have hc_neg : errApproxF ν - 7 / (480 * Real.pi * (ν : ℝ) ^ 4) < 0 :=
    sub_neg.mpr (errApproxF_lt hν)
  let c : ℝ := errApproxF ν - 7 / (480 * Real.pi * (ν : ℝ) ^ 4)
  have hc_ne : c ≠ 0 := hc_neg.ne
  have h7 := genWatsonSum_asymptotics_accurate_isBigO hν
  obtain ⟨C, hC⟩ := h7.bound
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro ε hε
  let M : ℝ := 7 * Real.pi ^ 3 / 21600 + C
  have hinv3 : Filter.Tendsto (fun n : ℕ ↦ M / (n : ℝ) ^ 4) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 4)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (by omega : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using h0.const_mul M
  have hlim : ∀ᶠ n : ℕ in Filter.atTop, |M| / (n : ℝ) ^ 4 ≤ ε * |c| := by
    have hlim' : Filter.Tendsto (fun n : ℕ ↦ |M| / (n : ℝ) ^ 4) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 4)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_pow_atTop (by omega : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop)
      simpa [div_eq_mul_inv] using h0.const_mul |M|
    exact (hlim'.eventually (ge_mem_nhds (mul_pos hε (abs_pos.mpr hc_ne))))
  filter_upwards [hC, hlim, eventually_ge_atTop 1] with n hn_bd hn_lim hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hdiff_eq :
      (genWatsonSum n (ν : ℤ) - simpleApprox n ν) - c * (n : ℝ) =
        (genWatsonSum n (ν : ℤ) -
          (-(2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) -
            Real.pi / (12 * (n : ℝ)) * (Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 2)⁻¹ +
            (n : ℝ) * errApproxF ν + 7 * Real.pi ^ 3 / (21600 * (n : ℝ) ^ 3))) +
          7 * Real.pi ^ 3 / (21600 * (n : ℝ) ^ 3) := by
    dsimp only [c]
    rw [simpleApprox_def]
    ring
  rw [Pi.sub_apply, hdiff_eq]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (zpow_pos hn_pos (-5 : ℤ)),
    show (-5 : ℤ) = -((5 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast] at hn_bd
  have hpow : (1 : ℝ) / (n : ℝ) ^ 5 ≤ 1 / (n : ℝ) ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hn3 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 5 := by
      have : 1 ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith [pow_nonneg hn_pos.le 3]
    linarith
  have htri :
      |(genWatsonSum n (ν : ℤ) -
          (-(2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) -
            Real.pi / (12 * (n : ℝ)) * (Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 2)⁻¹ +
            (n : ℝ) * errApproxF ν + 7 * Real.pi ^ 3 / (21600 * (n : ℝ) ^ 3))) +
          7 * Real.pi ^ 3 / (21600 * (n : ℝ) ^ 3)| ≤
        C * ((n : ℝ) ^ 5)⁻¹ + 7 * Real.pi ^ 3 / (21600 * (n : ℝ) ^ 3) := by
    refine (abs_add_le _ _).trans (add_le_add hn_bd ?_)
    rw [abs_of_pos (by positivity)]
  have hC_nn : 0 ≤ C := by
    have : 0 ≤ C * ((n : ℝ) ^ 5)⁻¹ := (abs_nonneg _).trans hn_bd
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have hmaj :
      C * ((n : ℝ) ^ 5)⁻¹ + 7 * Real.pi ^ 3 / (21600 * (n : ℝ) ^ 3) ≤ |M| / (n : ℝ) ^ 3 := by
    have hC1 : C * ((n : ℝ) ^ 5)⁻¹ ≤ C / (n : ℝ) ^ 3 := by
      rw [inv_eq_one_div, show C / (n : ℝ) ^ 3 = C * (1 / (n : ℝ) ^ 3) by ring]
      exact mul_le_mul_of_nonneg_left hpow hC_nn
    have hM_nn : M = 7 * Real.pi ^ 3 / 21600 + C := rfl
    have hM_pos : 0 ≤ M := by positivity
    rw [abs_of_nonneg hM_pos, hM_nn, add_div]
    linarith [show 7 * Real.pi ^ 3 / (21600 * (n : ℝ) ^ 3) =
      (7 * Real.pi ^ 3 / 21600) / (n : ℝ) ^ 3 by ring]
  have hstep : |M| / (n : ℝ) ^ 3 ≤ ε * |c * (n : ℝ)| := by
    rw [abs_mul, abs_of_pos hn_pos, div_le_iff₀ (pow_pos hn_pos 3)]
    have := (div_le_iff₀ (pow_pos hn_pos 4)).mp hn_lim
    nlinarith [show (n : ℝ) ^ 4 = (n : ℝ) ^ 3 * (n : ℝ) by ring]
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact htri.trans (hmaj.trans hstep)

/-- **Theorem 6, error magnitude divergence**: for every fixed `ν ≥ 1`,
`|C_n(ν) - simpleApprox n ν| → +∞` as `n → ∞`. -/
theorem tendsto_abs_genWatsonSum_sub_simpleApprox_atTop {ν : ℕ} (hν : 1 ≤ ν) :
    Filter.Tendsto (fun n : ℕ ↦ |genWatsonSum n (ν : ℤ) - simpleApprox n ν|)
      Filter.atTop Filter.atTop := by
  let c : ℝ := errApproxF ν - 7 / (480 * Real.pi * (ν : ℝ) ^ 4)
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < |c| := abs_pos.mpr (sub_neg.mpr (errApproxF_lt hν)).ne
  have heq := genWatsonSum_sub_simpleApprox_isEquivalent hν
  have h12 : ∀ᶠ n : ℕ in Filter.atTop,
      |c| / 2 * (n : ℝ) ≤ |genWatsonSum n (ν : ℤ) - simpleApprox n ν| := by
    have hlo := (Asymptotics.isLittleO_iff.mp heq) (half_pos (zero_lt_one (α := ℝ)))
    filter_upwards [hlo] with n hn
    have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hn_abs] at hn
    have htri := abs_sub_abs_le_abs_sub (c * (n : ℝ)) (genWatsonSum n (ν : ℤ) - simpleApprox n ν)
    rw [abs_sub_comm (c * (n : ℝ)), abs_mul, hn_abs] at htri
    linarith
  have hlin : Filter.Tendsto (fun n : ℕ ↦ |c| / 2 * (n : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (half_pos hc_pos) tendsto_natCast_atTop_atTop
  exact Filter.tendsto_atTop_mono' Filter.atTop h12 hlin

/-- **Theorem 6, non-vanishing error**: the approximation error
`C_n(ν) - simpleApprox n ν` does not converge to `0` as `n → ∞`. -/
theorem not_tendsto_genWatsonSum_sub_simpleApprox_zero {ν : ℕ} (hν : 1 ≤ ν) :
    ¬ Filter.Tendsto (fun n : ℕ ↦ genWatsonSum n (ν : ℤ) - simpleApprox n ν)
      Filter.atTop (nhds 0) := by
  intro ht
  have habs := ht.abs
  rw [abs_zero] at habs
  exact not_tendsto_atTop_of_tendsto_nhds habs (tendsto_abs_genWatsonSum_sub_simpleApprox_atTop hν)

/-- **Theorem 6, asymptotic equivalence**: for every fixed `ν ≥ 1`,
`simpleApprox n ν ~ C_n(ν)` as `n → ∞`. -/
theorem simpleApprox_isEquivalent {ν : ℕ} (hν : 1 ≤ ν) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ simpleApprox n ν)
      (fun n : ℕ ↦ genWatsonSum n (ν : ℤ)) := by
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
  let c : ℝ := errApproxF ν - 7 / (480 * Real.pi * (ν : ℝ) ^ 4)
  have hlead := genWatsonSum_isEquivalent_fixed hν
  have hdiff := genWatsonSum_sub_simpleApprox_isEquivalent hν
  have hlin_o :
      (fun n : ℕ ↦ c * (n : ℝ)) =o[Filter.atTop]
        (fun n : ℕ ↦
          -(2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)))) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨N1, hN1⟩ :=
      exists_nat_ge (Real.exp (Real.pi * |c| / (2 * ε)) * (4 * Real.pi * (ν : ℝ)))
    filter_upwards [eventually_ge_atTop (max (4 * ν + 1) N1)] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    let y : ℝ := Real.pi * (ν : ℝ) / (n : ℝ)
    have hy0 : 0 < y := by dsimp only [y]; positivity
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hn4 : 4 * (ν : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (by omega : 4 * ν ≤ 4 * ν + 1) (le_trans (le_max_left _ _) hn))
    have hy1 : y ≤ 1 := by dsimp only [y]; rw [div_le_one hn_pos]; nlinarith
    have hsin_pos : 0 < Real.sin y :=
      Real.sin_pos_of_pos_of_lt_pi hy0 (hy1.trans_lt (by linarith [Real.two_le_pi]))
    have hsin_le : 2 * Real.sin y ≤ 2 * y := by linarith [sin_le_self_on_nonneg hy0.le]
    have hN1_le : Real.exp (Real.pi * |c| / (2 * ε)) * (4 * Real.pi * (ν : ℝ)) ≤ (n : ℝ) :=
      hN1.trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
    have hexp_ge1 : 1 ≤ Real.exp (Real.pi * |c| / (2 * ε)) :=
      Real.one_le_exp (by positivity)
    have h2sin_lt1 : 2 * Real.sin y < 1 := by
      have h1 : 2 * Real.pi * (ν : ℝ) ≤ (n : ℝ) / 2 := by nlinarith
      have h2 : 2 * y ≤ 1 / 2 := by
        dsimp only [y]
        rw [show 2 * (Real.pi * (ν : ℝ) / (n : ℝ)) = 2 * Real.pi * (ν : ℝ) / (n : ℝ) by ring,
          div_le_iff₀ hn_pos]
        linarith
      linarith
    have hinv_ge : Real.exp (Real.pi * |c| / (2 * ε)) ≤ (2 * Real.sin y)⁻¹ := by
      rw [le_inv_comm₀ (Real.exp_pos _) (by positivity)]
      calc
        2 * Real.sin y ≤ 2 * (Real.pi * (ν : ℝ) / (n : ℝ)) := hsin_le
        _ ≤ (4 * Real.pi * (ν : ℝ)) / (n : ℝ) := by
            rw [show 2 * (Real.pi * (ν : ℝ) / (n : ℝ)) =
              (2 * Real.pi * (ν : ℝ)) / (n : ℝ) by ring]
            exact div_le_div_of_nonneg_right (by linarith [mul_pos Real.pi_pos hν_pos]) hn_pos.le
        _ ≤ (Real.exp (Real.pi * |c| / (2 * ε)))⁻¹ := by
            rw [div_le_iff₀ hn_pos, inv_eq_one_div, one_div_mul_eq_div,
              le_div_iff₀ (Real.exp_pos _)]
            linarith
    have hlog_ge : Real.pi * |c| / (2 * ε) ≤ -Real.log (2 * Real.sin y) := by
      have hl := Real.log_le_log (Real.exp_pos _) hinv_ge
      rwa [Real.log_exp, Real.log_inv] at hl
    have hlog_neg : Real.log (2 * Real.sin y) < 0 :=
      Real.log_neg (by positivity) h2sin_lt1
    have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hn_abs, abs_mul, abs_neg,
      abs_of_pos (by positivity : 0 < 2 * (n : ℝ) / Real.pi),
      abs_of_neg hlog_neg]
    have hmul : Real.pi * |c| ≤ (2 * ε) * (-Real.log (2 * Real.sin y)) := by
      rw [mul_comm (2 * ε)]
      exact (div_le_iff₀ (mul_pos two_pos hε)).mp hlog_ge
    have hc_le : |c| ≤ ε * (2 / Real.pi * -Real.log (2 * Real.sin y)) := by
      rw [show ε * (2 / Real.pi * -Real.log (2 * Real.sin y)) =
        (2 * ε * -Real.log (2 * Real.sin y)) / Real.pi by ring, le_div_iff₀ Real.pi_pos]
      linarith
    calc
      |c| * (n : ℝ)
        ≤ (ε * (2 / Real.pi * -Real.log (2 * Real.sin y))) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg n)
      _ = ε * (2 * (n : ℝ) / Real.pi * -Real.log (2 * Real.sin y)) := by ring
  have hmain := ((hdiff.isBigO.trans_isLittleO hlin_o).trans_isBigO hlead.symm.isBigO).neg_left
  refine hmain.congr' (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  simp [sub_eq_add_neg, add_comm]

/-! ### Concrete intended-domain evaluations and non-vacuity witnesses -/

/-- Concrete evaluation `C_4(1) = -1` on the canonical generalized Watson sum. -/
theorem genWatsonSum_four_one : genWatsonSum 4 1 = -1 := by
  rw [genWatsonSum_def, show Finset.Icc 1 (4 - 1) = {1, 2, 3} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, Int.cast_one,
    Nat.cast_one, Nat.cast_ofNat]
  have h1 : Real.cos (2 * Real.pi * 1 * 1 / 4) = 0 := by
    rw [show 2 * Real.pi * 1 * 1 / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have h2 : Real.cos (2 * Real.pi * 1 * 2 / 4) = -1 := by
    rw [show 2 * Real.pi * 1 * 2 / 4 = Real.pi by ring, Real.cos_pi]
  have h2s : Real.sin (Real.pi * 2 / 4) = 1 := by
    rw [show Real.pi * 2 / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have h3 : Real.cos (2 * Real.pi * 1 * 3 / 4) = 0 := by
    rw [show 2 * Real.pi * 1 * 3 / 4 = Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  rw [h1, h2, h2s, h3]
  ring

/-- Concrete non-vacuity witness for Theorem 5 (`genWatsonSum_bounds`) at `(n, ν) = (4, 1)`. -/
theorem genWatsonSum_four_one_bounds_witness :
    -(2 * (4 : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (1 : ℝ) / (4 : ℝ))) +
        lowerBoundTermA 4 1 <
      genWatsonSum 4 1 ∧
    genWatsonSum 4 1 <
      -(2 * (4 : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (1 : ℝ) / (4 : ℝ))) +
        upperBoundTermB 4 1 := by
  simpa only [Nat.cast_one, Nat.cast_ofNat, Int.cast_one] using
    genWatsonSum_bounds (n := 4) (ν := 1) (by decide) (by decide) (by decide)

/-- Concrete non-vacuity witness for Corollary 3 (`altWatsonSum_two_mul_bounds`) at `m = 2`. -/
theorem altWatsonSum_four_bounds_witness :
    2 * ((2 * 2 : ℕ) : ℝ) * Real.log 2 / Real.pi + Real.pi / (12 * ((2 * 2 : ℕ) : ℝ)) -
        7 * Real.pi ^ 3 / (1440 * ((2 * 2 : ℕ) : ℝ) ^ 3) <
      altWatsonSum 4 ∧
    altWatsonSum 4 <
      2 * ((2 * 2 : ℕ) : ℝ) * Real.log 2 / Real.pi + Real.pi / (12 * ((2 * 2 : ℕ) : ℝ)) :=
  altWatsonSum_two_mul_bounds (m := 2) (by decide)

/-- Concrete non-vacuity witness for Corollary 4 (`genWatsonSum_six_mul_neg`) at `k = 1`. -/
theorem genWatsonSum_six_one_neg_witness : genWatsonSum 6 1 < 0 := by
  simpa only [mul_one, Nat.cast_one] using genWatsonSum_six_mul_neg (k := 1) (by decide)

/-- Concrete non-vacuity witness for the Section VI bounds on `errApproxF 1`. -/
theorem errApproxF_one_bounds_witness :
    7 / (480 * Real.pi * (1 : ℝ) ^ 4) - 31 / (4032 * Real.pi * (1 : ℝ) ^ 6) < errApproxF 1 ∧
      0 < errApproxF 1 ∧ errApproxF 1 < 7 / (480 * Real.pi * (1 : ℝ) ^ 4) := by
  refine ⟨?_, errApproxF_pos (by decide), ?_⟩
  · simpa only [Nat.cast_one] using errApproxF_gt_two_term (ν := 1) (by decide)
  · simpa only [Nat.cast_one] using errApproxF_lt (ν := 1) (by decide)

end Papers.arxiv_2407_19223
