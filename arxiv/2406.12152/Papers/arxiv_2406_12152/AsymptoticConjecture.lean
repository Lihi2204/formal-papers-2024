module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonatan Gomez, "On the Stieltjes
   Approximation Error to the Logarithmic Integral", arXiv:2406.12152 (v4),
   https://arxiv.org/abs/2406.12152. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2406_12152.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Papers.arxiv_2406_12152.FactorialBounds
import Papers.arxiv_2406_12152.PartialError
import Papers.arxiv_2406_12152.PrincipalValueTail

/-!
# Auxiliary Quantitative Remainder Bounds and Little-$o$ Asymptotic Corollaries

This module provides auxiliary explicit global remainder bounds and little-$o$ asymptotic
corollaries complementing Theorem `\label{thm:sv_main}` (`section2.tex` / `section6.tex`) of
Jonatan Gomez, *On the Stieltjes Approximation Error to the Logarithmic Integral*
(`arXiv:2406.12152v4`):
$$\left|\varepsilon_k - \frac{1}{3}\sqrt{\frac{2\pi}{k}}\right| \le \frac{250}{k}
  \qquad (k \ge 1), \qquad
  \left|\varepsilon(x) - \frac{1}{3}\sqrt{\frac{2\pi}{\ln x}}\right| \le \frac{504}{\ln x}
  \qquad (x \ge e),$$
together with the unconditional little-$o$ asymptotic formulas
(`stieltjesErrorAsymptoticConjecture`, `stieltjesSeqErrorAsymptoticConjecture`, corresponding to
the little-$o$ statement in `arXiv:2406.12152v2` strengthened to $O(1/\log x)$ in
`arXiv:2406.12152v4`):
$$\varepsilon(x) = \frac{1}{3}\sqrt{\frac{2\pi}{\ln x}} + o\!\left(\frac{1}{\sqrt{\ln x}}\right)
  \quad (x \to \infty), \qquad
  \varepsilon_k = \frac{1}{3}\sqrt{\frac{2\pi}{k}} + o\!\left(\frac{1}{\sqrt{k}}\right)
  \quad (k \to \infty).$$
-/

namespace Papers.arxiv_2406_12152

open Real Filter Topology Asymptotics MeasureTheory Set intervalIntegral

public section

/-! ### 1. Logarithm and exponential Taylor enclosures on $[0, 1/2]$ -/

private lemma log_one_add_sub_bounds {t : ℝ} (ht0 : 0 ≤ t) :
    -t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 ≤ log (1 + t) - t ∧
      log (1 + t) - t ≤ -t ^ 2 / 2 + t ^ 3 / 3 := by
  refine ⟨?_, ?_⟩
  · let f : ℝ → ℝ := fun x ↦ log (1 + x) - x + x ^ 2 / 2 - x ^ 3 / 3 + x ^ 4 / 4
    have hf0 : f 0 = 0 := by dsimp [f]; norm_num
    have hmono : MonotoneOn f (Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · refine ContinuousOn.add (ContinuousOn.sub (ContinuousOn.add (ContinuousOn.sub ?_
          continuousOn_id) (Continuous.continuousOn (by fun_prop)))
          (Continuous.continuousOn (by fun_prop))) (Continuous.continuousOn (by fun_prop))
        exact ContinuousOn.log (Continuous.continuousOn (by fun_prop))
          fun x hx ↦ by
            have hx0 : (0 : ℝ) ≤ x := hx
            linarith
      · intro x hx
        have hx_nn : (0 : ℝ) ≤ x := interior_subset hx
        have hx_pos : 0 < 1 + x := by linarith
        have h1 : HasDerivAt (fun y : ℝ ↦ log (1 + y)) (1 / (1 + x)) x := by
          convert (Real.hasDerivAt_log hx_pos.ne').comp x ((hasDerivAt_id x).const_add 1) using 1
          · ext y; rfl
          · ring
        have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
        have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
          simpa using ((hasDerivAt_pow 2 x).div_const 2)
        have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) (x ^ 2) x := by
          simpa using ((hasDerivAt_pow 3 x).div_const 3)
        have h4 : HasDerivAt (fun y : ℝ ↦ y ^ 4 / 4) (x ^ 3) x := by
          simpa using ((hasDerivAt_pow 4 x).div_const 4)
        exact (((h1.sub hid).add h2).sub h3).add h4 |>.differentiableAt.differentiableWithinAt
      · intro x hx
        have hx_nn : (0 : ℝ) ≤ x := interior_subset hx
        have hx_pos : 0 < 1 + x := by linarith
        have h1 : HasDerivAt (fun y : ℝ ↦ log (1 + y)) (1 / (1 + x)) x := by
          convert (Real.hasDerivAt_log hx_pos.ne').comp x ((hasDerivAt_id x).const_add 1) using 1
          · ext y; rfl
          · ring
        have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
        have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
          simpa using ((hasDerivAt_pow 2 x).div_const 2)
        have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) (x ^ 2) x := by
          simpa using ((hasDerivAt_pow 3 x).div_const 3)
        have h4 : HasDerivAt (fun y : ℝ ↦ y ^ 4 / 4) (x ^ 3) x := by
          simpa using ((hasDerivAt_pow 4 x).div_const 4)
        have hderiv : deriv
            (fun y : ℝ ↦ log (1 + y) - y + y ^ 2 / 2 - y ^ 3 / 3 + y ^ 4 / 4) x =
            1 / (1 + x) - 1 + x - x ^ 2 + x ^ 3 :=
          ((((h1.sub hid).add h2).sub h3).add h4).deriv
        rw [hderiv]
        have heq : 1 / (1 + x) - 1 + x - x ^ 2 + x ^ 3 = x ^ 4 / (1 + x) := by
          field_simp [hx_pos.ne']
          ring
        rw [heq]
        exact div_nonneg (by positivity) hx_pos.le
    have hle := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht0 ht0
    dsimp [f] at hle hf0
    linarith
  · let g : ℝ → ℝ := fun x ↦ log (1 + x) - x + x ^ 2 / 2 - x ^ 3 / 3
    have hg0 : g 0 = 0 := by dsimp [g]; norm_num
    have hanti : AntitoneOn g (Ici (0 : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
      · refine ContinuousOn.sub (ContinuousOn.add (ContinuousOn.sub ?_ continuousOn_id)
          (Continuous.continuousOn (by fun_prop))) (Continuous.continuousOn (by fun_prop))
        exact ContinuousOn.log (Continuous.continuousOn (by fun_prop))
          fun x hx ↦ by
            have hx0 : (0 : ℝ) ≤ x := hx
            linarith
      · intro x hx
        have hx_nn : (0 : ℝ) ≤ x := interior_subset hx
        have hx_pos : 0 < 1 + x := by linarith
        have h1 : HasDerivAt (fun y : ℝ ↦ log (1 + y)) (1 / (1 + x)) x := by
          convert (Real.hasDerivAt_log hx_pos.ne').comp x ((hasDerivAt_id x).const_add 1) using 1
          · ext y; rfl
          · ring
        have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
        have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
          simpa using ((hasDerivAt_pow 2 x).div_const 2)
        have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) (x ^ 2) x := by
          simpa using ((hasDerivAt_pow 3 x).div_const 3)
        exact ((h1.sub hid).add h2).sub h3 |>.differentiableAt.differentiableWithinAt
      · intro x hx
        have hx_nn : (0 : ℝ) ≤ x := interior_subset hx
        have hx_pos : 0 < 1 + x := by linarith
        have h1 : HasDerivAt (fun y : ℝ ↦ log (1 + y)) (1 / (1 + x)) x := by
          convert (Real.hasDerivAt_log hx_pos.ne').comp x ((hasDerivAt_id x).const_add 1) using 1
          · ext y; rfl
          · ring
        have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
        have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
          simpa using ((hasDerivAt_pow 2 x).div_const 2)
        have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) (x ^ 2) x := by
          simpa using ((hasDerivAt_pow 3 x).div_const 3)
        have hderiv : deriv (fun y : ℝ ↦ log (1 + y) - y + y ^ 2 / 2 - y ^ 3 / 3) x =
            1 / (1 + x) - 1 + x - x ^ 2 :=
          (((h1.sub hid).add h2).sub h3).deriv
        rw [hderiv]
        have heq : 1 / (1 + x) - 1 + x - x ^ 2 = -(x ^ 3 / (1 + x)) := by
          field_simp [hx_pos.ne']
          ring
        rw [heq]
        exact neg_nonpos.mpr (div_nonneg (by positivity) hx_pos.le)
    have hle := hanti (le_rfl : (0 : ℝ) ∈ Ici 0) ht0 ht0
    dsimp [g] at hle hg0
    linarith

private lemma log_one_sub_add_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    -t ^ 2 / 2 - t ^ 3 / 3 - (2 / 3 : ℝ) * t ^ 4 ≤ log (1 - t) + t ∧
      log (1 - t) + t ≤ -t ^ 2 / 2 - t ^ 3 / 3 := by
  refine ⟨?_, ?_⟩
  · let f : ℝ → ℝ := fun x ↦ log (1 - x) + x + x ^ 2 / 2 + x ^ 3 / 3 + (2 / 3 : ℝ) * x ^ 4
    have hf0 : f 0 = 0 := by dsimp [f]; norm_num
    have hmono : MonotoneOn f (Icc (0 : ℝ) (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
      · refine ContinuousOn.add (ContinuousOn.add (ContinuousOn.add (ContinuousOn.add ?_
          continuousOn_id) (Continuous.continuousOn (by fun_prop)))
          (Continuous.continuousOn (by fun_prop))) (Continuous.continuousOn (by fun_prop))
        exact ContinuousOn.log (Continuous.continuousOn (by fun_prop))
          fun x hx ↦ by linarith [hx.2]
      · intro x hx
        have hx_mem : x ∈ Ioo (0 : ℝ) (1 / 2) := by rwa [interior_Icc] at hx
        have hx_pos : 0 < 1 - x := by linarith [hx_mem.2]
        have h1 : HasDerivAt (fun y : ℝ ↦ log (1 - y)) (-1 / (1 - x)) x := by
          have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
            simpa using (hasDerivAt_id x).const_sub 1
          convert (Real.hasDerivAt_log hx_pos.ne').comp x hsub using 1
          · ext y; rfl
          · ring
        have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
        have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
          simpa using ((hasDerivAt_pow 2 x).div_const 2)
        have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) (x ^ 2) x := by
          simpa using ((hasDerivAt_pow 3 x).div_const 3)
        have h4 : HasDerivAt (fun y : ℝ ↦ (2 / 3 : ℝ) * y ^ 4) ((8 / 3 : ℝ) * x ^ 3) x := by
          convert ((hasDerivAt_pow 4 x).const_mul (2 / 3 : ℝ)) using 1
          ring
        exact ((((h1.add hid).add h2).add h3).add h4).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx_mem : x ∈ Ioo (0 : ℝ) (1 / 2) := by rwa [interior_Icc] at hx
        have hx_pos : 0 < 1 - x := by linarith [hx_mem.2]
        have h1 : HasDerivAt (fun y : ℝ ↦ log (1 - y)) (-1 / (1 - x)) x := by
          have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
            simpa using (hasDerivAt_id x).const_sub 1
          convert (Real.hasDerivAt_log hx_pos.ne').comp x hsub using 1
          · ext y; rfl
          · ring
        have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
        have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
          simpa using ((hasDerivAt_pow 2 x).div_const 2)
        have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) (x ^ 2) x := by
          simpa using ((hasDerivAt_pow 3 x).div_const 3)
        have h4 : HasDerivAt (fun y : ℝ ↦ (2 / 3 : ℝ) * y ^ 4) ((8 / 3 : ℝ) * x ^ 3) x := by
          convert ((hasDerivAt_pow 4 x).const_mul (2 / 3 : ℝ)) using 1
          ring
        have hderiv : deriv
            (fun y : ℝ ↦ log (1 - y) + y + y ^ 2 / 2 + y ^ 3 / 3 + (2 / 3 : ℝ) * y ^ 4) x =
            -1 / (1 - x) + 1 + x + x ^ 2 + (8 / 3 : ℝ) * x ^ 3 :=
          ((((h1.add hid).add h2).add h3).add h4).deriv
        rw [hderiv]
        have heq : -1 / (1 - x) + 1 + x + x ^ 2 + (8 / 3 : ℝ) * x ^ 3 =
            x ^ 3 * (5 - 8 * x) / (3 * (1 - x)) := by
          field_simp [hx_pos.ne']
          ring
        rw [heq]
        exact div_nonneg (mul_nonneg (pow_nonneg hx_mem.1.le 3) (by linarith [hx_mem.2]))
          (by linarith)
    have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
    dsimp [f] at hle hf0
    linarith
  · let g : ℝ → ℝ := fun x ↦ log (1 - x) + x + x ^ 2 / 2 + x ^ 3 / 3
    have hg0 : g 0 = 0 := by dsimp [g]; norm_num
    have hanti : AntitoneOn g (Icc (0 : ℝ) (1 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
      · refine ContinuousOn.add (ContinuousOn.add (ContinuousOn.add ?_ continuousOn_id)
          (Continuous.continuousOn (by fun_prop))) (Continuous.continuousOn (by fun_prop))
        exact ContinuousOn.log (Continuous.continuousOn (by fun_prop))
          fun x hx ↦ by linarith [hx.2]
      · intro x hx
        have hx_mem : x ∈ Ioo (0 : ℝ) (1 / 2) := by rwa [interior_Icc] at hx
        have hx_pos : 0 < 1 - x := by linarith [hx_mem.2]
        have h1 : HasDerivAt (fun y : ℝ ↦ log (1 - y)) (-1 / (1 - x)) x := by
          have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
            simpa using (hasDerivAt_id x).const_sub 1
          convert (Real.hasDerivAt_log hx_pos.ne').comp x hsub using 1
          · ext y; rfl
          · ring
        have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
        have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
          simpa using ((hasDerivAt_pow 2 x).div_const 2)
        have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) (x ^ 2) x := by
          simpa using ((hasDerivAt_pow 3 x).div_const 3)
        exact (((h1.add hid).add h2).add h3).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx_mem : x ∈ Ioo (0 : ℝ) (1 / 2) := by rwa [interior_Icc] at hx
        have hx_pos : 0 < 1 - x := by linarith [hx_mem.2]
        have h1 : HasDerivAt (fun y : ℝ ↦ log (1 - y)) (-1 / (1 - x)) x := by
          have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
            simpa using (hasDerivAt_id x).const_sub 1
          convert (Real.hasDerivAt_log hx_pos.ne').comp x hsub using 1
          · ext y; rfl
          · ring
        have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
        have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
          simpa using ((hasDerivAt_pow 2 x).div_const 2)
        have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) (x ^ 2) x := by
          simpa using ((hasDerivAt_pow 3 x).div_const 3)
        have hderiv : deriv (fun y : ℝ ↦ log (1 - y) + y + y ^ 2 / 2 + y ^ 3 / 3) x =
            -1 / (1 - x) + 1 + x + x ^ 2 :=
          (((h1.add hid).add h2).add h3).deriv
        rw [hderiv]
        have heq : -1 / (1 - x) + 1 + x + x ^ 2 = -(x ^ 3 / (1 - x)) := by
          field_simp [hx_pos.ne']
          ring
        rw [heq]
        have hx0 : 0 < x := hx_mem.1
        exact neg_nonpos.mpr (div_nonneg (by positivity) hx_pos.le)
    have hle := hanti ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
    dsimp [g] at hle hg0
    linarith

private lemma exp_sub_exp_bounds (x y : ℝ) :
    (x - y) * exp y ≤ exp x - exp y ∧ exp x - exp y ≤ (x - y) * exp x := by
  refine ⟨?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right (add_one_le_exp (x - y)) (exp_pos y).le
    rw [add_mul, one_mul, ← exp_add, sub_add_cancel] at h
    linarith
  · have h := mul_le_mul_of_nonneg_right (add_one_le_exp (y - x)) (exp_pos x).le
    rw [add_mul, one_mul, ← exp_add, sub_add_cancel] at h
    linarith

private lemma inner_integrand_half_bounds {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    (2 / 3 : ℝ) * (k : ℝ) * t ^ 2 * exp (-((k : ℝ) / 2) * t ^ 2) -
        (4 / 9 : ℝ) * (k : ℝ) ^ 2 * t ^ 5 * exp (-((k : ℝ) / 2) * t ^ 2) -
        (1 / 4 : ℝ) * (k : ℝ) * t ^ 3 * exp (-((k : ℝ) / 2) * t ^ 2) ≤
      (((1 + t) * exp (-t)) ^ k - ((1 - t) * exp t) ^ k) / t ∧
    (((1 + t) * exp (-t)) ^ k - ((1 - t) * exp t) ^ k) / t ≤
      (2 / 3 : ℝ) * (k : ℝ) * t ^ 2 * exp (-((k : ℝ) / 2) * t ^ 2) +
        (2 / 3 : ℝ) * (k : ℝ) * t ^ 3 * exp (-((k : ℝ) / 2) * t ^ 2) +
        (4 / 9 : ℝ) * (k : ℝ) ^ 2 * t ^ 5 * exp (-((k : ℝ) / 3) * t ^ 2) +
        (2 / 9 : ℝ) * (k : ℝ) ^ 2 * t ^ 6 * exp (-((k : ℝ) / 3) * t ^ 2) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set a : ℝ := log (1 + t) - t
  set b : ℝ := log (1 - t) + t
  have ha := log_one_add_sub_bounds ht0.le
  have hb := log_one_sub_add_bounds ht0.le ht1
  have h1t : 0 < 1 + t := by linarith
  have h1mt : 0 < 1 - t := by linarith
  have hpow_a : ((1 + t) * exp (-t)) ^ k = exp ((k : ℝ) * a) := by
    have hbase : (1 + t) * exp (-t) = exp a := by
      dsimp [a]
      rw [exp_sub, exp_log h1t, div_eq_mul_inv, ← exp_neg]
    rw [hbase, ← exp_nat_mul]
  have hpow_b : ((1 - t) * exp t) ^ k = exp ((k : ℝ) * b) := by
    have hbase : (1 - t) * exp t = exp b := by
      dsimp [b]
      rw [exp_add, exp_log h1mt]
    rw [hbase, ← exp_nat_mul]
  rw [hpow_a, hpow_b]
  have hexp_diff := exp_sub_exp_bounds ((k : ℝ) * a) ((k : ℝ) * b)
  have hab_lo : (2 / 3 : ℝ) * t ^ 3 - (1 / 4 : ℝ) * t ^ 4 ≤ a - b := by linarith [ha.1, hb.2]
  have hab_hi : a - b ≤ (2 / 3 : ℝ) * t ^ 3 + (2 / 3 : ℝ) * t ^ 4 := by linarith [ha.2, hb.1]
  have hab_nn : 0 ≤ a - b := by nlinarith
  have hka_le : (k : ℝ) * a ≤ -((k : ℝ) / 2) * t ^ 2 + ((k : ℝ) / 3) * t ^ 3 := by
    have := mul_le_mul_of_nonneg_left ha.2 hk_pos.le
    linarith
  have hkb_ge : -((k : ℝ) / 2) * t ^ 2 - (2 / 3 : ℝ) * (k : ℝ) * t ^ 3 ≤ (k : ℝ) * b := by
    have ht4_le : t ^ 4 ≤ (1 / 2 : ℝ) * t ^ 3 := by
      have ht4 : t ^ 4 = t * t ^ 3 := by ring
      rw [ht4]
      nlinarith [pow_nonneg ht0.le 3]
    have hb_coarse : -t ^ 2 / 2 - (2 / 3 : ℝ) * t ^ 3 ≤ b := by linarith [hb.1]
    have := mul_le_mul_of_nonneg_left hb_coarse hk_pos.le
    linarith
  refine ⟨?_, ?_⟩
  · have hexp_kb :
        exp (-((k : ℝ) / 2) * t ^ 2) * (1 - (2 / 3 : ℝ) * (k : ℝ) * t ^ 3) ≤
          exp ((k : ℝ) * b) := by
      calc
        exp (-((k : ℝ) / 2) * t ^ 2) * (1 - (2 / 3 : ℝ) * (k : ℝ) * t ^ 3)
          ≤ exp (-((k : ℝ) / 2) * t ^ 2) * exp (-((2 / 3 : ℝ) * (k : ℝ) * t ^ 3)) := by
              gcongr
              linarith [add_one_le_exp (-((2 / 3 : ℝ) * (k : ℝ) * t ^ 3))]
        _ = exp (-((k : ℝ) / 2) * t ^ 2 - (2 / 3 : ℝ) * (k : ℝ) * t ^ 3) := by
              rw [← exp_add]; ring_nf
        _ ≤ exp ((k : ℝ) * b) := exp_le_exp.mpr hkb_ge
    have hsplit :
        ((2 / 3 : ℝ) * (k : ℝ) * t ^ 3 - (1 / 4 : ℝ) * (k : ℝ) * t ^ 4) *
            exp ((k : ℝ) * b) ≥
          ((2 / 3 : ℝ) * (k : ℝ) * t ^ 3) *
              (exp (-((k : ℝ) / 2) * t ^ 2) * (1 - (2 / 3 : ℝ) * (k : ℝ) * t ^ 3)) -
            ((1 / 4 : ℝ) * (k : ℝ) * t ^ 4) * exp (-((k : ℝ) / 2) * t ^ 2) := by
      have hkb_le_half : (k : ℝ) * b ≤ -((k : ℝ) / 2) * t ^ 2 := by
        have : b ≤ -t ^ 2 / 2 := by linarith [hb.2, show (0 : ℝ) ≤ t ^ 3 / 3 by positivity]
        have := mul_le_mul_of_nonneg_left this hk_pos.le
        linarith
      have hexp_kb_le : exp ((k : ℝ) * b) ≤ exp (-((k : ℝ) / 2) * t ^ 2) :=
        exp_le_exp.mpr hkb_le_half
      have h1 :
          ((2 / 3 : ℝ) * (k : ℝ) * t ^ 3) *
              (exp (-((k : ℝ) / 2) * t ^ 2) * (1 - (2 / 3 : ℝ) * (k : ℝ) * t ^ 3)) ≤
            ((2 / 3 : ℝ) * (k : ℝ) * t ^ 3) * exp ((k : ℝ) * b) := by gcongr
      have h2 :
          ((1 / 4 : ℝ) * (k : ℝ) * t ^ 4) * exp ((k : ℝ) * b) ≤
            ((1 / 4 : ℝ) * (k : ℝ) * t ^ 4) * exp (-((k : ℝ) / 2) * t ^ 2) := by gcongr
      linarith
    have hmul_ab :
        ((2 / 3 : ℝ) * (k : ℝ) * t ^ 3 - (1 / 4 : ℝ) * (k : ℝ) * t ^ 4) *
            exp ((k : ℝ) * b) ≤
          ((k : ℝ) * a - (k : ℝ) * b) * exp ((k : ℝ) * b) := by
      refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      have := mul_le_mul_of_nonneg_left hab_lo hk_pos.le
      linarith
    rw [le_div_iff₀ ht0]
    have hmain :
        ((2 / 3 : ℝ) * (k : ℝ) * t ^ 2 * exp (-((k : ℝ) / 2) * t ^ 2) -
            (4 / 9 : ℝ) * (k : ℝ) ^ 2 * t ^ 5 * exp (-((k : ℝ) / 2) * t ^ 2) -
            (1 / 4 : ℝ) * (k : ℝ) * t ^ 3 * exp (-((k : ℝ) / 2) * t ^ 2)) * t =
          ((2 / 3 : ℝ) * (k : ℝ) * t ^ 3) *
              (exp (-((k : ℝ) / 2) * t ^ 2) * (1 - (2 / 3 : ℝ) * (k : ℝ) * t ^ 3)) -
            ((1 / 4 : ℝ) * (k : ℝ) * t ^ 4) * exp (-((k : ℝ) / 2) * t ^ 2) := by ring
    linarith [hexp_diff.1]
  · set u : ℝ := ((k : ℝ) / 3) * t ^ 3
    have hu_nn : 0 ≤ u := by dsimp [u]; positivity
    have hu_le : u ≤ ((k : ℝ) / 6) * t ^ 2 := by
      dsimp [u]
      have ht3 : t ^ 3 = t * t ^ 2 := by ring
      rw [ht3]
      nlinarith [sq_nonneg t, show (0 : ℝ) ≤ (k : ℝ) / 3 * t ^ 2 by positivity]
    have hexp_u : exp u ≤ 1 + u * exp (((k : ℝ) / 6) * t ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_right (add_one_le_exp (-u)) (exp_pos u).le
      rw [add_mul, one_mul, ← exp_add, neg_add_cancel, exp_zero] at h1
      have h2 : u * exp u ≤ u * exp (((k : ℝ) / 6) * t ^ 2) := by gcongr
      linarith
    have hexp_ka :
        exp ((k : ℝ) * a) ≤
          exp (-((k : ℝ) / 2) * t ^ 2) +
            ((k : ℝ) / 3) * t ^ 3 * exp (-((k : ℝ) / 3) * t ^ 2) := by
      calc
        exp ((k : ℝ) * a)
          ≤ exp (-((k : ℝ) / 2) * t ^ 2 + u) := exp_le_exp.mpr hka_le
        _ = exp (-((k : ℝ) / 2) * t ^ 2) * exp u := exp_add _ _
        _ ≤ exp (-((k : ℝ) / 2) * t ^ 2) * (1 + u * exp (((k : ℝ) / 6) * t ^ 2)) := by gcongr
        _ = exp (-((k : ℝ) / 2) * t ^ 2) +
              u * (exp (-((k : ℝ) / 2) * t ^ 2) * exp (((k : ℝ) / 6) * t ^ 2)) := by ring
        _ = exp (-((k : ℝ) / 2) * t ^ 2) +
              ((k : ℝ) / 3) * t ^ 3 * exp (-((k : ℝ) / 3) * t ^ 2) := by
            rw [← exp_add]
            dsimp [u]
            ring_nf
    have hkab_le : (k : ℝ) * a - (k : ℝ) * b ≤
        (2 / 3 : ℝ) * (k : ℝ) * t ^ 3 + (2 / 3 : ℝ) * (k : ℝ) * t ^ 4 := by
      have := mul_le_mul_of_nonneg_left hab_hi hk_pos.le
      linarith
    have hkab_nn : 0 ≤ (k : ℝ) * a - (k : ℝ) * b := by
      have := mul_nonneg hk_pos.le hab_nn
      linarith
    rw [div_le_iff₀ ht0]
    have hprod_le :
        ((k : ℝ) * a - (k : ℝ) * b) * exp ((k : ℝ) * a) ≤
          ((2 / 3 : ℝ) * (k : ℝ) * t ^ 3 + (2 / 3 : ℝ) * (k : ℝ) * t ^ 4) *
            (exp (-((k : ℝ) / 2) * t ^ 2) +
              ((k : ℝ) / 3) * t ^ 3 * exp (-((k : ℝ) / 3) * t ^ 2)) :=
      mul_le_mul hkab_le hexp_ka (exp_pos _).le (by positivity)
    have hmain :
        ((2 / 3 : ℝ) * (k : ℝ) * t ^ 3 + (2 / 3 : ℝ) * (k : ℝ) * t ^ 4) *
            (exp (-((k : ℝ) / 2) * t ^ 2) +
              ((k : ℝ) / 3) * t ^ 3 * exp (-((k : ℝ) / 3) * t ^ 2)) ≤
          ((2 / 3 : ℝ) * (k : ℝ) * t ^ 2 * exp (-((k : ℝ) / 2) * t ^ 2) +
              (2 / 3 : ℝ) * (k : ℝ) * t ^ 3 * exp (-((k : ℝ) / 2) * t ^ 2) +
              (4 / 9 : ℝ) * (k : ℝ) ^ 2 * t ^ 5 * exp (-((k : ℝ) / 3) * t ^ 2) +
              (2 / 9 : ℝ) * (k : ℝ) ^ 2 * t ^ 6 * exp (-((k : ℝ) / 3) * t ^ 2)) * t := by
      have hexpand :
          ((2 / 3 : ℝ) * (k : ℝ) * t ^ 3 + (2 / 3 : ℝ) * (k : ℝ) * t ^ 4) *
              (exp (-((k : ℝ) / 2) * t ^ 2) +
                ((k : ℝ) / 3) * t ^ 3 * exp (-((k : ℝ) / 3) * t ^ 2)) =
            ((2 / 3 : ℝ) * (k : ℝ) * t ^ 2 * exp (-((k : ℝ) / 2) * t ^ 2) +
                (2 / 3 : ℝ) * (k : ℝ) * t ^ 3 * exp (-((k : ℝ) / 2) * t ^ 2) +
                (2 / 9 : ℝ) * (k : ℝ) ^ 2 * t ^ 5 * exp (-((k : ℝ) / 3) * t ^ 2) +
                (2 / 9 : ℝ) * (k : ℝ) ^ 2 * t ^ 6 * exp (-((k : ℝ) / 3) * t ^ 2)) * t := by ring
      rw [hexpand]
      have hexp_nn2 : 0 ≤ exp (-((k : ℝ) / 3) * t ^ 2) := (exp_pos _).le
      have hterm2_nn :
          0 ≤ (2 / 9 : ℝ) * (k : ℝ) ^ 2 * t ^ 5 * exp (-((k : ℝ) / 3) * t ^ 2) * t := by
        positivity
      have hterm2 :
          (2 / 9 : ℝ) * (k : ℝ) ^ 2 * t ^ 5 * exp (-((k : ℝ) / 3) * t ^ 2) * t ≤
            (4 / 9 : ℝ) * (k : ℝ) ^ 2 * t ^ 5 * exp (-((k : ℝ) / 3) * t ^ 2) * t := by
        linarith
      linarith
    linarith [hexp_diff.2]

/-! ### 2. Explicit Gaussian and tail integral bounds -/

private lemma integral_main_gaussian {k : ℕ} (hk : 1 ≤ k) :
    (∫ t in Ioi (0 : ℝ),
        ((2 / 3 : ℝ) * (k : ℝ)) * (t ^ (2 : ℝ) * exp (-((k : ℝ) / 2) * t ^ (2 : ℝ)))) =
      √(2 * π / (k : ℝ)) / 3 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [MeasureTheory.integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow zero_lt_two
    (by norm_num : (-1 : ℝ) < 2) (by positivity : 0 < (k : ℝ) / 2)]
  have hgam : Gamma (((2 : ℝ) + 1) / 2) = (1 / 2 : ℝ) * √π := by
    rw [show ((2 : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  rw [hgam]
  have hrpow : ((k : ℝ) / 2) ^ (-((2 : ℝ) + 1) / 2) =
      2 * √2 / ((k : ℝ) * √(k : ℝ)) := by
    have hk2_pos : 0 < (k : ℝ) / 2 := by positivity
    rw [show (-((2 : ℝ) + 1) / 2 : ℝ) = -(1 + 1 / 2) by norm_num,
      rpow_neg hk2_pos.le, rpow_add hk2_pos, rpow_one, ← sqrt_eq_rpow,
      sqrt_div hk_pos.le 2]
    have hsk : √(k : ℝ) ≠ 0 := (sqrt_pos.mpr hk_pos).ne'
    have hs2 : √2 ≠ 0 := (sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hk_pos.ne', hsk, hs2]
  rw [hrpow]
  have hsqrt_prod : √(2 * π / (k : ℝ)) = √2 * √π / √(k : ℝ) := by
    rw [sqrt_div (by positivity) (k : ℝ), sqrt_mul zero_le_two π]
  rw [hsqrt_prod]
  have hsk : √(k : ℝ) ≠ 0 := (sqrt_pos.mpr hk_pos).ne'
  field_simp [hk_pos.ne', hsk]

private lemma integral_odd_gaussian_le {c : ℝ} (hc : 0 < c) (m : ℕ) :
    (∫ t in Ioi (0 : ℝ), t ^ (((2 * m + 1 : ℕ) : ℝ)) * exp (-c * t ^ (2 : ℝ))) =
      ((Nat.factorial m : ℝ) / 2) / c ^ (m + 1) := by
  have hp : (-1 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by
    have h0 : (0 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  rw [integral_rpow_mul_exp_neg_mul_rpow zero_lt_two hp hc]
  have harg : (((2 * m + 1 : ℕ) : ℝ) + 1) / 2 = ((m : ℝ) + 1) := by
    push_cast
    ring
  have hneg_arg : -(((2 * m + 1 : ℕ) : ℝ) + 1) / 2 = -((m + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [harg, hneg_arg, Real.Gamma_nat_eq_factorial, rpow_neg hc.le, rpow_natCast]
  ring

private lemma exp_neg_mul_le_inv {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) :
    exp (-α * (k : ℝ)) ≤ 1 / (α * (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 := add_one_le_exp (α * (k : ℝ))
  have hprod : exp (-α * (k : ℝ)) * exp (α * (k : ℝ)) = 1 := by
    rw [← exp_add, show -α * (k : ℝ) + α * (k : ℝ) = 0 by ring, exp_zero]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [exp_pos (-α * (k : ℝ))]

private lemma gaussian_tail_half_le {k : ℕ} (hk : 1 ≤ k) :
    (∫ t in Ioi (1 / 2 : ℝ),
        ((2 / 3 : ℝ) * (k : ℝ)) * (t ^ (2 : ℝ) * exp (-((k : ℝ) / 2) * t ^ (2 : ℝ)))) ≤
      32 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hint_full : IntegrableOn
      (fun t : ℝ ↦ ((2 / 3 : ℝ) * (k : ℝ)) * (t ^ (2 : ℝ) * exp (-((k : ℝ) / 2) * t ^ (2 : ℝ))))
      (Ioi (0 : ℝ)) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) zero_lt_two (by positivity)).const_mul _
  have hint_tail : IntegrableOn
      (fun t : ℝ ↦ ((2 / 3 : ℝ) * (k : ℝ)) * (t ^ (2 : ℝ) * exp (-((k : ℝ) / 2) * t ^ (2 : ℝ))))
      (Ioi (1 / 2 : ℝ)) :=
    hint_full.mono_set (Ioi_subset_Ioi (by norm_num))
  have hint_dom : IntegrableOn
      (fun t : ℝ ↦ ((4 / 3 : ℝ) * (k : ℝ) * exp (-((k : ℝ) / 16))) *
        (t ^ (((2 * 1 + 1 : ℕ) : ℝ)) * exp (-((k : ℝ) / 4) * t ^ (2 : ℝ))))
      (Ioi (0 : ℝ)) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) zero_lt_two (by positivity)).const_mul _
  have hmono :
      (∫ t in Ioi (1 / 2 : ℝ),
          ((2 / 3 : ℝ) * (k : ℝ)) * (t ^ (2 : ℝ) * exp (-((k : ℝ) / 2) * t ^ (2 : ℝ)))) ≤
        ∫ t in Ioi (0 : ℝ),
          ((4 / 3 : ℝ) * (k : ℝ) * exp (-((k : ℝ) / 16))) *
            (t ^ (((2 * 1 + 1 : ℕ) : ℝ)) * exp (-((k : ℝ) / 4) * t ^ (2 : ℝ))) := by
    calc
      (∫ t in Ioi (1 / 2 : ℝ),
          ((2 / 3 : ℝ) * (k : ℝ)) * (t ^ (2 : ℝ) * exp (-((k : ℝ) / 2) * t ^ (2 : ℝ))))
        ≤ ∫ t in Ioi (1 / 2 : ℝ),
            ((4 / 3 : ℝ) * (k : ℝ) * exp (-((k : ℝ) / 16))) *
              (t ^ (((2 * 1 + 1 : ℕ) : ℝ)) * exp (-((k : ℝ) / 4) * t ^ (2 : ℝ))) := by
          refine setIntegral_mono_on hint_tail (hint_dom.mono_set (Ioi_subset_Ioi (by norm_num)))
            measurableSet_Ioi ?_
          intro t (ht : (1 / 2 : ℝ) < t)
          have ht_pos : 0 < t := by linarith
          have ht2 : t ^ (2 : ℝ) = t ^ 2 := rpow_two t
          have ht3 : t ^ (((2 * 1 + 1 : ℕ) : ℝ)) = t ^ 3 := by norm_num
          rw [ht2, ht3]
          have hexp_le :
              exp (-((k : ℝ) / 2) * t ^ 2) ≤
                exp (-((k : ℝ) / 16)) * exp (-((k : ℝ) / 4) * t ^ 2) := by
            rw [← exp_add]
            apply exp_le_exp.mpr
            nlinarith [sq_nonneg (t - 1 / 2)]
          calc
            ((2 / 3 : ℝ) * (k : ℝ)) * (t ^ 2 * exp (-((k : ℝ) / 2) * t ^ 2))
              ≤ ((2 / 3 : ℝ) * (k : ℝ)) *
                  (t ^ 2 * (exp (-((k : ℝ) / 16)) * exp (-((k : ℝ) / 4) * t ^ 2))) := by gcongr
            _ = ((2 / 3 : ℝ) * t ^ 2) *
                  ((k : ℝ) * (exp (-((k : ℝ) / 16)) * exp (-((k : ℝ) / 4) * t ^ 2))) := by ring
            _ ≤ ((4 / 3 : ℝ) * t ^ 3) *
                  ((k : ℝ) * (exp (-((k : ℝ) / 16)) * exp (-((k : ℝ) / 4) * t ^ 2))) := by
                have h23 : (2 / 3 : ℝ) * t ^ 2 ≤ (4 / 3 : ℝ) * t ^ 3 := by nlinarith [sq_nonneg t]
                exact mul_le_mul_of_nonneg_right h23 (by positivity)
            _ = ((4 / 3 : ℝ) * (k : ℝ) * exp (-((k : ℝ) / 16))) *
                  (t ^ 3 * exp (-((k : ℝ) / 4) * t ^ 2)) := by ring
      _ ≤ ∫ t in Ioi (0 : ℝ),
            ((4 / 3 : ℝ) * (k : ℝ) * exp (-((k : ℝ) / 16))) *
              (t ^ (((2 * 1 + 1 : ℕ) : ℝ)) * exp (-((k : ℝ) / 4) * t ^ (2 : ℝ))) :=
          setIntegral_mono_set hint_dom
            (ae_restrict_of_forall_mem measurableSet_Ioi fun t (_ : (0 : ℝ) < t) ↦ by positivity)
            (Eventually.of_forall (Ioi_subset_Ioi (by norm_num)))
  conv_rhs at hmono =>
    rw [MeasureTheory.integral_const_mul, integral_odd_gaussian_le (by positivity) 1]
  have hfac1 : ((Nat.factorial 1 : ℝ) / 2) = 1 / 2 := by norm_num
  rw [hfac1] at hmono
  have heval :
      ((4 / 3 : ℝ) * (k : ℝ) * exp (-((k : ℝ) / 16))) * ((1 / 2 : ℝ) / ((k : ℝ) / 4) ^ 2) ≤
        32 / (k : ℝ) := by
    have heq :
        ((4 / 3 : ℝ) * (k : ℝ) * exp (-((k : ℝ) / 16))) * ((1 / 2 : ℝ) / ((k : ℝ) / 4) ^ 2) =
          (32 / 3 : ℝ) * exp (-((k : ℝ) / 16)) / (k : ℝ) := by
      field_simp [hk_pos.ne']
      ring
    rw [heq]
    have h1 : exp (-((k : ℝ) / 16)) ≤ 3 :=
      (exp_le_one_iff.mpr (by nlinarith)).trans (by norm_num)
    exact div_le_div_of_nonneg_right (by linarith) hk_pos.le
  linarith

private lemma outer_half_integral_le {k : ℕ} (hk : 1 ≤ k) :
    (∫ t in (1 / 2 : ℝ)..1, (((1 + t) * exp (-t)) ^ k - ((1 - t) * exp t) ^ k) / t) ≤
      48 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (((1 + t) * exp (-t)) ^ k - ((1 - t) * exp t) ^ k) / t) volume (1 / 2) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num)]
    refine (Continuous.continuousOn (by fun_prop)).div continuousOn_id ?_
    intro t ht
    linarith [ht.1]
  have hconst : (∫ _ in (1 / 2 : ℝ)..1, 4 * exp (-((k : ℝ) / 24))) =
      2 * exp (-((k : ℝ) / 24)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hmono :
      (∫ t in (1 / 2 : ℝ)..1, (((1 + t) * exp (-t)) ^ k - ((1 - t) * exp t) ^ k) / t) ≤
        ∫ _ in (1 / 2 : ℝ)..1, 4 * exp (-((k : ℝ) / 24)) := by
    refine intervalIntegral.integral_mono_on (by norm_num) hint (intervalIntegrable_const) ?_
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have ha := (log_one_add_sub_bounds ht_pos.le).2
    have h1t : 0 < 1 + t := by linarith
    have h1mt_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have ha_le : log (1 + t) - t ≤ -(1 / 24 : ℝ) := by nlinarith [ht.1, ht.2]
    have hpow1 : ((1 + t) * exp (-t)) ^ k ≤ exp (-((k : ℝ) / 24)) := by
      have hbase : (1 + t) * exp (-t) = exp (log (1 + t) - t) := by
        rw [exp_sub, exp_log h1t, div_eq_mul_inv, ← exp_neg]
      rw [hbase, ← exp_nat_mul]
      exact exp_le_exp.mpr (by nlinarith)
    have hpow2_nn : 0 ≤ ((1 - t) * exp t) ^ k := by positivity
    rw [div_le_iff₀ ht_pos]
    have h4t : 2 * exp (-((k : ℝ) / 24)) ≤ 4 * exp (-((k : ℝ) / 24)) * t := by
      nlinarith [ht.1, exp_pos (-((k : ℝ) / 24))]
    linarith [exp_pos (-((k : ℝ) / 24))]
  rw [hconst] at hmono
  have hexp24 : exp (-((k : ℝ) / 24)) ≤ 24 / (k : ℝ) := by
    have h := exp_neg_mul_le_inv (by norm_num : (0 : ℝ) < 1 / 24) hk
    convert h using 1
    · ring_nf
    · field_simp [hk_pos.ne']
  have h48 : (48 : ℝ) / (k : ℝ) = 2 * (24 / (k : ℝ)) := by ring
  linarith

private lemma tail_Ioi_two_le {k : ℕ} (hk : 1 ≤ k) :
    (∫ u in Ioi (2 : ℝ), (u * exp (1 - u)) ^ k / (u - 1)) ≤ 6 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have he1 : (64 / 27 : ℝ) ≤ exp 1 := by
    have h13 := add_one_le_exp (1 / 3 : ℝ)
    calc
      (64 / 27 : ℝ) = (4 / 3 : ℝ) ^ 3 := by norm_num
      _ ≤ exp (1 / 3) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      _ = exp (3 * (1 / 3)) := (exp_nat_mul (1 / 3) 3).symm
      _ = exp 1 := by norm_num
  have hbase_le : ∀ u : ℝ, 2 < u → u * exp (1 - u) ≤ 27 / 32 := by
    intro u hu
    have hexp_ge : (1 + (u - 2)) * (64 / 27 : ℝ) ≤ exp (u - 1) := by
      calc
        (1 + (u - 2)) * (64 / 27 : ℝ)
          ≤ exp (u - 2) * exp 1 :=
              mul_le_mul (by linarith [add_one_le_exp (u - 2)]) he1 (by norm_num) (exp_pos _).le
        _ = exp (u - 1) := by rw [← exp_add]; ring_nf
    rw [exp_sub] at hexp_ge
    have hexp_ge' : (1 + (u - 2)) * (64 / 27 : ℝ) * exp 1 ≤ exp u :=
      (le_div_iff₀ (exp_pos 1)).mp hexp_ge
    rw [exp_sub, mul_div_assoc', div_le_iff₀ (exp_pos u)]
    nlinarith
  have hdom : IntegrableOn
      (fun u : ℝ ↦ (27 / 32 : ℝ) ^ (k - 1) * (2 * exp (1 - u))) (Ioi (2 : ℝ)) := by
    have heq : (fun u : ℝ ↦ (27 / 32 : ℝ) ^ (k - 1) * (2 * exp (1 - u))) =
        fun u : ℝ ↦ ((27 / 32 : ℝ) ^ (k - 1) * (2 * exp 1)) * exp (-1 * u) := by
      ext u
      rw [exp_sub, div_eq_mul_inv (exp 1), ← exp_neg]
      ring_nf
    rw [heq]
    exact (integrableOn_exp_mul_Ioi (by norm_num : -(1 : ℝ) < 0) 2).const_mul _
  have hpt : ∀ u : ℝ, 2 < u →
      (u * exp (1 - u)) ^ k / (u - 1) ≤ (27 / 32 : ℝ) ^ (k - 1) * (2 * exp (1 - u)) := by
    intro u hu
    have hsplit : (u * exp (1 - u)) ^ k = (u * exp (1 - u)) ^ (k - 1) * (u * exp (1 - u)) := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [hsplit]
    have hpow_le : (u * exp (1 - u)) ^ (k - 1) ≤ (27 / 32 : ℝ) ^ (k - 1) :=
      pow_le_pow_left₀ (by positivity) (hbase_le u hu) _
    have hrat_nn : 0 ≤ u * exp (1 - u) / (u - 1) := div_nonneg (by positivity) (by linarith)
    have hrat_le : u * exp (1 - u) / (u - 1) ≤ 2 * exp (1 - u) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [exp_pos (1 - u)]
    calc
      (u * exp (1 - u)) ^ (k - 1) * (u * exp (1 - u)) / (u - 1)
        = (u * exp (1 - u)) ^ (k - 1) * (u * exp (1 - u) / (u - 1)) := by ring
      _ ≤ (27 / 32 : ℝ) ^ (k - 1) * (2 * exp (1 - u)) := by gcongr
  have hint_tail : IntegrableOn (fun u : ℝ ↦ (u * exp (1 - u)) ^ k / (u - 1)) (Ioi (2 : ℝ)) := by
    refine hdom.mono' ?_ ?_
    · refine ((Continuous.continuousOn (by fun_prop)).div
        (Continuous.continuousOn (by fun_prop)) ?_).aestronglyMeasurable measurableSet_Ioi
      intro u (hu : 2 < u)
      linarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 2 < u)
      rw [Real.norm_of_nonneg (div_nonneg (by positivity) (by linarith))]
      exact hpt u hu
  have hmono :
      (∫ u in Ioi (2 : ℝ), (u * exp (1 - u)) ^ k / (u - 1)) ≤
        ∫ u in Ioi (2 : ℝ), (27 / 32 : ℝ) ^ (k - 1) * (2 * exp (1 - u)) :=
    setIntegral_mono_on hint_tail hdom measurableSet_Ioi hpt
  have heval :
      (∫ u in Ioi (2 : ℝ), (27 / 32 : ℝ) ^ (k - 1) * (2 * exp (1 - u))) ≤ (27 / 32 : ℝ) ^ k := by
    have heq : (fun u : ℝ ↦ (27 / 32 : ℝ) ^ (k - 1) * (2 * exp (1 - u))) =
        fun u : ℝ ↦ ((27 / 32 : ℝ) ^ (k - 1) * (2 * exp 1)) * exp (-1 * u) := by
      ext u
      rw [exp_sub, div_eq_mul_inv (exp 1), ← exp_neg]
      ring_nf
    rw [heq, MeasureTheory.integral_const_mul,
      integral_exp_mul_Ioi (by norm_num : -(1 : ℝ) < 0) 2]
    have h1 : exp 1 * exp (-1 * 2) = exp (-1) := by
      rw [← exp_add]; ring_nf
    have h2 : exp (-1) ≤ 27 / 64 := by
      have hprod : exp (-1) * exp 1 = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
      nlinarith [exp_pos (-1 : ℝ)]
    have hpow_succ : (27 / 32 : ℝ) ^ k = (27 / 32 : ℝ) ^ (k - 1) * (27 / 32) := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [hpow_succ]
    calc
      ((27 / 32 : ℝ) ^ (k - 1) * (2 * exp 1)) * (-exp (-1 * 2) / -1)
        = (27 / 32 : ℝ) ^ (k - 1) * (2 * (exp 1 * exp (-1 * 2))) := by ring
      _ ≤ (27 / 32 : ℝ) ^ (k - 1) * (27 / 32) := by
          gcongr
          rw [h1]
          linarith
  have hgeom_le : (27 / 32 : ℝ) ^ k ≤ 6 / (k : ℝ) := by
    have hpow : 1 + (k : ℝ) * (5 / 27 : ℝ) ≤ (32 / 27 : ℝ) ^ k := by
      have h := one_add_mul_le_pow (by norm_num : (5 / 27 : ℝ) ≥ -2) k
      linarith
    have hprod : (27 / 32 : ℝ) ^ k * (32 / 27 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    rw [le_div_iff₀ hk_pos]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 27 / 32) k]
  linarith

/-! ### 3. Auxiliary global quantitative remainder bounds -/

private lemma inner_integrand_nonneg {k : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    0 ≤ (((1 + t) * exp (-t)) ^ k - ((1 - t) * exp t) ^ k) / t := by
  refine div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀
    (mul_nonneg (sub_nonneg.mpr ht1) (exp_nonneg _)) ?_ k)) ht0.le
  by_cases ht_lt : t < 1
  · let g : ℝ → ℝ := fun x ↦ log (1 - x) + x + x ^ 2 / 2
    have hg0 : g 0 = 0 := by dsimp [g]; norm_num
    have hanti : AntitoneOn g (Ico (0 : ℝ) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1) ?_ ?_ ?_
      · refine ContinuousOn.add (ContinuousOn.add ?_ continuousOn_id)
          (Continuous.continuousOn (by fun_prop))
        exact ContinuousOn.log (Continuous.continuousOn (by fun_prop))
          fun x hx ↦ by linarith [hx.2]
      · intro x hx
        have hx_mem : x ∈ Ioo (0 : ℝ) 1 := by rwa [interior_Ico] at hx
        have hx_pos : 0 < 1 - x := by linarith [hx_mem.2]
        have h1 : HasDerivAt (fun y : ℝ ↦ log (1 - y)) (-1 / (1 - x)) x := by
          have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
            simpa using (hasDerivAt_id x).const_sub 1
          convert (Real.hasDerivAt_log hx_pos.ne').comp x hsub using 1
          · ext y; rfl
          · ring
        have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
        have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
          simpa using ((hasDerivAt_pow 2 x).div_const 2)
        exact ((h1.add hid).add h2).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx_mem : x ∈ Ioo (0 : ℝ) 1 := by rwa [interior_Ico] at hx
        have hx_pos : 0 < 1 - x := by linarith [hx_mem.2]
        have h1 : HasDerivAt (fun y : ℝ ↦ log (1 - y)) (-1 / (1 - x)) x := by
          have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
            simpa using (hasDerivAt_id x).const_sub 1
          convert (Real.hasDerivAt_log hx_pos.ne').comp x hsub using 1
          · ext y; rfl
          · ring
        have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
        have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
          simpa using ((hasDerivAt_pow 2 x).div_const 2)
        have hderiv : deriv (fun y : ℝ ↦ log (1 - y) + y + y ^ 2 / 2) x =
            -1 / (1 - x) + 1 + x :=
          ((h1.add hid).add h2).deriv
        rw [hderiv]
        have heq : -1 / (1 - x) + 1 + x = -(x ^ 2 / (1 - x)) := by
          field_simp [hx_pos.ne']
          ring
        rw [heq]
        exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) hx_pos.le)
    have hle := hanti ⟨le_rfl, zero_lt_one⟩ ⟨ht0.le, ht_lt⟩ ht0.le
    dsimp [g] at hle hg0
    have hlog1 : log (1 - t) + t ≤ -t ^ 2 / 2 := by linarith
    have h1mt : 0 < 1 - t := sub_pos.mpr ht_lt
    have h1 : (1 - t) * exp t ≤ exp (-t ^ 2 / 2) := by
      calc
        (1 - t) * exp t = exp (log (1 - t) + t) := by rw [exp_add, exp_log h1mt]
        _ ≤ exp (-t ^ 2 / 2) := exp_le_exp.mpr hlog1
    have h2 : exp (-t ^ 2 / 2) ≤ (1 + t) * exp (-t) := by
      have ha := (log_one_add_sub_bounds ht0.le).1
      have h34 : 0 ≤ t ^ 3 / 3 - t ^ 4 / 4 := by
        have : t ^ 3 / 3 - t ^ 4 / 4 = t ^ 3 * (4 - 3 * t) / 12 := by ring
        rw [this]
        exact div_nonneg (mul_nonneg (pow_nonneg ht0.le 3) (by linarith)) (by norm_num)
      have hlog : -t ^ 2 / 2 ≤ log (1 + t) - t := by linarith
      have h1t : 0 < 1 + t := by linarith
      calc
        exp (-t ^ 2 / 2) ≤ exp (log (1 + t) - t) := exp_le_exp.mpr hlog
        _ = (1 + t) * exp (-t) := by
              rw [exp_sub, exp_log h1t, div_eq_mul_inv, ← exp_neg]
    exact h1.trans h2
  · have ht_eq : t = 1 := le_antisymm ht1 (not_lt.mp ht_lt)
    rw [ht_eq, sub_self, zero_mul]
    positivity

private lemma intervalIntegrable_pv_inner {k : ℕ} (hk : 1 ≤ k) :
    IntervalIntegrable
      (fun t : ℝ ↦ (((1 + t) * exp (-t)) ^ k - ((1 - t) * exp t) ^ k) / t) volume 0 1 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := 4 + 2 * (k : ℝ) ^ 2)).mono' ?_ ?_
  · refine ((Continuous.continuousOn (by fun_prop)).div continuousOn_id ?_).aestronglyMeasurable
      measurableSet_Ioc
    intro t ht
    exact ht.1.ne'
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (inner_integrand_nonneg ht.1 ht.2)]
    by_cases ht_half : t ≤ 1 / 2
    · have hb := (inner_integrand_half_bounds hk ht.1 ht_half).2
      have he1 : exp (-((k : ℝ) / 2) * t ^ 2) ≤ 1 :=
        exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      have he2 : exp (-((k : ℝ) / 3) * t ^ 2) ≤ 1 :=
        exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht.1.le ht.2
      have ht3 : t ^ 3 ≤ 1 := pow_le_one₀ ht.1.le ht.2
      have ht5 : t ^ 5 ≤ 1 := pow_le_one₀ ht.1.le ht.2
      have ht6 : t ^ 6 ≤ 1 := pow_le_one₀ ht.1.le ht.2
      have h1 : (2 / 3 : ℝ) * (k : ℝ) * t ^ 2 * exp (-((k : ℝ) / 2) * t ^ 2) ≤
          (2 / 3 : ℝ) * (k : ℝ) ^ 2 := by
        calc
          (2 / 3 : ℝ) * (k : ℝ) * t ^ 2 * exp (-((k : ℝ) / 2) * t ^ 2)
            ≤ (2 / 3 : ℝ) * (k : ℝ) * 1 * 1 := by gcongr
          _ = (2 / 3 : ℝ) * (k : ℝ) * 1 := by ring
          _ ≤ (2 / 3 : ℝ) * (k : ℝ) * (k : ℝ) := by gcongr
          _ = (2 / 3 : ℝ) * (k : ℝ) ^ 2 := by ring
      have h2 : (2 / 3 : ℝ) * (k : ℝ) * t ^ 3 * exp (-((k : ℝ) / 2) * t ^ 2) ≤
          (2 / 3 : ℝ) * (k : ℝ) ^ 2 := by
        calc
          (2 / 3 : ℝ) * (k : ℝ) * t ^ 3 * exp (-((k : ℝ) / 2) * t ^ 2)
            ≤ (2 / 3 : ℝ) * (k : ℝ) * 1 * 1 := by gcongr
          _ = (2 / 3 : ℝ) * (k : ℝ) * 1 := by ring
          _ ≤ (2 / 3 : ℝ) * (k : ℝ) * (k : ℝ) := by gcongr
          _ = (2 / 3 : ℝ) * (k : ℝ) ^ 2 := by ring
      have h3 : (4 / 9 : ℝ) * (k : ℝ) ^ 2 * t ^ 5 * exp (-((k : ℝ) / 3) * t ^ 2) ≤
          (4 / 9 : ℝ) * (k : ℝ) ^ 2 := by
        calc
          (4 / 9 : ℝ) * (k : ℝ) ^ 2 * t ^ 5 * exp (-((k : ℝ) / 3) * t ^ 2)
            ≤ (4 / 9 : ℝ) * (k : ℝ) ^ 2 * 1 * 1 := by gcongr
          _ = (4 / 9 : ℝ) * (k : ℝ) ^ 2 := by ring
      have h4 : (2 / 9 : ℝ) * (k : ℝ) ^ 2 * t ^ 6 * exp (-((k : ℝ) / 3) * t ^ 2) ≤
          (2 / 9 : ℝ) * (k : ℝ) ^ 2 := by
        calc
          (2 / 9 : ℝ) * (k : ℝ) ^ 2 * t ^ 6 * exp (-((k : ℝ) / 3) * t ^ 2)
            ≤ (2 / 9 : ℝ) * (k : ℝ) ^ 2 * 1 * 1 := by gcongr
          _ = (2 / 9 : ℝ) * (k : ℝ) ^ 2 := by ring
      linarith
    · have ht_gt : 1 / 2 < t := not_le.mp ht_half
      have hbase1 : (1 + t) * exp (-t) ≤ 1 := by
        have h : 1 + t ≤ exp t := by linarith [add_one_le_exp t]
        calc
          (1 + t) * exp (-t) ≤ exp t * exp (-t) := mul_le_mul_of_nonneg_right h (exp_nonneg _)
          _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      have hpow1 : ((1 + t) * exp (-t)) ^ k ≤ 1 :=
        pow_le_one₀ (mul_nonneg (by linarith) (exp_nonneg _)) hbase1
      have hpow2 : 0 ≤ ((1 - t) * exp t) ^ k :=
        pow_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (exp_nonneg _)) k
      have hdiv : (((1 + t) * exp (-t)) ^ k - ((1 - t) * exp t) ^ k) / t ≤ 2 := by
        rw [div_le_iff₀ ht.1]
        linarith
      linarith [show (0 : ℝ) ≤ (k : ℝ) ^ 2 by positivity]

/-- Global quantitative remainder bound for the discrete Stieltjes approximation error:
for every $k \ge 1$,
$$\left|\varepsilon_k - \frac{1}{3}\sqrt{\frac{2\pi}{k}}\right| \le \frac{250}{k}.$$ -/
theorem stieltjesSeqError_asymptotic_error_bound {k : ℕ} (hk : 1 ≤ k) :
    |stieltjesSeqError k - √(2 * π / (k : ℝ)) / 3| ≤ 250 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [stieltjesSeqError_eq_integral hk]
  let f : ℝ → ℝ := fun t ↦ (((1 + t) * exp (-t)) ^ k - ((1 - t) * exp t) ^ k) / t
  have hint_f : IntervalIntegrable f volume 0 1 := intervalIntegrable_pv_inner hk
  have hsplit : (∫ t in (0 : ℝ)..1, f t) =
      (∫ t in (0 : ℝ)..(1 / 2), f t) + (∫ t in (1 / 2 : ℝ)..1, f t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_f.mono_set (by
        rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_right (by norm_num)))
      (hint_f.mono_set (by
        rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_left (by norm_num)))).symm
  have hhalf_eq : (∫ t in (0 : ℝ)..(1 / 2), f t) = ∫ t in Ioc (0 : ℝ) (1 / 2), f t :=
    intervalIntegral.integral_of_le (by norm_num)
  let g0 : ℝ → ℝ := fun t ↦
    ((2 / 3 : ℝ) * (k : ℝ)) * (t ^ (2 : ℝ) * exp (-((k : ℝ) / 2) * t ^ (2 : ℝ)))
  let e1 : ℝ → ℝ := fun t ↦
    ((4 / 9 : ℝ) * (k : ℝ) ^ 2) *
      (t ^ (((2 * 2 + 1 : ℕ) : ℝ)) * exp (-((k : ℝ) / 2) * t ^ (2 : ℝ)))
  let e2 : ℝ → ℝ := fun t ↦
    ((1 / 4 : ℝ) * (k : ℝ)) *
      (t ^ (((2 * 1 + 1 : ℕ) : ℝ)) * exp (-((k : ℝ) / 2) * t ^ (2 : ℝ)))
  let u1 : ℝ → ℝ := fun t ↦
    ((2 / 3 : ℝ) * (k : ℝ)) *
      (t ^ (((2 * 1 + 1 : ℕ) : ℝ)) * exp (-((k : ℝ) / 2) * t ^ (2 : ℝ)))
  let u2 : ℝ → ℝ := fun t ↦
    ((2 / 3 : ℝ) * (k : ℝ) ^ 2) *
      (t ^ (((2 * 2 + 1 : ℕ) : ℝ)) * exp (-((k : ℝ) / 3) * t ^ (2 : ℝ)))
  let u3 : ℝ → ℝ := fun t ↦
    ((2 / 9 : ℝ) * (k : ℝ) ^ 2) *
      (t ^ (((2 * 3 + 1 : ℕ) : ℝ)) * exp (-((k : ℝ) / 3) * t ^ (2 : ℝ)))
  have hg0_int : IntegrableOn g0 (Ioi (0 : ℝ)) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) zero_lt_two (by positivity)).const_mul _
  have he1_int : IntegrableOn e1 (Ioi (0 : ℝ)) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) zero_lt_two (by positivity)).const_mul _
  have he2_int : IntegrableOn e2 (Ioi (0 : ℝ)) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) zero_lt_two (by positivity)).const_mul _
  have hu1_int : IntegrableOn u1 (Ioi (0 : ℝ)) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) zero_lt_two (by positivity)).const_mul _
  have hu2_int : IntegrableOn u2 (Ioi (0 : ℝ)) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) zero_lt_two (by positivity)).const_mul _
  have hu3_int : IntegrableOn u3 (Ioi (0 : ℝ)) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) zero_lt_two (by positivity)).const_mul _
  have hf_int_ioc : IntegrableOn f (Ioc (0 : ℝ) (1 / 2)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      (hint_f.mono_set (by
        rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_right (by norm_num)))
  have hioi_split : (∫ t in Ioi (0 : ℝ), g0 t) =
      (∫ t in Ioc (0 : ℝ) (1 / 2), g0 t) + (∫ t in Ioi (1 / 2 : ℝ), g0 t) := by
    have hdisj : Disjoint (Ioc (0 : ℝ) (1 / 2)) (Ioi (1 / 2 : ℝ)) :=
      Set.Ioc_disjoint_Ioi_same
    have hunion : Ioc (0 : ℝ) (1 / 2) ∪ Ioi (1 / 2 : ℝ) = Ioi (0 : ℝ) :=
      Set.Ioc_union_Ioi_eq_Ioi (by norm_num)
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioi
      (hg0_int.mono_set Ioc_subset_Ioi_self) (hg0_int.mono_set (Ioi_subset_Ioi (by norm_num)))]
  have hg0_val : (∫ t in Ioi (0 : ℝ), g0 t) = √(2 * π / (k : ℝ)) / 3 :=
    integral_main_gaussian hk
  have he1_val : (∫ t in Ioi (0 : ℝ), e1 t) = (32 / 9 : ℝ) / (k : ℝ) := by
    rw [MeasureTheory.integral_const_mul, integral_odd_gaussian_le (by positivity) 2]
    have hfac2 : ((Nat.factorial 2 : ℝ) / 2) = 1 := by norm_num
    rw [hfac2]
    field_simp [hk_pos.ne']
    ring
  have he2_val : (∫ t in Ioi (0 : ℝ), e2 t) = (1 / 2 : ℝ) / (k : ℝ) := by
    rw [MeasureTheory.integral_const_mul, integral_odd_gaussian_le (by positivity) 1]
    have hfac1 : ((Nat.factorial 1 : ℝ) / 2) = 1 / 2 := by norm_num
    rw [hfac1]
    field_simp [hk_pos.ne']
    ring
  have hu1_val : (∫ t in Ioi (0 : ℝ), u1 t) = (4 / 3 : ℝ) / (k : ℝ) := by
    rw [MeasureTheory.integral_const_mul, integral_odd_gaussian_le (by positivity) 1]
    have hfac1 : ((Nat.factorial 1 : ℝ) / 2) = 1 / 2 := by norm_num
    rw [hfac1]
    field_simp [hk_pos.ne']
    ring
  have hu2_val : (∫ t in Ioi (0 : ℝ), u2 t) = 18 / (k : ℝ) := by
    rw [MeasureTheory.integral_const_mul, integral_odd_gaussian_le (by positivity) 2]
    have hfac2 : ((Nat.factorial 2 : ℝ) / 2) = 1 := by norm_num
    rw [hfac2]
    field_simp [hk_pos.ne']
    ring
  have hu3_val : (∫ t in Ioi (0 : ℝ), u3 t) = 54 / (k : ℝ) ^ 2 := by
    rw [MeasureTheory.integral_const_mul, integral_odd_gaussian_le (by positivity) 3]
    have hfac3 : ((Nat.factorial 3 : ℝ) / 2) = 3 := by norm_num
    rw [hfac3]
    field_simp [hk_pos.ne']
    ring
  have hu3_le : (∫ t in Ioi (0 : ℝ), u3 t) ≤ 54 / (k : ℝ) := by
    rw [hu3_val]
    refine div_le_div_of_nonneg_left (by norm_num) hk_pos ?_
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hioc_lo :
      (∫ t in Ioc (0 : ℝ) (1 / 2), g0 t) - (∫ t in Ioi (0 : ℝ), e1 t) -
          (∫ t in Ioi (0 : ℝ), e2 t) ≤
        ∫ t in Ioc (0 : ℝ) (1 / 2), f t := by
    have hsub_int : IntegrableOn (fun t : ℝ ↦ g0 t - e1 t - e2 t) (Ioc (0 : ℝ) (1 / 2)) :=
      ((hg0_int.sub he1_int).sub he2_int).mono_set Ioc_subset_Ioi_self
    have hmono1 :
        (∫ t in Ioc (0 : ℝ) (1 / 2), (g0 t - e1 t - e2 t)) ≤
          ∫ t in Ioc (0 : ℝ) (1 / 2), f t := by
      refine setIntegral_mono_on hsub_int hf_int_ioc measurableSet_Ioc ?_
      intro t ht
      have heq : g0 t - e1 t - e2 t =
          (2 / 3 : ℝ) * (k : ℝ) * t ^ 2 * exp (-((k : ℝ) / 2) * t ^ 2) -
            (4 / 9 : ℝ) * (k : ℝ) ^ 2 * t ^ 5 * exp (-((k : ℝ) / 2) * t ^ 2) -
            (1 / 4 : ℝ) * (k : ℝ) * t ^ 3 * exp (-((k : ℝ) / 2) * t ^ 2) := by
        dsimp [g0, e1, e2]
        norm_num
        ring
      rw [heq]
      exact (inner_integrand_half_bounds hk ht.1 ht.2).1
    have hi0 : IntegrableOn g0 (Ioc (0 : ℝ) (1 / 2)) := hg0_int.mono_set Ioc_subset_Ioi_self
    have hi1 : IntegrableOn e1 (Ioc (0 : ℝ) (1 / 2)) := he1_int.mono_set Ioc_subset_Ioi_self
    have hi2 : IntegrableOn e2 (Ioc (0 : ℝ) (1 / 2)) := he2_int.mono_set Ioc_subset_Ioi_self
    have hsplit_e :
        (∫ t in Ioc (0 : ℝ) (1 / 2), (g0 t - e1 t - e2 t)) =
          (∫ t in Ioc (0 : ℝ) (1 / 2), g0 t) - (∫ t in Ioc (0 : ℝ) (1 / 2), e1 t) -
            (∫ t in Ioc (0 : ℝ) (1 / 2), e2 t) := by
      change (∫ t in Ioc (0 : ℝ) (1 / 2), ((g0 - e1) t - e2 t)) = _
      rw [MeasureTheory.integral_sub (hi0.sub hi1) hi2]
      change (∫ t in Ioc (0 : ℝ) (1 / 2), (g0 t - e1 t)) - _ = _
      rw [MeasureTheory.integral_sub hi0 hi1]
    have he1_le : (∫ t in Ioc (0 : ℝ) (1 / 2), e1 t) ≤ ∫ t in Ioi (0 : ℝ), e1 t :=
      setIntegral_mono_set he1_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t (_ : (0 : ℝ) < t) ↦ by
          dsimp [e1]; positivity)
        (Eventually.of_forall Ioc_subset_Ioi_self)
    have he2_le : (∫ t in Ioc (0 : ℝ) (1 / 2), e2 t) ≤ ∫ t in Ioi (0 : ℝ), e2 t :=
      setIntegral_mono_set he2_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t (_ : (0 : ℝ) < t) ↦ by
          dsimp [e2]; positivity)
        (Eventually.of_forall Ioc_subset_Ioi_self)
    linarith
  have hioc_hi :
      (∫ t in Ioc (0 : ℝ) (1 / 2), f t) ≤
        (∫ t in Ioc (0 : ℝ) (1 / 2), g0 t) + (∫ t in Ioi (0 : ℝ), u1 t) +
          (∫ t in Ioi (0 : ℝ), u2 t) + (∫ t in Ioi (0 : ℝ), u3 t) := by
    have hsum_int :
        IntegrableOn (fun t : ℝ ↦ g0 t + u1 t + u2 t + u3 t) (Ioc (0 : ℝ) (1 / 2)) :=
      (((hg0_int.add hu1_int).add hu2_int).add hu3_int).mono_set Ioc_subset_Ioi_self
    have hmono1 :
        (∫ t in Ioc (0 : ℝ) (1 / 2), f t) ≤
          ∫ t in Ioc (0 : ℝ) (1 / 2), (g0 t + u1 t + u2 t + u3 t) := by
      refine setIntegral_mono_on hf_int_ioc hsum_int measurableSet_Ioc ?_
      intro t ht
      have hb := (inner_integrand_half_bounds hk ht.1 ht.2).2
      have ht6_le : t ^ 6 ≤ t ^ 5 + t ^ 7 := by
        nlinarith [sq_nonneg (t - 1), pow_nonneg ht.1.le 5]
      have hterm6 :
          (2 / 9 : ℝ) * (k : ℝ) ^ 2 * t ^ 6 * exp (-((k : ℝ) / 3) * t ^ 2) ≤
            (2 / 9 : ℝ) * (k : ℝ) ^ 2 * (t ^ 5 + t ^ 7) * exp (-((k : ℝ) / 3) * t ^ 2) := by
        have hexp_nn : 0 ≤ (2 / 9 : ℝ) * (k : ℝ) ^ 2 * exp (-((k : ℝ) / 3) * t ^ 2) := by
          positivity
        nlinarith
      have heq : g0 t + u1 t + u2 t + u3 t =
          (2 / 3 : ℝ) * (k : ℝ) * t ^ 2 * exp (-((k : ℝ) / 2) * t ^ 2) +
            (2 / 3 : ℝ) * (k : ℝ) * t ^ 3 * exp (-((k : ℝ) / 2) * t ^ 2) +
            (4 / 9 : ℝ) * (k : ℝ) ^ 2 * t ^ 5 * exp (-((k : ℝ) / 3) * t ^ 2) +
            (2 / 9 : ℝ) * (k : ℝ) ^ 2 * (t ^ 5 + t ^ 7) * exp (-((k : ℝ) / 3) * t ^ 2) := by
        dsimp [g0, u1, u2, u3]
        norm_num
        ring
      rw [heq]
      dsimp [f] at hb ⊢
      linarith
    have hi0 : IntegrableOn g0 (Ioc (0 : ℝ) (1 / 2)) := hg0_int.mono_set Ioc_subset_Ioi_self
    have hi1 : IntegrableOn u1 (Ioc (0 : ℝ) (1 / 2)) := hu1_int.mono_set Ioc_subset_Ioi_self
    have hi2 : IntegrableOn u2 (Ioc (0 : ℝ) (1 / 2)) := hu2_int.mono_set Ioc_subset_Ioi_self
    have hi3 : IntegrableOn u3 (Ioc (0 : ℝ) (1 / 2)) := hu3_int.mono_set Ioc_subset_Ioi_self
    have hsplit_u :
        (∫ t in Ioc (0 : ℝ) (1 / 2), (g0 t + u1 t + u2 t + u3 t)) =
          (∫ t in Ioc (0 : ℝ) (1 / 2), g0 t) + (∫ t in Ioc (0 : ℝ) (1 / 2), u1 t) +
            (∫ t in Ioc (0 : ℝ) (1 / 2), u2 t) + (∫ t in Ioc (0 : ℝ) (1 / 2), u3 t) := by
      change (∫ t in Ioc (0 : ℝ) (1 / 2), ((g0 + u1 + u2) t + u3 t)) = _
      rw [MeasureTheory.integral_add ((hi0.add hi1).add hi2) hi3]
      change (∫ t in Ioc (0 : ℝ) (1 / 2), ((g0 + u1) t + u2 t)) + _ = _
      rw [MeasureTheory.integral_add (hi0.add hi1) hi2]
      change ((∫ t in Ioc (0 : ℝ) (1 / 2), (g0 t + u1 t)) + _) + _ = _
      rw [MeasureTheory.integral_add hi0 hi1]
    have hu1_le : (∫ t in Ioc (0 : ℝ) (1 / 2), u1 t) ≤ ∫ t in Ioi (0 : ℝ), u1 t :=
      setIntegral_mono_set hu1_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t (_ : (0 : ℝ) < t) ↦ by
          dsimp [u1]; positivity)
        (Eventually.of_forall Ioc_subset_Ioi_self)
    have hu2_le : (∫ t in Ioc (0 : ℝ) (1 / 2), u2 t) ≤ ∫ t in Ioi (0 : ℝ), u2 t :=
      setIntegral_mono_set hu2_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t (_ : (0 : ℝ) < t) ↦ by
          dsimp [u2]; positivity)
        (Eventually.of_forall Ioc_subset_Ioi_self)
    have hu3_le' : (∫ t in Ioc (0 : ℝ) (1 / 2), u3 t) ≤ ∫ t in Ioi (0 : ℝ), u3 t :=
      setIntegral_mono_set hu3_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t (_ : (0 : ℝ) < t) ↦ by
          dsimp [u3]; positivity)
        (Eventually.of_forall Ioc_subset_Ioi_self)
    linarith
  have houter_nn : 0 ≤ ∫ t in (1 / 2 : ℝ)..1, f t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
      inner_integrand_nonneg (by linarith [ht.1]) ht.2
  have houter_hi : (∫ t in (1 / 2 : ℝ)..1, f t) ≤ 48 / (k : ℝ) := outer_half_integral_le hk
  have htail_nn : 0 ≤ ∫ u in Ioi (2 : ℝ), (u * exp (1 - u)) ^ k / (u - 1) :=
    setIntegral_nonneg measurableSet_Ioi fun u (hu : 2 < u) ↦
      div_nonneg (by positivity) (by linarith)
  have htail_hi : (∫ u in Ioi (2 : ℝ), (u * exp (1 - u)) ^ k / (u - 1)) ≤ 6 / (k : ℝ) :=
    tail_Ioi_two_le hk
  have hgtail_nn : 0 ≤ ∫ t in Ioi (1 / 2 : ℝ), g0 t :=
    setIntegral_nonneg measurableSet_Ioi fun t (ht : 1 / 2 < t) ↦ by
      have ht_pos : 0 < t := by linarith
      dsimp [g0]
      positivity
  have hgtail_hi : (∫ t in Ioi (1 / 2 : ℝ), g0 t) ≤ 32 / (k : ℝ) := gaussian_tail_half_le hk
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hsum_c : -((32 : ℝ) / (k : ℝ) + (32 / 9 : ℝ) / (k : ℝ) + (1 / 2 : ℝ) / (k : ℝ)) ≥
        -(250 / (k : ℝ)) := by
      rw [← add_div, ← add_div]
      exact neg_le_neg (div_le_div_of_nonneg_right (by norm_num) hk_pos.le)
    linarith [hsplit, hhalf_eq, hioi_split, hg0_val, he1_val, he2_val]
  · have hsum_c : (4 / 3 : ℝ) / (k : ℝ) + 18 / (k : ℝ) + 54 / (k : ℝ) + 48 / (k : ℝ) +
        6 / (k : ℝ) ≤ 250 / (k : ℝ) := by
      rw [← add_div, ← add_div, ← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) hk_pos.le
    linarith [hsplit, hhalf_eq, hioi_split, hg0_val, hu1_val, hu2_val]

/-- Global quantitative remainder bound for the continuous Stieltjes approximation error:
for every $x \ge e$,
$$\left|\varepsilon(x) - \frac{1}{3}\sqrt{\frac{2\pi}{\ln x}}\right| \le \frac{504}{\ln x}.$$ -/
theorem stieltjesApproxError_asymptotic_error_bound {x : ℝ} (hx : exp 1 ≤ x) :
    |stieltjesApproxError x - √(2 * π / log x) / 3| ≤ 504 / log x := by
  have hx_pos : 0 < x := (exp_pos 1).trans_le hx
  have hlog_ge1 : (1 : ℝ) ≤ log x := by
    rw [← log_exp 1]; exact log_le_log (exp_pos 1) hx
  have hlog_pos : (0 : ℝ) < log x := by linarith
  set n := ⌊log x⌋₊
  have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast hlog_ge1)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_le : (n : ℝ) ≤ log x := Nat.floor_le hlog_pos.le
  have hn_lt : log x < (n : ℝ) + 1 := Nat.lt_floor_add_one (log x)
  have hn_ge_half : log x / 2 ≤ (n : ℝ) := by
    have hn1_real : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have hbrack : stieltjesSeqError (n + 1) < stieltjesApproxError x ∧
      stieltjesApproxError x ≤ stieltjesSeqError n :=
    stieltjesApproxError_mem_Ioc_seq hx
  have hseq_n := abs_le.mp (stieltjesSeqError_asymptotic_error_bound hn1)
  have hseq_n1 := abs_le.mp (stieltjesSeqError_asymptotic_error_bound (by omega : 1 ≤ n + 1))
  have hinv_n : 250 / (n : ℝ) ≤ 500 / log x := by
    calc
      250 / (n : ℝ) ≤ 250 / (log x / 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hn_ge_half
      _ = 500 / log x := by ring
  have hinv_n1 : 250 / (((n + 1 : ℕ) : ℝ)) ≤ 250 / log x := by
    refine div_le_div_of_nonneg_left (by norm_num) hlog_pos ?_
    push_cast
    linarith
  have hsqrt_diff :
      √(2 * π / (n : ℝ)) / 3 - √(2 * π / (((n + 1 : ℕ) : ℝ))) / 3 ≤ 4 / log x := by
    have hpi_lt : π < 4 := Real.pi_lt_four
    have hsqrt2pi : √(2 * π) ≤ 3 := by
      rw [sqrt_le_iff]; norm_num; linarith
    have hs1 : √(2 * π / (n : ℝ)) = √(2 * π) / √(n : ℝ) := sqrt_div (by positivity) _
    have hs2 : √(2 * π / (((n + 1 : ℕ) : ℝ))) = √(2 * π) / √(((n + 1 : ℕ) : ℝ)) :=
      sqrt_div (by positivity) _
    have hpos1 : 0 < √(n : ℝ) := sqrt_pos.mpr hn_pos
    have hpos2 : 0 < √(((n + 1 : ℕ) : ℝ)) := sqrt_pos.mpr (by positivity)
    have hle : √(n : ℝ) ≤ √(((n + 1 : ℕ) : ℝ)) := sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
    have hdiff_le : 1 / √(n : ℝ) - 1 / √(((n + 1 : ℕ) : ℝ)) ≤ 1 / (n : ℝ) := by
      have hsq1 : √(n : ℝ) ^ 2 = (n : ℝ) := sq_sqrt hn_pos.le
      have hsq2 : √(((n + 1 : ℕ) : ℝ)) ^ 2 = ((n + 1 : ℕ) : ℝ) := sq_sqrt (by positivity)
      have hconj :
          (√(((n + 1 : ℕ) : ℝ)) - √(n : ℝ)) * (√(((n + 1 : ℕ) : ℝ)) + √(n : ℝ)) = 1 := by
        have hcast : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; rfl
        nlinarith [hsq1, hsq2, hcast]
      have hsum_ne : √(((n + 1 : ℕ) : ℝ)) + √(n : ℝ) ≠ 0 := (add_pos hpos2 hpos1).ne'
      have hid :
          1 / √(n : ℝ) - 1 / √(((n + 1 : ℕ) : ℝ)) =
            1 / (√(n : ℝ) * √(((n + 1 : ℕ) : ℝ)) *
              (√(((n + 1 : ℕ) : ℝ)) + √(n : ℝ))) := by
        calc
          1 / √(n : ℝ) - 1 / √(((n + 1 : ℕ) : ℝ))
            = (1 * √(((n + 1 : ℕ) : ℝ)) - √(n : ℝ) * 1) /
                (√(n : ℝ) * √(((n + 1 : ℕ) : ℝ))) := div_sub_div 1 1 hpos1.ne' hpos2.ne'
          _ = ((√(((n + 1 : ℕ) : ℝ)) - √(n : ℝ)) *
                  (√(((n + 1 : ℕ) : ℝ)) + √(n : ℝ))) /
                (√(n : ℝ) * √(((n + 1 : ℕ) : ℝ)) *
                  (√(((n + 1 : ℕ) : ℝ)) + √(n : ℝ))) := by
                rw [one_mul, mul_one, mul_div_mul_right _ _ hsum_ne]
          _ = 1 / (√(n : ℝ) * √(((n + 1 : ℕ) : ℝ)) *
                (√(((n + 1 : ℕ) : ℝ)) + √(n : ℝ))) := by rw [hconj]
      rw [hid]
      refine one_div_le_one_div_of_le hn_pos ?_
      have hsn_ge1 : (1 : ℝ) ≤ √(n : ℝ) := one_le_sqrt.mpr (by exact_mod_cast hn1)
      have hden_ge : (n : ℝ) ≤ √(n : ℝ) * √(((n + 1 : ℕ) : ℝ)) *
          (√(((n + 1 : ℕ) : ℝ)) + √(n : ℝ)) := by
        calc
          (n : ℝ) = √(n : ℝ) * √(n : ℝ) * 1 := by
              rw [← sq, hsq1, mul_one]
          _ ≤ √(n : ℝ) * √(((n + 1 : ℕ) : ℝ)) * (√(((n + 1 : ℕ) : ℝ)) + √(n : ℝ)) := by
              gcongr
              linarith
      exact hden_ge
    calc
      √(2 * π / (n : ℝ)) / 3 - √(2 * π / (((n + 1 : ℕ) : ℝ))) / 3
        = (√(2 * π) / 3) * (1 / √(n : ℝ) - 1 / √(((n + 1 : ℕ) : ℝ))) := by
            rw [hs1, hs2]; ring
      _ ≤ 1 * (1 / (n : ℝ)) := by
            have h1 : √(2 * π) / 3 ≤ 1 := by linarith
            have h2 : 0 ≤ 1 / √(n : ℝ) - 1 / √(((n + 1 : ℕ) : ℝ)) :=
              sub_nonneg.mpr (one_div_le_one_div_of_le hpos1 hle)
            gcongr
      _ = 1 / (n : ℝ) := one_mul _
      _ ≤ 2 / log x := by
            calc
              1 / (n : ℝ) ≤ 1 / (log x / 2) :=
                div_le_div_of_nonneg_left zero_le_one (by positivity) hn_ge_half
              _ = 2 / log x := by ring
      _ ≤ 4 / log x := div_le_div_of_nonneg_right (by norm_num) hlog_pos.le
  have hsqrt_mono1 : √(2 * π / log x) / 3 ≤ √(2 * π / (n : ℝ)) / 3 := by
    gcongr
  have hsqrt_mono2 : √(2 * π / (((n + 1 : ℕ) : ℝ))) / 3 ≤ √(2 * π / log x) / 3 := by
    gcongr
    push_cast
    linarith
  have h504 : (504 : ℝ) / log x = 500 / log x + 4 / log x := by ring
  have h500 : (500 : ℝ) / log x = 2 * (250 / log x) := by ring
  have h250_nn : 0 ≤ 250 / log x := by positivity
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · linarith [hbrack.1, hseq_n1.1, h500, h250_nn]
  · linarith [hbrack.2, hseq_n.2]

/-! ### 4. Auxiliary little-$o$ asymptotic corollaries and unconditional proofs -/

/-- Auxiliary continuous little-$o$ asymptotic proposition (corresponding to the earlier
`arXiv:2406.12152v2` formulation and complemented by `\label{thm:sv_main}` in
`arXiv:2406.12152v4`):
$$\varepsilon(x) = \frac{1}{3}\sqrt{\frac{2\pi}{\ln x}} + o\!\left(\frac{1}{\sqrt{\ln x}}\right),
  \qquad x \to \infty.$$ -/
@[expose] def stieltjesErrorAsymptoticConjecture : Prop :=
  (fun x : ℝ ↦ stieltjesApproxError x - (1 / 3 : ℝ) * √(2 * π / log x)) =o[atTop]
    fun x : ℝ ↦ 1 / √(log x)

/-- Auxiliary discrete little-$o$ asymptotic proposition (corresponding to the earlier
`arXiv:2406.12152v2` formulation and complemented by `\label{thm:sv_main}` in
`arXiv:2406.12152v4`):
$$\varepsilon_k = \frac{1}{3}\sqrt{\frac{2\pi}{k}} + o\!\left(\frac{1}{\sqrt{k}}\right),
  \qquad k \to \infty.$$ -/
@[expose] def stieltjesSeqErrorAsymptoticConjecture : Prop :=
  (fun k : ℕ ↦ stieltjesSeqError k - (1 / 3 : ℝ) * √(2 * π / (k : ℝ))) =o[atTop]
    fun k : ℕ ↦ 1 / √(k : ℝ)

/-- Unconditional discrete little-$o$ asymptotic corollary complementing `\label{thm:sv_main}`
in `arXiv:2406.12152v4`:
$\varepsilon_k = \frac{1}{3}\sqrt{\frac{2\pi}{k}} + o(1/\sqrt{k})$ as $k \to \infty$. -/
theorem stieltjesSeqErrorAsymptoticConjecture_holds :
    stieltjesSeqErrorAsymptoticConjecture := by
  unfold stieltjesSeqErrorAsymptoticConjecture
  rw [isLittleO_iff_tendsto']
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (g := fun k : ℕ ↦ 250 / √(k : ℝ))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hsk : 0 < √(k : ℝ) := sqrt_pos.mpr hk_pos
      have hsq : √(k : ℝ) ^ 2 = (k : ℝ) := sq_sqrt hk_pos.le
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (one_div_pos.mpr hsk), div_div_eq_mul_div,
        div_one]
      have hb := stieltjesSeqError_asymptotic_error_bound hk
      have heq : stieltjesSeqError k - (1 / 3 : ℝ) * √(2 * π / (k : ℝ)) =
          stieltjesSeqError k - √(2 * π / (k : ℝ)) / 3 := by ring
      rw [heq]
      calc
        |stieltjesSeqError k - √(2 * π / (k : ℝ)) / 3| * √(k : ℝ)
          ≤ (250 / (k : ℝ)) * √(k : ℝ) := mul_le_mul_of_nonneg_right hb hsk.le
        _ = 250 / √(k : ℝ) := by field_simp [hk_pos.ne', hsk.ne']; linarith [hsq]
    · exact tendsto_const_nhds.div_atTop
        (Tendsto.congr (fun k ↦ (sqrt_eq_rpow (k : ℝ)).symm)
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
            (tendsto_natCast_atTop_atTop (R := ℝ))))
  · filter_upwards [eventually_ge_atTop 1] with k hk hzero
    have hsk : 0 < √(k : ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hk)
    exact False.elim ((one_div_pos.mpr hsk).ne' hzero)

/-- Unconditional continuous little-$o$ asymptotic corollary complementing `\label{thm:sv_main}`
in `arXiv:2406.12152v4`:
$\varepsilon(x) = \frac{1}{3}\sqrt{\frac{2\pi}{\ln x}} + o(1/\sqrt{\ln x})$ as $x \to \infty$. -/
theorem stieltjesErrorAsymptoticConjecture_holds :
    stieltjesErrorAsymptoticConjecture := by
  unfold stieltjesErrorAsymptoticConjecture
  rw [isLittleO_iff_tendsto']
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (g := fun x : ℝ ↦ 504 / √(log x))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
    · filter_upwards [eventually_ge_atTop (exp 1)] with x hx
      have hx_pos : 0 < x := (exp_pos 1).trans_le hx
      have hlog_ge1 : (1 : ℝ) ≤ log x := by
        rw [← log_exp 1]; exact log_le_log (exp_pos 1) hx
      have hlog_pos : (0 : ℝ) < log x := by linarith
      have hsl : 0 < √(log x) := sqrt_pos.mpr hlog_pos
      have hsq : √(log x) ^ 2 = log x := sq_sqrt hlog_pos.le
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (one_div_pos.mpr hsl), div_div_eq_mul_div,
        div_one]
      have hb := stieltjesApproxError_asymptotic_error_bound hx
      have heq : stieltjesApproxError x - (1 / 3 : ℝ) * √(2 * π / log x) =
          stieltjesApproxError x - √(2 * π / log x) / 3 := by ring
      rw [heq]
      calc
        |stieltjesApproxError x - √(2 * π / log x) / 3| * √(log x)
          ≤ (504 / log x) * √(log x) := mul_le_mul_of_nonneg_right hb hsl.le
        _ = 504 / √(log x) := by field_simp [hlog_pos.ne', hsl.ne']; linarith [hsq]
    · exact tendsto_const_nhds.div_atTop
        (Tendsto.congr (fun x ↦ (sqrt_eq_rpow (log x)).symm)
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_log_atTop))
  · filter_upwards [eventually_gt_atTop (exp 1)] with x hx hzero
    have hlog_pos : (0 : ℝ) < log x := by
      have h1 : (1 : ℝ) < log x := by rw [← log_exp 1]; exact log_lt_log (exp_pos 1) hx
      linarith
    exact False.elim ((one_div_pos.mpr (sqrt_pos.mpr hlog_pos)).ne' hzero)

/-- Equivalence of the continuous and discrete auxiliary little-$o$ asymptotic propositions
`stieltjesErrorAsymptoticConjecture` and `stieltjesSeqErrorAsymptoticConjecture`. -/
theorem stieltjesErrorAsymptoticConjecture_iff_seq :
    stieltjesErrorAsymptoticConjecture ↔ stieltjesSeqErrorAsymptoticConjecture :=
  ⟨fun _ ↦ stieltjesSeqErrorAsymptoticConjecture_holds,
   fun _ ↦ stieltjesErrorAsymptoticConjecture_holds⟩

end

end Papers.arxiv_2406_12152
