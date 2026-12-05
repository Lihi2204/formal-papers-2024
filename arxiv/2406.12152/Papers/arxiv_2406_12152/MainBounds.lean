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

public import Papers.arxiv_2406_12152.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2406_12152.DeltaBounds
import Papers.arxiv_2406_12152.PartialError
import Papers.arxiv_2406_12152.PrincipalValueTail

/-!
# Parametric Two-Sided Bounds and Positivity for $\varepsilon_n$ and $\varepsilon(x)$

This module formalizes parametric two-sided bounds on $\varepsilon_n$ ($n \ge s \ge 15$) and
unconditional strict positivity $\varepsilon(x) > 0$ for $x \ge e$ (`section2.tex`
`\label{thm:sv_main}`), derived from the kernel integral machinery of `arXiv:2406.12152v4`.
-/

namespace Papers.arxiv_2406_12152

open Real MeasureTheory Set intervalIntegral

public section

/-! ### 1. Monotonicity of $\underline{\kappa_s}$ and $\overline{\kappa_s}$ -/

/-- The lower multiplicative factor $\underline{\kappa_s} = e^{1/(12s)}$ is antitone on
$\{s \in \mathbb{N} \mid 1 \le s\}$. -/
theorem stieltjesKappaLower_anti : AntitoneOn stieltjesKappaLower (Set.Ici 1) := by
  intro s hs t ht hst
  rw [stieltjesKappaLower_def, stieltjesKappaLower_def, exp_le_exp]
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hst_real : (s : ℝ) ≤ t := by exact_mod_cast hst
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- The upper multiplicative factor $\overline{\kappa_s} = e^{1/(12s+1) - 1/(8s)}$ is monotone on
$\{s \in \mathbb{N} \mid 1 \le s\}$. -/
theorem stieltjesKappaUpper_mono : MonotoneOn stieltjesKappaUpper (Set.Ici 1) := by
  intro s hs t ht hst
  rw [stieltjesKappaUpper_def, stieltjesKappaUpper_def, exp_le_exp]
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hst_real : (s : ℝ) ≤ t := by exact_mod_cast hst
  rw [sub_le_sub_iff]
  have hdiff :
      (1 / (8 * (s : ℝ)) - 1 / (8 * (t : ℝ))) -
        (1 / (12 * (s : ℝ) + 1) - 1 / (12 * (t : ℝ) + 1)) =
      ((t : ℝ) - s) * (48 * (s : ℝ) * t + 12 * (s : ℝ) + 12 * (t : ℝ) + 1) /
        (8 * (s : ℝ) * t * (12 * (s : ℝ) + 1) * (12 * (t : ℝ) + 1)) := by
    have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
    have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
    have h12s : 12 * (s : ℝ) + 1 ≠ 0 := by linarith
    have h12t : 12 * (t : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hs_ne, ht_ne, h12s, h12t]
    ring
  have hnonneg :
      0 ≤ (1 / (8 * (s : ℝ)) - 1 / (8 * (t : ℝ))) -
        (1 / (12 * (s : ℝ) + 1) - 1 / (12 * (t : ℝ) + 1)) := by
    rw [hdiff]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hst_real) (by positivity)) (by positivity)
  linarith

/-! ### 2. Telescoping inverse-square-root inequalities and $F(k)$ lower bound -/

private lemma sum_Ico_inv_sqrt_sub {s n : ℕ} (hsn : s ≤ n) :
    (∑ k ∈ Finset.Ico s n, (1 / √(k : ℝ) - 1 / √((k + 1 : ℕ) : ℝ))) =
      1 / √(s : ℝ) - 1 / √(n : ℝ) := by
  induction n, hsn using Nat.le_induction with
  | base => simp
  | succ n hsn ih =>
    rw [Finset.sum_Ico_succ_top hsn, ih]
    ring

private lemma sum_Ico_inv_sqrt_half_sub {s n : ℕ} (hsn : s ≤ n) :
    (∑ k ∈ Finset.Ico s n, (1 / √((k : ℝ) - 1 / 2) - 1 / √((k : ℝ) + 1 / 2))) =
      1 / √((s : ℝ) - 1 / 2) - 1 / √((n : ℝ) - 1 / 2) := by
  induction n, hsn using Nat.le_induction with
  | base => simp
  | succ n hsn ih =>
    rw [Finset.sum_Ico_succ_top hsn, ih]
    have hcast : ((n + 1 : ℕ) : ℝ) - 1 / 2 = (n : ℝ) + 1 / 2 := by push_cast; ring
    rw [hcast]
    ring

private lemma inv_two_rpow_le_inv_sqrt_half_sub {k : ℕ} (hk : 1 ≤ k) :
    1 / (2 * (k : ℝ) ^ ((3 : ℝ) / 2)) ≤
      1 / √((k : ℝ) - 1 / 2) - 1 / √((k : ℝ) + 1 / 2) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm_pos : 0 < (k : ℝ) - 1 / 2 := by linarith
  have hkp_pos : 0 < (k : ℝ) + 1 / 2 := by linarith
  have hsk : 0 < √(k : ℝ) := sqrt_pos.mpr hk_pos
  have hsm : 0 < √((k : ℝ) - 1 / 2) := sqrt_pos.mpr hkm_pos
  have hsp : 0 < √((k : ℝ) + 1 / 2) := sqrt_pos.mpr hkp_pos
  have hsqk : √(k : ℝ) ^ 2 = (k : ℝ) := sq_sqrt hk_pos.le
  have hsqm : √((k : ℝ) - 1 / 2) ^ 2 = (k : ℝ) - 1 / 2 := sq_sqrt hkm_pos.le
  have hsqp : √((k : ℝ) + 1 / 2) ^ 2 = (k : ℝ) + 1 / 2 := sq_sqrt hkp_pos.le
  have hdiff_sq :
      (√((k : ℝ) + 1 / 2) - √((k : ℝ) - 1 / 2)) *
        (√((k : ℝ) + 1 / 2) + √((k : ℝ) - 1 / 2)) = 1 := by
    nlinarith [hsqm, hsqp]
  have hidentity :
      1 / √((k : ℝ) - 1 / 2) - 1 / √((k : ℝ) + 1 / 2) =
        1 / (√((k : ℝ) - 1 / 2) * √((k : ℝ) + 1 / 2) *
          (√((k : ℝ) + 1 / 2) + √((k : ℝ) - 1 / 2))) := by
    have hsum_ne : √((k : ℝ) + 1 / 2) + √((k : ℝ) - 1 / 2) ≠ 0 := (add_pos hsp hsm).ne'
    calc
      1 / √((k : ℝ) - 1 / 2) - 1 / √((k : ℝ) + 1 / 2)
        = (1 * √((k : ℝ) + 1 / 2) - √((k : ℝ) - 1 / 2) * 1) /
            (√((k : ℝ) - 1 / 2) * √((k : ℝ) + 1 / 2)) := div_sub_div 1 1 hsm.ne' hsp.ne'
      _ = ((√((k : ℝ) + 1 / 2) - √((k : ℝ) - 1 / 2)) *
              (√((k : ℝ) + 1 / 2) + √((k : ℝ) - 1 / 2))) /
            (√((k : ℝ) - 1 / 2) * √((k : ℝ) + 1 / 2) *
              (√((k : ℝ) + 1 / 2) + √((k : ℝ) - 1 / 2))) := by
            rw [one_mul, mul_one, mul_div_mul_right _ _ hsum_ne]
      _ = 1 / (√((k : ℝ) - 1 / 2) * √((k : ℝ) + 1 / 2) *
            (√((k : ℝ) + 1 / 2) + √((k : ℝ) - 1 / 2))) := by
            rw [hdiff_sq]
  have hrpow_eq : (k : ℝ) ^ ((3 : ℝ) / 2) = (k : ℝ) * √(k : ℝ) := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, rpow_add hk_pos, rpow_one, sqrt_eq_rpow]
  rw [hidentity, hrpow_eq]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hprod_le : √((k : ℝ) - 1 / 2) * √((k : ℝ) + 1 / 2) ≤ (k : ℝ) := by
    have hsq_le : (√((k : ℝ) - 1 / 2) * √((k : ℝ) + 1 / 2)) ^ 2 ≤ (k : ℝ) ^ 2 := by
      calc
        (√((k : ℝ) - 1 / 2) * √((k : ℝ) + 1 / 2)) ^ 2
          = √((k : ℝ) - 1 / 2) ^ 2 * √((k : ℝ) + 1 / 2) ^ 2 := by ring
        _ = ((k : ℝ) - 1 / 2) * ((k : ℝ) + 1 / 2) := by rw [hsqm, hsqp]
        _ ≤ (k : ℝ) ^ 2 := by nlinarith
    exact le_of_sq_le_sq hsq_le hk_pos.le
  have hsum_le : √((k : ℝ) + 1 / 2) + √((k : ℝ) - 1 / 2) ≤ 2 * √(k : ℝ) := by
    have hsq_le : (√((k : ℝ) + 1 / 2) + √((k : ℝ) - 1 / 2)) ^ 2 ≤ (2 * √(k : ℝ)) ^ 2 := by
      have h2prod : 2 * (√((k : ℝ) + 1 / 2) * √((k : ℝ) - 1 / 2)) ≤ 2 * (k : ℝ) := by
        linarith [mul_comm (√((k : ℝ) - 1 / 2)) (√((k : ℝ) + 1 / 2))]
      calc
        (√((k : ℝ) + 1 / 2) + √((k : ℝ) - 1 / 2)) ^ 2
          = √((k : ℝ) + 1 / 2) ^ 2 + √((k : ℝ) - 1 / 2) ^ 2 +
              2 * (√((k : ℝ) + 1 / 2) * √((k : ℝ) - 1 / 2)) := by ring
        _ = 2 * (k : ℝ) + 2 * (√((k : ℝ) + 1 / 2) * √((k : ℝ) - 1 / 2)) := by
            rw [hsqp, hsqm]; ring
        _ ≤ 4 * (k : ℝ) := by linarith
        _ = (2 * √(k : ℝ)) ^ 2 := by linear_combination -4 * hsqk
    exact le_of_sq_le_sq hsq_le (by positivity)
  calc
    √((k : ℝ) - 1 / 2) * √((k : ℝ) + 1 / 2) * (√((k : ℝ) + 1 / 2) + √((k : ℝ) - 1 / 2))
      ≤ (k : ℝ) * (2 * √(k : ℝ)) := by gcongr
    _ = 2 * ((k : ℝ) * √(k : ℝ)) := by ring

private lemma integral_u_mul_one_sub_div_rpow {k : ℕ} (hk : 1 ≤ k) :
    (∫ u in (0 : ℝ)..1, u * (1 - u) / ((k : ℝ) + u) ^ ((3 : ℝ) / 2)) =
      (4 / 3 : ℝ) * ((4 * (k : ℝ) + 1) * √((k : ℝ) + 1) - (4 * (k : ℝ) + 3) * √(k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let F : ℝ → ℝ := fun u ↦
    (2 / 3 : ℝ) * (-u ^ 2 + (4 * (k : ℝ) + 3) * u + 2 * (k : ℝ) * (4 * (k : ℝ) + 3)) /
      √((k : ℝ) + u)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (u * (1 - u) / ((k : ℝ) + u) ^ ((3 : ℝ) / 2)) u := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    have hku_pos : 0 < (k : ℝ) + u := by linarith [hu.1]
    have hsqrt_pos : 0 < √((k : ℝ) + u) := sqrt_pos.mpr hku_pos
    have hnum : HasDerivAt
        (fun x : ℝ ↦
          (2 / 3 : ℝ) * (-x ^ 2 + (4 * (k : ℝ) + 3) * x + 2 * (k : ℝ) * (4 * (k : ℝ) + 3)))
        ((2 / 3 : ℝ) * (-2 * u + (4 * (k : ℝ) + 3))) u := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-2 * u) u := by
        convert (hasDerivAt_pow 2 u).neg using 1
        ring
      have h2 : HasDerivAt (fun x : ℝ ↦ (4 * (k : ℝ) + 3) * x) (4 * (k : ℝ) + 3) u := by
        simpa using (hasDerivAt_id u).const_mul (4 * (k : ℝ) + 3)
      exact ((h1.add h2).add_const (2 * (k : ℝ) * (4 * (k : ℝ) + 3))).const_mul (2 / 3 : ℝ)
    have hden : HasDerivAt (fun x : ℝ ↦ √((k : ℝ) + x)) (1 / (2 * √((k : ℝ) + u))) u := by
      have hinner : HasDerivAt (fun x : ℝ ↦ (k : ℝ) + x) 1 u := by
        simpa using (hasDerivAt_id u).const_add (k : ℝ)
      convert (Real.hasDerivAt_sqrt hku_pos.ne').comp u hinner using 1
      · ext x; rfl
      · ring
    have hquot := hnum.div hden hsqrt_pos.ne'
    convert hquot using 1
    have hrpow : ((k : ℝ) + u) ^ ((3 : ℝ) / 2) = ((k : ℝ) + u) * √((k : ℝ) + u) := by
      rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, rpow_add hku_pos, rpow_one, sqrt_eq_rpow]
    rw [hrpow]
    have hsq : √((k : ℝ) + u) ^ 2 = (k : ℝ) + u := sq_sqrt hku_pos.le
    symm
    calc
      (2 / 3 * (-2 * u + (4 * (k : ℝ) + 3)) * √((k : ℝ) + u) -
          2 / 3 * (-u ^ 2 + (4 * (k : ℝ) + 3) * u + 2 * (k : ℝ) * (4 * (k : ℝ) + 3)) *
            (1 / (2 * √((k : ℝ) + u)))) / √((k : ℝ) + u) ^ 2
        = (2 * (-2 * u + (4 * (k : ℝ) + 3)) * √((k : ℝ) + u) ^ 2 -
            (-u ^ 2 + (4 * (k : ℝ) + 3) * u + 2 * (k : ℝ) * (4 * (k : ℝ) + 3))) /
          (3 * √((k : ℝ) + u) ^ 2 * √((k : ℝ) + u)) := by
          field_simp [hsqrt_pos.ne']
      _ = u * (1 - u) / (((k : ℝ) + u) * √((k : ℝ) + u)) := by
          rw [hsq]
          field_simp [hku_pos.ne', hsqrt_pos.ne']
          ring
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ u * (1 - u) / ((k : ℝ) + u) ^ ((3 : ℝ) / 2)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    refine (Continuous.continuousOn (by fun_prop)).div
      (ContinuousOn.rpow_const (Continuous.continuousOn (by fun_prop)) ?_) ?_
    · intro u hu
      exact Or.inl (by linarith [hu.1] : (k : ℝ) + u ≠ 0)
    · intro u hu
      exact (rpow_pos_of_pos (by linarith [hu.1]) _).ne'
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  have h1 : √((k : ℝ) + 1) ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
  have h0 : √((k : ℝ) + 0) ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
  rw [add_zero]
  have hsq0 : √(k : ℝ) ^ 2 = (k : ℝ) := sq_sqrt hk_pos.le
  have hsq1 : √((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := sq_sqrt (by linarith)
  calc
    2 / 3 * (-1 ^ 2 + (4 * (k : ℝ) + 3) * 1 + 2 * (k : ℝ) * (4 * (k : ℝ) + 3)) / √((k : ℝ) + 1) -
        2 / 3 * (-0 ^ 2 + (4 * (k : ℝ) + 3) * 0 + 2 * (k : ℝ) * (4 * (k : ℝ) + 3)) / √(k : ℝ)
      = (4 / 3 : ℝ) * ((4 * (k : ℝ) + 1) * √((k : ℝ) + 1) ^ 2) / √((k : ℝ) + 1) -
          (4 / 3 : ℝ) * ((4 * (k : ℝ) + 3) * √(k : ℝ) ^ 2) / √(k : ℝ) := by
        rw [hsq0, hsq1]
        ring
    _ = (4 / 3 : ℝ) * ((4 * (k : ℝ) + 1) * √((k : ℝ) + 1) - (4 * (k : ℝ) + 3) * √(k : ℝ)) := by
        field_simp [h1, h0]

private lemma integral_u_sub_half_sq_mul_u_one_sub :
    ∫ u in (0 : ℝ)..1, (u - 1 / 2) ^ 2 * u * (1 - u) = 1 / 120 := by
  have hfun : (fun u : ℝ ↦ (u - 1 / 2) ^ 2 * u * (1 - u)) =
      fun u : ℝ ↦ -u ^ 4 + 2 * u ^ 3 - (5 / 4 : ℝ) * u ^ 2 + (1 / 4 : ℝ) * u := by
    ext u; ring
  rw [hfun,
    intervalIntegral.integral_add
      ((Continuous.intervalIntegrable (by fun_prop) 0 1).sub
        (Continuous.intervalIntegrable (by fun_prop) 0 1))
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_neg, integral_pow, intervalIntegral.integral_const_mul,
    integral_pow, intervalIntegral.integral_const_mul, integral_pow,
    intervalIntegral.integral_const_mul, integral_id]
  norm_num

private lemma stieltjesAuxIntegral_ge_inv_sqrt_diff {k : ℕ} (hk : 15 ≤ k) :
    (1 / 3 : ℝ) * (1 / √(k : ℝ) - 1 / √((k + 1 : ℕ) : ℝ)) ≤ stieltjesAuxIntegral k := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hk15 : (15 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
  rw [hk1_cast]
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  let fAux : ℝ → ℝ := fun u ↦
    exp ((u - 1 / 2) ^ 2 / (4 * (k : ℝ))) * u * (1 - u) / ((k : ℝ) + u) ^ ((3 : ℝ) / 2)
  have hfAux_cont : ContinuousOn fAux (Set.Icc 0 1) := by
    refine (Continuous.continuousOn (by fun_prop)).div
      (ContinuousOn.rpow_const (Continuous.continuousOn (by fun_prop)) ?_) ?_
    · intro u hu; exact Or.inl (by linarith [hu.1] : (k : ℝ) + u ≠ 0)
    · intro u hu; exact (rpow_pos_of_pos (by linarith [hu.1]) _).ne'
  have hint_aux : IntervalIntegrable fAux volume 0 1 :=
    (uIcc_of_le h01 ▸ hfAux_cont).intervalIntegrable
  let g1 : ℝ → ℝ := fun u ↦ u * (1 - u) / ((k : ℝ) + u) ^ ((3 : ℝ) / 2)
  let g2 : ℝ → ℝ := fun u ↦
    ((u - 1 / 2) ^ 2 / (4 * (k : ℝ))) * (u * (1 - u) / ((k : ℝ) + u) ^ ((3 : ℝ) / 2))
  have hg1_cont : ContinuousOn g1 (Set.Icc 0 1) := by
    refine (Continuous.continuousOn (by fun_prop)).div
      (ContinuousOn.rpow_const (Continuous.continuousOn (by fun_prop)) ?_) ?_
    · intro u hu; exact Or.inl (by linarith [hu.1] : (k : ℝ) + u ≠ 0)
    · intro u hu; exact (rpow_pos_of_pos (by linarith [hu.1]) _).ne'
  have hg2_cont : ContinuousOn g2 (Set.Icc 0 1) :=
    (Continuous.continuousOn (by fun_prop)).mul hg1_cont
  have hint_g1 : IntervalIntegrable g1 volume 0 1 :=
    (uIcc_of_le h01 ▸ hg1_cont).intervalIntegrable
  have hint_g2 : IntervalIntegrable g2 volume 0 1 :=
    (uIcc_of_le h01 ▸ hg2_cont).intervalIntegrable
  have hF_ge : (∫ u in (0 : ℝ)..1, g1 u) + (∫ u in (0 : ℝ)..1, g2 u) ≤
      stieltjesAuxIntegral k := by
    rw [stieltjesAuxIntegral_def, ← intervalIntegral.integral_add hint_g1 hint_g2]
    refine intervalIntegral.integral_mono_on h01 (hint_g1.add hint_g2) hint_aux ?_
    intro u hu
    dsimp [g1, g2, fAux]
    have hexp : 1 + (u - 1 / 2) ^ 2 / (4 * (k : ℝ)) ≤
        exp ((u - 1 / 2) ^ 2 / (4 * (k : ℝ))) := by
      linarith [add_one_le_exp ((u - 1 / 2) ^ 2 / (4 * (k : ℝ)))]
    have hbase_nn : 0 ≤ u * (1 - u) / ((k : ℝ) + u) ^ ((3 : ℝ) / 2) :=
      div_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))
        (rpow_nonneg (by linarith [hu.1]) _)
    calc
      u * (1 - u) / ((k : ℝ) + u) ^ ((3 : ℝ) / 2) +
          (u - 1 / 2) ^ 2 / (4 * (k : ℝ)) * (u * (1 - u) / ((k : ℝ) + u) ^ ((3 : ℝ) / 2))
        = (1 + (u - 1 / 2) ^ 2 / (4 * (k : ℝ))) *
            (u * (1 - u) / ((k : ℝ) + u) ^ ((3 : ℝ) / 2)) := by ring
      _ ≤ exp ((u - 1 / 2) ^ 2 / (4 * (k : ℝ))) *
            (u * (1 - u) / ((k : ℝ) + u) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hexp hbase_nn
      _ = exp ((u - 1 / 2) ^ 2 / (4 * (k : ℝ))) * u * (1 - u) /
            ((k : ℝ) + u) ^ ((3 : ℝ) / 2) := by ring
  have hg2_ge : 1 / (480 * (k : ℝ) * ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) ≤
      ∫ u in (0 : ℝ)..1, g2 u := by
    let h2 : ℝ → ℝ := fun u ↦
      (1 / (4 * (k : ℝ) * ((k : ℝ) + 1) ^ ((3 : ℝ) / 2))) * ((u - 1 / 2) ^ 2 * u * (1 - u))
    have hint_h2 : IntervalIntegrable h2 volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1).const_mul _
    have hh2_val : (∫ u in (0 : ℝ)..1, h2 u) =
        1 / (480 * (k : ℝ) * ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
      dsimp [h2]
      rw [intervalIntegral.integral_const_mul, integral_u_sub_half_sq_mul_u_one_sub]
      ring
    rw [← hh2_val]
    refine intervalIntegral.integral_mono_on h01 hint_h2 hint_g2 ?_
    intro u hu
    dsimp [h2, g2]
    have hnum_nn : 0 ≤ (u - 1 / 2) ^ 2 * u * (1 - u) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) hu.1) (sub_nonneg.mpr hu.2)
    have hku_pos : 0 < (k : ℝ) + u := by linarith [hu.1]
    have hden_le : ((k : ℝ) + u) ^ ((3 : ℝ) / 2) ≤ ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) :=
      rpow_le_rpow hku_pos.le (by linarith [hu.2]) (by norm_num)
    have hden_pos : 0 < ((k : ℝ) + u) ^ ((3 : ℝ) / 2) := rpow_pos_of_pos hku_pos _
    calc
      1 / (4 * (k : ℝ) * ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) * ((u - 1 / 2) ^ 2 * u * (1 - u))
        = (1 / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) *
            (((u - 1 / 2) ^ 2 * u * (1 - u)) / (4 * (k : ℝ))) := by ring
      _ ≤ (1 / ((k : ℝ) + u) ^ ((3 : ℝ) / 2)) *
            (((u - 1 / 2) ^ 2 * u * (1 - u)) / (4 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hden_pos hden_le) (by positivity)
      _ = (u - 1 / 2) ^ 2 / (4 * (k : ℝ)) * (u * (1 - u) / ((k : ℝ) + u) ^ ((3 : ℝ) / 2)) := by
          ring
  have hsk : 0 < √(k : ℝ) := sqrt_pos.mpr hk_pos
  have hsk1 : 0 < √((k : ℝ) + 1) := sqrt_pos.mpr (by linarith)
  have hsqk : √(k : ℝ) ^ 2 = (k : ℝ) := sq_sqrt hk_pos.le
  have hsqk1 : √((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := sq_sqrt (by linarith)
  let A : ℝ := (4 * (k : ℝ) + 1) * √((k : ℝ) + 1) + (4 * (k : ℝ) + 3) * √(k : ℝ)
  let B : ℝ := √((k : ℝ) + 1) + √(k : ℝ)
  let D : ℝ := √(k : ℝ) * √((k : ℝ) + 1) * B * A
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hconj1 :
      ((4 * (k : ℝ) + 1) * √((k : ℝ) + 1) - (4 * (k : ℝ) + 3) * √(k : ℝ)) * A = 1 := by
    calc
      ((4 * (k : ℝ) + 1) * √((k : ℝ) + 1) - (4 * (k : ℝ) + 3) * √(k : ℝ)) * A
        = (4 * (k : ℝ) + 1) ^ 2 * √((k : ℝ) + 1) ^ 2 - (4 * (k : ℝ) + 3) ^ 2 * √(k : ℝ) ^ 2 := by
            dsimp [A]; ring
      _ = 1 := by rw [hsqk, hsqk1]; ring
  have hconj2 : (√((k : ℝ) + 1) - √(k : ℝ)) * B = 1 := by
    calc
      (√((k : ℝ) + 1) - √(k : ℝ)) * B = √((k : ℝ) + 1) ^ 2 - √(k : ℝ) ^ 2 := by
        dsimp [B]; ring
      _ = 1 := by rw [hsqk, hsqk1]; ring
  have hg1_val : (∫ u in (0 : ℝ)..1, g1 u) = (4 / 3 : ℝ) / A := by
    dsimp [g1]
    rw [integral_u_mul_one_sub_div_rpow hk1]
    have hA_ne : A ≠ 0 := hA_pos.ne'
    calc
      (4 / 3 : ℝ) * ((4 * (k : ℝ) + 1) * √((k : ℝ) + 1) - (4 * (k : ℝ) + 3) * √(k : ℝ))
        = (4 / 3 : ℝ) *
            (((4 * (k : ℝ) + 1) * √((k : ℝ) + 1) - (4 * (k : ℝ) + 3) * √(k : ℝ)) * A) / A := by
            field_simp [hA_ne]
      _ = (4 / 3 : ℝ) / A := by rw [hconj1, mul_one]
  have hshortfall :
      (1 / 3 : ℝ) * (1 / √(k : ℝ) - 1 / √((k : ℝ) + 1)) - (∫ u in (0 : ℝ)..1, g1 u) =
        1 / (3 * D * B) := by
    rw [hg1_val]
    have hD_ne : D ≠ 0 := hD_pos.ne'
    have hB_ne : B ≠ 0 := hB_pos.ne'
    have hA_ne : A ≠ 0 := hA_pos.ne'
    have hnum_alg : B * (A - 4 * √(k : ℝ) * √((k : ℝ) + 1) * B) = 1 := by
      calc
        B * (A - 4 * √(k : ℝ) * √((k : ℝ) + 1) * B)
          = B * ((4 * (k : ℝ) + 1) * √((k : ℝ) + 1) + (4 * (k : ℝ) + 3) * √(k : ℝ) -
              4 * √(k : ℝ) * √((k : ℝ) + 1) ^ 2 - 4 * √(k : ℝ) ^ 2 * √((k : ℝ) + 1)) := by
              dsimp [A, B]; ring
        _ = B * ((4 * (k : ℝ) + 1) * √((k : ℝ) + 1) + (4 * (k : ℝ) + 3) * √(k : ℝ) -
              4 * √(k : ℝ) * ((k : ℝ) + 1) - 4 * (k : ℝ) * √((k : ℝ) + 1)) := by
              rw [hsqk, hsqk1]
        _ = (√((k : ℝ) + 1) - √(k : ℝ)) * B := by dsimp [B]; ring
        _ = 1 := hconj2
    have hfrac : (√((k : ℝ) + 1) - √(k : ℝ)) / (√(k : ℝ) * √((k : ℝ) + 1)) =
        1 / (√(k : ℝ) * √((k : ℝ) + 1) * B) := by
      rw [← mul_div_mul_right _ _ hB_ne, hconj2]
    calc
      (1 / 3 : ℝ) * (1 / √(k : ℝ) - 1 / √((k : ℝ) + 1)) - (4 / 3 : ℝ) / A
        = (1 / 3 : ℝ) *
            ((1 * √((k : ℝ) + 1) - √(k : ℝ) * 1) / (√(k : ℝ) * √((k : ℝ) + 1))) -
            (4 / 3 : ℝ) / A := by
            rw [div_sub_div 1 1 hsk.ne' hsk1.ne']
      _ = (1 / 3 : ℝ) * (1 / (√(k : ℝ) * √((k : ℝ) + 1) * B)) - (4 / 3 : ℝ) / A := by
            rw [one_mul, mul_one, hfrac]
      _ = (B * (A - 4 * √(k : ℝ) * √((k : ℝ) + 1) * B)) / (3 * D * B) := by
            dsimp [D]
            have h1 : (1 / 3 : ℝ) * (1 / (√(k : ℝ) * √((k : ℝ) + 1) * B)) =
                (B * A) / (3 * (√(k : ℝ) * √((k : ℝ) + 1) * B * A) * B) := by
              have hne : B * A ≠ 0 := by positivity
              rw [one_div_mul_one_div, ← mul_div_mul_left (1 : ℝ) _ hne]
              ring
            have h2 : (4 / 3 : ℝ) / A =
                (B * (4 * √(k : ℝ) * √((k : ℝ) + 1) * B)) /
                  (3 * (√(k : ℝ) * √((k : ℝ) + 1) * B * A) * B) := by
              have hne : √(k : ℝ) * √((k : ℝ) + 1) * B * B ≠ 0 := by positivity
              rw [div_div, ← mul_div_mul_left (4 : ℝ) _ hne]
              ring
            rw [h1, h2, ← sub_div, mul_sub]
      _ = 1 / (3 * D * B) := by rw [hnum_alg]
  have hcomp :
      1 / (3 * D * B) ≤ 1 / (480 * (k : ℝ) * ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hsk_le : √(k : ℝ) ≤ √((k : ℝ) + 1) := sqrt_le_sqrt (by linarith)
    have hB_ge : 2 * √(k : ℝ) ≤ B := by dsimp [B]; linarith
    have hB_ge_one : 1 ≤ B := by
      have hsq1 : (1 : ℝ) ≤ √(k : ℝ) := by
        rw [← sqrt_one]; exact sqrt_le_sqrt (by linarith)
      linarith
    have hA_ge : 8 * (k : ℝ) * √(k : ℝ) ≤ A := by
      dsimp [A]
      have h1 : (4 * (k : ℝ) + 1) * √(k : ℝ) ≤ (4 * (k : ℝ) + 1) * √((k : ℝ) + 1) := by gcongr
      linarith
    have hprod1 : (k : ℝ) ≤ √(k : ℝ) * √((k : ℝ) + 1) := by
      calc
        (k : ℝ) = √(k : ℝ) ^ 2 := hsqk.symm
        _ = √(k : ℝ) * √(k : ℝ) := sq (√(k : ℝ))
        _ ≤ √(k : ℝ) * √((k : ℝ) + 1) := by gcongr
    have hD_ge : 16 * (k : ℝ) ^ 3 ≤ D := by
      calc
        16 * (k : ℝ) ^ 3 = 16 * (k : ℝ) ^ 2 * √(k : ℝ) ^ 2 := by rw [hsqk]; ring
        _ = (k : ℝ) * (2 * √(k : ℝ)) * (8 * (k : ℝ) * √(k : ℝ)) := by ring
        _ ≤ (√(k : ℝ) * √((k : ℝ) + 1)) * B * A := by gcongr
    have hk1_rpow : ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) = ((k : ℝ) + 1) * √((k : ℝ) + 1) := by
      rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, rpow_add (by linarith), rpow_one,
        sqrt_eq_rpow]
    rw [hk1_rpow]
    have hsqrt_ratio : √((k : ℝ) + 1) ≤ 2 * √(k : ℝ) := by
      have hsq_le : √((k : ℝ) + 1) ^ 2 ≤ (2 * √(k : ℝ)) ^ 2 := by
        calc
          √((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := hsqk1
          _ ≤ 4 * (k : ℝ) := by linarith
          _ = (2 * √(k : ℝ)) ^ 2 := by linear_combination -4 * hsqk
      exact le_of_sq_le_sq hsq_le (by positivity)
    have hk1_ratio : (k : ℝ) + 1 ≤ (16 / 15 : ℝ) * (k : ℝ) := by linarith
    have hsk_le_third : √(k : ℝ) ≤ (k : ℝ) / 3 := by
      have hsq_le : √(k : ℝ) ^ 2 ≤ ((k : ℝ) / 3) ^ 2 := by
        rw [hsqk]; nlinarith
      exact le_of_sq_le_sq hsq_le (by positivity)
    calc
      480 * (k : ℝ) * (((k : ℝ) + 1) * √((k : ℝ) + 1))
        ≤ 480 * (k : ℝ) * (((16 / 15 : ℝ) * (k : ℝ)) * (2 * √(k : ℝ))) := by gcongr
      _ = 1024 * (k : ℝ) ^ 2 * √(k : ℝ) := by ring
      _ ≤ 1024 * (k : ℝ) ^ 2 * ((k : ℝ) / 3) := by gcongr
      _ = (1024 / 3 : ℝ) * (k : ℝ) ^ 3 := by ring
      _ ≤ (3 * (16 * (k : ℝ) ^ 3)) * (15 / 2 : ℝ) := by
          have hcoef : (1024 / 3 : ℝ) ≤ 360 := by norm_num
          calc
            (1024 / 3 : ℝ) * (k : ℝ) ^ 3 ≤ 360 * (k : ℝ) ^ 3 := by gcongr
            _ = (3 * (16 * (k : ℝ) ^ 3)) * (15 / 2 : ℝ) := by ring
      _ ≤ (3 * D) * B := by
          have hB_ge_152 : (15 / 2 : ℝ) ≤ B := by
            have hsq : (15 / 2 : ℝ) ^ 2 ≤ (2 * √(k : ℝ)) ^ 2 := by
              calc
                (15 / 2 : ℝ) ^ 2 ≤ 4 * (15 : ℝ) := by norm_num
                _ ≤ 4 * (k : ℝ) := by gcongr
                _ = (2 * √(k : ℝ)) ^ 2 := by linear_combination -4 * hsqk
            exact (le_of_sq_le_sq hsq (by positivity)).trans hB_ge
          gcongr
  linarith

/-! ### 3. Unconditional two-sided bounds for $\varepsilon_n$ -/

/-- Unconditional closed-form lower bound for $\varepsilon_n$ for all $n \ge s \ge 1$
(shifted-midpoint parametric bound retained from `arXiv:2406.12152v2`):
$$\varepsilon_s - \frac{\sqrt{2\pi}\,\underline{\kappa_s}}{3\sqrt{s - 1/2}} +
  \frac{\sqrt{2\pi}\,\underline{\kappa_s}}{3\sqrt{n - 1/2}} \le \varepsilon_n.$$ -/
theorem stieltjesSeqError_lower_bound_gen {s n : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) :
    stieltjesSeqError s - √(2 * π) * stieltjesKappaLower s / (3 * √((s : ℝ) - 1 / 2)) +
      √(2 * π) * stieltjesKappaLower s / (3 * √((n : ℝ) - 1 / 2)) ≤ stieltjesSeqError n := by
  rw [stieltjesSeqError_eq_sub_sum hs hsn]
  have hsqrt_pos : 0 < √(2 * π) := sqrt_pos.mpr (by positivity)
  have hkap_pos : 0 < stieltjesKappaLower s := by
    rw [stieltjesKappaLower_def]; exact exp_pos _
  have hsum_le :
      (∑ k ∈ Finset.Ico s n, stieltjesPartialSeqError (k + 1)) ≤
        √(2 * π) * stieltjesKappaLower s / 3 *
          (1 / √((s : ℝ) - 1 / 2) - 1 / √((n : ℝ) - 1 / 2)) := by
    calc
      (∑ k ∈ Finset.Ico s n, stieltjesPartialSeqError (k + 1))
        ≤ ∑ k ∈ Finset.Ico s n,
            √(2 * π) * stieltjesKappaLower s / 3 *
              (1 / √((k : ℝ) - 1 / 2) - 1 / √((k : ℝ) + 1 / 2)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hsk : s ≤ k := (Finset.mem_Ico.mp hk).1
          have hk1 : 1 ≤ k := hs.trans hsk
          have hΔ := (stieltjesPartialSeqError_succ_simple_bounds hk1).2
          have hkap_le : exp (1 / (12 * (k : ℝ))) ≤ stieltjesKappaLower s := by
            rw [← stieltjesKappaLower_def]
            exact stieltjesKappaLower_anti hs hk1 hsk
          have hinv := inv_two_rpow_le_inv_sqrt_half_sub hk1
          have hk_rpow_pos : 0 < (k : ℝ) ^ ((3 : ℝ) / 2) :=
            rpow_pos_of_pos (Nat.cast_pos.mpr hk1) _
          calc
            stieltjesPartialSeqError (k + 1)
              ≤ √(2 * π) * exp (1 / (12 * (k : ℝ))) / (6 * (k : ℝ) ^ ((3 : ℝ) / 2)) := hΔ
            _ = (√(2 * π) * exp (1 / (12 * (k : ℝ))) / 3) *
                  (1 / (2 * (k : ℝ) ^ ((3 : ℝ) / 2))) := by ring
            _ ≤ (√(2 * π) * stieltjesKappaLower s / 3) *
                  (1 / √((k : ℝ) - 1 / 2) - 1 / √((k : ℝ) + 1 / 2)) :=
                mul_le_mul
                  (div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hkap_le hsqrt_pos.le) (by norm_num))
                  hinv (by positivity)
                  (div_nonneg (mul_nonneg hsqrt_pos.le hkap_pos.le) (by norm_num))
      _ = √(2 * π) * stieltjesKappaLower s / 3 *
            ∑ k ∈ Finset.Ico s n, (1 / √((k : ℝ) - 1 / 2) - 1 / √((k : ℝ) + 1 / 2)) := by
          rw [Finset.mul_sum]
      _ = √(2 * π) * stieltjesKappaLower s / 3 *
            (1 / √((s : ℝ) - 1 / 2) - 1 / √((n : ℝ) - 1 / 2)) := by
          rw [sum_Ico_inv_sqrt_half_sub hsn]
  have hlin :
      √(2 * π) * stieltjesKappaLower s / 3 *
          (1 / √((s : ℝ) - 1 / 2) - 1 / √((n : ℝ) - 1 / 2)) =
        √(2 * π) * stieltjesKappaLower s / (3 * √((s : ℝ) - 1 / 2)) -
          √(2 * π) * stieltjesKappaLower s / (3 * √((n : ℝ) - 1 / 2)) := by ring
  linarith

/-- Unconditional closed-form upper bound for $\varepsilon_n$ for all $n \ge s \ge 15$:
$$\varepsilon_n \le \varepsilon_s - \frac{\sqrt{2\pi}\,\overline{\kappa_s}}{3\sqrt{s}} +
  \frac{\sqrt{2\pi}\,\overline{\kappa_s}}{3\sqrt{n}}.$$ -/
theorem stieltjesSeqError_upper_bound_gen {s n : ℕ} (hs : 15 ≤ s) (hsn : s ≤ n) :
    stieltjesSeqError n ≤
      stieltjesSeqError s - √(2 * π) * stieltjesKappaUpper s / (3 * √(s : ℝ)) +
        √(2 * π) * stieltjesKappaUpper s / (3 * √(n : ℝ)) := by
  have hs1 : 1 ≤ s := Nat.le_trans (by norm_num) hs
  rw [stieltjesSeqError_eq_sub_sum hs1 hsn]
  have hsqrt_pos : 0 < √(2 * π) := sqrt_pos.mpr (by positivity)
  have hkap_pos : 0 < stieltjesKappaUpper s := by
    rw [stieltjesKappaUpper_def]; exact exp_pos _
  have hsum_ge :
      √(2 * π) * stieltjesKappaUpper s / 3 * (1 / √(s : ℝ) - 1 / √(n : ℝ)) ≤
        ∑ k ∈ Finset.Ico s n, stieltjesPartialSeqError (k + 1) := by
    calc
      √(2 * π) * stieltjesKappaUpper s / 3 * (1 / √(s : ℝ) - 1 / √(n : ℝ))
        = √(2 * π) * stieltjesKappaUpper s / 3 *
            ∑ k ∈ Finset.Ico s n, (1 / √(k : ℝ) - 1 / √((k + 1 : ℕ) : ℝ)) := by
          rw [sum_Ico_inv_sqrt_sub hsn]
      _ = ∑ k ∈ Finset.Ico s n,
            √(2 * π) * stieltjesKappaUpper s / 3 *
              (1 / √(k : ℝ) - 1 / √((k + 1 : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.Ico s n, stieltjesPartialSeqError (k + 1) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hsk : s ≤ k := (Finset.mem_Ico.mp hk).1
          have hk15 : 15 ≤ k := hs.trans hsk
          have hk1 : 1 ≤ k := Nat.le_trans (by norm_num) hk15
          have hΔ := (stieltjesPartialSeqError_succ_aux_bounds hk1).1
          have hF := stieltjesAuxIntegral_ge_inv_sqrt_diff hk15
          have hkap_le : stieltjesKappaUpper s ≤ stieltjesKappaUpper k :=
            stieltjesKappaUpper_mono hs1 hk1 hsk
          have hkapk_nn : 0 ≤ stieltjesKappaUpper k := by
            rw [stieltjesKappaUpper_def]; exact (exp_pos _).le
          have hdiff_nn : 0 ≤ 1 / √(k : ℝ) - 1 / √((k + 1 : ℕ) : ℝ) := by
            refine sub_nonneg.mpr (one_div_le_one_div_of_le (sqrt_pos.mpr (by positivity)) ?_)
            exact sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
          calc
            √(2 * π) * stieltjesKappaUpper s / 3 *
                (1 / √(k : ℝ) - 1 / √((k + 1 : ℕ) : ℝ))
              ≤ √(2 * π) * stieltjesKappaUpper k / 3 *
                  (1 / √(k : ℝ) - 1 / √((k + 1 : ℕ) : ℝ)) := by gcongr
            _ = √(2 * π) * stieltjesKappaUpper k *
                  ((1 / 3 : ℝ) * (1 / √(k : ℝ) - 1 / √((k + 1 : ℕ) : ℝ))) := by ring
            _ ≤ √(2 * π) * stieltjesKappaUpper k * stieltjesAuxIntegral k :=
                mul_le_mul_of_nonneg_left hF (mul_nonneg hsqrt_pos.le hkapk_nn)
            _ ≤ stieltjesPartialSeqError (k + 1) := by
                  rw [stieltjesKappaUpper_def]
                  exact hΔ
  have hlin :
      √(2 * π) * stieltjesKappaUpper s / 3 * (1 / √(s : ℝ) - 1 / √(n : ℝ)) =
        √(2 * π) * stieltjesKappaUpper s / (3 * √(s : ℝ)) -
          √(2 * π) * stieltjesKappaUpper s / (3 * √(n : ℝ)) := by ring
  linarith

/-- Unconditional two-sided closed-form bounds for $\varepsilon_n$ for all $n \ge s \ge 15$. -/
theorem stieltjesSeqError_two_sided_bounds {s n : ℕ} (hs : 15 ≤ s) (hsn : s ≤ n) :
    stieltjesSeqError s - √(2 * π) * stieltjesKappaLower s / (3 * √((s : ℝ) - 1 / 2)) +
        √(2 * π) * stieltjesKappaLower s / (3 * √((n : ℝ) - 1 / 2)) ≤ stieltjesSeqError n ∧
      stieltjesSeqError n ≤
        stieltjesSeqError s - √(2 * π) * stieltjesKappaUpper s / (3 * √(s : ℝ)) +
          √(2 * π) * stieltjesKappaUpper s / (3 * √(n : ℝ)) :=
  ⟨stieltjesSeqError_lower_bound_gen (Nat.le_trans (by norm_num) hs) hsn,
   stieltjesSeqError_upper_bound_gen hs hsn⟩

/-! ### 4. Positivity of $\varepsilon(x)$ -/

/-- Unconditional strict positivity $\varepsilon(x) > 0$ for all $x \ge e$
(`section2.tex` `\label{thm:sv_main}`). -/
theorem stieltjesApproxError_pos {x : ℝ} (hx : exp 1 ≤ x) : 0 < stieltjesApproxError x :=
  (stieltjesSeqError_pos (Nat.succ_pos _)).trans (stieltjesApproxError_mem_Ioc_seq hx).1

/-- Strict positivity $\varepsilon(x) > 0$ on $[e, e^{1000}]$. -/
theorem stieltjesApproxError_pos_Icc_exp_thousand {x : ℝ}
    (hx : x ∈ Set.Icc (exp 1) (exp 1000)) : 0 < stieltjesApproxError x :=
  stieltjesApproxError_pos hx.1

end

end Papers.arxiv_2406_12152
