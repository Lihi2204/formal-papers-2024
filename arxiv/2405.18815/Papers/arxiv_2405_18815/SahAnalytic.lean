module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dev Chheda, Ram Goel, Eddie Qiao, "Number
   of Independent Sets in Regular and Irregular Graphs: A 31 Year Journey", arXiv:2405.18815
   (v1), https://arxiv.org/abs/2405.18815. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytic and Calculus Inequalities for Sah–Sawhney–Stoner–Zhao Bounds

Analytic, calculus, integral, and weighted AM-GM / two-term Hölder lemmas supporting both the
lower-bound vertex recursion (`sahPhi`) and the upper-bound local edge recursion (`F_edge`) in
`arXiv:2405.18815v1`.

## Main declarations

- **Lower-bound vertex factor**: `sahPhi`, `sahPhi_strictAntiOn`, `sahPhi_ratio_strictAntiOn`,
  `sahPhi_step_lt`, `sahPhi_step_le`, `sahPhi_neighborhood_prod_le`,
  `sahPhi_neighborhood_prod_lt`.
- **Weighted AM-GM**: `weighted_am_gm_finset`, `weighted_am_gm_finset_eq_iff`.
- **Upper-bound edge factor**: `F_edge`, `q_neg`, `log_F_edge_strict_submod`,
  `F_edge_ratio_strictMono_right`, `F_edge_ratio_le_right`, `F_edge_ratio_strictMono_left`,
  `F_edge_ratio_le_left`.
- **Local edge inequalities**: `rminus_eliminating_lt`, `rminus_eliminating_le`,
  `holder_kernel_strict_gt`, `edge_local_ineq_eq`, `edge_local_ineq_lt`,
  `edge_local_ineq_le`, `edge_local_ineq_eq_one_iff`.

## Source correspondence

- `main.tex:384-449, 461-484`: analytic inequalities behind the local upper-bound and
  lower-bound recursions for the hard-core partition function $P_G(\lambda)$ and $P_G(\lambda,\mu)$.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2405_18815

/-! ### 1. Lower-Bound Vertex Factor `sahPhi` -/

section SahLowerAnalytic

/-- Lower-bound vertex factor $\phi_\lambda(x) = (1 + x\lambda)^{1/x}$. -/
noncomputable def sahPhi (lam x : ℝ) : ℝ :=
  (1 + x * lam) ^ (1 / x)

lemma sahPhi_def (lam x : ℝ) : sahPhi lam x = (1 + x * lam) ^ (1 / x) := by rfl

lemma sahPhi_pos {lam x : ℝ} (hlam : 0 ≤ lam) (hx : 0 ≤ x) : 0 < sahPhi lam x := by
  rw [sahPhi_def]
  exact Real.rpow_pos_of_pos (by linarith [mul_nonneg hx hlam]) _

private lemma sahPhi_nat_pow {lam : ℝ} (hlam : 0 ≤ lam) {d : ℕ} (hd : 0 < d) :
    sahPhi lam d ^ d = 1 + (d : ℝ) * lam := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [sahPhi_def, ← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity),
    one_div_mul_cancel hd0, Real.rpow_one]

private noncomputable def sahLogPhi (lam t : ℝ) : ℝ :=
  Real.log (1 + t * lam) / t

private noncomputable def sahL (lam t : ℝ) : ℝ :=
  (Real.log (1 + t * lam) - t * lam / (1 + t * lam)) / t ^ 2

private lemma sahLogPhi_eq {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) :
    Real.log (sahPhi lam t) = sahLogPhi lam t := by
  rw [sahPhi_def, Real.log_rpow (by linarith [mul_nonneg ht.le hlam]), sahLogPhi,
    one_div_mul_eq_div]

private lemma hasDerivAt_sahLogPhi {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    HasDerivAt (sahLogPhi lam) (-sahL lam t) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x * lam) lam t := by
    simpa using ((hasDerivAt_id t).mul_const lam).const_add 1
  have h3 := (h1.log (by positivity)).fun_div (hasDerivAt_id t) ht.ne'
  exact h3.congr_deriv (by
    change (lam / (1 + t * lam) * id t - Real.log (1 + t * lam) * 1) / id t ^ 2 =
      -((Real.log (1 + t * lam) - t * lam / (1 + t * lam)) / t ^ 2)
    simp only [id_eq]; field_simp; ring)

private lemma log_one_add_gt_div {u : ℝ} (hu : 0 < u) : u / (1 + u) < Real.log (1 + u) := by
  have h := Real.log_lt_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + u))
    (ne_of_lt ((inv_lt_one_iff₀).mpr (Or.inr (by linarith))))
  rw [Real.log_inv] at h
  have hid : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp; ring
  linarith

private lemma sahL_eq_integral {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    (1 + t * lam) * sahL lam t =
      lam ^ 2 * ∫ y in (0 : ℝ)..1, (1 - y) / (1 + t * lam * y) := by
  set u : ℝ := t * lam
  have hu : 0 < u := mul_pos ht hlam
  let F : ℝ → ℝ := fun y ↦ ((1 + u) * Real.log (1 + u * y) - u * y) / u ^ 2
  have hF : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - y) / (1 + u * y)) y := fun y hy ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hy
    have hne : 1 + u * y ≠ 0 := (by linarith [mul_nonneg hu.le hy.1] : 0 < 1 + u * y).ne'
    have hne' : 1 + y * u ≠ 0 := by rw [mul_comm]; exact hne
    have hlin : HasDerivAt (fun z : ℝ ↦ 1 + u * z) u y := by
      simpa using ((hasDerivAt_id y).const_mul u).const_add 1
    have hnum := ((hlin.log hne).const_mul (1 + u)).fun_sub
      (by simpa using (hasDerivAt_id y).const_mul u)
    exact (hnum.div_const (u ^ 2)).congr_deriv (by field_simp [hu.ne', hne, hne']; ring)
  have hcont : ContinuousOn (fun y : ℝ ↦ (1 - y) / (1 + u * y)) (Set.Icc 0 1) :=
    ContinuousOn.div (continuousOn_const.sub continuousOn_id)
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      fun y hy ↦ (by linarith [mul_nonneg hu.le hy.1] : 0 < 1 + u * y).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (hcont.intervalIntegrable_of_Icc zero_le_one)
  have hF0 : F 0 = 0 := by simp [F]
  rw [hftc, hF0, sub_zero]
  simp only [F, mul_one, sahL, u]
  field_simp

private lemma sahL_pos {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) : 0 < sahL lam t := by
  rw [sahL]
  exact div_pos (sub_pos.mpr (log_one_add_gt_div (mul_pos ht hlam))) (sq_pos_of_pos ht)

private lemma sahL_mul_strictAnti {lam t₁ t₂ : ℝ} (hlam : 0 < lam) (ht₁ : 0 < t₁)
    (ht : t₁ < t₂) :
    (1 + t₂ * lam) * sahL lam t₂ < (1 + t₁ * lam) * sahL lam t₁ := by
  have ht₂ : 0 < t₂ := ht₁.trans ht
  rw [sahL_eq_integral hlam ht₁, sahL_eq_integral hlam ht₂]
  refine mul_lt_mul_of_pos_left ?_ (sq_pos_of_pos hlam)
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (ContinuousOn.div (continuousOn_const.sub continuousOn_id)
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun y hy ↦ by
        have := hy.1; positivity)
    (ContinuousOn.div (continuousOn_const.sub continuousOn_id)
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun y hy ↦ by
        have := hy.1; positivity)
    (fun y hy ↦ by
      have hy0 : 0 < y := hy.1
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hy.2) (by positivity) (by gcongr))
    ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩,
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by gcongr)⟩

private lemma continuousOn_sahL {lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (sahL lam) (Set.Ioi 0) :=
  ContinuousOn.div (ContinuousOn.sub (ContinuousOn.log
    (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
    fun t ht ↦ (by have : 0 < t := ht; positivity : 0 < 1 + t * lam).ne')
    (ContinuousOn.div (continuousOn_id.mul continuousOn_const)
      (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      fun t ht ↦ (by have : 0 < t := ht; positivity : 0 < 1 + t * lam).ne'))
    (continuousOn_pow 2) fun t ht ↦ pow_ne_zero 2 (by have : 0 < t := ht; exact this.ne')

/-- For $\lambda > 0$, $x \mapsto (1 + x\lambda)^{1/x}$ is strictly decreasing on $(0, \infty)$. -/
lemma sahPhi_strictAntiOn {lam : ℝ} (hlam : 0 < lam) :
    StrictAntiOn (sahPhi lam) (Set.Ioi 0) := by
  have hlog : StrictAntiOn (sahLogPhi lam) (Set.Ioi 0) :=
    strictAntiOn_of_hasDerivWithinAt_neg (f' := fun t ↦ -sahL lam t)
      (convex_Ioi (0 : ℝ))
      (fun t ht ↦ (hasDerivAt_sahLogPhi hlam ht).continuousAt.continuousWithinAt)
      (by rw [interior_Ioi]; exact fun t ht ↦ (hasDerivAt_sahLogPhi hlam ht).hasDerivWithinAt)
      (by rw [interior_Ioi]; exact fun t ht ↦ neg_lt_zero.mpr (sahL_pos hlam ht))
  intro x hx y hy hxy
  rw [← Real.log_lt_log_iff (sahPhi_pos hlam.le (le_of_lt hy))
      (sahPhi_pos hlam.le (le_of_lt hx)),
    sahLogPhi_eq hlam.le hx, sahLogPhi_eq hlam.le hy]
  exact hlog hx hy hxy

/-- For $\lambda > 0$, $t \mapsto \phi_\lambda(t) / \phi_\lambda(t + 1)$ is strictly decreasing on
$(0, \infty)$. -/
lemma sahPhi_ratio_strictAntiOn {lam : ℝ} (hlam : 0 < lam) :
    StrictAntiOn (fun t ↦ sahPhi lam t / sahPhi lam (t + 1)) (Set.Ioi 0) := by
  let f : ℝ → ℝ := fun t ↦ sahLogPhi lam t - sahLogPhi lam (t + 1)
  have hf_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt f (-(sahL lam t - sahL lam (t + 1))) t := fun t ht ↦ by
    have ht1 : 0 < t + 1 := by linarith [show (0 : ℝ) < t from ht]
    have h2 : HasDerivAt (fun x ↦ sahLogPhi lam (x + 1)) (-sahL lam (t + 1)) t := by
      have hc := (hasDerivAt_sahLogPhi hlam ht1).comp t ((hasDerivAt_id t).add_const 1)
      change HasDerivAt (fun x ↦ sahLogPhi lam (x + 1)) (-sahL lam (t + 1) * 1) t at hc
      rwa [mul_one] at hc
    exact ((hasDerivAt_sahLogPhi hlam ht).fun_sub h2).congr_deriv (by ring)
  have hf_neg : ∀ t ∈ Set.Ioi (0 : ℝ), -(sahL lam t - sahL lam (t + 1)) < 0 := fun t ht ↦ by
    have hmul := sahL_mul_strictAnti hlam ht (lt_add_one t)
    have hL1 : 0 < sahL lam (t + 1) := sahL_pos hlam (by linarith [show (0 : ℝ) < t from ht])
    have hden : 0 < 1 + t * lam := by linarith [mul_pos ht hlam]
    have h12 : (1 + t * lam) * sahL lam (t + 1) < (1 + (t + 1) * lam) * sahL lam (t + 1) := by
      gcongr; linarith
    linarith [lt_of_mul_lt_mul_left (h12.trans hmul) hden.le]
  have hf_anti : StrictAntiOn f (Set.Ioi 0) :=
    strictAntiOn_of_hasDerivWithinAt_neg
      (f' := fun t ↦ -(sahL lam t - sahL lam (t + 1))) (convex_Ioi (0 : ℝ))
      (fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt)
      (by rw [interior_Ioi]; exact fun t ht ↦ (hf_deriv t ht).hasDerivWithinAt)
      (by rw [interior_Ioi]; exact hf_neg)
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hx1 : 0 < x + 1 := by linarith
  have hy1 : 0 < y + 1 := by linarith
  rw [← Real.log_lt_log_iff
      (div_pos (sahPhi_pos hlam.le hy0.le) (sahPhi_pos hlam.le hy1.le))
      (div_pos (sahPhi_pos hlam.le hx0.le) (sahPhi_pos hlam.le hx1.le)),
    Real.log_div (sahPhi_pos hlam.le hy0.le).ne' (sahPhi_pos hlam.le hy1.le).ne',
    Real.log_div (sahPhi_pos hlam.le hx0.le).ne' (sahPhi_pos hlam.le hx1.le).ne',
    sahLogPhi_eq hlam.le hx0, sahLogPhi_eq hlam.le hx1,
    sahLogPhi_eq hlam.le hy0, sahLogPhi_eq hlam.le hy1]
  exact hf_anti hx hy hxy

/-- Strict single-vertex lower-bound comparison step for `1 ≤ x < d` and `0 < lam`. -/
lemma sahPhi_step_lt {lam : ℝ} (hlam : 0 < lam) {x d : ℕ} (hx : 1 ≤ x) (hxd : x < d) :
    sahPhi lam ((d : ℝ) + 1) ^ d * sahPhi lam ((x : ℝ) + 1) <
      sahPhi lam x * sahPhi lam d ^ (d - 1) + lam := by
  have hx' : (0 : ℝ) < x := Nat.cast_pos.mpr hx
  have hxd' : (x : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hxd
  have hd : 0 < d := by omega
  set c : ℝ := (1 + ((d : ℝ) + 1) * lam) / (1 + (d : ℝ) * lam)
  have hc_gt : 1 < c := (one_lt_div (by positivity)).mpr (by linarith)
  have hL_ineq : ∀ t ∈ Set.Icc (x : ℝ) d, c * sahL lam (t + 1) < sahL lam t := fun t ht ↦ by
    have ht0 : 0 < t := lt_of_lt_of_le hx' ht.1
    have hmul := sahL_mul_strictAnti hlam ht0 (lt_add_one t)
    have hL1 : 0 < sahL lam (t + 1) := sahL_pos hlam (by linarith)
    have htd : 1 + t * lam ≤ 1 + (d : ℝ) * lam := by gcongr; exact ht.2
    have hratio : c ≤ (1 + (t + 1) * lam) / (1 + t * lam) := by
      have h1 : c = 1 + lam / (1 + (d : ℝ) * lam) := by simp only [c]; field_simp; ring
      have h2 : (1 + (t + 1) * lam) / (1 + t * lam) = 1 + lam / (1 + t * lam) := by
        field_simp; ring
      rw [h1, h2]; gcongr
    have h2 : ((1 + (t + 1) * lam) / (1 + t * lam)) * sahL lam (t + 1) < sahL lam t := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith
    exact (mul_le_mul_of_nonneg_right hratio hL1.le).trans_lt h2
  have hcontL : ContinuousOn (sahL lam) (Set.Icc (x : ℝ) d) :=
    (continuousOn_sahL hlam).mono fun t ht ↦ lt_of_lt_of_le hx' ht.1
  have hcontL1 : ContinuousOn (fun t ↦ c * sahL lam (t + 1)) (Set.Icc (x : ℝ) d) :=
    continuousOn_const.mul ((continuousOn_sahL hlam).comp
      (continuousOn_id.add continuousOn_const) fun t ht ↦
        Set.mem_Ioi.mpr (by have := ht.1; linarith))
  have hint_lt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hxd' hcontL1 hcontL (fun t ht ↦ (hL_ineq t (Set.Ioc_subset_Icc_self ht)).le)
    ⟨x, Set.left_mem_Icc.mpr hxd'.le, hL_ineq x (Set.left_mem_Icc.mpr hxd'.le)⟩
  have hftc1 : ∫ t in (x : ℝ)..d, sahL lam t =
      Real.log (sahPhi lam x) - Real.log (sahPhi lam d) := by
    have hder : ∀ t ∈ Set.uIcc (x : ℝ) d, HasDerivAt (fun t ↦ -sahLogPhi lam t) (sahL lam t) t :=
      fun t ht ↦ by
        rw [Set.uIcc_of_le hxd'.le] at ht
        simpa using (hasDerivAt_sahLogPhi hlam (lt_of_lt_of_le hx' ht.1)).fun_neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        (hcontL.intervalIntegrable_of_Icc hxd'.le),
      sahLogPhi_eq hlam.le hx', sahLogPhi_eq hlam.le (hx'.trans hxd')]
    ring
  have hftc2 : ∫ t in (x : ℝ)..d, c * sahL lam (t + 1) =
      c * (Real.log (sahPhi lam ((x : ℝ) + 1)) - Real.log (sahPhi lam ((d : ℝ) + 1))) := by
    have hder : ∀ t ∈ Set.uIcc (x : ℝ) d,
        HasDerivAt (fun t ↦ -c * sahLogPhi lam (t + 1)) (c * sahL lam (t + 1)) t :=
      fun t ht ↦ by
        rw [Set.uIcc_of_le hxd'.le] at ht
        have ht0 : 0 < t := lt_of_lt_of_le hx' ht.1
        have ht1 : 0 < t + 1 := by linarith
        have h1 : HasDerivAt (fun z ↦ sahLogPhi lam (z + 1)) (-sahL lam (t + 1)) t := by
          have hc := (hasDerivAt_sahLogPhi hlam ht1).comp t ((hasDerivAt_id t).add_const 1)
          change HasDerivAt (fun z ↦ sahLogPhi lam (z + 1)) (-sahL lam (t + 1) * 1) t at hc
          rwa [mul_one] at hc
        exact (h1.const_mul (-c)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        (hcontL1.intervalIntegrable_of_Icc hxd'.le),
      sahLogPhi_eq hlam.le (by linarith), sahLogPhi_eq hlam.le (by linarith)]
    ring
  rw [hftc1, hftc2] at hint_lt
  set u : ℝ := sahPhi lam ((x : ℝ) + 1) / sahPhi lam ((d : ℝ) + 1)
  have hu_gt : 1 < u := (one_lt_div (sahPhi_pos hlam.le (by linarith))).mpr
    (sahPhi_strictAntiOn hlam (by linarith : (0 : ℝ) < x + 1)
      (by linarith : (0 : ℝ) < d + 1) (by linarith))
  have hpow_lt : u ^ c < sahPhi lam x / sahPhi lam d := by
    rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos (zero_lt_one.trans hu_gt) _)
        (div_pos (sahPhi_pos hlam.le hx'.le) (sahPhi_pos hlam.le (hx'.trans hxd').le)),
      Real.log_rpow (zero_lt_one.trans hu_gt),
      Real.log_div (sahPhi_pos hlam.le (by linarith)).ne' (sahPhi_pos hlam.le (by linarith)).ne',
      Real.log_div (sahPhi_pos hlam.le hx'.le).ne' (sahPhi_pos hlam.le (hx'.trans hxd').le).ne']
    exact hint_lt
  have hbern : 1 + c * (u - 1) ≤ u ^ c := by
    simpa [add_sub_cancel] using
      one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ u - 1) hc_gt.le
  have hdiv_lt : c * u < sahPhi lam x / sahPhi lam d + lam / (1 + (d : ℝ) * lam) := by
    have hcm : lam / (1 + (d : ℝ) * lam) = c - 1 := by simp only [c]; field_simp; ring
    linarith [hbern.trans_lt hpow_lt]
  have hd_pow : sahPhi lam d ^ d = 1 + (d : ℝ) * lam := sahPhi_nat_pow hlam.le hd
  have hd1_pow : sahPhi lam ((d : ℝ) + 1) ^ (d + 1) = 1 + ((d : ℝ) + 1) * lam := by
    simpa [Nat.cast_add, Nat.cast_one] using sahPhi_nat_pow hlam.le (Nat.succ_pos d)
  have hmul_lt := mul_lt_mul_of_pos_right hdiv_lt (by positivity : 0 < 1 + (d : ℝ) * lam)
  have hLHS : c * u * (1 + (d : ℝ) * lam) =
      sahPhi lam ((d : ℝ) + 1) ^ d * sahPhi lam ((x : ℝ) + 1) := by
    have hphi_d1 : sahPhi lam ((d : ℝ) + 1) ≠ 0 := (sahPhi_pos hlam.le (by linarith)).ne'
    have hd_pos : 0 < 1 + (d : ℝ) * lam := by positivity
    calc
      c * u * (1 + (d : ℝ) * lam) = (1 + ((d : ℝ) + 1) * lam) *
          (sahPhi lam ((x : ℝ) + 1) / sahPhi lam ((d : ℝ) + 1)) := by
        simp only [c, u]; field_simp
      _ = sahPhi lam ((d : ℝ) + 1) ^ (d + 1) *
          (sahPhi lam ((x : ℝ) + 1) / sahPhi lam ((d : ℝ) + 1)) := by rw [hd1_pow]
      _ = sahPhi lam ((d : ℝ) + 1) ^ d * sahPhi lam ((x : ℝ) + 1) := by
        rw [pow_succ]; field_simp
  have hRHS : (sahPhi lam x / sahPhi lam d + lam / (1 + (d : ℝ) * lam)) * (1 + (d : ℝ) * lam) =
      sahPhi lam x * sahPhi lam d ^ (d - 1) + lam := by
    have hd_pos : 0 < 1 + (d : ℝ) * lam := by positivity
    have hphi_d : sahPhi lam d ≠ 0 := (sahPhi_pos hlam.le (by positivity)).ne'
    have hd_split : sahPhi lam d ^ d = sahPhi lam d * sahPhi lam d ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd]
    calc
      (sahPhi lam x / sahPhi lam d + lam / (1 + (d : ℝ) * lam)) * (1 + (d : ℝ) * lam)
        = (sahPhi lam x / sahPhi lam d) * sahPhi lam d ^ d + lam := by
          rw [add_mul, hd_pow, div_mul_cancel₀ _ hd_pos.ne']
      _ = sahPhi lam x * sahPhi lam d ^ (d - 1) + lam := by rw [hd_split]; field_simp
  linarith

/-- Non-strict single-vertex lower-bound comparison step for `1 ≤ x ≤ d` and `0 < lam`. -/
lemma sahPhi_step_le {lam : ℝ} (hlam : 0 < lam) {x d : ℕ} (hx : 1 ≤ x) (hxd : x ≤ d) :
    sahPhi lam ((d : ℝ) + 1) ^ d * sahPhi lam ((x : ℝ) + 1) ≤
      sahPhi lam x * sahPhi lam d ^ (d - 1) + lam := by
  rcases eq_or_lt_of_le hxd with rfl | hlt
  · have h1 : sahPhi lam ((x : ℝ) + 1) ^ x * sahPhi lam ((x : ℝ) + 1) =
        1 + ((x : ℝ) + 1) * lam := by
      rw [← pow_succ]
      simpa [Nat.cast_add, Nat.cast_one] using sahPhi_nat_pow hlam.le (Nat.succ_pos x)
    have h2 : sahPhi lam x * sahPhi lam x ^ (x - 1) = 1 + (x : ℝ) * lam := by
      rw [← pow_succ', Nat.sub_add_cancel hx]
      exact sahPhi_nat_pow hlam.le hx
    rw [h1, h2]; linarith
  · exact (sahPhi_step_lt hlam hx hlt).le

private lemma sahPhi_neighborhood_prod_aux {ι : Type*} {lam : ℝ} (hlam : 0 < lam)
    (s : Finset ι) {d : ℕ} (hs : s.card = d) (hd : 0 < d) (deg : ι → ℕ)
    (hdeg1 : ∀ i ∈ s, 1 ≤ deg i) (hdegd : ∀ i ∈ s, deg i ≤ d) :
    sahPhi lam ((d : ℝ) + 1) * ∏ i ∈ s, sahPhi lam ((deg i : ℝ) + 1) ≤
      (∏ i ∈ s, sahPhi lam (deg i)) + lam ∧
    ((∃ i ∈ s, deg i < d) →
      sahPhi lam ((d : ℝ) + 1) * ∏ i ∈ s, sahPhi lam ((deg i : ℝ) + 1) <
        (∏ i ∈ s, sahPhi lam (deg i)) + lam) := by
  classical
  suffices H : ∀ t : Finset ι, t ⊆ s →
      sahPhi lam ((d : ℝ) + 1) *
          ∏ i ∈ s, sahPhi lam (((if i ∈ t then deg i else d : ℕ) : ℝ) + 1) ≤
        (∏ i ∈ s, sahPhi lam (if i ∈ t then deg i else d : ℕ)) + lam ∧
      ((∃ i ∈ t, deg i < d) →
        sahPhi lam ((d : ℝ) + 1) *
            ∏ i ∈ s, sahPhi lam (((if i ∈ t then deg i else d : ℕ) : ℝ) + 1) <
          (∏ i ∈ s, sahPhi lam (if i ∈ t then deg i else d : ℕ)) + lam) by
    have hS := H s Finset.Subset.rfl
    have h1 : ∏ i ∈ s, sahPhi lam (if i ∈ s then deg i else d : ℕ) = ∏ i ∈ s, sahPhi lam (deg i) :=
      Finset.prod_congr rfl fun i hi ↦ by simp [hi]
    have h2 : ∏ i ∈ s, sahPhi lam (((if i ∈ s then deg i else d : ℕ) : ℝ) + 1) =
        ∏ i ∈ s, sahPhi lam ((deg i : ℝ) + 1) :=
      Finset.prod_congr rfl fun i hi ↦ by simp [hi]
    rwa [h1, h2] at hS
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.prod_const, hs, ← pow_succ']
    have h1 := sahPhi_nat_pow hlam.le hd
    have h2 : sahPhi lam ((d : ℝ) + 1) ^ (d + 1) = 1 + ((d : ℝ) + 1) * lam := by
      simpa [Nat.cast_add, Nat.cast_one] using sahPhi_nat_pow hlam.le (Nat.succ_pos d)
    exact ⟨le_of_eq (by linarith), fun ⟨_, hi, _⟩ ↦ by simp at hi⟩
  | @insert k t hkt ih =>
    intro hsub
    have hk_s : k ∈ s := hsub (Finset.mem_insert_self k t)
    obtain ⟨ih_le, ih_lt⟩ := ih (Finset.Subset.trans (Finset.subset_insert k t) hsub)
    let f : ι → ℕ := fun i ↦ if i ∈ t then deg i else d
    let f' : ι → ℕ := fun i ↦ if i ∈ insert k t then deg i else d
    let P : ℝ := ∏ i ∈ s.erase k, sahPhi lam (f i)
    let Q : ℝ := ∏ i ∈ s.erase k, sahPhi lam ((f i : ℝ) + 1)
    have hP_eq : ∏ i ∈ s.erase k, sahPhi lam (f' i) = P :=
      Finset.prod_congr rfl fun i hi ↦ by
        simp only [f, f', Finset.mem_insert, (Finset.mem_erase.mp hi).1, false_or]
    have hQ_eq : ∏ i ∈ s.erase k, sahPhi lam ((f' i : ℝ) + 1) = Q :=
      Finset.prod_congr rfl fun i hi ↦ by
        simp only [f, f', Finset.mem_insert, (Finset.mem_erase.mp hi).1, false_or]
    have hL_t : ∏ i ∈ s, sahPhi lam (f i) = sahPhi lam d * P := by
      rw [← Finset.mul_prod_erase s (fun i ↦ sahPhi lam (f i)) hk_s]; simp [f, hkt, P]
    have hR_t : ∏ i ∈ s, sahPhi lam ((f i : ℝ) + 1) = sahPhi lam ((d : ℝ) + 1) * Q := by
      rw [← Finset.mul_prod_erase s (fun i ↦ sahPhi lam ((f i : ℝ) + 1)) hk_s]; simp [f, hkt, Q]
    have hL_t' : ∏ i ∈ s, sahPhi lam (f' i) = sahPhi lam (deg k) * P := by
      rw [← Finset.mul_prod_erase s (fun i ↦ sahPhi lam (f' i)) hk_s, hP_eq]
      simp [f']
    have hR_t' : ∏ i ∈ s, sahPhi lam ((f' i : ℝ) + 1) = sahPhi lam ((deg k : ℝ) + 1) * Q := by
      rw [← Finset.mul_prod_erase s (fun i ↦ sahPhi lam ((f' i : ℝ) + 1)) hk_s, hQ_eq]
      simp [f']
    change sahPhi lam ((d : ℝ) + 1) * ∏ i ∈ s, sahPhi lam ((f' i : ℝ) + 1) ≤
        (∏ i ∈ s, sahPhi lam (f' i)) + lam ∧
      ((∃ i ∈ insert k t, deg i < d) →
        sahPhi lam ((d : ℝ) + 1) * ∏ i ∈ s, sahPhi lam ((f' i : ℝ) + 1) <
          (∏ i ∈ s, sahPhi lam (f' i)) + lam)
    rcases eq_or_lt_of_le (hdegd k hk_s) with hkd | hkd
    · rw [hL_t', hR_t', hkd, ← hL_t, ← hR_t]
      refine ⟨ih_le, fun ⟨i, hi, hid⟩ ↦ ih_lt ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hit
      · exact False.elim (lt_irrefl d (hkd ▸ hid))
      · exact ⟨i, hit, hid⟩
    · have hQ_pos : 0 < Q := Finset.prod_pos fun i _ ↦ sahPhi_pos hlam.le (by positivity)
      have ha_pos : 0 < sahPhi lam d := sahPhi_pos hlam.le (by positivity)
      have hb_pos : 0 < sahPhi lam ((d : ℝ) + 1) := sahPhi_pos hlam.le (by positivity)
      have hPQ : (sahPhi lam d / sahPhi lam ((d : ℝ) + 1)) ^ (d - 1) ≤ P / Q := by
        have h1 : ∏ _i ∈ s.erase k, (sahPhi lam d / sahPhi lam ((d : ℝ) + 1)) ≤
            ∏ i ∈ s.erase k, (sahPhi lam (f i) / sahPhi lam ((f i : ℝ) + 1)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg ha_pos.le hb_pos.le) fun i hi ↦ ?_
          have his : i ∈ s := Finset.erase_subset k s hi
          have hfi1 : 1 ≤ f i := by dsimp only [f]; split_ifs <;> [exact hdeg1 i his; exact hd]
          have hfid : f i ≤ d := by dsimp only [f]; split_ifs <;> [exact hdegd i his; exact le_rfl]
          rcases eq_or_lt_of_le hfid with hfi_eq | hfi_lt
          · rw [hfi_eq]
          · exact (sahPhi_ratio_strictAntiOn hlam (Nat.cast_pos.mpr hfi1)
              (Nat.cast_pos.mpr hd) (Nat.cast_lt.mpr hfi_lt)).le
        rw [Finset.prod_const, Finset.card_erase_of_mem hk_s, hs, Finset.prod_div_distrib] at h1
        exact h1
      have hstep := sahPhi_step_lt hlam (hdeg1 k hk_s) hkd
      have ha_pow := sahPhi_nat_pow hlam.le hd
      have hb_pow : sahPhi lam ((d : ℝ) + 1) ^ (d + 1) = 1 + ((d : ℝ) + 1) * lam := by
        simpa [Nat.cast_add, Nat.cast_one] using sahPhi_nat_pow hlam.le (Nat.succ_pos d)
      have hd_split : sahPhi lam d ^ d = sahPhi lam d * sahPhi lam d ^ (d - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hd]
      have hdiff_k : sahPhi lam ((d : ℝ) + 1) ^ d * (sahPhi lam ((deg k : ℝ) + 1) -
            sahPhi lam ((d : ℝ) + 1)) <
          sahPhi lam d ^ (d - 1) * (sahPhi lam (deg k) - sahPhi lam d) := by
        rw [pow_succ] at hb_pow; linarith
      have hdeg_gt : 0 < sahPhi lam (deg k) - sahPhi lam d :=
        sub_pos.mpr (sahPhi_strictAntiOn hlam (Nat.cast_pos.mpr (hdeg1 k hk_s))
          (Nat.cast_pos.mpr hd) (Nat.cast_lt.mpr hkd))
      have hP_ge : Q * (sahPhi lam d ^ (d - 1) / sahPhi lam ((d : ℝ) + 1) ^ (d - 1)) ≤ P := by
        rw [div_pow, le_div_iff₀ hQ_pos] at hPQ; linarith
      have h1 := mul_le_mul_of_nonneg_right hP_ge hdeg_gt.le
      have hb_split : sahPhi lam ((d : ℝ) + 1) ^ d =
          sahPhi lam ((d : ℝ) + 1) * sahPhi lam ((d : ℝ) + 1) ^ (d - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hd]
      have h2 := mul_lt_mul_of_pos_left
        (div_lt_div_of_pos_right hdiff_k (pow_pos hb_pos (d - 1))) hQ_pos
      have hb_ne : sahPhi lam ((d : ℝ) + 1) ^ (d - 1) ≠ 0 := (pow_pos hb_pos (d - 1)).ne'
      have hL_simpl : sahPhi lam ((d : ℝ) + 1) ^ d * (sahPhi lam ((deg k : ℝ) + 1) -
            sahPhi lam ((d : ℝ) + 1)) / sahPhi lam ((d : ℝ) + 1) ^ (d - 1) =
          sahPhi lam ((d : ℝ) + 1) * (sahPhi lam ((deg k : ℝ) + 1) -
            sahPhi lam ((d : ℝ) + 1)) := by rw [hb_split]; field_simp [hb_ne]
      rw [hL_simpl] at h2
      have hstrict : sahPhi lam ((d : ℝ) + 1) * ∏ i ∈ s, sahPhi lam ((f' i : ℝ) + 1) <
          (∏ i ∈ s, sahPhi lam (f' i)) + lam := by
        rw [hL_t', hR_t']
        rw [hL_t, hR_t] at ih_le
        have hr1 : Q * (sahPhi lam d ^ (d - 1) * (sahPhi lam (deg k) - sahPhi lam d) /
              sahPhi lam ((d : ℝ) + 1) ^ (d - 1)) =
            Q * (sahPhi lam d ^ (d - 1) / sahPhi lam ((d : ℝ) + 1) ^ (d - 1)) *
              (sahPhi lam (deg k) - sahPhi lam d) := by ring
        linarith [h2, h1, hr1]
      exact ⟨hstrict.le, fun _ ↦ hstrict⟩

/-- Neighborhood lower-bound product inequality for a vertex of degree `d > 0`. -/
lemma sahPhi_neighborhood_prod_le {ι : Type*} {lam : ℝ} (hlam : 0 < lam)
    (s : Finset ι) {d : ℕ} (hs : s.card = d) (hd : 0 < d) (deg : ι → ℕ)
    (hdeg1 : ∀ i ∈ s, 1 ≤ deg i) (hdegd : ∀ i ∈ s, deg i ≤ d) :
    sahPhi lam ((d : ℝ) + 1) * ∏ i ∈ s, sahPhi lam ((deg i : ℝ) + 1) ≤
      (∏ i ∈ s, sahPhi lam (deg i)) + lam :=
  (sahPhi_neighborhood_prod_aux hlam s hs hd deg hdeg1 hdegd).1

/-- Strict neighborhood lower-bound product inequality when some neighbor has degree `< d`. -/
lemma sahPhi_neighborhood_prod_lt {ι : Type*} {lam : ℝ} (hlam : 0 < lam)
    (s : Finset ι) {d : ℕ} (hs : s.card = d) (deg : ι → ℕ)
    (hdeg1 : ∀ i ∈ s, 1 ≤ deg i) (hdegd : ∀ i ∈ s, deg i ≤ d) (hlt : ∃ i ∈ s, deg i < d) :
    sahPhi lam ((d : ℝ) + 1) * ∏ i ∈ s, sahPhi lam ((deg i : ℝ) + 1) <
      (∏ i ∈ s, sahPhi lam (deg i)) + lam := by
  obtain ⟨i, his, hid⟩ := hlt
  exact (sahPhi_neighborhood_prod_aux hlam s hs (hs ▸ Finset.card_pos.mpr ⟨i, his⟩)
    deg hdeg1 hdegd).2 ⟨i, his, hid⟩

end SahLowerAnalytic

/-! ### 2. Weighted AM-GM over Two Finite Index Sets and Two-Term Hölder -/

section WeightedAmGmAndHolder

/-- Weighted AM-GM inequality over a disjoint pair of finite index sets `s₁` and `s₂`. -/
lemma weighted_am_gm_finset {α β : Type*} (s₁ : Finset α) (s₂ : Finset β)
    (w₁ : α → ℝ) (w₂ : β → ℝ) (x₁ : α → ℝ) (x₂ : β → ℝ)
    (hw₁ : ∀ i ∈ s₁, 0 ≤ w₁ i) (hw₂ : ∀ j ∈ s₂, 0 ≤ w₂ j)
    (hw_sum : ∑ i ∈ s₁, w₁ i + ∑ j ∈ s₂, w₂ j = 1)
    (hx₁ : ∀ i ∈ s₁, 0 ≤ x₁ i) (hx₂ : ∀ j ∈ s₂, 0 ≤ x₂ j) :
    (∏ i ∈ s₁, x₁ i ^ w₁ i) * (∏ j ∈ s₂, x₂ j ^ w₂ j) ≤
      ∑ i ∈ s₁, w₁ i * x₁ i + ∑ j ∈ s₂, w₂ j * x₂ j := by
  have hw : ∀ z ∈ s₁.disjSum s₂, 0 ≤ Sum.elim w₁ w₂ z := by
    rintro (i | j) hz <;> [exact hw₁ i (Finset.inl_mem_disjSum.mp hz);
      exact hw₂ j (Finset.inr_mem_disjSum.mp hz)]
  have hz : ∀ z ∈ s₁.disjSum s₂, 0 ≤ Sum.elim x₁ x₂ z := by
    rintro (i | j) hm <;> [exact hx₁ i (Finset.inl_mem_disjSum.mp hm);
      exact hx₂ j (Finset.inr_mem_disjSum.mp hm)]
  have h := Real.geom_mean_le_arith_mean_weighted (s₁.disjSum s₂) (Sum.elim w₁ w₂)
    (Sum.elim x₁ x₂) hw (by rw [Finset.sum_disjSum]; exact hw_sum) hz
  rwa [Finset.prod_disjSum, Finset.sum_disjSum] at h

/-- Equality condition for `weighted_am_gm_finset` with strictly positive weights. -/
lemma weighted_am_gm_finset_eq_iff {α β : Type*} (s₁ : Finset α) (s₂ : Finset β)
    (w₁ : α → ℝ) (w₂ : β → ℝ) (x₁ : α → ℝ) (x₂ : β → ℝ)
    (hw₁ : ∀ i ∈ s₁, 0 < w₁ i) (hw₂ : ∀ j ∈ s₂, 0 < w₂ j)
    (hw_sum : ∑ i ∈ s₁, w₁ i + ∑ j ∈ s₂, w₂ j = 1)
    (hx₁ : ∀ i ∈ s₁, 0 ≤ x₁ i) (hx₂ : ∀ j ∈ s₂, 0 ≤ x₂ j) :
    (∏ i ∈ s₁, x₁ i ^ w₁ i) * (∏ j ∈ s₂, x₂ j ^ w₂ j) =
        ∑ i ∈ s₁, w₁ i * x₁ i + ∑ j ∈ s₂, w₂ j * x₂ j ↔
      (∀ i ∈ s₁, ∀ i' ∈ s₁, x₁ i = x₁ i') ∧
        (∀ j ∈ s₂, ∀ j' ∈ s₂, x₂ j = x₂ j') ∧
        (∀ i ∈ s₁, ∀ j ∈ s₂, x₁ i = x₂ j) := by
  have hw : ∀ z ∈ s₁.disjSum s₂, 0 < Sum.elim w₁ w₂ z := by
    rintro (i | j) hz <;> [exact hw₁ i (Finset.inl_mem_disjSum.mp hz);
      exact hw₂ j (Finset.inr_mem_disjSum.mp hz)]
  have hz : ∀ z ∈ s₁.disjSum s₂, 0 ≤ Sum.elim x₁ x₂ z := by
    rintro (i | j) hm <;> [exact hx₁ i (Finset.inl_mem_disjSum.mp hm);
      exact hx₂ j (Finset.inr_mem_disjSum.mp hm)]
  have h := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos (s₁.disjSum s₂) (Sum.elim w₁ w₂)
    (Sum.elim x₁ x₂) hw (by rw [Finset.sum_disjSum]; exact hw_sum) hz
  simp only [Finset.prod_disjSum, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr] at h
  rw [h]
  refine ⟨fun hall ↦ ⟨fun i hi i' hi' ↦ hall (.inl i) (Finset.inl_mem_disjSum.mpr hi)
      (.inl i') (Finset.inl_mem_disjSum.mpr hi'),
    fun j hj j' hj' ↦ hall (.inr j) (Finset.inr_mem_disjSum.mpr hj)
      (.inr j') (Finset.inr_mem_disjSum.mpr hj'),
    fun i hi j hj ↦ hall (.inl i) (Finset.inl_mem_disjSum.mpr hi)
      (.inr j) (Finset.inr_mem_disjSum.mpr hj)⟩, ?_⟩
  rintro ⟨h1, h2, h12⟩ (i | j) hm1 (i' | j') hm2
  · exact h1 i (Finset.inl_mem_disjSum.mp hm1) i' (Finset.inl_mem_disjSum.mp hm2)
  · exact h12 i (Finset.inl_mem_disjSum.mp hm1) j' (Finset.inr_mem_disjSum.mp hm2)
  · exact (h12 i' (Finset.inl_mem_disjSum.mp hm2) j (Finset.inr_mem_disjSum.mp hm1)).symm
  · exact h2 j (Finset.inr_mem_disjSum.mp hm1) j' (Finset.inr_mem_disjSum.mp hm2)

private lemma two_am_gm_le {w₁ w₂ u v : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : u ^ w₁ * v ^ w₂ ≤ w₁ * u + w₂ * v := by
  simpa [Fin.prod_univ_two, Fin.sum_univ_two] using
    Real.geom_mean_le_arith_mean_weighted Finset.univ ![w₁, w₂] ![u, v]
      (fun i _ ↦ by fin_cases i <;> assumption) (by simpa [Fin.sum_univ_two] using hw)
      (fun i _ ↦ by fin_cases i <;> assumption)

private lemma two_am_gm_lt {w₁ w₂ u v : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u ≠ v) : u ^ w₁ * v ^ w₂ < w₁ * u + w₂ * v := by
  simpa [Fin.prod_univ_two, Fin.sum_univ_two] using
    (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos Finset.univ ![w₁, w₂] ![u, v]
      (fun i _ ↦ by fin_cases i <;> assumption) (by simpa [Fin.sum_univ_two] using hw)
      (fun i _ ↦ by fin_cases i <;> assumption)).mpr
      ⟨0, Finset.mem_univ _, 1, Finset.mem_univ _, huv⟩

private lemma holder_two_terms_le {w₁ w₂ B₁ C₁ B₂ C₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1)
    (hB₁ : 0 ≤ B₁) (hC₁ : 0 ≤ C₁) (hB₂ : 0 ≤ B₂) (hC₂ : 0 ≤ C₂) :
    B₁ ^ w₁ * B₂ ^ w₂ + C₁ ^ w₁ * C₂ ^ w₂ ≤ (B₁ + C₁) ^ w₁ * (B₂ + C₂) ^ w₂ := by
  rcases eq_or_lt_of_le (add_nonneg hB₁ hC₁) with hA₁ | hA₁
  · have hB1 : B₁ = 0 := by linarith
    have hC1 : C₁ = 0 := by linarith
    rcases eq_or_lt_of_le hw₁ with rfl | hw1_pos
    · simp [hB1, hC1, show w₂ = 1 by linarith]
    · simp [hB1, hC1, Real.zero_rpow hw1_pos.ne']
  · rcases eq_or_lt_of_le (add_nonneg hB₂ hC₂) with hA₂ | hA₂
    · have hB2 : B₂ = 0 := by linarith
      have hC2 : C₂ = 0 := by linarith
      rcases eq_or_lt_of_le hw₂ with rfl | hw2_pos
      · simp [hB2, hC2, show w₁ = 1 by linarith]
      · simp [hB2, hC2, Real.zero_rpow hw2_pos.ne']
    · have h1 := two_am_gm_le hw₁ hw₂ hw (div_nonneg hB₁ hA₁.le) (div_nonneg hB₂ hA₂.le)
      have h2 := two_am_gm_le hw₁ hw₂ hw (div_nonneg hC₁ hA₁.le) (div_nonneg hC₂ hA₂.le)
      rw [Real.div_rpow hB₁ hA₁.le, Real.div_rpow hB₂ hA₂.le] at h1
      rw [Real.div_rpow hC₁ hA₁.le, Real.div_rpow hC₂ hA₂.le] at h2
      have hD : 0 < (B₁ + C₁) ^ w₁ * (B₂ + C₂) ^ w₂ :=
        mul_pos (Real.rpow_pos_of_pos hA₁ _) (Real.rpow_pos_of_pos hA₂ _)
      rw [← div_le_one hD, add_div]
      calc
        _ = B₁ ^ w₁ / (B₁ + C₁) ^ w₁ * (B₂ ^ w₂ / (B₂ + C₂) ^ w₂) +
            C₁ ^ w₁ / (B₁ + C₁) ^ w₁ * (C₂ ^ w₂ / (B₂ + C₂) ^ w₂) := by ring
        _ ≤ w₁ * (B₁ / (B₁ + C₁)) + w₂ * (B₂ / (B₂ + C₂)) +
            (w₁ * (C₁ / (B₁ + C₁)) + w₂ * (C₂ / (B₂ + C₂))) := add_le_add h1 h2
        _ = w₁ * ((B₁ + C₁) / (B₁ + C₁)) + w₂ * ((B₂ + C₂) / (B₂ + C₂)) := by ring
        _ = 1 := by rw [div_self hA₁.ne', div_self hA₂.ne', mul_one, mul_one, hw]

private lemma holder_two_terms_lt {w₁ w₂ B₁ C₁ B₂ C₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1)
    (hB₁ : 0 ≤ B₁) (hC₁ : 0 ≤ C₁) (hB₂ : 0 ≤ B₂) (hC₂ : 0 ≤ C₂)
    (hA₁ : 0 < B₁ + C₁) (hA₂ : 0 < B₂ + C₂)
    (hne : B₁ / (B₁ + C₁) ≠ B₂ / (B₂ + C₂)) :
    B₁ ^ w₁ * B₂ ^ w₂ + C₁ ^ w₁ * C₂ ^ w₂ < (B₁ + C₁) ^ w₁ * (B₂ + C₂) ^ w₂ := by
  have h1 := two_am_gm_lt hw₁ hw₂ hw (div_nonneg hB₁ hA₁.le) (div_nonneg hB₂ hA₂.le) hne
  have h2 := two_am_gm_le hw₁.le hw₂.le hw (div_nonneg hC₁ hA₁.le) (div_nonneg hC₂ hA₂.le)
  rw [Real.div_rpow hB₁ hA₁.le, Real.div_rpow hB₂ hA₂.le] at h1
  rw [Real.div_rpow hC₁ hA₁.le, Real.div_rpow hC₂ hA₂.le] at h2
  have hD : 0 < (B₁ + C₁) ^ w₁ * (B₂ + C₂) ^ w₂ :=
    mul_pos (Real.rpow_pos_of_pos hA₁ _) (Real.rpow_pos_of_pos hA₂ _)
  rw [← div_lt_one hD, add_div]
  calc
    _ = B₁ ^ w₁ / (B₁ + C₁) ^ w₁ * (B₂ ^ w₂ / (B₂ + C₂) ^ w₂) +
        C₁ ^ w₁ / (B₁ + C₁) ^ w₁ * (C₂ ^ w₂ / (B₂ + C₂) ^ w₂) := by ring
    _ < w₁ * (B₁ / (B₁ + C₁)) + w₂ * (B₂ / (B₂ + C₂)) +
        (w₁ * (C₁ / (B₁ + C₁)) + w₂ * (C₂ / (B₂ + C₂))) := add_lt_add_of_lt_of_le h1 h2
    _ = w₁ * ((B₁ + C₁) / (B₁ + C₁)) + w₂ * ((B₂ + C₂) / (B₂ + C₂)) := by ring
    _ = 1 := by rw [div_self hA₁.ne', div_self hA₂.ne', mul_one, mul_one, hw]

end WeightedAmGmAndHolder

/-! ### 3. Upper-Bound Edge Factor `F_edge` and Submodularity -/

section SahUpperEdgeFactor

/-- Upper-bound edge factor $F_{\mathrm{edge}}(a, b, r, s) = (a^s + b^r - 1)^{1/(rs)}$. -/
noncomputable def F_edge (a b r s : ℝ) : ℝ :=
  (a ^ s + b ^ r - 1) ^ (1 / (r * s))

lemma F_edge_def (a b r s : ℝ) :
    F_edge a b r s = (a ^ s + b ^ r - 1) ^ (1 / (r * s)) := by rfl

lemma F_edge_pos {a b r s : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 < F_edge a b r s := by
  rw [F_edge_def]
  exact Real.rpow_pos_of_pos
    (by linarith [Real.one_le_rpow ha hs, Real.one_le_rpow hb hr]) _

/-- Negativity of the mixed-partial numerator $Q(x, y)$ for $x > 1$ and $y > 1$. -/
lemma q_neg {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    (x + y - 1) ^ 2 * Real.log (x + y - 1) - x * (x + y - 1) * Real.log x -
      y * (x + y - 1) * Real.log y - x * y * Real.log x * Real.log y < 0 := by
  let Q : ℝ → ℝ := fun t ↦
    (t + y - 1) ^ 2 * Real.log (t + y - 1) - t * (t + y - 1) * Real.log t -
      y * (t + y - 1) * Real.log y - t * y * Real.log t * Real.log y
  let Q₁ : ℝ → ℝ := fun t ↦
    2 * (t + y - 1) * Real.log (t + y - 1) - (2 * t + y - 1) * Real.log t -
      2 * y * Real.log y - y * Real.log y * Real.log t
  let Q₂ : ℝ → ℝ := fun t ↦
    2 * Real.log (t + y - 1) - 2 * Real.log t - (y - 1 + y * Real.log y) / t
  have hQ_deriv : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt Q (Q₁ t) t := fun t ht ↦ by
    have ht1 : 1 ≤ t := ht
    have ht0 : t ≠ 0 := by linarith
    have hz0 : t + y - 1 ≠ 0 := by linarith
    have hlogt : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
    have hzlin : HasDerivAt (fun s ↦ s + y - 1) 1 t := by
      simpa using ((hasDerivAt_id t).add_const y).sub_const 1
    have h1 := (hzlin.fun_pow 2).fun_mul (hzlin.log hz0)
    have h2 := ((hasDerivAt_id t).fun_mul hzlin).fun_mul hlogt
    have h3 := (hzlin.const_mul y).mul_const (Real.log y)
    have h4 := (((hasDerivAt_id t).mul_const y).fun_mul hlogt).mul_const (Real.log y)
    exact (((h1.fun_sub h2).fun_sub h3).fun_sub h4).congr_deriv (by
      dsimp only [Q₁]; norm_num; field_simp [ht0, hz0]; ring)
  have hQ1_deriv : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt Q₁ (Q₂ t) t := fun t ht ↦ by
    have ht1 : 1 ≤ t := ht
    have ht0 : t ≠ 0 := by linarith
    have hz0 : t + y - 1 ≠ 0 := by linarith
    have hlogt := Real.hasDerivAt_log ht0
    have hzlin : HasDerivAt (fun s ↦ s + y - 1) 1 t := by
      simpa using ((hasDerivAt_id t).add_const y).sub_const 1
    have h1 := (hzlin.const_mul 2).fun_mul (hzlin.log hz0)
    have hlin2 : HasDerivAt (fun s ↦ 2 * s + y - 1) 2 t := by
      simpa using (((hasDerivAt_id t).const_mul 2).add_const y).sub_const 1
    have h2 := hlin2.fun_mul hlogt
    have h4 := hlogt.const_mul (y * Real.log y)
    exact (((h1.fun_sub h2).sub_const (2 * y * Real.log y)).fun_sub h4).congr_deriv (by
      dsimp only [Q₂]; field_simp [ht0, hz0]; ring)
  have hQ2_neg : ∀ t ∈ Set.Ioi (1 : ℝ), Q₂ t < 0 := fun t ht ↦ by
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hz_pos : 0 < t + y - 1 := by linarith
    have hdiv_gt : 1 < (t + y - 1) / t := (one_lt_div ht0).mpr (by linarith)
    have hlog_z : Real.log ((t + y - 1) / t) < (y - 1) / t := by
      have h := Real.log_lt_sub_one_of_pos (zero_lt_one.trans hdiv_gt) hdiv_gt.ne'
      have hid : (t + y - 1) / t - 1 = (y - 1) / t := by field_simp [ht0.ne']; ring
      linarith
    have hlog_z' : Real.log (t + y - 1) - Real.log t < (y - 1) / t := by
      rwa [← Real.log_div hz_pos.ne' ht0.ne']
    have hlog_y := Real.log_lt_sub_one_of_pos (inv_pos.mpr (zero_lt_one.trans hy))
      (ne_of_lt ((inv_lt_one_iff₀).mpr (Or.inr hy)))
    rw [Real.log_inv] at hlog_y
    have hy_ineq : y - 1 < y * Real.log y := by
      have h := mul_lt_mul_of_pos_left hlog_y (zero_lt_one.trans hy)
      rw [mul_sub, mul_inv_cancel₀ (zero_lt_one.trans hy).ne', mul_one, mul_neg] at h
      linarith
    have hsub : 2 * ((y - 1) / t) - (y - 1 + y * Real.log y) / t =
        ((y - 1) - y * Real.log y) / t := by field_simp [ht0.ne']; ring
    have hdiv_lt : 2 * ((y - 1) / t) - (y - 1 + y * Real.log y) / t < 0 := by
      rw [hsub]; exact div_neg_of_neg_of_pos (by linarith) ht0
    have hQ2_eq : Q₂ t = 2 * (Real.log (t + y - 1) - Real.log t) -
        (y - 1 + y * Real.log y) / t := by dsimp only [Q₂]; ring
    linarith
  have hQ1_anti : StrictAntiOn Q₁ (Set.Ici 1) :=
    strictAntiOn_of_hasDerivWithinAt_neg (f' := Q₂) (convex_Ici (1 : ℝ))
      (fun t ht ↦ (hQ1_deriv t ht).continuousAt.continuousWithinAt)
      (by
        rw [interior_Ici]
        exact fun t ht ↦ (hQ1_deriv t (Set.Ioi_subset_Ici_self ht)).hasDerivWithinAt)
      (by rw [interior_Ici]; exact hQ2_neg)
  have hQ1_1 : Q₁ 1 = 0 := by simp [Q₁]
  have hQ_anti : StrictAntiOn Q (Set.Ici 1) :=
    strictAntiOn_of_hasDerivWithinAt_neg (f' := Q₁) (convex_Ici (1 : ℝ))
      (fun t ht ↦ (hQ_deriv t ht).continuousAt.continuousWithinAt)
      (by
        rw [interior_Ici]
        exact fun t ht ↦ (hQ_deriv t (Set.Ioi_subset_Ici_self ht)).hasDerivWithinAt)
      (by
        rw [interior_Ici]
        exact fun t ht ↦ (hQ1_anti Set.self_mem_Ici (Set.Ioi_subset_Ici_self ht) ht).trans_eq hQ1_1)
  have hQ_1 : Q 1 = 0 := by simp [Q]; ring
  simpa [Q] using (hQ_anti Set.self_mem_Ici (Set.Ioi_subset_Ici_self hx) hx).trans_eq hQ_1

/-- Strict submodularity of $\log F_{\mathrm{edge}}(a, b, r, s)$ in $(r, s)$ for $a, b > 1$ and
$r, s > 0$. -/
lemma log_F_edge_strict_submod {a b r₁ r₂ s₁ s₂ : ℝ} (ha : 1 < a) (hb : 1 < b)
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hs₁ : 0 < s₁) (hs : s₁ < s₂) :
    Real.log (F_edge a b r₁ s₁) + Real.log (F_edge a b r₂ s₂) <
      Real.log (F_edge a b r₁ s₂) + Real.log (F_edge a b r₂ s₁) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hb0 : 0 < b := zero_lt_one.trans hb
  let L : ℝ → ℝ → ℝ := fun r s ↦ Real.log (a ^ s + b ^ r - 1) / (r * s)
  have hL_eq : ∀ r s : ℝ, 0 < r → 0 < s → Real.log (F_edge a b r s) = L r s := fun r s hr0 hs0 ↦ by
    have hz : 0 < a ^ s + b ^ r - 1 := by
      linarith [Real.one_lt_rpow ha hs0, Real.one_lt_rpow hb hr0]
    rw [F_edge_def, Real.log_rpow hz, one_div_mul_eq_div]
  let g : ℝ → ℝ → ℝ := fun r s ↦
    (b ^ r * Real.log (b ^ r) - (a ^ s + b ^ r - 1) * Real.log (a ^ s + b ^ r - 1)) /
      (s * r ^ 2 * (a ^ s + b ^ r - 1))
  have hL_deriv : ∀ r s : ℝ, 0 < r → 0 < s → HasDerivAt (fun x ↦ L x s) (g r s) r :=
    fun r s hr0 hs0 ↦ by
      have hz0 : a ^ s + b ^ r - 1 ≠ 0 := by
        linarith [Real.one_lt_rpow ha hs0, Real.one_lt_rpow hb hr0]
      have hz_d : HasDerivAt (fun x ↦ a ^ s + b ^ x - 1) (b ^ r * Real.log b) r := by
        simpa using
          ((Real.hasStrictDerivAt_const_rpow hb0 r).hasDerivAt.const_add (a ^ s)).sub_const 1
      have hdiv := (hz_d.log hz0).fun_div ((hasDerivAt_id r).mul_const s)
        (mul_ne_zero hr0.ne' hs0.ne')
      exact hdiv.congr_deriv (by
        simp only [id_eq]; dsimp only [g]; rw [Real.log_rpow hb0]
        field_simp [hr0.ne', hs0.ne', hz0])
  have hg_deriv : ∀ r s : ℝ, 0 < r → 0 < s →
      HasDerivAt (fun y ↦ g r y)
        (((a ^ s + b ^ r - 1) ^ 2 * Real.log (a ^ s + b ^ r - 1) -
          a ^ s * (a ^ s + b ^ r - 1) * Real.log (a ^ s) -
          b ^ r * (a ^ s + b ^ r - 1) * Real.log (b ^ r) -
          a ^ s * b ^ r * Real.log (a ^ s) * Real.log (b ^ r)) /
          (r ^ 2 * s ^ 2 * (a ^ s + b ^ r - 1) ^ 2)) s := fun r s hr0 hs0 ↦ by
    have hz0 : a ^ s + b ^ r - 1 ≠ 0 := by
      linarith [Real.one_lt_rpow ha hs0, Real.one_lt_rpow hb hr0]
    have hz_d : HasDerivAt (fun y ↦ a ^ y + b ^ r - 1) (a ^ s * Real.log a) s := by
      simpa using
        ((Real.hasStrictDerivAt_const_rpow ha0 s).hasDerivAt.add_const (b ^ r)).sub_const 1
    have hnum_d := (hasDerivAt_const s (b ^ r * Real.log (b ^ r))).fun_sub
      (hz_d.fun_mul (hz_d.log hz0))
    have hden_d := ((hasDerivAt_id s).mul_const (r ^ 2)).fun_mul hz_d
    have hdiv := hnum_d.fun_div hden_d
      (mul_ne_zero (mul_ne_zero hs0.ne' (pow_ne_zero 2 hr0.ne')) hz0)
    exact hdiv.congr_deriv (by
      simp only [id_eq]; rw [Real.log_rpow ha0]; field_simp [hr0.ne', hs0.ne', hz0]; ring)
  have hg_anti : ∀ r : ℝ, 0 < r → StrictAntiOn (g r) (Set.Ioi 0) := fun r hr0 ↦
    strictAntiOn_of_hasDerivWithinAt_neg (f' := fun s ↦
      ((a ^ s + b ^ r - 1) ^ 2 * Real.log (a ^ s + b ^ r - 1) -
        a ^ s * (a ^ s + b ^ r - 1) * Real.log (a ^ s) -
        b ^ r * (a ^ s + b ^ r - 1) * Real.log (b ^ r) -
        a ^ s * b ^ r * Real.log (a ^ s) * Real.log (b ^ r)) /
        (r ^ 2 * s ^ 2 * (a ^ s + b ^ r - 1) ^ 2)) (convex_Ioi (0 : ℝ))
      (fun s hs0 ↦ (hg_deriv r s hr0 hs0).continuousAt.continuousWithinAt)
      (by rw [interior_Ioi]; exact fun s hs0 ↦ (hg_deriv r s hr0 hs0).hasDerivWithinAt)
      (by
        rw [interior_Ioi]; intro s hs0
        have ha_gt : 1 < a ^ s := Real.one_lt_rpow ha hs0
        have hb_gt : 1 < b ^ r := Real.one_lt_rpow hb hr0
        have hz : 0 < a ^ s + b ^ r - 1 := by linarith
        exact div_neg_of_neg_of_pos (q_neg ha_gt hb_gt)
          (mul_pos (mul_pos (sq_pos_of_pos hr0) (sq_pos_of_pos hs0)) (sq_pos_of_pos hz)))
  have hpsi_anti : StrictAntiOn (fun r ↦ L r s₂ - L r s₁) (Set.Ioi 0) :=
    strictAntiOn_of_hasDerivWithinAt_neg (f' := fun r ↦ g r s₂ - g r s₁) (convex_Ioi (0 : ℝ))
      (fun r hr0 ↦ ((hL_deriv r s₂ hr0 (hs₁.trans hs)).continuousAt.sub
        (hL_deriv r s₁ hr0 hs₁).continuousAt).continuousWithinAt)
      (by
        rw [interior_Ioi]
        exact fun r hr0 ↦ (hL_deriv r s₂ hr0 (hs₁.trans hs)).hasDerivWithinAt.fun_sub
          (hL_deriv r s₁ hr0 hs₁).hasDerivWithinAt)
      (by rw [interior_Ioi]; exact fun r hr0 ↦ sub_neg.mpr (hg_anti r hr0 hs₁ (hs₁.trans hs) hs))
  have hlt := hpsi_anti hr₁ (hr₁.trans hr) hr
  rw [hL_eq r₁ s₁ hr₁ hs₁, hL_eq r₂ s₂ (hr₁.trans hr) (hs₁.trans hs),
    hL_eq r₁ s₂ hr₁ (hs₁.trans hs), hL_eq r₂ s₁ (hr₁.trans hr) hs₁]
  linarith

/-- Strict monotonicity of $s \mapsto F_{\mathrm{edge}}(a,b,r_1,s) / F_{\mathrm{edge}}(a,b,r_2,s)$
for $0 < r_1 < r_2$ and $0 < s_1 < s_2$. -/
lemma F_edge_ratio_strictMono_right {a b r₁ r₂ s₁ s₂ : ℝ} (ha : 1 < a) (hb : 1 < b)
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hs₁ : 0 < s₁) (hs : s₁ < s₂) :
    F_edge a b r₁ s₁ / F_edge a b r₂ s₁ < F_edge a b r₁ s₂ / F_edge a b r₂ s₂ := by
  have hp11 := F_edge_pos ha.le hb.le hr₁.le hs₁.le
  have hp21 := F_edge_pos ha.le hb.le (hr₁.trans hr).le hs₁.le
  have hp12 := F_edge_pos ha.le hb.le hr₁.le (hs₁.trans hs).le
  have hp22 := F_edge_pos ha.le hb.le (hr₁.trans hr).le (hs₁.trans hs).le
  rw [← Real.log_lt_log_iff (div_pos hp11 hp21) (div_pos hp12 hp22),
    Real.log_div hp11.ne' hp21.ne', Real.log_div hp12.ne' hp22.ne']
  linarith [log_F_edge_strict_submod ha hb hr₁ hr hs₁ hs]

/-- Non-strict monotonicity of
$s \mapsto F_{\mathrm{edge}}(a, b, r_1, s) / F_{\mathrm{edge}}(a, b, r_2, s)$
for $0 < r_1 \le r_2$ and $0 < s_1 \le s_2$. -/
lemma F_edge_ratio_le_right {a b r₁ r₂ s₁ s₂ : ℝ} (ha : 1 < a) (hb : 1 < b)
    (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂) :
    F_edge a b r₁ s₁ / F_edge a b r₂ s₁ ≤ F_edge a b r₁ s₂ / F_edge a b r₂ s₂ := by
  rcases eq_or_lt_of_le hr with rfl | hr_lt
  · rw [div_self (F_edge_pos ha.le hb.le hr₁.le hs₁.le).ne',
      div_self (F_edge_pos ha.le hb.le hr₁.le (hs₁.trans_le hs).le).ne']
  · rcases eq_or_lt_of_le hs with rfl | hs_lt
    · exact le_rfl
    · exact (F_edge_ratio_strictMono_right ha hb hr₁ hr_lt hs₁ hs_lt).le

/-- Strict monotonicity of $r \mapsto F_{\mathrm{edge}}(a,b,r,s_1) / F_{\mathrm{edge}}(a,b,r,s_2)$
for $0 < s_1 < s_2$ and $0 < r_1 < r_2$. -/
lemma F_edge_ratio_strictMono_left {a b r₁ r₂ s₁ s₂ : ℝ} (ha : 1 < a) (hb : 1 < b)
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hs₁ : 0 < s₁) (hs : s₁ < s₂) :
    F_edge a b r₁ s₁ / F_edge a b r₁ s₂ < F_edge a b r₂ s₁ / F_edge a b r₂ s₂ := by
  have hp11 := F_edge_pos ha.le hb.le hr₁.le hs₁.le
  have hp12 := F_edge_pos ha.le hb.le hr₁.le (hs₁.trans hs).le
  have hp21 := F_edge_pos ha.le hb.le (hr₁.trans hr).le hs₁.le
  have hp22 := F_edge_pos ha.le hb.le (hr₁.trans hr).le (hs₁.trans hs).le
  rw [← Real.log_lt_log_iff (div_pos hp11 hp12) (div_pos hp21 hp22),
    Real.log_div hp11.ne' hp12.ne', Real.log_div hp21.ne' hp22.ne']
  linarith [log_F_edge_strict_submod ha hb hr₁ hr hs₁ hs]

/-- Non-strict monotonicity of
$r \mapsto F_{\mathrm{edge}}(a, b, r, s_1) / F_{\mathrm{edge}}(a, b, r, s_2)$
for $0 < r_1 \le r_2$ and $0 < s_1 \le s_2$. -/
lemma F_edge_ratio_le_left {a b r₁ r₂ s₁ s₂ : ℝ} (ha : 1 < a) (hb : 1 < b)
    (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂) :
    F_edge a b r₁ s₁ / F_edge a b r₁ s₂ ≤ F_edge a b r₂ s₁ / F_edge a b r₂ s₂ := by
  rcases eq_or_lt_of_le hs with rfl | hs_lt
  · rw [div_self (F_edge_pos ha.le hb.le hr₁.le hs₁.le).ne',
      div_self (F_edge_pos ha.le hb.le (hr₁.trans_le hr).le hs₁.le).ne']
  · rcases eq_or_lt_of_le hr with rfl | hr_lt
    · exact le_rfl
    · exact (F_edge_ratio_strictMono_left ha hb hr₁ hr_lt hs₁ hs_lt).le

end SahUpperEdgeFactor

/-! ### 4. Elimination of `r⁻`, Hölder Kernel, and Master Local Edge Inequality -/

section SahLocalEdgeInequality

/-- Strict elimination of `r⁻` via two-term Hölder when `rm < r` (`0 < r - rm`). -/
lemma rminus_eliminating_lt {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    {D r rm : ℕ} (hD : 1 ≤ D) (hrm : 1 ≤ rm) (hrmr : rm < r) :
    let rp := r - rm
    ((a ^ D + b ^ rp - 1) ^ (1 / (D : ℝ)) / F_edge a b r D ^ rp) ^ (1 / (rm : ℝ)) <
      a ^ (1 / (r : ℝ)) := by
  dsimp only
  set rp : ℕ := r - rm
  have hrp : 0 < rp := Nat.sub_pos_of_lt hrmr
  have hr : 0 < r := by omega
  have hr_sum : (rm : ℝ) + (rp : ℝ) = (r : ℝ) := by exact_mod_cast (Nat.add_sub_cancel' hrmr.le)
  have ha0 : 0 < a := zero_lt_one.trans ha
  have haD_gt : 1 < a ^ D := one_lt_pow₀ ha (by omega)
  have hb_gt : 1 < b ^ r := one_lt_pow₀ hb hr.ne'
  set w₁ : ℝ := (rm : ℝ) / (r : ℝ)
  set w₂ : ℝ := (rp : ℝ) / (r : ℝ)
  have hw₁ : 0 < w₁ := div_pos (Nat.cast_pos.mpr hrm) (Nat.cast_pos.mpr hr)
  have hw₂ : 0 < w₂ := div_pos (Nat.cast_pos.mpr hrp) (Nat.cast_pos.mpr hr)
  have hw_sum : w₁ + w₂ = 1 := by rw [← add_div, hr_sum, div_self (Nat.cast_ne_zero.mpr hr.ne')]
  have hB1_pos : 0 < a ^ D - 1 := sub_pos.mpr haD_gt
  have hA1_pos : 0 < a ^ D := pow_pos ha0 D
  have hA2_pos : 0 < a ^ D + b ^ r - 1 := by linarith
  have hne : (a ^ D - 1) / ((a ^ D - 1) + 1) ≠ (a ^ D - 1) / ((a ^ D - 1) + b ^ r) := by
    intro heq
    rw [show (a ^ D - 1) + 1 = a ^ D by ring, show (a ^ D - 1) + b ^ r = a ^ D + b ^ r - 1 by ring,
      div_eq_div_iff hA1_pos.ne' hA2_pos.ne'] at heq
    linarith [mul_left_cancel₀ hB1_pos.ne' heq.symm]
  have hhold := holder_two_terms_lt hw₁ hw₂ hw_sum hB1_pos.le zero_le_one hB1_pos.le
    (by positivity) (by linarith) (by linarith) hne
  have hLHS : (a ^ D - 1) ^ w₁ * (a ^ D - 1) ^ w₂ + (1 : ℝ) ^ w₁ * (b ^ r) ^ w₂ =
      a ^ D + b ^ rp - 1 := by
    rw [← Real.rpow_add hB1_pos, hw_sum, Real.rpow_one, Real.one_rpow, one_mul,
      ← Real.rpow_natCast b r, ← Real.rpow_mul (zero_lt_one.trans hb).le,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hr.ne'), Real.rpow_natCast]
    ring
  rw [hLHS, show (a ^ D - 1 + 1 : ℝ) = a ^ D by ring,
    show (a ^ D - 1 + b ^ r : ℝ) = a ^ D + b ^ r - 1 by ring] at hhold
  have hdiv := div_lt_div_of_pos_right hhold (Real.rpow_pos_of_pos hA2_pos w₂)
  rw [mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hA2_pos w₂).ne'] at hdiv
  have hbrp_gt : 1 < b ^ rp := one_lt_pow₀ hb hrp.ne'
  have hpowD := Real.rpow_lt_rpow (div_nonneg (by linarith) (Real.rpow_pos_of_pos hA2_pos w₂).le)
    hdiv (div_pos zero_lt_one (Nat.cast_pos.mpr hD))
  rw [Real.div_rpow (by linarith) (Real.rpow_pos_of_pos hA2_pos w₂).le] at hpowD
  have hden_eq : ((a ^ D + b ^ r - 1) ^ w₂) ^ (1 / (D : ℝ)) = F_edge a b r D ^ rp := by
    simp only [F_edge_def, Real.rpow_natCast]
    rw [← Real.rpow_natCast _ rp, ← Real.rpow_mul hA2_pos.le, ← Real.rpow_mul hA2_pos.le]
    congr 1; simp only [w₂]; ring
  have hnumR : ((a ^ D) ^ w₁) ^ (1 / (D : ℝ)) = a ^ w₁ := by
    rw [← Real.rpow_natCast a D, ← Real.rpow_mul ha0.le, ← Real.rpow_mul ha0.le]
    congr 1; field_simp [Nat.cast_ne_zero.mpr (by omega : D ≠ 0)]
  rw [hden_eq, hnumR] at hpowD
  have hpow_rm := Real.rpow_lt_rpow (div_nonneg (Real.rpow_nonneg (by linarith) _)
      (pow_nonneg (F_edge_pos ha.le hb.le (Nat.cast_nonneg r) (Nat.cast_nonneg D)).le _))
    hpowD (div_pos zero_lt_one (Nat.cast_pos.mpr hrm))
  have ha_rm : (a ^ w₁) ^ (1 / (rm : ℝ)) = a ^ (1 / (r : ℝ)) := by
    rw [← Real.rpow_mul ha0.le]; congr 1; simp only [w₁]
    field_simp [Nat.cast_ne_zero.mpr (by omega : rm ≠ 0), Nat.cast_ne_zero.mpr hr.ne']
  rwa [ha_rm] at hpow_rm

/-- Non-strict elimination of `r⁻` via two-term Hölder when `1 ≤ rm ≤ r`. -/
lemma rminus_eliminating_le {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    {D r rm : ℕ} (hD : 1 ≤ D) (hrm : 1 ≤ rm) (hrmr : rm ≤ r) :
    let rp := r - rm
    ((a ^ D + b ^ rp - 1) ^ (1 / (D : ℝ)) / F_edge a b r D ^ rp) ^ (1 / (rm : ℝ)) ≤
      a ^ (1 / (r : ℝ)) := by
  rcases eq_or_lt_of_le hrmr with rfl | hlt
  · dsimp only
    rw [Nat.sub_self, pow_zero, pow_zero, div_one, add_sub_cancel_right,
      ← Real.rpow_natCast a D, ← Real.rpow_mul (zero_lt_one.trans ha).le,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  · exact (rminus_eliminating_lt ha hb hD hrm hlt).le

/-- Integral-convexity two-term Hölder kernel inequality for `1 ≤ r < D` and `2 ≤ s`. -/
lemma holder_kernel_strict_gt {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    {D r s : ℕ} (hs : 2 ≤ s) (hr1 : 1 ≤ r) (hrD : r < D) :
    let q : ℝ := (D : ℝ) / (r : ℝ)
    let A₁ : ℝ := a ^ (s - 1 : ℕ) + b ^ D - 1
    let A₂ : ℝ := (a ^ s + b ^ r - 1) ^ q - (a - 1) * a ^ ((s : ℝ) * q - 1)
    0 < A₂ ∧
      (a ^ (s - 1 : ℕ) + b ^ r - 1) ^ q <
        A₁ ^ (1 / (s : ℝ)) * A₂ ^ (((s : ℝ) - 1) / (s : ℝ)) := by
  dsimp only
  set q : ℝ := (D : ℝ) / (r : ℝ)
  set A₁ : ℝ := a ^ (s - 1 : ℕ) + b ^ D - 1
  set A₂ : ℝ := (a ^ s + b ^ r - 1) ^ q - (a - 1) * a ^ ((s : ℝ) * q - 1)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hq_gt : 1 < q := (one_lt_div hr_pos).mpr (Nat.cast_lt.mpr hrD)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hbr_gt : 1 < b ^ r := one_lt_pow₀ hb (by omega)
  have hs_ge2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hA2_pos : 0 < A₂ := by
    have h2 : (a ^ s) ^ q < (a ^ s + b ^ r - 1) ^ q :=
      Real.rpow_lt_rpow (by positivity) (by linarith) (zero_lt_one.trans hq_gt)
    have h3 : (a ^ s) ^ q = a * a ^ ((s : ℝ) * q - 1) := by
      rw [← Real.rpow_natCast a s, ← Real.rpow_mul ha0.le,
        ← Real.rpow_one_add' ha0.le (by nlinarith [hq_gt, hs_ge2])]
      congr 1; ring
    have h4 := mul_lt_mul_of_pos_right (by linarith : a - 1 < a)
      (Real.rpow_pos_of_pos ha0 ((s : ℝ) * q - 1))
    linarith [h2, h3, h4]
  refine ⟨hA2_pos, ?_⟩
  set B : ℝ := b ^ r - 1
  have hB_pos : 0 < B := sub_pos.mpr hbr_gt
  set K : ℝ := a ^ (-((s : ℝ) - 1)) * q * B
  have hK_pos : 0 < K :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos ha0 _) (zero_lt_one.trans hq_gt)) hB_pos
  let f : ℝ → ℝ → ℝ := fun θ y ↦ 1 + K * (1 + θ * B * Real.exp (-y)) ^ (q - 1)
  let N : ℝ → ℝ := fun y ↦ ∫ θ in (0 : ℝ)..1, f θ y
  have hf_cont : ∀ y : ℝ, ContinuousOn (fun θ ↦ f θ y) (Set.Icc 0 1) := fun y ↦
    continuousOn_const.add (continuousOn_const.mul (ContinuousOn.rpow_const
      (continuousOn_const.add ((continuousOn_id.mul continuousOn_const).mul continuousOn_const))
      fun θ hθ ↦ Or.inl (by have := hθ.1; have := (Real.exp_pos (-y)).le; positivity)))
  have hN_eval : ∀ y : ℝ,
      N y = 1 + a ^ (-((s : ℝ) - 1)) * Real.exp y * ((1 + B * Real.exp (-y)) ^ q - 1) := by
    intro y
    set c : ℝ := B * Real.exp (-y)
    have hc_pos : 0 < c := mul_pos hB_pos (Real.exp_pos (-y))
    have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun z ↦ (1 + z * c) ^ q / (q * c)) ((1 + θ * c) ^ (q - 1)) θ := by
      intro θ hθ
      rw [Set.uIcc_of_le zero_le_one] at hθ
      have hpos : 0 < 1 + θ * c := by linarith [mul_nonneg hθ.1 hc_pos.le]
      have hlin : HasDerivAt (fun z ↦ 1 + z * c) c θ := by
        simpa using ((hasDerivAt_id θ).mul_const c).const_add 1
      convert (hlin.rpow_const (Or.inl hpos.ne')).div_const (q * c) using 1
      field_simp [(zero_lt_one.trans hq_gt).ne', hc_pos.ne']
    have hcont_b : ContinuousOn (fun θ ↦ (1 + θ * c) ^ (q - 1)) (Set.Icc 0 1) :=
      ContinuousOn.rpow_const (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
        fun θ hθ ↦ Or.inl (by linarith [mul_nonneg hθ.1 hc_pos.le])
    have hint_b := hcont_b.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_b
    have hN_split : N y = 1 + K * ∫ θ in (0 : ℝ)..1, (1 + θ * c) ^ (q - 1) := by
      have hmul_eq : (fun θ ↦ f θ y) = (fun θ ↦ (1 : ℝ) + K * (1 + θ * c) ^ (q - 1)) := by
        ext θ; simp [f, c, mul_assoc]
      rw [show N y = ∫ θ in (0 : ℝ)..1, f θ y from rfl, hmul_eq,
        intervalIntegral.integral_add
          (continuousOn_const.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one)
          (hint_b.const_mul K),
        intervalIntegral.integral_const, sub_zero, one_smul, intervalIntegral.integral_const_mul]
    rw [hN_split, hftc]
    have h0 : (1 + 0 * c) ^ q / (q * c) = 1 / (q * c) := by simp
    rw [h0, one_mul, ← sub_div, mul_div_assoc', show K * ((1 + c) ^ q - 1) / (q * c) =
        a ^ (-((s : ℝ) - 1)) * Real.exp y * ((1 + c) ^ q - 1) by
      simp only [K, c]; rw [Real.exp_neg]
      field_simp [(zero_lt_one.trans hq_gt).ne', hB_pos.ne', (Real.exp_pos y).ne']]
  have ha_s1 : a ^ (-((s : ℝ) - 1)) = (a ^ (s - 1 : ℕ))⁻¹ := by
    rw [← Real.rpow_natCast a (s - 1), Real.rpow_neg ha0.le, Nat.cast_sub (by omega), Nat.cast_one]
  have hN0 : N 0 = A₁ / a ^ (s - 1 : ℕ) := by
    rw [hN_eval 0, Real.exp_zero, Real.exp_neg, Real.exp_zero, inv_one, mul_one, mul_one]
    have h1B : (1 + B) ^ q = b ^ D := by
      rw [show 1 + B = b ^ r by simp [B], ← Real.rpow_natCast b r,
        ← Real.rpow_mul (zero_lt_one.trans hb).le, mul_div_cancel₀ _ hr_pos.ne', Real.rpow_natCast]
    rw [h1B, ha_s1]; dsimp only [A₁]; field_simp [pow_ne_zero _ ha0.ne']; ring
  set y₁ : ℝ := ((s : ℝ) - 1) * Real.log a
  set y₂ : ℝ := (s : ℝ) * Real.log a
  have hexp_y1 : Real.exp y₁ = a ^ (s - 1 : ℕ) := by
    rw [← Real.rpow_natCast a (s - 1), Real.rpow_def_of_pos ha0,
      Nat.cast_sub (by omega), Nat.cast_one]
    congr 1; ring
  have hexp_y2 : Real.exp y₂ = a ^ s := by
    rw [← Real.rpow_natCast a s, Real.rpow_def_of_pos ha0]; congr 1; ring
  have hNy1 : N y₁ = (a ^ (s - 1 : ℕ) + b ^ r - 1) ^ q / a ^ (((s : ℝ) - 1) * q) := by
    rw [hN_eval y₁, hexp_y1, Real.exp_neg, hexp_y1, ha_s1,
      inv_mul_cancel₀ (pow_ne_zero _ ha0.ne'), one_mul]
    have hid : 1 + B * (a ^ (s - 1 : ℕ))⁻¹ = (a ^ (s - 1 : ℕ) + b ^ r - 1) / a ^ (s - 1 : ℕ) := by
      simp only [B]; field_simp [pow_ne_zero _ ha0.ne']; ring
    rw [hid, Real.div_rpow (by linarith [one_lt_pow₀ ha (by omega : s - 1 ≠ 0)])
        (pow_nonneg ha0.le _),
      ← Real.rpow_natCast a (s - 1), ← Real.rpow_mul ha0.le, Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have hNy2 : N y₂ = A₂ / a ^ ((s : ℝ) * q - 1) := by
    rw [hN_eval y₂, hexp_y2, Real.exp_neg, hexp_y2, ha_s1]
    have has_eq : (a ^ (s - 1 : ℕ))⁻¹ * a ^ s = a := by
      have hpow : a ^ s = a ^ (s - 1 : ℕ) * a := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hpow]; field_simp [pow_ne_zero _ ha0.ne']
    have hid : 1 + B * (a ^ s)⁻¹ = (a ^ s + b ^ r - 1) / a ^ s := by
      simp only [B]; field_simp [pow_ne_zero _ ha0.ne']; ring
    have has_gt : 1 < a ^ s := one_lt_pow₀ ha (by omega)
    have ha_sq : (a ^ s) ^ q = a ^ ((s : ℝ) * q) := by
      rw [← Real.rpow_natCast a s, ← Real.rpow_mul ha0.le]
    rw [has_eq, hid, Real.div_rpow (by linarith [has_gt, hbr_gt]) (pow_nonneg ha0.le _), ha_sq]
    have ha_sq1 : a ^ ((s : ℝ) * q) = a * a ^ ((s : ℝ) * q - 1) := by
      rw [← Real.rpow_one_add' ha0.le (by nlinarith [hq_gt, hs_ge2])]
      congr 1; ring
    dsimp only [A₂]; rw [ha_sq1]
    field_simp [(Real.rpow_pos_of_pos ha0 _).ne', ha0.ne']; ring
  have hbD_gt : 1 < b ^ D := one_lt_pow₀ hb (by omega)
  have has1_gt : 1 < a ^ (s - 1 : ℕ) := one_lt_pow₀ ha (by omega)
  have hA1_pos : 0 < A₁ := by dsimp only [A₁]; linarith
  have hN0_pos : 0 < N 0 := by rw [hN0]; exact div_pos hA1_pos (pow_pos ha0 _)
  have hNy2_pos : 0 < N y₂ := by rw [hNy2]; exact div_pos hA2_pos (Real.rpow_pos_of_pos ha0 _)
  set w₁ : ℝ := 1 / (s : ℝ)
  set w₂ : ℝ := ((s : ℝ) - 1) / (s : ℝ)
  have hw₁ : 0 < w₁ := div_pos zero_lt_one hs_pos
  have hw₂ : 0 < w₂ := div_pos (by linarith) hs_pos
  have hw_sum : w₁ + w₂ = 1 := by
    simp only [w₁, w₂]; rw [← add_div, add_sub_cancel, div_self hs_pos.ne']
  have hexp_w : Real.exp (-y₁) = Real.exp (-0) ^ w₁ * Real.exp (-y₂) ^ w₂ := by
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]; congr 1
    simp only [y₁, y₂, w₁, w₂]; field_simp [hs_pos.ne']; ring
  have h_rpow_split : ∀ u : ℝ, 0 ≤ u → u ^ w₁ * u ^ w₂ = u := fun u hu ↦ by
    rcases eq_or_lt_of_le hu with rfl | hu0
    · simp [Real.zero_rpow hw₁.ne', Real.zero_rpow hw₂.ne']
    · rw [← Real.rpow_add hu0, hw_sum, Real.rpow_one]
  have hf_pt : ∀ θ : ℝ, 0 ≤ θ →
      f θ y₁ / (N 0 ^ w₁ * N y₂ ^ w₂) ≤ w₁ * (f θ 0 / N 0) + w₂ * (f θ y₂ / N y₂) ∧
      (0 < θ → f θ y₁ / (N 0 ^ w₁ * N y₂ ^ w₂) < w₁ * (f θ 0 / N 0) + w₂ * (f θ y₂ / N y₂)) := by
    intro θ hθ0
    have hid : 1 + θ * B * Real.exp (-y₁) =
        (1 : ℝ) ^ w₁ * (1 : ℝ) ^ w₂ +
          (θ * B * Real.exp (-0)) ^ w₁ * (θ * B * Real.exp (-y₂)) ^ w₂ := by
      simp only [Real.one_rpow, one_mul]
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
        Real.mul_rpow (by positivity) (Real.exp_pos _).le]
      calc
        1 + θ * B * Real.exp (-y₁)
          = 1 + (θ * B) * (Real.exp (-0) ^ w₁ * Real.exp (-y₂) ^ w₂) := by rw [hexp_w]
        _ = 1 + ((θ * B) ^ w₁ * (θ * B) ^ w₂) * (Real.exp (-0) ^ w₁ * Real.exp (-y₂) ^ w₂) := by
            rw [h_rpow_split (θ * B) (by positivity)]
        _ = 1 + (θ * B) ^ w₁ * Real.exp (-0) ^ w₁ * ((θ * B) ^ w₂ * Real.exp (-y₂) ^ w₂) := by
            ring
    have finish_le : 1 + θ * B * Real.exp (-y₁) ≤
        (1 + θ * B * Real.exp (-0)) ^ w₁ * (1 + θ * B * Real.exp (-y₂)) ^ w₂ →
        f θ y₁ / (N 0 ^ w₁ * N y₂ ^ w₂) ≤ w₁ * (f θ 0 / N 0) + w₂ * (f θ y₂ / N y₂) := fun hu1 ↦ by
      have huq := Real.rpow_le_rpow (by positivity) hu1 (by linarith : 0 ≤ q - 1)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity), mul_comm w₁ (q - 1), mul_comm w₂ (q - 1),
        Real.rpow_mul (by positivity), Real.rpow_mul (by positivity)] at huq
      have h1 : f θ y₁ ≤ (1 : ℝ) ^ w₁ * (1 : ℝ) ^ w₂ +
          (K * (1 + θ * B * Real.exp (-0)) ^ (q - 1)) ^ w₁ *
            (K * (1 + θ * B * Real.exp (-y₂)) ^ (q - 1)) ^ w₂ := by
        simp only [Real.one_rpow, one_mul]
        rw [Real.mul_rpow hK_pos.le (by positivity), Real.mul_rpow hK_pos.le (by positivity)]
        calc
          f θ y₁ ≤ 1 + K * (((1 + θ * B * Real.exp (-0)) ^ (q - 1)) ^ w₁ *
              ((1 + θ * B * Real.exp (-y₂)) ^ (q - 1)) ^ w₂) := by
            dsimp only [f]; linarith [mul_le_mul_of_nonneg_left huq hK_pos.le]
          _ = 1 + (K ^ w₁ * K ^ w₂) * (((1 + θ * B * Real.exp (-0)) ^ (q - 1)) ^ w₁ *
              ((1 + θ * B * Real.exp (-y₂)) ^ (q - 1)) ^ w₂) := by rw [h_rpow_split K hK_pos.le]
          _ = _ := by ring
      have hf_le := h1.trans (holder_two_terms_le hw₁.le hw₂.le hw_sum zero_le_one (by positivity)
        zero_le_one (by positivity))
      have ham := two_am_gm_le (u := f θ 0 / N 0) (v := f θ y₂ / N y₂) hw₁.le hw₂.le hw_sum
        (div_nonneg (by positivity) hN0_pos.le) (div_nonneg (by positivity) hNy2_pos.le)
      rw [Real.div_rpow (by positivity) hN0_pos.le,
        Real.div_rpow (by positivity) hNy2_pos.le] at ham
      have hf_le' : f θ y₁ ≤ f θ 0 ^ w₁ * f θ y₂ ^ w₂ := hf_le
      have hdiv_le := div_le_div_of_nonneg_right hf_le'
        (mul_pos (Real.rpow_pos_of_pos hN0_pos w₁) (Real.rpow_pos_of_pos hNy2_pos w₂)).le
      calc
        f θ y₁ / (N 0 ^ w₁ * N y₂ ^ w₂) ≤ f θ 0 ^ w₁ * f θ y₂ ^ w₂ / (N 0 ^ w₁ * N y₂ ^ w₂) :=
          hdiv_le
        _ = f θ 0 ^ w₁ / N 0 ^ w₁ * (f θ y₂ ^ w₂ / N y₂ ^ w₂) := by ring
        _ ≤ w₁ * (f θ 0 / N 0) + w₂ * (f θ y₂ / N y₂) := ham
    refine ⟨finish_le (hid ▸ holder_two_terms_le hw₁.le hw₂.le hw_sum zero_le_one (by positivity)
      zero_le_one (by positivity)), fun hθ_pos ↦ ?_⟩
    have hy2_pos : 0 < y₂ := mul_pos hs_pos (Real.log_pos ha)
    have hexp_lt : Real.exp (-y₂) < Real.exp (-0) := Real.exp_lt_exp.mpr (by linarith)
    have hne : (1 : ℝ) / (1 + θ * B * Real.exp (-0)) ≠ 1 / (1 + θ * B * Real.exp (-y₂)) :=
      ne_of_lt (one_div_lt_one_div_of_lt (by positivity) (by gcongr))
    have hu1_lt : 1 + θ * B * Real.exp (-y₁) <
        (1 + θ * B * Real.exp (-0)) ^ w₁ * (1 + θ * B * Real.exp (-y₂)) ^ w₂ := by
      rw [hid]
      exact holder_two_terms_lt hw₁ hw₂ hw_sum zero_le_one (by positivity) zero_le_one
        (by positivity) (by positivity) (by positivity) hne
    have huq := Real.rpow_lt_rpow (by positivity) hu1_lt (sub_pos.mpr hq_gt)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity), mul_comm w₁ (q - 1), mul_comm w₂ (q - 1),
      Real.rpow_mul (by positivity), Real.rpow_mul (by positivity)] at huq
    have h1 : f θ y₁ < (1 : ℝ) ^ w₁ * (1 : ℝ) ^ w₂ +
        (K * (1 + θ * B * Real.exp (-0)) ^ (q - 1)) ^ w₁ *
          (K * (1 + θ * B * Real.exp (-y₂)) ^ (q - 1)) ^ w₂ := by
      simp only [Real.one_rpow, one_mul]
      rw [Real.mul_rpow hK_pos.le (by positivity), Real.mul_rpow hK_pos.le (by positivity)]
      calc
        f θ y₁ < 1 + K * (((1 + θ * B * Real.exp (-0)) ^ (q - 1)) ^ w₁ *
            ((1 + θ * B * Real.exp (-y₂)) ^ (q - 1)) ^ w₂) := by
          dsimp only [f]; linarith [mul_lt_mul_of_pos_left huq hK_pos]
        _ = 1 + (K ^ w₁ * K ^ w₂) * (((1 + θ * B * Real.exp (-0)) ^ (q - 1)) ^ w₁ *
            ((1 + θ * B * Real.exp (-y₂)) ^ (q - 1)) ^ w₂) := by rw [h_rpow_split K hK_pos.le]
        _ = _ := by ring
    have hf_lt := h1.trans_le (holder_two_terms_le hw₁.le hw₂.le hw_sum zero_le_one (by positivity)
      zero_le_one (by positivity))
    have ham := two_am_gm_le (u := f θ 0 / N 0) (v := f θ y₂ / N y₂) hw₁.le hw₂.le hw_sum
      (div_nonneg (by positivity) hN0_pos.le) (div_nonneg (by positivity) hNy2_pos.le)
    rw [Real.div_rpow (by positivity) hN0_pos.le,
      Real.div_rpow (by positivity) hNy2_pos.le] at ham
    have hf_lt' : f θ y₁ < f θ 0 ^ w₁ * f θ y₂ ^ w₂ := hf_lt
    have hdiv_lt := div_lt_div_of_pos_right hf_lt'
      (mul_pos (Real.rpow_pos_of_pos hN0_pos w₁) (Real.rpow_pos_of_pos hNy2_pos w₂))
    calc
      f θ y₁ / (N 0 ^ w₁ * N y₂ ^ w₂) < f θ 0 ^ w₁ * f θ y₂ ^ w₂ / (N 0 ^ w₁ * N y₂ ^ w₂) :=
        hdiv_lt
      _ = f θ 0 ^ w₁ / N 0 ^ w₁ * (f θ y₂ ^ w₂ / N y₂ ^ w₂) := by ring
      _ ≤ w₁ * (f θ 0 / N 0) + w₂ * (f θ y₂ / N y₂) := ham
  have hint_lt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one ((hf_cont y₁).div_const _)
    ((continuousOn_const.mul ((hf_cont 0).div_const _)).add
      (continuousOn_const.mul ((hf_cont y₂).div_const _)))
    (fun θ hθ ↦ (hf_pt θ hθ.1.le).1)
    ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, (hf_pt (1 / 2) (by norm_num)).2 (by norm_num)⟩
  simp only [Pi.add_apply, Pi.mul_apply] at hint_lt
  have hL_int : (∫ θ in (0 : ℝ)..1, f θ y₁ / (N 0 ^ w₁ * N y₂ ^ w₂)) =
      N y₁ / (N 0 ^ w₁ * N y₂ ^ w₂) := intervalIntegral.integral_div _ _
  have hR_int : (∫ θ in (0 : ℝ)..1, w₁ * (f θ 0 / N 0) + w₂ * (f θ y₂ / N y₂)) = 1 := by
    have h1 := (((hf_cont 0).div_const (N 0)).const_mul w₁).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) zero_le_one
    have h2 := (((hf_cont y₂).div_const (N y₂)).const_mul w₂).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) zero_le_one
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      intervalIntegral.integral_div]
    change w₁ * (N 0 / N 0) + w₂ * (N y₂ / N y₂) = 1
    rw [div_self hN0_pos.ne', div_self hNy2_pos.ne', mul_one, mul_one, hw_sum]
  rw [hL_int, hR_int, div_lt_one
    (mul_pos (Real.rpow_pos_of_pos hN0_pos _) (Real.rpow_pos_of_pos hNy2_pos _))] at hint_lt
  rw [hNy1, hN0, hNy2, Real.div_rpow hA1_pos.le (pow_nonneg ha0.le _),
    Real.div_rpow hA2_pos.le (Real.rpow_pos_of_pos ha0 _).le] at hint_lt
  have hden_eq : (a ^ (s - 1 : ℕ)) ^ w₁ * (a ^ ((s : ℝ) * q - 1)) ^ w₂ =
      a ^ (((s : ℝ) - 1) * q) := by
    rw [← Real.rpow_natCast a (s - 1), ← Real.rpow_mul ha0.le, ← Real.rpow_mul ha0.le,
      ← Real.rpow_add ha0, Nat.cast_sub (by omega), Nat.cast_one]
    congr 1; simp only [w₁, w₂]; field_simp [hs_pos.ne']; ring
  have hR_eq : (A₁ ^ w₁ / (a ^ (s - 1 : ℕ)) ^ w₁) * (A₂ ^ w₂ / (a ^ ((s : ℝ) * q - 1)) ^ w₂) =
      (A₁ ^ w₁ * A₂ ^ w₂) / a ^ (((s : ℝ) - 1) * q) := by
    rw [← hden_eq]; ring
  rw [hR_eq] at hint_lt
  exact (div_lt_div_iff_of_pos_right (Real.rpow_pos_of_pos ha0 _)).mp hint_lt

/-- Equality case ($r = D$ and $r^- = D$) of the master local edge inequality. -/
lemma edge_local_ineq_eq {a b : ℝ} (ha : 1 < a) (hb : 1 < b) {D s : ℕ} (hD : 1 ≤ D) (hs : 2 ≤ s) :
    let rp := D - D
    let u_fac := (a ^ D + b ^ rp - 1) ^ (1 / (D : ℝ)) / F_edge a b D D ^ rp
    let t1 := ((F_edge a b D (s - 1 : ℕ) / F_edge a b D s) ^ (s - 1) / F_edge a b D s) ^ D
    let t2 := (a - 1) *
      (u_fac ^ (((s : ℝ) - 1) / D) / (F_edge a b D s ^ (s - 1) * F_edge a b D s)) ^ D
    t1 + t2 = 1 := by
  dsimp only
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hs1_pos : (0 : ℝ) < (s - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hbD_gt : 1 < b ^ D := one_lt_pow₀ hb (by omega)
  have h1 : 0 < a ^ (s - 1 : ℕ) + b ^ D - 1 := by
    linarith [one_lt_pow₀ ha (by omega : s - 1 ≠ 0), hbD_gt]
  have h2 : 0 < a ^ s + b ^ D - 1 := by linarith [one_lt_pow₀ ha (by omega : s ≠ 0), hbD_gt]
  have hf1 : F_edge a b D (s - 1 : ℕ) ^ ((s - 1) * D) = a ^ (s - 1 : ℕ) + b ^ D - 1 := by
    rw [F_edge_def, Real.rpow_natCast, Real.rpow_natCast,
      ← Real.rpow_natCast ((a ^ (s - 1 : ℕ) + b ^ D - 1) ^ _) ((s - 1) * D),
      ← Real.rpow_mul h1.le, Nat.cast_mul, mul_comm (D : ℝ),
      one_div_mul_cancel (mul_ne_zero hs1_pos.ne' hD_pos.ne'), Real.rpow_one]
  have hf2 : F_edge a b D s ^ (s * D) = a ^ s + b ^ D - 1 := by
    rw [F_edge_def, Real.rpow_natCast, Real.rpow_natCast,
      ← Real.rpow_natCast ((a ^ s + b ^ D - 1) ^ _) (s * D),
      ← Real.rpow_mul h2.le, Nat.cast_mul, mul_comm (D : ℝ),
      one_div_mul_cancel (mul_ne_zero hs_pos.ne' hD_pos.ne'), Real.rpow_one]
  have hu : ((a ^ D + b ^ (D - D) - 1) ^ (1 / (D : ℝ)) / F_edge a b D D ^ (D - D)) = a := by
    rw [Nat.sub_self, pow_zero, pow_zero, div_one, add_sub_cancel_right,
      ← Real.rpow_natCast a D, ← Real.rpow_mul ha0.le, mul_one_div_cancel hD_pos.ne', Real.rpow_one]
  have hu_pow : (a ^ (((s : ℝ) - 1) / D)) ^ D = a ^ (s - 1 : ℕ) := by
    rw [← Real.rpow_natCast _ D, ← Real.rpow_mul ha0.le, div_mul_cancel₀ _ hD_pos.ne',
      ← Nat.cast_one, ← Nat.cast_sub (by omega), Real.rpow_natCast]
  have hpow_sd : (s - 1) * D + D = s * D := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left D (by omega))]
  have ht1 : ((F_edge a b D (s - 1 : ℕ) / F_edge a b D s) ^ (s - 1) / F_edge a b D s) ^ D =
      (a ^ (s - 1 : ℕ) + b ^ D - 1) / (a ^ s + b ^ D - 1) := by
    simp only [div_pow, ← pow_mul]
    rw [div_div, ← pow_add, hpow_sd, hf1, hf2]
  have ht2 : (a - 1) * (((a ^ D + b ^ (D - D) - 1) ^ (1 / (D : ℝ)) / F_edge a b D D ^ (D - D)) ^
        (((s : ℝ) - 1) / D) / (F_edge a b D s ^ (s - 1) * F_edge a b D s)) ^ D =
      (a - 1) * a ^ (s - 1 : ℕ) / (a ^ s + b ^ D - 1) := by
    rw [hu, div_pow, hu_pow, mul_pow, ← pow_mul, ← pow_add, hpow_sd, hf2, mul_div_assoc']
  rw [ht1, ht2, ← add_div]
  have hnum : (a ^ (s - 1 : ℕ) + b ^ D - 1) + (a - 1) * a ^ (s - 1 : ℕ) = a ^ s + b ^ D - 1 := by
    have hpow : a ^ s = a * a ^ (s - 1 : ℕ) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    linarith [hpow]
  rw [hnum, div_self h2.ne']

/-- Strict master local edge inequality whenever `r < D ∨ rm < r`. -/
lemma edge_local_ineq_lt {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    {D r rm s : ℕ} (hs : 2 ≤ s) (hrm : 1 ≤ rm) (hrmr : rm ≤ r) (hrD : r ≤ D)
    (hneq : r < D ∨ rm < r) :
    let rp := r - rm
    let u_fac := (a ^ D + b ^ rp - 1) ^ (1 / (D : ℝ)) / F_edge a b r D ^ rp
    let t1 := ((F_edge a b r (s - 1 : ℕ) / F_edge a b r s) ^ (s - 1) / F_edge a b D s) ^ D
    let t2 := (a - 1) *
      (u_fac ^ (((s : ℝ) - 1) / rm) / (F_edge a b r s ^ (s - 1) * F_edge a b D s)) ^ D
    t1 + t2 < 1 := by
  dsimp only
  set rp : ℕ := r - rm
  set u_fac : ℝ := (a ^ D + b ^ rp - 1) ^ (1 / (D : ℝ)) / F_edge a b r D ^ rp
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hr : 1 ≤ r := hrm.trans hrmr
  have hD : 1 ≤ D := hr.trans hrD
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hu_nonneg : 0 ≤ u_fac := div_nonneg (Real.rpow_nonneg
      (by linarith [one_lt_pow₀ ha (by omega : D ≠ 0), one_le_pow₀ hb.le (n := rp)]) _)
    (pow_nonneg (F_edge_pos ha.le hb.le (Nat.cast_nonneg r) (Nat.cast_nonneg D)).le _)
  have hF_rs_pos := F_edge_pos ha.le hb.le (Nat.cast_nonneg r) (Nat.cast_nonneg s)
  have hF_Ds_pos := F_edge_pos ha.le hb.le (Nat.cast_nonneg D) (Nat.cast_nonneg s)
  have hden_pos : 0 < (F_edge a b r s ^ (s - 1) * F_edge a b D s) ^ D := by positivity
  have hs_ge2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  rcases eq_or_lt_of_le hrD with rfl | hr_lt
  · have hrm_lt : rm < r := hneq.resolve_left (lt_irrefl r)
    have helim := rminus_eliminating_lt ha hb hD hrm hrm_lt
    have hpow_exp : (0 : ℝ) < ((s : ℝ) - 1) * (r : ℝ) := mul_pos (by linarith) hr_pos
    have hpow_lt := Real.rpow_lt_rpow (Real.rpow_nonneg hu_nonneg _) helim hpow_exp
    have hu_lhs : ((u_fac ^ (1 / (rm : ℝ))) ^ (((s : ℝ) - 1) * (r : ℝ))) =
        (u_fac ^ (((s : ℝ) - 1) / rm)) ^ r := by
      rw [← Real.rpow_mul hu_nonneg, ← Real.rpow_natCast _ r, ← Real.rpow_mul hu_nonneg]
      congr 1; ring
    have ha_rhs : (a ^ (1 / (r : ℝ))) ^ (((s : ℝ) - 1) * (r : ℝ)) = a ^ (s - 1 : ℕ) := by
      rw [← Real.rpow_mul ha0.le,
        show (1 / (r : ℝ)) * (((s : ℝ) - 1) * (r : ℝ)) = (s : ℝ) - 1 by field_simp [hr_pos.ne'],
        ← Nat.cast_one, ← Nat.cast_sub (by omega), Real.rpow_natCast]
    rw [hu_lhs, ha_rhs] at hpow_lt
    have ha_pow : (a ^ (((s : ℝ) - 1) / r)) ^ r = a ^ (s - 1 : ℕ) := by
      rw [← Real.rpow_natCast _ r, ← Real.rpow_mul ha0.le, div_mul_cancel₀ _ hr_pos.ne',
        ← Nat.cast_one, ← Nat.cast_sub (by omega), Real.rpow_natCast]
    have ht2_lt : (a - 1) * (u_fac ^ (((s : ℝ) - 1) / rm) /
          (F_edge a b r s ^ (s - 1) * F_edge a b r s)) ^ r <
        (a - 1) * (a ^ (((s : ℝ) - 1) / r) / (F_edge a b r s ^ (s - 1) * F_edge a b r s)) ^ r := by
      rw [div_pow, div_pow, ha_pow]
      exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hpow_lt hden_pos) (sub_pos.mpr ha)
    have heq := edge_local_ineq_eq ha hb hD hs
    dsimp only at heq
    have hu_base : ((a ^ r + b ^ (r - r) - 1) ^ (1 / (r : ℝ)) / F_edge a b r r ^ (r - r)) = a := by
      rw [Nat.sub_self, pow_zero, pow_zero, div_one, add_sub_cancel_right,
        ← Real.rpow_natCast a r, ← Real.rpow_mul ha0.le, mul_one_div_cancel hr_pos.ne',
        Real.rpow_one]
    rw [hu_base] at heq; linarith
  · set q : ℝ := (D : ℝ) / (r : ℝ)
    have helim := rminus_eliminating_le ha hb hD hrm hrmr
    have hpow_exp : (0 : ℝ) < ((s : ℝ) - 1) * (D : ℝ) := mul_pos (by linarith) hD_pos
    have hpow_le := Real.rpow_le_rpow (Real.rpow_nonneg hu_nonneg _) helim hpow_exp.le
    have hu_lhs : ((u_fac ^ (1 / (rm : ℝ))) ^ (((s : ℝ) - 1) * (D : ℝ))) =
        (u_fac ^ (((s : ℝ) - 1) / rm)) ^ D := by
      rw [← Real.rpow_mul hu_nonneg, ← Real.rpow_natCast _ D, ← Real.rpow_mul hu_nonneg]
      congr 1; ring
    have ha_rhs : (a ^ (1 / (r : ℝ))) ^ (((s : ℝ) - 1) * (D : ℝ)) =
        a ^ (((s : ℝ) - 1) * q) := by
      rw [← Real.rpow_mul ha0.le]; congr 1; simp only [q]; ring
    rw [hu_lhs, ha_rhs] at hpow_le
    have ht2_le : (a - 1) * (u_fac ^ (((s : ℝ) - 1) / rm) /
          (F_edge a b r s ^ (s - 1) * F_edge a b D s)) ^ D ≤
        (a - 1) * a ^ (((s : ℝ) - 1) * q) / (F_edge a b r s ^ (s - 1) * F_edge a b D s) ^ D := by
      rw [div_pow, ← mul_div_assoc']
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow_le hden_pos.le)
        (sub_pos.mpr ha).le
    obtain ⟨hA2_pos, hhold_gt⟩ := holder_kernel_strict_gt ha hb hs hr hr_lt
    set A₁ : ℝ := a ^ (s - 1 : ℕ) + b ^ D - 1
    set A₂ : ℝ := (a ^ s + b ^ r - 1) ^ q - (a - 1) * a ^ ((s : ℝ) * q - 1)
    have hA1_pos : 0 < A₁ := by
      dsimp only [A₁]
      linarith [one_lt_pow₀ ha (by omega : s - 1 ≠ 0), one_lt_pow₀ hb (by omega : D ≠ 0)]
    set w₁ : ℝ := 1 / (s : ℝ)
    set w₂ : ℝ := ((s : ℝ) - 1) / (s : ℝ)
    have hw₁ : 0 < w₁ := div_pos zero_lt_one hs_pos
    have hw₂ : 0 < w₂ := div_pos (by linarith) hs_pos
    have hw_sum : w₁ + w₂ = 1 := by
      simp only [w₁, w₂]; rw [← add_div, add_sub_cancel, div_self hs_pos.ne']
    set Y₁ : ℝ := (a - 1) * a ^ (s - 1 : ℕ)
    set Y₂ : ℝ := (a - 1) * a ^ ((s : ℝ) * q - 1)
    have hhold2 := holder_two_terms_le (B₁ := A₁) (C₁ := Y₁) (B₂ := A₂) (C₂ := Y₂)
      hw₁.le hw₂.le hw_sum hA1_pos.le (by positivity) hA2_pos.le (by positivity)
    have hY_eq : Y₁ ^ w₁ * Y₂ ^ w₂ = (a - 1) * a ^ (((s : ℝ) - 1) * q) := by
      have ha1 : 0 < a - 1 := sub_pos.mpr ha
      rw [Real.mul_rpow ha1.le (pow_nonneg ha0.le _),
        Real.mul_rpow ha1.le (Real.rpow_pos_of_pos ha0 _).le]
      calc
        _ = ((a - 1) ^ w₁ * (a - 1) ^ w₂) *
            ((a ^ (s - 1 : ℕ)) ^ w₁ * (a ^ ((s : ℝ) * q - 1)) ^ w₂) := by ring
        _ = (a - 1) * a ^ (((s : ℝ) - 1) * q) := by
          rw [← Real.rpow_add ha1, hw_sum, Real.rpow_one, ← Real.rpow_natCast a (s - 1),
            ← Real.rpow_mul ha0.le, ← Real.rpow_mul ha0.le, ← Real.rpow_add ha0,
            Nat.cast_sub (by omega), Nat.cast_one]
          congr 2; simp only [w₁, w₂]; field_simp [hs_pos.ne']; ring
    have hsum1 : A₁ + Y₁ = a ^ s + b ^ D - 1 := by
      have hpow : a ^ s = a * a ^ (s - 1 : ℕ) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      dsimp only [A₁, Y₁]; linarith
    have hsum2 : A₂ + Y₂ = (a ^ s + b ^ r - 1) ^ q := by dsimp only [A₂, Y₂]; ring
    have h_rs_D : ((a ^ s + b ^ r - 1) ^ q) ^ w₂ = (F_edge a b r s ^ (s - 1)) ^ D := by
      have hbase : 0 < a ^ s + b ^ r - 1 := by
        linarith [one_lt_pow₀ ha (by omega : s ≠ 0), one_lt_pow₀ hb (by omega : r ≠ 0)]
      simp only [F_edge_def, Real.rpow_natCast]
      rw [← Real.rpow_natCast _ (s - 1), ← Real.rpow_natCast _ D,
        ← Real.rpow_mul hbase.le, ← Real.rpow_mul hbase.le, ← Real.rpow_mul hbase.le]
      congr 1; simp only [q, w₂]; rw [Nat.cast_sub (by omega), Nat.cast_one]
      field_simp [hs_pos.ne', hr_pos.ne']
    have h_Ds_D : (a ^ s + b ^ D - 1) ^ w₁ = F_edge a b D s ^ D := by
      have hbase : 0 < a ^ s + b ^ D - 1 := by
        linarith [one_lt_pow₀ ha (by omega : s ≠ 0), one_lt_pow₀ hb (by omega : D ≠ 0)]
      rw [F_edge_def, Real.rpow_natCast, Real.rpow_natCast]
      calc
        (a ^ s + b ^ D - 1) ^ w₁
          = (a ^ s + b ^ D - 1) ^ ((1 / ((D : ℝ) * (s : ℝ))) * (D : ℝ)) := by
              congr 1; simp only [w₁]; field_simp [hD_pos.ne', hs_pos.ne']
        _ = ((a ^ s + b ^ D - 1) ^ (1 / ((D : ℝ) * (s : ℝ)))) ^ (D : ℝ) :=
              Real.rpow_mul hbase.le _ _
        _ = ((a ^ s + b ^ D - 1) ^ (1 / ((D : ℝ) * (s : ℝ)))) ^ D := Real.rpow_natCast _ D
    have h_t1_num : F_edge a b r (s - 1 : ℕ) ^ ((s - 1) * D) =
        (a ^ (s - 1 : ℕ) + b ^ r - 1) ^ q := by
      have hbase : 0 < a ^ (s - 1 : ℕ) + b ^ r - 1 := by
        linarith [one_lt_pow₀ ha (by omega : s - 1 ≠ 0), one_lt_pow₀ hb (by omega : r ≠ 0)]
      simp only [F_edge_def, Real.rpow_natCast]
      rw [← Real.rpow_natCast _ ((s - 1) * D), ← Real.rpow_mul hbase.le]; congr 1
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
      have hs1 : (s : ℝ) - 1 ≠ 0 := by linarith
      simp only [q]; field_simp [hr_pos.ne', hs1]
    have ht1_eq : ((F_edge a b r (s - 1 : ℕ) / F_edge a b r s) ^ (s - 1) / F_edge a b D s) ^ D =
        (a ^ (s - 1 : ℕ) + b ^ r - 1) ^ q / (F_edge a b r s ^ (s - 1) * F_edge a b D s) ^ D := by
      simp only [div_pow, mul_pow, ← pow_mul, div_div, h_t1_num]
    rw [ht1_eq]
    have hnum_lt : (a ^ (s - 1 : ℕ) + b ^ r - 1) ^ q + (a - 1) * a ^ (((s : ℝ) - 1) * q) <
        (F_edge a b r s ^ (s - 1) * F_edge a b D s) ^ D := by
      rw [hsum1, hsum2, h_Ds_D, h_rs_D, mul_comm (F_edge a b D s ^ D), ← mul_pow] at hhold2
      change (a ^ (s - 1 : ℕ) + b ^ r - 1) ^ q < A₁ ^ w₁ * A₂ ^ w₂ at hhold_gt
      rw [← hY_eq]
      exact (add_lt_add_left hhold_gt (Y₁ ^ w₁ * Y₂ ^ w₂)).trans_le hhold2
    have hsum_lt : ((a ^ (s - 1 : ℕ) + b ^ r - 1) ^ q + (a - 1) * a ^ (((s : ℝ) - 1) * q)) /
          (F_edge a b r s ^ (s - 1) * F_edge a b D s) ^ D < 1 :=
      (div_lt_one hden_pos).mpr hnum_lt
    rw [add_div] at hsum_lt
    linarith [ht2_le]

/-- Non-strict master local edge inequality for `1 ≤ rm ≤ r ≤ D` and `2 ≤ s`. -/
lemma edge_local_ineq_le {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    {D r rm s : ℕ} (hs : 2 ≤ s) (hrm : 1 ≤ rm) (hrmr : rm ≤ r) (hrD : r ≤ D) :
    let rp := r - rm
    let u_fac := (a ^ D + b ^ rp - 1) ^ (1 / (D : ℝ)) / F_edge a b r D ^ rp
    let t1 := ((F_edge a b r (s - 1 : ℕ) / F_edge a b r s) ^ (s - 1) / F_edge a b D s) ^ D
    let t2 := (a - 1) *
      (u_fac ^ (((s : ℝ) - 1) / rm) / (F_edge a b r s ^ (s - 1) * F_edge a b D s)) ^ D
    t1 + t2 ≤ 1 := by
  by_cases h : r = D ∧ rm = D
  · rcases h with ⟨rfl, rfl⟩
    exact le_of_eq (edge_local_ineq_eq ha hb (hrm.trans hrmr) hs)
  · exact (edge_local_ineq_lt ha hb hs hrm hrmr hrD (by omega)).le

/-- Exact equality characterization `t1 + t2 = 1 ↔ r = D ∧ rm = D` for the master local edge
inequality. -/
lemma edge_local_ineq_eq_one_iff {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    {D r rm s : ℕ} (hs : 2 ≤ s) (hrm : 1 ≤ rm) (hrmr : rm ≤ r) (hrD : r ≤ D) :
    let rp := r - rm
    let u_fac := (a ^ D + b ^ rp - 1) ^ (1 / (D : ℝ)) / F_edge a b r D ^ rp
    let t1 := ((F_edge a b r (s - 1 : ℕ) / F_edge a b r s) ^ (s - 1) / F_edge a b D s) ^ D
    let t2 := (a - 1) *
      (u_fac ^ (((s : ℝ) - 1) / rm) / (F_edge a b r s ^ (s - 1) * F_edge a b D s)) ^ D
    t1 + t2 = 1 ↔ r = D ∧ rm = D := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_contra h
    exact absurd heq (edge_local_ineq_lt ha hb hs hrm hrmr hrD (by omega)).ne
  · rintro ⟨rfl, rfl⟩
    exact edge_local_ineq_eq ha hb (hrm.trans hrmr) hs

end SahLocalEdgeInequality

end Papers.arxiv_2405_18815
