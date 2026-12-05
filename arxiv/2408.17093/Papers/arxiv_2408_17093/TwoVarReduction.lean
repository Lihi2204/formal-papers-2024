module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladan Jaguzović, "On Hollenbeck-Verbitsky
   conjecture for $4/3 < p < 2$ and reverse Riesz-type inequalities for $2<p<4$",
   arXiv:2408.17093, https://arxiv.org/abs/2408.17093. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_17093.TwoVarBoundary

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed

/-!
# Two-Variable Polar Reduction for `arxiv:2408.17093`

Proves the two-variable polar reduction theorems reducing the sign of
`hvPhi r t p (rieszConjExp p)` on `[0, 1] × [-π, π]` to the sign of the one-variable boundary
function `hvF r p (rieszConjExp p)` on `[0, 1]`, for both the direct Riesz range `4 / 3 < p < 2`
and the reverse Riesz range `2 < p < 4`.

## Main results

* `Papers.arxiv_2408_17093.hvPhi_nonneg_of_hvF_nonneg`: reduction `0 ≤ hvF → 0 ≤ hvPhi`
  for `4 / 3 < p < 2`.
* `Papers.arxiv_2408_17093.hvPhi_nonpos_of_hvF_nonpos`: reduction `hvF ≤ 0 → hvPhi ≤ 0`
  for `2 < p < 4`.

## Source correspondence

Formalizes the interior stationary-point analysis and two-variable reductions of
`[Melentijevic_2022, §4.1]` and `[melentijevic-reverse-2025, §4]` cited in `arXiv:2408.17093`,
Section 2 (L163–167) and Section 3 (L575–579), under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_17093

/-! ### Interior Stationary Point Analysis on `(0, 1) × (0, π / p)` -/

private lemma hasDerivAt_hvPhi_left {r t p s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (ht0 : 0 ≤ t) (htpi : t < Real.pi) :
    HasDerivAt (fun x ↦ hvPhi x t p s)
      (-(p / 2) * r ^ (s - 1) * ((1 + r ^ s) / 2) ^ (p / s - 1) +
        p * (r + Real.cos t) * (1 + r ^ 2 + 2 * r * Real.cos t) ^ (p / 2 - 1) /
          (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
        (p / 2) * r ^ (p / 2 - 1) * Real.tan (Real.pi / (2 * p)) * Real.cos (t * p / 2)) r := by
  have hbase : 0 < (1 + r ^ s) / 2 := by positivity
  have hQ : 0 < 1 + r ^ 2 + 2 * r * Real.cos t := quad_pos_of_mem_Ico hr ht0 htpi
  have hdr : HasDerivAt (fun x : ℝ ↦ x ^ s) (1 * s * r ^ (s - 1)) r :=
    (hasDerivAt_id' r).rpow_const (Or.inl hr.ne')
  have hd_pow1 : HasDerivAt (fun x ↦ (1 + x ^ s) / 2) (s * r ^ (s - 1) / 2) r := by
    convert (hdr.const_add 1).div_const 2 using 1
    ring
  have hd1 : HasDerivAt (fun x ↦ -(((1 + x ^ s) / 2) ^ (p / s)))
      (-(p / 2) * r ^ (s - 1) * ((1 + r ^ s) / 2) ^ (p / s - 1)) r := by
    convert (hd_pow1.rpow_const (Or.inl hbase.ne')).fun_neg using 1
    field_simp [hs.ne']
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) ((2 : ℝ) * r ^ (2 - 1 : ℕ)) r :=
    hasDerivAt_pow 2 r
  have hd_Q : HasDerivAt (fun x ↦ 1 + x ^ 2 + 2 * x * Real.cos t) (2 * (r + Real.cos t)) r := by
    have hm : HasDerivAt (fun x : ℝ ↦ 2 * x * Real.cos t) (2 * 1 * Real.cos t) r :=
      ((hasDerivAt_id' r).const_mul 2).mul_const (Real.cos t)
    convert (hsq.const_add 1).fun_add hm using 1
    norm_num
    ring
  have hd2 : HasDerivAt
      (fun x ↦ (1 + x ^ 2 + 2 * x * Real.cos t) ^ (p / 2) /
        (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p))
      (p * (r + Real.cos t) * (1 + r ^ 2 + 2 * r * Real.cos t) ^ (p / 2 - 1) /
        (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p)) r := by
    convert (hd_Q.rpow_const (Or.inl hQ.ne')).div_const
      (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) using 1
    ring
  have hd_rp : HasDerivAt (fun x : ℝ ↦ x ^ (p / 2)) (1 * (p / 2) * r ^ (p / 2 - 1)) r :=
    (hasDerivAt_id' r).rpow_const (Or.inl hr.ne')
  have hd3 : HasDerivAt
      (fun x ↦ x ^ (p / 2) * Real.tan (Real.pi / (2 * p)) * Real.cos (t * p / 2))
      ((p / 2) * r ^ (p / 2 - 1) * Real.tan (Real.pi / (2 * p)) * Real.cos (t * p / 2)) r := by
    convert (hd_rp.mul_const (Real.tan (Real.pi / (2 * p)))).mul_const
      (Real.cos (t * p / 2)) using 1
    ring
  simp only [hvPhi_apply]
  exact (hd1.fun_add hd2).fun_sub hd3

private lemma hvPhi_stationary_eq {r t p s : ℝ} (hr : 0 < r) (hp : 1 < p)
    (ht0 : 0 < t) (htpi : t < Real.pi)
    (hdt : (p * r ^ (p / 2) / 2) *
        (((1 + r ^ 2 + 2 * r * Real.cos t) / r) ^ (p / 2 - 1) *
          (-2 * Real.sin t / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p)) +
          Real.tan (Real.pi / (2 * p)) * Real.sin (t * p / 2)) = 0)
    (hdr : -(p / 2) * r ^ (s - 1) * ((1 + r ^ s) / 2) ^ (p / s - 1) +
        p * (r + Real.cos t) * (1 + r ^ 2 + 2 * r * Real.cos t) ^ (p / 2 - 1) /
          (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
        (p / 2) * r ^ (p / 2 - 1) * Real.tan (Real.pi / (2 * p)) * Real.cos (t * p / 2) = 0) :
    hvPhi r t p s =
      (r ^ (p / 2 - 1) * Real.tan (Real.pi / (2 * p)) / (2 * Real.sin t)) *
        ((1 - r ^ (2 - s)) * Real.sin (t * p / 2) -
          (r ^ (1 - s) - r) * Real.sin (t * (p / 2 - 1))) := by
  set Q := 1 + r ^ 2 + 2 * r * Real.cos t
  set C := 2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p
  set T := Real.tan (Real.pi / (2 * p))
  have hQ : 0 < Q := quad_pos_of_mem_Ico hr ht0.le htpi
  have hC : 0 < C := hvPhi_const_pos hp
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htpi
  have hpr : p * r ^ (p / 2) / 2 ≠ 0 := by positivity
  have hdt' : (Q / r) ^ (p / 2 - 1) * (-2 * Real.sin t / C) + T * Real.sin (t * p / 2) = 0 :=
    (mul_eq_zero.mp hdt).resolve_left hpr
  have hQ_pow : r ^ (p / 2 - 1) * (Q / r) ^ (p / 2 - 1) = Q ^ (p / 2 - 1) := by
    rw [← Real.mul_rpow hr.le (div_nonneg hQ.le hr.le), mul_div_cancel₀ _ hr.ne']
  have hQC : Q ^ (p / 2 - 1) / C =
      r ^ (p / 2 - 1) * T * Real.sin (t * p / 2) / (2 * Real.sin t) := by
    have h1 : (Q / r) ^ (p / 2 - 1) * (2 * Real.sin t / C) = T * Real.sin (t * p / 2) := by
      calc
        (Q / r) ^ (p / 2 - 1) * (2 * Real.sin t / C)
            = -((Q / r) ^ (p / 2 - 1) * (-2 * Real.sin t / C)) := by ring
        _ = T * Real.sin (t * p / 2) := by linarith [hdt']
    have h2 : r ^ (p / 2 - 1) * ((Q / r) ^ (p / 2 - 1) * (2 * Real.sin t / C)) =
        r ^ (p / 2 - 1) * (T * Real.sin (t * p / 2)) := by
      rw [h1]
    have h3 : Q ^ (p / 2 - 1) / C * (2 * Real.sin t) =
        r ^ (p / 2 - 1) * T * Real.sin (t * p / 2) := by
      calc
        Q ^ (p / 2 - 1) / C * (2 * Real.sin t)
            = r ^ (p / 2 - 1) * ((Q / r) ^ (p / 2 - 1) * (2 * Real.sin t / C)) := by
                rw [← hQ_pow]; ring
        _ = r ^ (p / 2 - 1) * T * Real.sin (t * p / 2) := by rw [h2]; ring
    exact (eq_div_iff (by positivity : 2 * Real.sin t ≠ 0)).mpr h3
  have hsin_sub : Real.sin (t * (p / 2 - 1)) =
      Real.sin (t * p / 2) * Real.cos t - Real.cos (t * p / 2) * Real.sin t := by
    rw [show t * (p / 2 - 1) = t * p / 2 - t by ring, Real.sin_sub]
  have hp2_ne : p / 2 ≠ 0 := by positivity
  have hB : r ^ (s - 1) * ((1 + r ^ s) / 2) ^ (p / s - 1) =
      r ^ (p / 2 - 1) * T * (r * Real.sin (t * p / 2) + Real.sin (t * (p / 2 - 1))) /
        Real.sin t := by
    have hdr' : r ^ (s - 1) * ((1 + r ^ s) / 2) ^ (p / s - 1) =
        2 * (r + Real.cos t) * (Q ^ (p / 2 - 1) / C) -
          r ^ (p / 2 - 1) * T * Real.cos (t * p / 2) := by
      have hmul : (p / 2) * (r ^ (s - 1) * ((1 + r ^ s) / 2) ^ (p / s - 1)) =
          (p / 2) * (2 * (r + Real.cos t) * (Q ^ (p / 2 - 1) / C) -
            r ^ (p / 2 - 1) * T * Real.cos (t * p / 2)) := by
        have hlhs : (p / 2) * (r ^ (s - 1) * ((1 + r ^ s) / 2) ^ (p / s - 1)) =
            (p / 2) * r ^ (s - 1) * ((1 + r ^ s) / 2) ^ (p / s - 1) := by ring
        have hrhs : (p / 2) * (2 * (r + Real.cos t) * (Q ^ (p / 2 - 1) / C) -
              r ^ (p / 2 - 1) * T * Real.cos (t * p / 2)) =
            p * (r + Real.cos t) * Q ^ (p / 2 - 1) / C -
              (p / 2) * r ^ (p / 2 - 1) * T * Real.cos (t * p / 2) := by ring
        linarith [hdr, hlhs, hrhs]
      exact mul_left_cancel₀ hp2_ne hmul
    rw [hdr', hQC, hsin_sub]
    field_simp [hsin.ne']
    ring
  have hterm1 : ((1 + r ^ s) / 2) ^ (p / s) =
      ((1 + r ^ s) / 2) * ((1 + r ^ s) / 2) ^ (p / s - 1) := by
    have hbase : 0 < (1 + r ^ s) / 2 := by positivity
    calc
      ((1 + r ^ s) / 2) ^ (p / s) = ((1 + r ^ s) / 2) ^ (1 + (p / s - 1)) := by ring_nf
      _ = ((1 + r ^ s) / 2) ^ (1 : ℝ) * ((1 + r ^ s) / 2) ^ (p / s - 1) :=
          Real.rpow_add hbase 1 (p / s - 1)
      _ = ((1 + r ^ s) / 2) * ((1 + r ^ s) / 2) ^ (p / s - 1) := by rw [Real.rpow_one]
  have hterm2 : Q ^ (p / 2) / C = Q * (Q ^ (p / 2 - 1) / C) := by
    have hQp : Q ^ (p / 2) = Q * Q ^ (p / 2 - 1) := by
      calc
        Q ^ (p / 2) = Q ^ (1 + (p / 2 - 1)) := by ring_nf
        _ = Q ^ (1 : ℝ) * Q ^ (p / 2 - 1) := Real.rpow_add hQ 1 (p / 2 - 1)
        _ = Q * Q ^ (p / 2 - 1) := by rw [Real.rpow_one]
    rw [hQp, mul_div_assoc]
  have hr_half : r ^ (p / 2) = r ^ (p / 2 - 1) * r := by
    calc
      r ^ (p / 2) = r ^ (p / 2 - 1 + 1) := by ring_nf
      _ = r ^ (p / 2 - 1) * r ^ (1 : ℝ) := Real.rpow_add hr (p / 2 - 1) 1
      _ = r ^ (p / 2 - 1) * r := by rw [Real.rpow_one]
  have hr_inv : (r ^ (s - 1))⁻¹ = r ^ (1 - s) := by
    rw [← Real.rpow_neg hr.le]
    congr 1; ring
  have hr_1s_r : r ^ (1 - s) * r = r ^ (2 - s) := by
    calc
      r ^ (1 - s) * r = r ^ (1 - s) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ (1 - s + 1) := (Real.rpow_add hr _ _).symm
      _ = r ^ (2 - s) := by ring_nf
  have hr_s_1s : r ^ s * r ^ (1 - s) = r := by
    calc
      r ^ s * r ^ (1 - s) = r ^ (s + (1 - s)) := (Real.rpow_add hr _ _).symm
      _ = r ^ (1 : ℝ) := by ring_nf
      _ = r := Real.rpow_one r
  have hrs_ne : r ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hB' : ((1 + r ^ s) / 2) ^ (p / s - 1) =
      r ^ (1 - s) * (r ^ (p / 2 - 1) * T *
        (r * Real.sin (t * p / 2) + Real.sin (t * (p / 2 - 1))) / Real.sin t) := by
    calc
      ((1 + r ^ s) / 2) ^ (p / s - 1)
          = (r ^ (s - 1))⁻¹ * (r ^ (s - 1) * ((1 + r ^ s) / 2) ^ (p / s - 1)) := by
              rw [inv_mul_cancel_left₀ hrs_ne]
      _ = r ^ (1 - s) * (r ^ (p / 2 - 1) * T *
            (r * Real.sin (t * p / 2) + Real.sin (t * (p / 2 - 1))) / Real.sin t) := by
              rw [hr_inv, hB]
  rw [hvPhi_apply]
  change -(((1 + r ^ s) / 2) ^ (p / s)) + Q ^ (p / 2) / C -
      r ^ (p / 2) * T * Real.cos (t * p / 2) = _
  rw [hterm1, hterm2, hB', hQC, hr_half]
  have htrig_sub : Real.sin t * Real.cos (t * p / 2) =
      Real.sin (t * p / 2) * Real.cos t - Real.sin (t * (p / 2 - 1)) := by
    linarith [hsin_sub]
  calc
    -((1 + r ^ s) / 2 * (r ^ (1 - s) * (r ^ (p / 2 - 1) * T *
        (r * Real.sin (t * p / 2) + Real.sin (t * (p / 2 - 1))) / Real.sin t))) +
        Q * (r ^ (p / 2 - 1) * T * Real.sin (t * p / 2) / (2 * Real.sin t)) -
        r ^ (p / 2 - 1) * r * T * Real.cos (t * p / 2)
        = (r ^ (p / 2 - 1) * T / (2 * Real.sin t)) *
            (-(r ^ (1 - s) + r ^ s * r ^ (1 - s)) *
              (r * Real.sin (t * p / 2) + Real.sin (t * (p / 2 - 1))) +
              (1 + r ^ 2 + 2 * r * Real.cos t) * Real.sin (t * p / 2) -
              2 * r * (Real.sin t * Real.cos (t * p / 2))) := by
                simp only [Q]; field_simp [hsin.ne']
    _ = (r ^ (p / 2 - 1) * T / (2 * Real.sin t)) *
          ((1 - r ^ (1 - s) * r) * Real.sin (t * p / 2) -
            (r ^ (1 - s) - r) * Real.sin (t * (p / 2 - 1))) := by
          rw [hr_s_1s, htrig_sub]; ring
    _ = (r ^ (p / 2 - 1) * T / (2 * Real.sin t)) *
          ((1 - r ^ (2 - s)) * Real.sin (t * p / 2) -
            (r ^ (1 - s) - r) * Real.sin (t * (p / 2 - 1))) := by
          rw [hr_1s_r]

private lemma mul_sin_le_mul_sin {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 ≤ t)
    (hbt : b * t ≤ Real.pi) : a * Real.sin (b * t) ≤ b * Real.sin (a * t) := by
  let f : ℝ → ℝ := fun x ↦ a * Real.sin (b * x) - b * Real.sin (a * x)
  have hf0 : f 0 = 0 := by simp [f]
  have hd : ∀ x, HasDerivAt f (a * b * (Real.cos (b * x) - Real.cos (a * x))) x := by
    intro x
    have h1 : HasDerivAt (fun y ↦ a * Real.sin (b * y)) (a * (Real.cos (b * x) * b)) x := by
      convert (((hasDerivAt_id' x).const_mul b).sin.const_mul a) using 1
      ring
    have h2 : HasDerivAt (fun y ↦ b * Real.sin (a * y)) (b * (Real.cos (a * x) * a)) x := by
      convert (((hasDerivAt_id' x).const_mul a).sin.const_mul b) using 1
      ring
    convert h1.fun_sub h2 using 1
    ring
  have hanti : AntitoneOn f (Set.Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) ?_ ?_ ?_
    · exact ((continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).sub
        (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)))).continuousOn
    · intro x _
      exact (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      have hax : 0 ≤ a * x := mul_nonneg ha.le hx.1.le
      have hbx : a * x ≤ b * x := mul_le_mul_of_nonneg_right hab hx.1.le
      have hbt' : b * x ≤ Real.pi :=
        le_trans (mul_le_mul_of_nonneg_left hx.2.le (ha.le.trans hab)) hbt
      have hcos : Real.cos (b * x) ≤ Real.cos (a * x) :=
        Real.cos_le_cos_of_nonneg_of_le_pi hax hbt' hbx
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha.le (ha.le.trans hab))
        (sub_nonpos.mpr hcos)
  have hle : f t ≤ f 0 := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  rw [hf0] at hle
  dsimp [f] at hle
  linarith

private def kAux (s r : ℝ) : ℝ := (s - 2) * (1 - r ^ s) - s * (r - r ^ (s - 1))

private def mAux (s r : ℝ) : ℝ := -(s - 2) * r ^ (s - 1) - 1 + (s - 1) * r ^ (s - 2)

private lemma kAux_one (s : ℝ) : kAux s 1 = 0 := by
  simp [kAux]

private lemma mAux_one (s : ℝ) : mAux s 1 = 0 := by
  simp only [mAux, Real.one_rpow, mul_one]
  ring

private lemma hasDerivAt_kAux {s r : ℝ} (hr : 0 < r) :
    HasDerivAt (kAux s) (s * mAux s r) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ s) (1 * s * r ^ (s - 1)) r :=
    (hasDerivAt_id' r).rpow_const (Or.inl hr.ne')
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (s - 1)) (1 * (s - 1) * r ^ (s - 2)) r := by
    convert (hasDerivAt_id' r).rpow_const (Or.inl hr.ne') using 2
    ring_nf
  have hd : HasDerivAt (fun x ↦ (s - 2) * (1 - x ^ s) - s * (x - x ^ (s - 1)))
      ((s - 2) * (-(1 * s * r ^ (s - 1))) - s * (1 - 1 * (s - 1) * r ^ (s - 2))) r :=
    ((h1.const_sub 1).const_mul (s - 2)).fun_sub
      (((hasDerivAt_id' r).fun_sub h2).const_mul s)
  change HasDerivAt (fun x ↦ kAux s x) (s * mAux s r) r
  simp only [kAux]
  convert hd using 1
  simp only [mAux]
  ring

private lemma hasDerivAt_mAux {s r : ℝ} (hr : 0 < r) :
    HasDerivAt (mAux s) ((s - 1) * (s - 2) * r ^ (s - 3) * (1 - r)) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (s - 1)) (1 * (s - 1) * r ^ (s - 2)) r := by
    convert (hasDerivAt_id' r).rpow_const (Or.inl hr.ne') using 2
    ring_nf
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (s - 2)) (1 * (s - 2) * r ^ (s - 3)) r := by
    convert (hasDerivAt_id' r).rpow_const (Or.inl hr.ne') using 2
    ring_nf
  have hd : HasDerivAt (fun x ↦ -(s - 2) * x ^ (s - 1) - 1 + (s - 1) * x ^ (s - 2))
      (-(s - 2) * (1 * (s - 1) * r ^ (s - 2)) + (s - 1) * (1 * (s - 2) * r ^ (s - 3))) r :=
    ((h1.const_mul (-(s - 2))).sub_const 1).fun_add (h2.const_mul (s - 1))
  change HasDerivAt (fun x ↦ mAux s x) _ r
  simp only [mAux]
  convert hd using 1
  have hr_pow : r ^ (s - 2) = r ^ (s - 3) * r := by
    calc
      r ^ (s - 2) = r ^ (s - 3 + 1) := by ring_nf
      _ = r ^ (s - 3) * r ^ (1 : ℝ) := Real.rpow_add hr (s - 3) 1
      _ = r ^ (s - 3) * r := by rw [Real.rpow_one]
  rw [hr_pow]
  ring

private lemma kAux_nonneg_of_gt_two {s r : ℝ} (hs : 2 < s) (hr0 : 0 < r) (hr1 : r < 1) :
    0 ≤ kAux s r := by
  have hm_mono : MonotoneOn (mAux s) (Set.Ioc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) ?_ ?_ ?_
    · intro x hx
      exact (hasDerivAt_mAux hx.1).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) 1 :=
        interior_Icc (a := (0 : ℝ)) (b := 1) ▸ interior_mono Set.Ioc_subset_Icc_self hx
      exact (hasDerivAt_mAux hx'.1).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) 1 :=
        interior_Icc (a := (0 : ℝ)) (b := 1) ▸ interior_mono Set.Ioc_subset_Icc_self hx
      rw [(hasDerivAt_mAux hx'.1).deriv]
      have hr3 : 0 ≤ x ^ (s - 3) := (Real.rpow_pos_of_pos hx'.1 _).le
      exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hr3)
        (by linarith [hx'.2])
  have hk_anti : AntitoneOn (kAux s) (Set.Ioc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
    · intro x hx
      exact (hasDerivAt_kAux hx.1).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) 1 :=
        interior_Icc (a := (0 : ℝ)) (b := 1) ▸ interior_mono Set.Ioc_subset_Icc_self hx
      exact (hasDerivAt_kAux hx'.1).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) 1 :=
        interior_Icc (a := (0 : ℝ)) (b := 1) ▸ interior_mono Set.Ioc_subset_Icc_self hx
      rw [(hasDerivAt_kAux hx'.1).deriv]
      have hm : mAux s x ≤ mAux s 1 := hm_mono ⟨hx'.1, hx'.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hx'.2.le
      rw [mAux_one] at hm
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hm
  have h := hk_anti ⟨hr0, hr1.le⟩ ⟨zero_lt_one, le_rfl⟩ hr1.le
  rwa [kAux_one] at h

private lemma kAux_nonpos_of_lt_two {s r : ℝ} (hs1 : 1 < s) (hs2 : s < 2)
    (hr0 : 0 < r) (hr1 : r < 1) : kAux s r ≤ 0 := by
  have hm_anti : AntitoneOn (mAux s) (Set.Ioc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
    · intro x hx
      exact (hasDerivAt_mAux hx.1).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) 1 :=
        interior_Icc (a := (0 : ℝ)) (b := 1) ▸ interior_mono Set.Ioc_subset_Icc_self hx
      exact (hasDerivAt_mAux hx'.1).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) 1 :=
        interior_Icc (a := (0 : ℝ)) (b := 1) ▸ interior_mono Set.Ioc_subset_Icc_self hx
      rw [(hasDerivAt_mAux hx'.1).deriv]
      have hr3 : 0 ≤ x ^ (s - 3) := (Real.rpow_pos_of_pos hx'.1 _).le
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) hr3)
        (by linarith [hx'.2])
  have hk_mono : MonotoneOn (kAux s) (Set.Ioc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) ?_ ?_ ?_
    · intro x hx
      exact (hasDerivAt_kAux hx.1).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) 1 :=
        interior_Icc (a := (0 : ℝ)) (b := 1) ▸ interior_mono Set.Ioc_subset_Icc_self hx
      exact (hasDerivAt_kAux hx'.1).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) 1 :=
        interior_Icc (a := (0 : ℝ)) (b := 1) ▸ interior_mono Set.Ioc_subset_Icc_self hx
      rw [(hasDerivAt_kAux hx'.1).deriv]
      have hm : mAux s 1 ≤ mAux s x := hm_anti ⟨hx'.1, hx'.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hx'.2.le
      rw [mAux_one] at hm
      exact mul_nonneg (by linarith) hm
  have h := hk_mono ⟨hr0, hr1.le⟩ ⟨zero_lt_one, le_rfl⟩ hr1.le
  rwa [kAux_one] at h

private lemma hvPhi_nonneg_of_stationary {p r t : ℝ} (hp1 : 4 / 3 < p) (hp2 : p < 2)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) (Real.pi / p))
    (hmin : IsMinOn (fun x : ℝ × ℝ ↦ hvPhi x.1 x.2 p (rieszConjExp p))
      (Set.Icc 0 1 ×ˢ Set.Icc 0 (Real.pi / p)) (r, t)) :
    0 ≤ hvPhi r t p (rieszConjExp p) := by
  set s := rieszConjExp p
  have hp : 1 < p := by linarith
  have hs : 2 < s ∧ s < 4 := rieszConjExp_mem_Ioo_two_four hp1 hp2
  have hs_pos : 0 < s := by linarith
  have hpi_lt : Real.pi / p < Real.pi := div_lt_self Real.pi_pos hp
  have htpi : t < Real.pi := ht.2.trans hpi_lt
  have hmin_t : IsMinOn (fun y ↦ hvPhi r y p s) (Set.Icc 0 (Real.pi / p)) t :=
    isMinOn_iff.mpr fun y hy ↦ isMinOn_iff.mp hmin (r, y) ⟨⟨hr.1.le, hr.2.le⟩, hy⟩
  have hmin_r : IsMinOn (fun x ↦ hvPhi x t p s) (Set.Icc 0 1) r :=
    isMinOn_iff.mpr fun x hx ↦ isMinOn_iff.mp hmin (x, t) ⟨hx, ⟨ht.1.le, ht.2.le⟩⟩
  have hdt :=
    (hmin_t.isLocalMin (Icc_mem_nhds ht.1 ht.2)).hasDerivAt_eq_zero
      (hasDerivAt_hvPhi_right hr.1 ht.1.le htpi)
  have hdr :=
    (hmin_r.isLocalMin (Icc_mem_nhds hr.1 hr.2)).hasDerivAt_eq_zero
      (hasDerivAt_hvPhi_left hr.1 hs_pos ht.1.le htpi)
  rw [hvPhi_stationary_eq hr.1 hp ht.1 htpi hdt hdr]
  have hsin_t : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 htpi
  have hpref : 0 ≤ r ^ (p / 2 - 1) * Real.tan (Real.pi / (2 * p)) / (2 * Real.sin t) :=
    div_nonneg (mul_nonneg (Real.rpow_pos_of_pos hr.1 _).le (tan_pi_div_two_mul_pos hp).le)
      (by linarith)
  refine mul_nonneg hpref ?_
  have ha : 0 < 1 - p / 2 := by linarith
  have hab : 1 - p / 2 ≤ p / 2 := by linarith
  have hbt : (p / 2) * t ≤ Real.pi := by
    have htp : t * p < Real.pi := (lt_div_iff₀ (by linarith)).mp ht.2
    rw [show (p / 2) * t = t * p / 2 by ring]
    linarith [Real.pi_pos]
  have htrig := mul_sin_le_mul_sin ha hab ht.1.le hbt
  have hsin_neg : Real.sin (t * (p / 2 - 1)) = -Real.sin ((1 - p / 2) * t) := by
    rw [show t * (p / 2 - 1) = -((1 - p / 2) * t) by ring, Real.sin_neg]
  have hsin_a : 0 < Real.sin ((1 - p / 2) * t) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos ha ht.1
    · nlinarith [htpi, Real.pi_pos]
  have hk := kAux_nonneg_of_gt_two hs.1 hr.1 hr.2
  have hr_s1_pos : 0 < r ^ (s - 1) := Real.rpow_pos_of_pos hr.1 _
  have hr_2s : r ^ (s - 1) * (r ^ (2 - s) - 1) = r - r ^ (s - 1) := by
    have h1 : r ^ (s - 1) * r ^ (2 - s) = r := by
      rw [← Real.rpow_add hr.1, show s - 1 + (2 - s) = 1 by ring, Real.rpow_one]
    linarith
  have hr_1s : r ^ (s - 1) * (r ^ (1 - s) - r) = 1 - r ^ s := by
    have h1 : r ^ (s - 1) * r ^ (1 - s) = 1 := by
      rw [← Real.rpow_add hr.1, show s - 1 + (1 - s) = 0 by ring, Real.rpow_zero]
    have h2 : r ^ (s - 1) * r = r ^ s := by
      calc
        r ^ (s - 1) * r = r ^ (s - 1) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = r ^ (s - 1 + 1) := (Real.rpow_add hr.1 _ _).symm
        _ = r ^ s := by ring_nf
    linarith
  have hk_mul : (r ^ (2 - s) - 1) * s ≤ (r ^ (1 - s) - r) * (s - 2) := by
    have hmul : r ^ (s - 1) * ((r ^ (2 - s) - 1) * s) ≤
        r ^ (s - 1) * ((r ^ (1 - s) - r) * (s - 2)) := by
      have hL : r ^ (s - 1) * ((r ^ (2 - s) - 1) * s) = s * (r - r ^ (s - 1)) := by
        rw [← mul_assoc, hr_2s]; ring
      have hR : r ^ (s - 1) * ((r ^ (1 - s) - r) * (s - 2)) = (s - 2) * (1 - r ^ s) := by
        rw [← mul_assoc, hr_1s]; ring
      rw [hL, hR]
      dsimp [kAux] at hk
      linarith
    exact le_of_mul_le_mul_left hmul hr_s1_pos
  have hr_2s_gt : 0 ≤ r ^ (2 - s) - 1 := by
    have h1 : 1 ≤ r ^ (2 - s) := by
      have h := Real.rpow_le_rpow_of_nonpos hr.1 hr.2.le (by linarith : 2 - s ≤ 0)
      simpa using h
    linarith
  have hs_ratio : (1 - p / 2) * s = (p / 2) * (s - 2) := by
    simp only [s, rieszConjExp_apply]
    field_simp [show p - 1 ≠ 0 by linarith]
    ring
  rw [hsin_neg]
  have hfinal : (r ^ (2 - s) - 1) * Real.sin (t * p / 2) ≤
      (r ^ (1 - s) - r) * Real.sin ((1 - p / 2) * t) := by
    have hmul1 : (1 - p / 2) * s * ((r ^ (2 - s) - 1) * Real.sin (t * p / 2)) ≤
        (p / 2) * s * ((r ^ (2 - s) - 1) * Real.sin ((1 - p / 2) * t)) := by
      calc
        (1 - p / 2) * s * ((r ^ (2 - s) - 1) * Real.sin (t * p / 2))
            = s * (r ^ (2 - s) - 1) * ((1 - p / 2) * Real.sin ((p / 2) * t)) := by ring
        _ ≤ s * (r ^ (2 - s) - 1) * ((p / 2) * Real.sin ((1 - p / 2) * t)) :=
            mul_le_mul_of_nonneg_left htrig (mul_nonneg hs_pos.le hr_2s_gt)
        _ = (p / 2) * s * ((r ^ (2 - s) - 1) * Real.sin ((1 - p / 2) * t)) := by ring
    have hmul2 : (p / 2) * ((r ^ (2 - s) - 1) * s) * Real.sin ((1 - p / 2) * t) ≤
        (p / 2) * ((r ^ (1 - s) - r) * (s - 2)) * Real.sin ((1 - p / 2) * t) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk_mul (by positivity)) hsin_a.le
    have hcomb : (1 - p / 2) * s * ((r ^ (2 - s) - 1) * Real.sin (t * p / 2)) ≤
        (1 - p / 2) * s * ((r ^ (1 - s) - r) * Real.sin ((1 - p / 2) * t)) := by
      calc
        (1 - p / 2) * s * ((r ^ (2 - s) - 1) * Real.sin (t * p / 2))
            ≤ (p / 2) * s * ((r ^ (2 - s) - 1) * Real.sin ((1 - p / 2) * t)) := hmul1
        _ = (p / 2) * ((r ^ (2 - s) - 1) * s) * Real.sin ((1 - p / 2) * t) := by ring
        _ ≤ (p / 2) * ((r ^ (1 - s) - r) * (s - 2)) * Real.sin ((1 - p / 2) * t) := hmul2
        _ = (p / 2) * (s - 2) * ((r ^ (1 - s) - r) * Real.sin ((1 - p / 2) * t)) := by ring
        _ = (1 - p / 2) * s * ((r ^ (1 - s) - r) * Real.sin ((1 - p / 2) * t)) := by
            rw [← hs_ratio]
    exact le_of_mul_le_mul_left hcomb (mul_pos ha hs_pos)
  linarith

private lemma hvPhi_nonpos_of_stationary {p r t : ℝ} (hp1 : 2 < p) (hp2 : p < 4)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) (Real.pi / p))
    (hmax : IsMaxOn (fun x : ℝ × ℝ ↦ hvPhi x.1 x.2 p (rieszConjExp p))
      (Set.Icc 0 1 ×ˢ Set.Icc 0 (Real.pi / p)) (r, t)) :
    hvPhi r t p (rieszConjExp p) ≤ 0 := by
  set s := rieszConjExp p
  have hp : 1 < p := by linarith
  have hs : 4 / 3 < s ∧ s < 2 := rieszConjExp_mem_Ioo_four_thirds_two hp1 hp2
  have hs_pos : 0 < s := by linarith
  have hpi_lt : Real.pi / p < Real.pi := div_lt_self Real.pi_pos hp
  have htpi : t < Real.pi := ht.2.trans hpi_lt
  have hmax_t : IsMaxOn (fun y ↦ hvPhi r y p s) (Set.Icc 0 (Real.pi / p)) t :=
    isMaxOn_iff.mpr fun y hy ↦ isMaxOn_iff.mp hmax (r, y) ⟨⟨hr.1.le, hr.2.le⟩, hy⟩
  have hmax_r : IsMaxOn (fun x ↦ hvPhi x t p s) (Set.Icc 0 1) r :=
    isMaxOn_iff.mpr fun x hx ↦ isMaxOn_iff.mp hmax (x, t) ⟨hx, ⟨ht.1.le, ht.2.le⟩⟩
  have hdt :=
    (hmax_t.isLocalMax (Icc_mem_nhds ht.1 ht.2)).hasDerivAt_eq_zero
      (hasDerivAt_hvPhi_right hr.1 ht.1.le htpi)
  have hdr :=
    (hmax_r.isLocalMax (Icc_mem_nhds hr.1 hr.2)).hasDerivAt_eq_zero
      (hasDerivAt_hvPhi_left hr.1 hs_pos ht.1.le htpi)
  rw [hvPhi_stationary_eq hr.1 hp ht.1 htpi hdt hdr]
  have hsin_t : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 htpi
  have hpref : 0 ≤ r ^ (p / 2 - 1) * Real.tan (Real.pi / (2 * p)) / (2 * Real.sin t) :=
    div_nonneg (mul_nonneg (Real.rpow_pos_of_pos hr.1 _).le (tan_pi_div_two_mul_pos hp).le)
      (by linarith)
  refine mul_nonpos_of_nonneg_of_nonpos hpref ?_
  have ha : 0 < p / 2 - 1 := by linarith
  have hab : p / 2 - 1 ≤ p / 2 := by linarith
  have hbt : (p / 2) * t ≤ Real.pi := by
    have htp : t * p < Real.pi := (lt_div_iff₀ (by linarith)).mp ht.2
    rw [show (p / 2) * t = t * p / 2 by ring]
    linarith [Real.pi_pos]
  have htrig := mul_sin_le_mul_sin ha hab ht.1.le hbt
  have hsin_a : 0 < Real.sin (t * (p / 2 - 1)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos ht.1 ha
    · nlinarith [htpi, Real.pi_pos]
  have hk := kAux_nonpos_of_lt_two (by linarith) hs.2 hr.1 hr.2
  have hr_s1_pos : 0 < r ^ (s - 1) := Real.rpow_pos_of_pos hr.1 _
  have hr_2s : r ^ (s - 1) * (1 - r ^ (2 - s)) = r ^ (s - 1) - r := by
    have h1 : r ^ (s - 1) * r ^ (2 - s) = r := by
      rw [← Real.rpow_add hr.1, show s - 1 + (2 - s) = 1 by ring, Real.rpow_one]
    linarith
  have hr_1s : r ^ (s - 1) * (r ^ (1 - s) - r) = 1 - r ^ s := by
    have h1 : r ^ (s - 1) * r ^ (1 - s) = 1 := by
      rw [← Real.rpow_add hr.1, show s - 1 + (1 - s) = 0 by ring, Real.rpow_zero]
    have h2 : r ^ (s - 1) * r = r ^ s := by
      calc
        r ^ (s - 1) * r = r ^ (s - 1) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = r ^ (s - 1 + 1) := (Real.rpow_add hr.1 _ _).symm
        _ = r ^ s := by ring_nf
    linarith
  have hk_mul : (1 - r ^ (2 - s)) * s ≤ (r ^ (1 - s) - r) * (2 - s) := by
    have hmul : r ^ (s - 1) * ((1 - r ^ (2 - s)) * s) ≤
        r ^ (s - 1) * ((r ^ (1 - s) - r) * (2 - s)) := by
      have hL : r ^ (s - 1) * ((1 - r ^ (2 - s)) * s) = s * (r ^ (s - 1) - r) := by
        rw [← mul_assoc, hr_2s]; ring
      have hR : r ^ (s - 1) * ((r ^ (1 - s) - r) * (2 - s)) = (2 - s) * (1 - r ^ s) := by
        rw [← mul_assoc, hr_1s]; ring
      rw [hL, hR]
      dsimp [kAux] at hk
      linarith
    exact le_of_mul_le_mul_left hmul hr_s1_pos
  have hr_2s_nonneg : 0 ≤ 1 - r ^ (2 - s) := by
    have h1 : r ^ (2 - s) ≤ 1 := Real.rpow_le_one hr.1.le hr.2.le (by linarith)
    linarith
  have hs_ratio : (p / 2 - 1) * s = (p / 2) * (2 - s) := by
    simp only [s, rieszConjExp_apply]
    field_simp [show p - 1 ≠ 0 by linarith]
    ring
  have hfinal : (1 - r ^ (2 - s)) * Real.sin (t * p / 2) ≤
      (r ^ (1 - s) - r) * Real.sin (t * (p / 2 - 1)) := by
    have hmul1 : (p / 2 - 1) * s * ((1 - r ^ (2 - s)) * Real.sin (t * p / 2)) ≤
        (p / 2) * s * ((1 - r ^ (2 - s)) * Real.sin (t * (p / 2 - 1))) := by
      calc
        (p / 2 - 1) * s * ((1 - r ^ (2 - s)) * Real.sin (t * p / 2))
            = s * (1 - r ^ (2 - s)) * ((p / 2 - 1) * Real.sin ((p / 2) * t)) := by ring
        _ ≤ s * (1 - r ^ (2 - s)) * ((p / 2) * Real.sin ((p / 2 - 1) * t)) :=
            mul_le_mul_of_nonneg_left htrig (mul_nonneg hs_pos.le hr_2s_nonneg)
        _ = (p / 2) * s * ((1 - r ^ (2 - s)) * Real.sin (t * (p / 2 - 1))) := by ring
    have hmul2 : (p / 2) * ((1 - r ^ (2 - s)) * s) * Real.sin (t * (p / 2 - 1)) ≤
        (p / 2) * ((r ^ (1 - s) - r) * (2 - s)) * Real.sin (t * (p / 2 - 1)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk_mul (by positivity)) hsin_a.le
    have hcomb : (p / 2 - 1) * s * ((1 - r ^ (2 - s)) * Real.sin (t * p / 2)) ≤
        (p / 2 - 1) * s * ((r ^ (1 - s) - r) * Real.sin (t * (p / 2 - 1))) := by
      calc
        (p / 2 - 1) * s * ((1 - r ^ (2 - s)) * Real.sin (t * p / 2))
            ≤ (p / 2) * s * ((1 - r ^ (2 - s)) * Real.sin (t * (p / 2 - 1))) := hmul1
        _ = (p / 2) * ((1 - r ^ (2 - s)) * s) * Real.sin (t * (p / 2 - 1)) := by ring
        _ ≤ (p / 2) * ((r ^ (1 - s) - r) * (2 - s)) * Real.sin (t * (p / 2 - 1)) := hmul2
        _ = (p / 2) * (2 - s) * ((r ^ (1 - s) - r) * Real.sin (t * (p / 2 - 1))) := by ring
        _ = (p / 2 - 1) * s * ((r ^ (1 - s) - r) * Real.sin (t * (p / 2 - 1))) := by
            rw [← hs_ratio]
    exact le_of_mul_le_mul_left hcomb (mul_pos ha hs_pos)
  linarith

/-! ### Main Two-Variable Reduction Theorems -/

/-- For `4 / 3 < p < 2`, nonnegativity of `hvF r p (rieszConjExp p)` on `[0, 1]` implies
nonnegativity of `hvPhi r t p (rieszConjExp p)` on `[0, 1] × [-π, π]`. -/
theorem hvPhi_nonneg_of_hvF_nonneg {p : ℝ} (hp1 : 4 / 3 < p) (hp2 : p < 2)
    (hF : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ hvF r p (rieszConjExp p)) :
    ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
      0 ≤ hvPhi r t p (rieszConjExp p) := by
  set s := rieszConjExp p
  have hp : 1 < p := by linarith
  have hs2 : 2 < s ∧ s < 4 := rieszConjExp_mem_Ioo_two_four hp1 hp2
  have hs_pos : 0 < s := by linarith
  have hrect_nonneg : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / p),
      0 ≤ hvPhi r t p s := by
    let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (Real.pi / p)
    have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hK_ne : K.Nonempty := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩,
      ⟨le_rfl, div_nonneg Real.pi_pos.le (by linarith)⟩⟩
    obtain ⟨⟨r₀, t₀⟩, hr₀t₀, hmin⟩ :=
      hK_compact.exists_isMinOn hK_ne (hvPhi_continuousOn_rect (by linarith) hs_pos.le)
    obtain ⟨hr₀_mem, ht₀_mem⟩ :
        r₀ ∈ Set.Icc (0 : ℝ) 1 ∧ t₀ ∈ Set.Icc (0 : ℝ) (Real.pi / p) := hr₀t₀
    have hmin_val : 0 ≤ hvPhi r₀ t₀ p s := by
      rcases eq_or_lt_of_le hr₀_mem.1 with rfl | hr0
      · rw [hvPhi_zero_left (by linarith) hs_pos]
        exact hF 0 ⟨le_rfl, zero_le_one⟩
      · rcases eq_or_lt_of_le ht₀_mem.1 with rfl | ht0
        · rw [hvPhi_zero_eq_rpow_mul_hvF hr0.le hs_pos.ne']
          exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (hF r₀ hr₀_mem)
        · rcases eq_or_lt_of_le ht₀_mem.2 with htpi | htpi
          · rw [htpi]
            exact hvPhi_pi_div_p_nonneg_of_lt_two hp1 hp2 hr₀_mem
          · rcases eq_or_lt_of_le hr₀_mem.2 with rfl | hr1
            · exact le_trans (hvPhi_pi_div_p_nonneg_of_lt_two hp1 hp2 ⟨zero_le_one, le_rfl⟩)
                (hvPhi_one_ge_pi_div_p_of_lt_two hp1 hp2 ht0.le htpi.le)
            · exact hvPhi_nonneg_of_stationary hp1 hp2 ⟨hr0, hr1⟩ ⟨ht0, htpi⟩ hmin
    intro r hr t ht
    exact le_trans hmin_val (isMinOn_iff.mp hmin (r, t) ⟨hr, ht⟩)
  have hpos_t : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) Real.pi,
      0 ≤ hvPhi r t p s := by
    intro r hr t ht
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · rw [hvPhi_zero_left (by linarith) hs_pos]
      exact hF 0 ⟨le_rfl, zero_le_one⟩
    · rcases le_total t (Real.pi / p) with hle | hge
      · exact hrect_nonneg r hr t ⟨ht.1, hle⟩
      · exact le_trans (hvPhi_pi_div_p_nonneg_of_lt_two hp1 hp2 hr)
          (hvPhi_ge_pi_div_p_of_lt_two hp1 hp2 hr0 hge ht.2)
  intro r hr t ht
  rcases le_total 0 t with ht0 | ht0
  · exact hpos_t r hr t ⟨ht0, ht.2⟩
  · rw [← hvPhi_neg_right]
    exact hpos_t r hr (-t) ⟨neg_nonneg.mpr ht0, by linarith [ht.1]⟩

/-- For `2 < p < 4`, nonpositivity of `hvF r p (rieszConjExp p)` on `[0, 1]` implies
nonpositivity of `hvPhi r t p (rieszConjExp p)` on `[0, 1] × [-π, π]`. -/
theorem hvPhi_nonpos_of_hvF_nonpos {p : ℝ} (hp1 : 2 < p) (hp2 : p < 4)
    (hF : ∀ r ∈ Set.Icc (0 : ℝ) 1, hvF r p (rieszConjExp p) ≤ 0) :
    ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
      hvPhi r t p (rieszConjExp p) ≤ 0 := by
  set s := rieszConjExp p
  have hp : 1 < p := by linarith
  have hs2 : 4 / 3 < s ∧ s < 2 := rieszConjExp_mem_Ioo_four_thirds_two hp1 hp2
  have hs_pos : 0 < s := by linarith
  have hrect_nonpos : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / p),
      hvPhi r t p s ≤ 0 := by
    let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (Real.pi / p)
    have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hK_ne : K.Nonempty := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩,
      ⟨le_rfl, div_nonneg Real.pi_pos.le (by linarith)⟩⟩
    obtain ⟨⟨r₀, t₀⟩, hr₀t₀, hmax⟩ :=
      hK_compact.exists_isMaxOn hK_ne (hvPhi_continuousOn_rect (by linarith) hs_pos.le)
    obtain ⟨hr₀_mem, ht₀_mem⟩ :
        r₀ ∈ Set.Icc (0 : ℝ) 1 ∧ t₀ ∈ Set.Icc (0 : ℝ) (Real.pi / p) := hr₀t₀
    have hmax_val : hvPhi r₀ t₀ p s ≤ 0 := by
      rcases eq_or_lt_of_le hr₀_mem.1 with rfl | hr0
      · rw [hvPhi_zero_left (by linarith) hs_pos]
        exact hF 0 ⟨le_rfl, zero_le_one⟩
      · rcases eq_or_lt_of_le ht₀_mem.1 with rfl | ht0
        · rw [hvPhi_zero_eq_rpow_mul_hvF hr0.le hs_pos.ne']
          exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (by linarith) _)
            (hF r₀ hr₀_mem)
        · rcases eq_or_lt_of_le ht₀_mem.2 with htpi | htpi
          · rw [htpi]
            exact hvPhi_pi_div_p_nonpos_of_gt_two hp1 hp2 hr₀_mem
          · rcases eq_or_lt_of_le hr₀_mem.2 with rfl | hr1
            · exact le_trans (hvPhi_one_le_pi_div_p_of_gt_two hp1 hp2 ht0.le htpi.le)
                (hvPhi_pi_div_p_nonpos_of_gt_two hp1 hp2 ⟨zero_le_one, le_rfl⟩)
            · exact hvPhi_nonpos_of_stationary hp1 hp2 ⟨hr0, hr1⟩ ⟨ht0, htpi⟩ hmax
    intro r hr t ht
    exact le_trans (isMaxOn_iff.mp hmax (r, t) ⟨hr, ht⟩) hmax_val
  have hpos_t : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) Real.pi,
      hvPhi r t p s ≤ 0 := by
    intro r hr t ht
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · rw [hvPhi_zero_left (by linarith) hs_pos]
      exact hF 0 ⟨le_rfl, zero_le_one⟩
    · rcases le_total t (Real.pi / p) with hle | hge
      · exact hrect_nonpos r hr t ⟨ht.1, hle⟩
      · exact le_trans (hvPhi_le_pi_div_p_of_gt_two hp1 hp2 hr0 hge ht.2)
          (hvPhi_pi_div_p_nonpos_of_gt_two hp1 hp2 hr)
  intro r hr t ht
  rcases le_total 0 t with ht0 | ht0
  · exact hpos_t r hr t ⟨ht0, ht.2⟩
  · rw [← hvPhi_neg_right]
    exact hpos_t r hr (-t) ⟨neg_nonneg.mpr ht0, by linarith [ht.1]⟩

end Papers.arxiv_2408_17093

end
