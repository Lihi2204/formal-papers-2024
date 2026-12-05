module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhao-Rong Lai, Xiaotian Wu, Liangda Fang, Ziliang Chen, and Cheng Li,
   "De-singularity Subgradient for the $q$-th-Powered $\ell_p$-Norm Weber Location Problem",
   arXiv:2412.15546 (v1), https://arxiv.org/abs/2412.15546.
   Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_15546.WeberProperties

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Nonsingular Weiszfeld Descent and Repaired Boundary Limits

Formalization of the partial-coordinate Weiszfeld extension `weiszfeldPartialExt`, the descent and
fixed-point characterizations of the nonsingular Weiszfeld operator $\mathbf{T}_{p,q}$, and the
repaired boundary limit theorem approaching $\mathcal{S}_p$ on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `Papers.arxiv_2412_15546.weiszfeldPartialExt`, `weiszfeldPartialExt_def`,
  `weiszfeldPartialExt_apply`, `weiszfeldPartialExt_eq_weiszfeldOp_of_notMem`,
  `weiszfeldPartialExt_eq_self_iff_desingSubgrad_zero`: partial-coordinate Weiszfeld extension
  matching `y t` on singular coordinates and `weiszfeldOp` elsewhere.
- `Papers.arxiv_2412_15546.weberCost_weiszfeldPartialExt_le`,
  `weberCost_weiszfeldPartialExt_lt_of_ne`, `weberCost_weiszfeldOp_le`,
  `weberCost_weiszfeldOp_lt_of_ne`, `weberCost_weiszfeldOp_eq_iff`: descent and strict-descent
  inequalities for `weiszfeldPartialExt` and `weiszfeldOp` when `1 ≤ p < 2` and `1 ≤ q ≤ p`.
- `Papers.arxiv_2412_15546.weiszfeldOp_eq_self_iff_isMinOn`,
  `weiszfeldOp_eq_self_iff_eq_min`: fixed-point optimality characterizations outside
  `singularSet x`.
- `Papers.arxiv_2412_15546.tendsto_weiszfeldOp_coord_of_mem_singularPoints`,
  `tendsto_weiszfeldOp_coord_of_not_mem_singularPoints`,
  `tendsto_weiszfeldOp_weiszfeldPartialExt`, `tendsto_weiszfeldOp_self_of_forall_nonempty`,
  `tendsto_weiszfeldOp_self_dataPoint`, `tendsto_weiszfeldOp_self_iff`,
  `continuousAt_weiszfeldOp_of_notMem`: nonsingular boundary limits of `weiszfeldOp` and continuity
  outside `singularSet x`.

## Source correspondence

- `arXiv:2412.15546v1` (`AAAI_qppnwaws.tex`):
  - Section 3.1 & Supplementary Section B.1: `weberCost_weiszfeldOp_le`,
    `weberCost_weiszfeldOp_lt_of_ne`, `weberCost_weiszfeldOp_eq_iff`.
  - Section 3.1 & Supplementary Section B.2 (`\label{cor:charnonsing}`,
    `\label{sm_{cor:charnonsing}}`): `weiszfeldOp_eq_self_iff_isMinOn`,
    `weiszfeldOp_eq_self_iff_eq_min`.
  - Section 3.3 & Supplementary Section B.5: `weiszfeldPartialExt` and the repaired limit theorems.

## Formalization Notes

- Lemma 6 (`\label{lem:contintheorem}`, Eq. (12)) states that
  $\lim_{\mathbf{y} \to \mathbf{x},\, \mathbf{y} \notin \mathcal{S}_p}
  \mathbf{T}_{p,q}(\mathbf{y}) = \mathbf{x}$
  for every $\mathbf{x} \in \mathcal{S}_p$. When $\mathbf{x} \in \mathcal{S}_p$ has
  $V_t(\mathbf{x}) = \emptyset$ on some coordinate $t$, the denominator
  $\sum_{i=1}^m w_{t,i}(\mathbf{y})$ stays bounded and converges to
  $\sum_{i=1}^m w_{t,i}(\mathbf{x}) > 0$, so $(\mathbf{T}_{p,q}(\mathbf{y}))^{(t)}$ converges to
  $(\mathbf{T}_{p,q}(\mathbf{x}))^{(t)}$ rather than $x^{(t)}$ unless
  $(\mathbf{T}_{p,q}(\mathbf{x}))^{(t)} = x^{(t)}$. The actual limit at any $\mathbf{z}$ is
  `Papers.arxiv_2412_15546.weiszfeldPartialExt`, and the limit equals $\mathbf{z}$ if and only
  if `weiszfeldPartialExt p q x ξ z = z` (in particular whenever
  `∀ t, (singularPoints x z t).Nonempty`, such as at any data point `x l`).
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2412_15546

/-! ### Partial-Coordinate Weiszfeld Extension -/

section PartialExtension

/-- The partial-coordinate extension of `weiszfeldOp`: on coordinates `t` where
`singularPoints x y t` is nonempty, it returns `y t`, and on coordinates where
`singularPoints x y t` is empty, it returns `weiszfeldOp p q x ξ y t`. -/
noncomputable def weiszfeldPartialExt {m d : ℕ} (p q : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (ξ : Fin m → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun t ↦
    if (singularPoints x y t).Nonempty then y t else weiszfeldOp p q x ξ y t

/-- Definitional unfolding of `weiszfeldPartialExt`. -/
theorem weiszfeldPartialExt_def {m d : ℕ} (p q : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (ξ : Fin m → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    weiszfeldPartialExt p q x ξ y = WithLp.toLp 2 fun t ↦
      if (singularPoints x y t).Nonempty then y t else weiszfeldOp p q x ξ y t := by
  rfl

/-- Coordinate evaluation of `weiszfeldPartialExt`. -/
@[simp, grind =]
theorem weiszfeldPartialExt_apply {m d : ℕ} (p q : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (ξ : Fin m → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (t : Fin d) :
    weiszfeldPartialExt p q x ξ y t =
      if (singularPoints x y t).Nonempty then y t else weiszfeldOp p q x ξ y t := by
  rfl

/-- Outside `singularSet x`, `weiszfeldPartialExt` agrees with `weiszfeldOp`. -/
theorem weiszfeldPartialExt_eq_weiszfeldOp_of_notMem {m d : ℕ} (p q : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (ξ : Fin m → ℝ) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∉ singularSet x) :
    weiszfeldPartialExt p q x ξ y = weiszfeldOp p q x ξ y := by
  ext t
  rw [weiszfeldPartialExt_apply, singularPoints_eq_empty_of_notMem hy t]
  simp

/-- Outside `singularSet x`, for `0 < p`, `q ≠ 0`, `0 < m`, and positive weights `ξ`,
`weiszfeldPartialExt p q x ξ y = y` if and only if `desingSubgrad p q x ξ y = 0`. -/
theorem weiszfeldPartialExt_eq_self_iff_desingSubgrad_zero {m d : ℕ} {p q : ℝ} (hp : 0 < p)
    (hq : q ≠ 0) (hm : 0 < m) {x : Fin m → EuclideanSpace ℝ (Fin d)} {ξ : Fin m → ℝ}
    (hξ : ∀ i, 0 < ξ i) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∉ singularSet x) :
    weiszfeldPartialExt p q x ξ y = y ↔ desingSubgrad p q x ξ y = 0 := by
  rw [weiszfeldPartialExt_eq_weiszfeldOp_of_notMem p q x ξ hy, PiLp.ext_iff, PiLp.ext_iff]
  refine forall_congr' fun t ↦ ?_
  have hS : 0 < ∑ i : Fin m, weiszfeldCoordWeight p q x ξ y t i :=
    sum_weiszfeldCoordWeight_pos hp q hm hξ hy t
  have hgrad : desingSubgrad p q x ξ y t =
      q * ∑ i : Fin m, weiszfeldCoordWeight p q x ξ y t i * (y t - x i t) := by
    rw [desingSubgrad_apply, singularPoints_eq_empty_of_notMem hy t, Finset.compl_empty,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [weiszfeldCoordWeight_def]
    ring
  rw [weiszfeldOp_apply, div_eq_iff hS.ne', PiLp.zero_apply, hgrad, mul_eq_zero, or_iff_right hq]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  constructor <;> intro h <;> linarith

end PartialExtension

/-! ### Descent Property for `weiszfeldPartialExt` and `weiszfeldOp` -/

section DescentProperty

private lemma weiszfeld_quad_diff {m : ℕ} (w a : Fin m → ℝ) {y z : ℝ}
    (hW : ∑ i : Fin m, w i ≠ 0) (hz : z = (∑ i : Fin m, w i * a i) / (∑ i : Fin m, w i)) :
    ∑ i : Fin m, w i * (y - a i) ^ 2 - ∑ i : Fin m, w i * (z - a i) ^ 2 =
      (∑ i : Fin m, w i) * (z - y) ^ 2 := by
  have hWz : (∑ i : Fin m, w i) * z = ∑ i : Fin m, w i * a i := by
    rw [hz, mul_div_cancel₀ _ hW]
  calc ∑ i : Fin m, w i * (y - a i) ^ 2 - ∑ i : Fin m, w i * (z - a i) ^ 2
      = ∑ i : Fin m, (w i * (y - a i) ^ 2 - w i * (z - a i) ^ 2) :=
        (Finset.sum_sub_distrib _ _).symm
    _ = (y ^ 2 - z ^ 2) * (∑ i : Fin m, w i) - 2 * (y - z) * (∑ i : Fin m, w i * a i) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (y ^ 2 - z ^ 2) * (∑ i : Fin m, w i) - 2 * (y - z) * ((∑ i : Fin m, w i) * z) := by
        rw [← hWz]
    _ = (∑ i : Fin m, w i) * (z - y) ^ 2 := by ring

private lemma rpow_sub_two_mul_sq_ge {p u v : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    (huv : u = 0 → v = 0) :
    ((p - 2) / p) * |u| ^ p + (2 / p) * |v| ^ p ≤ |u| ^ (p - 2) * v ^ 2 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  rcases eq_or_ne u 0 with rfl | hu
  · simp [huv rfl, hp0.ne']
  · have hyoung := rpow_mul_rpow_ge_add_div_nonneg
      (div_neg_of_pos_of_neg hp0 (sub_neg.2 hp2)) (by positivity) ((div_lt_one two_pos).2 hp2)
      (by field_simp [hp0.ne', (sub_neg.2 hp2).ne]; ring)
      (Real.rpow_pos_of_pos (abs_pos.2 hu) p) (Real.rpow_nonneg (abs_nonneg v) p)
    rw [← Real.rpow_mul (abs_nonneg u), one_div_div, mul_div_cancel₀ _ hp0.ne',
      ← Real.rpow_mul (abs_nonneg v), one_div_div, mul_div_cancel₀ _ hp0.ne',
      Real.rpow_two, sq_abs] at hyoung
    have h3 : |u| ^ p / (p / (p - 2)) = ((p - 2) / p) * |u| ^ p := by
      rw [div_div_eq_mul_div]; ring
    have h4 : |v| ^ p / (p / 2) = (2 / p) * |v| ^ p := by
      rw [div_div_eq_mul_div]; ring
    rwa [h3, h4] at hyoung

private lemma rpow_sub_mul_rpow_ge {p q a b : ℝ} (hq1 : 1 ≤ q) (hqp : q ≤ p)
    (ha : 0 < a) (hb : 0 ≤ b) :
    ((q - p) / q) * a ^ q + (p / q) * b ^ q ≤ a ^ (q - p) * b ^ p := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hp0 : 0 < p := hq0.trans_le hqp
  rcases hqp.eq_or_lt with rfl | hlt
  · simp [hp0.ne']
  · have hyoung := rpow_mul_rpow_ge_add_div_nonneg
      (div_neg_of_pos_of_neg hq0 (sub_neg.2 hlt)) (by positivity) ((div_lt_one hp0).2 hlt)
      (by field_simp [hq0.ne', (sub_neg.2 hlt).ne]; ring)
      (Real.rpow_pos_of_pos ha q) (Real.rpow_nonneg hb q)
    rw [← Real.rpow_mul ha.le, one_div_div, mul_div_cancel₀ _ hq0.ne',
      ← Real.rpow_mul hb, one_div_div, mul_div_cancel₀ _ hq0.ne'] at hyoung
    have h3 : a ^ q / (q / (q - p)) = ((q - p) / q) * a ^ q := by
      rw [div_div_eq_mul_div]; ring
    have h4 : b ^ q / (q / p) = (p / q) * b ^ q := by
      rw [div_div_eq_mul_div]; ring
    rwa [h3, h4] at hyoung

private lemma two_div_mul_weberCost_weiszfeldPartialExt_add_le {m d : ℕ} {p q : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p < 2) (hq1 : 1 ≤ q) (hqp : q ≤ p) (hm : 0 < m)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i)
    (y : EuclideanSpace ℝ (Fin d)) :
    (2 / q) * weberCost p q x ξ (weiszfeldPartialExt p q x ξ y) +
        ∑ t : Fin d, (if (singularPoints x y t).Nonempty then 0
          else (∑ i : Fin m, weiszfeldCoordWeight p q x ξ y t i) *
            (weiszfeldPartialExt p q x ξ y t - y t) ^ 2) ≤
      (2 / q) * weberCost p q x ξ y := by
  set z := weiszfeldPartialExt p q x ξ y
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  by_cases hhit : ∃ i : Fin m, y = x i
  · obtain ⟨i₀, rfl⟩ := hhit
    have hne : ∀ t : Fin d, (singularPoints x (x i₀) t).Nonempty :=
      fun t ↦ ⟨i₀, mem_singularPoints_iff.2 rfl⟩
    simp [z, show z = x i₀ from by ext t; simp [z, weiszfeldPartialExt_apply, hne t], hne]
  · push Not at hhit
    have hcoord_diff (t : Fin d) :
        ∑ i : Fin m, weiszfeldCoordWeight p q x ξ y t i * (z t - x i t) ^ 2 =
          ∑ i : Fin m, weiszfeldCoordWeight p q x ξ y t i * (y t - x i t) ^ 2 -
            if (singularPoints x y t).Nonempty then 0
            else (∑ i : Fin m, weiszfeldCoordWeight p q x ξ y t i) * (z t - y t) ^ 2 := by
      by_cases ht : (singularPoints x y t).Nonempty
      · have hzt : z t = y t := by simp [z, weiszfeldPartialExt_apply, ht]
        simp [ht, hzt]
      · have hzt : z t = (∑ i : Fin m, weiszfeldCoordWeight p q x ξ y t i * x i t) /
            (∑ i : Fin m, weiszfeldCoordWeight p q x ξ y t i) := by
          simp [z, weiszfeldPartialExt_apply, ht, weiszfeldOp_apply]
        have hwpos : ∀ i : Fin m, 0 < weiszfeldCoordWeight p q x ξ y t i := fun i ↦
          weiszfeldCoordWeight_pos hp0 q (hξ i) fun hyt ↦ ht ⟨i, mem_singularPoints_iff.2 hyt⟩
        have hW : ∑ i : Fin m, weiszfeldCoordWeight p q x ξ y t i ≠ 0 :=
          (Finset.sum_pos (fun i _ ↦ hwpos i) ⟨⟨0, hm⟩, Finset.mem_univ _⟩).ne'
        have hdiff := weiszfeld_quad_diff (fun i ↦ weiszfeldCoordWeight p q x ξ y t i)
          (fun i ↦ x i t) (y := y t) hW hzt
        simp only [ht, ↓reduceIte]; linarith
    have hsum_y :
        ∑ t : Fin d, ∑ i : Fin m, weiszfeldCoordWeight p q x ξ y t i * (y t - x i t) ^ 2 =
          weberCost p q x ξ y := by
      rw [Finset.sum_comm, weberCost_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hnorm : 0 < lpNorm p (y - x i) := (lpNorm_pos_iff hp0).2 (sub_ne_zero.2 (hhit i))
      have hinner : ∑ t : Fin d, |y t - x i t| ^ (p - 2) * (y t - x i t) ^ 2 =
          lpNorm p (y - x i) ^ p := by
        rw [lpNorm_eq_sum hp0, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
          one_div_mul_cancel hp0.ne', Real.rpow_one]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [PiLp.sub_apply]
        rcases eq_or_ne (y t - x i t) 0 with h0 | hne
        · simp [h0, hp0.ne']
        · rw [← sq_abs (y t - x i t), ← Real.rpow_two (|y t - x i t|),
            ← Real.rpow_add (abs_pos.2 hne), sub_add_cancel]
      calc ∑ t : Fin d, weiszfeldCoordWeight p q x ξ y t i * (y t - x i t) ^ 2
          = ξ i * lpNorm p (y - x i) ^ (q - p) *
              ∑ t : Fin d, |y t - x i t| ^ (p - 2) * (y t - x i t) ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ ↦ by rw [weiszfeldCoordWeight_def]; ring
        _ = ξ i * (lpNorm p (y - x i) ^ (q - p) * lpNorm p (y - x i) ^ p) := by rw [hinner]; ring
        _ = ξ i * lpNorm p (y - x i) ^ q := by rw [← Real.rpow_add hnorm, sub_add_cancel]
    have hsum_z_lb :
        (1 - 2 / q) * weberCost p q x ξ y + (2 / q) * weberCost p q x ξ z ≤
          ∑ t : Fin d, ∑ i : Fin m, weiszfeldCoordWeight p q x ξ y t i * (z t - x i t) ^ 2 := by
      rw [Finset.sum_comm, weberCost_def, weberCost_def, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hnorm : 0 < lpNorm p (y - x i) := (lpNorm_pos_iff hp0).2 (sub_ne_zero.2 (hhit i))
      have hc : 0 ≤ ξ i * lpNorm p (y - x i) ^ (q - p) :=
        mul_nonneg (hξ i).le (Real.rpow_nonneg hnorm.le _)
      have hsum_t :
          ((p - 2) / p) * lpNorm p (y - x i) ^ p + (2 / p) * lpNorm p (z - x i) ^ p ≤
            ∑ t : Fin d, |y t - x i t| ^ (p - 2) * (z t - x i t) ^ 2 := by
        have hp_pow (v : EuclideanSpace ℝ (Fin d)) : lpNorm p v ^ p = ∑ t : Fin d, |v t| ^ p := by
          rw [lpNorm_eq_sum hp0, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
            one_div_mul_cancel hp0.ne', Real.rpow_one]
        rw [hp_pow, hp_pow, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun t _ ↦ rpow_sub_two_mul_sq_ge hp1 hp2 fun h0 ↦ ?_
        have ht : (singularPoints x y t).Nonempty :=
          ⟨i, mem_singularPoints_iff.2 (sub_eq_zero.1 h0)⟩
        have hzt : z t = y t := by simp [z, weiszfeldPartialExt_apply, ht]
        rw [PiLp.sub_apply, hzt]; exact h0
      have hadd : lpNorm p (y - x i) ^ (q - p) * lpNorm p (y - x i) ^ p =
          lpNorm p (y - x i) ^ q := by rw [← Real.rpow_add hnorm, sub_add_cancel]
      have hmul_t :
          ξ i * (((p - 2) / p) * lpNorm p (y - x i) ^ q +
              (2 / p) * (lpNorm p (y - x i) ^ (q - p) * lpNorm p (z - x i) ^ p)) ≤
            ∑ t : Fin d, weiszfeldCoordWeight p q x ξ y t i * (z t - x i t) ^ 2 := by
        calc ξ i * (((p - 2) / p) * lpNorm p (y - x i) ^ q +
                (2 / p) * (lpNorm p (y - x i) ^ (q - p) * lpNorm p (z - x i) ^ p))
            = ξ i * lpNorm p (y - x i) ^ (q - p) *
                (((p - 2) / p) * lpNorm p (y - x i) ^ p + (2 / p) * lpNorm p (z - x i) ^ p) := by
              rw [← hadd]; ring
          _ ≤ ξ i * lpNorm p (y - x i) ^ (q - p) *
                ∑ t : Fin d, |y t - x i t| ^ (p - 2) * (z t - x i t) ^ 2 :=
              mul_le_mul_of_nonneg_left hsum_t hc
          _ = ∑ t : Fin d, weiszfeldCoordWeight p q x ξ y t i * (z t - x i t) ^ 2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun t _ ↦ by rw [weiszfeldCoordWeight_def]; ring
      have hq_step := rpow_sub_mul_rpow_ge hq1 hqp hnorm (lpNorm_nonneg p (z - x i))
      have hcoef1 : (1 - 2 / q) = (p - 2) / p + (2 / p) * ((q - p) / q) := by
        field_simp [hp0.ne', hq0.ne']; ring
      have hcoef2 : 2 / q = (2 / p) * (p / q) := by field_simp [hp0.ne', hq0.ne']
      refine LE.le.trans ?_ hmul_t
      calc (1 - 2 / q) * (ξ i * lpNorm p (y - x i) ^ q) +
            (2 / q) * (ξ i * lpNorm p (z - x i) ^ q)
          = ξ i * (((p - 2) / p) * lpNorm p (y - x i) ^ q +
              (2 / p) * (((q - p) / q) * lpNorm p (y - x i) ^ q +
                (p / q) * lpNorm p (z - x i) ^ q)) := by rw [hcoef1, hcoef2]; ring
        _ ≤ ξ i * (((p - 2) / p) * lpNorm p (y - x i) ^ q +
              (2 / p) * (lpNorm p (y - x i) ^ (q - p) * lpNorm p (z - x i) ^ p)) := by
            gcongr; exact (hξ i).le
    have hsum_z_eq :
        ∑ t : Fin d, ∑ i : Fin m, weiszfeldCoordWeight p q x ξ y t i * (z t - x i t) ^ 2 =
          weberCost p q x ξ y -
            ∑ t : Fin d, if (singularPoints x y t).Nonempty then 0
              else (∑ i : Fin m, weiszfeldCoordWeight p q x ξ y t i) * (z t - y t) ^ 2 := by
      simp_rw [hcoord_diff, Finset.sum_sub_distrib, hsum_y]
    linarith

/-- For `1 ≤ p < 2`, `1 ≤ q ≤ p`, `0 < m`, and positive weights `ξ`, applying
`weiszfeldPartialExt p q x ξ` does not increase `weberCost p q x ξ`. -/
theorem weberCost_weiszfeldPartialExt_le {m d : ℕ} {p q : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (hm : 0 < m) (x : Fin m → EuclideanSpace ℝ (Fin d))
    {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) (y : EuclideanSpace ℝ (Fin d)) :
    weberCost p q x ξ (weiszfeldPartialExt p q x ξ y) ≤ weberCost p q x ξ y := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hineq := two_div_mul_weberCost_weiszfeldPartialExt_add_le hp1 hp2 hq1 hqp hm x hξ y
  have hsum_nn :
      0 ≤ ∑ t : Fin d, if (singularPoints x y t).Nonempty then 0
        else (∑ i : Fin m, weiszfeldCoordWeight p q x ξ y t i) *
          (weiszfeldPartialExt p q x ξ y t - y t) ^ 2 := by
    refine Finset.sum_nonneg fun t _ ↦ ?_
    split_ifs with ht
    · exact le_rfl
    · refine mul_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (sq_nonneg _)
      exact (weiszfeldCoordWeight_pos hp0 q (hξ i) fun hyt ↦
        ht ⟨i, mem_singularPoints_iff.2 hyt⟩).le
  have hmul : (2 / q) * weberCost p q x ξ (weiszfeldPartialExt p q x ξ y) ≤
      (2 / q) * weberCost p q x ξ y := by linarith
  exact le_of_mul_le_mul_left hmul (by positivity)

/-- For `1 ≤ p < 2`, `1 ≤ q ≤ p`, `0 < m`, and positive weights `ξ`, applying
`weiszfeldPartialExt p q x ξ` strictly decreases `weberCost p q x ξ` whenever
`weiszfeldPartialExt p q x ξ y ≠ y`. -/
theorem weberCost_weiszfeldPartialExt_lt_of_ne {m d : ℕ} {p q : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (hm : 0 < m) (x : Fin m → EuclideanSpace ℝ (Fin d))
    {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) {y : EuclideanSpace ℝ (Fin d)}
    (hne : weiszfeldPartialExt p q x ξ y ≠ y) :
    weberCost p q x ξ (weiszfeldPartialExt p q x ξ y) < weberCost p q x ξ y := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hineq := two_div_mul_weberCost_weiszfeldPartialExt_add_le hp1 hp2 hq1 hqp hm x hξ y
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Fin d, weiszfeldPartialExt p q x ξ y t₀ ≠ y t₀ := by
    by_contra! heq
    exact hne (PiLp.ext heq)
  have hns : ¬ (singularPoints x y t₀).Nonempty := fun hs ↦
    ht₀ (by simp [weiszfeldPartialExt_apply, hs])
  have hWpos : 0 < ∑ i : Fin m, weiszfeldCoordWeight p q x ξ y t₀ i :=
    Finset.sum_pos (fun i _ ↦ weiszfeldCoordWeight_pos hp0 q (hξ i) fun hyt ↦
      hns ⟨i, mem_singularPoints_iff.2 hyt⟩) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hterm_pos :
      0 < (if (singularPoints x y t₀).Nonempty then 0
        else (∑ i : Fin m, weiszfeldCoordWeight p q x ξ y t₀ i) *
          (weiszfeldPartialExt p q x ξ y t₀ - y t₀) ^ 2) := by
    simp only [hns, ↓reduceIte]
    exact mul_pos hWpos (sq_pos_of_ne_zero (sub_ne_zero.2 ht₀))
  have hsum_pos :
      0 < ∑ t : Fin d, if (singularPoints x y t).Nonempty then 0
        else (∑ i : Fin m, weiszfeldCoordWeight p q x ξ y t i) *
          (weiszfeldPartialExt p q x ξ y t - y t) ^ 2 := by
    refine Finset.sum_pos' (fun t _ ↦ ?_) ⟨t₀, Finset.mem_univ _, hterm_pos⟩
    split_ifs with ht
    · exact le_rfl
    · refine mul_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (sq_nonneg _)
      exact (weiszfeldCoordWeight_pos hp0 q (hξ i) fun hyt ↦
        ht ⟨i, mem_singularPoints_iff.2 hyt⟩).le
  have hmul : (2 / q) * weberCost p q x ξ (weiszfeldPartialExt p q x ξ y) <
      (2 / q) * weberCost p q x ξ y := by linarith
  exact lt_of_mul_lt_mul_left hmul (by positivity)

/-- For `1 ≤ p < 2`, `1 ≤ q ≤ p`, `0 < m`, positive weights `ξ`, and `y ∉ singularSet x`,
`weiszfeldOp p q x ξ` does not increase `weberCost p q x ξ`. -/
theorem weberCost_weiszfeldOp_le {m d : ℕ} {p q : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) (hq1 : 1 ≤ q)
    (hqp : q ≤ p) (hm : 0 < m) (x : Fin m → EuclideanSpace ℝ (Fin d)) {ξ : Fin m → ℝ}
    (hξ : ∀ i, 0 < ξ i) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∉ singularSet x) :
    weberCost p q x ξ (weiszfeldOp p q x ξ y) ≤ weberCost p q x ξ y := by
  rw [← weiszfeldPartialExt_eq_weiszfeldOp_of_notMem p q x ξ hy]
  exact weberCost_weiszfeldPartialExt_le hp1 hp2 hq1 hqp hm x hξ y

/-- For `1 ≤ p < 2`, `1 ≤ q ≤ p`, `0 < m`, positive weights `ξ`, and `y ∉ singularSet x`,
`weiszfeldOp p q x ξ` strictly decreases `weberCost p q x ξ` whenever `weiszfeldOp p q x ξ y ≠ y`.
-/
theorem weberCost_weiszfeldOp_lt_of_ne {m d : ℕ} {p q : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (hm : 0 < m) (x : Fin m → EuclideanSpace ℝ (Fin d))
    {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∉ singularSet x)
    (hne : weiszfeldOp p q x ξ y ≠ y) :
    weberCost p q x ξ (weiszfeldOp p q x ξ y) < weberCost p q x ξ y := by
  rw [← weiszfeldPartialExt_eq_weiszfeldOp_of_notMem p q x ξ hy] at hne ⊢
  exact weberCost_weiszfeldPartialExt_lt_of_ne hp1 hp2 hq1 hqp hm x hξ hne

/-- For `1 ≤ p < 2`, `1 ≤ q ≤ p`, `0 < m`, positive weights `ξ`, and `y ∉ singularSet x`,
`weiszfeldOp p q x ξ` preserves `weberCost p q x ξ y` if and only if `weiszfeldOp p q x ξ y = y`.
-/
theorem weberCost_weiszfeldOp_eq_iff {m d : ℕ} {p q : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (hm : 0 < m) (x : Fin m → EuclideanSpace ℝ (Fin d))
    {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∉ singularSet x) :
    weberCost p q x ξ (weiszfeldOp p q x ξ y) = weberCost p q x ξ y ↔
      weiszfeldOp p q x ξ y = y :=
  ⟨fun heq ↦ by_contra fun hne ↦
    (weberCost_weiszfeldOp_lt_of_ne hp1 hp2 hq1 hqp hm x hξ hy hne).ne heq,
   fun heq ↦ by rw [heq]⟩

end DescentProperty

/-! ### Optimality Characterizations at Nonsingular Points -/

section Optimality

/-- For `1 ≤ p < 2`, `1 ≤ q ≤ p`, `0 < m`, positive weights `ξ`, and `y ∉ singularSet x`,
`weiszfeldOp p q x ξ y = y` if and only if `y` is a global minimizer of `weberCost p q x ξ`. -/
theorem weiszfeldOp_eq_self_iff_isMinOn {m d : ℕ} {p q : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (hm : 0 < m) (x : Fin m → EuclideanSpace ℝ (Fin d))
    {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∉ singularSet x) :
    weiszfeldOp p q x ξ y = y ↔ IsMinOn (weberCost p q x ξ) Set.univ y := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  constructor
  · intro hfix z _
    have hdes : desingSubgrad p q x ξ y = 0 := by
      rw [← weiszfeldPartialExt_eq_self_iff_desingSubgrad_zero hp0 hq0 hm hξ hy,
        weiszfeldPartialExt_eq_weiszfeldOp_of_notMem p q x ξ hy, hfix]
    have hgrad : HasGradientAt (weberCost p q x ξ) 0 y := by
      simpa [← desingSubgrad_eq_weberGrad_of_notMem p q x ξ hy, hdes] using
        hasGradientAt_weberCost_of_notMem_singularSet hp1 hq1 x ξ hy
    have hconv : ConvexOn ℝ Set.univ (weberCost p q x ξ ∘ AffineMap.lineMap y z) :=
      (convexOn_weberCost hp1 hq1 x fun i ↦ (hξ i).le).comp_affineMap (AffineMap.lineMap y z)
    have hderiv := (hasGradientAt_iff_hasFDerivAt.1 hgrad).comp_hasDerivAt_of_eq (0 : ℝ)
      AffineMap.hasDerivAt_lineMap (AffineMap.lineMap_apply_zero y z).symm
    have hslope := hconv.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hderiv
    simp only [Function.comp_apply, InnerProductSpace.toDual_apply_apply, inner_zero_left,
      slope_def_field, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, sub_zero,
      div_one] at hslope
    exact sub_nonneg.1 hslope
  · intro hmin
    by_contra hne
    exact not_lt_of_ge (hmin (mem_univ (weiszfeldOp p q x ξ y)))
      (weberCost_weiszfeldOp_lt_of_ne hp1 hp2 hq1 hqp hm x hξ hy hne)

/-- For `1 < p < 2`, `1 ≤ q ≤ p`, `0 < m`, positive weights `ξ`, `y ∉ singularSet x`,
`(1 < q ∨ ¬ Collinear ℝ (Set.range x))`, and a global minimizer `x_star` of `weberCost p q x ξ`,
`weiszfeldOp p q x ξ y = y` if and only if `y = x_star`. -/
theorem weiszfeldOp_eq_self_iff_eq_min {m d : ℕ} {p q : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (hm : 0 < m) (x : Fin m → EuclideanSpace ℝ (Fin d))
    {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) {y x_star : EuclideanSpace ℝ (Fin d)}
    (hy : y ∉ singularSet x) (hcond : 1 < q ∨ ¬ Collinear ℝ (Set.range x))
    (hxstar : IsMinOn (weberCost p q x ξ) Set.univ x_star) :
    weiszfeldOp p q x ξ y = y ↔ y = x_star := by
  rw [weiszfeldOp_eq_self_iff_isMinOn hp1.le hp2 hq1 hqp hm x hξ hy]
  have hsc : StrictConvexOn ℝ Set.univ (weberCost p q x ξ) := by
    rcases hcond with hq | hcol
    · exact strictConvexOn_weberCost_of_one_lt_q hp1 hq hm x hξ
    · exact strictConvexOn_weberCost_of_not_collinear hp1 hq1 x hξ hcol
  exact ⟨fun hmin ↦ hsc.eq_of_isMinOn hmin hxstar (mem_univ y) (mem_univ x_star),
    fun h ↦ h ▸ hxstar⟩

end Optimality

/-! ### Nonsingular Boundary Limits and Continuity -/

section LimitsAndContinuity

private lemma dense_compl_singularSet {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    Dense (singularSet x)ᶜ := by
  rw [Metric.dense_iff]
  intro z r hr
  let δ : ℝ := r / (Real.sqrt d + 1)
  have hδ : 0 < δ := div_pos hr (by positivity)
  have hcoord : ∀ t : Fin d, ∃ a : ℝ, a ∈ Ioo (z t - δ) (z t + δ) ∧ ∀ i : Fin m, a ≠ x i t := by
    intro t
    have hinf : (Ioo (z t - δ) (z t + δ)).Infinite := Set.Ioo_infinite (by linarith)
    have hfin : ((Finset.univ.image fun i : Fin m ↦ x i t : Finset ℝ) : Set ℝ).Finite :=
      Finset.finite_toSet _
    obtain ⟨a, ha1, ha2⟩ := (hinf.sdiff hfin).nonempty
    refine ⟨a, ha1, fun i heq ↦ ha2 ?_⟩
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ i, heq.symm⟩)
  choose f hf using hcoord
  let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 f
  refine ⟨y, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖y - z‖ ^ 2 < r ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ t : Fin d, (y t - z t) ^ 2 ≤ ∑ _t : Fin d, δ ^ 2 := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            have hlt := (hf t).1
            have habs : |f t - z t| ≤ δ := abs_le.2 ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
            simpa [y] using sq_le_sq' (abs_le.1 habs).1 (abs_le.1 habs).2
        _ = (d : ℝ) * δ ^ 2 := by simp
        _ < (Real.sqrt d + 1) ^ 2 * δ ^ 2 := by
            refine mul_lt_mul_of_pos_right ?_ (sq_pos_of_pos hδ)
            have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
            nlinarith [Real.sq_sqrt (Nat.cast_nonneg d)]
        _ = r ^ 2 := by
            have hden : Real.sqrt d + 1 ≠ 0 := by positivity
            dsimp only [δ]
            field_simp [hden]
    exact lt_of_pow_lt_pow_left₀ 2 hr.le hsq
  · intro hy
    obtain ⟨i, t, hit⟩ := (mem_singularSet_iff).1 hy
    exact (hf t).2 i hit

private lemma continuousAt_weiszfeldCoordWeight {m d : ℕ} {p : ℝ} (hp : 0 < p) (q : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (ξ : Fin m → ℝ) (z : EuclideanSpace ℝ (Fin d))
    (t : Fin d) {i : Fin m} (hi : z t ≠ x i t) :
    ContinuousAt (fun y ↦ weiszfeldCoordWeight p q x ξ y t i) z := by
  have hfn : (fun y ↦ weiszfeldCoordWeight p q x ξ y t i) =
      fun y ↦ ξ i * lpNorm p (y - x i) ^ (q - p) * |y t - x i t| ^ (p - 2) :=
    funext fun y ↦ weiszfeldCoordWeight_def p q x ξ y t i
  rw [hfn]
  have hzx : z ≠ x i := fun heq ↦ hi (congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v t) heq)
  have hnorm_ne : lpNorm p (z - x i) ≠ 0 := ((lpNorm_pos_iff hp).2 (sub_ne_zero.2 hzx)).ne'
  have habs_ne : |z t - x i t| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 hi)
  have h1 : ContinuousAt (fun y ↦ lpNorm p (y - x i) ^ (q - p)) z :=
    ((continuous_lpNorm hp).comp (continuous_id.sub continuous_const)).continuousAt.rpow_const
      (Or.inl hnorm_ne)
  have h2 : ContinuousAt (fun y ↦ |y t - x i t| ^ (p - 2)) z :=
    (((PiLp.continuous_apply 2 _ t).sub continuous_const).abs).continuousAt.rpow_const
      (Or.inl habs_ne)
  exact (continuousAt_const.mul h1).mul h2

private lemma continuousAt_weiszfeldOp_coord {m d : ℕ} {p : ℝ} (hp : 0 < p) (q : ℝ)
    (hm : 0 < m) {x : Fin m → EuclideanSpace ℝ (Fin d)} {ξ : Fin m → ℝ}
    (hξ : ∀ i, 0 < ξ i) {z : EuclideanSpace ℝ (Fin d)} {t : Fin d}
    (ht : singularPoints x z t = ∅) :
    ContinuousAt (fun y ↦ weiszfeldOp p q x ξ y t) z := by
  have hne : ∀ i : Fin m, z t ≠ x i t := fun i heq ↦ by
    have hmem : i ∈ singularPoints x z t := mem_singularPoints_iff.2 heq
    rw [ht] at hmem
    exact Finset.notMem_empty i hmem
  have hnum : ContinuousAt (fun y ↦ ∑ i : Fin m, weiszfeldCoordWeight p q x ξ y t i * x i t) z :=
    tendsto_finsetSum Finset.univ fun i _ ↦
      (continuousAt_weiszfeldCoordWeight hp q x ξ z t (hne i)).mul continuousAt_const
  have hden : ContinuousAt (fun y ↦ ∑ i : Fin m, weiszfeldCoordWeight p q x ξ y t i) z :=
    tendsto_finsetSum Finset.univ fun i _ ↦
      continuousAt_weiszfeldCoordWeight hp q x ξ z t (hne i)
  have hden_ne : ∑ i : Fin m, weiszfeldCoordWeight p q x ξ z t i ≠ 0 :=
    (Finset.sum_pos (fun i _ ↦ weiszfeldCoordWeight_pos hp q (hξ i) (hne i))
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩).ne'
  have hfn : (fun y ↦ weiszfeldOp p q x ξ y t) =
      fun y ↦ (∑ i : Fin m, weiszfeldCoordWeight p q x ξ y t i * x i t) /
        (∑ i : Fin m, weiszfeldCoordWeight p q x ξ y t i) :=
    funext fun y ↦ weiszfeldOp_apply p q x ξ y t
  rw [hfn]
  exact hnum.div hden hden_ne

/-- When `(singularPoints x z t).Nonempty`, `weiszfeldOp p q x ξ y t` tends to `z t` as `y → z`
inside `(singularSet x)ᶜ` for `1 ≤ q ≤ p < 2`, `0 < m`, and positive weights `ξ`. -/
theorem tendsto_weiszfeldOp_coord_of_mem_singularPoints {m d : ℕ} {p q : ℝ} (hq1 : 1 ≤ q)
    (hqp : q ≤ p) (hp2 : p < 2) (hm : 0 < m) {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) {z : EuclideanSpace ℝ (Fin d)} {t : Fin d}
    (ht : (singularPoints x z t).Nonempty) :
    Tendsto (fun y ↦ weiszfeldOp p q x ξ y t) (𝓝[(singularSet x)ᶜ] z) (𝓝 (z t)) := by
  have hp1 : 1 ≤ p := hq1.trans hqp
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  obtain ⟨i₀, hi₀⟩ := ht
  have hz_eq : z t = x i₀ t := mem_singularPoints_iff.1 hi₀
  let S : Finset (Fin m) := singularPoints x z t
  let num : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    ∑ i ∈ Sᶜ, weiszfeldCoordWeight p q x ξ y t i * (x i t - z t)
  let denSing : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    ∑ i ∈ S, weiszfeldCoordWeight p q x ξ y t i
  let denNonSing : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    ∑ i ∈ Sᶜ, weiszfeldCoordWeight p q x ξ y t i
  have hnum : Tendsto num (𝓝[(singularSet x)ᶜ] z) (𝓝 (num z)) := by
    have hcont : ContinuousAt num z := by
      refine tendsto_finsetSum Sᶜ fun i hi ↦ ?_
      have hne : z t ≠ x i t := by simpa [S, mem_singularPoints_iff] using hi
      exact (continuousAt_weiszfeldCoordWeight hp0 q x ξ z t hne).mul continuousAt_const
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hw_nonneg (y : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
      0 ≤ weiszfeldCoordWeight p q x ξ y t i := by
    rw [weiszfeldCoordWeight_def]
    exact mul_nonneg (mul_nonneg (hξ i).le (Real.rpow_nonneg (lpNorm_nonneg _ _) _))
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hw_atTop : Tendsto (fun y ↦ weiszfeldCoordWeight p q x ξ y t i₀)
      (𝓝[(singularSet x)ᶜ] z) atTop := by
    rcases eq_or_ne z (x i₀) with rfl | hzx
    · have hq2 : q - 2 < 0 := by linarith
      have hp2_le : p - 2 ≤ 0 := by linarith
      have hnorm_lim : Tendsto (fun y ↦ lpNorm p (y - x i₀))
          (𝓝[(singularSet x)ᶜ] (x i₀)) (𝓝[>] 0) := by
        have hc : ContinuousAt (fun y : EuclideanSpace ℝ (Fin d) ↦ lpNorm p (y - x i₀)) (x i₀) :=
          ((continuous_lpNorm hp0).comp (continuous_id.sub continuous_const)).continuousAt
        refine tendsto_nhdsWithin_iff.2
          ⟨by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (lpNorm_pos_iff hp0).2 <| sub_ne_zero.2 fun heq ↦
          hy (mem_singularSet_iff.2 ⟨i₀, t, congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v t) heq⟩)
      refine tendsto_atTop_mono' _ ?_
        ((tendsto_rpow_neg_nhdsGT_zero hq2).comp hnorm_lim |>.const_mul_atTop (hξ i₀))
      filter_upwards [self_mem_nhdsWithin] with y hy
      have habs_pos : 0 < |y t - x i₀ t| :=
        abs_pos.2 (sub_ne_zero.2 fun heq ↦ hy (mem_singularSet_iff.2 ⟨i₀, t, heq⟩))
      have hle_norm : |y t - x i₀ t| ≤ lpNorm p (y - x i₀) := by
        simpa [PiLp.sub_apply] using abs_apply_le_lpNorm hp0 (y - x i₀) t
      have hnorm_pos : 0 < lpNorm p (y - x i₀) := habs_pos.trans_le hle_norm
      calc ξ i₀ * lpNorm p (y - x i₀) ^ (q - 2)
          = ξ i₀ * lpNorm p (y - x i₀) ^ (q - p) * lpNorm p (y - x i₀) ^ (p - 2) := by
            rw [mul_assoc, ← Real.rpow_add hnorm_pos, show (q - p) + (p - 2) = q - 2 by ring]
        _ ≤ ξ i₀ * lpNorm p (y - x i₀) ^ (q - p) * |y t - x i₀ t| ^ (p - 2) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos habs_pos hle_norm hp2_le)
              (mul_nonneg (hξ i₀).le (Real.rpow_nonneg hnorm_pos.le _))
        _ = weiszfeldCoordWeight p q x ξ y t i₀ := (weiszfeldCoordWeight_def _ _ _ _ _ _ _).symm
    · have hnorm_pos : 0 < lpNorm p (z - x i₀) := (lpNorm_pos_iff hp0).2 (sub_ne_zero.2 hzx)
      have hleft : Tendsto (fun y ↦ ξ i₀ * lpNorm p (y - x i₀) ^ (q - p))
          (𝓝[(singularSet x)ᶜ] z) (𝓝 (ξ i₀ * lpNorm p (z - x i₀) ^ (q - p))) :=
        (continuousAt_const.mul (((continuous_lpNorm hp0).comp
          (continuous_id.sub continuous_const)).continuousAt.rpow_const
            (Or.inl hnorm_pos.ne'))).tendsto.mono_left nhdsWithin_le_nhds
      have habs_lim : Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ |y t - x i₀ t|)
          (𝓝[(singularSet x)ᶜ] z) (𝓝[>] 0) := by
        have hc : ContinuousAt (fun y : EuclideanSpace ℝ (Fin d) ↦ |y t - x i₀ t|) z :=
          ((PiLp.continuous_apply 2 _ t).sub continuous_const).abs.continuousAt
        refine tendsto_nhdsWithin_iff.2
          ⟨by simpa [hz_eq] using hc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact abs_pos.2 (sub_ne_zero.2 fun heq ↦ hy (mem_singularSet_iff.2 ⟨i₀, t, heq⟩))
      simpa only [weiszfeldCoordWeight_def, Function.comp_def] using
        hleft.pos_mul_atTop (mul_pos (hξ i₀) (Real.rpow_pos_of_pos hnorm_pos _))
          ((tendsto_rpow_neg_nhdsGT_zero (sub_neg.2 hp2)).comp habs_lim)
  have hdenSing : Tendsto denSing (𝓝[(singularSet x)ᶜ] z) atTop :=
    tendsto_atTop_mono (fun y ↦ Finset.single_le_sum (fun i _ ↦ hw_nonneg y i) hi₀) hw_atTop
  have hden : Tendsto (fun y ↦ denSing y + denNonSing y) (𝓝[(singularSet x)ᶜ] z) atTop :=
    tendsto_atTop_mono (fun y ↦ le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ ↦ hw_nonneg y i)) hdenSing
  have hdiff : Tendsto (fun y ↦ weiszfeldOp p q x ξ y t - z t)
      (𝓝[(singularSet x)ᶜ] z) (𝓝 0) := by
    refine (hnum.div_atTop hden).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hSpos := sum_weiszfeldCoordWeight_pos hp0 q hm hξ hy t
    rw [weiszfeldOp_apply, div_sub' hSpos.ne', Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_sum_compl S fun i ↦ weiszfeldCoordWeight p q x ξ y t i]
    have hsplit_num : ∑ i : Fin m, (weiszfeldCoordWeight p q x ξ y t i * x i t -
        weiszfeldCoordWeight p q x ξ y t i * z t) = num y := by
      rw [← Finset.sum_add_sum_compl S]
      have hz0 : ∑ i ∈ S, (weiszfeldCoordWeight p q x ξ y t i * x i t -
          weiszfeldCoordWeight p q x ξ y t i * z t) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [mem_singularPoints_iff.1 hi]
      rw [hz0, zero_add]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit_num]
  simpa using hdiff.add (tendsto_const_nhds (x := z t))

/-- When `singularPoints x z t = ∅`, `weiszfeldOp p q x ξ y t` tends to `weiszfeldOp p q x ξ z t`
as `y → z` inside `(singularSet x)ᶜ` for `0 < p`, `0 < m`, and positive weights `ξ`. -/
theorem tendsto_weiszfeldOp_coord_of_not_mem_singularPoints {m d : ℕ} {p : ℝ} (hp : 0 < p)
    (q : ℝ) (hm : 0 < m) {x : Fin m → EuclideanSpace ℝ (Fin d)} {ξ : Fin m → ℝ}
    (hξ : ∀ i, 0 < ξ i) {z : EuclideanSpace ℝ (Fin d)} {t : Fin d}
    (ht : singularPoints x z t = ∅) :
    Tendsto (fun y ↦ weiszfeldOp p q x ξ y t) (𝓝[(singularSet x)ᶜ] z)
      (𝓝 (weiszfeldOp p q x ξ z t)) :=
  (continuousAt_weiszfeldOp_coord hp q hm hξ ht).tendsto.mono_left nhdsWithin_le_nhds

/-- For `1 ≤ q ≤ p < 2`, `0 < m`, and positive weights `ξ`, `weiszfeldOp p q x ξ y` tends to
`weiszfeldPartialExt p q x ξ z` as `y → z` inside `(singularSet x)ᶜ`. -/
theorem tendsto_weiszfeldOp_weiszfeldPartialExt {m d : ℕ} {p q : ℝ} (hq1 : 1 ≤ q) (hqp : q ≤ p)
    (hp2 : p < 2) (hm : 0 < m) (x : Fin m → EuclideanSpace ℝ (Fin d)) {ξ : Fin m → ℝ}
    (hξ : ∀ i, 0 < ξ i) (z : EuclideanSpace ℝ (Fin d)) :
    Tendsto (weiszfeldOp p q x ξ) (𝓝[(singularSet x)ᶜ] z)
      (𝓝 (weiszfeldPartialExt p q x ξ z)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le (hq1.trans hqp)
  have hcoord : Tendsto (fun y ↦ WithLp.ofLp (weiszfeldOp p q x ξ y))
      (𝓝[(singularSet x)ᶜ] z) (𝓝 (WithLp.ofLp (weiszfeldPartialExt p q x ξ z))) := by
    rw [tendsto_pi_nhds]
    intro t
    by_cases ht : (singularPoints x z t).Nonempty
    · have heq : weiszfeldPartialExt p q x ξ z t = z t := by
        simp [weiszfeldPartialExt_apply, ht]
      rw [heq]
      exact tendsto_weiszfeldOp_coord_of_mem_singularPoints hq1 hqp hp2 hm hξ ht
    · have hmt : singularPoints x z t = ∅ := Finset.not_nonempty_iff_eq_empty.1 ht
      have heq : weiszfeldPartialExt p q x ξ z t = weiszfeldOp p q x ξ z t := by
        simp [weiszfeldPartialExt_apply, ht]
      rw [heq]
      exact tendsto_weiszfeldOp_coord_of_not_mem_singularPoints hp0 q hm hξ hmt
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).continuousAt.tendsto.comp hcoord

/-- If `(singularPoints x z t).Nonempty` for every coordinate `t`, then `weiszfeldOp p q x ξ y`
tends to `z` as `y → z` inside `(singularSet x)ᶜ` for `1 ≤ q ≤ p < 2`, `0 < m`, and positive
weights `ξ`. -/
theorem tendsto_weiszfeldOp_self_of_forall_nonempty {m d : ℕ} {p q : ℝ} (hq1 : 1 ≤ q)
    (hqp : q ≤ p) (hp2 : p < 2) (hm : 0 < m) (x : Fin m → EuclideanSpace ℝ (Fin d))
    {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) {z : EuclideanSpace ℝ (Fin d)}
    (hz : ∀ t : Fin d, (singularPoints x z t).Nonempty) :
    Tendsto (weiszfeldOp p q x ξ) (𝓝[(singularSet x)ᶜ] z) (𝓝 z) := by
  have heq : weiszfeldPartialExt p q x ξ z = z := by
    ext t
    simp [weiszfeldPartialExt_apply, hz t]
  simpa [heq] using tendsto_weiszfeldOp_weiszfeldPartialExt hq1 hqp hp2 hm x hξ z

/-- At every data point `x l`, `weiszfeldOp p q x ξ y` tends to `x l` as `y → x l` inside
`(singularSet x)ᶜ` for `1 ≤ q ≤ p < 2`, `0 < m`, and positive weights `ξ`. -/
theorem tendsto_weiszfeldOp_self_dataPoint {m d : ℕ} {p q : ℝ} (hq1 : 1 ≤ q) (hqp : q ≤ p)
    (hp2 : p < 2) (hm : 0 < m) (x : Fin m → EuclideanSpace ℝ (Fin d)) {ξ : Fin m → ℝ}
    (hξ : ∀ i, 0 < ξ i) (l : Fin m) :
    Tendsto (weiszfeldOp p q x ξ) (𝓝[(singularSet x)ᶜ] (x l)) (𝓝 (x l)) :=
  tendsto_weiszfeldOp_self_of_forall_nonempty hq1 hqp hp2 hm x hξ fun _ ↦
    ⟨l, mem_singularPoints_iff.2 rfl⟩

/-- For `1 ≤ q ≤ p < 2`, `0 < m`, and positive weights `ξ`, `weiszfeldOp p q x ξ y` tends to `z`
as `y → z` inside `(singularSet x)ᶜ` if and only if `weiszfeldPartialExt p q x ξ z = z`. -/
theorem tendsto_weiszfeldOp_self_iff {m d : ℕ} {p q : ℝ} (hq1 : 1 ≤ q) (hqp : q ≤ p)
    (hp2 : p < 2) (hm : 0 < m) (x : Fin m → EuclideanSpace ℝ (Fin d)) {ξ : Fin m → ℝ}
    (hξ : ∀ i, 0 < ξ i) (z : EuclideanSpace ℝ (Fin d)) :
    Tendsto (weiszfeldOp p q x ξ) (𝓝[(singularSet x)ᶜ] z) (𝓝 z) ↔
      weiszfeldPartialExt p q x ξ z = z := by
  constructor
  · intro hlim
    have hne : (𝓝[(singularSet x)ᶜ] z).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 ((dense_compl_singularSet x) z)
    exact tendsto_nhds_unique (tendsto_weiszfeldOp_weiszfeldPartialExt hq1 hqp hp2 hm x hξ z) hlim
  · intro heq
    simpa [heq] using tendsto_weiszfeldOp_weiszfeldPartialExt hq1 hqp hp2 hm x hξ z

/-- Away from `singularSet x`, `weiszfeldOp p q x ξ` is continuous at `z` when `0 < p`, `0 < m`,
and `∀ i, 0 < ξ i`. -/
theorem continuousAt_weiszfeldOp_of_notMem {m d : ℕ} {p : ℝ} (hp : 0 < p) (q : ℝ) (hm : 0 < m)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∉ singularSet x) :
    ContinuousAt (weiszfeldOp p q x ξ) z := by
  have hcoord : ContinuousAt (fun y ↦ WithLp.ofLp (weiszfeldOp p q x ξ y)) z :=
    continuousAt_pi.2 fun t ↦
      continuousAt_weiszfeldOp_coord hp q hm hξ (singularPoints_eq_empty_of_notMem hz t)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).continuousAt.comp hcoord

end LimitsAndContinuity

end Papers.arxiv_2412_15546
