module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Casey, "Quantitative control on the
   Carleson $\varepsilon$-function determines regularity", arXiv:2410.18422 (v2),
   https://arxiv.org/abs/2410.18422v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2410_18422.Defs
public import Papers.arxiv_2410_18422.TrappedBoundary
public import Papers.arxiv_2410_18422.HalfScales

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2410_18422.UnitDiskWitness

/-!
# Triangle Lemma, Dyadic Scales Theorem, and Main Lemma 1

The Triangle Lemma, binary line-address counting lemma, Iterated Triangle Lemma, Dyadic Scales
Theorem, and Main Lemma 1 (directed Hausdorff excess from good approximating lines to
$\partial\Omega \cap B(x_0, r)$) from Section 3 of Emily Casey, *"Quantitative control on the
Carleson $\varepsilon$-function determines regularity"*, `arXiv:2410.18422v2`.

## Main declarations
- `triangle_lemma`, `triangle_lemma_literal_subscript_counterexample`.
- `dyadicMod`, `dyadicLambda`, `lineAddress`, `lineAddress_zero`, `lineAddress_succ`,
  `lineAddress_lt_two_pow`, `lineAddress_mul_add_dyadicMod`, `lineAddress_pred_eq_half`.
- `iteratedTriangleConst`, `iterated_triangle_lemma`.
- `dyadic_scales_at`, `dyadic_scales`.
- `exists_frontier_ball_dist_lt_of_goodApproxLine`, `main_lemma_1_of_goodApproxLine`,
  `main_lemma_1`.

## Source correspondence
- `main.tex`, Section 1 (lines 383–392) and Section 3
  (lines 1247–1588):
  - `\label{LEM: Triangle Lemma}` (Lemma 6): `triangle_lemma`.
  - `\label{LEM: S(k,n,m) to S(k+1,n,m)}` (Lemma 8): `lineAddress_succ`.
  - `\label{LEM: Iterated Triangle Lemma (Step 3)}` (Lemma 7): `iterated_triangle_lemma`.
  - `\label{LEM: Dyadic Scales Lemma}` (Theorem 2): `dyadic_scales_at`, `dyadic_scales`.
  - `\label{LEM: Main Lemma 1}` (Lemma 1): `main_lemma_1_of_goodApproxLine`,
    `exists_frontier_ball_dist_lt_of_goodApproxLine`, `main_lemma_1`.

## Formalization Notes
- In Lemma 6 (`\label{LEM: Triangle Lemma}`, line 1258 of
  `main.tex`, `arXiv:2410.18422v2`), the third displayed inequality
  prints $L_{k+1}^j$ instead of $L_k^j$, whereas the preceding display (line 1249) and the proof
  (lines 1383–1411) use $L_k^j$. `triangle_lemma` formalizes the corrected statement with $L_k^j$,
  and `triangle_lemma_literal_subscript_counterexample` proves that the literal $L_{k+1}^j$
  inequality fails on the unit disk $B(0, 1)$.
-/

public section

namespace Papers.arxiv_2410_18422

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

variable {Ω : Set Plane} {x₀ y : Plane} {α C₀ r₀ s₀ : ℝ}

/-! ### 1. Chord-length bound, Triangle Lemma, and subscript counterexample -/

private lemma norm_sub_le_norm_mul_angle {u v : Plane} (hnorm : ‖u‖ = ‖v‖) :
    ‖u - v‖ ≤ ‖u‖ * InnerProductGeometry.angle u v := by
  rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hupos
  · simp [norm_eq_zero.mp hu0.symm, norm_eq_zero.mp (hnorm ▸ hu0.symm)]
  · set θ : ℝ := InnerProductGeometry.angle u v
    have hθ₀ : 0 ≤ θ := InnerProductGeometry.angle_nonneg u v
    have hθπ : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi u v
    have hinner : ⟪u, v⟫ = Real.cos θ * (‖u‖ * ‖v‖) := by
      have hne : ‖u‖ * ‖v‖ ≠ 0 := by rw [← hnorm]; positivity
      rw [InnerProductGeometry.cos_angle, div_mul_cancel₀ _ hne]
    have hcos_half : 1 - Real.cos θ = 2 * (Real.sin (θ / 2)) ^ 2 := by
      have h2 := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h2
      nlinarith only [h2, Real.sin_sq_add_cos_sq (θ / 2)]
    have hsq : ‖u - v‖ ^ 2 = (2 * ‖u‖ * Real.sin (θ / 2)) ^ 2 := by
      rw [norm_sub_pow_two_real, hinner, ← hnorm]
      calc ‖u‖ ^ 2 - 2 * (Real.cos θ * (‖u‖ * ‖u‖)) + ‖u‖ ^ 2
          = 2 * ‖u‖ ^ 2 * (1 - Real.cos θ) := by ring
        _ = 2 * ‖u‖ ^ 2 * (2 * (Real.sin (θ / 2)) ^ 2) := by rw [hcos_half]
        _ = (2 * ‖u‖ * Real.sin (θ / 2)) ^ 2 := by ring
    have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hle : 2 * ‖u‖ * Real.sin (θ / 2) ≤ ‖u‖ * θ := by
      nlinarith only [Real.sin_le (by linarith : 0 ≤ θ / 2), hupos]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <|
      hsq ▸ pow_le_pow_left₀ (by positivity) hle 2

private lemma dist_le_dist_mul_angle {a b c : Plane} (hdist : dist b a = dist c a) :
    dist b c ≤ dist b a * InnerProductGeometry.angle (b - a) (c - a) := by
  have hnorm : ‖b - a‖ = ‖c - a‖ := by simpa [dist_eq_norm] using hdist
  simpa [dist_eq_norm, sub_sub_sub_cancel_right] using norm_sub_le_norm_mul_angle hnorm

private lemma rpow_base_bound {s s₀ e : ℝ} {k : ℕ} (hk : 1 ≤ k) (hs₀ : 0 < s₀) (he : 0 < e)
    (hs_nn : 0 ≤ s) (hs_le : s ≤ s₀ * (3 / 4 : ℝ) ^ (k - 1)) :
    s ^ e ≤ s₀ ^ e * (3 / 4 : ℝ) ^ (((k : ℝ) - 1) * e) := by
  calc s ^ e ≤ (s₀ * (3 / 4 : ℝ) ^ (k - 1)) ^ e := Real.rpow_le_rpow hs_nn hs_le he.le
    _ = s₀ ^ e * ((3 / 4 : ℝ) ^ (k - 1)) ^ e := Real.mul_rpow hs₀.le (by positivity)
    _ = s₀ ^ e * ((3 / 4 : ℝ) ^ ((k - 1 : ℕ) : ℝ)) ^ e := by rw [Real.rpow_natCast]
    _ = s₀ ^ e * (3 / 4 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * e) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    _ = s₀ ^ e * (3 / 4 : ℝ) ^ (((k : ℝ) - 1) * e) := by rw [Nat.cast_sub hk, Nat.cast_one]

private lemma triangle_branch_bound {p q w : Plane} {α C₀ s₀ t : ℝ} {k : ℕ}
    (hα₀ : 0 < α) (hC₀ : 0 < C₀) (hs₀ : 0 < s₀) (hk : 1 ≤ k) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hbase_pos : 0 < dist p q) (hbase_le : dist p q ≤ s₀ * (3 / 4 : ℝ) ^ (k - 1))
    (hleg_pos : 0 < dist p w) (hleg_le : dist p w ≤ s₀ * (3 / 4 : ℝ) ^ k)
    (hdiff : |dist p w - dist p q / 2| < C₀ ^ 2 * dist p q ^ (α + 1))
    (hang : InnerProductGeometry.angle (w - p) (q - p) <
      halfScalesAngleConst C₀ * dist p q ^ (α / 2)) :
    dist (p + (t / 2) • (q - p)) (p + t • (w - p)) <
      halfScalesAngleConst C₀ * s₀ ^ (α / 2 + 1) *
        (3 / 4 : ℝ) ^ ((k : ℝ) + ((k : ℝ) - 1) * (α / 2)) +
      C₀ ^ 2 * s₀ ^ (α + 1) * (3 / 4 : ℝ) ^ (((k : ℝ) - 1) * (α + 1)) := by
  have hC₁ : 0 < halfScalesAngleConst C₀ := halfScalesAngleConst_pos hC₀
  rcases eq_or_lt_of_le ht₀ with rfl | ht_pos
  · simp only [zero_div, zero_smul, add_zero, dist_self]; positivity
  · set sb : ℝ := dist p q; set sl : ℝ := dist p w
    let x_base : Plane := p + (t / 2) • (q - p); let x_leg : Plane := p + t • (w - p)
    let v : Plane := p + (t * sl / sb) • (q - p)
    have hnorm_qp : ‖q - p‖ = sb := by rw [← dist_eq_norm, dist_comm]
    have hnorm_wp : ‖w - p‖ = sl := by rw [← dist_eq_norm, dist_comm]
    have hd_leg : dist x_leg p = t * sl := by
      dsimp [x_leg]; rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos, hnorm_wp]
    have hd_v : dist v p = t * sl := by
      dsimp [v]; rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < t * sl / sb), hnorm_qp, div_mul_cancel₀ _ hbase_pos.ne']
    have hang_eq : InnerProductGeometry.angle (x_leg - p) (v - p) =
        InnerProductGeometry.angle (w - p) (q - p) := by
      dsimp [x_leg, v]; rw [add_sub_cancel_left, add_sub_cancel_left,
        InnerProductGeometry.angle_smul_left_of_pos _ _ ht_pos,
        InnerProductGeometry.angle_smul_right_of_pos _ _ (by positivity : 0 < t * sl / sb)]
    have h1 : dist x_leg v < halfScalesAngleConst C₀ * sl * sb ^ (α / 2) := by
      have hch := dist_le_dist_mul_angle (hd_leg.trans hd_v.symm); rw [hd_leg, hang_eq] at hch
      have hpos : 0 < sl * (halfScalesAngleConst C₀ * sb ^ (α / 2)) := by positivity
      exact (hch.trans_lt (mul_lt_mul_of_pos_left hang (by positivity))).trans_le
        (by nlinarith only [ht₁, hpos])
    have h2 : dist v x_base < C₀ ^ 2 * sb ^ (α + 1) := by
      have hsub : v - x_base = ((t / sb) * (sl - sb / 2)) • (q - p) := by
        dsimp [v, x_base]
        rw [show p + (t * sl / sb) • (q - p) - (p + (t / 2) • (q - p)) =
          (t * sl / sb - t / 2) • (q - p) by module]
        congr 1; field_simp [hbase_pos.ne']
      have hd : dist v x_base = t * |sl - sb / 2| := by
        rw [dist_eq_norm, hsub, norm_smul, hnorm_qp, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by positivity : 0 < t / sb)]; field_simp [hbase_pos.ne']
      have hpos : 0 < C₀ ^ 2 * sb ^ (α + 1) := by positivity
      exact (hd ▸ mul_lt_mul_of_pos_left hdiff ht_pos).trans_le (by nlinarith only [ht₁, hpos])
    have hterm1 : halfScalesAngleConst C₀ * sl * sb ^ (α / 2) ≤
        halfScalesAngleConst C₀ * s₀ ^ (α / 2 + 1) *
          (3 / 4 : ℝ) ^ ((k : ℝ) + ((k : ℝ) - 1) * (α / 2)) := by
      have hprod := mul_le_mul hleg_le (rpow_base_bound hk hs₀ (half_pos hα₀) hbase_pos.le hbase_le)
        (by positivity) (by positivity)
      rw [show (s₀ * (3 / 4 : ℝ) ^ k) * (s₀ ^ (α / 2) * (3 / 4 : ℝ) ^ (((k : ℝ) - 1) * (α / 2))) =
          s₀ ^ (α / 2 + 1) * (3 / 4 : ℝ) ^ ((k : ℝ) + ((k : ℝ) - 1) * (α / 2)) by
        rw [Real.rpow_add hs₀, Real.rpow_one, Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 4),
          Real.rpow_natCast]; ring] at hprod
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hprod hC₁.le
    have hterm2 : C₀ ^ 2 * sb ^ (α + 1) ≤
        C₀ ^ 2 * s₀ ^ (α + 1) * (3 / 4 : ℝ) ^ (((k : ℝ) - 1) * (α + 1)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (rpow_base_bound hk hs₀ (by linarith) hbase_pos.le hbase_le) (sq_nonneg C₀)
    have htri := dist_triangle x_base v x_leg
    rw [dist_comm x_base v, dist_comm v x_leg] at htri
    linarith only [htri, h1, h2, hterm1, hterm2]

/-- Dyadic points on the base of each iterated isosceles triangle $T_k^j$ are approximated at
one finer scale by the apex $z_k^j$ (midpoint) and by dyadic points on the left and right legs
$L_k^{j-1}$ and $L_k^j$. -/
theorem triangle_lemma {z : ℕ → ℕ → Plane} (hα₀ : 0 < α) (hC₀ : 0 < C₀) (hs₀ : 0 < s₀)
    (hz_even : ∀ k j, j ≤ 2 ^ k → z (k + 1) (2 * j) = z k j)
    (hz_dist : ∀ k j, j < 2 ^ k →
      s₀ / (2 : ℝ) ^ k ≤ dist (z k j) (z k (j + 1)) ∧
      dist (z k j) (z k (j + 1)) ≤ s₀ * (3 / 4 : ℝ) ^ k)
    (hz_tri : ∀ k, 1 ≤ k → ∀ j, j < 2 ^ k → Odd j →
      dist (z k (j - 1)) (z k j) = dist (z k (j + 1)) (z k j) ∧
      |dist (z k (j - 1)) (z k j) - dist (z k (j - 1)) (z k (j + 1)) / 2| <
        C₀ ^ 2 * dist (z k (j - 1)) (z k (j + 1)) ^ (α + 1) ∧
      |dist (z k (j + 1)) (z k j) - dist (z k (j - 1)) (z k (j + 1)) / 2| <
        C₀ ^ 2 * dist (z k (j - 1)) (z k (j + 1)) ^ (α + 1) ∧
      lineAngle (lineThrough (z k (j - 1)) (z k j))
        (lineThrough (z (k - 1) ((j - 1) / 2)) (z (k - 1) ((j + 1) / 2))) =
        lineAngle (lineThrough (z k j) (z k (j + 1)))
          (lineThrough (z (k - 1) ((j - 1) / 2)) (z (k - 1) ((j + 1) / 2))) ∧
      lineAngle (lineThrough (z k (j - 1)) (z k j))
        (lineThrough (z (k - 1) ((j - 1) / 2)) (z (k - 1) ((j + 1) / 2))) <
        halfScalesAngleConst C₀ * dist (z k (j - 1)) (z k (j + 1)) ^ (α / 2) ∧
      lineAngle (lineThrough (z k j) (z k (j + 1)))
        (lineThrough (z (k - 1) ((j - 1) / 2)) (z (k - 1) ((j + 1) / 2))) <
        halfScalesAngleConst C₀ * dist (z k (j - 1)) (z k (j + 1)) ^ (α / 2) ∧
      ∀ m, 1 ≤ m →
        dist (z k j) (dyadicSegmentPt (z (k - 1) ((j - 1) / 2))
          (z (k - 1) ((j + 1) / 2)) m (2 ^ (m - 1))) <
          C₀ * dist (z k (j - 1)) (z k (j + 1)) ^ (α / 2 + 1))
    {k j m n : ℕ} (hk : 1 ≤ k) (hj : j < 2 ^ k) (hodd : Odd j) (hm : 1 ≤ m) (hn : n < 2 ^ m) :
    (n = 2 ^ (m - 1) →
      dist (z k j) (dyadicSegmentPt (z (k - 1) ((j - 1) / 2))
        (z (k - 1) ((j + 1) / 2)) m (2 ^ (m - 1))) <
        C₀ * s₀ ^ (α / 2 + 1) * (3 / 4 : ℝ) ^ (((k : ℝ) - 1) * (α / 2 + 1))) ∧
    (n < 2 ^ (m - 1) →
      dist (dyadicSegmentPt (z (k - 1) ((j - 1) / 2)) (z (k - 1) ((j + 1) / 2)) m n)
        (dyadicSegmentPt (z k (j - 1)) (z k j) (m - 1) n) <
        halfScalesAngleConst C₀ * s₀ ^ (α / 2 + 1) *
          (3 / 4 : ℝ) ^ ((k : ℝ) + ((k : ℝ) - 1) * (α / 2)) +
        C₀ ^ 2 * s₀ ^ (α + 1) * (3 / 4 : ℝ) ^ (((k : ℝ) - 1) * (α + 1))) ∧
    (2 ^ (m - 1) < n →
      dist (dyadicSegmentPt (z (k - 1) ((j - 1) / 2)) (z (k - 1) ((j + 1) / 2)) m n)
        (dyadicSegmentPt (z k j) (z k (j + 1)) (m - 1) (n - 2 ^ (m - 1))) <
        halfScalesAngleConst C₀ * s₀ ^ (α / 2 + 1) *
          (3 / 4 : ℝ) ^ ((k : ℝ) + ((k : ℝ) - 1) * (α / 2)) +
        C₀ ^ 2 * s₀ ^ (α + 1) * (3 / 4 : ℝ) ^ (((k : ℝ) - 1) * (α + 1))) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨i, rfl⟩ := hodd
  have hi : i < 2 ^ k' := by rw [pow_succ'] at hj; omega
  have h1 : (2 * i + 1 - 1) / 2 = i := by omega
  have h2 : (2 * i + 1 + 1) / 2 = i + 1 := by omega
  have h3 : 2 * i + 1 - 1 = 2 * i := by omega
  have h4 : 2 * i + 1 + 1 = 2 * (i + 1) := by omega
  have hzL : z (k' + 1) (2 * i) = z k' i := hz_even k' i hi.le
  have hzR : z (k' + 1) (2 * (i + 1)) = z k' (i + 1) := hz_even k' (i + 1) (Nat.succ_le_of_lt hi)
  obtain ⟨hiso, hdiffL, hdiffR, _, hangL, hangR, hmid⟩ :=
    hz_tri (k' + 1) hk (2 * i + 1) hj ⟨i, rfl⟩
  rw [h1, h2] at hangL hangR hmid ⊢
  simp only [Nat.add_sub_cancel, h3, h4, hzL, hzR] at hiso hdiffL hdiffR hangL hangR hmid ⊢
  set p : Plane := z k' i; set q : Plane := z k' (i + 1); set w : Plane := z (k' + 1) (2 * i + 1)
  obtain ⟨hbp_lo, hbp_hi⟩ := hz_dist k' i hi
  obtain ⟨hlL_lo, hlL_hi⟩ := hz_dist (k' + 1) (2 * i) (by omega)
  obtain ⟨hlR_lo, hlR_hi⟩ := hz_dist (k' + 1) (2 * i + 1) hj
  rw [hzL] at hlL_lo hlL_hi; rw [h4, hzR, dist_comm] at hlR_lo hlR_hi
  have hbp_pos : 0 < dist p q := lt_of_lt_of_le (by positivity) hbp_lo
  have hlL_pos : 0 < dist p w := lt_of_lt_of_le (by positivity) hlL_lo
  have hlR_pos : 0 < dist q w := lt_of_lt_of_le (by positivity) hlR_lo
  obtain ⟨hangleL, hangleR⟩ := isosceles_base_angle_eq_lineAngle hiso (dist_pos.mp hbp_pos)
    (dist_pos.mp hlL_pos).symm (dist_pos.mp hlR_pos).symm
  have hpow_m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
  refine ⟨fun _ ↦ ?_, fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have hsb := rpow_base_bound hk hs₀ (by linarith : 0 < α / 2 + 1) hbp_pos.le
      (by simpa using hbp_hi)
    exact (hmid m hm).trans_le (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsb hC₀.le)
  · set t : ℝ := (n : ℝ) / (2 : ℝ) ^ (m - 1)
    have ht₁ : t ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m - 1))]; exact_mod_cast hlt.le
    rw [show dyadicSegmentPt p q m n = p + (t / 2) • (q - p) by
          rw [dyadicSegmentPt_def, hpow_m]; congr 2; dsimp [t]; ring,
        dyadicSegmentPt_def p w (m - 1) n]
    exact triangle_branch_bound hα₀ hC₀ hs₀ hk (by positivity) ht₁ hbp_pos (by simpa using hbp_hi)
      hlL_pos hlL_hi hdiffL (by rw [hangleL, lineAngle_comm]; exact hangL)
  · set d : ℕ := n - 2 ^ (m - 1); set u : ℝ := 1 - (d : ℝ) / (2 : ℝ) ^ (m - 1)
    have hd_lt : d < 2 ^ (m - 1) := by
      have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
      omega
    have hu₀ : 0 ≤ u := by
      dsimp [u]; rw [sub_nonneg, div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m - 1))]
      exact_mod_cast hd_lt.le
    have hpt1 : dyadicSegmentPt p q m n = q + (u / 2) • (p - q) := by
      rw [dyadicSegmentPt_def]
      have hn_eq : (n : ℝ) = (2 : ℝ) ^ (m - 1) + (d : ℝ) := by exact_mod_cast (by omega : n = _)
      have hcoef : (n : ℝ) / (2 : ℝ) ^ m = 1 - u / 2 := by
        dsimp [u]; rw [hn_eq, hpow_m]; field_simp [(by positivity : (2 : ℝ) ^ (m - 1) ≠ 0)]; ring
      rw [hcoef]; module
    rw [hpt1, show dyadicSegmentPt w q (m - 1) d = q + u • (w - q) by
      rw [dyadicSegmentPt_def]; dsimp [u]; module]
    exact triangle_branch_bound hα₀ hC₀ hs₀ hk hu₀
      (by dsimp [u]; linarith [show (0 : ℝ) ≤ (d : ℝ) / (2 : ℝ) ^ (m - 1) by positivity])
      (by rwa [dist_comm]) (by simpa [dist_comm] using hbp_hi) hlR_pos hlR_hi
      (by rwa [dist_comm q p]) (by rw [hangleR, lineAngle_comm, dist_comm q p]; exact hangR)

/-- Counterexample to substituting the next-generation leg $L_{k+1}^j$ for $L_k^j$ in the
right-branch triangle inequality: on the open unit disk $B(0, 1)$ with $\alpha = 1/2$, $C_0 = 2$,
$r_0 = 1$, $x_0 = (1, 0)$, and $s_0 = 10^{-6}$, all standing hypotheses and iterated-triangle
existence hold, yet the inequality with $L_{k+1}^j = L_2^1$ at $k = 1$, $j = 1$, $m = 2$, $n = 3$,
$d = 1$ fails strictly for every boundary point $y \in \partial B(x_0, s_0) \cap \partial B(0, 1)$
and every iterated triangle family $z$. -/
theorem triangle_lemma_literal_subscript_counterexample :
    let Ω : Set Plane := Metric.ball (0 : Plane) 1
    let α : ℝ := 1 / 2
    let C₀ : ℝ := 2
    let x₀ : Plane := circlePt 0 1 0
    let s₀ : ℝ := 1 / 10 ^ 6
    IsPlanarJordanDomain Ω ∧
      (∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ 1 → carlesonEpsilon Ω x r ≤ C₀ * r ^ α) ∧
      x₀ ∈ frontier Ω ∧
      (Metric.sphere x₀ s₀ ∩ frontier Ω).Nonempty ∧
      ∀ y ∈ Metric.sphere x₀ s₀ ∩ frontier Ω,
        (∃ z : ℕ → ℕ → Plane,
          z 0 0 = x₀ ∧ z 0 1 = y ∧
          (∀ k j, j ≤ 2 ^ k → z k j ∈ frontier Ω) ∧
          (∀ k j, j ≤ 2 ^ k → z (k + 1) (2 * j) = z k j) ∧
          (∀ k j, j < 2 ^ k →
            s₀ / (2 : ℝ) ^ k ≤ dist (z k j) (z k (j + 1)) ∧
            dist (z k j) (z k (j + 1)) ≤ s₀ * (3 / 4 : ℝ) ^ k) ∧
          (∀ k, 1 ≤ k → ∀ j, j < 2 ^ k → Odd j →
            dist (z k (j - 1)) (z k j) = dist (z k (j + 1)) (z k j) ∧
            |dist (z k (j - 1)) (z k j) - dist (z k (j - 1)) (z k (j + 1)) / 2| <
              C₀ ^ 2 * dist (z k (j - 1)) (z k (j + 1)) ^ (α + 1) ∧
            |dist (z k (j + 1)) (z k j) - dist (z k (j - 1)) (z k (j + 1)) / 2| <
              C₀ ^ 2 * dist (z k (j - 1)) (z k (j + 1)) ^ (α + 1) ∧
            lineAngle (lineThrough (z k (j - 1)) (z k j))
              (lineThrough (z (k - 1) ((j - 1) / 2)) (z (k - 1) ((j + 1) / 2))) =
              lineAngle (lineThrough (z k j) (z k (j + 1)))
                (lineThrough (z (k - 1) ((j - 1) / 2)) (z (k - 1) ((j + 1) / 2))) ∧
            lineAngle (lineThrough (z k (j - 1)) (z k j))
              (lineThrough (z (k - 1) ((j - 1) / 2)) (z (k - 1) ((j + 1) / 2))) <
              halfScalesAngleConst C₀ * dist (z k (j - 1)) (z k (j + 1)) ^ (α / 2) ∧
            lineAngle (lineThrough (z k j) (z k (j + 1)))
              (lineThrough (z (k - 1) ((j - 1) / 2)) (z (k - 1) ((j + 1) / 2))) <
              halfScalesAngleConst C₀ * dist (z k (j - 1)) (z k (j + 1)) ^ (α / 2) ∧
            ∀ m, 1 ≤ m →
              dist (z k j) (dyadicSegmentPt (z (k - 1) ((j - 1) / 2))
                (z (k - 1) ((j + 1) / 2)) m (2 ^ (m - 1))) <
                C₀ * dist (z k (j - 1)) (z k (j + 1)) ^ (α / 2 + 1))) ∧
        ∀ z : ℕ → ℕ → Plane,
          z 0 0 = x₀ → z 0 1 = y →
          (∀ k j, j ≤ 2 ^ k → z (k + 1) (2 * j) = z k j) →
          (∀ k j, j < 2 ^ k →
            s₀ / (2 : ℝ) ^ k ≤ dist (z k j) (z k (j + 1)) ∧
            dist (z k j) (z k (j + 1)) ≤ s₀ * (3 / 4 : ℝ) ^ k) →
          (∀ k, 1 ≤ k → ∀ j, j < 2 ^ k → Odd j →
            |dist (z k (j - 1)) (z k j) - dist (z k (j - 1)) (z k (j + 1)) / 2| <
              C₀ ^ 2 * dist (z k (j - 1)) (z k (j + 1)) ^ (α + 1)) →
          halfScalesAngleConst C₀ * s₀ ^ (α / 2 + 1) *
              (3 / 4 : ℝ) ^ ((1 : ℝ) + (0 : ℝ) * (α / 2)) +
            C₀ ^ 2 * s₀ ^ (α + 1) * (3 / 4 : ℝ) ^ ((0 : ℝ) * (α + 1)) <
            dist (dyadicSegmentPt (z 0 0) (z 0 1) 2 3) (dyadicSegmentPt (z 2 1) (z 2 2) 1 1) := by
  dsimp only
  set Ω : Set Plane := Metric.ball (0 : Plane) 1; set α : ℝ := 1 / 2; set C₀ : ℝ := 2
  set x₀ : Plane := circlePt 0 1 0; set s₀ : ℝ := 1 / 10 ^ 6
  obtain ⟨hΩ, hε⟩ := unitBall_carlesonEpsilon_decay (α := α) (by norm_num [α]) (by norm_num [α])
  have hx₀ : x₀ ∈ frontier Ω := by
    rw [frontier_ball_zero_one]; exact circlePt_mem_sphere 0 zero_le_one 0
  have hs₀_pos : 0 < s₀ := by positivity
  have hs₀_one : s₀ ≤ 1 := by norm_num [s₀]
  have hs₀_half : s₀ ^ (1 / 2 : ℝ) = 1 / 1000 := by
    rw [show s₀ = (1 / 1000 : ℝ) ^ (2 : ℝ) by norm_num [s₀],
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 1000)]; norm_num
  have hs₀_quarter : s₀ ^ (1 / 4 : ℝ) < 1 / 30 := by
    calc s₀ ^ (1 / 4 : ℝ) < ((1 / 30 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) :=
          Real.rpow_lt_rpow hs₀_pos.le (by norm_num [s₀]) (by norm_num)
      _ = 1 / 30 := by rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 30)]; norm_num
  have hs₀_pi : 2 * C₀ * s₀ ^ α < Real.pi / 3 := by
    dsimp [α, C₀]; rw [hs₀_half]; linarith [Real.pi_gt_three]
  have hs₀_sq : C₀ ^ 2 * s₀ ^ α < 1 / 4 := by dsimp [α, C₀]; rw [hs₀_half]; norm_num
  have hne : (Metric.sphere x₀ s₀ ∩ frontier Ω).Nonempty :=
    exists_sphere_inter_frontier_of_carlesonEpsilon_lt_pi hΩ hs₀_pos
      (hε x₀ hx₀ s₀ hs₀_pos hs₀_one) (by dsimp [α, C₀]; rw [hs₀_half]; linarith [Real.pi_gt_three])
  refine ⟨hΩ, hε, hx₀, hne, fun y hy ↦ ⟨exists_iterated_triangles_at hΩ (by norm_num [α])
    (by norm_num [C₀]) hε hx₀ hs₀_pos hs₀_one hs₀_one hs₀_pi hs₀_sq hy,
    fun z hz00 hz01 hz_even hz_dist hz_diff ↦ ?_⟩⟩
  have hz10 : z 1 0 = x₀ := by simpa [hz00] using hz_even 0 0 (by norm_num)
  have hz12 : z 1 2 = y := by simpa [hz01] using hz_even 0 1 (by norm_num)
  have hz20 : z 2 0 = x₀ := by simpa [hz10] using hz_even 1 0 (by norm_num)
  have hz22 : z 2 2 = z 1 1 := by simpa using hz_even 1 1 (by norm_num)
  have hdist_xy : dist x₀ y = s₀ := by rw [dist_comm]; exact mem_sphere.mp hy.1
  have hd1_lt : dist x₀ (z 1 1) < (504 / 1000 : ℝ) * s₀ := by
    have h1 := hz_diff 1 (le_refl 1) 1 (by norm_num) ⟨0, rfl⟩
    simp only [Nat.sub_self, Nat.reduceAdd, hz10, hz12, hdist_xy] at h1
    have hhi : dist x₀ (z 1 1) - s₀ / 2 < C₀ ^ 2 * s₀ ^ (α + 1) := (abs_lt.mp h1).2
    rw [Real.rpow_add hs₀_pos, Real.rpow_one] at hhi
    dsimp [α, C₀] at hhi; rw [hs₀_half] at hhi; linarith
  have hd1_pos : 0 < dist x₀ (z 1 1) := by
    have hlo := (hz_dist 1 0 (by norm_num)).1; rw [hz10] at hlo
    exact lt_of_lt_of_le (by positivity) hlo
  have hd2_lt : dist x₀ (z 2 1) < (26 / 100 : ℝ) * s₀ := by
    have h2 := hz_diff 2 (by norm_num) 1 (by norm_num) ⟨0, rfl⟩
    simp only [Nat.sub_self, Nat.reduceAdd, hz20, hz22] at h2
    have hhi : dist x₀ (z 2 1) - dist x₀ (z 1 1) / 2 < C₀ ^ 2 * dist x₀ (z 1 1) ^ (α + 1) :=
      (abs_lt.mp h2).2
    rw [Real.rpow_add hd1_pos, Real.rpow_one] at hhi
    have hrpow : dist x₀ (z 1 1) ^ α ≤ s₀ ^ α :=
      Real.rpow_le_rpow hd1_pos.le (hd1_lt.le.trans (by norm_num [s₀])) (by norm_num [α])
    dsimp [α, C₀] at hhi hrpow; rw [hs₀_half] at hrpow
    nlinarith only [hhi, hrpow, hd1_lt, hd1_pos, hs₀_pos]
  have hd22_lt : dist (z 2 2) x₀ < (504 / 1000 : ℝ) * s₀ := by rw [hz22, dist_comm]; exact hd1_lt
  have hmid_lt : dist (dyadicSegmentPt (z 2 1) (z 2 2) 1 1) x₀ < (382 / 1000 : ℝ) * s₀ := by
    have hle : dist (dyadicSegmentPt (z 2 1) (z 2 2) 1 1) x₀ ≤
        (1 / 2 : ℝ) * dist (z 2 1) x₀ + (1 / 2 : ℝ) * dist (z 2 2) x₀ := by
      rw [dist_eq_norm, show dyadicSegmentPt (z 2 1) (z 2 2) 1 1 - x₀ =
        (1 / 2 : ℝ) • (z 2 1 - x₀) + (1 / 2 : ℝ) • (z 2 2 - x₀) by
          rw [dyadicSegmentPt_midpoint]; module]
      exact (norm_add_le _ _).trans_eq (by simp [norm_smul, dist_eq_norm])
    rw [dist_comm (z 2 1) x₀] at hle; linarith only [hle, hd22_lt, hd2_lt]
  have hbase_eq : dist (dyadicSegmentPt (z 0 0) (z 0 1) 2 3) x₀ = (3 / 4 : ℝ) * s₀ := by
    rw [hz00, hz01, dist_dyadicSegmentPt_left, dist_comm y x₀, hdist_xy]; norm_num
  have hdist_gt : (368 / 1000 : ℝ) * s₀ <
      dist (dyadicSegmentPt (z 0 0) (z 0 1) 2 3) (dyadicSegmentPt (z 2 1) (z 2 2) 1 1) := by
    linarith only [dist_triangle (dyadicSegmentPt (z 0 0) (z 0 1) 2 3)
      (dyadicSegmentPt (z 2 1) (z 2 2) 1 1) x₀, hbase_eq, hmid_lt]
  have hrhs_lt :
      halfScalesAngleConst C₀ * s₀ ^ (α / 2 + 1) *
          (3 / 4 : ℝ) ^ ((1 : ℝ) + (0 : ℝ) * (α / 2)) +
        C₀ ^ 2 * s₀ ^ (α + 1) * (3 / 4 : ℝ) ^ ((0 : ℝ) * (α + 1)) < (304 / 1000 : ℝ) * s₀ := by
    rw [halfScalesAngleConst_def, Real.rpow_add hs₀_pos, Real.rpow_add hs₀_pos, Real.rpow_one,
      show (1 : ℝ) + (0 : ℝ) * (α / 2) = 1 by ring, show (0 : ℝ) * (α + 1) = 0 by ring,
      show α / 2 = 1 / 4 by dsimp [α]; norm_num, Real.rpow_one, Real.rpow_zero]
    dsimp [α, C₀]; rw [hs₀_half]; nlinarith only [hs₀_quarter, hs₀_pos]
  linarith only [hrhs_lt, hdist_gt, hs₀_pos]

/-! ### 2. Binary line-address and counting lemma -/

/-- The dyadic residue $[n]_m := n \bmod 2^m$. -/
def dyadicMod (n m : ℕ) : ℕ := n % 2 ^ m
/-- Unfolding identity for `dyadicMod`. -/
theorem dyadicMod_def (n m : ℕ) : dyadicMod n m = n % 2 ^ m := by rfl

/-- Branch selector $\lambda(m, i) \in \{0, 1\}$ indicating whether the dyadic point at step $i$
moves to the left ($0$) or right ($1$) leg of the isosceles triangle. -/
def dyadicLambda (n m i : ℕ) : ℕ :=
  if dyadicMod n (m - i) ≤ 2 ^ (m - (i + 1)) then 0 else 1
/-- Unfolding identity for `dyadicLambda`. -/
theorem dyadicLambda_def (n m i : ℕ) :
    dyadicLambda n m i = if dyadicMod n (m - i) ≤ 2 ^ (m - (i + 1)) then 0 else 1 := by rfl

/-- Binary line address $S(k, n, m) = \sum_{i=0}^{k-1} 2^{k-(i+1)} \lambda(n, m, i)$ selecting the
generation-$k$ triangle side closest to $x_m^n(L_0^0)$. -/
def lineAddress (k n m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, 2 ^ (k - (i + 1)) * dyadicLambda n m i
/-- Unfolding identity for `lineAddress`. -/
theorem lineAddress_def (k n m : ℕ) :
    lineAddress k n m = ∑ i ∈ Finset.range k, 2 ^ (k - (i + 1)) * dyadicLambda n m i := by rfl

/-- At $k = 0$ iterations, the line address is $0$. -/
@[simp] theorem lineAddress_zero (n m : ℕ) : lineAddress 0 n m = 0 := by simp [lineAddress_def]

/-- Step-by-step binary recurrence $S(k + 1, n, m) = 2 S(k, n, m) + \lambda(n, m, k)$ for
`lineAddress`. -/
theorem lineAddress_succ (k n m : ℕ) :
    lineAddress (k + 1) n m = 2 * lineAddress k n m + dyadicLambda n m k := by
  rw [lineAddress_def, lineAddress_def, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i < k := Finset.mem_range.mp hi
  rw [show k + 1 - (i + 1) = (k - (i + 1)) + 1 by omega, pow_succ', mul_assoc]

/-- The line address $S(k, n, m)$ is strictly bounded by $2^k$. -/
theorem lineAddress_lt_two_pow (k n m : ℕ) : lineAddress k n m < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [lineAddress_succ, pow_succ']
    have hlam : dyadicLambda n m k ≤ 1 := by rw [dyadicLambda_def]; split_ifs <;> omega
    omega

private lemma dyadicMod_step {n m k : ℕ} (hk : k + 1 ≤ m - 1) (hodd : Odd n) :
    (dyadicMod n (m - k) < 2 ^ (m - (k + 1)) ∧
      dyadicLambda n m k = 0 ∧ dyadicMod n (m - (k + 1)) = dyadicMod n (m - k)) ∨
    (2 ^ (m - (k + 1)) < dyadicMod n (m - k) ∧
      dyadicLambda n m k = 1 ∧
      dyadicMod n (m - (k + 1)) = dyadicMod n (m - k) - 2 ^ (m - (k + 1))) := by
  have hpow : 2 ^ (m - k) = 2 * 2 ^ (m - (k + 1)) := by
    rw [show m - k = (m - (k + 1)) + 1 by omega, pow_succ']
  have hdvd_two : 2 ∣ 2 ^ (m - (k + 1)) := dvd_pow_self 2 (by omega : m - (k + 1) ≠ 0)
  have hdvd_pow : 2 ^ (m - (k + 1)) ∣ 2 ^ (m - k) := by rw [hpow]; exact dvd_mul_left _ _
  have hmod_mod : dyadicMod n (m - (k + 1)) = dyadicMod n (m - k) % 2 ^ (m - (k + 1)) := by
    rw [dyadicMod_def, dyadicMod_def, Nat.mod_mod_of_dvd n hdvd_pow]
  have hr_lt : dyadicMod n (m - k) < 2 * 2 ^ (m - (k + 1)) := by
    rw [dyadicMod_def, ← hpow]; exact Nat.mod_lt n (by positivity)
  have hr_odd : dyadicMod n (m - k) % 2 = 1 := by
    rw [dyadicMod_def, Nat.mod_mod_of_dvd n (dvd_trans hdvd_two hdvd_pow)]
    exact Nat.odd_iff.mp hodd
  have hr_ne : dyadicMod n (m - k) ≠ 2 ^ (m - (k + 1)) := fun heq ↦ by
    have heven : 2 ^ (m - (k + 1)) % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd_two
    omega
  rcases lt_or_gt_of_ne hr_ne with hlt | hgt
  · exact Or.inl ⟨hlt, by rw [dyadicLambda_def]; simp [hlt.le],
      by rw [hmod_mod, Nat.mod_eq_of_lt hlt]⟩
  · exact Or.inr ⟨hgt, by rw [dyadicLambda_def]; simp [not_le.mpr hgt],
      by rw [hmod_mod, Nat.mod_eq_sub_mod hgt.le, Nat.mod_eq_of_lt (by omega)]⟩

/-- Binary decomposition identity $S(k, n, m) \cdot 2^{m - k} + [n]_{m - k} = n$ for odd
$n < 2^m$ and $k \le m - 1$. -/
theorem lineAddress_mul_add_dyadicMod {m n k : ℕ} (hk : k ≤ m - 1) (hn : n < 2 ^ m)
    (hodd : Odd n) : lineAddress k n m * 2 ^ (m - k) + dyadicMod n (m - k) = n := by
  induction k with
  | zero =>
    rw [lineAddress_zero, zero_mul, zero_add, Nat.sub_zero, dyadicMod_def, Nat.mod_eq_of_lt hn]
  | succ k ih =>
    have hpow : 2 ^ (m - k) = 2 * 2 ^ (m - (k + 1)) := by
      rw [show m - k = (m - (k + 1)) + 1 by omega, pow_succ']
    have hprev := ih (by omega); rw [lineAddress_succ]
    have hmul : 2 * lineAddress k n m * 2 ^ (m - (k + 1)) = lineAddress k n m * 2 ^ (m - k) := by
      rw [hpow]; ring
    rcases dyadicMod_step hk hodd with ⟨_, hlam, hmod⟩ | ⟨hgt, hlam, hmod⟩
    · rw [hlam, add_zero, hmod, hmul]; exact hprev
    · rw [hlam, hmod, add_mul, one_mul, hmul]
      have hgt' : 2 ^ (m - (k + 1)) ≤ dyadicMod n (m - k) := hgt.le
      omega

/-- Terminal line address identity $S(m - 1, n, m) = (n - 1) / 2$ for odd $n < 2^m$. -/
theorem lineAddress_pred_eq_half {m n : ℕ} (hn : n < 2 ^ m) (hodd : Odd n) :
    lineAddress (m - 1) n m = (n - 1) / 2 := by
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp only [pow_zero, Nat.lt_one_iff] at hn; subst hn; exact absurd hodd (by decide)
    · exact hpos
  have hdec := lineAddress_mul_add_dyadicMod (m := m) (n := n) (k := m - 1) le_rfl hn hodd
  have hmod : dyadicMod n 1 = 1 := by rw [dyadicMod_def, pow_one]; exact Nat.odd_iff.mp hodd
  rw [show m - (m - 1) = 1 by omega, pow_one, hmod] at hdec; omega

/-! ### 3. Iterated Triangle Lemma (Step 3) -/

/-- Cumulative geometric-series constant $C_2 = 4 C_1 + 4 C_0^2$ bounding multi-generation dyadic
point drift. -/
def iteratedTriangleConst (C₀ : ℝ) : ℝ := 4 * halfScalesAngleConst C₀ + 4 * C₀ ^ 2
/-- Unfolding identity for `iteratedTriangleConst`. -/
theorem iteratedTriangleConst_def (C₀ : ℝ) :
    iteratedTriangleConst C₀ = 4 * halfScalesAngleConst C₀ + 4 * C₀ ^ 2 := by rfl
/-- `iteratedTriangleConst C₀` is positive whenever $C_0 > 0$. -/
theorem iteratedTriangleConst_pos (hC₀ : 0 < C₀) : 0 < iteratedTriangleConst C₀ := by
  rw [iteratedTriangleConst_def]; have := halfScalesAngleConst_pos hC₀; positivity

private lemma geom_sum_three_fourths_le (k : ℕ) : ∑ i ∈ Finset.range k, (3 / 4 : ℝ) ^ i ≤ 4 := by
  have heq : ∑ i ∈ Finset.range k, (3 / 4 : ℝ) ^ i = 4 - 4 * (3 / 4 : ℝ) ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [heq]; linarith [show (0 : ℝ) ≤ (3 / 4 : ℝ) ^ k by positivity]

/-- Across $k \le m - 1$ generations of an iterated isosceles triangle family $z$ ($0 < s_0 \le 1$),
every odd dyadic point $x_m^n(L_0^0)$ ($n < 2^m$) stays within
`iteratedTriangleConst C₀ * s₀ ^ (α / 2 + 1)` of the corresponding dyadic point
$x_{m-k}^{[n]_{m-k}}(L_k^{S(k,n,m)})$, and in particular within that bound of the midpoint of
$L_{m-1}^{S(m-1,n,m)}$. -/
theorem iterated_triangle_lemma {z : ℕ → ℕ → Plane} (hα₀ : 0 < α) (hC₀ : 0 < C₀) (hs₀ : 0 < s₀)
    (hs₀_one : s₀ ≤ 1) (hz00 : z 0 0 = x₀) (hz01 : z 0 1 = y)
    (hz_even : ∀ k j, j ≤ 2 ^ k → z (k + 1) (2 * j) = z k j)
    (hz_dist : ∀ k j, j < 2 ^ k →
      s₀ / (2 : ℝ) ^ k ≤ dist (z k j) (z k (j + 1)) ∧
      dist (z k j) (z k (j + 1)) ≤ s₀ * (3 / 4 : ℝ) ^ k)
    (hz_tri : ∀ k, 1 ≤ k → ∀ j, j < 2 ^ k → Odd j →
      dist (z k (j - 1)) (z k j) = dist (z k (j + 1)) (z k j) ∧
      |dist (z k (j - 1)) (z k j) - dist (z k (j - 1)) (z k (j + 1)) / 2| <
        C₀ ^ 2 * dist (z k (j - 1)) (z k (j + 1)) ^ (α + 1) ∧
      |dist (z k (j + 1)) (z k j) - dist (z k (j - 1)) (z k (j + 1)) / 2| <
        C₀ ^ 2 * dist (z k (j - 1)) (z k (j + 1)) ^ (α + 1) ∧
      lineAngle (lineThrough (z k (j - 1)) (z k j))
        (lineThrough (z (k - 1) ((j - 1) / 2)) (z (k - 1) ((j + 1) / 2))) =
        lineAngle (lineThrough (z k j) (z k (j + 1)))
          (lineThrough (z (k - 1) ((j - 1) / 2)) (z (k - 1) ((j + 1) / 2))) ∧
      lineAngle (lineThrough (z k (j - 1)) (z k j))
        (lineThrough (z (k - 1) ((j - 1) / 2)) (z (k - 1) ((j + 1) / 2))) <
        halfScalesAngleConst C₀ * dist (z k (j - 1)) (z k (j + 1)) ^ (α / 2) ∧
      lineAngle (lineThrough (z k j) (z k (j + 1)))
        (lineThrough (z (k - 1) ((j - 1) / 2)) (z (k - 1) ((j + 1) / 2))) <
        halfScalesAngleConst C₀ * dist (z k (j - 1)) (z k (j + 1)) ^ (α / 2) ∧
      ∀ m, 1 ≤ m →
        dist (z k j) (dyadicSegmentPt (z (k - 1) ((j - 1) / 2))
          (z (k - 1) ((j + 1) / 2)) m (2 ^ (m - 1))) <
          C₀ * dist (z k (j - 1)) (z k (j + 1)) ^ (α / 2 + 1))
    {m n : ℕ} (hn : n < 2 ^ m) (hodd : Odd n) :
    (∀ k ≤ m - 1,
      dist (dyadicSegmentPt x₀ y m n)
        (dyadicSegmentPt (z k (lineAddress k n m)) (z k (lineAddress k n m + 1))
          (m - k) (dyadicMod n (m - k))) ≤
        iteratedTriangleConst C₀ * s₀ ^ (α / 2 + 1)) ∧
    dist (dyadicSegmentPt x₀ y m n)
      (dyadicSegmentPt (z (m - 1) (lineAddress (m - 1) n m))
        (z (m - 1) (lineAddress (m - 1) n m + 1)) 1 1) ≤
      iteratedTriangleConst C₀ * s₀ ^ (α / 2 + 1) := by
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp only [pow_zero, Nat.lt_one_iff] at hn; subst hn; exact absurd hodd (by decide)
    · exact hpos
  have hsum_bound : ∀ k ≤ m - 1,
      dist (dyadicSegmentPt x₀ y m n)
        (dyadicSegmentPt (z k (lineAddress k n m)) (z k (lineAddress k n m + 1))
          (m - k) (dyadicMod n (m - k))) ≤
        halfScalesAngleConst C₀ * s₀ ^ (α / 2 + 1) *
          (∑ i ∈ Finset.range k, (3 / 4 : ℝ) ^ (((i + 1 : ℕ) : ℝ) + (i : ℝ) * (α / 2))) +
        C₀ ^ 2 * s₀ ^ (α + 1) *
          (∑ i ∈ Finset.range k, (3 / 4 : ℝ) ^ ((i : ℝ) * (α + 1))) := by
    intro k
    induction k with
    | zero => intro _; simp [hz00, hz01, dyadicMod_def, Nat.mod_eq_of_lt hn]
    | succ k ih =>
      intro hk
      have hprev := ih (by omega); set a : ℕ := lineAddress k n m
      have hj : 2 * a + 1 < 2 ^ (k + 1) := by
        have := lineAddress_lt_two_pow k n m; rw [pow_succ']; omega
      have htri := triangle_lemma hα₀ hC₀ hs₀ hz_even hz_dist hz_tri (k := k + 1)
        (j := 2 * a + 1) (m := m - k) (n := dyadicMod n (m - k)) (by omega) hj ⟨a, rfl⟩ (by omega)
        (by rw [dyadicMod_def]; exact Nat.mod_lt n (by positivity))
      have hstep :
          dist (dyadicSegmentPt (z k a) (z k (a + 1)) (m - k) (dyadicMod n (m - k)))
            (dyadicSegmentPt (z (k + 1) (lineAddress (k + 1) n m))
              (z (k + 1) (lineAddress (k + 1) n m + 1)) (m - (k + 1))
              (dyadicMod n (m - (k + 1)))) <
            halfScalesAngleConst C₀ * s₀ ^ (α / 2 + 1) *
              (3 / 4 : ℝ) ^ (((k + 1 : ℕ) : ℝ) + (k : ℝ) * (α / 2)) +
            C₀ ^ 2 * s₀ ^ (α + 1) * (3 / 4 : ℝ) ^ ((k : ℝ) * (α + 1)) := by
        have hidx1 : (2 * a + 1 - 1) / 2 = a := by omega
        have hidx2 : (2 * a + 1 + 1) / 2 = a + 1 := by omega
        have hidx3 : 2 * a + 1 - 1 = 2 * a := by omega
        have hsub : m - k - 1 = m - (k + 1) := by omega
        have hcast : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
        rcases dyadicMod_step hk hodd with ⟨hlt, hlam, hmod⟩ | ⟨hgt, hlam, hmod⟩
        · have hstep' := htri.2.1 (by rwa [hsub])
          rw [hidx1, hidx2, hidx3, Nat.add_sub_cancel, hsub, hcast] at hstep'
          simpa [lineAddress_succ, hlam, hmod] using hstep'
        · have hstep' := htri.2.2 (by rwa [hsub])
          rw [hidx1, hidx2, Nat.add_sub_cancel, hsub, hcast] at hstep'
          simpa [lineAddress_succ, hlam, hmod] using hstep'
      have hdist := dist_triangle (dyadicSegmentPt x₀ y m n)
        (dyadicSegmentPt (z k a) (z k (a + 1)) (m - k) (dyadicMod n (m - k)))
        (dyadicSegmentPt (z (k + 1) (lineAddress (k + 1) n m))
          (z (k + 1) (lineAddress (k + 1) n m + 1)) (m - (k + 1)) (dyadicMod n (m - (k + 1))))
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add]
      linarith only [hdist, hprev, hstep]
  have hmain : ∀ k ≤ m - 1,
      dist (dyadicSegmentPt x₀ y m n)
        (dyadicSegmentPt (z k (lineAddress k n m)) (z k (lineAddress k n m + 1))
          (m - k) (dyadicMod n (m - k))) ≤
        iteratedTriangleConst C₀ * s₀ ^ (α / 2 + 1) := fun k hk ↦ by
    have h1 : ∑ i ∈ Finset.range k, (3 / 4 : ℝ) ^ (((i + 1 : ℕ) : ℝ) + (i : ℝ) * (α / 2)) ≤ 4 :=
      (Finset.sum_le_sum fun i _ ↦ by
        rw [← Real.rpow_natCast (3 / 4 : ℝ) i]
        exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
          (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) i])).trans
        (geom_sum_three_fourths_le k)
    have h2 : ∑ i ∈ Finset.range k, (3 / 4 : ℝ) ^ ((i : ℝ) * (α + 1)) ≤ 4 :=
      (Finset.sum_le_sum fun i _ ↦ by
        rw [← Real.rpow_natCast (3 / 4 : ℝ) i]
        exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
          (by nlinarith [Nat.cast_nonneg (α := ℝ) i])).trans
        (geom_sum_three_fourths_le k)
    have hs_pow : s₀ ^ (α + 1) ≤ s₀ ^ (α / 2 + 1) :=
      Real.rpow_le_rpow_of_exponent_ge hs₀ hs₀_one (by linarith)
    have hC₁ : 0 < halfScalesAngleConst C₀ := halfScalesAngleConst_pos hC₀
    have hle1 : halfScalesAngleConst C₀ * s₀ ^ (α / 2 + 1) *
        (∑ i ∈ Finset.range k, (3 / 4 : ℝ) ^ (((i + 1 : ℕ) : ℝ) + (i : ℝ) * (α / 2))) ≤
        4 * halfScalesAngleConst C₀ * s₀ ^ (α / 2 + 1) := by
      have h := mul_le_mul_of_nonneg_left h1
        (by positivity : 0 ≤ halfScalesAngleConst C₀ * s₀ ^ (α / 2 + 1))
      linarith
    have hle2 : C₀ ^ 2 * s₀ ^ (α + 1) *
        (∑ i ∈ Finset.range k, (3 / 4 : ℝ) ^ ((i : ℝ) * (α + 1))) ≤
        4 * C₀ ^ 2 * s₀ ^ (α / 2 + 1) :=
      (mul_le_mul_of_nonneg_left h2 (by positivity)).trans <|
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_pow (sq_nonneg C₀))
          (by norm_num)).trans_eq (by ring)
    exact (hsum_bound k hk).trans <|
      (add_le_add hle1 hle2).trans_eq (by rw [iteratedTriangleConst_def]; ring)
  refine ⟨hmain, ?_⟩
  have hlast := hmain (m - 1) le_rfl
  rwa [show m - (m - 1) = 1 by omega,
    show dyadicMod n 1 = 1 by rw [dyadicMod_def, pow_one]; exact Nat.odd_iff.mp hodd] at hlast

/-! ### 4. Dyadic Scales Theorem -/

/-- At a single scale $0 < s_0 \le \min(r_0, 1)$ with $2 C_0 s_0^\alpha < \pi / 3$ and
$C_0^2 s_0^\alpha < 1 / 4$, every dyadic point `dyadicSegmentPt x₀ y m n` ($n \le 2^m$) along a
boundary chord $[x_0, y]$ lies within `(iteratedTriangleConst C₀ + C₀) * s₀ ^ (α / 2 + 1)` of a
boundary point $z_{m,n} \in \partial\Omega$. -/
theorem dyadic_scales_at (hΩ : IsPlanarJordanDomain Ω) (hα₀ : 0 < α) (hC₀ : 0 < C₀)
    (hε : ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ r₀ → carlesonEpsilon Ω x r ≤ C₀ * r ^ α)
    (hx₀ : x₀ ∈ frontier Ω) (hs₀ : 0 < s₀) (hs₀_r₀ : s₀ ≤ r₀) (hs₀_one : s₀ ≤ 1)
    (hs₀_pi : 2 * C₀ * s₀ ^ α < Real.pi / 3) (hs₀_sq : C₀ ^ 2 * s₀ ^ α < 1 / 4)
    (hy : y ∈ Metric.sphere x₀ s₀ ∩ frontier Ω) {m n : ℕ} (hn : n ≤ 2 ^ m) :
    ∃ z_mn ∈ frontier Ω,
      dist (dyadicSegmentPt x₀ y m n) z_mn ≤
        (iteratedTriangleConst C₀ + C₀) * s₀ ^ (α / 2 + 1) := by
  obtain ⟨z, hz00, hz01, hz_F, hz_even, hz_dist, hz_tri⟩ :=
    exists_iterated_triangles_at hΩ hα₀ hC₀ hε hx₀ hs₀ hs₀_r₀ hs₀_one hs₀_pi hs₀_sq hy
  have hconst_nn : 0 ≤ (iteratedTriangleConst C₀ + C₀) * s₀ ^ (α / 2 + 1) := by
    have := iteratedTriangleConst_pos hC₀; positivity
  induction m generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact ⟨x₀, hx₀, by simpa using hconst_nn⟩
    · exact ⟨y, hy.2, by
        rw [show dyadicSegmentPt x₀ y 0 1 = y from dyadicSegmentPt_two_pow x₀ y 0, dist_self]
        exact hconst_nn⟩
  | succ m ih =>
    rcases eq_or_lt_of_le hn with rfl | hn_lt
    · exact ⟨y, hy.2, by simpa using hconst_nn⟩
    · rcases Nat.even_or_odd n with ⟨n', rfl⟩ | hodd
      · rw [show n' + n' = 2 * n' by omega, dyadicSegmentPt_mul_two]
        exact ih (by rw [pow_succ'] at hn_lt; omega)
      · have hiter := (iterated_triangle_lemma hα₀ hC₀ hs₀ hs₀_one hz00 hz01 hz_even hz_dist
          hz_tri hn_lt hodd).2
        have haddr := lineAddress_pred_eq_half hn_lt hodd
        rw [Nat.add_sub_cancel] at hiter haddr; rw [haddr] at hiter
        obtain ⟨i, rfl⟩ := hodd
        have hi : i < 2 ^ m := by rw [pow_succ'] at hn_lt; omega
        have hmid := (hz_tri (m + 1) (by omega) (2 * i + 1) hn_lt ⟨i, rfl⟩).2.2.2.2.2.2 1 le_rfl
        have h1 : (2 * i + 1 - 1) / 2 = i := by omega
        have h2 : (2 * i + 1 + 1) / 2 = i + 1 := by omega
        have h3 : 2 * i + 1 - 1 = 2 * i := by omega
        have h4 : 2 * i + 1 + 1 = 2 * (i + 1) := by omega
        rw [h1] at hiter; rw [h1, h2] at hmid
        simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, h3, h4, hz_even m i hi.le,
          hz_even m (i + 1) (Nat.succ_le_of_lt hi)] at hmid
        have hseg_le : dist (z m i) (z m (i + 1)) ≤ s₀ := by
          have hpow : (3 / 4 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith only [(hz_dist m i hi).2, hpow, hs₀]
        have hmid_le : dist (dyadicSegmentPt (z m i) (z m (i + 1)) 1 1) (z (m + 1) (2 * i + 1)) ≤
            C₀ * s₀ ^ (α / 2 + 1) := by
          rw [dist_comm]
          exact hmid.le.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow dist_nonneg hseg_le (by linarith)) hC₀.le)
        refine ⟨z (m + 1) (2 * i + 1), hz_F (m + 1) (2 * i + 1) hn_lt.le, ?_⟩
        linarith only [dist_triangle (dyadicSegmentPt x₀ y (m + 1) (2 * i + 1))
          (dyadicSegmentPt (z m i) (z m (i + 1)) 1 1) (z (m + 1) (2 * i + 1)), hiter, hmid_le]

private lemma rpow_le_of_le_rpow_inv {t b e : ℝ} (ht : 0 < t) (hb : 0 < b) (he : 0 < e)
    (hle : t ≤ b ^ (1 / e)) : t ^ e ≤ b :=
  calc t ^ e ≤ (b ^ (1 / e)) ^ e := Real.rpow_le_rpow ht.le hle he.le
    _ = b := by rw [← Real.rpow_mul hb.le, one_div_mul_cancel he.ne', Real.rpow_one]

/-- Under Hölder decay $\varepsilon(x, r) \le C_0 r^\alpha$ ($\alpha > 0$) on a planar Jordan
domain, there exist $C > 0$ and $\rho_0 \in (0, r_0]$ such that for every $x_0 \in \partial\Omega$,
$0 < s_0 \le \rho_0$, $y \in \partial B(x_0, s_0) \cap \partial\Omega$, and dyadic index
$n \le 2^m$, there is a boundary point $z_{m,n} \in \partial\Omega$ within $C s_0^{\alpha / 2 + 1}$
of `dyadicSegmentPt x₀ y m n`. -/
theorem dyadic_scales (hΩ : IsPlanarJordanDomain Ω) (hα₀ : 0 < α) (hC₀ : 0 < C₀) (hr₀ : 0 < r₀)
    (hε : ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ r₀ → carlesonEpsilon Ω x r ≤ C₀ * r ^ α) :
    ∃ C > 0, ∃ ρ₀ > 0, ρ₀ ≤ r₀ ∧
      ∀ x₀ ∈ frontier Ω, ∀ s₀, 0 < s₀ → s₀ ≤ ρ₀ →
      ∀ y ∈ Metric.sphere x₀ s₀ ∩ frontier Ω,
      ∀ m n, n ≤ 2 ^ m →
        ∃ z_mn ∈ frontier Ω, dist (dyadicSegmentPt x₀ y m n) z_mn ≤ C * s₀ ^ (α / 2 + 1) := by
  let C : ℝ := iteratedTriangleConst C₀ + C₀
  let ρ₀ : ℝ := min r₀ (min 1
    (min ((Real.pi / (12 * C₀)) ^ (1 / α)) ((1 / (8 * C₀ ^ 2)) ^ (1 / α))))
  refine ⟨C, by dsimp [C]; linarith [iteratedTriangleConst_pos hC₀], ρ₀,
    lt_min hr₀ (lt_min zero_lt_one (lt_min (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_pos_of_pos (by positivity) _))),
    min_le_left _ _, fun x₀ hx₀ s₀ hs₀ hs₀_le y hy m n hn ↦ ?_⟩
  have hs₀_pi : 2 * C₀ * s₀ ^ α < Real.pi / 3 := by
    have hmul : 2 * C₀ * s₀ ^ α ≤ Real.pi / 6 :=
      (mul_le_mul_of_nonneg_left (rpow_le_of_le_rpow_inv hs₀ (by positivity) hα₀
        (hs₀_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
        (by positivity)).trans_eq (by field_simp; ring)
    linarith [Real.pi_pos]
  have hs₀_sq : C₀ ^ 2 * s₀ ^ α < 1 / 4 := by
    have hmul : C₀ ^ 2 * s₀ ^ α ≤ 1 / 8 :=
      (mul_le_mul_of_nonneg_left (rpow_le_of_le_rpow_inv hs₀ (by positivity) hα₀
        (hs₀_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
        (by positivity)).trans_eq (by field_simp)
    linarith
  exact dyadic_scales_at hΩ hα₀ hC₀ hε hx₀ hs₀ (hs₀_le.trans (min_le_left _ _))
    (hs₀_le.trans ((min_le_right _ _).trans (min_le_left _ _))) hs₀_pi hs₀_sq hy hn

/-! ### 5. Main Lemma 1 -/

private lemma exists_frontier_dist_lt_ray (hΩ : IsPlanarJordanDomain Ω) (hα₀ : 0 < α)
    (hC₀ : 0 < C₀)
    (hε : ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ r₀ → carlesonEpsilon Ω x r ≤ C₀ * r ^ α)
    (hx₀ : x₀ ∈ frontier Ω) {r t : ℝ} (hr : 0 < r) (hr_r₀ : r ≤ r₀) (hr_one : r ≤ 1)
    (hr_pi : 2 * C₀ * r ^ α < Real.pi / 3) (hr_sq : C₀ ^ 2 * r ^ α < 1 / 4)
    {q : Plane} (hq : q ∈ Metric.sphere x₀ r ∩ frontier Ω) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ∃ z ∈ frontier Ω,
      dist (x₀ + t • (q - x₀)) z < (iteratedTriangleConst C₀ + C₀ + 1) * r ^ (α / 2 + 1) := by
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (Real.rpow_pos_of_pos hr (α / 2))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hm₀' : (1 : ℝ) / (2 : ℝ) ^ m₀ < r ^ (α / 2) := by simpa [one_div_pow] using hm₀
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m₀ := by positivity
  set n : ℕ := ⌊t * (2 : ℝ) ^ m₀⌋₊
  have hn_le : n ≤ 2 ^ m₀ := Nat.lt_succ_iff.mp <| (Nat.floor_lt (by positivity)).mpr <| by
    rw [Nat.cast_succ, Nat.cast_pow, Nat.cast_ofNat]; nlinarith only [ht₁, hpow_pos]
  have hdiff_nn : 0 ≤ t - (n : ℝ) / (2 : ℝ) ^ m₀ := by
    rw [sub_nonneg, div_le_iff₀ hpow_pos]; exact Nat.floor_le (by positivity)
  have hdiff_lt : t - (n : ℝ) / (2 : ℝ) ^ m₀ < 1 / (2 : ℝ) ^ m₀ := by
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hpow_pos]
    linarith [Nat.lt_floor_add_one (t * (2 : ℝ) ^ m₀)]
  have hdist_dyad : dist (x₀ + t • (q - x₀)) (dyadicSegmentPt x₀ q m₀ n) < r ^ (α / 2 + 1) := by
    rw [dyadicSegmentPt_def, dist_eq_norm,
      show x₀ + t • (q - x₀) - (x₀ + ((n : ℝ) / (2 : ℝ) ^ m₀) • (q - x₀)) =
        (t - (n : ℝ) / (2 : ℝ) ^ m₀) • (q - x₀) by module,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hdiff_nn, ← dist_eq_norm, mem_sphere.mp hq.1,
      Real.rpow_add hr, Real.rpow_one]
    exact mul_lt_mul_of_pos_right (hdiff_lt.trans hm₀') hr
  obtain ⟨z, hzF, hz_dist⟩ :=
    dyadic_scales_at hΩ hα₀ hC₀ hε hx₀ hr hr_r₀ hr_one hr_pi hr_sq hq hn_le
  have htri := dist_triangle (x₀ + t • (q - x₀)) (dyadicSegmentPt x₀ q m₀ n) z
  exact ⟨z, hzF, by linarith only [htri, hdist_dyad, hz_dist]⟩

private lemma exists_frontier_dist_lt_line (hΩ : IsPlanarJordanDomain Ω) (hα₀ : 0 < α)
    (hC₀ : 0 < C₀)
    (hε : ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ r₀ → carlesonEpsilon Ω x r ≤ C₀ * r ^ α)
    (hx₀ : x₀ ∈ frontier Ω) {r : ℝ} (hr : 0 < r) (hr_r₀ : r ≤ r₀) (hr_one : r ≤ 1)
    (hr_pi : 2 * C₀ * r ^ α < Real.pi / 3) (hr_sq : C₀ ^ 2 * r ^ α < 1 / 4)
    (hy : y ∈ Metric.sphere x₀ r ∩ frontier Ω)
    {p : Plane} (hp : p ∈ (lineThrough x₀ y : Set Plane) ∩ Metric.ball x₀ r) :
    ∃ z ∈ frontier Ω,
      dist p z < (iteratedTriangleConst C₀ + 2 * C₀ + 1) * r ^ (α / 2 + 1) := by
  obtain ⟨c, rfl⟩ := mem_lineThrough_iff.mp hp.1
  have habs_lt : |c| < 1 := by
    have hlt := mem_ball.mp hp.2
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, ← dist_eq_norm,
      mem_sphere.mp hy.1] at hlt
    nlinarith only [hlt, hr]
  rcases le_or_gt 0 c with hc0 | hc0
  · obtain ⟨z, hzF, hlt⟩ := exists_frontier_dist_lt_ray hΩ hα₀ hC₀ hε hx₀ hr hr_r₀ hr_one hr_pi
      hr_sq hy hc0 (abs_of_nonneg hc0 ▸ habs_lt.le)
    exact ⟨z, hzF, by linarith [show 0 < C₀ * r ^ (α / 2 + 1) by positivity]⟩
  · set t : ℝ := -c
    have ht₀ : 0 ≤ t := by dsimp [t]; linarith
    have ht₁ : t ≤ 1 := by have := (abs_lt.mp habs_lt).1; dsimp [t]; linarith
    obtain ⟨y', hy', harc⟩ :=
      exists_opposite_boundary_point hΩ hε hx₀ hr hr_r₀ (by linarith [Real.pi_pos]) hy
    set y_opp : Plane := (2 : ℝ) • x₀ - y
    have hy_ne : y ≠ x₀ := fun h ↦ by
      have := mem_sphere.mp hy.1; rw [h, dist_self] at this; linarith
    have hy'_ne : y' ≠ x₀ := fun h ↦ by
      have := mem_sphere.mp hy'.1; rw [h, dist_self] at this; linarith
    have hy_opp_dist : dist y_opp x₀ = r := by
      rw [dist_eq_norm, show y_opp - x₀ = -(y - x₀) by dsimp [y_opp]; module, norm_neg,
        ← dist_eq_norm, mem_sphere.mp hy.1]
    have hy_opp_ne : y_opp ≠ x₀ := fun h ↦ by rw [h, dist_self] at hy_opp_dist; linarith
    have hch := dist_le_dist_mul_angle (hy_opp_dist.trans (mem_sphere.mp hy'.1).symm)
    rw [hy_opp_dist] at hch
    have hdist_opp : dist y_opp y' ≤ C₀ * r ^ (α / 2 + 1) := by
      have hle1 : dist y_opp y' ≤ C₀ * r ^ (α + 1) := by
        linarith only [hch, toReal_hausdorffMeasure_shortestCircleArc hr.le hy_opp_ne hy'_ne,
          toReal_hausdorffMeasure_shortestCircleArc_antipodal hr.le hy_ne hy'_ne, harc.1]
      exact hle1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hr hr_one (by linarith)) hC₀.le)
    have hdist_pp' : dist (x₀ + c • (y - x₀)) (x₀ + t • (y' - x₀)) ≤ C₀ * r ^ (α / 2 + 1) := by
      have hsub : x₀ + t • (y_opp - x₀) - (x₀ + t • (y' - x₀)) = t • (y_opp - y') := by module
      rw [show x₀ + c • (y - x₀) = x₀ + t • (y_opp - x₀) by dsimp [t, y_opp]; module,
        dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₀, ← dist_eq_norm]
      exact ((mul_le_mul_of_nonneg_right ht₁ dist_nonneg).trans_eq (one_mul _)).trans hdist_opp
    obtain ⟨z, hzF, hlt⟩ := exists_frontier_dist_lt_ray hΩ hα₀ hC₀ hε hx₀ hr hr_r₀ hr_one hr_pi
      hr_sq hy' ht₀ ht₁
    have htri := dist_triangle (x₀ + c • (y - x₀)) (x₀ + t • (y' - x₀)) z
    exact ⟨z, hzF, by linarith only [htri, hdist_pp', hlt]⟩

/-- Pointwise approximation along every good approximating line `lineThrough x₀ y`: every point
`p ∈ lineThrough x₀ y ∩ Metric.ball x₀ r` lies within $C r^{\alpha / 2 + 1}$ of a boundary point
inside `Metric.ball x₀ r`. -/
theorem exists_frontier_ball_dist_lt_of_goodApproxLine (hΩ : IsPlanarJordanDomain Ω)
    (hα₀ : 0 < α) (hC₀ : 0 < C₀) (hr₀ : 0 < r₀)
    (hε : ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ r₀ → carlesonEpsilon Ω x r ≤ C₀ * r ^ α) :
    ∃ C > 0, ∃ ρ₀ > 0, ρ₀ ≤ r₀ ∧
      ∀ x₀ ∈ frontier Ω, ∀ r, 0 < r → r ≤ ρ₀ →
      ∀ y ∈ Metric.sphere x₀ r ∩ frontier Ω,
      ∀ p ∈ (lineThrough x₀ y : Set Plane) ∩ Metric.ball x₀ r,
        ∃ z ∈ frontier Ω ∩ Metric.ball x₀ r, dist p z < C * r ^ (α / 2 + 1) := by
  let D : ℝ := iteratedTriangleConst C₀ + 2 * C₀ + 1
  have hD_pos : 0 < D := by dsimp [D]; linarith [iteratedTriangleConst_pos hC₀]
  let ρ₀ : ℝ := min r₀ (min 1 (min ((Real.pi / (12 * C₀)) ^ (1 / α))
    (min ((1 / (8 * C₀ ^ 2)) ^ (1 / α)) ((1 / (4 * D)) ^ (1 / (α / 2))))))
  refine ⟨2 * D, by positivity, ρ₀, lt_min hr₀ (lt_min zero_lt_one (lt_min
    (Real.rpow_pos_of_pos (by positivity) _) (lt_min
      (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)))),
    min_le_left _ _, fun x₀ hx₀ r hr hr_le y hy p hp ↦ ?_⟩
  have hr_r₀ : r ≤ r₀ := hr_le.trans (min_le_left _ _)
  have hr_one : r ≤ 1 := hr_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_pi : 2 * C₀ * r ^ α < Real.pi / 3 := by
    have hmul : 2 * C₀ * r ^ α ≤ Real.pi / 6 :=
      (mul_le_mul_of_nonneg_left (rpow_le_of_le_rpow_inv hr (by positivity) hα₀
        (hr_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
        (by positivity)).trans_eq (by field_simp; ring)
    linarith [Real.pi_pos]
  have hr_sq : C₀ ^ 2 * r ^ α < 1 / 4 := by
    have hmul : C₀ ^ 2 * r ^ α ≤ 1 / 8 :=
      (mul_le_mul_of_nonneg_left (rpow_le_of_le_rpow_inv hr (by positivity) hα₀ (hr_le.trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_left _ _)))))) (by positivity)).trans_eq (by field_simp)
    linarith
  have hr_strip : D * r ^ (α / 2) < 1 / 2 := by
    have hmul : D * r ^ (α / 2) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left (rpow_le_of_le_rpow_inv hr (by positivity) (half_pos hα₀)
        (hr_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_right _ _)))))) hD_pos.le).trans_eq (by field_simp)
    linarith
  set δ : ℝ := D * r ^ (α / 2 + 1)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_r : δ < r := by
    have hpow : r ^ (α / 2 + 1) = r ^ (α / 2) * r := by rw [Real.rpow_add hr, Real.rpow_one]
    dsimp [δ]; rw [hpow]; nlinarith only [hr_strip, hr]
  have h2δ : 2 * D * r ^ (α / 2 + 1) = 2 * δ := by dsimp [δ]; ring
  rcases le_or_gt (dist p x₀) (r - δ) with hle | hgt
  · obtain ⟨z, hzF, hlt⟩ :=
      exists_frontier_dist_lt_line hΩ hα₀ hC₀ hε hx₀ hr hr_r₀ hr_one hr_pi hr_sq hy hp
    have hzB : z ∈ Metric.ball x₀ r := by
      rw [mem_ball]; have htri := dist_triangle z p x₀; rw [dist_comm z p] at htri
      linarith only [htri, hlt, hle]
    exact ⟨z, ⟨hzF, hzB⟩, by linarith only [hlt, hδ_pos, h2δ]⟩
  · have hpx_pos : 0 < dist p x₀ := by linarith
    let p_hat : Plane := x₀ + ((r - δ) / dist p x₀) • (p - x₀)
    have hphat_line : p_hat ∈ (lineThrough x₀ y : Set Plane) := by
      obtain ⟨c, hc⟩ := mem_lineThrough_iff.mp hp.1
      exact mem_lineThrough_iff.mpr ⟨((r - δ) / dist p x₀) * c, by
        dsimp [p_hat]; rw [hc, add_sub_cancel_left, smul_smul]⟩
    have hphat_dist : dist p_hat x₀ = r - δ := by
      dsimp [p_hat]; rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < (r - δ) / dist p x₀), ← dist_eq_norm,
        div_mul_cancel₀ _ hpx_pos.ne']
    have hp_phat : dist p p_hat < δ := by
      have heq : dist p p_hat = dist p x₀ - (r - δ) := by
        rw [dist_eq_norm, show p - p_hat = (1 - (r - δ) / dist p x₀) • (p - x₀) by
              dsimp [p_hat]; module,
          norm_smul, Real.norm_eq_abs,
          abs_of_pos (by rw [sub_pos, div_lt_one hpx_pos]; exact hgt), ← dist_eq_norm,
          sub_mul, one_mul, div_mul_cancel₀ _ hpx_pos.ne']
      linarith only [heq, mem_ball.mp hp.2]
    obtain ⟨z, hzF, hlt⟩ := exists_frontier_dist_lt_line hΩ hα₀ hC₀ hε hx₀ hr hr_r₀ hr_one hr_pi
      hr_sq hy ⟨hphat_line, by rw [mem_ball, hphat_dist]; linarith⟩
    have hzB : z ∈ Metric.ball x₀ r := by
      rw [mem_ball]; have htri := dist_triangle z p_hat x₀; rw [dist_comm z p_hat] at htri
      linarith only [htri, hlt, hphat_dist]
    exact ⟨z, ⟨hzF, hzB⟩, by linarith only [dist_triangle p p_hat z, hp_phat, hlt, h2δ]⟩

/-- Uniform directed-excess bound from every good approximating line `lineThrough x₀ y` to
$\partial\Omega \cap B(x_0, r)$. -/
theorem main_lemma_1_of_goodApproxLine (hΩ : IsPlanarJordanDomain Ω) (hα₀ : 0 < α) (hC₀ : 0 < C₀)
    (hr₀ : 0 < r₀)
    (hε : ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ r₀ → carlesonEpsilon Ω x r ≤ C₀ * r ^ α) :
    ∃ C > 0, ∃ ρ₀ > 0, ρ₀ ≤ r₀ ∧
      ∀ x₀ ∈ frontier Ω, ∀ r, 0 < r → r ≤ ρ₀ →
      ∀ y ∈ Metric.sphere x₀ r ∩ frontier Ω,
        directedExcess ((lineThrough x₀ y : Set Plane) ∩ Metric.ball x₀ r)
          (frontier Ω ∩ Metric.ball x₀ r) < C * r ^ (α / 2 + 1) := by
  obtain ⟨C₁, hC₁, ρ₀, hρ₀, hρ₀_le, hpt⟩ :=
    exists_frontier_ball_dist_lt_of_goodApproxLine hΩ hα₀ hC₀ hr₀ hε
  refine ⟨C₁ + 1, by linarith, ρ₀, hρ₀, hρ₀_le, fun x₀ hx₀ r hr hr_le y hy ↦ ?_⟩
  have hle : directedExcess ((lineThrough x₀ y : Set Plane) ∩ Metric.ball x₀ r)
      (frontier Ω ∩ Metric.ball x₀ r) ≤ C₁ * r ^ (α / 2 + 1) :=
    directedExcess_le (by positivity) fun p hp ↦ by
      obtain ⟨z, hz, hlt⟩ := hpt x₀ hx₀ r hr hr_le y hy p hp
      exact (Metric.infDist_le_dist_of_mem hz).trans hlt.le
  nlinarith only [hle, Real.rpow_pos_of_pos hr (α / 2 + 1)]

/-- Under Hölder decay $\varepsilon(x, r) \le C_0 r^\alpha$ ($\alpha > 0$) of Carleson's
$\varepsilon$-function on a planar Jordan domain, there exist $C > 0$ and $\rho_0 \in (0, r_0]$
such that for every $x_0 \in \partial\Omega$ and $0 < r \le \rho_0$, there is an affine line
$L_0$ through $x_0$ with directed excess
$\sup_{x \in L_0 \cap B(x_0, r)} d(x, \partial\Omega \cap B(x_0, r)) < C r^{\alpha / 2 + 1}$. -/
theorem main_lemma_1 (hΩ : IsPlanarJordanDomain Ω) (hα₀ : 0 < α) (hC₀ : 0 < C₀) (hr₀ : 0 < r₀)
    (hε : ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ r₀ → carlesonEpsilon Ω x r ≤ C₀ * r ^ α) :
    ∃ C > 0, ∃ ρ₀ > 0, ρ₀ ≤ r₀ ∧
      ∀ x₀ ∈ frontier Ω, ∀ r, 0 < r → r ≤ ρ₀ →
      ∃ L₀ : AffineSubspace ℝ Plane, IsAffineLine L₀ ∧ x₀ ∈ L₀ ∧
        directedExcess ((L₀ : Set Plane) ∩ Metric.ball x₀ r)
          (frontier Ω ∩ Metric.ball x₀ r) < C * r ^ (α / 2 + 1) := by
  obtain ⟨C, hC, ρ₁, hρ₁, hρ₁_le, hgood⟩ := main_lemma_1_of_goodApproxLine hΩ hα₀ hC₀ hr₀ hε
  let ρ₀ : ℝ := min ρ₁ ((Real.pi / (2 * C₀)) ^ (1 / α))
  refine ⟨C, hC, ρ₀, lt_min hρ₁ (Real.rpow_pos_of_pos (by positivity) _),
    (min_le_left _ _).trans hρ₁_le, fun x₀ hx₀ r hr hr_le ↦ ?_⟩
  have hsmall : C₀ * r ^ α < Real.pi := by
    have hmul : C₀ * r ^ α ≤ Real.pi / 2 :=
      (mul_le_mul_of_nonneg_left (rpow_le_of_le_rpow_inv hr (by positivity) hα₀
        (hr_le.trans (min_le_right _ _))) hC₀.le).trans_eq (by field_simp)
    linarith [Real.pi_pos]
  obtain ⟨y, hy⟩ := exists_sphere_inter_frontier_of_carlesonEpsilon_lt_pi hΩ hr
    (hε x₀ hx₀ r hr (hr_le.trans ((min_le_left _ _).trans hρ₁_le))) hsmall
  have hxy : x₀ ≠ y := fun h ↦ by
    have := mem_sphere.mp hy.1; rw [← h, dist_self] at this; linarith
  exact ⟨lineThrough x₀ y, isAffineLine_lineThrough hxy, left_mem_lineThrough x₀ y,
    hgood x₀ hx₀ r hr (hr_le.trans (min_le_left _ _)) y hy⟩

end Papers.arxiv_2410_18422
