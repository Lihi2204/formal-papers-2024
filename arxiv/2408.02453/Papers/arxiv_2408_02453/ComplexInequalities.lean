module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Melentijević, "Best constants in
   reverse Riesz-type inequalities for analytic and co-analytic projections", arXiv:2408.02453,
   https://arxiv.org/abs/2408.02453, DOI: https://doi.org/10.1016/j.jmaa.2025.129336. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02453.PlurisubharmonicMinorants
public import Papers.arxiv_2408_02453.PolarStationary

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2408_02453.BoundaryLargeP
import Papers.arxiv_2408_02453.BoundarySmallP
import Papers.arxiv_2408_02453.TestFunctionProfile

/-!
# Global Polar and Complex Benchmark Inequalities for Reverse Riesz Projections

This module combines under standard Lean axioms the polar stationary-point analysis, mid-angle
estimates, and extreme-angle boundary bounds to establish global nonpositivity of the polar
functionals `rieszPolarSmall` and `rieszPolarLarge` on $[0, 1] \times [0, \pi]$, and deduces the
two-variable complex benchmark inequalities on $\mathbb{C} \times \mathbb{C}$ via symmetry and
complex homogeneity:

1. **Global small-exponent polar inequality** (`rieszPolarSmall_le_zero`):
   for $1 < p \le 2$, $s \ge p$, $r \in [0, 1]$, and $t \in [0, \pi]$,
   `rieszPolarSmall p s r t ≤ 0`.
2. **Global large-exponent polar inequality** (`rieszPolarLarge_le_zero`):
   for $p \ge 4$, $s \ge p / (p - 1)$, $r \in [0, 1]$, and $t \in [0, \pi]$,
   `rieszPolarLarge p s r t ≤ 0`.
3. **Small-exponent complex benchmark inequality** (`rieszComplexSmall_le_zero`):
   for $1 < p \le 2$, $s \ge p$, and all $z, w \in \mathbb{C}$,
   $$
     -\left(\frac{|z|^s + |w|^s}{2}\right)^{p / s}
       + \frac{|z + \overline{w}|^p}{2^p \sin^p(\pi / (2p))}
       + \cot\left(\frac{\pi}{2p}\right) \Phi_1(z, w) \le 0.
   $$
4. **Large-exponent complex benchmark inequality** (`rieszComplexLarge_le_zero`):
   for $p \ge 4$, $s \ge p / (p - 1)$, and all $z, w \in \mathbb{C}$,
   $$
     -\left(\frac{|z|^s + |w|^s}{2}\right)^{p / s}
       + \frac{|z + \overline{w}|^p}{2^p \cos^p(\pi / (2p))}
       + \tan\left(\frac{\pi}{2p}\right) \Phi_2(z, w) \le 0.
   $$

## Main declarations

* `rieszPolarSmall_le_zero`: global nonpositivity of `rieszPolarSmall p s r t` for $1 < p \le 2$,
  $p \le s$, $r \in [0, 1]$, and $t \in [0, \pi]$.
* `rieszComplexSmall_le_zero`: two-variable complex benchmark inequality with minorant
  `rieszMinorantSmall` for $1 < p \le 2$ and $p \le s$.
* `rieszPolarLarge_le_zero`: global nonpositivity of `rieszPolarLarge p s r t` for $4 \le p$,
  $p / (p - 1) \le s$, $r \in [0, 1]$, and $t \in [0, \pi]$.
* `rieszComplexLarge_le_zero`: two-variable complex benchmark inequality with minorant
  `rieszMinorantLarge` for $4 \le p$ and $p / (p - 1) \le s$.

## Source correspondence

In `main.tex` (`arXiv:2408.02453v1`):

* Section 4, `\label{svod1}` (lines 289–355): `rieszPolarSmall_le_zero`.
* Section 3, Lemma 3.1, `\label{lemma31}` (lines 220–230) and Section 4 homogeneity reduction
  (lines 289–299): `rieszComplexSmall_le_zero`.
* Section 4, `\label{svod2}` (lines 356–408): `rieszPolarLarge_le_zero`.
* Section 3, Lemma 3.2, `\label{lemma32}` (lines 232–245) and Section 4 homogeneity reduction
  (lines 289, 356–360): `rieszComplexLarge_le_zero`.

## Formalization Notes

In `rieszComplexLarge_le_zero`, the minorant `rieszMinorantLarge` uses Kalaj's
even angular profile `kalajAngularProfile` with $2\pi - |t|$ rather than the un-absoluted $2\pi - t$
printed on lines 241–242 of `main.tex` (whose literal version is disproved by
`not_forall_lemma32_literal` in `PlurisubharmonicMinorants.lean`).
-/

public section

namespace Papers.arxiv_2408_02453

open Complex Filter Set
open scoped ComplexConjugate Real Topology

/-! ### 1. Global Polar Nonpositivity for `1 < p ≤ 2` -/

private lemma rieszPolarSmall_midangle_le_zero {p r : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    rieszPolarSmall p p r (Real.pi - Real.pi / p) ≤ 0 := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hcos_arg : p * (Real.pi - (Real.pi - Real.pi / p)) / 2 = Real.pi / 2 := by
    field_simp [hp_pos.ne']
    ring
  have hquad :
      1 + r ^ 2 + 2 * r * Real.cos (Real.pi - Real.pi / p) =
        1 + r ^ 2 - 2 * r * Real.cos (Real.pi / p) := by
    rw [Real.cos_pi_sub]
    ring
  rw [rieszPolarSmall_def, hquad, hcos_arg, Real.cos_pi_div_two, mul_zero, add_zero]
  exact rieszMidangleSmall_le_zero hp1 hp2 le_rfl hr.1 hr.2

private lemma rieszPolarSmall_pi_le_zero {p r : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    rieszPolarSmall p p r Real.pi ≤ 0 := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
  have hquad : (1 + r ^ 2 + 2 * r * Real.cos Real.pi) ^ (p / 2) = (1 - r) ^ p := by
    rw [Real.cos_pi, show 1 + r ^ 2 + 2 * r * (-1) = (1 - r) ^ 2 by ring,
      ← Real.rpow_two, ← Real.rpow_mul h1r, show (2 : ℝ) * (p / 2) = p by ring]
  rw [rieszPolarSmall_def, hquad, div_self hp_pos.ne', Real.rpow_one,
    sub_self, mul_zero, zero_div, Real.cos_zero, mul_one]
  exact rieszBoundarySmall_le_zero hp1 hp2 hr.1 hr.2

private lemma rieszPolarSmall_zero_left_le_zero {p : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (t : ℝ) :
    rieszPolarSmall p p 0 t ≤ 0 := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have heq : rieszPolarSmall p p 0 t = rieszPolarSmall p p 0 Real.pi := by
    rw [rieszPolarSmall_def, rieszPolarSmall_def, Real.zero_rpow (half_pos hp_pos).ne']
    simp only [sq, mul_zero, zero_mul, add_zero]
  rw [heq]
  exact rieszPolarSmall_pi_le_zero hp1 hp2 ⟨le_rfl, zero_le_one⟩

/-- Global nonpositivity of the small-exponent polar functional: for `1 < p ≤ 2`, `p ≤ s`,
`r ∈ [0, 1]`, and `t ∈ [0, π]`, `rieszPolarSmall p s r t ≤ 0`. -/
theorem rieszPolarSmall_le_zero {p s r t : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hps : p ≤ s)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) :
    rieszPolarSmall p s r t ≤ 0 := by
  refine (rieszPolarSmall_le_self_exp hp1 hps hr.1 t).trans ?_
  rcases hp2.eq_or_lt with rfl | hp2_lt
  · exact (rieszPolarSmall_two hr.1 t).le
  · have hp_pos : 0 < p := zero_lt_one.trans hp1
    set t_mid : ℝ := Real.pi - Real.pi / p
    have ht_mid_nonneg : 0 ≤ t_mid :=
      sub_nonneg.mpr (div_le_self Real.pi_pos.le hp1.le)
    rcases le_total t t_mid with ht_le | ht_ge
    · exact (rieszPolarSmall_le_at_pi_sub_pi_div hp1 hp2 hp_pos hr ⟨ht.1, ht_le⟩).trans
        (rieszPolarSmall_midangle_le_zero hp1 hp2 hr)
    · set K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc t_mid Real.pi
      have hrt_mem : (r, t) ∈ K := ⟨hr, ht_ge, ht.2⟩
      have hcont : ContinuousOn (fun rt : ℝ × ℝ ↦ rieszPolarSmall p p rt.1 rt.2) K :=
        (continuousOn_rieszPolarSmall hp1 hp_pos).mono
          (Set.prod_mono Set.Subset.rfl (Set.Icc_subset_Icc_left ht_mid_nonneg))
      obtain ⟨⟨r₀, t₀⟩, ⟨hr₀, ht₀⟩, hmax⟩ :=
        (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨(r, t), hrt_mem⟩ hcont
      rw [isMaxOn_iff] at hmax
      dsimp only at hr₀ ht₀
      refine (hmax (r, t) hrt_mem).trans ?_
      dsimp only
      rcases hr₀.1.eq_or_lt with hr₀_zero | hr₀_pos
      · rw [← hr₀_zero]
        exact rieszPolarSmall_zero_left_le_zero hp1 hp2 t₀
      · rcases hr₀.2.eq_or_lt with rfl | hr₀_lt
        · exact rieszPolarSmall_one_le_zero hp1 hp2 hp_pos ⟨ht_mid_nonneg.trans ht₀.1, ht₀.2⟩
        · rcases ht₀.1.eq_or_lt with ht₀_mid | ht₀_gt
          · rw [← ht₀_mid]
            exact rieszPolarSmall_midangle_le_zero hp1 hp2 hr₀
          · rcases ht₀.2.eq_or_lt with rfl | ht₀_lt
            · exact rieszPolarSmall_pi_le_zero hp1 hp2 hr₀
            · have hmax_r : IsLocalMax (fun ρ ↦ rieszPolarSmall p p ρ t₀) r₀ := by
                filter_upwards [Ioo_mem_nhds hr₀_pos hr₀_lt] with ρ hρ
                exact hmax (ρ, t₀) ⟨⟨hρ.1.le, hρ.2.le⟩, ht₀⟩
              have hmax_t : IsLocalMax (rieszPolarSmall p p r₀) t₀ := by
                filter_upwards [Ioo_mem_nhds ht₀_gt ht₀_lt] with θ hθ
                exact hmax (r₀, θ) ⟨hr₀, ⟨hθ.1.le, hθ.2.le⟩⟩
              exact rieszPolarSmall_le_zero_of_isLocalMax hp1 hp2_lt le_rfl hp2
                ⟨hr₀_pos, hr₀_lt⟩ ⟨ht₀_gt, ht₀_lt⟩ hmax_r hmax_t

/-! ### 2. Global Polar Nonpositivity for `4 ≤ p` -/

private lemma rieszPolarLarge_zero_right_le_zero {p s r : ℝ}
    (hp : 4 ≤ p) (hps : p / (p - 1) ≤ s) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    rieszPolarLarge p s r 0 ≤ 0 := by
  have h1r : 0 ≤ 1 + r := by linarith [hr.1]
  have hquad : (1 + r ^ 2 + 2 * r * Real.cos 0) ^ (p / 2) = (1 + r) ^ p := by
    rw [Real.cos_zero, show 1 + r ^ 2 + 2 * r * 1 = (1 + r) ^ 2 by ring,
      ← Real.rpow_two, ← Real.rpow_mul h1r, show (2 : ℝ) * (p / 2) = p by ring]
  have hprof : kalajAngularProfile p 0 = -1 := by
    have h0 : |(0 : ℝ)| ≤ 2 * Real.pi / p := by
      rw [abs_zero]
      exact div_nonneg (by positivity) (by linarith)
    rw [kalajAngularProfile_def, ite_eq_left h0, mul_zero, zero_div, Real.cos_zero]
  rw [rieszPolarLarge_def, hquad, hprof, mul_neg_one, ← sub_eq_add_neg]
  exact rieszBoundaryLarge_le_zero_of_le hp hps hr.1 hr.2

private lemma rieszPolarLarge_zero_left_le_zero {p s : ℝ}
    (hp : 4 ≤ p) (hps : p / (p - 1) ≤ s) (t : ℝ) :
    rieszPolarLarge p s 0 t ≤ 0 := by
  have hp_pos : 0 < p := by linarith
  have heq : rieszPolarLarge p s 0 t = rieszPolarLarge p s 0 0 := by
    rw [rieszPolarLarge_def, rieszPolarLarge_def, Real.zero_rpow (half_pos hp_pos).ne']
    simp only [sq, mul_zero, zero_mul, add_zero]
  rw [heq]
  exact rieszPolarLarge_zero_right_le_zero hp hps ⟨le_rfl, zero_le_one⟩

private lemma rieszPolarLarge_midangle_le_zero {p s r : ℝ}
    (hp : 4 ≤ p) (hps : p / (p - 1) ≤ s) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    rieszPolarLarge p s r (Real.pi / p) ≤ 0 := by
  have hp_pos : 0 < p := by linarith
  have hle : |Real.pi / p| ≤ 2 * Real.pi / p := by
    rw [abs_of_pos (div_pos Real.pi_pos hp_pos)]
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hp_pos.le
  have hprof : kalajAngularProfile p (Real.pi / p) = 0 := by
    rw [kalajAngularProfile_def, ite_eq_left hle,
      show p * (Real.pi / p) / 2 = Real.pi / 2 by field_simp [hp_pos.ne'],
      Real.cos_pi_div_two, neg_zero]
  rw [rieszPolarLarge_def, hprof, mul_zero, add_zero]
  exact rieszMidangleLarge_le_zero (by linarith) hps hr.1 hr.2

private lemma rieszPolarLarge_Icc_pi_div_le_zero {p r t : ℝ}
    (hp : 4 ≤ p) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) (Real.pi / p)) :
    rieszPolarLarge p (p / (p - 1)) r t ≤ 0 := by
  set s₀ : ℝ := p / (p - 1)
  have hs₀_pos : 0 < s₀ := div_pos (by linarith) (by linarith)
  have hs₀_le_two : s₀ ≤ 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
  have hpi_div_le : Real.pi / p ≤ Real.pi := div_le_self Real.pi_pos.le (by linarith)
  set K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (Real.pi / p)
  have hrt_mem : (r, t) ∈ K := ⟨hr, ht⟩
  have hcont : ContinuousOn (fun rt : ℝ × ℝ ↦ rieszPolarLarge p s₀ rt.1 rt.2) K :=
    (continuousOn_rieszPolarLarge (by linarith) hs₀_pos).mono
      (Set.prod_mono Set.Subset.rfl (Set.Icc_subset_Icc_right hpi_div_le))
  obtain ⟨⟨r₀, t₀⟩, ⟨hr₀, ht₀⟩, hmax⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨(r, t), hrt_mem⟩ hcont
  rw [isMaxOn_iff] at hmax
  dsimp only at hr₀ ht₀
  refine (hmax (r, t) hrt_mem).trans ?_
  dsimp only
  rcases hr₀.1.eq_or_lt with hr₀_zero | hr₀_pos
  · rw [← hr₀_zero]
    exact rieszPolarLarge_zero_left_le_zero hp le_rfl t₀
  · rcases hr₀.2.eq_or_lt with rfl | hr₀_lt
    · exact rieszPolarLarge_one_le_zero (by linarith) hs₀_pos ht₀
    · rcases ht₀.1.eq_or_lt with ht₀_zero | ht₀_pos
      · rw [← ht₀_zero]
        exact rieszPolarLarge_zero_right_le_zero hp le_rfl hr₀
      · rcases ht₀.2.eq_or_lt with rfl | ht₀_lt
        · exact rieszPolarLarge_midangle_le_zero hp le_rfl hr₀
        · have hmax_r : IsLocalMax (fun ρ ↦ rieszPolarLarge p s₀ ρ t₀) r₀ := by
            filter_upwards [Ioo_mem_nhds hr₀_pos hr₀_lt] with ρ hρ
            exact hmax (ρ, t₀) ⟨⟨hρ.1.le, hρ.2.le⟩, ht₀⟩
          have hmax_t : IsLocalMax (rieszPolarLarge p s₀ r₀) t₀ := by
            filter_upwards [Ioo_mem_nhds ht₀_pos ht₀_lt] with θ hθ
            exact hmax (r₀, θ) ⟨hr₀, ⟨hθ.1.le, hθ.2.le⟩⟩
          exact rieszPolarLarge_le_zero_of_isLocalMax hp le_rfl hs₀_le_two
            ⟨hr₀_pos, hr₀_lt⟩ ⟨ht₀_pos, ht₀_lt⟩ hmax_r hmax_t

/-- Global nonpositivity of the large-exponent polar functional: for `4 ≤ p`,
`p / (p - 1) ≤ s`, `r ∈ [0, 1]`, and `t ∈ [0, π]`, `rieszPolarLarge p s r t ≤ 0`. -/
theorem rieszPolarLarge_le_zero {p s r t : ℝ}
    (hp : 4 ≤ p) (hps : p / (p - 1) ≤ s)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) :
    rieszPolarLarge p s r t ≤ 0 := by
  have hp_pos : 0 < p := by linarith
  set s₀ : ℝ := p / (p - 1)
  have hs₀_pos : 0 < s₀ := div_pos hp_pos (by linarith)
  refine (rieszPolarLarge_le_dual_exp (by linarith) hps hr.1 t).trans ?_
  rcases le_total t (Real.pi / p) with ht1 | ht1
  · exact rieszPolarLarge_Icc_pi_div_le_zero hp hr ⟨ht.1, ht1⟩
  · rcases le_total t (2 * Real.pi / p) with ht2 | ht2
    · exact (rieszPolarLarge_le_at_pi_div hp hs₀_pos hr ⟨ht1, ht2⟩).trans
        (rieszPolarLarge_midangle_le_zero hp le_rfl hr)
    · have hmid_le : Real.pi / p ≤ 2 * Real.pi / p :=
        div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hp_pos.le
      exact (rieszPolarLarge_le_at_two_pi_div (by linarith) hr ⟨ht2, ht.2⟩).trans
        ((rieszPolarLarge_le_at_pi_div hp hs₀_pos hr ⟨hmid_le, le_rfl⟩).trans
          (rieszPolarLarge_midangle_le_zero hp le_rfl hr))

/-! ### 3. Complex Homogeneity Reduction and Two-Variable Benchmark Inequalities -/

private noncomputable def rieszComplexRatio (z w : ℂ) : ℂ :=
  (((‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) * (z * w)

private lemma norm_rieszComplexRatio {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ‖rieszComplexRatio z w‖ = ‖w‖ / ‖z‖ := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [rieszComplexRatio, Complex.norm_mul, Complex.norm_mul,
    Complex.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖z‖))]
  field_simp [hz_pos.ne']

private lemma norm_rieszComplexRatio_mem_Icc {z w : ℂ} (hz : z ≠ 0) (hwz : ‖w‖ ≤ ‖z‖) :
    ‖rieszComplexRatio z w‖ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨norm_nonneg _, ?_⟩
  rw [norm_rieszComplexRatio hz w]
  exact (div_le_one (norm_pos_iff.mpr hz)).mpr hwz

private lemma abs_arg_mem_Icc (u : ℂ) :
    |u.arg| ∈ Set.Icc (0 : ℝ) Real.pi :=
  ⟨abs_nonneg _, Complex.abs_arg_le_pi u⟩

private lemma mul_eq_norm_sq_mul_rieszComplexRatio {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    z * w = ((‖z‖ ^ 2 : ℝ) : ℂ) * rieszComplexRatio z w := by
  have hz2_ne : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  rw [rieszComplexRatio, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hz2_ne,
    Complex.ofReal_one, one_mul]

private lemma arg_mul_eq_arg_rieszComplexRatio {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    (z * w).arg = (rieszComplexRatio z w).arg := by
  have hz2_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  rw [mul_eq_norm_sq_mul_rieszComplexRatio hz w, Complex.arg_real_mul _ hz2_pos]

private lemma add_star_eq_mul_one_add_star_rieszComplexRatio {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    z + star w = z * (1 + star (rieszComplexRatio z w)) := by
  have hz2_ne : ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.star_def] using Complex.mul_conj' z
  have hstar : star (rieszComplexRatio z w) =
      (((‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) * (star z * star w) := by
    simp [rieszComplexRatio, mul_comm]
  rw [mul_add, mul_one, hstar]
  calc z + star w
      = z + (((‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) * star w := by
          rw [Complex.ofReal_inv, inv_mul_cancel₀ hz2_ne, one_mul]
    _ = z + z * ((((‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) * (star z * star w)) := by
          rw [← hzz]
          ring

private lemma norm_one_add_star_sq (u : ℂ) :
    ‖1 + star u‖ ^ 2 = 1 + ‖u‖ ^ 2 + 2 * ‖u‖ * Real.cos |u.arg| := by
  have hstar1 : (1 : ℂ) + star u = star (1 + u) := by simp
  have hcos_abs : Real.cos |u.arg| = Real.cos u.arg := by
    rcases le_or_gt 0 u.arg with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, Real.cos_neg]
  have hre : ‖u‖ * Real.cos u.arg = u.re := by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · rw [Complex.cos_arg hu, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hu)]
  rw [hstar1, norm_star, ← Complex.normSq_eq_norm_sq (1 + u), ← Complex.normSq_eq_norm_sq u,
    hcos_abs, mul_assoc, hre]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
    Complex.one_im, zero_add]
  ring

private lemma norm_add_star_rpow_eq_rieszComplexRatio {z : ℂ} (hz : z ≠ 0) (p : ℝ) (w : ℂ) :
    ‖z + star w‖ ^ p =
      ‖z‖ ^ p * (1 + ‖rieszComplexRatio z w‖ ^ 2 +
        2 * ‖rieszComplexRatio z w‖ * Real.cos |(rieszComplexRatio z w).arg|) ^ (p / 2) := by
  set u := rieszComplexRatio z w
  rw [add_star_eq_mul_one_add_star_rieszComplexRatio hz w, Complex.norm_mul,
    Real.mul_rpow (norm_nonneg z) (norm_nonneg _), ← norm_one_add_star_sq u,
    ← Real.rpow_two ‖1 + star u‖, ← Real.rpow_mul (norm_nonneg _),
    show (2 : ℝ) * (p / 2) = p by ring]

private lemma mean_rpow_eq_rieszComplexRatio {p s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ≠ 0)
    (w : ℂ) :
    ((‖z‖ ^ s + ‖w‖ ^ s) / 2) ^ (p / s) =
      ‖z‖ ^ p * ((1 + ‖rieszComplexRatio z w‖ ^ s) / 2) ^ (p / s) := by
  set u := rieszComplexRatio z w
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hw_eq : ‖w‖ = ‖z‖ * ‖u‖ := by
    rw [norm_rieszComplexRatio hz w, mul_div_cancel₀ _ hz_pos.ne']
  have hmean : (‖z‖ ^ s + ‖w‖ ^ s) / 2 = ‖z‖ ^ s * ((1 + ‖u‖ ^ s) / 2) := by
    rw [hw_eq, Real.mul_rpow hz_pos.le (norm_nonneg u)]
    ring
  have h1u_nn : 0 ≤ (1 + ‖u‖ ^ s) / 2 :=
    div_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg u) s)) zero_le_two
  rw [hmean, Real.mul_rpow (Real.rpow_nonneg hz_pos.le s) h1u_nn,
    ← Real.rpow_mul hz_pos.le, mul_div_cancel₀ _ hs.ne']

private lemma norm_mul_rpow_half_eq_rieszComplexRatio {z : ℂ} (hz : z ≠ 0) (p : ℝ) (w : ℂ) :
    ‖z * w‖ ^ (p / 2) = ‖z‖ ^ p * ‖rieszComplexRatio z w‖ ^ (p / 2) := by
  rw [mul_eq_norm_sq_mul_rieszComplexRatio hz w, Complex.norm_mul,
    Complex.norm_of_nonneg (sq_nonneg ‖z‖), Real.mul_rpow (sq_nonneg ‖z‖) (norm_nonneg _),
    ← Real.rpow_two ‖z‖, ← Real.rpow_mul (norm_nonneg z), show (2 : ℝ) * (p / 2) = p by ring]

private lemma rieszMinorantSmall_eq_rieszComplexRatio {z : ℂ} (hz : z ≠ 0) (p : ℝ) (w : ℂ) :
    rieszMinorantSmall p z w =
      ‖z‖ ^ p * (‖rieszComplexRatio z w‖ ^ (p / 2) *
        Real.cos (p * (Real.pi - |(rieszComplexRatio z w).arg|) / 2)) := by
  rw [rieszMinorantSmall_eq_mul_arg, norm_mul_rpow_half_eq_rieszComplexRatio hz p w,
    arg_mul_eq_arg_rieszComplexRatio hz w, mul_assoc]

private lemma kalajAngularProfile_abs (p t : ℝ) :
    kalajAngularProfile p |t| = kalajAngularProfile p t := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_neg ht, kalajAngularProfile_neg]

private lemma rieszMinorantLarge_eq_rieszComplexRatio {p : ℝ} (hp : 2 ≤ p) {z : ℂ}
    (hz : z ≠ 0) (w : ℂ) :
    rieszMinorantLarge p z w =
      ‖z‖ ^ p * (‖rieszComplexRatio z w‖ ^ (p / 2) *
        kalajAngularProfile p |(rieszComplexRatio z w).arg|) := by
  rw [rieszMinorantLarge_eq_mul_arg hp, norm_mul_rpow_half_eq_rieszComplexRatio hz p w,
    arg_mul_eq_arg_rieszComplexRatio hz w, kalajAngularProfile_abs, mul_assoc]

private lemma norm_add_star_comm (z w : ℂ) : ‖z + star w‖ = ‖w + star z‖ := by
  rw [← norm_star (w + star z), star_add, star_star, add_comm]

private lemma rieszComplexSmall_le_zero_of_norm_le {p s : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hps : p ≤ s) {z w : ℂ} (hwz : ‖w‖ ≤ ‖z‖) :
    -((‖z‖ ^ s + ‖w‖ ^ s) / 2) ^ (p / s) +
      ‖z + star w‖ ^ p / ((2 : ℝ) ^ p * Real.sin (Real.pi / (2 * p)) ^ p) +
      Real.cot (Real.pi / (2 * p)) * rieszMinorantSmall p z w ≤ 0 := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hs_pos : 0 < s := hp_pos.trans_le hps
  rcases eq_or_ne z 0 with rfl | hz
  · have hw0 : w = 0 := norm_le_zero_iff.mp (hwz.trans_eq norm_zero)
    subst hw0
    rw [rieszMinorantSmall_zero_left hp_pos 0]
    simp [Real.zero_rpow hs_pos.ne', Real.zero_rpow (div_pos hp_pos hs_pos).ne',
      Real.zero_rpow hp_pos.ne']
  · set u := rieszComplexRatio z w
    rw [mean_rpow_eq_rieszComplexRatio hs_pos hz w,
      norm_add_star_rpow_eq_rieszComplexRatio hz p w,
      rieszMinorantSmall_eq_rieszComplexRatio hz p w]
    have hfac :
        -(‖z‖ ^ p * ((1 + ‖u‖ ^ s) / 2) ^ (p / s)) +
            ‖z‖ ^ p * (1 + ‖u‖ ^ 2 + 2 * ‖u‖ * Real.cos |u.arg|) ^ (p / 2) /
              ((2 : ℝ) ^ p * Real.sin (Real.pi / (2 * p)) ^ p) +
            Real.cot (Real.pi / (2 * p)) *
              (‖z‖ ^ p * (‖u‖ ^ (p / 2) * Real.cos (p * (Real.pi - |u.arg|) / 2))) =
          ‖z‖ ^ p * rieszPolarSmall p s ‖u‖ |u.arg| := by
      rw [rieszPolarSmall_def]
      ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (norm_nonneg z) p)
      (rieszPolarSmall_le_zero hp1 hp2 hps (norm_rieszComplexRatio_mem_Icc hz hwz)
        (abs_arg_mem_Icc u))

/-- Two-variable complex benchmark inequality for small exponents: for `1 < p ≤ 2`, `p ≤ s`, and
all `z, w ∈ ℂ`,
`-((‖z‖ ^ s + ‖w‖ ^ s) / 2) ^ (p / s) + ‖z + star w‖ ^ p / (2 ^ p * sin (π / (2 * p)) ^ p) +
  cot (π / (2 * p)) * rieszMinorantSmall p z w ≤ 0`. -/
theorem rieszComplexSmall_le_zero {p s : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hps : p ≤ s) (z w : ℂ) :
    -((‖z‖ ^ s + ‖w‖ ^ s) / 2) ^ (p / s) +
      ‖z + star w‖ ^ p / ((2 : ℝ) ^ p * Real.sin (Real.pi / (2 * p)) ^ p) +
      Real.cot (Real.pi / (2 * p)) * rieszMinorantSmall p z w ≤ 0 := by
  rcases le_total ‖w‖ ‖z‖ with hwz | hzw
  · exact rieszComplexSmall_le_zero_of_norm_le hp1 hp2 hps hwz
  · have hsymm : rieszMinorantSmall p z w = rieszMinorantSmall p w z := by
      rw [rieszMinorantSmall_eq_mul_arg, mul_comm z w, ← rieszMinorantSmall_eq_mul_arg]
    rw [add_comm (‖z‖ ^ s) (‖w‖ ^ s), norm_add_star_comm z w, hsymm]
    exact rieszComplexSmall_le_zero_of_norm_le hp1 hp2 hps hzw

private lemma rieszComplexLarge_le_zero_of_norm_le {p s : ℝ}
    (hp : 4 ≤ p) (hps : p / (p - 1) ≤ s) {z w : ℂ} (hwz : ‖w‖ ≤ ‖z‖) :
    -((‖z‖ ^ s + ‖w‖ ^ s) / 2) ^ (p / s) +
      ‖z + star w‖ ^ p / ((2 : ℝ) ^ p * Real.cos (Real.pi / (2 * p)) ^ p) +
      Real.tan (Real.pi / (2 * p)) * rieszMinorantLarge p z w ≤ 0 := by
  have hp_pos : 0 < p := by linarith
  have hs_pos : 0 < s := (div_pos hp_pos (by linarith)).trans_le hps
  rcases eq_or_ne z 0 with rfl | hz
  · have hw0 : w = 0 := norm_le_zero_iff.mp (hwz.trans_eq norm_zero)
    subst hw0
    rw [rieszMinorantLarge_zero_left hp_pos 0]
    simp [Real.zero_rpow hs_pos.ne', Real.zero_rpow (div_pos hp_pos hs_pos).ne',
      Real.zero_rpow hp_pos.ne']
  · set u := rieszComplexRatio z w
    rw [mean_rpow_eq_rieszComplexRatio hs_pos hz w,
      norm_add_star_rpow_eq_rieszComplexRatio hz p w,
      rieszMinorantLarge_eq_rieszComplexRatio (by linarith) hz w]
    have hfac :
        -(‖z‖ ^ p * ((1 + ‖u‖ ^ s) / 2) ^ (p / s)) +
            ‖z‖ ^ p * (1 + ‖u‖ ^ 2 + 2 * ‖u‖ * Real.cos |u.arg|) ^ (p / 2) /
              ((2 : ℝ) ^ p * Real.cos (Real.pi / (2 * p)) ^ p) +
            Real.tan (Real.pi / (2 * p)) *
              (‖z‖ ^ p * (‖u‖ ^ (p / 2) * kalajAngularProfile p |u.arg|)) =
          ‖z‖ ^ p * rieszPolarLarge p s ‖u‖ |u.arg| := by
      rw [rieszPolarLarge_def]
      ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (norm_nonneg z) p)
      (rieszPolarLarge_le_zero hp hps (norm_rieszComplexRatio_mem_Icc hz hwz)
        (abs_arg_mem_Icc u))

/-- Two-variable complex benchmark inequality for large exponents: for `4 ≤ p`,
`p / (p - 1) ≤ s`, and all `z, w ∈ ℂ`,
`-((‖z‖ ^ s + ‖w‖ ^ s) / 2) ^ (p / s) + ‖z + star w‖ ^ p / (2 ^ p * cos (π / (2 * p)) ^ p) +
  tan (π / (2 * p)) * rieszMinorantLarge p z w ≤ 0`. -/
theorem rieszComplexLarge_le_zero {p s : ℝ}
    (hp : 4 ≤ p) (hps : p / (p - 1) ≤ s) (z w : ℂ) :
    -((‖z‖ ^ s + ‖w‖ ^ s) / 2) ^ (p / s) +
      ‖z + star w‖ ^ p / ((2 : ℝ) ^ p * Real.cos (Real.pi / (2 * p)) ^ p) +
      Real.tan (Real.pi / (2 * p)) * rieszMinorantLarge p z w ≤ 0 := by
  rcases le_total ‖w‖ ‖z‖ with hwz | hzw
  · exact rieszComplexLarge_le_zero_of_norm_le hp hps hwz
  · have hsymm : rieszMinorantLarge p z w = rieszMinorantLarge p w z := by
      rw [rieszMinorantLarge_eq_mul_arg (by linarith), mul_comm z w,
        ← rieszMinorantLarge_eq_mul_arg (by linarith)]
    rw [add_comm (‖z‖ ^ s) (‖w‖ ^ s), norm_add_star_comm z w, hsymm]
    exact rieszComplexLarge_le_zero_of_norm_le hp hps hzw

end Papers.arxiv_2408_02453
