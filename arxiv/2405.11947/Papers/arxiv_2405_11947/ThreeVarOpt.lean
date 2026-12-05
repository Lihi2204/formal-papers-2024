module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yagub Aliyev, "The extremal values of the
   ratio of differences of power mean, arithmetic mean, and geometric mean", arXiv:2405.11947,
   https://arxiv.org/abs/2405.11947, DOI: https://doi.org/10.1007/s00009-025-02937-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11947.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Three-Variable Power-Sum Optimization Lemma (Lemma 2.2) for `arXiv:2405.11947`

Formalizes Lemma 2.2 of *The extremal values of the ratio of differences of power mean, arithmetic
mean, and geometric mean* (`arXiv:2405.11947`,
`impan-article-2020Train.tex`), characterizing monotonicity and
extrema of `x^r + y^r + z^r` on the constrained curve `0 < x ≤ y ≤ z`, `xyz = α`, `x + y + z = β`
(`β^3 > 27 α`) for `r ≠ 0, 1`.

## Main declarations

- `Papers.arxiv_2405_11947.strictConvexOn_rpow_Ioi`: strict convexity of `t ↦ t ^ r` on `(0, ∞)`
  for `r < 0` or `1 < r`.
- `Papers.arxiv_2405_11947.strictConcaveOn_rpow_Ioi`: strict concavity of `t ↦ t ^ r` on
  `(0, ∞)` for `0 < r < 1`.
- `Papers.arxiv_2405_11947.threeVar_powSum_strictAnti`,
  `Papers.arxiv_2405_11947.threeVar_powSum_strictMono`: strict monotonicity in `y` along
  `x ≤ y ≤ z`, `xyz = α`, `x + y + z = β` (`β^3 > 27 α`).
- `Papers.arxiv_2405_11947.threeVar_powSum_extrema`: existence and strict minimality/maximality
  of the two boundary triples `(t₁, t₁, z₁)` (`x = y < z`) and `(x₂, t₂, t₂)` (`x < y = z`).

## Source correspondence

- `impan-article-2020Train.tex`, Section 2, Lemma 2.2 (lines
  208–245).

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2405_11947

/-! ### 1. Strict convexity and concavity of `t ↦ t ^ r` on `(0, ∞)` -/

private lemma deriv2_rpow_Ioi {r t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    deriv (deriv (fun s : ℝ ↦ s ^ r)) t = r * ((r - 1) * t ^ (r - 2)) := by
  have hev : deriv (fun s : ℝ ↦ s ^ r) =ᶠ[𝓝 t] fun s ↦ r * s ^ (r - 1) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (Real.hasDerivAt_rpow_const (Or.inl (Set.mem_Ioi.mp hs).ne')).deriv
  rw [hev.deriv_eq]
  exact ((Real.hasDerivAt_rpow_const (p := r - 1) (Or.inl (Set.mem_Ioi.mp ht).ne')).const_mul r
    |>.congr_deriv (by ring_nf)).deriv

/-- Strict convexity of `t ↦ t ^ r` on `(0, ∞)` for `r < 0` or `1 < r`. -/
theorem strictConvexOn_rpow_Ioi {r : ℝ} (hr : r < 0 ∨ 1 < r) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ r) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioi (0 : ℝ)) ?_ fun t ht ↦ ?_
  · intro t ht
    exact (Real.continuousAt_rpow_const t r (Or.inl (Set.mem_Ioi.mp ht).ne')).continuousWithinAt
  · rw [interior_Ioi] at ht
    change 0 < deriv (deriv (fun s : ℝ ↦ s ^ r)) t
    rw [deriv2_rpow_Ioi ht]
    have hcoeff : 0 < r * (r - 1) := by
      rcases hr with hr0 | hr1
      · exact mul_pos_of_neg_of_neg hr0 (sub_neg.mpr (hr0.trans zero_lt_one))
      · exact mul_pos (zero_lt_one.trans hr1) (sub_pos.mpr hr1)
    have hpow : 0 < t ^ (r - 2) := Real.rpow_pos_of_pos ht _
    nlinarith

/-- Strict concavity of `t ↦ t ^ r` on `(0, ∞)` for `0 < r < 1`. -/
theorem strictConcaveOn_rpow_Ioi {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    StrictConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ r) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ioi (0 : ℝ)) ?_ fun t ht ↦ ?_
  · intro t ht
    exact (Real.continuousAt_rpow_const t r (Or.inl (Set.mem_Ioi.mp ht).ne')).continuousWithinAt
  · rw [interior_Ioi] at ht
    change deriv (deriv (fun s : ℝ ↦ s ^ r)) t < 0
    rw [deriv2_rpow_Ioi ht]
    have hcoeff : r * (r - 1) < 0 := mul_neg_of_pos_of_neg hr0 (sub_neg.mpr hr1)
    have hpow : 0 < t ^ (r - 2) := Real.rpow_pos_of_pos ht _
    nlinarith

/-! ### 2. Parametric curve `(x(t), t, z(t))` on `[t₁^*, t₂^*]` -/

private noncomputable def kappaStar (α β t : ℝ) : ℝ :=
  t ^ 2 * (β - 2 * t) - α

private noncomputable def curveDisc (α β t : ℝ) : ℝ :=
  (t - β) ^ 2 - 4 * α / t

private noncomputable def curveX (α β t : ℝ) : ℝ :=
  (-t + β - √(curveDisc α β t)) / 2

private noncomputable def curveZ (α β t : ℝ) : ℝ :=
  (-t + β + √(curveDisc α β t)) / 2

private lemma hasDerivAt_kappaStar (α β t : ℝ) :
    HasDerivAt (kappaStar α β) (2 * t * (β - 3 * t)) t := by
  have h : kappaStar α β = fun s ↦ β * s ^ 2 - 2 * s ^ 3 - α := by
    ext s
    simp [kappaStar]
    ring
  rw [h]
  have h1 := ((hasDerivAt_pow 2 t).const_mul β).sub ((hasDerivAt_pow 3 t).const_mul 2)
  have h2 := h1.sub_const α
  convert h2 using 1
  ring

private lemma exists_curve_endpoints {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hcond : 27 * α < β ^ 3) :
    ∃ t₁ ∈ Set.Ioo 0 (β / 3), ∃ t₂ ∈ Set.Ioo (β / 3) (β / 2),
      kappaStar α β t₁ = 0 ∧ kappaStar α β t₂ = 0 ∧
      StrictMonoOn (kappaStar α β) (Set.Icc 0 (β / 3)) ∧
      StrictAntiOn (kappaStar α β) (Set.Icc (β / 3) (β / 2)) ∧
      (∀ t ∈ Set.Icc t₁ t₂, 0 ≤ kappaStar α β t) ∧
      (∀ t ∈ Set.Ioo t₁ t₂, 0 < kappaStar α β t) := by
  have hcont : Continuous (kappaStar α β) := by
    unfold kappaStar
    fun_prop
  have hmono : StrictMonoOn (kappaStar α β) (Set.Icc 0 (β / 3)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (β / 3)) hcont.continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hasDerivAt_kappaStar α β t).deriv]
    exact mul_pos (mul_pos two_pos ht.1) (by linarith [ht.2])
  have hanti : StrictAntiOn (kappaStar α β) (Set.Icc (β / 3) (β / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (β / 3) (β / 2)) hcont.continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hasDerivAt_kappaStar α β t).deriv]
    exact mul_neg_of_pos_of_neg (mul_pos two_pos (by linarith [ht.1])) (by linarith [ht.1])
  have hk0 : kappaStar α β 0 = -α := by simp [kappaStar]
  have hkm : kappaStar α β (β / 3) = (β ^ 3 - 27 * α) / 27 := by
    simp [kappaStar]
    ring
  have hkb : kappaStar α β (β / 2) = -α := by
    rw [kappaStar]
    ring
  have hk0_neg : kappaStar α β 0 < 0 := hk0.symm ▸ neg_neg_of_pos hα
  have hkm_pos : 0 < kappaStar α β (β / 3) := hkm.symm ▸ div_pos (sub_pos.mpr hcond) (by norm_num)
  have hkb_neg : kappaStar α β (β / 2) < 0 := hkb.symm ▸ neg_neg_of_pos hα
  have h0_mem : (0 : ℝ) ∈ Set.Icc (kappaStar α β 0) (kappaStar α β (β / 3)) :=
    ⟨hk0_neg.le, hkm_pos.le⟩
  obtain ⟨t₁, ht₁_cc, ht₁_eq⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ β / 3)
    hcont.continuousOn h0_mem
  have h0_mem' : (0 : ℝ) ∈ Set.Icc (kappaStar α β (β / 2)) (kappaStar α β (β / 3)) :=
    ⟨hkb_neg.le, hkm_pos.le⟩
  obtain ⟨t₂, ht₂_cc, ht₂_eq⟩ := intermediate_value_Icc' (by linarith : β / 3 ≤ β / 2)
    hcont.continuousOn h0_mem'
  have ht₁_oo : t₁ ∈ Set.Ioo 0 (β / 3) := by
    refine ⟨lt_of_le_of_ne ht₁_cc.1 ?_, lt_of_le_of_ne ht₁_cc.2 ?_⟩
    · rintro rfl
      linarith [hk0_neg, ht₁_eq]
    · intro heq
      rw [heq] at ht₁_eq
      linarith [hkm_pos, ht₁_eq]
  have ht₂_oo : t₂ ∈ Set.Ioo (β / 3) (β / 2) := by
    refine ⟨lt_of_le_of_ne ht₂_cc.1 ?_, lt_of_le_of_ne ht₂_cc.2 ?_⟩
    · intro heq
      rw [← heq] at ht₂_eq
      linarith [hkm_pos, ht₂_eq]
    · intro heq
      rw [heq] at ht₂_eq
      linarith [hkb_neg, ht₂_eq]
  refine ⟨t₁, ht₁_oo, t₂, ht₂_oo, ht₁_eq, ht₂_eq, hmono, hanti, ?_, ?_⟩
  · intro t ht
    rcases le_total t (β / 3) with hle | hge
    · exact ht₁_eq ▸ hmono.monotoneOn ht₁_cc ⟨ht₁_oo.1.le.trans ht.1, hle⟩ ht.1
    · exact ht₂_eq ▸ hanti.antitoneOn ⟨hge, ht.2.trans ht₂_oo.2.le⟩ ht₂_cc ht.2
  · intro t ht
    rcases le_total t (β / 3) with hle | hge
    · exact ht₁_eq ▸ hmono ht₁_cc ⟨ht₁_oo.1.le.trans ht.1.le, hle⟩ ht.1
    · exact ht₂_eq ▸ hanti ⟨hge, ht.2.le.trans ht₂_oo.2.le⟩ ht₂_cc ht.2

private lemma curve_properties {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hcond : 27 * α < β ^ 3)
    (ht0 : 0 < t) (htb : t < β / 2) (hkap : 0 ≤ kappaStar α β t) :
    0 < curveDisc α β t ∧
      0 < curveX α β t ∧
      curveX α β t < curveZ α β t ∧
      curveX α β t + curveZ α β t = β - t ∧
      curveX α β t * curveZ α β t = α / t ∧
      (t - curveX α β t) * (t - curveZ α β t) = -kappaStar α β t / t := by
  have hα_le : α ≤ t ^ 2 * (β - 2 * t) := sub_nonneg.mp hkap
  have hdisc_ge : (β - 3 * t) ^ 2 ≤ curveDisc α β t := by
    rw [curveDisc]
    have h4 : 4 * α / t ≤ 4 * t * (β - 2 * t) := by
      have h1 : 4 * α ≤ 4 * (t ^ 2 * (β - 2 * t)) := by linarith
      rw [div_le_iff₀ ht0]
      linarith
    linarith
  have hdisc_pos : 0 < curveDisc α β t := by
    rcases eq_or_ne t (β / 3) with rfl | hne
    · rw [curveDisc]
      have h_eq : (β / 3 - β) ^ 2 - 4 * α / (β / 3) =
          (4 / (9 * β)) * (β ^ 3 - 27 * α) := by
        field_simp [hβ.ne']
        ring
      rw [h_eq]
      exact mul_pos (div_pos (by norm_num) (mul_pos (by norm_num) hβ)) (sub_pos.mpr hcond)
    · exact lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr (by
        intro heq
        exact hne (by linarith)))) hdisc_ge
  have hsum : curveX α β t + curveZ α β t = β - t := by
    simp only [curveX, curveZ]
    ring
  have hprod : curveX α β t * curveZ α β t = α / t := by
    simp only [curveX, curveZ]
    have hsq : (√(curveDisc α β t)) ^ 2 = curveDisc α β t := Real.sq_sqrt hdisc_pos.le
    calc ((-t + β - √(curveDisc α β t)) / 2) * ((-t + β + √(curveDisc α β t)) / 2)
        = ((-t + β) ^ 2 - (√(curveDisc α β t)) ^ 2) / 4 := by ring
      _ = ((t - β) ^ 2 - curveDisc α β t) / 4 := by rw [hsq]; ring
      _ = α / t := by simp only [curveDisc]; ring
  have hlt : curveX α β t < curveZ α β t := by
    simp only [curveX, curveZ]
    have hsqrt_pos : 0 < √(curveDisc α β t) := Real.sqrt_pos.mpr hdisc_pos
    linarith
  have hz_pos : 0 < curveZ α β t := by
    have hsum_pos : 0 < curveX α β t + curveZ α β t := by
      rw [hsum]
      linarith
    linarith
  have hx_pos : 0 < curveX α β t := by
    have hmul_pos : 0 < curveX α β t * curveZ α β t := by
      rw [hprod]
      exact div_pos hα ht0
    exact pos_of_mul_pos_left hmul_pos hz_pos.le
  have hquad : (t - curveX α β t) * (t - curveZ α β t) = -kappaStar α β t / t := by
    have h1 : (t - curveX α β t) * (t - curveZ α β t) =
        t ^ 2 - (curveX α β t + curveZ α β t) * t + curveX α β t * curveZ α β t := by ring
    rw [h1, hsum, hprod, kappaStar]
    field_simp [ht0.ne']
    ring
  exact ⟨hdisc_pos, hx_pos, hlt, hsum, hprod, hquad⟩

private lemma triple_eq_curve {α β x y z : ℝ} (hα : 0 < α)
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hprod : x * y * z = α) (hsum : x + y + z = β)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Ioo 0 (β / 3)) (ht₂ : t₂ ∈ Set.Ioo (β / 3) (β / 2))
    (hk₁ : kappaStar α β t₁ = 0) (hk₂ : kappaStar α β t₂ = 0)
    (hmono : StrictMonoOn (kappaStar α β) (Set.Icc 0 (β / 3)))
    (hanti : StrictAntiOn (kappaStar α β) (Set.Icc (β / 3) (β / 2))) :
    y ∈ Set.Icc t₁ t₂ ∧ x = curveX α β y ∧ z = curveZ α β y := by
  have hy : 0 < y := hx.trans_le hxy
  have hxz_sum : x + z = β - y := by linarith
  have hxz_prod : x * z = α / y := by
    field_simp [hy.ne']
    linarith
  have hquad_np : (y - x) * (y - z) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy) (sub_nonpos.mpr hyz)
  have hkap_nn : 0 ≤ kappaStar α β y := by
    have h1 : (y - x) * (y - z) = -kappaStar α β y / y := by
      have h2 : (y - x) * (y - z) = y ^ 2 - (x + z) * y + x * z := by ring
      rw [h2, hxz_sum, hxz_prod, kappaStar]
      field_simp [hy.ne']
      ring
    rw [h1, neg_div, neg_nonpos, div_nonneg_iff] at hquad_np
    rcases hquad_np with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso; linarith
  have hyb : y < β / 2 := by
    have h1 : 0 < y ^ 2 * (β - 2 * y) := hα.trans_le (sub_nonneg.mp hkap_nn)
    have h2 : 0 < β - 2 * y := pos_of_mul_pos_right h1 (sq_nonneg y)
    linarith
  have hy_mem : y ∈ Set.Icc t₁ t₂ := by
    constructor
    · by_contra hlt
      push Not at hlt
      have h_eq : kappaStar α β y < kappaStar α β t₁ :=
        hmono ⟨hy.le, (hlt.trans ht₁.2).le⟩ ⟨ht₁.1.le, ht₁.2.le⟩ hlt
      linarith [hk₁, hkap_nn]
    · by_contra hlt
      push Not at hlt
      have h_eq : kappaStar α β y < kappaStar α β t₂ :=
        hanti ⟨ht₂.1.le, ht₂.2.le⟩ ⟨(ht₂.1.trans hlt).le, hyb.le⟩ hlt
      linarith [hk₂, hkap_nn]
  have hdiff_sq : (z - x) ^ 2 = curveDisc α β y := by
    calc (z - x) ^ 2 = (x + z) ^ 2 - 4 * (x * z) := by ring
      _ = (β - y) ^ 2 - 4 * (α / y) := by rw [hxz_sum, hxz_prod]
      _ = curveDisc α β y := by simp only [curveDisc]; ring
  have hzx_nn : 0 ≤ z - x := sub_nonneg.mpr (hxy.trans hyz)
  have hzx_eq : z - x = √(curveDisc α β y) := by
    rw [← hdiff_sq, Real.sqrt_sq hzx_nn]
  refine ⟨hy_mem, ?_, ?_⟩
  · simp only [curveX]
    linarith [hxz_sum, hzx_eq]
  · simp only [curveZ]
    linarith [hxz_sum, hzx_eq]

private lemma hasDerivAt_curve_powSum {α β r t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hcond : 27 * α < β ^ 3) (ht0 : 0 < t) (htb : t < β / 2) (hkap : 0 < kappaStar α β t) :
    let x := curveX α β t
    let z := curveZ α β t
    x < t ∧ t < z ∧
      HasDerivAt (fun s ↦ curveX α β s ^ r + s ^ r + curveZ α β s ^ r)
        ((r * (t - x) * (z - t) / (t * (x - z))) *
          ((z ^ r - t ^ r) / (z - t) - (t ^ r - x ^ r) / (t - x))) t := by
  intro x z
  obtain ⟨hdisc_pos, hx_pos, hlt, hsum, hprod, hquad⟩ :=
    curve_properties hα hβ hcond ht0 htb hkap.le
  have hz_pos : 0 < z := hx_pos.trans hlt
  have hprod_neg : (t - x) * (t - z) < 0 := by
    change (t - x) * (t - z) = -kappaStar α β t / t at hquad
    rw [hquad, neg_div]
    exact neg_neg_of_pos (div_pos hkap ht0)
  have hxt : x < t := by
    by_contra hle
    push Not at hle
    have htx_np : t - x ≤ 0 := sub_nonpos.mpr hle
    have htz_neg : t - z < 0 := by linarith
    exact hprod_neg.not_ge (mul_nonneg_of_nonpos_of_nonpos htx_np htz_neg.le)
  have htz : t < z := by
    by_contra hle
    push Not at hle
    have htx_pos : 0 < t - x := sub_pos.mpr hxt
    have htz_nn : 0 ≤ t - z := sub_nonneg.mpr hle
    exact hprod_neg.not_ge (mul_nonneg htx_pos.le htz_nn)
  refine ⟨hxt, htz, ?_⟩
  have hdisc_deriv : HasDerivAt (curveDisc α β) (2 * (t - β) + 4 * α / t ^ 2) t := by
    have hfun : curveDisc α β = fun s ↦ (s - β) ^ 2 - 4 * α / s := rfl
    rw [hfun]
    have h1 : HasDerivAt (fun s : ℝ ↦ (s - β) ^ 2) (2 * (t - β)) t := by
      have hsub := ((hasDerivAt_id t).sub_const β).pow 2
      refine hsub.congr_deriv ?_
      simp
    have h2 : HasDerivAt (fun s : ℝ ↦ 4 * α / s) (-(4 * α / t ^ 2)) t := by
      have hinv := hasDerivAt_inv ht0.ne'
      have hfun2 : (fun s : ℝ ↦ 4 * α / s) = fun s ↦ 4 * α * s⁻¹ := by
        ext s
        simp [div_eq_mul_inv]
      rw [hfun2]
      refine (hinv.const_mul (4 * α)).congr_deriv ?_
      ring
    refine (h1.sub h2).congr_deriv ?_
    ring
  have hsqrt_deriv : HasDerivAt (fun s ↦ √(curveDisc α β s))
      ((2 * (t - β) + 4 * α / t ^ 2) / (2 * √(curveDisc α β t))) t :=
    hdisc_deriv.sqrt hdisc_pos.ne'
  have hD_eq : √(curveDisc α β t) = z - x := by
    simp only [x, z, curveX, curveZ]
    ring
  have hβ_eq : β = x + z + t := by linarith [hsum]
  have hα_eq : α = x * z * t := by
    field_simp [ht0.ne'] at hprod
    linarith [hprod]
  have hx_deriv : HasDerivAt (curveX α β) (x * (t - z) / (t * (z - x))) t := by
    have hnum := ((hasDerivAt_id t).neg.add_const β).sub hsqrt_deriv
    have hfun : curveX α β = fun s ↦ ((fun y ↦ -id y + β) s - √(curveDisc α β s)) / 2 := by
      ext s
      simp [curveX]
    rw [hfun]
    refine (hnum.div_const 2).congr_deriv ?_
    rw [hD_eq, hβ_eq, hα_eq]
    have hzx_ne : z - x ≠ 0 := (sub_pos.mpr hlt).ne'
    field_simp [ht0.ne', hzx_ne]
    ring
  have hz_deriv : HasDerivAt (curveZ α β) (z * (x - t) / (t * (z - x))) t := by
    have hnum := ((hasDerivAt_id t).neg.add_const β).add hsqrt_deriv
    have hfun : curveZ α β = fun s ↦ ((fun y ↦ -id y + β) s + √(curveDisc α β s)) / 2 := by
      ext s
      simp [curveZ]
    rw [hfun]
    refine (hnum.div_const 2).congr_deriv ?_
    rw [hD_eq, hβ_eq, hα_eq]
    have hzx_ne : z - x ≠ 0 := (sub_pos.mpr hlt).ne'
    field_simp [ht0.ne', hzx_ne]
    ring
  have hxr : HasDerivAt (fun s ↦ curveX α β s ^ r)
      ((x * (t - z) / (t * (z - x))) * r * x ^ (r - 1)) t :=
    hx_deriv.rpow_const (Or.inl hx_pos.ne')
  have htr : HasDerivAt (fun s ↦ s ^ r) (r * t ^ (r - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
  have hzr : HasDerivAt (fun s ↦ curveZ α β s ^ r)
      ((z * (x - t) / (t * (z - x))) * r * z ^ (r - 1)) t :=
    hz_deriv.rpow_const (Or.inl hz_pos.ne')
  have htot := (hxr.add htr).add hzr
  refine htot.congr_deriv ?_
  rw [Real.rpow_sub_one hx_pos.ne', Real.rpow_sub_one ht0.ne', Real.rpow_sub_one hz_pos.ne']
  have hzx_ne : z - x ≠ 0 := (sub_pos.mpr hlt).ne'
  have hxz_ne : x - z ≠ 0 := (sub_neg.mpr hlt).ne
  have htx_ne : t - x ≠ 0 := (sub_pos.mpr hxt).ne'
  have hzt_ne : z - t ≠ 0 := (sub_pos.mpr htz).ne'
  field_simp [hx_pos.ne', ht0.ne', hz_pos.ne', hzx_ne, hxz_ne, htx_ne, hzt_ne]
  ring

private lemma curve_powSum_monotone_interval {α β r : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hcond : 27 * α < β ^ 3) :
    ∃ t₁ ∈ Set.Ioo 0 (β / 3), ∃ t₂ ∈ Set.Ioo (β / 3) (β / 2),
      kappaStar α β t₁ = 0 ∧ kappaStar α β t₂ = 0 ∧
      StrictMonoOn (kappaStar α β) (Set.Icc 0 (β / 3)) ∧
      StrictAntiOn (kappaStar α β) (Set.Icc (β / 3) (β / 2)) ∧
      (1 < r → StrictAntiOn (fun s ↦ curveX α β s ^ r + s ^ r + curveZ α β s ^ r)
        (Set.Icc t₁ t₂)) ∧
      (r < 0 ∨ (0 < r ∧ r < 1) →
        StrictMonoOn (fun s ↦ curveX α β s ^ r + s ^ r + curveZ α β s ^ r) (Set.Icc t₁ t₂)) := by
  obtain ⟨t₁, ht₁, t₂, ht₂, hk₁, hk₂, hmono, hanti, hkap_nn, hkap_pos⟩ :=
    exists_curve_endpoints hα hβ hcond
  let h : ℝ → ℝ := fun s ↦ curveX α β s ^ r + s ^ r + curveZ α β s ^ r
  have hcont : ContinuousOn h (Set.Icc t₁ t₂) := by
    intro s hs
    have hs0 : 0 < s := ht₁.1.trans_le hs.1
    have hsb : s < β / 2 := hs.2.trans_lt ht₂.2
    obtain ⟨hdisc_pos, hx_pos, hlt, _, _, _⟩ :=
      curve_properties hα hβ hcond hs0 hsb (hkap_nn s hs)
    have hz_pos : 0 < curveZ α β s := hx_pos.trans hlt
    have hdisc_cont : ContinuousAt (curveDisc α β) s := by
      unfold curveDisc
      exact (((continuousAt_id.sub continuousAt_const).pow 2).sub
        (continuousAt_const.div continuousAt_id hs0.ne'))
    have hx_cont : ContinuousAt (curveX α β) s := by
      unfold curveX
      exact (((continuousAt_id.neg.add continuousAt_const).sub hdisc_cont.sqrt).div_const 2)
    have hz_cont : ContinuousAt (curveZ α β) s := by
      unfold curveZ
      exact (((continuousAt_id.neg.add continuousAt_const).add hdisc_cont.sqrt).div_const 2)
    have h1 : ContinuousAt (fun u ↦ curveX α β u ^ r) s :=
      (Real.continuousAt_rpow_const _ r (Or.inl hx_pos.ne')).comp hx_cont
    have h2 : ContinuousAt (fun u : ℝ ↦ u ^ r) s :=
      Real.continuousAt_rpow_const s r (Or.inl hs0.ne')
    have h3 : ContinuousAt (fun u ↦ curveZ α β u ^ r) s :=
      (Real.continuousAt_rpow_const _ r (Or.inl hz_pos.ne')).comp hz_cont
    exact ((h1.add h2).add h3).continuousWithinAt
  have hderiv_formula : ∀ s ∈ interior (Set.Icc t₁ t₂),
      let x := curveX α β s
      let z := curveZ α β s
      0 < s ∧ 0 < x ∧ x < s ∧ s < z ∧
      deriv h s = (r * (s - x) * (z - s) / (s * (x - z))) *
        ((z ^ r - s ^ r) / (z - s) - (s ^ r - x ^ r) / (s - x)) := by
    intro s hs
    rw [interior_Icc] at hs
    have hs0 : 0 < s := ht₁.1.trans hs.1
    have hsb : s < β / 2 := hs.2.trans ht₂.2
    obtain ⟨_, hx_pos, hlt, _, _, _⟩ :=
      curve_properties hα hβ hcond hs0 hsb (hkap_nn s (Set.Ioo_subset_Icc_self hs))
    obtain ⟨hxs, hsz, hd⟩ := hasDerivAt_curve_powSum (r := r) hα hβ hcond hs0 hsb (hkap_pos s hs)
    exact ⟨hs0, hx_pos, hxs, hsz, hd.deriv⟩
  refine ⟨t₁, ht₁, t₂, ht₂, hk₁, hk₂, hmono, hanti, ?_, ?_⟩
  · intro hr
    refine strictAntiOn_of_deriv_neg (convex_Icc t₁ t₂) hcont fun s hs ↦ ?_
    obtain ⟨hs0, hx_pos, hxs, hsz, hds⟩ := hderiv_formula s hs
    rw [hds]
    have hconv := strictConvexOn_rpow_Ioi (Or.inr hr)
    have hslope := hconv.secant_strict_mono (Set.mem_Ioi.mpr hs0) (Set.mem_Ioi.mpr hx_pos)
      (Set.mem_Ioi.mpr (hs0.trans hsz)) hxs.ne hsz.ne' (hxs.trans hsz)
    have hslope_eq : (curveX α β s ^ r - s ^ r) / (curveX α β s - s) =
        (s ^ r - curveX α β s ^ r) / (s - curveX α β s) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    rw [hslope_eq] at hslope
    have hpref : r * (s - curveX α β s) * (curveZ α β s - s) /
        (s * (curveX α β s - curveZ α β s)) < 0 := by
      refine div_neg_of_pos_of_neg ?_ ?_
      · exact mul_pos (mul_pos (zero_lt_one.trans hr) (sub_pos.mpr hxs)) (sub_pos.mpr hsz)
      · exact mul_neg_of_pos_of_neg hs0 (sub_neg.mpr (hxs.trans hsz))
    exact mul_neg_of_neg_of_pos hpref (sub_pos.mpr hslope)
  · intro hr
    refine strictMonoOn_of_deriv_pos (convex_Icc t₁ t₂) hcont fun s hs ↦ ?_
    obtain ⟨hs0, hx_pos, hxs, hsz, hds⟩ := hderiv_formula s hs
    rw [hds]
    rcases hr with hr_neg | ⟨hr_pos, hr_lt1⟩
    · have hconv := strictConvexOn_rpow_Ioi (Or.inl hr_neg)
      have hslope := hconv.secant_strict_mono (Set.mem_Ioi.mpr hs0) (Set.mem_Ioi.mpr hx_pos)
        (Set.mem_Ioi.mpr (hs0.trans hsz)) hxs.ne hsz.ne' (hxs.trans hsz)
      have hslope_eq : (curveX α β s ^ r - s ^ r) / (curveX α β s - s) =
          (s ^ r - curveX α β s ^ r) / (s - curveX α β s) := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
      rw [hslope_eq] at hslope
      have hpref : 0 < r * (s - curveX α β s) * (curveZ α β s - s) /
          (s * (curveX α β s - curveZ α β s)) := by
        refine div_pos_of_neg_of_neg ?_ ?_
        · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hr_neg (sub_pos.mpr hxs))
            (sub_pos.mpr hsz)
        · exact mul_neg_of_pos_of_neg hs0 (sub_neg.mpr (hxs.trans hsz))
      exact mul_pos hpref (sub_pos.mpr hslope)
    · have hconc := strictConcaveOn_rpow_Ioi hr_pos hr_lt1
      have hslope := hconc.neg.secant_strict_mono (Set.mem_Ioi.mpr hs0) (Set.mem_Ioi.mpr hx_pos)
        (Set.mem_Ioi.mpr (hs0.trans hsz)) hxs.ne hsz.ne' (hxs.trans hsz)
      have hslope' : (curveZ α β s ^ r - s ^ r) / (curveZ α β s - s) <
          (s ^ r - curveX α β s ^ r) / (s - curveX α β s) := by
        dsimp only [Pi.neg_apply] at hslope
        have h1 : (-curveX α β s ^ r - -s ^ r) / (curveX α β s - s) =
            -((s ^ r - curveX α β s ^ r) / (s - curveX α β s)) := by
          field_simp [(sub_ne_zero.mpr hxs.ne), (sub_pos.mpr hxs).ne']
          ring
        have h2 : (-curveZ α β s ^ r - -s ^ r) / (curveZ α β s - s) =
            -((curveZ α β s ^ r - s ^ r) / (curveZ α β s - s)) := by
          ring
        rw [h1, h2, neg_lt_neg_iff] at hslope
        exact hslope
      have hpref : r * (s - curveX α β s) * (curveZ α β s - s) /
          (s * (curveX α β s - curveZ α β s)) < 0 := by
        refine div_neg_of_pos_of_neg ?_ ?_
        · exact mul_pos (mul_pos hr_pos (sub_pos.mpr hxs)) (sub_pos.mpr hsz)
        · exact mul_neg_of_pos_of_neg hs0 (sub_neg.mpr (hxs.trans hsz))
      exact mul_pos_of_neg_of_neg hpref (sub_neg.mpr hslope')

/-! ### 3. Public statements of Lemma 2.2 -/

/-- **Lemma 2.2 (decreasing case `r > 1`)**: along `0 < x ≤ y ≤ z`, `xyz = α`, `x + y + z = β`
(`β^3 > 27 α`), `x^r + y^r + z^r` strictly decreases as `y` strictly increases. -/
theorem threeVar_powSum_strictAnti {α β r : ℝ} (hα : 0 < α) (hβ : 0 < β) (hcond : 27 * α < β ^ 3)
    (hr : 1 < r) {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hx₁ : 0 < x₁) (hxy₁ : x₁ ≤ y₁) (hyz₁ : y₁ ≤ z₁) (hp₁ : x₁ * y₁ * z₁ = α)
    (hs₁ : x₁ + y₁ + z₁ = β)
    (hx₂ : 0 < x₂) (hxy₂ : x₂ ≤ y₂) (hyz₂ : y₂ ≤ z₂) (hp₂ : x₂ * y₂ * z₂ = α)
    (hs₂ : x₂ + y₂ + z₂ = β) (hyy : y₁ < y₂) :
    x₂ ^ r + y₂ ^ r + z₂ ^ r < x₁ ^ r + y₁ ^ r + z₁ ^ r := by
  obtain ⟨t₁, ht₁, t₂, ht₂, hk₁, hk₂, hmono, hanti, hSA, _⟩ :=
    curve_powSum_monotone_interval hα hβ hcond (r := r)
  obtain ⟨hy₁_mem, rfl, rfl⟩ :=
    triple_eq_curve hα hx₁ hxy₁ hyz₁ hp₁ hs₁ ht₁ ht₂ hk₁ hk₂ hmono hanti
  obtain ⟨hy₂_mem, rfl, rfl⟩ :=
    triple_eq_curve hα hx₂ hxy₂ hyz₂ hp₂ hs₂ ht₁ ht₂ hk₁ hk₂ hmono hanti
  exact hSA hr hy₁_mem hy₂_mem hyy

/-- **Lemma 2.2 (increasing case `r < 0` or `0 < r < 1`)**: along `0 < x ≤ y ≤ z`, `xyz = α`,
`x + y + z = β` (`β^3 > 27 α`), `x^r + y^r + z^r` strictly increases as `y` strictly increases. -/
theorem threeVar_powSum_strictMono {α β r : ℝ} (hα : 0 < α) (hβ : 0 < β) (hcond : 27 * α < β ^ 3)
    (hr : r < 0 ∨ (0 < r ∧ r < 1)) {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hx₁ : 0 < x₁) (hxy₁ : x₁ ≤ y₁) (hyz₁ : y₁ ≤ z₁) (hp₁ : x₁ * y₁ * z₁ = α)
    (hs₁ : x₁ + y₁ + z₁ = β)
    (hx₂ : 0 < x₂) (hxy₂ : x₂ ≤ y₂) (hyz₂ : y₂ ≤ z₂) (hp₂ : x₂ * y₂ * z₂ = α)
    (hs₂ : x₂ + y₂ + z₂ = β) (hyy : y₁ < y₂) :
    x₁ ^ r + y₁ ^ r + z₁ ^ r < x₂ ^ r + y₂ ^ r + z₂ ^ r := by
  obtain ⟨t₁, ht₁, t₂, ht₂, hk₁, hk₂, hmono, hanti, _, hSM⟩ :=
    curve_powSum_monotone_interval hα hβ hcond (r := r)
  obtain ⟨hy₁_mem, rfl, rfl⟩ :=
    triple_eq_curve hα hx₁ hxy₁ hyz₁ hp₁ hs₁ ht₁ ht₂ hk₁ hk₂ hmono hanti
  obtain ⟨hy₂_mem, rfl, rfl⟩ :=
    triple_eq_curve hα hx₂ hxy₂ hyz₂ hp₂ hs₂ ht₁ ht₂ hk₁ hk₂ hmono hanti
  exact hSM hr hy₁_mem hy₂_mem hyy

/-- **Lemma 2.2 (boundary extrema characterization)**: for any `α, β > 0` with `β^3 > 27 α` and
`r : ℝ`, there exist constrained triples `(t₁, t₁, z₁)` (`0 < t₁ < z₁`) and `(x₂, t₂, t₂)`
(`0 < x₂ < t₂`) with `t₁^2 z₁ = x₂ t₂^2 = α` and `2 t₁ + z₁ = x₂ + 2 t₂ = β` such that every
constrained triple `(x, y, z)` (`0 < x ≤ y ≤ z`) has `t₁ ≤ y ≤ t₂` and satisfies both strict
extremal inequalities for `1 < r` and for `r < 0 ∨ 0 < r < 1`. -/
theorem threeVar_powSum_extrema {α β r : ℝ} (hα : 0 < α) (hβ : 0 < β) (hcond : 27 * α < β ^ 3) :
    ∃ t₁ z₁ x₂ t₂ : ℝ,
      0 < t₁ ∧ t₁ < z₁ ∧ t₁ * t₁ * z₁ = α ∧ t₁ + t₁ + z₁ = β ∧
      0 < x₂ ∧ x₂ < t₂ ∧ x₂ * t₂ * t₂ = α ∧ x₂ + t₂ + t₂ = β ∧
      (∀ x y z : ℝ, 0 < x → x ≤ y → y ≤ z → x * y * z = α → x + y + z = β →
        t₁ ≤ y ∧ y ≤ t₂ ∧
        (1 < r →
          (x ^ r + y ^ r + z ^ r ≤ t₁ ^ r + t₁ ^ r + z₁ ^ r ∧
            (t₁ < y → x ^ r + y ^ r + z ^ r < t₁ ^ r + t₁ ^ r + z₁ ^ r) ∧
          x₂ ^ r + t₂ ^ r + t₂ ^ r ≤ x ^ r + y ^ r + z ^ r ∧
            (y < t₂ → x₂ ^ r + t₂ ^ r + t₂ ^ r < x ^ r + y ^ r + z ^ r))) ∧
        (r < 0 ∨ (0 < r ∧ r < 1) →
          (t₁ ^ r + t₁ ^ r + z₁ ^ r ≤ x ^ r + y ^ r + z ^ r ∧
            (t₁ < y → t₁ ^ r + t₁ ^ r + z₁ ^ r < x ^ r + y ^ r + z ^ r) ∧
          x ^ r + y ^ r + z ^ r ≤ x₂ ^ r + t₂ ^ r + t₂ ^ r ∧
            (y < t₂ → x ^ r + y ^ r + z ^ r < x₂ ^ r + t₂ ^ r + t₂ ^ r)))) := by
  obtain ⟨t₁, ht₁, t₂, ht₂, hk₁, hk₂, hmono, hanti, hSA, hSM⟩ :=
    curve_powSum_monotone_interval hα hβ hcond (r := r)
  obtain ⟨_, hx₁_pos, hlt₁, hsum₁, hprod₁, hquad₁⟩ :=
    curve_properties hα hβ hcond ht₁.1 (ht₁.2.trans (by linarith)) hk₁.ge
  obtain ⟨_, hx₂_pos, hlt₂, hsum₂, hprod₂, hquad₂⟩ :=
    curve_properties hα hβ hcond (by linarith [ht₂.1]) ht₂.2 hk₂.ge
  have hx₁_eq : curveX α β t₁ = t₁ := by
    have h0 : (t₁ - curveX α β t₁) * (t₁ - curveZ α β t₁) = 0 := by
      rw [hquad₁, hk₁, neg_zero, zero_div]
    rcases mul_eq_zero.mp h0 with h | h
    · linarith
    · exfalso
      have hz_eq : curveZ α β t₁ = t₁ := by linarith
      rw [hz_eq] at hsum₁
      have hlt_x : curveX α β t₁ < t₁ := hlt₁.trans_eq hz_eq
      linarith [ht₁.2]
  have hz₂_eq : curveZ α β t₂ = t₂ := by
    have h0 : (t₂ - curveX α β t₂) * (t₂ - curveZ α β t₂) = 0 := by
      rw [hquad₂, hk₂, neg_zero, zero_div]
    rcases mul_eq_zero.mp h0 with h | h
    · exfalso
      have hx_eq : curveX α β t₂ = t₂ := by linarith
      rw [hx_eq] at hsum₂
      have hlt_z : t₂ < curveZ α β t₂ := hx_eq.symm.trans_lt hlt₂
      linarith [ht₂.1]
    · linarith
  have ht₁_lt_z₁ : t₁ < curveZ α β t₁ := hx₁_eq.symm.trans_lt hlt₁
  have hx₂_lt_t₂ : curveX α β t₂ < t₂ := hlt₂.trans_eq hz₂_eq
  refine ⟨t₁, curveZ α β t₁, curveX α β t₂, t₂, ht₁.1, ht₁_lt_z₁, ?_, ?_,
    hx₂_pos, hx₂_lt_t₂, ?_, ?_, ?_⟩
  · calc t₁ * t₁ * curveZ α β t₁ = t₁ * (curveX α β t₁ * curveZ α β t₁) := by rw [hx₁_eq]; ring
      _ = t₁ * (α / t₁) := by rw [hprod₁]
      _ = α := by field_simp [ht₁.1.ne']
  · linarith [hx₁_eq, hsum₁]
  · calc curveX α β t₂ * t₂ * t₂ = t₂ * (curveX α β t₂ * curveZ α β t₂) := by rw [hz₂_eq]; ring
      _ = t₂ * (α / t₂) := by rw [hprod₂]
      _ = α := by field_simp [(by linarith [ht₂.1] : t₂ ≠ 0)]
  · linarith [hz₂_eq, hsum₂]
  · intro x y z hx hxy hyz hp hs
    obtain ⟨hy_mem, rfl, rfl⟩ :=
      triple_eq_curve hα hx hxy hyz hp hs ht₁ ht₂ hk₁ hk₂ hmono hanti
    have ht₁_mem : t₁ ∈ Set.Icc t₁ t₂ := ⟨le_rfl, (ht₁.2.trans ht₂.1).le⟩
    have ht₂_mem : t₂ ∈ Set.Icc t₁ t₂ := ⟨(ht₁.2.trans ht₂.1).le, le_rfl⟩
    refine ⟨hy_mem.1, hy_mem.2, ?_, ?_⟩
    · intro hr
      refine ⟨?_, fun hlt ↦ ?_, ?_, fun hlt ↦ ?_⟩
      · simpa only [hx₁_eq] using (hSA hr).antitoneOn ht₁_mem hy_mem hy_mem.1
      · simpa only [hx₁_eq] using hSA hr ht₁_mem hy_mem hlt
      · simpa only [hz₂_eq] using (hSA hr).antitoneOn hy_mem ht₂_mem hy_mem.2
      · simpa only [hz₂_eq] using hSA hr hy_mem ht₂_mem hlt
    · intro hr
      refine ⟨?_, fun hlt ↦ ?_, ?_, fun hlt ↦ ?_⟩
      · simpa only [hx₁_eq] using (hSM hr).monotoneOn ht₁_mem hy_mem hy_mem.1
      · simpa only [hx₁_eq] using hSM hr ht₁_mem hy_mem hlt
      · simpa only [hz₂_eq] using (hSM hr).monotoneOn hy_mem ht₂_mem hy_mem.2
      · simpa only [hz₂_eq] using hSM hr hy_mem ht₂_mem hlt

end Papers.arxiv_2405_11947
