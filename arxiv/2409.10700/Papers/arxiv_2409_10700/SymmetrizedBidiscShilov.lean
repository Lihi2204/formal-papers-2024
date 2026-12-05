module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Włodzimierz Zwonek, "Burns-Krantz rigidity
   in non-smooth domains", arXiv:2409.10700, https://arxiv.org/abs/2409.10700, DOI:
   https://doi.org/10.4153/S0008439525000311. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.SymmetrizedBidisc
public import PaperLib.Analysis.SeveralComplexVariables.ShilovBoundary
public import Papers.arxiv_2409_10700.SymmetrizedBidiscGeodesics

import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Sqrt

/-!
# Intrinsic Shilov Boundary of the Symmetrized Bidisc and Geodesic Boundary Traces

This module bridges the concrete Shilov boundary locus `symmetrizedBidiscShilovBoundary` of Section
3 of Włodzimierz Zwonek's *Burns-Krantz rigidity in non-smooth domains* (`arXiv:2409.10700`) with
`PaperLib`'s intrinsic analytic Shilov boundary `Complex.shilovBoundary` of
`closure Complex.symmetrizedBidisc`, and proves that the unit-circle boundary traces of the model
complex geodesics `flatGeodesic β` and `geodesicFt t` lie in `symmetrizedBidiscShilovBoundary`.

## Main declarations

- `finTwoEquivProd`: canonical `ℂ`-linear topological equivalence `(Fin 2 → ℂ) ≃L[ℂ] (ℂ × ℂ)`.
- `shilovBoundary_closure_symmetrizedBidisc`: under `finTwoEquivProd`, the intrinsic analytic
  Shilov boundary `Complex.shilovBoundary` of `closure Complex.symmetrizedBidisc` equals
  `symmetrizedBidiscShilovBoundary`.
- `flatGeodesic_mem_shilov`, `geodesicFt_mem_shilov`: unit-circle boundary traces of `flatGeodesic`
  and `geodesicFt` belong to `symmetrizedBidiscShilovBoundary`.

## Source correspondence

- `main.tex` (`arXiv:2409.10700`): Section 3 Shilov boundary setup
  (lines 400–403) and Remark 3.2 complex geodesic boundary properties (lines 422–439).
-/

namespace Papers.arxiv_2409_10700

@[expose] public section

open Filter Metric Set Topology

/-! ### Intrinsic `Complex.shilovBoundary` bridge and geodesic Shilov boundary traces -/

section ShilovBridge

/-- Canonical continuous `ℂ`-linear equivalence `(Fin 2 → ℂ) ≃L[ℂ] (ℂ × ℂ)` identifying
`Fin 2 → ℂ` with `ℂ × ℂ`. -/
noncomputable def finTwoEquivProd : (Fin 2 → ℂ) ≃L[ℂ] (ℂ × ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ (v 0, v 1)
      invFun := fun q ↦ ![q.1, q.2]
      left_inv := fun v ↦ by
        ext i
        fin_cases i
        · rfl
        · rfl
      right_inv := fun q ↦ by
        apply Prod.ext
        · rfl
        · rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem finTwoEquivProd_apply (v : Fin 2 → ℂ) :
    finTwoEquivProd v = (v 0, v 1) := rfl

@[simp]
theorem finTwoEquivProd_symm_apply (q : ℂ × ℂ) :
    finTwoEquivProd.symm q = ![q.1, q.2] := rfl

private lemma norm_one_add_le_two {a : ℂ} (ha : ‖a‖ ≤ 1) : ‖1 + a‖ ≤ 2 :=
  (norm_add_le 1 a).trans (by rw [norm_one]; linarith)

private lemma eq_one_of_norm_le_one_of_norm_one_add_eq_two {a : ℂ} (ha : ‖a‖ ≤ 1)
    (heq : ‖1 + a‖ = 2) : a = 1 := by
  have hsq_le : a.re ^ 2 + a.im ^ 2 ≤ 1 := by
    simp only [sq]
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg a) ha
  have h4 : (1 + a.re) ^ 2 + a.im ^ 2 = 4 := by
    have h := congrArg (· ^ 2) heq
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add] at h
    linarith [show (1 + a.re) * (1 + a.re) + a.im * a.im = (1 + a.re) ^ 2 + a.im ^ 2 by ring]
  have hre_ge : 1 ≤ a.re := by nlinarith
  have hre_le : a.re ≤ 1 := (Complex.re_le_norm a).trans ha
  have hre1 : a.re = 1 := le_antisymm hre_le hre_ge
  have him0 : a.im = 0 := by
    rw [hre1] at hsq_le
    nlinarith [sq_nonneg a.im]
  exact Complex.ext hre1 him0

private lemma exists_strict_peak_on_closure_symmetrizedBidisc {q₀ : ℂ × ℂ}
    (hq₀ : q₀ ∈ symmetrizedBidiscShilovBoundary) :
    ∃ (V : Set (ℂ × ℂ)) (g : ℂ × ℂ → ℂ),
      IsOpen V ∧ closure Complex.symmetrizedBidisc ⊆ V ∧ DifferentiableOn ℂ g V ∧
        ∀ q ∈ closure Complex.symmetrizedBidisc, q ≠ q₀ → ‖g q‖ < ‖g q₀‖ := by
  rw [mem_symmetrizedBidiscShilovBoundary_iff] at hq₀
  rcases hq₀ with ⟨z₁, z₂, hz₁, hz₂, rfl⟩
  by_cases hzz : z₁ = z₂
  · subst hzz
    have hz₁_conj : starRingEnd ℂ z₁ * z₁ = 1 := by simp [Complex.conj_mul', hz₁]
    let g : ℂ × ℂ → ℂ := fun q ↦ 2 + starRingEnd ℂ z₁ * q.1
    refine ⟨Set.univ, g, isOpen_univ, Set.subset_univ _,
      ((differentiable_const (2 : ℂ)).add
        ((differentiable_const _).mul differentiable_fst)).differentiableOn, ?_⟩
    intro q hq hne
    have hq₀_norm : ‖g (z₁ + z₁, z₁ * z₁)‖ = 4 := by
      dsimp only [g]
      rw [mul_add, hz₁_conj]
      norm_num
    rw [hq₀_norm]
    rw [closure_symmetrizedBidisc_eq] at hq
    rcases hq with ⟨⟨w₁, w₂⟩, ⟨hw₁, hw₂⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hw₁ hw₂
    have hw₁' : ‖starRingEnd ℂ z₁ * w₁‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_conj, hz₁, one_mul]
      exact hw₁
    have hw₂' : ‖starRingEnd ℂ z₁ * w₂‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_conj, hz₁, one_mul]
      exact hw₂
    have hg_split : g (Complex.symmetrizationMap (w₁, w₂)) =
        (1 + starRingEnd ℂ z₁ * w₁) + (1 + starRingEnd ℂ z₁ * w₂) := by
      simp only [g, Complex.symmetrizationMap_apply]
      ring
    have hle1 : ‖1 + starRingEnd ℂ z₁ * w₁‖ ≤ 2 := norm_one_add_le_two hw₁'
    have hle2 : ‖1 + starRingEnd ℂ z₁ * w₂‖ ≤ 2 := norm_one_add_le_two hw₂'
    have hle : ‖g (Complex.symmetrizationMap (w₁, w₂))‖ ≤ 4 := by
      rw [hg_split]
      exact (norm_add_le _ _).trans (by linarith)
    refine hle.lt_of_ne fun heq4 ↦ hne ?_
    have htri : 4 ≤ ‖1 + starRingEnd ℂ z₁ * w₁‖ + ‖1 + starRingEnd ℂ z₁ * w₂‖ := by
      rw [← heq4, hg_split]
      exact norm_add_le _ _
    have he₁ : starRingEnd ℂ z₁ * w₁ = 1 :=
      eq_one_of_norm_le_one_of_norm_one_add_eq_two hw₁' (by linarith)
    have he₂ : starRingEnd ℂ z₁ * w₂ = 1 :=
      eq_one_of_norm_le_one_of_norm_one_add_eq_two hw₂' (by linarith)
    have hz₁c : z₁ * starRingEnd ℂ z₁ = 1 := by
      rw [mul_comm]
      exact hz₁_conj
    have hw₁_eq : w₁ = z₁ := by
      simpa [← mul_assoc, hz₁c] using congrArg (z₁ * ·) he₁
    have hw₂_eq : w₂ = z₁ := by
      simpa [← mul_assoc, hz₁c] using congrArg (z₁ * ·) he₂
    simp [Complex.symmetrizationMap_apply, hw₁_eq, hw₂_eq]
  · let v : ℂ := Complex.sqrt (z₁ * z₂)
    have hv_sq : v ^ 2 = z₁ * z₂ := Complex.sq_sqrt (z₁ * z₂)
    have hv_norm : ‖v‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg v) zero_le_one).mp
        (by rw [← norm_pow, hv_sq, norm_mul, hz₁, hz₂, mul_one, one_pow])
    let u : ℂ := starRingEnd ℂ v
    have hu_norm : ‖u‖ = 1 := by simpa [u] using hv_norm
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
    have hu_sq : u ^ 2 * (z₁ * z₂) = 1 := by
      dsimp only [u]
      rw [← map_pow, hv_sq, Complex.conj_mul', norm_mul, hz₁, hz₂, mul_one]
      norm_num
    let ζ₁ : ℂ := u * z₁
    let ζ₂ : ℂ := u * z₂
    have hζ₁_norm : ‖ζ₁‖ = 1 := by rw [norm_mul, hu_norm, hz₁, mul_one]
    have hζ_prod : ζ₁ * ζ₂ = 1 := by
      dsimp only [ζ₁, ζ₂]
      calc
        (u * z₁) * (u * z₂) = u ^ 2 * (z₁ * z₂) := by ring
        _ = 1 := hu_sq
    have hζ₂_eq : ζ₂ = starRingEnd ℂ ζ₁ := by
      have h1 : starRingEnd ℂ ζ₁ * ζ₁ = 1 := by simp [Complex.conj_mul', hζ₁_norm]
      calc
        ζ₂ = (starRingEnd ℂ ζ₁ * ζ₁) * ζ₂ := by rw [h1, one_mul]
        _ = starRingEnd ℂ ζ₁ * (ζ₁ * ζ₂) := by ring
        _ = starRingEnd ℂ ζ₁ := by rw [hζ_prod, mul_one]
    have hζ_ne : ζ₁ ≠ ζ₂ := fun heq ↦ hzz (mul_left_cancel₀ hu_ne heq)
    have hζ_im_ne : ζ₁.im ≠ 0 := fun him0 ↦ hζ_ne <| by
      rw [hζ₂_eq]
      exact Complex.ext rfl (by simp [him0])
    let a : ℝ := ζ₁.re
    have ha_sq : a ^ 2 < 1 := by
      have hns : ζ₁.re ^ 2 + ζ₁.im ^ 2 = 1 := by
        simp only [sq]
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hζ₁_norm, one_pow]
      have him_pos : 0 < ζ₁.im ^ 2 := sq_pos_of_ne_zero hζ_im_ne
      dsimp only [a]
      linarith
    have h1a_nn : 0 ≤ 1 - a ^ 2 := by linarith
    have hsqrt_pos : 0 < Real.sqrt (1 - a ^ 2) := Real.sqrt_pos.mpr (by linarith)
    let r : ℝ := a / (1 + Real.sqrt (1 - a ^ 2))
    have hr_abs : |r| < 1 := by
      have ha_abs : |a| < 1 := abs_lt_of_sq_lt_sq' (by simpa using ha_sq) zero_le_one |>.2
      have hden_pos : 0 < 1 + Real.sqrt (1 - a ^ 2) := by linarith
      dsimp only [r]
      rw [abs_div, abs_of_pos hden_pos]
      exact (div_lt_one hden_pos).mpr (ha_abs.trans (by linarith))
    have hr_norm : ‖(r : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hr_abs
    have hra_id : (1 + r ^ 2) * a = 2 * r := by
      have hden : 1 + Real.sqrt (1 - a ^ 2) ≠ 0 := by linarith
      dsimp only [r]
      field_simp [hden]
      have hsq : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt h1a_nn
      linear_combination a * hsq
    let D_den : ℂ × ℂ → ℂ := fun q ↦ 1 - (r : ℂ) * q.1 + (r : ℂ) ^ 2 * q.2
    let V₀ : Set (ℂ × ℂ) := {q | D_den q ≠ 0}
    have hV₀_open : IsOpen V₀ := isOpen_ne.preimage (by unfold D_den; fun_prop)
    have hcl_V₀ : closure Complex.symmetrizedBidisc ⊆ V₀ := by
      intro q hq
      rw [closure_symmetrizedBidisc_eq] at hq
      rcases hq with ⟨⟨w₁, w₂⟩, ⟨hw₁, hw₂⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hw₁ hw₂
      have hfac : D_den (Complex.symmetrizationMap (w₁, w₂)) =
          (1 - (r : ℂ) * w₁) * (1 - (r : ℂ) * w₂) := by
        simp only [D_den, Complex.symmetrizationMap_apply]
        ring
      change D_den (Complex.symmetrizationMap (w₁, w₂)) ≠ 0
      rw [hfac]
      exact mul_ne_zero
        (by simpa [Complex.conj_ofReal] using
          TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw₁ hr_norm)
        (by simpa [Complex.conj_ofReal] using
          TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw₂ hr_norm)
    let S_map : ℂ × ℂ → ℂ :=
      fun q ↦ ((1 + (r : ℂ) ^ 2) * q.1 - 2 * (r : ℂ) * (1 + q.2)) / D_den q
    let P_map : ℂ × ℂ → ℂ :=
      fun q ↦ (q.2 - (r : ℂ) * q.1 + (r : ℂ) ^ 2) / D_den q
    let h : ℂ × ℂ → ℂ := fun q ↦ 3 - S_map q ^ 2 + 3 * P_map q
    have hh_diff : DifferentiableOn ℂ h V₀ := by
      intro q hq
      have hD : DifferentiableWithinAt ℂ D_den V₀ q := by
        unfold D_den
        fun_prop
      have hD_inv : DifferentiableWithinAt ℂ (fun x ↦ (D_den x)⁻¹) V₀ q :=
        (differentiableAt_inv hq).comp_differentiableWithinAt q hD
      have hS_num : DifferentiableWithinAt ℂ
          (fun x : ℂ × ℂ ↦ (1 + (r : ℂ) ^ 2) * x.1 - 2 * (r : ℂ) * (1 + x.2)) V₀ q := by
        fun_prop
      have hP_num : DifferentiableWithinAt ℂ
          (fun x : ℂ × ℂ ↦ x.2 - (r : ℂ) * x.1 + (r : ℂ) ^ 2) V₀ q := by
        fun_prop
      have hS : DifferentiableWithinAt ℂ S_map V₀ q :=
        (hS_num.mul hD_inv).congr (fun _ _ ↦ (div_eq_mul_inv _ _).symm)
          (div_eq_mul_inv _ _).symm
      have hP : DifferentiableWithinAt ℂ P_map V₀ q :=
        (hP_num.mul hD_inv).congr (fun _ _ ↦ (div_eq_mul_inv _ _).symm)
          (div_eq_mul_inv _ _).symm
      exact ((differentiableWithinAt_const (3 : ℂ)).sub (hS.pow 2)).add (hP.const_mul 3)
    let q₁ : ℂ × ℂ := ((2 * a : ℝ), (1 : ℂ))
    have hrot_q₀ : symmetrizedBidiscRot u (z₁ + z₂, z₁ * z₂) = q₁ := by
      have hsum : ζ₁ + ζ₂ = ((2 * a : ℝ) : ℂ) := by
        rw [hζ₂_eq]
        apply Complex.ext
        · simp [a]
          ring
        · simp
      calc
        symmetrizedBidiscRot u (z₁ + z₂, z₁ * z₂) = (ζ₁ + ζ₂, ζ₁ * ζ₂) := by
          simp only [symmetrizedBidiscRot_apply, ζ₁, ζ₂]
          apply Prod.ext
          · ring
          · ring
        _ = q₁ := by rw [hsum, hζ_prod]
    have hq₁_cl : q₁ ∈ closure Complex.symmetrizedBidisc := by
      rw [← hrot_q₀, closure_symmetrizedBidisc_eq]
      refine ⟨(ζ₁, ζ₂), ⟨?_, ?_⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, hζ₁_norm]
      · rw [Metric.mem_closedBall, dist_zero_right, hζ₂_eq, Complex.norm_conj, hζ₁_norm]
      · simp only [Complex.symmetrizationMap_apply, symmetrizedBidiscRot_apply, ζ₁, ζ₂]
        apply Prod.ext
        · ring
        · ring
    have hSq₁ : S_map q₁ = 0 := by
      have hra_c : (1 + (r : ℂ) ^ 2) * ((2 * a : ℝ) : ℂ) - 2 * (r : ℂ) * (1 + 1) = 0 := by
        have hc : ((1 + r ^ 2 : ℝ) : ℂ) * ((2 * a : ℝ) : ℂ) - 4 * (r : ℂ) = 0 := by
          exact_mod_cast (by linear_combination 2 * hra_id : (1 + r ^ 2) * (2 * a) - 4 * r = 0)
        push_cast at hc ⊢
        linear_combination hc
      simp only [S_map, q₁, hra_c, zero_div]
    have hPq₁ : P_map q₁ = 1 := by
      have hden_q₁ : D_den q₁ ≠ 0 := hcl_V₀ hq₁_cl
      dsimp only [P_map]
      rw [div_eq_iff hden_q₁, one_mul]
      simp only [D_den, q₁]
      ring
    have hhq₁ : ‖h q₁‖ = 6 := by
      dsimp only [h]
      rw [hSq₁, hPq₁]
      norm_num
    have hh_peak : ∀ q ∈ closure Complex.symmetrizedBidisc, q ≠ q₁ → ‖h q‖ < 6 := by
      intro q hq hne
      have hq_cl := hq
      rw [closure_symmetrizedBidisc_eq] at hq
      rcases hq with ⟨⟨w₁, w₂⟩, ⟨hw₁, hw₂⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hw₁ hw₂
      let m : ℂ → ℂ := fun w ↦ (w - (r : ℂ)) / (1 - (r : ℂ) * w)
      have hm_den (w : ℂ) (hw : ‖w‖ ≤ 1) : 1 - (r : ℂ) * w ≠ 0 := by
        simpa [Complex.conj_ofReal] using
          TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw hr_norm
      have hm_norm (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖m w‖ ≤ 1 := by
        have hsq := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub w (r : ℂ)
        rw [Complex.conj_ofReal] at hsq
        have hnn : 0 ≤ (1 - ‖w‖ ^ 2) * (1 - ‖(r : ℂ)‖ ^ 2) :=
          mul_nonneg (by nlinarith [norm_nonneg w]) (by nlinarith [norm_nonneg (r : ℂ)])
        have hle : ‖w - (r : ℂ)‖ ≤ ‖1 - (r : ℂ) * w‖ :=
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
        dsimp only [m]
        rw [norm_div]
        exact (div_le_one (norm_pos_iff.mpr (hm_den w hw))).mpr hle
      have hd1 := hm_den w₁ hw₁
      have hd2 := hm_den w₂ hw₂
      have hD_fac : D_den (Complex.symmetrizationMap (w₁, w₂)) =
          (1 - (r : ℂ) * w₁) * (1 - (r : ℂ) * w₂) := by
        simp only [D_den, Complex.symmetrizationMap_apply]
        ring
      have hS_eq : S_map (Complex.symmetrizationMap (w₁, w₂)) = m w₁ + m w₂ := by
        dsimp only [S_map, m]
        rw [hD_fac, Complex.symmetrizationMap_apply]
        field_simp [hd1, hd2]
        ring
      have hP_eq : P_map (Complex.symmetrizationMap (w₁, w₂)) = m w₁ * m w₂ := by
        dsimp only [P_map, m]
        rw [hD_fac, Complex.symmetrizationMap_apply]
        field_simp [hd1, hd2]
        ring
      have hh_split : h (Complex.symmetrizationMap (w₁, w₂)) =
          (1 + m w₁ * m w₂) + (1 + -(m w₁ ^ 2)) + (1 + -(m w₂ ^ 2)) := by
        dsimp only [h]
        rw [hS_eq, hP_eq]
        ring
      have hn1 : ‖m w₁ * m w₂‖ ≤ 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hm_norm w₂ hw₂)).trans (hm_norm w₁ hw₁)
      have hn2 : ‖-(m w₁ ^ 2)‖ ≤ 1 := by
        rw [norm_neg, norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (hm_norm w₁ hw₁)
      have hn3 : ‖-(m w₂ ^ 2)‖ ≤ 1 := by
        rw [norm_neg, norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (hm_norm w₂ hw₂)
      have hb1 : ‖1 + m w₁ * m w₂‖ ≤ 2 := norm_one_add_le_two hn1
      have hb2 : ‖1 + -(m w₁ ^ 2)‖ ≤ 2 := norm_one_add_le_two hn2
      have hb3 : ‖1 + -(m w₂ ^ 2)‖ ≤ 2 := norm_one_add_le_two hn3
      have htri_all : ‖h (Complex.symmetrizationMap (w₁, w₂))‖ ≤
          ‖1 + m w₁ * m w₂‖ + ‖1 + -(m w₁ ^ 2)‖ + ‖1 + -(m w₂ ^ 2)‖ := by
        rw [hh_split]
        exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      have hle6 : ‖h (Complex.symmetrizationMap (w₁, w₂))‖ ≤ 6 := htri_all.trans (by linarith)
      refine hle6.lt_of_ne fun heq6 ↦ hne ?_
      have htri : 6 ≤ ‖1 + m w₁ * m w₂‖ + ‖1 + -(m w₁ ^ 2)‖ + ‖1 + -(m w₂ ^ 2)‖ := by
        rwa [← heq6]
      have he_prod : m w₁ * m w₂ = 1 :=
        eq_one_of_norm_le_one_of_norm_one_add_eq_two hn1 (by linarith)
      have he_sq1 : -(m w₁ ^ 2) = 1 :=
        eq_one_of_norm_le_one_of_norm_one_add_eq_two hn2 (by linarith)
      have hm1_ne : m w₁ ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul] at he_prod
        exact zero_ne_one he_prod
      have hm2_neg : m w₂ = -m w₁ := by
        apply mul_left_cancel₀ hm1_ne
        calc
          m w₁ * m w₂ = 1 := he_prod
          _ = -(m w₁ ^ 2) := he_sq1.symm
          _ = m w₁ * (-m w₁) := by ring
      have hS0 : S_map (Complex.symmetrizationMap (w₁, w₂)) = 0 := by
        rw [hS_eq, hm2_neg, add_neg_cancel]
      have hP1 : P_map (Complex.symmetrizationMap (w₁, w₂)) = 1 := by
        rw [hP_eq, he_prod]
      set q' := Complex.symmetrizationMap (w₁, w₂)
      have hden_q' : D_den q' ≠ 0 := hcl_V₀ hq_cl
      have hP_lin : q'.2 - (r : ℂ) * q'.1 + (r : ℂ) ^ 2 = 1 - (r : ℂ) * q'.1 + (r : ℂ) ^ 2 * q'.2 :=
        (div_eq_one_iff_eq hden_q').mp hP1
      have h1r2_ne : (1 : ℂ) - (r : ℂ) ^ 2 ≠ 0 := by
        have hr2_lt : r ^ 2 < 1 := by
          have := sq_lt_sq.mpr (by simpa using hr_abs : |r| < |1|)
          linarith
        exact_mod_cast (sub_pos.mpr hr2_lt).ne'
      have hq'2 : q'.2 = 1 := sub_eq_zero.mp <|
        (mul_eq_zero.mp (by linear_combination hP_lin :
          (1 - (r : ℂ) ^ 2) * (q'.2 - 1) = 0)).resolve_left h1r2_ne
      have hS_num : (1 + (r : ℂ) ^ 2) * q'.1 - 2 * (r : ℂ) * (1 + q'.2) = 0 :=
        (div_eq_zero_iff.mp hS0).resolve_right hden_q'
      rw [hq'2] at hS_num
      have h1_add_r2_ne : (1 : ℂ) + (r : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast (by positivity : (1 : ℝ) + r ^ 2 ≠ 0)
      have hra_c : (1 + (r : ℂ) ^ 2) * ((2 * a : ℝ) : ℂ) = 4 * (r : ℂ) := by
        exact_mod_cast (by linear_combination 2 * hra_id : (1 + r ^ 2) * (2 * a) = 4 * r)
      have hq'1 : q'.1 = ((2 * a : ℝ) : ℂ) := sub_eq_zero.mp <|
        (mul_eq_zero.mp (by linear_combination hS_num - hra_c :
          (1 + (r : ℂ) ^ 2) * (q'.1 - ((2 * a : ℝ) : ℂ)) = 0)).resolve_left h1_add_r2_ne
      exact Prod.ext hq'1 hq'2
    let V : Set (ℂ × ℂ) := symmetrizedBidiscRot u ⁻¹' V₀
    let g : ℂ × ℂ → ℂ := h ∘ symmetrizedBidiscRot u
    have hrot_cont : Continuous (symmetrizedBidiscRot u) :=
      (symmetrizedBidiscRotCLE u hu_ne).continuous
    have hrot_diff : Differentiable ℂ (symmetrizedBidiscRot u) :=
      (symmetrizedBidiscRotCLE u hu_ne).differentiable
    have hrot_cl : Set.MapsTo (symmetrizedBidiscRot u)
        (closure Complex.symmetrizedBidisc) (closure Complex.symmetrizedBidisc) := by
      intro q hq
      have himg := (symmetrizedBidiscRotCLE u hu_ne).toHomeomorph.image_closure
        Complex.symmetrizedBidisc
      change symmetrizedBidiscRot u '' closure Complex.symmetrizedBidisc =
        closure (symmetrizedBidiscRot u '' Complex.symmetrizedBidisc) at himg
      rw [image_symmetrizedBidiscRot hu_norm] at himg
      rw [← himg]
      exact Set.mem_image_of_mem _ hq
    refine ⟨V, g, hV₀_open.preimage hrot_cont,
      fun q hq ↦ hcl_V₀ (hrot_cl hq),
      hh_diff.comp hrot_diff.differentiableOn fun _ hq ↦ hq,
      fun q hq hne ↦ ?_⟩
    dsimp only [g, Function.comp_apply]
    rw [hrot_q₀, hhq₁]
    refine hh_peak (symmetrizedBidiscRot u q) (hrot_cl hq) fun heq ↦ hne ?_
    rw [← hrot_q₀] at heq
    exact (symmetrizedBidiscRotCLE u hu_ne).injective heq

/-- **Equivalence between `symmetrizedBidiscShilovBoundary` and `PaperLib`'s intrinsic analytic
Shilov boundary `Complex.shilovBoundary`** (`main.tex`, Section 3, line 400): under
`finTwoEquivProd : (Fin 2 → ℂ) ≃L[ℂ] (ℂ × ℂ)`, the intrinsic Shilov boundary of
`closure Complex.symmetrizedBidisc` is `symmetrizedBidiscShilovBoundary`. -/
theorem shilovBoundary_closure_symmetrizedBidisc :
    finTwoEquivProd ''
        Complex.shilovBoundary (finTwoEquivProd.symm '' closure Complex.symmetrizedBidisc) =
      symmetrizedBidiscShilovBoundary := by
  let X : Set (Fin 2 → ℂ) := finTwoEquivProd.symm '' closure Complex.symmetrizedBidisc
  let K₀ : Set (Fin 2 → ℂ) := finTwoEquivProd.symm '' symmetrizedBidiscShilovBoundary
  suffices hsh : Complex.shilovBoundary X = K₀ by
    change finTwoEquivProd '' Complex.shilovBoundary X = symmetrizedBidiscShilovBoundary
    rw [hsh, ← Set.image_comp]
    ext q
    simp [Function.comp_apply]
  have hsym_cont : Continuous Complex.symmetrizationMap := by
    rw [show Complex.symmetrizationMap = fun z : ℂ × ℂ ↦ (z.1 + z.2, z.1 * z.2) from
      funext Complex.symmetrizationMap_def]
    fun_prop
  have hK₀_compact : IsCompact K₀ :=
    (((isCompact_sphere (0 : ℂ) 1).prod (isCompact_sphere (0 : ℂ) 1)).image hsym_cont).image
      finTwoEquivProd.symm.continuous
  have hK₀_sub : K₀ ⊆ X :=
    Set.image_mono fun w hw ↦
      frontier_subset_closure (symmetrizedBidiscShilovBoundary_subset_frontier hw)
  have hK₀_an : Complex.IsAnalyticBoundary X K₀ := by
    rw [Complex.isAnalyticBoundary_iff]
    refine ⟨hK₀_compact, hK₀_sub, fun U f hU_open hXU hf_diff x hx ↦ ?_⟩
    let σ : (Fin 2 → ℂ) → (Fin 2 → ℂ) :=
      fun w ↦ finTwoEquivProd.symm (Complex.symmetrizationMap (finTwoEquivProd w))
    have hσ_diff : Differentiable ℂ σ := by
      have heq : σ = fun w : Fin 2 → ℂ ↦ ![w 0 + w 1, w 0 * w 1] := by
        ext w i
        fin_cases i
        · simp [σ, Complex.symmetrizationMap_apply]
        · simp [σ, Complex.symmetrizationMap_apply]
      rw [heq, differentiable_pi]
      intro i
      fin_cases i
      · exact (differentiable_apply 0).add (differentiable_apply 1)
      · exact (differentiable_apply 0).mul (differentiable_apply 1)
    have hcl_maps : Metric.closedBall (0 : Fin 2 → ℂ) 1 ⊆ σ ⁻¹' U := by
      intro w hw
      refine hXU ⟨Complex.symmetrizationMap (finTwoEquivProd w), ?_, rfl⟩
      rw [closure_symmetrizedBidisc_eq]
      refine ⟨finTwoEquivProd w, ⟨?_, ?_⟩, rfl⟩
      · rw [Metric.mem_closedBall, dist_zero_right] at hw ⊢
        exact (norm_le_pi_norm w 0).trans hw
      · rw [Metric.mem_closedBall, dist_zero_right] at hw ⊢
        exact (norm_le_pi_norm w 1).trans hw
    have hpre_open : IsOpen (σ ⁻¹' U) := hU_open.preimage hσ_diff.continuous
    have hfσ_diff : DifferentiableOn ℂ (f ∘ σ) (σ ⁻¹' U) :=
      hf_diff.comp hσ_diff.differentiableOn fun _ hw ↦ hw
    rcases hx with ⟨q, hq_cl, rfl⟩
    rw [closure_symmetrizedBidisc_eq] at hq_cl
    rcases hq_cl with ⟨⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hz₁ hz₂
    let w₀ : Fin 2 → ℂ := ![z₁, z₂]
    have hw₀_cl : w₀ ∈ Metric.closedBall (0 : Fin 2 → ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      fin_cases i
      · exact hz₁
      · exact hz₂
    have hσw₀ : σ w₀ = finTwoEquivProd.symm (Complex.symmetrizationMap (z₁, z₂)) := by
      simp [σ, w₀]
    have htorus := (Complex.isAnalyticBoundary_iff.mp
      (Complex.isAnalyticBoundary_closedBall_pi_sphere (ι := Fin 2))).2.2
      (σ ⁻¹' U) (f ∘ σ) hpre_open hcl_maps hfσ_diff w₀ hw₀_cl
    obtain ⟨u, hu_pi, hnorm_le⟩ := htorus
    refine ⟨σ u, ⟨Complex.symmetrizationMap (finTwoEquivProd u), ?_, rfl⟩, ?_⟩
    · exact ⟨finTwoEquivProd u, ⟨hu_pi 0 (Set.mem_univ 0), hu_pi 1 (Set.mem_univ 1)⟩, rfl⟩
    · simpa [Function.comp_apply, hσw₀] using hnorm_le
  refine Subset.antisymm (Complex.shilovBoundary_subset_of_isAnalyticBoundary hK₀_an) ?_
  rintro _ ⟨q₀, hq₀, rfl⟩
  rw [Complex.mem_shilovBoundary_iff]
  intro K hK
  obtain ⟨hK_compact, hKX, hK_max⟩ := Complex.isAnalyticBoundary_iff.mp hK
  obtain ⟨V, g, hV_open, hcl_V, hg_diff, hg_peak⟩ :=
    exists_strict_peak_on_closure_symmetrizedBidisc hq₀
  let U : Set (Fin 2 → ℂ) := finTwoEquivProd ⁻¹' V
  have hU_open : IsOpen U := hV_open.preimage finTwoEquivProd.continuous
  have hXU : X ⊆ U := by
    rintro _ ⟨q, hq, rfl⟩
    change finTwoEquivProd (finTwoEquivProd.symm q) ∈ V
    rw [finTwoEquivProd.apply_symm_apply]
    exact hcl_V hq
  have hgf_diff : DifferentiableOn ℂ (g ∘ finTwoEquivProd) U :=
    hg_diff.comp finTwoEquivProd.differentiable.differentiableOn fun _ hw ↦ hw
  have hq₀_X : finTwoEquivProd.symm q₀ ∈ X :=
    ⟨q₀, frontier_subset_closure (symmetrizedBidiscShilovBoundary_subset_frontier hq₀), rfl⟩
  obtain ⟨v, hvK, hv_ge⟩ := hK_max U (g ∘ finTwoEquivProd) hU_open hXU hgf_diff
    (finTwoEquivProd.symm q₀) hq₀_X
  simp only [Function.comp_apply, finTwoEquivProd.apply_symm_apply] at hv_ge
  rcases hKX hvK with ⟨q, hq_cl, rfl⟩
  rw [finTwoEquivProd.apply_symm_apply] at hv_ge
  have hqq₀ : q = q₀ := by
    by_contra hne
    exact (hg_peak q hq_cl hne).not_ge hv_ge
  rwa [← hqq₀]

private lemma mem_shilov_of_norm_snd_eq_one_of_symm {s p : ℂ}
    (hp : ‖p‖ = 1) (hs : ‖s‖ ≤ 2) (hsym : s - starRingEnd ℂ s * p = 0) :
    (s, p) ∈ symmetrizedBidiscShilovBoundary := by
  let u : ℂ := Complex.sqrt p
  have hu_sq : u ^ 2 = p := Complex.sq_sqrt p
  have hu_norm : ‖u‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp (by rw [← norm_pow, hu_sq, hp, one_pow])
  have huc : u * starRingEnd ℂ u = 1 := by simp [Complex.mul_conj', hu_norm]
  have hcu : starRingEnd ℂ u * u = 1 := by simp [Complex.conj_mul', hu_norm]
  let w : ℂ := starRingEnd ℂ u * s
  have hw_conj : starRingEnd ℂ w = w := by
    dsimp only [w]
    rw [map_mul, starRingEnd_self_apply]
    have hs_eq : s = starRingEnd ℂ s * (u ^ 2) := by
      rw [hu_sq]
      exact sub_eq_zero.mp hsym
    calc
      u * starRingEnd ℂ s = (starRingEnd ℂ u * u) * (u * starRingEnd ℂ s) := by rw [hcu, one_mul]
      _ = starRingEnd ℂ u * (starRingEnd ℂ s * u ^ 2) := by ring
      _ = starRingEnd ℂ u * s := by rw [← hs_eq]
  have hw_im : w.im = 0 := by
    have him := congrArg Complex.im hw_conj
    simp only [Complex.conj_im] at him
    linarith
  have hw_eq : w = (w.re : ℂ) := Complex.ext rfl hw_im
  have hw_abs : |w.re| ≤ 2 := by
    have hn : ‖w‖ = |w.re| := by
      calc
        ‖w‖ = ‖(w.re : ℂ)‖ := congrArg norm hw_eq
        _ = |w.re| := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [← hn]
    dsimp only [w]
    rw [norm_mul, Complex.norm_conj, hu_norm, one_mul]
    exact hs
  let x : ℝ := w.re / 2
  have hx_sq : 0 ≤ 1 - x ^ 2 := by
    have hx_le : |x| ≤ 1 := by
      dsimp only [x]
      rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      linarith
    have hsq := sq_le_sq.mpr (by simpa using hx_le : |x| ≤ |1|)
    linarith
  let y : ℝ := Real.sqrt (1 - x ^ 2)
  let ζ₁ : ℂ := ⟨x, y⟩
  let ζ₂ : ℂ := ⟨x, -y⟩
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    dsimp only [y]
    rw [Real.sq_sqrt hx_sq]
    ring
  have hζ₁_norm : ‖ζ₁‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg ζ₁) zero_le_one).mp ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    linarith [show x * x + y * y = x ^ 2 + y ^ 2 by ring]
  have hζ₂_norm : ‖ζ₂‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg ζ₂) zero_le_one).mp ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    linarith [show x * x + (-y) * (-y) = x ^ 2 + y ^ 2 by ring]
  have hζ_sum : ζ₁ + ζ₂ = w := by
    rw [hw_eq]
    apply Complex.ext
    · simp [ζ₁, ζ₂, x]
    · simp [ζ₁, ζ₂]
  have hζ_prod : ζ₁ * ζ₂ = 1 := by
    apply Complex.ext
    · simp only [ζ₁, ζ₂, Complex.mul_re, Complex.one_re]
      linarith [show x * x - y * (-y) = x ^ 2 + y ^ 2 by ring]
    · simp only [ζ₁, ζ₂, Complex.mul_im, Complex.one_im]
      ring
  rw [mem_symmetrizedBidiscShilovBoundary_iff]
  refine ⟨u * ζ₁, u * ζ₂, by rw [norm_mul, hu_norm, hζ₁_norm, mul_one],
    by rw [norm_mul, hu_norm, hζ₂_norm, mul_one], ?_⟩
  apply Prod.ext
  · calc
      u * ζ₁ + u * ζ₂ = u * (ζ₁ + ζ₂) := (mul_add _ _ _).symm
      _ = u * w := by rw [hζ_sum]
      _ = (u * starRingEnd ℂ u) * s := by
        dsimp only [w]
        ring
      _ = s := by rw [huc, one_mul]
  · calc
      (u * ζ₁) * (u * ζ₂) = u ^ 2 * (ζ₁ * ζ₂) := by ring
      _ = p := by rw [hu_sq, hζ_prod, mul_one]

/-- The boundary trace of `flatGeodesic β` (`β ∈ Metric.ball (0 : ℂ) 1`) on `‖z‖ = 1` lies in
`symmetrizedBidiscShilovBoundary`. -/
theorem flatGeodesic_mem_shilov {β z : ℂ} (hβ : β ∈ Metric.ball (0 : ℂ) 1) (hz : ‖z‖ = 1) :
    flatGeodesic β z ∈ symmetrizedBidiscShilovBoundary := by
  have hβ_lt : ‖β‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hβ
  have hzc : starRingEnd ℂ z * z = 1 := by simp [Complex.conj_mul', hz]
  refine mem_shilov_of_norm_snd_eq_one_of_symm hz ?_ ?_
  · calc
      ‖β + starRingEnd ℂ β * z‖ ≤ ‖β‖ + ‖starRingEnd ℂ β * z‖ := norm_add_le _ _
      _ = ‖β‖ + ‖β‖ := by rw [norm_mul, Complex.norm_conj, hz, mul_one]
      _ ≤ 2 := by linarith
  · simp only [map_add, map_mul, starRingEnd_self_apply]
    calc
      β + starRingEnd ℂ β * z - (starRingEnd ℂ β + β * starRingEnd ℂ z) * z
        = β * (1 - starRingEnd ℂ z * z) := by ring
      _ = 0 := by rw [hzc, sub_self, mul_zero]

/-- The boundary trace of `geodesicFt t` (`t ∈ Ioo 0 1`) on `‖z‖ = 1` lies in
`symmetrizedBidiscShilovBoundary`. -/
theorem geodesicFt_mem_shilov {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ = 1) :
    geodesicFt t z ∈ symmetrizedBidiscShilovBoundary := by
  have ht_norm : ‖(t : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact ht.2
  have hd_ne : 1 - (t : ℂ) * z ≠ 0 := by
    simpa [Complex.conj_ofReal] using
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz.le ht_norm
  have hden_c : starRingEnd ℂ (1 - (t : ℂ) * z) ≠ 0 :=
    fun h0 ↦ hd_ne (by simpa using congrArg (starRingEnd ℂ) h0)
  have hp_norm : ‖(geodesicFt t z).2‖ = 1 := by
    simp only [geodesicFt_apply, norm_div, norm_mul, hz, one_mul]
    have hsq := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z (t : ℂ)
    rw [Complex.conj_ofReal, hz, one_pow, sub_self, zero_mul] at hsq
    have heq : ‖z - (t : ℂ)‖ = ‖1 - (t : ℂ) * z‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
    rw [heq, div_self (norm_ne_zero_iff.mpr hd_ne)]
  have hs_le : ‖(geodesicFt t z).1‖ ≤ 2 := by
    have hcont_at : ContinuousAt (fun r : ℝ ↦ geodesicFt t ((r : ℂ) * z)) 1 := by
      have hd_one : 1 - (t : ℂ) * (((1 : ℝ) : ℂ) * z) ≠ 0 := by simpa using hd_ne
      have hc1 : ContinuousAt (fun r : ℝ ↦ 2 * ((r : ℂ) * z) * (1 - (t : ℂ))) 1 :=
        (by fun_prop : Continuous _).continuousAt
      have hc2 : ContinuousAt (fun r : ℝ ↦ ((r : ℂ) * z) * ((r : ℂ) * z - (t : ℂ))) 1 :=
        (by fun_prop : Continuous _).continuousAt
      have hcd : ContinuousAt (fun r : ℝ ↦ 1 - (t : ℂ) * ((r : ℂ) * z)) 1 :=
        (by fun_prop : Continuous _).continuousAt
      exact (hc1.div hcd hd_one).prodMk (hc2.div hcd hd_one)
    have htend : Tendsto (fun r : ℝ ↦ geodesicFt t ((r : ℂ) * z))
        (𝓝[<] (1 : ℝ)) (𝓝 (geodesicFt t z)) := by
      simpa using hcont_at.tendsto.mono_left nhdsWithin_le_nhds
    have hcl : geodesicFt t z ∈ closure Complex.symmetrizedBidisc := by
      refine mem_closure_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      refine geodesicFt_mapsTo ht ?_
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, hz, mul_one]
      exact hr1
    rw [closure_symmetrizedBidisc_eq] at hcl
    rcases hcl with ⟨⟨w₁, w₂⟩, ⟨hw₁, hw₂⟩, heq⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hw₁ hw₂
    have hfst : (geodesicFt t z).1 = w₁ + w₂ := congrArg Prod.fst heq.symm
    rw [hfst]
    exact (norm_add_le w₁ w₂).trans (by linarith)
  have hsym : (geodesicFt t z).1 - starRingEnd ℂ (geodesicFt t z).1 * (geodesicFt t z).2 = 0 := by
    have hzc : starRingEnd ℂ z * z = 1 := by simp [Complex.conj_mul', hz]
    have hd_ne' : 1 - z * (t : ℂ) ≠ 0 := by rwa [mul_comm]
    have hden_c2 : 1 - (t : ℂ) * starRingEnd ℂ z ≠ 0 := by
      simpa [Complex.conj_ofReal] using hden_c
    have hden_c2' : 1 - starRingEnd ℂ z * (t : ℂ) ≠ 0 := by rwa [mul_comm]
    simp only [geodesicFt_apply, map_div₀, map_mul, map_sub, map_one, map_ofNat,
      Complex.conj_ofReal]
    field_simp [hd_ne, hd_ne', hden_c2, hden_c2']
    linear_combination -2 * (1 - (t : ℂ)) * z * hzc
  exact mem_shilov_of_norm_snd_eq_one_of_symm hp_norm hs_le hsym

end ShilovBridge

end

end Papers.arxiv_2409_10700
