module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Saha, Amit Kumar Pal, Soumon Roy,
   "Further Investigations on Weighted Value Sharing and Uniqueness of Meromorphic Functions",
   arXiv:2403.17033, https://arxiv.org/abs/2403.17033. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17033.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Papers.arxiv_2403_17033.LogDerivSmall

/-!
# Möbius Integration of `H = 0` and Value-Divisor Transfer

This module formalizes under standard Lean axioms the analytic-algebraic integration of
`auxH f g =ᶠ[Filter.codiscrete ℂ] 0` into a non-degenerate Möbius transformation
`f = (A g + B) / (C g + D)` (`A D - B C ≠ 0`), the resulting Nevanlinna characteristic growth
equivalence `T(r, f) = T(r, g) + O(1)` and small-error invariance, reduction helpers for the
joint characteristic bound `3 T(r) ≤ ...`, exact `valueDivisor` and `truncatedLogCounting`
preimage-transfer identities for poles and finite values under Möbius transformations, and the
Picard exceptional-value ("evP") dichotomy at `1` under IM value sharing.

## Main declarations

* `Papers.«arxiv-2403.17033».exists_moebius_of_auxH_eq_zero`: if `f` and `g` are meromorphic on `ℂ`
  and not codiscretely constant, and `auxH f g =ᶠ[Filter.codiscrete ℂ] 0`, then there exist
  `A B C D : ℂ` with `A * D - B * C ≠ 0`, `C * g z + D ≠ 0` on `Filter.codiscrete ℂ`, and
  `f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)`.
* `Papers.«arxiv-2403.17033».meromorphic_of_moebius`,
  `Papers.«arxiv-2403.17033».moebius_inv_codiscrete`,
  `Papers.«arxiv-2403.17033».not_exists_const_of_moebius`: meromorphy, inverse Möbius relation, and
  codiscrete non-constancy preserved under non-degenerate Möbius transformations.
* `Papers.«arxiv-2403.17033».isBigO_characteristic_sub_of_moebius`,
  `Papers.«arxiv-2403.17033».isSmallQuantity_iff_of_moebius`: `T(r, f) - T(r, g) = O(1)` and
  `IsSmallQuantity f S ↔ IsSmallQuantity g S` under a Möbius relation.
* `Papers.«arxiv-2403.17033».exists_maxCharacteristic_bound_of_characteristic_f_le`,
  `Papers.«arxiv-2403.17033».exists_maxCharacteristic_bound_of_characteristic_g_le`,
  `Papers.«arxiv-2403.17033».case_i_of_truncated_f_bound`,
  `Papers.«arxiv-2403.17033».case_i_of_truncated_g_bound`,
  `Papers.«arxiv-2403.17033».case_i_of_fifth_value_f`,
  `Papers.«arxiv-2403.17033».case_i_of_fifth_value_g`: deduction of the `3 * maxCharacteristic f g`
  weight-two counting inequality from truncated counting bounds on `T(r, f)` or `T(r, g)`.
* `Papers.«arxiv-2403.17033».valueDivisor_top_of_moebius_ne_zero`,
  `Papers.«arxiv-2403.17033».valueDivisor_top_of_moebius_eq_zero`,
  `Papers.«arxiv-2403.17033».valueDivisor_div_of_moebius`,
  `Papers.«arxiv-2403.17033».valueDivisor_coe_of_moebius_sub_eq_zero`,
  `Papers.«arxiv-2403.17033».valueDivisor_coe_of_moebius_sub_ne_zero`,
  `Papers.«arxiv-2403.17033».valueDivisor_zero_of_moebius_ne_zero`,
  `Papers.«arxiv-2403.17033».valueDivisor_zero_of_moebius_eq_zero`,
  `Papers.«arxiv-2403.17033».valueDivisor_div_const_of_moebius`: exact pole and finite-value
  `valueDivisor` (and `truncatedLogCounting`) transfer under Möbius transformations.
* `Papers.«arxiv-2403.17033».add_eq_of_pos_valueDivisor_one_of_moebius`,
  `Papers.«arxiv-2403.17033».valueDivisor_one_eq_zero_or_add_eq_of_moebius`: Picard exceptional
  value dichotomy at `1` under `SharesIM f g 1`, forcing either `valueDivisor f 1 = 0` or
  `A + B = C + D ≠ 0`.

## Source correspondence

* `main.tex` (`arXiv:2403.17033v1`), Section 4:
  - `main.tex:236–240`: integration of `H = 0` to `f = (A g + B) / (C g + D)` with `A D - B C ≠ 0`
    (`exists_moebius_of_auxH_eq_zero`).
  - `main.tex:242–244`: `T(r, f) = T(r, g) + O(1)` (`isBigO_characteristic_sub_of_moebius`,
    `isSmallQuantity_iff_of_moebius`) and conversion of `3 T(r, f)` / `3 T(r, g)` truncated
    counting bounds into Case `(i)` (`case_i_of_truncated_f_bound`, `case_i_of_truncated_g_bound`).
  - `main.tex:245–457`: pole/value preimage counting transfers and the Picard exceptional-value
    dichotomy at `1` across Cases 1 and 2 (`valueDivisor_*_of_moebius*`,
    `truncatedLogCounting_*_of_moebius*`, `valueDivisor_one_eq_zero_or_add_eq_of_moebius`).
-/

public section

open Asymptotics Filter MeasureTheory MeromorphicOn Metric Real Set Topology

namespace Papers.arxiv_2403_17033

/-! ### Section 1: Integrating `auxH f g =ᶠ[codiscrete ℂ] 0` to a Möbius Transformation -/

private lemma exists_of_eventually_codiscrete {P : ℂ → Prop}
    (h : ∀ᶠ z : ℂ in Filter.codiscrete ℂ, P z) : ∃ z : ℂ, P z :=
  Filter.Eventually.exists (mem_codiscrete_iff_forall_mem_nhdsNE.mp h 0)

/-- For a meromorphic function `g : ℂ → ℂ` that is not codiscretely constant and constants
`C D : ℂ` not both zero, `C * g z + D ≠ 0` on a codiscrete subset of `ℂ`. -/
theorem eventually_moebius_denom_ne_zero {g : ℂ → ℂ}
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    {C D : ℂ} (hCD : C ≠ 0 ∨ D ≠ 0) :
    ∀ᶠ z : ℂ in Filter.codiscrete ℂ, C * g z + D ≠ 0 := by
  by_cases hC : C = 0
  · have hD : D ≠ 0 := hCD.resolve_left (not_not.mpr hC)
    exact Eventually.of_forall fun z ↦ by simp [hC, hD]
  · filter_upwards [eventually_ne_const_codiscrete hg hg_nc (-D / C)] with z hz h0
    apply hz
    rw [eq_div_iff hC]
    linear_combination h0

/-- **Integration of `auxH f g =ᶠ[codiscrete ℂ] 0` to a Möbius transformation.**
If `f` and `g` are meromorphic on `ℂ` and neither is codiscretely constant, and Lahiri's auxiliary
function `auxH f g` vanishes on a codiscrete subset of `ℂ`, then `f` is codiscretely a
non-degenerate Möbius transformation `(A * g + B) / (C * g + D)` of `g` (`A * D - B * C ≠ 0`). -/
theorem exists_moebius_of_auxH_eq_zero {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hH : auxH f g =ᶠ[Filter.codiscrete ℂ] 0) :
    ∃ A B C D : ℂ, A * D - B * C ≠ 0 ∧
      (∀ᶠ z : ℂ in Filter.codiscrete ℂ, C * g z + D ≠ 0) ∧
      f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D) := by
  let ψ : ℂ → ℂ := fun z ↦ (deriv f z * (g z - 1) ^ 2) / (deriv g z * (f z - 1) ^ 2)
  have hψ_mero : Meromorphic ψ := by
    dsimp only [ψ]
    fun_prop
  have hf_an : ∀ᶠ z : ℂ in Filter.codiscrete ℂ, AnalyticAt ℂ f z :=
    (hf.meromorphicOn (s := Set.univ)).analyticAt_mem_codiscreteWithin
  have hg_an : ∀ᶠ z : ℂ in Filter.codiscrete ℂ, AnalyticAt ℂ g z :=
    (hg.meromorphicOn (s := Set.univ)).analyticAt_mem_codiscreteWithin
  have hdf_ne : ∀ᶠ z : ℂ in Filter.codiscrete ℂ, deriv f z ≠ 0 :=
    eventually_deriv_ne_zero_codiscrete hf hf_nc
  have hdg_ne : ∀ᶠ z : ℂ in Filter.codiscrete ℂ, deriv g z ≠ 0 :=
    eventually_deriv_ne_zero_codiscrete hg hg_nc
  have hf1_ne : ∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z ≠ 1 :=
    eventually_ne_const_codiscrete hf hf_nc 1
  have hg1_ne : ∀ᶠ z : ℂ in Filter.codiscrete ℂ, g z ≠ 1 :=
    eventually_ne_const_codiscrete hg hg_nc 1
  have hdψ_zero : deriv ψ =ᶠ[Filter.codiscrete ℂ] 0 := by
    filter_upwards [hf_an, hg_an, hdf_ne, hdg_ne, hf1_ne, hg1_ne, hH] with
      z hfa hga hdf hdg hf1 hg1 hHz
    have hf1' : f z - 1 ≠ 0 := sub_ne_zero.mpr hf1
    have hg1' : g z - 1 ≠ 0 := sub_ne_zero.mpr hg1
    have hN : HasDerivAt (fun w ↦ deriv f w * (g w - 1) ^ 2)
        (deriv (deriv f) z * (g z - 1) ^ 2 +
          deriv f z * ((2 : ℕ) * (g z - 1) ^ (2 - 1) * deriv g z)) z :=
      hfa.deriv.differentiableAt.hasDerivAt.mul
        ((hga.differentiableAt.hasDerivAt.sub_const 1).pow 2)
    have hM : HasDerivAt (fun w ↦ deriv g w * (f w - 1) ^ 2)
        (deriv (deriv g) z * (f z - 1) ^ 2 +
          deriv g z * ((2 : ℕ) * (f z - 1) ^ (2 - 1) * deriv f z)) z :=
      hga.deriv.differentiableAt.hasDerivAt.mul
        ((hfa.differentiableAt.hasDerivAt.sub_const 1).pow 2)
    have hMz : deriv g z * (f z - 1) ^ 2 ≠ 0 := mul_ne_zero hdg (pow_ne_zero 2 hf1')
    have hψ_hd : HasDerivAt ψ _ z := hN.div hM hMz
    have hdψ : deriv ψ z = ψ z * auxH f g z := by
      rw [hψ_hd.deriv, auxH_apply]
      dsimp only [ψ]
      field_simp [hdf, hdg, hf1', hg1']
      ring
    rw [hdψ, hHz, Pi.zero_apply, mul_zero]
  obtain ⟨K, hK⟩ := (deriv_eventuallyEq_zero_iff_exists_const hψ_mero).mp hdψ_zero
  have hK_ne : K ≠ 0 := by
    obtain ⟨z, hψz, hdf, hdg, hf1, hg1⟩ := exists_of_eventually_codiscrete
      (hK.and (hdf_ne.and (hdg_ne.and (hf1_ne.and hg1_ne))))
    dsimp only at hψz
    rw [← hψz]
    exact div_ne_zero (mul_ne_zero hdf (pow_ne_zero 2 (sub_ne_zero.mpr hg1)))
      (mul_ne_zero hdg (pow_ne_zero 2 (sub_ne_zero.mpr hf1)))
  let φ : ℂ → ℂ := fun w ↦ -(f w - 1)⁻¹ + K * (g w - 1)⁻¹
  have hφ_mero : Meromorphic φ := by
    dsimp only [φ]
    fun_prop
  have hdφ_zero : deriv φ =ᶠ[Filter.codiscrete ℂ] 0 := by
    filter_upwards [hf_an, hg_an, hdg_ne, hf1_ne, hg1_ne, hK] with z hfa hga hdg hf1 hg1 hKz
    have hf1' : f z - 1 ≠ 0 := sub_ne_zero.mpr hf1
    have hg1' : g z - 1 ≠ 0 := sub_ne_zero.mpr hg1
    have hd1 : HasDerivAt (fun w ↦ -(f w - 1)⁻¹) (-(-deriv f z / (f z - 1) ^ 2)) z :=
      ((hfa.differentiableAt.hasDerivAt.sub_const 1).inv hf1').neg
    have hd2 : HasDerivAt (fun w ↦ K * (g w - 1)⁻¹) (K * (-deriv g z / (g z - 1) ^ 2)) z :=
      ((hga.differentiableAt.hasDerivAt.sub_const 1).inv hg1').const_mul K
    have hφ_hd : HasDerivAt φ _ z := hd1.add hd2
    rw [hφ_hd.deriv, Pi.zero_apply, ← hKz]
    dsimp only [ψ]
    field_simp [hdg, hf1', hg1']
    ring
  obtain ⟨L, hL⟩ := (deriv_eventuallyEq_zero_iff_exists_const hφ_mero).mp hdφ_zero
  let A : ℂ := 1 - L
  let B : ℂ := K + L - 1
  let C : ℂ := -L
  let D : ℂ := K + L
  have hΔ : A * D - B * C ≠ 0 := by
    have hdet : A * D - B * C = K := by dsimp only [A, B, C, D]; ring
    rwa [hdet]
  have hCD : C ≠ 0 ∨ D ≠ 0 := by
    by_contra hnot
    push Not at hnot
    apply hΔ
    simp [hnot.1, hnot.2]
  have hCgD_ne : ∀ᶠ z : ℂ in Filter.codiscrete ℂ, C * g z + D ≠ 0 :=
    eventually_moebius_denom_ne_zero hg hg_nc hCD
  refine ⟨A, B, C, D, hΔ, hCgD_ne, ?_⟩
  filter_upwards [hL, hf1_ne, hg1_ne, hCgD_ne] with z hLz hf1 hg1 hCgD
  have hf1' : f z - 1 ≠ 0 := sub_ne_zero.mpr hf1
  have hg1' : g z - 1 ≠ 0 := sub_ne_zero.mpr hg1
  dsimp only [φ] at hLz
  have hrel : -(g z - 1) + K * (f z - 1) = L * ((f z - 1) * (g z - 1)) := by
    have hmul := congrArg (fun u ↦ u * ((f z - 1) * (g z - 1))) hLz
    linear_combination (norm := ring)
      hmul + (inv_mul_cancel₀ hf1') * (g z - 1) - K * (f z - 1) * (inv_mul_cancel₀ hg1')
  rw [eq_div_iff hCgD]
  dsimp only [A, B, C, D]
  linear_combination hrel

/-- If `g` is meromorphic on `ℂ` and `f` agrees codiscretely with `(A * g + B) / (C * g + D)`, then
`f` is meromorphic on `ℂ`. -/
theorem meromorphic_of_moebius {f g : ℂ → ℂ} {A B C D : ℂ}
    (hg : Meromorphic g)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    Meromorphic f := by
  have hm : MeromorphicOn (fun z ↦ (A * g z + B) / (C * g z + D)) Set.univ := by fun_prop
  have hfn : MeromorphicOn f Set.univ := hm.congr_codiscreteWithin hfg.symm isOpen_univ
  exact fun z ↦ hfn z (mem_univ z)

/-- Inversion of a non-degenerate Möbius relation on `Filter.codiscrete ℂ`: if
`f =ᶠ[codiscrete ℂ] (A * g + B) / (C * g + D)` with `A * D - B * C ≠ 0` and non-constant
meromorphic `g`, then `-C * f z + A ≠ 0` codiscretely and
`g =ᶠ[codiscrete ℂ] (D * f - B) / (-C * f + A)`. -/
theorem moebius_inv_codiscrete {f g : ℂ → ℂ} {A B C D : ℂ}
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, -C * f z + A ≠ 0) ∧
      g =ᶠ[Filter.codiscrete ℂ] fun z ↦ (D * f z - B) / (-C * f z + A) := by
  have hCD : C ≠ 0 ∨ D ≠ 0 := by
    by_contra hnot; push Not at hnot; exact hΔ (by simp [hnot.1, hnot.2])
  have hCgD : ∀ᶠ z : ℂ in Filter.codiscrete ℂ, C * g z + D ≠ 0 :=
    eventually_moebius_denom_ne_zero hg hg_nc hCD
  have hCfA : ∀ᶠ z : ℂ in Filter.codiscrete ℂ, -C * f z + A ≠ 0 := by
    filter_upwards [hfg, hCgD] with z hfz hden hzero
    have hfg_mul : f z * (C * g z + D) = A * g z + B := (eq_div_iff hden).mp hfz
    exact hΔ (by linear_combination (C * g z + D) * hzero + C * hfg_mul)
  refine ⟨hCfA, ?_⟩
  filter_upwards [hfg, hCgD, hCfA] with z hfz hden hden_f
  have hfg_mul : f z * (C * g z + D) = A * g z + B := (eq_div_iff hden).mp hfz
  rw [eq_div_iff hden_f]
  linear_combination -hfg_mul

/-- A non-degenerate Möbius image of a meromorphic function that is not codiscretely constant is
itself not codiscretely constant. -/
theorem not_exists_const_of_moebius {f g : ℂ → ℂ} {A B C D : ℂ}
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c := by
  rintro ⟨c, hc⟩
  obtain ⟨_, hgf⟩ := moebius_inv_codiscrete hg hg_nc hΔ hfg
  exact hg_nc ⟨(D * c - B) / (-C * c + A), hgf.trans (hc.mono fun _ hz ↦ by simp [hz])⟩

/-! ### Section 2: Characteristic Growth Equivalence and Case `(i)` Reduction Helpers -/

/-- **Nevanlinna characteristic invariance under Möbius relation (`T(r, f) = T(r, g) + O(1)`).**
If `g` is meromorphic on `ℂ` and `f` agrees codiscretely with `(A * g + B) / (C * g + D)` where
`A * D - B * C ≠ 0`, then `T(r, f) - T(r, g) = O(1)` as `r → +∞`. -/
theorem isBigO_characteristic_sub_of_moebius {f g : ℂ → ℂ} {A B C D : ℂ}
    (hg : Meromorphic g) (hΔ : A * D - B * C ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    (ValueDistribution.characteristic f ⊤ - ValueDistribution.characteristic g ⊤)
      =O[Filter.atTop] (1 : ℝ → ℝ) := by
  have hmoeb := (ValueDistribution.isBigO_characteristic_sub_characteristic_moebius
    (a := A) (b := B) (c := C) (d := D) hg hΔ).neg_left
  refine EventuallyEq.trans_isBigO ?_ hmoeb
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  simp only [Pi.sub_apply, neg_sub]
  rw [ValueDistribution.characteristic_congr_codiscrete hfg hr.ne']
  rfl

/-- Under a non-degenerate Möbius relation between non-constant meromorphic functions `f` and `g`,
`S` is a small error quantity for `f` if and only if `S` is a small error quantity for `g`. -/
theorem isSmallQuantity_iff_of_moebius {f g : ℂ → ℂ} {S : ℝ → ℝ} {A B C D : ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    IsSmallQuantity f S ↔ IsSmallQuantity g S :=
  IsSmallQuantity.congr_characteristic_isBigO_one hf hf_nc hg hg_nc
    (isBigO_characteristic_sub_of_moebius hg hΔ hfg)

/-- If `f` and `g` are related by a non-degenerate Möbius transformation (`A * D - B * C ≠ 0`) with
`g` meromorphic and not codiscretely constant, any eventual upper bound
`3 * T(r, f) ≤ R r + Sf₀ r` with `IsSmallQuantity f Sf₀` upgrades to an everywhere bound
`3 * maxCharacteristic f g r ≤ R r + Sf r + Sg r` with small error quantities `Sf` and `Sg`. -/
theorem exists_maxCharacteristic_bound_of_characteristic_f_le
    {f g : ℂ → ℂ} {R Sf₀ : ℝ → ℝ} {A B C D : ℂ}
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D))
    (hSf₀ : IsSmallQuantity f Sf₀)
    (hle : ∀ᶠ r : ℝ in Filter.atTop,
      3 * ValueDistribution.characteristic f ⊤ r ≤ R r + Sf₀ r) :
    ∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, 3 * maxCharacteristic f g r ≤ R r + Sf r + Sg r := by
  have hO := isBigO_characteristic_sub_of_moebius hg hΔ hfg
  obtain ⟨M, hM⟩ := Asymptotics.isBigO_iff.mp hO
  let C : ℝ := max (3 * M) 0
  have hSg₀ : IsSmallQuantity g (fun _ ↦ C) := IsSmallQuantity.of_const hg hg_nc C
  refine IsSmallQuantity.exists_forall_add_of_eventually hSf₀ hSg₀ ?_
  filter_upwards [hle, hM] with r hr_le hr_O
  have hdiff : |ValueDistribution.characteristic f ⊤ r -
      ValueDistribution.characteristic g ⊤ r| ≤ M := by simpa using hr_O
  have hg_le : ValueDistribution.characteristic g ⊤ r ≤
      ValueDistribution.characteristic f ⊤ r + M := by
    linarith [neg_abs_le (ValueDistribution.characteristic f ⊤ r -
      ValueDistribution.characteristic g ⊤ r)]
  have h3M_le : 3 * M ≤ C := le_max_left _ _
  have h0_le : 0 ≤ C := le_max_right _ _
  rw [maxCharacteristic_apply]
  rcases le_total (ValueDistribution.characteristic f ⊤ r)
      (ValueDistribution.characteristic g ⊤ r) with hfg_le | hgf_le
  · rw [max_eq_right hfg_le]
    linarith
  · rw [max_eq_left hgf_le]
    linarith

/-- Symmetric counterpart of `exists_maxCharacteristic_bound_of_characteristic_f_le` starting from
an eventual upper bound `3 * T(r, g) ≤ R r + Sg₀ r` with `IsSmallQuantity g Sg₀`. -/
theorem exists_maxCharacteristic_bound_of_characteristic_g_le
    {f g : ℂ → ℂ} {R Sg₀ : ℝ → ℝ} {A B C D : ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g)
    (hΔ : A * D - B * C ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D))
    (hSg₀ : IsSmallQuantity g Sg₀)
    (hle : ∀ᶠ r : ℝ in Filter.atTop,
      3 * ValueDistribution.characteristic g ⊤ r ≤ R r + Sg₀ r) :
    ∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, 3 * maxCharacteristic f g r ≤ R r + Sf r + Sg r := by
  have hO := isBigO_characteristic_sub_of_moebius hg hΔ hfg
  obtain ⟨M, hM⟩ := Asymptotics.isBigO_iff.mp hO
  let C : ℝ := max (3 * M) 0
  have hSf₀ : IsSmallQuantity f (fun _ ↦ C) := IsSmallQuantity.of_const hf hf_nc C
  refine IsSmallQuantity.exists_forall_add_of_eventually hSf₀ hSg₀ ?_
  filter_upwards [hle, hM] with r hr_le hr_O
  have hdiff : |ValueDistribution.characteristic f ⊤ r -
      ValueDistribution.characteristic g ⊤ r| ≤ M := by simpa using hr_O
  have hf_le : ValueDistribution.characteristic f ⊤ r ≤
      ValueDistribution.characteristic g ⊤ r + M := by
    linarith [le_abs_self (ValueDistribution.characteristic f ⊤ r -
      ValueDistribution.characteristic g ⊤ r)]
  have h3M_le : 3 * M ≤ C := le_max_left _ _
  have h0_le : 0 ≤ C := le_max_right _ _
  rw [maxCharacteristic_apply]
  rcases le_total (ValueDistribution.characteristic f ⊤ r)
      (ValueDistribution.characteristic g ⊤ r) with hfg_le | hgf_le
  · rw [max_eq_right hfg_le]
    linarith
  · rw [max_eq_left hgf_le]
    linarith

/-- **Joint weight-two bound from a truncated counting bound on `3 * T(r, f)`.**
Under a non-degenerate Möbius relation `f =ᶠ[codiscrete ℂ] (A * g + B) / (C * g + D)`, any eventual
inequality bounding `3 * T(r, f)` by
`N̄(∞; f) + N̄(∞; g) + N̄(0; f) + N̄(0; g) + N̄(a; f) + N̄(b; f)` plus a small error quantity `S₀`
implies the weight-two joint bound on `3 * maxCharacteristic f g r`. -/
theorem case_i_of_truncated_f_bound {f g : ℂ → ℂ} {a b : WithTop ℂ} {A B C D : ℂ} {S₀ : ℝ → ℝ}
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D))
    (hS₀ : IsSmallQuantity f S₀)
    (hle : ∀ᶠ r : ℝ in Filter.atTop,
      3 * ValueDistribution.characteristic f ⊤ r ≤
        ValueDistribution.truncatedLogCounting f ⊤ r +
          ValueDistribution.truncatedLogCounting g ⊤ r +
          ValueDistribution.truncatedLogCounting f 0 r +
          ValueDistribution.truncatedLogCounting g 0 r +
          ValueDistribution.truncatedLogCounting f a r +
          ValueDistribution.truncatedLogCounting f b r + S₀ r) :
    ∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, 3 * maxCharacteristic f g r ≤
        logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r +
          logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          maxLogCountingWeightTwo f g a r + maxLogCountingWeightTwo f g b r +
          Sf r + Sg r := by
  refine exists_maxCharacteristic_bound_of_characteristic_f_le hg hg_nc hΔ hfg hS₀ ?_
  filter_upwards [hle, eventually_ge_atTop (1 : ℝ)] with r hr_le hr1
  have h1 := truncatedLogCounting_le_logCountingWeightTwo (f := f) (a := ⊤) hr1
  have h2 := truncatedLogCounting_le_logCountingWeightTwo (f := g) (a := ⊤) hr1
  have h3 := truncatedLogCounting_le_logCountingWeightTwo (f := f) (a := 0) hr1
  have h4 := truncatedLogCounting_le_logCountingWeightTwo (f := g) (a := 0) hr1
  have h5 : ValueDistribution.truncatedLogCounting f a r ≤ maxLogCountingWeightTwo f g a r := by
    rw [maxLogCountingWeightTwo_apply]
    exact (truncatedLogCounting_le_logCountingWeightTwo hr1).trans (le_max_left _ _)
  have h6 : ValueDistribution.truncatedLogCounting f b r ≤ maxLogCountingWeightTwo f g b r := by
    rw [maxLogCountingWeightTwo_apply]
    exact (truncatedLogCounting_le_logCountingWeightTwo hr1).trans (le_max_left _ _)
  linarith

/-- **Joint weight-two bound from a truncated counting bound on `3 * T(r, g)`.**
Under a non-degenerate Möbius relation `f =ᶠ[codiscrete ℂ] (A * g + B) / (C * g + D)`, any eventual
inequality bounding `3 * T(r, g)` by
`N̄(∞; f) + N̄(∞; g) + N̄(0; f) + N̄(0; g) + N̄(a; g) + N̄(b; g)` plus a small error quantity `S₀`
implies the weight-two joint bound on `3 * maxCharacteristic f g r`. -/
theorem case_i_of_truncated_g_bound {f g : ℂ → ℂ} {a b : WithTop ℂ} {A B C D : ℂ} {S₀ : ℝ → ℝ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g)
    (hΔ : A * D - B * C ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D))
    (hS₀ : IsSmallQuantity g S₀)
    (hle : ∀ᶠ r : ℝ in Filter.atTop,
      3 * ValueDistribution.characteristic g ⊤ r ≤
        ValueDistribution.truncatedLogCounting f ⊤ r +
          ValueDistribution.truncatedLogCounting g ⊤ r +
          ValueDistribution.truncatedLogCounting f 0 r +
          ValueDistribution.truncatedLogCounting g 0 r +
          ValueDistribution.truncatedLogCounting g a r +
          ValueDistribution.truncatedLogCounting g b r + S₀ r) :
    ∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, 3 * maxCharacteristic f g r ≤
        logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r +
          logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          maxLogCountingWeightTwo f g a r + maxLogCountingWeightTwo f g b r +
          Sf r + Sg r := by
  refine exists_maxCharacteristic_bound_of_characteristic_g_le hf hf_nc hg hΔ hfg hS₀ ?_
  filter_upwards [hle, eventually_ge_atTop (1 : ℝ)] with r hr_le hr1
  have h1 := truncatedLogCounting_le_logCountingWeightTwo (f := f) (a := ⊤) hr1
  have h2 := truncatedLogCounting_le_logCountingWeightTwo (f := g) (a := ⊤) hr1
  have h3 := truncatedLogCounting_le_logCountingWeightTwo (f := f) (a := 0) hr1
  have h4 := truncatedLogCounting_le_logCountingWeightTwo (f := g) (a := 0) hr1
  have h5 : ValueDistribution.truncatedLogCounting g a r ≤ maxLogCountingWeightTwo f g a r := by
    rw [maxLogCountingWeightTwo_apply]
    exact (truncatedLogCounting_le_logCountingWeightTwo hr1).trans (le_max_right _ _)
  have h6 : ValueDistribution.truncatedLogCounting g b r ≤ maxLogCountingWeightTwo f g b r := by
    rw [maxLogCountingWeightTwo_apply]
    exact (truncatedLogCounting_le_logCountingWeightTwo hr1).trans (le_max_right _ _)
  linarith

/-- **Five-value truncated counting reduction for `f`.**
If `3 * T(r, f)` is eventually bounded by the five truncated counting functions of `f` at
`⊤, 0, a, b, w` plus `S₀ r`, where `valueDivisor f w` is `0`, `valueDivisor g ⊤`, or
`valueDivisor g 0`, then the weight-two joint bound on `3 * maxCharacteristic f g r` holds. -/
theorem case_i_of_fifth_value_f {f g : ℂ → ℂ} {a b w : WithTop ℂ} {A B C D : ℂ} {S₀ : ℝ → ℝ}
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D))
    (hw : valueDivisor f w = 0 ∨ valueDivisor f w = valueDivisor g ⊤ ∨
      valueDivisor f w = valueDivisor g 0)
    (hS₀ : IsSmallQuantity f S₀)
    (hle : ∀ᶠ r : ℝ in Filter.atTop,
      3 * ValueDistribution.characteristic f ⊤ r ≤
        ValueDistribution.truncatedLogCounting f ⊤ r +
          ValueDistribution.truncatedLogCounting f 0 r +
          ValueDistribution.truncatedLogCounting f a r +
          ValueDistribution.truncatedLogCounting f b r +
          ValueDistribution.truncatedLogCounting f w r + S₀ r) :
    ∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, 3 * maxCharacteristic f g r ≤
        logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r +
          logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          maxLogCountingWeightTwo f g a r + maxLogCountingWeightTwo f g b r +
          Sf r + Sg r := by
  refine case_i_of_truncated_f_bound hg hg_nc hΔ hfg hS₀ ?_
  filter_upwards [hle, eventually_ge_atTop (1 : ℝ)] with r hr_le hr1
  have hg_top_nn := ValueDistribution.truncatedLogCounting_nonneg (f := g) (a := ⊤) hr1
  have hg_zero_nn := ValueDistribution.truncatedLogCounting_nonneg (f := g) (a := 0) hr1
  have hw_le : ValueDistribution.truncatedLogCounting f w r ≤
      ValueDistribution.truncatedLogCounting g ⊤ r +
        ValueDistribution.truncatedLogCounting g 0 r := by
    rw [← logCounting_truncate₁_valueDivisor]
    rcases hw with hw0 | hwt | hwz
    · rw [hw0]; simp; linarith
    · rw [hwt, logCounting_truncate₁_valueDivisor]; linarith
    · rw [hwz, logCounting_truncate₁_valueDivisor]; linarith
  linarith

/-- **Five-value truncated counting reduction for `g`.**
If `3 * T(r, g)` is eventually bounded by the five truncated counting functions of `g` at
`⊤, 0, a, b, u` plus `S₀ r`, where `valueDivisor g u` is `0`, `valueDivisor f ⊤`, or
`valueDivisor f 0`, then the weight-two joint bound on `3 * maxCharacteristic f g r` holds. -/
theorem case_i_of_fifth_value_g {f g : ℂ → ℂ} {a b u : WithTop ℂ} {A B C D : ℂ} {S₀ : ℝ → ℝ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g)
    (hΔ : A * D - B * C ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D))
    (hu : valueDivisor g u = 0 ∨ valueDivisor g u = valueDivisor f ⊤ ∨
      valueDivisor g u = valueDivisor f 0)
    (hS₀ : IsSmallQuantity g S₀)
    (hle : ∀ᶠ r : ℝ in Filter.atTop,
      3 * ValueDistribution.characteristic g ⊤ r ≤
        ValueDistribution.truncatedLogCounting g ⊤ r +
          ValueDistribution.truncatedLogCounting g 0 r +
          ValueDistribution.truncatedLogCounting g a r +
          ValueDistribution.truncatedLogCounting g b r +
          ValueDistribution.truncatedLogCounting g u r + S₀ r) :
    ∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, 3 * maxCharacteristic f g r ≤
        logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r +
          logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          maxLogCountingWeightTwo f g a r + maxLogCountingWeightTwo f g b r +
          Sf r + Sg r := by
  refine case_i_of_truncated_g_bound hf hf_nc hg hΔ hfg hS₀ ?_
  filter_upwards [hle, eventually_ge_atTop (1 : ℝ)] with r hr_le hr1
  have hf_top_nn := ValueDistribution.truncatedLogCounting_nonneg (f := f) (a := ⊤) hr1
  have hf_zero_nn := ValueDistribution.truncatedLogCounting_nonneg (f := f) (a := 0) hr1
  have hu_le : ValueDistribution.truncatedLogCounting g u r ≤
      ValueDistribution.truncatedLogCounting f ⊤ r +
        ValueDistribution.truncatedLogCounting f 0 r := by
    rw [← logCounting_truncate₁_valueDivisor]
    rcases hu with hu0 | hut | huz
    · rw [hu0]; simp; linarith
    · rw [hut, logCounting_truncate₁_valueDivisor]; linarith
    · rw [huz, logCounting_truncate₁_valueDivisor]; linarith
  linarith

/-! ### Section 3: Exact Value-Divisor and Counting Transfer for Möbius Transformations -/

private lemma valueDivisor_coe_eq_zero_of_pos_top {h : ℂ → ℂ} {u : ℂ} {z : ℂ}
    (hpos : 0 < valueDivisor h ⊤ z) :
    valueDivisor h (u : WithTop ℂ) z = 0 := by
  rw [valueDivisor_top, Function.locallyFinsuppWithin.negPart_apply, negPart_def] at hpos
  by_cases hh : MeromorphicOn h Set.univ; swap
  · simp [hh] at hpos
  have hh_sub : MeromorphicOn (fun w ↦ h w - u) Set.univ :=
    hh.sub analyticOnNhd_const.meromorphicOn
  rw [MeromorphicOn.divisor_apply hh (mem_univ z)] at hpos
  cases hord : meromorphicOrderAt h z with
  | top => simp [hord] at hpos
  | coe k =>
    rw [hord, WithTop.untop₀_coe] at hpos
    have hk : k < 0 := by omega
    have hlt : meromorphicOrderAt h z < meromorphicOrderAt (fun _ : ℂ ↦ -u) z := by
      rw [hord]
      exact (WithTop.coe_lt_zero.mpr hk).trans_le
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ -u) z).meromorphicOrderAt_nonneg
    have hadd := meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const (-u) z) hlt
    have hfn : (h + fun _ : ℂ ↦ -u) = fun w ↦ h w - u := by
      ext w; simp [sub_eq_add_neg]
    rw [hfn, hord] at hadd
    rw [valueDivisor_coe, Function.locallyFinsuppWithin.posPart_apply, posPart_def,
      MeromorphicOn.divisor_apply hh_sub (mem_univ z), hadd, WithTop.untop₀_coe]
    omega

/-- Disjointness of `valueDivisor` supports for distinct values: at any point `z : ℂ`, `h` can
attain at most one extended value `a ∈ ℂ ∪ {∞}` with positive multiplicity. -/
theorem valueDivisor_eq_zero_of_pos_of_ne {h : ℂ → ℂ} {a₁ a₂ : WithTop ℂ} {z : ℂ}
    (hne : a₁ ≠ a₂) (hpos : 0 < valueDivisor h a₁ z) :
    valueDivisor h a₂ z = 0 := by
  cases a₁ with
  | top =>
    cases a₂ with
    | top => exact absurd rfl hne
    | coe u₂ => exact valueDivisor_coe_eq_zero_of_pos_top hpos
  | coe u₁ =>
    cases a₂ with
    | top =>
      by_contra hnt
      have hpos_top : 0 < valueDivisor h ⊤ z :=
        lt_of_le_of_ne (valueDivisor_apply_nonneg h ⊤ z) (Ne.symm hnt)
      exact hpos.ne' (valueDivisor_coe_eq_zero_of_pos_top hpos_top)
    | coe u₂ =>
      have hu : u₁ ≠ u₂ := fun heq ↦ hne (congrArg WithTop.some heq)
      by_contra hnt
      have hpos₂ : 0 < valueDivisor h (u₂ : WithTop ℂ) z :=
        lt_of_le_of_ne (valueDivisor_apply_nonneg h (u₂ : WithTop ℂ) z) (Ne.symm hnt)
      rw [valueDivisor_coe, Function.locallyFinsuppWithin.posPart_apply, posPart_def] at hpos hpos₂
      by_cases hm₁ : MeromorphicOn (fun w ↦ h w - u₁) Set.univ; swap
      · simp [hm₁] at hpos
      by_cases hm₂ : MeromorphicOn (fun w ↦ h w - u₂) Set.univ; swap
      · simp [hm₂] at hpos₂
      rw [MeromorphicOn.divisor_apply hm₁ (mem_univ z)] at hpos
      rw [MeromorphicOn.divisor_apply hm₂ (mem_univ z)] at hpos₂
      have ho₁ : 0 < meromorphicOrderAt (fun w ↦ h w - u₁) z := by
        cases ho : meromorphicOrderAt (fun w ↦ h w - u₁) z with
        | top => simp [ho] at hpos
        | coe k =>
          rw [ho, WithTop.untop₀_coe] at hpos
          exact WithTop.coe_pos.mpr (by omega)
      have ho₂ : 0 < meromorphicOrderAt (fun w ↦ -(h w - u₂)) z := by
        rw [← meromorphicOrderAt_fun_neg]
        cases ho : meromorphicOrderAt (fun w ↦ h w - u₂) z with
        | top => simp [ho] at hpos₂
        | coe k =>
          rw [ho, WithTop.untop₀_coe] at hpos₂
          exact WithTop.coe_pos.mpr (by omega)
      have hsum_pos : 0 < meromorphicOrderAt
          ((fun w ↦ h w - u₁) + (fun w ↦ -(h w - u₂))) z :=
        (lt_min ho₁ ho₂).trans_le
          (meromorphicOrderAt_add (hm₁ z (mem_univ z)) ((hm₂ z (mem_univ z)).neg))
      have hsum_eq : ((fun w ↦ h w - u₁) + (fun w ↦ -(h w - u₂))) = fun _ ↦ u₂ - u₁ := by
        ext w; simp
      rw [hsum_eq, meromorphicOrderAt_const,
        ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (sub_ne_zero.mpr hu.symm)] at hsum_pos
      exact lt_irrefl 0 hsum_pos

private lemma posPart_valueDivisor_sub {h : ℂ → ℂ} {a₁ a₂ : WithTop ℂ} (hne : a₁ ≠ a₂) :
    (valueDivisor h a₁ - valueDivisor h a₂)⁺ = valueDivisor h a₁ := by
  ext z
  have h1 := valueDivisor_apply_nonneg h a₁ z
  have h2 := valueDivisor_apply_nonneg h a₂ z
  rw [Function.locallyFinsuppWithin.posPart_apply, Function.locallyFinsuppWithin.coe_sub,
    Pi.sub_apply, posPart_def]
  by_cases hp : 0 < valueDivisor h a₁ z
  · have hq := valueDivisor_eq_zero_of_pos_of_ne hne hp
    omega
  · omega

private lemma negPart_valueDivisor_sub {h : ℂ → ℂ} {a₁ a₂ : WithTop ℂ} (hne : a₁ ≠ a₂) :
    (valueDivisor h a₁ - valueDivisor h a₂)⁻ = valueDivisor h a₂ := by
  ext z
  have h := DFunLike.congr_fun (posPart_valueDivisor_sub (h := h) hne.symm) z
  rw [Function.locallyFinsuppWithin.posPart_apply, Function.locallyFinsuppWithin.coe_sub,
    Pi.sub_apply, posPart_def] at h
  rw [Function.locallyFinsuppWithin.negPart_apply, Function.locallyFinsuppWithin.coe_sub,
    Pi.sub_apply, negPart_def]
  omega

private lemma negPart_divisor_sub_const (g : ℂ → ℂ) (u : ℂ) :
    (MeromorphicOn.divisor (fun z ↦ g z - u) Set.univ)⁻ = valueDivisor g ⊤ := by
  ext z
  rw [valueDivisor_top, Function.locallyFinsuppWithin.negPart_apply,
    Function.locallyFinsuppWithin.negPart_apply, negPart_def, negPart_def]
  have hm_iff : MeromorphicOn (fun w ↦ g w - u) Set.univ ↔ MeromorphicOn g Set.univ := by
    refine ⟨fun hm ↦ ?_, fun hm ↦ hm.sub analyticOnNhd_const.meromorphicOn⟩
    have heq : g = (fun w ↦ g w - u) + fun _ ↦ u := by ext w; simp
    rw [heq]
    exact hm.add analyticOnNhd_const.meromorphicOn
  by_cases hg : MeromorphicOn g Set.univ; swap
  · have hgu : ¬ MeromorphicOn (fun w ↦ g w - u) Set.univ := hm_iff.not.mpr hg
    simp [hg, hgu]
  have hgu : MeromorphicOn (fun w ↦ g w - u) Set.univ := hm_iff.mpr hg
  rw [MeromorphicOn.divisor_apply hg (mem_univ z), MeromorphicOn.divisor_apply hgu (mem_univ z)]
  have hfn : (fun w ↦ g w - u) = g + fun _ ↦ -u := by ext w; simp [sub_eq_add_neg]
  by_cases hlt : meromorphicOrderAt g z < 0
  · have hlt' : meromorphicOrderAt g z < meromorphicOrderAt (fun _ : ℂ ↦ -u) z :=
      hlt.trans_le (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ -u) z).meromorphicOrderAt_nonneg
    rw [hfn, meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const (-u) z) hlt']
  · push Not at hlt
    have hgu_nn : 0 ≤ meromorphicOrderAt (fun w ↦ g w - u) z := by
      rw [hfn]
      exact (le_min hlt
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ -u) z).meromorphicOrderAt_nonneg).trans
        (meromorphicOrderAt_add (hg z (mem_univ z)) (MeromorphicAt.const (-u) z))
    have h1 : 0 ≤ (meromorphicOrderAt g z).untop₀ := WithTop.untop₀_nonneg.mpr hlt
    have h2 : 0 ≤ (meromorphicOrderAt (fun w ↦ g w - u) z).untop₀ :=
      WithTop.untop₀_nonneg.mpr hgu_nn
    omega

private lemma divisor_sub_const_eq (g : ℂ → ℂ) (u : ℂ) :
    MeromorphicOn.divisor (fun z ↦ g z - u) Set.univ =
      valueDivisor g (u : WithTop ℂ) - valueDivisor g ⊤ := by
  ext z
  rw [valueDivisor_coe, ← negPart_divisor_sub_const g u,
    Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply,
    Function.locallyFinsuppWithin.posPart_apply, Function.locallyFinsuppWithin.negPart_apply,
    posPart_sub_negPart]

private lemma meromorphicOrderAt_affine_ne_top {g : ℂ → ℂ}
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    {α β : ℂ} (hαβ : α ≠ 0 ∨ β ≠ 0) (z : ℂ) :
    meromorphicOrderAt (fun w ↦ α * g w + β) z ≠ ⊤ := by
  by_cases hα : α = 0
  · have hβ : β ≠ 0 := hαβ.resolve_left (not_not.mpr hα)
    have hfn : (fun w ↦ α * g w + β) = fun _ ↦ β := by ext w; simp [hα]
    rw [hfn, meromorphicOrderAt_const, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hβ]
    exact WithTop.coe_ne_top
  · have hfn : (fun w ↦ α * g w + β) = (fun _ ↦ α) * (fun w ↦ g w - (-β / α)) := by
      ext w; simp only [Pi.mul_apply]; field_simp [hα]; ring
    rw [hfn, meromorphicOrderAt_mul (MeromorphicAt.const α z)
      ((hg z).fun_sub (MeromorphicAt.const (-β / α) z)),
      meromorphicOrderAt_const, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hα, zero_add]
    exact meromorphicOrderAt_sub_const_ne_top hg hg_nc (-β / α) z

private lemma divisor_affine_eq_of_eq_zero (g : ℂ → ℂ) {α : ℂ} (hα : α = 0) (β : ℂ) :
    MeromorphicOn.divisor (fun z ↦ α * g z + β) Set.univ = 0 := by
  have hfn : (fun z ↦ α * g z + β) = fun _ ↦ β := by ext z; simp [hα]
  rw [hfn, MeromorphicOn.divisor_const]

private lemma divisor_affine_eq_of_ne_zero (g : ℂ → ℂ) {α : ℂ} (hα : α ≠ 0) (β : ℂ) :
    MeromorphicOn.divisor (fun z ↦ α * g z + β) Set.univ =
      valueDivisor g ((-β / α : ℂ) : WithTop ℂ) - valueDivisor g ⊤ := by
  have hfn : (fun z ↦ α * g z + β) = α • fun z ↦ g z - (-β / α) := by
    ext z; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hα]; ring
  rw [hfn, MeromorphicOn.divisor_const_smul hα, divisor_sub_const_eq]

private lemma divisor_moebius_sub {g : ℂ → ℂ} {α β γ δ : ℂ}
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : α * δ - β * γ ≠ 0) :
    MeromorphicOn.divisor (fun z ↦ (α * g z + β) / (γ * g z + δ)) Set.univ =
      MeromorphicOn.divisor (fun z ↦ α * g z + β) Set.univ -
        MeromorphicOn.divisor (fun z ↦ γ * g z + δ) Set.univ := by
  have hαβ : α ≠ 0 ∨ β ≠ 0 := by
    by_contra h; push Not at h; exact hΔ (by simp [h.1, h.2])
  have hγδ : γ ≠ 0 ∨ δ ≠ 0 := by
    by_contra h; push Not at h; exact hΔ (by simp [h.1, h.2])
  have hmN : MeromorphicOn (fun z ↦ α * g z + β) Set.univ := by fun_prop
  have hmD : MeromorphicOn (fun z ↦ γ * g z + δ) Set.univ := by fun_prop
  have hoN : ∀ z ∈ (Set.univ : Set ℂ), meromorphicOrderAt (fun w ↦ α * g w + β) z ≠ ⊤ :=
    fun z _ ↦ meromorphicOrderAt_affine_ne_top hg hg_nc hαβ z
  have hoD_inv : ∀ z ∈ (Set.univ : Set ℂ), meromorphicOrderAt (fun w ↦ γ * g w + δ)⁻¹ z ≠ ⊤ := by
    intro z _
    rw [meromorphicOrderAt_inv]
    cases hord : meromorphicOrderAt (fun w ↦ γ * g w + δ) z with
    | top => exact absurd hord (meromorphicOrderAt_affine_ne_top hg hg_nc hγδ z)
    | coe k => exact WithTop.coe_ne_top
  have hdiv : (fun z ↦ (α * g z + β) / (γ * g z + δ)) =
      (fun z ↦ α * g z + β) * (fun z ↦ γ * g z + δ)⁻¹ := by
    ext z; simp [div_eq_mul_inv]
  rw [hdiv, MeromorphicOn.divisor_mul hmN hmD.inv hoN hoD_inv, MeromorphicOn.divisor_inv,
    sub_eq_add_neg]

/-- **Pole divisor transfer under a Möbius transformation (`C ≠ 0`).**
When `f =ᶠ[codiscrete ℂ] (A * g + B) / (C * g + D)` with `A * D - B * C ≠ 0` and `C ≠ 0`, the pole
divisor of `f` equals the `(-D / C)`-point divisor of `g`. -/
theorem valueDivisor_top_of_moebius_ne_zero {f g : ℂ → ℂ} {A B C D : ℂ}
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0) (hC : C ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    valueDivisor f ⊤ = valueDivisor g ((-D / C : ℂ) : WithTop ℂ) := by
  rw [valueDivisor_congr_codiscrete hfg, valueDivisor_top, divisor_moebius_sub hg hg_nc hΔ,
    divisor_affine_eq_of_ne_zero g hC D]
  by_cases hA : A = 0
  · rw [divisor_affine_eq_of_eq_zero g hA B, zero_sub, neg_sub]
    exact negPart_valueDivisor_sub WithTop.top_ne_coe
  · rw [divisor_affine_eq_of_ne_zero g hA B, sub_sub_sub_cancel_right]
    have hne : ((-B / A : ℂ) : WithTop ℂ) ≠ ((-D / C : ℂ) : WithTop ℂ) := by
      intro heq
      have hval : -B / A = -D / C := WithTop.coe_inj.mp heq
      rw [div_eq_div_iff hA hC] at hval
      exact hΔ (by linear_combination hval)
    exact negPart_valueDivisor_sub hne

/-- Truncated pole counting transfer `N̄(r, ∞; f) = N̄(r, -D / C; g)` when `C ≠ 0`. -/
theorem truncatedLogCounting_top_of_moebius_ne_zero {f g : ℂ → ℂ} {A B C D : ℂ}
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0) (hC : C ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    ValueDistribution.truncatedLogCounting f ⊤ =
      ValueDistribution.truncatedLogCounting g ((-D / C : ℂ) : WithTop ℂ) := by
  rw [← logCounting_truncate₁_valueDivisor, ← logCounting_truncate₁_valueDivisor g,
    valueDivisor_top_of_moebius_ne_zero hg hg_nc hΔ hC hfg]

/-- **Pole divisor transfer under an affine Möbius transformation (`C = 0`).**
When `f =ᶠ[codiscrete ℂ] (A * g + B) / (C * g + D)` with `A * D - B * C ≠ 0` and `C = 0`, the pole
divisor of `f` equals the pole divisor of `g`. -/
theorem valueDivisor_top_of_moebius_eq_zero {f g : ℂ → ℂ} {A B C D : ℂ}
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0) (hC : C = 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    valueDivisor f ⊤ = valueDivisor g ⊤ := by
  have hA : A ≠ 0 := fun hA0 ↦ hΔ (by simp [hA0, hC])
  rw [valueDivisor_congr_codiscrete hfg, valueDivisor_top, divisor_moebius_sub hg hg_nc hΔ,
    divisor_affine_eq_of_eq_zero g hC D, sub_zero, divisor_affine_eq_of_ne_zero g hA B]
  exact negPart_valueDivisor_sub WithTop.coe_ne_top

/-- Truncated pole counting transfer `N̄(r, ∞; f) = N̄(r, ∞; g)` when `C = 0`. -/
theorem truncatedLogCounting_top_of_moebius_eq_zero {f g : ℂ → ℂ} {A B C D : ℂ}
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0) (hC : C = 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    ValueDistribution.truncatedLogCounting f ⊤ = ValueDistribution.truncatedLogCounting g ⊤ := by
  rw [← logCounting_truncate₁_valueDivisor, ← logCounting_truncate₁_valueDivisor g,
    valueDivisor_top_of_moebius_eq_zero hg hg_nc hΔ hC hfg]

private lemma moebius_sub_const_codiscrete {f g : ℂ → ℂ} {A B C D : ℂ}
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) (w : ℂ) :
    (fun z ↦ f z - w) =ᶠ[Filter.codiscrete ℂ]
      fun z ↦ ((A - C * w) * g z + (B - D * w)) / (C * g z + D) := by
  have hCD : C ≠ 0 ∨ D ≠ 0 := by
    by_contra h; push Not at h; exact hΔ (by simp [h.1, h.2])
  filter_upwards [hfg, eventually_moebius_denom_ne_zero hg hg_nc hCD] with z hfz hden
  have hfg_mul : f z * (C * g z + D) = A * g z + B := (eq_div_iff hden).mp hfz
  rw [eq_div_iff hden]
  linear_combination hfg_mul

/-- **Finite-value divisor transfer at the asymptotic value (`A - C * w = 0`).**
When `f =ᶠ[codiscrete ℂ] (A * g + B) / (C * g + D)` with `A * D - B * C ≠ 0` and `A - C * w = 0`,
the `w`-point divisor of `f` equals the pole divisor of `g`. -/
theorem valueDivisor_coe_of_moebius_sub_eq_zero {f g : ℂ → ℂ} {A B C D w : ℂ}
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0) (hw : A - C * w = 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    valueDivisor f (w : WithTop ℂ) = valueDivisor g ⊤ := by
  have hC : C ≠ 0 := by
    intro hC0
    have hA0 : A = 0 := by linear_combination hw + w * hC0
    exact hΔ (by simp [hA0, hC0])
  have hΔ' : (A - C * w) * D - (B - D * w) * C ≠ 0 := by
    simpa [show (A - C * w) * D - (B - D * w) * C = A * D - B * C by ring] using hΔ
  have hsub := moebius_sub_const_codiscrete hg hg_nc hΔ hfg w
  rw [valueDivisor_coe, MeromorphicOn.divisor_congr_codiscreteWithin hsub isOpen_univ,
    divisor_moebius_sub hg hg_nc hΔ', divisor_affine_eq_of_eq_zero g hw (B - D * w),
    divisor_affine_eq_of_ne_zero g hC D, zero_sub, neg_sub]
  exact posPart_valueDivisor_sub WithTop.top_ne_coe

/-- Truncated counting transfer `N̄(r, w; f) = N̄(r, ∞; g)` when `A - C * w = 0`. -/
theorem truncatedLogCounting_coe_of_moebius_sub_eq_zero {f g : ℂ → ℂ} {A B C D w : ℂ}
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0) (hw : A - C * w = 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    ValueDistribution.truncatedLogCounting f (w : WithTop ℂ) =
      ValueDistribution.truncatedLogCounting g ⊤ := by
  rw [← logCounting_truncate₁_valueDivisor, ← logCounting_truncate₁_valueDivisor g,
    valueDivisor_coe_of_moebius_sub_eq_zero hg hg_nc hΔ hw hfg]

/-- Specialization of `valueDivisor_coe_of_moebius_sub_eq_zero` to `w = A / C` (`C ≠ 0`):
`valueDivisor f (A / C) = valueDivisor g ⊤`. -/
theorem valueDivisor_div_of_moebius {f g : ℂ → ℂ} {A B C D : ℂ}
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0) (hC : C ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    valueDivisor f ((A / C : ℂ) : WithTop ℂ) = valueDivisor g ⊤ :=
  valueDivisor_coe_of_moebius_sub_eq_zero hg hg_nc hΔ (by field_simp [hC]; ring) hfg

/-- Truncated counting transfer `N̄(r, A / C; f) = N̄(r, ∞; g)` when `C ≠ 0`. -/
theorem truncatedLogCounting_div_of_moebius {f g : ℂ → ℂ} {A B C D : ℂ}
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0) (hC : C ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    ValueDistribution.truncatedLogCounting f ((A / C : ℂ) : WithTop ℂ) =
      ValueDistribution.truncatedLogCounting g ⊤ :=
  truncatedLogCounting_coe_of_moebius_sub_eq_zero hg hg_nc hΔ (by field_simp [hC]; ring) hfg

/-- **Finite-value divisor transfer (`A - C * w ≠ 0`).**
When `f =ᶠ[codiscrete ℂ] (A * g + B) / (C * g + D)` with `A * D - B * C ≠ 0` and `A - C * w ≠ 0`,
the `w`-point divisor of `f` equals the `(-(B - D * w) / (A - C * w))`-point divisor of `g`. -/
theorem valueDivisor_coe_of_moebius_sub_ne_zero {f g : ℂ → ℂ} {A B C D w : ℂ}
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0) (hw : A - C * w ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    valueDivisor f (w : WithTop ℂ) =
      valueDivisor g ((-(B - D * w) / (A - C * w) : ℂ) : WithTop ℂ) := by
  have hΔ' : (A - C * w) * D - (B - D * w) * C ≠ 0 := by
    simpa [show (A - C * w) * D - (B - D * w) * C = A * D - B * C by ring] using hΔ
  have hsub := moebius_sub_const_codiscrete hg hg_nc hΔ hfg w
  rw [valueDivisor_coe, MeromorphicOn.divisor_congr_codiscreteWithin hsub isOpen_univ,
    divisor_moebius_sub hg hg_nc hΔ', divisor_affine_eq_of_ne_zero g hw (B - D * w)]
  by_cases hC : C = 0
  · rw [divisor_affine_eq_of_eq_zero g hC D, sub_zero]
    exact posPart_valueDivisor_sub WithTop.coe_ne_top
  · rw [divisor_affine_eq_of_ne_zero g hC D, sub_sub_sub_cancel_right]
    have hne : ((-(B - D * w) / (A - C * w) : ℂ) : WithTop ℂ) ≠ ((-D / C : ℂ) : WithTop ℂ) := by
      intro heq
      have hval : -(B - D * w) / (A - C * w) = -D / C := WithTop.coe_inj.mp heq
      rw [div_eq_div_iff hw hC] at hval
      exact hΔ (by linear_combination hval)
    exact posPart_valueDivisor_sub hne

/-- Truncated counting transfer `N̄(r, w; f) = N̄(r, -(B - D * w) / (A - C * w); g)` when
`A - C * w ≠ 0`. -/
theorem truncatedLogCounting_coe_of_moebius_sub_ne_zero {f g : ℂ → ℂ} {A B C D w : ℂ}
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0) (hw : A - C * w ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    ValueDistribution.truncatedLogCounting f (w : WithTop ℂ) =
      ValueDistribution.truncatedLogCounting g ((-(B - D * w) / (A - C * w) : ℂ) : WithTop ℂ) := by
  rw [← logCounting_truncate₁_valueDivisor, ← logCounting_truncate₁_valueDivisor g,
    valueDivisor_coe_of_moebius_sub_ne_zero hg hg_nc hΔ hw hfg]

/-- Zero-divisor transfer `valueDivisor f 0 = valueDivisor g (-B / A)` when `A ≠ 0`. -/
theorem valueDivisor_zero_of_moebius_ne_zero {f g : ℂ → ℂ} {A B C D : ℂ}
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0) (hA : A ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    valueDivisor f 0 = valueDivisor g ((-B / A : ℂ) : WithTop ℂ) := by
  simpa using valueDivisor_coe_of_moebius_sub_ne_zero (w := 0) hg hg_nc hΔ (by simpa using hA) hfg

/-- Truncated zero-counting transfer `N̄(r, 0; f) = N̄(r, -B / A; g)` when `A ≠ 0`. -/
theorem truncatedLogCounting_zero_of_moebius_ne_zero {f g : ℂ → ℂ} {A B C D : ℂ}
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0) (hA : A ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    ValueDistribution.truncatedLogCounting f 0 =
      ValueDistribution.truncatedLogCounting g ((-B / A : ℂ) : WithTop ℂ) := by
  rw [← logCounting_truncate₁_valueDivisor, ← logCounting_truncate₁_valueDivisor g,
    valueDivisor_zero_of_moebius_ne_zero hg hg_nc hΔ hA hfg]

/-- Zero-divisor transfer `valueDivisor f 0 = valueDivisor g ⊤` when `A = 0`. -/
theorem valueDivisor_zero_of_moebius_eq_zero {f g : ℂ → ℂ} {A B C D : ℂ}
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0) (hA : A = 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    valueDivisor f 0 = valueDivisor g ⊤ := by
  simpa using valueDivisor_coe_of_moebius_sub_eq_zero (w := 0) hg hg_nc hΔ (by simp [hA]) hfg

/-- Truncated zero-counting transfer `N̄(r, 0; f) = N̄(r, ∞; g)` when `A = 0`. -/
theorem truncatedLogCounting_zero_of_moebius_eq_zero {f g : ℂ → ℂ} {A B C D : ℂ}
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0) (hA : A = 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    ValueDistribution.truncatedLogCounting f 0 = ValueDistribution.truncatedLogCounting g ⊤ := by
  rw [← logCounting_truncate₁_valueDivisor, ← logCounting_truncate₁_valueDivisor g,
    valueDivisor_zero_of_moebius_eq_zero hg hg_nc hΔ hA hfg]

/-- Divisor transfer `valueDivisor f (B / D) = valueDivisor g 0` when `D ≠ 0`. -/
theorem valueDivisor_div_const_of_moebius {f g : ℂ → ℂ} {A B C D : ℂ}
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0) (hD : D ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    valueDivisor f ((B / D : ℂ) : WithTop ℂ) = valueDivisor g 0 := by
  have hw : A - C * (B / D) ≠ 0 := by
    intro h0
    apply hΔ
    have hmul := congrArg (· * D) h0
    linear_combination hmul + C * (div_mul_cancel₀ B hD)
  have hval : -(B - D * (B / D)) / (A - C * (B / D)) = 0 := by
    rw [mul_div_cancel₀ B hD, sub_self, neg_zero, zero_div]
  rw [valueDivisor_coe_of_moebius_sub_ne_zero hg hg_nc hΔ hw hfg, hval]
  rfl

/-- Truncated counting transfer `N̄(r, B / D; f) = N̄(r, 0; g)` when `D ≠ 0`. -/
theorem truncatedLogCounting_div_const_of_moebius {f g : ℂ → ℂ} {A B C D : ℂ}
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0) (hD : D ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    ValueDistribution.truncatedLogCounting f ((B / D : ℂ) : WithTop ℂ) =
      ValueDistribution.truncatedLogCounting g 0 := by
  rw [← logCounting_truncate₁_valueDivisor, ← logCounting_truncate₁_valueDivisor g,
    valueDivisor_div_const_of_moebius hg hg_nc hΔ hD hfg]

/-! ### Section 4: Picard Exceptional-Value Dichotomy and Shared Fixed Point at `1` -/

/-- For any `h : ℂ → ℂ` and `a : WithTop ℂ`, either `valueDivisor h a = 0` (`a` is a Picard
exceptional value of `h`) or `h` attains `a` with positive multiplicity at some `z₀ : ℂ`. -/
theorem eq_zero_or_exists_pos_valueDivisor (h : ℂ → ℂ) (a : WithTop ℂ) :
    valueDivisor h a = 0 ∨ ∃ z₀ : ℂ, 0 < valueDivisor h a z₀ := by
  by_cases hex : ∃ z₀ : ℂ, 0 < valueDivisor h a z₀
  · exact Or.inr hex
  · push Not at hex
    refine Or.inl ?_
    ext z
    exact le_antisymm (hex z) (valueDivisor_apply_nonneg h a z)

/-- If `valueDivisor h a = 0`, then `ValueDistribution.truncatedLogCounting h a = 0`. -/
theorem truncatedLogCounting_eq_zero_of_valueDivisor_eq_zero {h : ℂ → ℂ} {a : WithTop ℂ}
    (h0 : valueDivisor h a = 0) :
    ValueDistribution.truncatedLogCounting h a = 0 := by
  rw [← logCounting_truncate₁_valueDivisor, h0]
  simp

/-- If `valueDivisor h a = 0`, then `ValueDistribution.logCounting h a = 0`. -/
theorem logCounting_eq_zero_of_valueDivisor_eq_zero {h : ℂ → ℂ} {a : WithTop ℂ}
    (h0 : valueDivisor h a = 0) :
    ValueDistribution.logCounting h a = 0 := by
  rw [← logCounting_valueDivisor, h0]
  simp

/-- Under `SharesIM f g a`, `a` is a Picard exceptional value of `f` if and only if `a` is a Picard
exceptional value of `g`. -/
theorem valueDivisor_eq_zero_iff_of_sharesIM {f g : ℂ → ℂ} {a : WithTop ℂ}
    (h : SharesIM f g a) :
    valueDivisor f a = 0 ↔ valueDivisor g a = 0 := by
  simp only [DFunLike.ext_iff, Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply,
    h.eq_zero_iff]

/-- **Shared-value fixed-point identity at `1`.**
If `f` and `g` share `1` ignoring multiplicities (`SharesIM f g 1`), `f` agrees codiscretely with
`(A * g + B) / (C * g + D)` (`A * D - B * C ≠ 0`), and `0 < valueDivisor f 1 z₀` at some `z₀ : ℂ`,
then `A + B = C + D` and `C + D ≠ 0`. -/
theorem add_eq_of_pos_valueDivisor_one_of_moebius {f g : ℂ → ℂ} {A B C D : ℂ} {z₀ : ℂ}
    (h1 : SharesIM f g 1)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D))
    (hz₀ : 0 < valueDivisor f 1 z₀) :
    A + B = C + D ∧ C + D ≠ 0 := by
  have hgz₀ : 0 < valueDivisor g 1 z₀ := (h1.pos_iff z₀).mp hz₀
  have h1_coe : (1 : WithTop ℂ) = ((1 : ℂ) : WithTop ℂ) := rfl
  have hAC : A - C * 1 ≠ 0 := by
    intro hAC0
    have hdiv := valueDivisor_coe_of_moebius_sub_eq_zero hg hg_nc hΔ hAC0 hfg
    rw [← h1_coe] at hdiv
    have hg_top : 0 < valueDivisor g ⊤ z₀ := hdiv ▸ hz₀
    have hg_one_zero : valueDivisor g ((1 : ℂ) : WithTop ℂ) z₀ = 0 :=
      valueDivisor_eq_zero_of_pos_of_ne WithTop.top_ne_coe hg_top
    rw [← h1_coe] at hg_one_zero
    omega
  have hdiv := valueDivisor_coe_of_moebius_sub_ne_zero hg hg_nc hΔ hAC hfg
  rw [← h1_coe] at hdiv
  have hg_u : 0 < valueDivisor g ((-(B - D * 1) / (A - C * 1) : ℂ) : WithTop ℂ) z₀ := hdiv ▸ hz₀
  have hu_eq : (-(B - D * 1) / (A - C * 1) : ℂ) = 1 := by
    by_contra hne
    have hne_coe : ((-(B - D * 1) / (A - C * 1) : ℂ) : WithTop ℂ) ≠ ((1 : ℂ) : WithTop ℂ) :=
      fun hc ↦ hne (WithTop.coe_inj.mp hc)
    have hg_one_zero : valueDivisor g ((1 : ℂ) : WithTop ℂ) z₀ = 0 :=
      valueDivisor_eq_zero_of_pos_of_ne hne_coe hg_u
    rw [← h1_coe] at hg_one_zero
    omega
  have hAB_CD : A + B = C + D := by
    have hm := (div_eq_one_iff_eq hAC).mp hu_eq
    linear_combination -hm
  refine ⟨hAB_CD, fun hCD0 ↦ hΔ ?_⟩
  linear_combination (A - C) * hCD0 - C * hAB_CD

/-- **Picard exceptional-value ("evP") dichotomy at `1` for Möbius-related functions sharing `1`
IM.** Either `valueDivisor f 1 = 0` (so `N̄(r, 1; f) = N̄(r, 1; g) = 0`), or `f` and `g` attain `1`
at a common point `z₀` and the Möbius coefficients satisfy `A + B = C + D` with `C + D ≠ 0`. -/
theorem valueDivisor_one_eq_zero_or_add_eq_of_moebius {f g : ℂ → ℂ} {A B C D : ℂ}
    (h1 : SharesIM f g 1)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    valueDivisor f 1 = 0 ∨
      ((∃ z₀ : ℂ, 0 < valueDivisor f 1 z₀) ∧ A + B = C + D ∧ C + D ≠ 0) := by
  rcases eq_zero_or_exists_pos_valueDivisor f 1 with h0 | ⟨z₀, hz₀⟩
  · exact Or.inl h0
  · obtain ⟨hAB, hCD⟩ := add_eq_of_pos_valueDivisor_one_of_moebius h1 hg hg_nc hΔ hfg hz₀
    exact Or.inr ⟨⟨z₀, hz₀⟩, hAB, hCD⟩

end Papers.arxiv_2403_17033
