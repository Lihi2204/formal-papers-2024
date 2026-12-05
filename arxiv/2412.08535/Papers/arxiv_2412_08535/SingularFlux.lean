module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Carrillo, Tommaso Lorenzi, and
   Fiona R. Macfarlane, "Spatial segregation across travelling fronts in individual-based and
   continuum models for the growth of heterogeneous cell populations", arXiv:2412.08535v2 (source
   dated 2025-04-03), https://arxiv.org/abs/2412.08535v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Singular Dissipative Phase-Plane Ordinary Differential Equation

Existence, uniqueness, quadratic energy balance, linear upper bounds, and strict parameter
monotonicity under standard Lean axioms for the singular dissipative ordinary differential equation
`Y'(s) = h(s) / Y(s) - γ` with `Y(0) = 0` on `[0, b)`.

## Main declarations

- `IsSingularFluxSol`, `IsSingularFluxSolOn`: predicates for positive solutions of
  `Y'(s) = h(s) / Y(s) - γ` with `Y(0) = 0` on `[0, b)` and `[0, d]`.
- `eqOn_of_isSingularFluxSolOn`, `eqOn_of_isSingularFluxSol`: uniqueness via the dissipative
  squared-difference Lyapunov energy `(Y₁ - Y₂)^2`.
- `isSingularFluxSol_strictAnti_param`, `isSingularFluxSol_sub_lt_param`: strict parameter
  antitonicity and global Lipschitz bound `0 < Y₁(s) - Y₂(s) < (γ₂ - γ₁) s`.
- `isSingularFluxSol_energy`, `isSingularFluxSol_le_linear`: quadratic energy balance and linear
  upper bound `Y(s) ≤ √C₁ * s`.

## Source correspondence

Corresponds to `ArxivVersion.tex` (`arXiv:2412.08535v2`):
- Section 3 (`\label{sec:section4}`, Steps 1 and 8 of `\label{th:theo1}`) and Appendix B:
  singular phase-plane reduction underlying the rear travelling-wave profile and its wave-speed
  monotonicity.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Real Set Topology
open scoped intervalIntegral

namespace Papers.arxiv_2412_08535

/-! ### 1. General Singular Dissipative Phase-Plane ODE -/

/-- A positive continuous solution `Y` of the singular dissipative phase-plane ODE
`Y'(s) = h(s) / Y(s) - γ` with `Y(0) = 0` on the half-open interval `[0, b)`. -/
@[expose] def IsSingularFluxSol (h : ℝ → ℝ) (b γ : ℝ) (Y : ℝ → ℝ) : Prop :=
  ContinuousOn Y (Ico 0 b) ∧ Y 0 = 0 ∧
    (∀ s ∈ Ioo 0 b, 0 < Y s) ∧ (∀ s ∈ Ioo 0 b, HasDerivAt Y (h s / Y s - γ) s)

/-- A positive continuous solution `Y` of `Y'(s) = h(s) / Y(s) - γ` with `Y(0) = 0` on the
compact interval `[0, d]`, strictly positive on `(0, d]`. -/
@[expose] def IsSingularFluxSolOn (h : ℝ → ℝ) (d γ : ℝ) (Y : ℝ → ℝ) : Prop :=
  ContinuousOn Y (Icc 0 d) ∧ Y 0 = 0 ∧
    (∀ s ∈ Ioc 0 d, 0 < Y s) ∧ (∀ s ∈ Ioo 0 d, HasDerivAt Y (h s / Y s - γ) s)

@[simp, grind =]
theorem isSingularFluxSol_iff (h : ℝ → ℝ) (b γ : ℝ) (Y : ℝ → ℝ) :
    IsSingularFluxSol h b γ Y ↔
      ContinuousOn Y (Ico 0 b) ∧ Y 0 = 0 ∧
        (∀ s ∈ Ioo 0 b, 0 < Y s) ∧ (∀ s ∈ Ioo 0 b, HasDerivAt Y (h s / Y s - γ) s) := by rfl

@[simp, grind =]
theorem isSingularFluxSolOn_iff (h : ℝ → ℝ) (d γ : ℝ) (Y : ℝ → ℝ) :
    IsSingularFluxSolOn h d γ Y ↔
      ContinuousOn Y (Icc 0 d) ∧ Y 0 = 0 ∧
        (∀ s ∈ Ioc 0 d, 0 < Y s) ∧ (∀ s ∈ Ioo 0 d, HasDerivAt Y (h s / Y s - γ) s) := by rfl

/-- Restricts a solution on `[0, b)` to a compact subinterval `[0, d]` for `d ∈ (0, b)`. -/
theorem IsSingularFluxSol.toOn {h : ℝ → ℝ} {b d γ : ℝ} {Y : ℝ → ℝ}
    (hd : d ∈ Ioo 0 b) (hY : IsSingularFluxSol h b γ Y) : IsSingularFluxSolOn h d γ Y :=
  ⟨hY.1.mono (Icc_subset_Ico_right hd.2), hY.2.1,
    fun s hs ↦ hY.2.2.1 s ⟨hs.1, hs.2.trans_lt hd.2⟩,
    fun s hs ↦ hY.2.2.2 s ⟨hs.1, hs.2.trans hd.2⟩⟩

private lemma antitoneOn_Icc_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hle : ∀ t ∈ Ioo a b, f' t ≤ 0) : AntitoneOn f (Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b) hf
    (fun t ht ↦ (hf' t (by simpa [interior_Icc] using ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      have ht' : t ∈ Ioo a b := by simpa [interior_Icc] using ht
      rw [(hf' t ht').deriv]; exact hle t ht')

private lemma monotoneOn_Icc_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hge : ∀ t ∈ Ioo a b, 0 ≤ f' t) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b) hf
    (fun t ht ↦ (hf' t (by simpa [interior_Icc] using ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      have ht' : t ∈ Ioo a b := by simpa [interior_Icc] using ht
      rw [(hf' t ht').deriv]; exact hge t ht')

/-- Last zero `s₀ ∈ [a, b)` of a continuous function `D` with `D a ≤ 0` and `0 < D b`. -/
private lemma exists_last_nonpos {D : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hD_cont : ContinuousOn D (Icc a b)) (hDa : D a ≤ 0) (hDb : 0 < D b) :
    ∃ s₀ ∈ Ico a b, D s₀ = 0 ∧ ∀ u ∈ Ioc s₀ b, 0 < D u := by
  let S : Set ℝ := {u ∈ Icc a b | D u ≤ 0}
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, hab⟩, hDa⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ hu ↦ hu.1.2⟩
  let s₀ : ℝ := sSup S
  have hs₀_mem : s₀ ∈ Icc a b :=
    ⟨le_csSup hS_bdd ⟨⟨le_rfl, hab⟩, hDa⟩, csSup_le hS_ne fun _ hu ↦ hu.1.2⟩
  have hS_closed : IsClosed S := by
    have : S = Icc a b ∩ (Icc a b ∩ D ⁻¹' Iic 0) := by ext u; simp [S]
    rw [this]
    exact isClosed_Icc.inter (hD_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
  have hs₀_S : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hs₀_lt : s₀ < b := lt_of_le_of_ne hs₀_mem.2 fun heq ↦ by linarith [heq ▸ hs₀_S.2]
  have hD_pos : ∀ u ∈ Ioc s₀ b, 0 < D u := fun u hu ↦ by
    by_contra hle; push Not at hle
    exact not_le.mpr hu.1 (le_csSup hS_bdd ⟨⟨hs₀_mem.1.trans hu.1.le, hu.2⟩, hle⟩)
  have hD_s₀ : D s₀ = 0 := by
    refine le_antisymm hs₀_S.2 ?_
    have hmem : Icc a b ∈ 𝓝[>] s₀ :=
      Filter.mem_of_superset (Icc_mem_nhdsGT hs₀_lt) (Icc_subset_Icc_left hs₀_mem.1)
    exact ge_of_tendsto ((hD_cont s₀ hs₀_mem).mono_left (nhdsWithin_le_of_mem hmem)) (by
      filter_upwards [Ioc_mem_nhdsGT hs₀_lt] with u hu; exact (hD_pos u hu).le)
  exact ⟨s₀, ⟨hs₀_mem.1, hs₀_lt⟩, hD_s₀, hD_pos⟩

/-- **Uniqueness on `[0, d]`**: any two positive solutions of `Y'(s) = h(s) / Y(s) - γ` with
`Y(0) = 0` and `h > 0` on `(0, d)` coincide on `[0, d]`. -/
theorem eqOn_of_isSingularFluxSolOn {h : ℝ → ℝ} {d γ : ℝ} {Y₁ Y₂ : ℝ → ℝ}
    (hh_pos : ∀ s ∈ Ioo 0 d, 0 < h s)
    (hY₁ : IsSingularFluxSolOn h d γ Y₁) (hY₂ : IsSingularFluxSolOn h d γ Y₂) :
    EqOn Y₁ Y₂ (Icc 0 d) := fun s hs ↦ by
  let E : ℝ → ℝ := fun t ↦ (Y₁ t - Y₂ t) ^ 2
  have hE_anti : AntitoneOn E (Icc 0 d) := antitoneOn_Icc_of_hasDerivAt_nonpos
    (f' := fun t ↦ -2 * h t * (Y₁ t - Y₂ t) ^ 2 / (Y₁ t * Y₂ t))
    ((hY₁.1.sub hY₂.1).pow 2)
    (fun t ht ↦ by
      have h1 : Y₁ t ≠ 0 := (hY₁.2.2.1 t (Ioo_subset_Ioc_self ht)).ne'
      have h2 : Y₂ t ≠ 0 := (hY₂.2.2.1 t (Ioo_subset_Ioc_self ht)).ne'
      convert ((hY₁.2.2.2 t ht).sub (hY₂.2.2.2 t ht)).pow 2 using 1
      simp only [Pi.sub_apply, Nat.cast_ofNat]; field_simp; ring)
    (fun t ht ↦ div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [hh_pos t ht, sq_nonneg (Y₁ t - Y₂ t)])
      (mul_pos (hY₁.2.2.1 t (Ioo_subset_Ioc_self ht))
        (hY₂.2.2.1 t (Ioo_subset_Ioc_self ht))).le)
  have hEs_le : E s ≤ E 0 := hE_anti ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1
  have hE0 : E 0 = 0 := by simp [E, hY₁.2.1, hY₂.2.1]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hEs_le.trans_eq hE0) (sq_nonneg _)))

/-- **Uniqueness on `[0, b)`**: any two positive solutions of `Y'(s) = h(s) / Y(s) - γ` with
`Y(0) = 0` and `h > 0` on `(0, b)` coincide on `[0, b)`. -/
theorem eqOn_of_isSingularFluxSol {h : ℝ → ℝ} {b γ : ℝ} {Y₁ Y₂ : ℝ → ℝ}
    (hh_pos : ∀ s ∈ Ioo 0 b, 0 < h s)
    (hY₁ : IsSingularFluxSol h b γ Y₁) (hY₂ : IsSingularFluxSol h b γ Y₂) :
    EqOn Y₁ Y₂ (Ico 0 b) := fun s hs ↦ by
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rw [hY₁.2.1, hY₂.2.1]
  · exact eqOn_of_isSingularFluxSolOn (d := s) (fun t ht ↦ hh_pos t ⟨ht.1, ht.2.trans hs.2⟩)
      (IsSingularFluxSol.toOn ⟨hs_pos, hs.2⟩ hY₁)
      (IsSingularFluxSol.toOn ⟨hs_pos, hs.2⟩ hY₂) ⟨hs.1, le_rfl⟩

/-- **Strict parameter antitone comparison**: increasing the dissipation parameter `γ` strictly
decreases the positive solution `Y` at every `s ∈ (0, b)`. -/
theorem isSingularFluxSol_strictAnti_param {h : ℝ → ℝ} {b γ₁ γ₂ : ℝ} {Y₁ Y₂ : ℝ → ℝ}
    (hγ : γ₁ < γ₂) (hh_pos : ∀ s ∈ Ioo 0 b, 0 < h s)
    (hY₁ : IsSingularFluxSol h b γ₁ Y₁) (hY₂ : IsSingularFluxSol h b γ₂ Y₂)
    {s : ℝ} (hs : s ∈ Ioo 0 b) : Y₂ s < Y₁ s := by
  have hle : ∀ t ∈ Ico 0 b, Y₂ t ≤ Y₁ t := fun t ht ↦ by
    by_contra hlt; push Not at hlt
    let D : ℝ → ℝ := fun u ↦ Y₂ u - Y₁ u
    have hD_cont : ContinuousOn D (Icc 0 t) := (hY₂.1.sub hY₁.1).mono (Icc_subset_Ico_right ht.2)
    obtain ⟨s₀, hs₀, hD_s₀, hD_pos⟩ := exists_last_nonpos ht.1 hD_cont
      (by simp [D, hY₁.2.1, hY₂.2.1]) (sub_pos.mpr hlt)
    obtain ⟨c, hc, hcmvt⟩ := exists_hasDerivAt_eq_slope D
      (fun u ↦ h u * (Y₁ u - Y₂ u) / (Y₁ u * Y₂ u) - (γ₂ - γ₁)) hs₀.2
      (hD_cont.mono (Icc_subset_Icc_left hs₀.1)) fun u hu ↦ by
        have hu_b : u ∈ Ioo 0 b := ⟨hs₀.1.trans_lt hu.1, hu.2.trans ht.2⟩
        have h1 : Y₁ u ≠ 0 := (hY₁.2.2.1 u hu_b).ne'
        have h2 : Y₂ u ≠ 0 := (hY₂.2.2.1 u hu_b).ne'
        convert (hY₂.2.2.2 u hu_b).sub (hY₁.2.2.2 u hu_b) using 1; field_simp; ring
    have hc_b : c ∈ Ioo 0 b := ⟨hs₀.1.trans_lt hc.1, hc.2.trans ht.2⟩
    have hdiv : h c * (Y₁ c - Y₂ c) / (Y₁ c * Y₂ c) < 0 :=
      div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (hh_pos c hc_b) (by linarith [hD_pos c (Ioo_subset_Ioc_self hc)]))
        (mul_pos (hY₁.2.2.1 c hc_b) (hY₂.2.2.1 c hc_b))
    have hslope_pos : 0 < (D t - D s₀) / (t - s₀) :=
      div_pos (by linarith [hD_s₀, hlt]) (sub_pos.mpr hs₀.2)
    linarith
  by_contra hge
  have heq : Y₁ s = Y₂ s := le_antisymm (not_lt.mp hge) (hle s (Ioo_subset_Ico_self hs))
  have hd : HasDerivAt (fun u ↦ Y₁ u - Y₂ u) (γ₂ - γ₁) s := by
    convert (hY₁.2.2.2 s hs).sub (hY₂.2.2.2 s hs) using 1; rw [heq]; ring
  have hneg_ev : ∀ᶠ t in 𝓝[<] (0 : ℝ),
      0 < t⁻¹ * ((Y₁ (s + t) - Y₂ (s + t)) - (Y₁ s - Y₂ s)) := by
    simpa only [smul_eq_mul] using hd.tendsto_slope_zero_left.eventually
      (lt_mem_nhds (sub_pos.mpr hγ))
  have hmem : ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ Ioo (-s) 0 := Ioo_mem_nhdsLT (neg_lt_zero.mpr hs.1)
  obtain ⟨t, ht_neg, ht_slope⟩ := (hmem.and hneg_ev).exists
  have hnonpos : t⁻¹ * ((Y₁ (s + t) - Y₂ (s + t)) - (Y₁ s - Y₂ s)) ≤ 0 := by
    rw [heq, sub_self, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_lt_zero.mpr ht_neg.2).le
      (sub_nonneg.mpr (hle (s + t) ⟨by linarith [ht_neg.1], by linarith [ht_neg.2, hs.2]⟩))
  linarith

/-- **Global parameter Lipschitz bound**: for `γ₁ < γ₂` and `h > 0` on `(0, b)`, the difference of
solutions satisfies `Y₁(s) - Y₂(s) < (γ₂ - γ₁) * s` for all `s ∈ (0, b)`. -/
theorem isSingularFluxSol_sub_lt_param {h : ℝ → ℝ} {b γ₁ γ₂ : ℝ} {Y₁ Y₂ : ℝ → ℝ}
    (hγ : γ₁ < γ₂) (hh_pos : ∀ s ∈ Ioo 0 b, 0 < h s)
    (hY₁ : IsSingularFluxSol h b γ₁ Y₁) (hY₂ : IsSingularFluxSol h b γ₂ Y₂)
    {s : ℝ} (hs : s ∈ Ioo 0 b) : Y₁ s - Y₂ s < (γ₂ - γ₁) * s := by
  let g : ℝ → ℝ := fun t ↦ (Y₁ t - Y₂ t) - (γ₂ - γ₁) * t
  obtain ⟨c, hc, hcmvt⟩ := exists_hasDerivAt_eq_slope g
    (fun t ↦ -(h t * (Y₁ t - Y₂ t) / (Y₁ t * Y₂ t))) hs.1
    (((hY₁.1.sub hY₂.1).sub (continuousOn_const.mul continuousOn_id)).mono
      (Icc_subset_Ico_right hs.2))
    fun t ht ↦ by
      have ht_b : t ∈ Ioo 0 b := ⟨ht.1, ht.2.trans hs.2⟩
      have h1 : Y₁ t ≠ 0 := (hY₁.2.2.1 t ht_b).ne'
      have h2 : Y₂ t ≠ 0 := (hY₂.2.2.1 t ht_b).ne'
      have hlin : HasDerivAt (fun u : ℝ ↦ (γ₂ - γ₁) * u) (γ₂ - γ₁) t := by
        simpa using (hasDerivAt_id t).const_mul (γ₂ - γ₁)
      convert ((hY₁.2.2.2 t ht_b).sub (hY₂.2.2.2 t ht_b)).sub hlin using 1; field_simp; ring
  have hc_b : c ∈ Ioo 0 b := ⟨hc.1, hc.2.trans hs.2⟩
  have hpos : 0 < h c * (Y₁ c - Y₂ c) / (Y₁ c * Y₂ c) :=
    div_pos (mul_pos (hh_pos c hc_b)
      (sub_pos.mpr (isSingularFluxSol_strictAnti_param hγ hh_pos hY₁ hY₂ hc_b)))
      (mul_pos (hY₁.2.2.1 c hc_b) (hY₂.2.2.1 c hc_b))
  have hg0 : g 0 = 0 := by simp [g, hY₁.2.1, hY₂.2.1]
  have hgs : g s / s < 0 := by simpa [hg0] using hcmvt.symm.trans_lt (neg_lt_zero.mpr hpos)
  have hgs_neg : g s < 0 := by
    have := mul_neg_of_neg_of_pos hgs hs.1; rwa [div_mul_cancel₀ _ hs.1.ne'] at this
  linarith [show g s = (Y₁ s - Y₂ s) - (γ₂ - γ₁) * s from rfl]

/-- **Energy balance**: multiplying `Y' = h / Y - γ` by `Y` and integrating from `0` to `s` gives
`(1 / 2) * Y(s)^2 + γ * ∫ t in 0..s, Y t = ∫ t in 0..s, h t` for all `s ∈ [0, b)`. -/
theorem isSingularFluxSol_energy {h : ℝ → ℝ} {b γ : ℝ} {Y : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Icc 0 b))
    (hY : IsSingularFluxSol h b γ Y) {s : ℝ} (hs : s ∈ Ico 0 b) :
    (1 / 2 : ℝ) * (Y s) ^ 2 + γ * ∫ t in (0 : ℝ)..s, Y t = ∫ t in (0 : ℝ)..s, h t := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · simp [hY.2.1]
  · let E : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (Y t) ^ 2
    have hY_cont_s : ContinuousOn Y (Icc 0 s) := hY.1.mono (Icc_subset_Ico_right hs.2)
    have hh_cont_s : ContinuousOn h (Icc 0 s) := hh_cont.mono (Icc_subset_Icc_right hs.2.le)
    have hdiff_cont : ContinuousOn (fun t ↦ h t - γ * Y t) (Icc 0 s) :=
      hh_cont_s.sub (continuousOn_const.mul hY_cont_s)
    have hint0 : IntervalIntegrable (fun t ↦ h t - γ * Y t) volume 0 s :=
      hdiff_cont.intervalIntegrable_of_Icc hs.1
    have hE_ftc : ∀ a ∈ Ioo 0 s, E s - E a = ∫ t in a..s, (h t - γ * Y t) := fun a ha ↦
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.2.le
        ((continuousOn_const.mul (hY_cont_s.pow 2)).mono (Icc_subset_Icc_left ha.1.le))
        (fun t ht ↦ by
          have ht_b : t ∈ Ioo 0 b := ⟨ha.1.trans ht.1, ht.2.trans hs.2⟩
          have hYt : Y t ≠ 0 := (hY.2.2.1 t ht_b).ne'
          convert ((hY.2.2.2 t ht_b).pow 2).const_mul (1 / 2 : ℝ) using 1
          simp only [Nat.cast_ofNat]; field_simp; ring)
        ((hdiff_cont.mono (Icc_subset_Icc_left ha.1.le)).intervalIntegrable_of_Icc ha.2.le)).symm
    have h_int_tend : Tendsto (fun a ↦ ∫ t in a..s, (h t - γ * Y t)) (𝓝[>] 0)
        (𝓝 (∫ t in (0 : ℝ)..s, (h t - γ * Y t))) := by
      have h1 : ContinuousOn (fun a ↦ ∫ t in (0 : ℝ)..a, (h t - γ * Y t)) (Icc 0 s) := by
        have hp := intervalIntegral.continuousOn_primitive_interval' hint0
          (by rw [uIcc_of_le hs.1]; exact ⟨le_rfl, hs.1⟩)
        rwa [uIcc_of_le hs.1] at hp
      have hcont_prim : ContinuousOn (fun a ↦ ∫ t in a..s, (h t - γ * Y t)) (Icc 0 s) :=
        ((continuousOn_const (c := ∫ t in (0 : ℝ)..s, (h t - γ * Y t))).sub h1).congr
          fun a ha ↦ by
            have h0a := hint0.mono_set (by
              rw [uIcc_of_le ha.1, uIcc_of_le hs.1]; exact Icc_subset_Icc_right ha.2)
            have has := hint0.mono_set (by
              rw [uIcc_of_le ha.2, uIcc_of_le hs.1]; exact Icc_subset_Icc_left ha.1)
            change ∫ t in a..s, (h t - γ * Y t) =
              (∫ t in (0 : ℝ)..s, (h t - γ * Y t)) - ∫ t in (0 : ℝ)..a, (h t - γ * Y t)
            linarith [intervalIntegral.integral_add_adjacent_intervals h0a has]
      exact (hcont_prim 0 ⟨le_rfl, hs.1⟩).mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hs_pos))
    have hE_tend : Tendsto (fun a ↦ E s - E a) (𝓝[>] 0) (𝓝 (E s - E 0)) :=
      tendsto_const_nhds.sub (((continuousOn_const.mul (hY_cont_s.pow 2)) 0
        ⟨le_rfl, hs.1⟩).mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hs_pos)))
    have hEq_lim : E s - E 0 = ∫ t in (0 : ℝ)..s, (h t - γ * Y t) :=
      tendsto_nhds_unique_of_eventuallyEq hE_tend h_int_tend (by
        filter_upwards [Ioo_mem_nhdsGT hs_pos] with a ha; exact hE_ftc a ha)
    have hE0 : E 0 = 0 := by simp [E, hY.2.1]
    rw [hE0, sub_zero,
      intervalIntegral.integral_sub (hh_cont_s.intervalIntegrable_of_Icc hs.1)
        ((hY_cont_s.intervalIntegrable_of_Icc hs.1).const_mul γ),
      intervalIntegral.integral_const_mul] at hEq_lim
    linarith [show E s = (1 / 2 : ℝ) * (Y s) ^ 2 from rfl]

/-- **Linear upper bound**: if `0 ≤ γ` and `h(t) ≤ C₁ * t` on `[0, b]` with `0 ≤ C₁`, then
`Y(s) ≤ √C₁ * s` for all `s ∈ [0, b)`. -/
theorem isSingularFluxSol_le_linear {h : ℝ → ℝ} {b γ C₁ : ℝ} {Y : ℝ → ℝ}
    (hγ : 0 ≤ γ) (hC₁ : 0 ≤ C₁) (hh_cont : ContinuousOn h (Icc 0 b))
    (hh_le : ∀ t ∈ Icc 0 b, h t ≤ C₁ * t)
    (hY : IsSingularFluxSol h b γ Y) {s : ℝ} (hs : s ∈ Ico 0 b) : Y s ≤ √C₁ * s := by
  have hen := isSingularFluxSol_energy hh_cont hY hs
  have hY_nonneg : ∀ t ∈ Icc 0 s, 0 ≤ Y t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hY.2.1]
    · exact (hY.2.2.1 t ⟨ht_pos, ht.2.trans_lt hs.2⟩).le
  have hint_Y_nn : 0 ≤ ∫ t in (0 : ℝ)..s, Y t :=
    intervalIntegral.integral_nonneg hs.1 hY_nonneg
  have hint_h_le : ∫ t in (0 : ℝ)..s, h t ≤ ∫ t in (0 : ℝ)..s, C₁ * t :=
    intervalIntegral.integral_mono_on hs.1
      ((hh_cont.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 s)
      fun t ht ↦ hh_le t ⟨ht.1, ht.2.trans hs.2.le⟩
  have hint_lin : ∫ t in (0 : ℝ)..s, C₁ * t = (1 / 2 : ℝ) * C₁ * s ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have hsq : (Y s) ^ 2 ≤ (√C₁ * s) ^ 2 := by
    rw [mul_pow, sq_sqrt hC₁]; nlinarith [mul_nonneg hγ hint_Y_nn]
  nlinarith [sq_nonneg (Y s - √C₁ * s), hY_nonneg s ⟨hs.1, le_rfl⟩,
    mul_nonneg (sqrt_nonneg C₁) hs.1]

end Papers.arxiv_2412_08535
