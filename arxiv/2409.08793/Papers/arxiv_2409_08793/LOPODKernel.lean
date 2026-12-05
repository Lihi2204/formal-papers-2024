module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toby van Gastelen, Wouter Edeling, Benjamin
   Sanderse, "Modeling Advection-Dominated Flows with Space-Local Reduced-Order Models",
   arXiv:2409.08793, https://arxiv.org/abs/2409.08793. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08793.GPOD
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Overlapping Space-Local POD (LO-POD) Kernel and Post-Processing

Formalization of the 1D partition-of-unity kernel and post-processing step in Section 3.3
("Local POD with overlapping subdomains") of Toby van Gastelen, Wouter Edeling, and
Benjamin Sanderse, *Modeling Advection-Dominated Flows with Space-Local Reduced-Order Models*
(`arXiv:2409.08793`):

1. **Sine-squared kernel**: `unitSinKernel`, equivalence with the source formula
   `unitSinKernel_eq_paper_formula`, explicit derivative `unitSinKernelDeriv`, boundary vanishing
   at `0` and `2`, everywhere differentiability `hasDerivAt_unitSinKernel`, and continuity.
2. **Periodic 1D partition of unity**: `lopodKernel1D`, periodicity `lopodKernel1D_add_period`,
   shift symmetry `lopodKernel1D_shift`, differentiability `differentiable_lopodKernel1D`, and
   exact partition of unity `sum_lopodKernel1D_eq_one`.
3. **Post-processing and midpoint recovery**: `lopodPostProcessCoeff`, exact recovery
   `sum_lopodPostProcessCoeff_eq` and `sum_lopodPostProcessCoeff_fdBoxBasis_eq`, plus exactness
   of the cellwise midpoint rule on box-basis expansions.

## Main declarations

* `Papers.arxiv_2409_08793.unitSinKernel`, `Papers.arxiv_2409_08793.unitSinKernelDeriv`,
  `Papers.arxiv_2409_08793.unitSinKernel_eq_paper_formula`,
  `Papers.arxiv_2409_08793.hasDerivAt_unitSinKernel`,
  `Papers.arxiv_2409_08793.differentiable_unitSinKernel`,
  `Papers.arxiv_2409_08793.continuous_unitSinKernel`.
* `Papers.arxiv_2409_08793.lopodKernel1D`, `Papers.arxiv_2409_08793.lopodKernel1D_nonneg`,
  `Papers.arxiv_2409_08793.lopodKernel1D_add_period`,
  `Papers.arxiv_2409_08793.lopodKernel1D_shift`,
  `Papers.arxiv_2409_08793.differentiable_lopodKernel1D`,
  `Papers.arxiv_2409_08793.sum_lopodKernel1D_eq_one`.
* `Papers.arxiv_2409_08793.lopodPostProcessCoeff`,
  `Papers.arxiv_2409_08793.sum_lopodPostProcessCoeff_eq`,
  `Papers.arxiv_2409_08793.sum_lopodPostProcessCoeff_fdBoxBasis_eq`,
  `Papers.arxiv_2409_08793.sum_lopodMidpointCoeff_eq`.

## Source correspondence

* `main.tex`, Section 3.3 (lines 514–555):
  * `\eqref{eq:kernel_constraint}` and kernel formula (lines 522–533): `unitSinKernel`,
    `unitSinKernel_eq_paper_formula`, `lopodKernel1D`, `sum_lopodKernel1D_eq_one`.
  * `\eqref{eq:post_processing}` and midpoint approximation (lines 544–547):
    `lopodPostProcessCoeff`, `sum_lopodPostProcessCoeff_eq`,
    `sum_lopodPostProcessCoeff_fdBoxBasis_eq`, `sum_lopodMidpointCoeff_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_08793

open MeasureTheory Finset Filter Topology
open scoped BigOperators

section LOPODKernel

/-- Canonical 2-interval unit-step sine-squared kernel supported on `[0, 2)`:
`sin²(π s / 2)` on `[0, 1)` and `sin²(π (s - 1) / 2 + π / 2)` on `[1, 2)`. -/
noncomputable def unitSinKernel (s : ℝ) : ℝ :=
  if 0 ≤ s ∧ s < 1 then Real.sin (Real.pi * s / 2) ^ 2
  else if 1 ≤ s ∧ s < 2 then Real.sin (Real.pi * (s - 1) / 2 + Real.pi / 2) ^ 2
  else 0

/-- Definitional expansion of `unitSinKernel`. -/
theorem unitSinKernel_def (s : ℝ) :
    unitSinKernel s =
      if 0 ≤ s ∧ s < 1 then Real.sin (Real.pi * s / 2) ^ 2
      else if 1 ≤ s ∧ s < 2 then Real.sin (Real.pi * (s - 1) / 2 + Real.pi / 2) ^ 2
      else 0 := rfl

/-- Exact equivalence with the paper's signed-denominator formula on `[α₀, α₂)`:
`(x - α₀) / (α₀ - α₁) = -(x - α₀) / (α₁ - α₀)` has equal `sin²` value. -/
theorem unitSinKernel_eq_paper_formula {α₀ α₁ α₂ x : ℝ}
    (h01 : α₀ < α₁) (h12 : α₁ < α₂) (hstep : α₁ - α₀ = α₂ - α₁) :
    unitSinKernel ((x - α₀) / (α₁ - α₀)) =
      if α₀ ≤ x ∧ x < α₁ then
        Real.sin (1 / 2 * ((x - α₀) / (α₀ - α₁)) * Real.pi) ^ 2
      else if α₁ ≤ x ∧ x < α₂ then
        Real.sin (1 / 2 * ((x - α₁) / (α₂ - α₁)) * Real.pi + 1 / 2 * Real.pi) ^ 2
      else 0 := by
  have hΔ : 0 < α₁ - α₀ := sub_pos.mpr h01
  have h1 : (0 ≤ (x - α₀) / (α₁ - α₀) ∧ (x - α₀) / (α₁ - α₀) < 1) ↔ α₀ ≤ x ∧ x < α₁ := by
    rw [le_div_iff₀ hΔ, div_lt_one hΔ, zero_mul, sub_nonneg, sub_lt_iff_lt_add, sub_add_cancel]
  have h2 : (1 ≤ (x - α₀) / (α₁ - α₀) ∧ (x - α₀) / (α₁ - α₀) < 2) ↔ α₁ ≤ x ∧ x < α₂ := by
    rw [le_div_iff₀ hΔ, div_lt_iff₀ hΔ, one_mul, le_sub_iff_add_le, sub_lt_iff_lt_add]
    have hlo : (α₁ - α₀) + α₀ = α₁ := by ring
    have hhi : 2 * (α₁ - α₀) + α₀ = α₂ := by linarith
    rw [hlo, hhi]
  rw [unitSinKernel_def]
  by_cases ha : α₀ ≤ x ∧ x < α₁
  · have ha' := h1.mpr ha
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha' h), ite_eq_left_iff.mpr (fun h ↦ absurd ha h)]
    have harg : Real.pi * ((x - α₀) / (α₁ - α₀)) / 2 =
        -(1 / 2 * ((x - α₀) / (α₀ - α₁)) * Real.pi) := by
      have hne : α₁ - α₀ ≠ 0 := hΔ.ne'
      have hne' : α₀ - α₁ ≠ 0 := sub_ne_zero.mpr h01.ne
      field_simp [hne, hne']
      linarith
    rw [harg, Real.sin_neg, neg_sq]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (h1.mp h) ha),
      ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]
    by_cases hb : α₁ ≤ x ∧ x < α₂
    · have hb' := h2.mpr hb
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hb' h), ite_eq_left_iff.mpr (fun h ↦ absurd hb h)]
      have harg : Real.pi * ((x - α₀) / (α₁ - α₀) - 1) / 2 + Real.pi / 2 =
          1 / 2 * ((x - α₁) / (α₂ - α₁)) * Real.pi + 1 / 2 * Real.pi := by
        have hne : α₁ - α₀ ≠ 0 := hΔ.ne'
        have hne2 : α₂ - α₁ ≠ 0 := (sub_pos.mpr h12).ne'
        rw [← hstep]
        field_simp [hne, hne2]
        ring
      rw [harg]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (h2.mp h) hb),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hb)]

/-- On `[0, 2)`, `unitSinKernel s` simplifies to `Real.sin (Real.pi * s / 2) ^ 2`. -/
theorem unitSinKernel_eq_ite (s : ℝ) :
    unitSinKernel s = if 0 ≤ s ∧ s < 2 then Real.sin (Real.pi * s / 2) ^ 2 else 0 := by
  dsimp [unitSinKernel]
  by_cases h1 : 0 ≤ s ∧ s < 1 <;> by_cases h2 : 1 ≤ s ∧ s < 2 <;> by_cases h3 : 0 ≤ s ∧ s < 2
  · exfalso; linarith [h1.2, h2.1]
  · exfalso; linarith [h1.2, h2.1]
  · simp [h1, h3]
  · exfalso; exact h3 ⟨h1.1, lt_trans h1.2 one_lt_two⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd h3 h),
      show Real.pi * (s - 1) / 2 + Real.pi / 2 = Real.pi * s / 2 by ring]
  · exfalso; exact h3 ⟨le_trans zero_le_one h2.1, h2.2⟩
  · exfalso; rcases lt_or_ge s 1 with hlt | hge
    · exact h1 ⟨h3.1, hlt⟩
    · exact h2 ⟨hge, h3.2⟩
  · simp [h1, h2, h3]

/-- Closed-interval `[0, 2]` form of `unitSinKernel`, since `sin(π) = 0`. -/
theorem unitSinKernel_eq_ite_Icc (s : ℝ) :
    unitSinKernel s = if 0 ≤ s ∧ s ≤ 2 then Real.sin (Real.pi * s / 2) ^ 2 else 0 := by
  rw [unitSinKernel_eq_ite]
  by_cases h1 : 0 ≤ s ∧ s < 2 <;> by_cases h2 : 0 ≤ s ∧ s ≤ 2
  · simp [h1, h2]
  · exfalso; exact h2 ⟨h1.1, h1.2.le⟩
  · have hs : s = 2 := le_antisymm h2.2 (not_lt.mp fun hlt ↦ h1 ⟨h2.1, hlt⟩)
    subst hs; simp [show Real.pi * (2 : ℝ) / 2 = Real.pi by ring]
  · simp [h1, h2]

/-- Nonnegativity of `unitSinKernel`. -/
theorem unitSinKernel_nonneg (s : ℝ) : 0 ≤ unitSinKernel s := by
  rw [unitSinKernel_eq_ite]; split_ifs <;> positivity

/-- Upper bound `unitSinKernel s ≤ 1`. -/
theorem unitSinKernel_le_one (s : ℝ) : unitSinKernel s ≤ 1 := by
  rw [unitSinKernel_eq_ite]; split_ifs
  · exact Real.sin_sq_le_one _
  · norm_num

@[simp] theorem unitSinKernel_zero : unitSinKernel 0 = 0 := by simp [unitSinKernel_eq_ite]
@[simp] theorem unitSinKernel_one : unitSinKernel 1 = 1 := by simp [unitSinKernel_eq_ite]
@[simp] theorem unitSinKernel_two : unitSinKernel 2 = 0 := by simp [unitSinKernel_eq_ite]

/-- `unitSinKernel` vanishes outside `(0, 2)`. -/
theorem unitSinKernel_eq_zero_of_not_mem_Ioo {s : ℝ} (hs : ¬ (0 < s ∧ s < 2)) :
    unitSinKernel s = 0 := by
  rw [unitSinKernel_eq_ite]; split_ifs with h
  · have hs0 : s = 0 := le_antisymm (not_lt.mp fun hpos ↦ hs ⟨hpos, h.2⟩) h.1
    subst hs0; simp
  · rfl

/-- Two-term partition of unity on `[0, 1)`: `unitSinKernel s + unitSinKernel (s + 1) = 1`. -/
theorem unitSinKernel_add_unitSinKernel_add_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    unitSinKernel s + unitSinKernel (s + 1) = 1 := by
  rw [unitSinKernel_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hs0, hs1⟩ h),
    unitSinKernel_def, ite_eq_right_iff.mpr (fun h ↦ by exfalso; linarith [h.2]),
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by linarith, by linarith⟩ h),
    show Real.pi * (s + 1 - 1) / 2 + Real.pi / 2 = Real.pi * s / 2 + Real.pi / 2 by ring,
    Real.sin_add_pi_div_two]
  exact Real.sin_sq_add_cos_sq _

/-- Derivative of `unitSinKernel` on `ℝ`. -/
noncomputable def unitSinKernelDeriv (s : ℝ) : ℝ :=
  if 0 ≤ s ∧ s ≤ 2 then Real.pi * Real.sin (Real.pi * s / 2) * Real.cos (Real.pi * s / 2) else 0

/-- Definitional expansion of `unitSinKernelDeriv`. -/
theorem unitSinKernelDeriv_def (s : ℝ) :
    unitSinKernelDeriv s =
      if 0 ≤ s ∧ s ≤ 2 then
        Real.pi * Real.sin (Real.pi * s / 2) * Real.cos (Real.pi * s / 2)
      else 0 := rfl

@[simp]
theorem unitSinKernelDeriv_zero : unitSinKernelDeriv 0 = 0 := by simp [unitSinKernelDeriv]

@[simp]
theorem unitSinKernelDeriv_two : unitSinKernelDeriv 2 = 0 := by
  simp [unitSinKernelDeriv, show Real.pi * (2 : ℝ) / 2 = Real.pi by ring]

private lemma hasDerivAt_sin_sq_pi_half (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi * x / 2) ^ 2)
      (Real.pi * Real.sin (Real.pi * s / 2) * Real.cos (Real.pi * s / 2)) s := by
  have hlin : HasDerivAt (fun x : ℝ ↦ Real.pi * x / 2) (Real.pi / 2) s := by
    simpa [mul_div_assoc] using ((hasDerivAt_id s).const_mul Real.pi).div_const 2
  have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi * x / 2))
      (Real.cos (Real.pi * s / 2) * (Real.pi / 2)) s := (Real.hasDerivAt_sin _).comp s hlin
  have hsq : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi * x / 2) * Real.sin (Real.pi * x / 2))
      (Real.cos (Real.pi * s / 2) * (Real.pi / 2) * Real.sin (Real.pi * s / 2) +
        Real.sin (Real.pi * s / 2) * (Real.cos (Real.pi * s / 2) * (Real.pi / 2))) s :=
    hsin.mul hsin
  simp_rw [← sq] at hsq; convert hsq using 1; ring

/-- `unitSinKernel` is everywhere differentiable on `ℝ`. -/
theorem hasDerivAt_unitSinKernel (s : ℝ) :
    HasDerivAt unitSinKernel (unitSinKernelDeriv s) s := by
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · have hev : unitSinKernel =ᶠ[𝓝 s] 0 := by
      filter_upwards [Iio_mem_nhds hs0] with x hx
      rw [unitSinKernel_eq_ite_Icc, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_le.mpr hx))]; rfl
    rw [show unitSinKernelDeriv s = 0 from
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_le.mpr hs0))]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [unitSinKernelDeriv_zero]
    have hleft : HasDerivWithinAt unitSinKernel 0 (Set.Iic 0) 0 := by
      have heq : Set.EqOn unitSinKernel 0 (Set.Iic 0) := fun x hx ↦ by
        rcases lt_or_eq_of_le hx with hlt | rfl
        · rw [unitSinKernel_eq_ite_Icc,
            ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_le.mpr hlt))]; rfl
        · exact unitSinKernel_zero
      exact (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt.congr heq unitSinKernel_zero
    have hright : HasDerivWithinAt unitSinKernel 0 (Set.Ici 0) 0 := by
      have hev : unitSinKernel =ᶠ[𝓝[Set.Ici 0] 0]
          fun x ↦ Real.sin (Real.pi * x / 2) ^ 2 := by
        filter_upwards [inter_mem_nhdsWithin (Set.Ici 0)
          (Iio_mem_nhds (by norm_num : (0 : ℝ) < 2))] with x hx
        rw [unitSinKernel_eq_ite_Icc, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx.1, hx.2.le⟩ h)]
      have h0 : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi * x / 2) ^ 2) 0 0 := by
        simpa using hasDerivAt_sin_sq_pi_half 0
      exact h0.hasDerivWithinAt.congr_of_eventuallyEq hev (by simp)
    have hmem : Set.Iic (0 : ℝ) ∪ Set.Ici 0 ∈ 𝓝 0 := by
      rw [Set.Iic_union_Ici]; exact Filter.univ_mem
    exact (hleft.union hright).hasDerivAt hmem
  · rcases lt_trichotomy s 2 with hs2 | rfl | hs2
    · rw [show unitSinKernelDeriv s =
          Real.pi * Real.sin (Real.pi * s / 2) * Real.cos (Real.pi * s / 2) from
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hs0.le, hs2.le⟩ h)]
      have hev : unitSinKernel =ᶠ[𝓝 s] fun x ↦ Real.sin (Real.pi * x / 2) ^ 2 := by
        filter_upwards [IsOpen.mem_nhds isOpen_Ioo ⟨hs0, hs2⟩] with x hx
        rw [unitSinKernel_eq_ite_Icc, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx.1.le, hx.2.le⟩ h)]
      exact (hasDerivAt_sin_sq_pi_half s).congr_of_eventuallyEq hev
    · rw [unitSinKernelDeriv_two]
      have hleft : HasDerivWithinAt unitSinKernel 0 (Set.Iic 2) 2 := by
        have hev : unitSinKernel =ᶠ[𝓝[Set.Iic 2] 2]
            fun x ↦ Real.sin (Real.pi * x / 2) ^ 2 := by
          filter_upwards [inter_mem_nhdsWithin (Set.Iic 2)
            (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2))] with x hx
          rw [unitSinKernel_eq_ite_Icc, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx.2.le, hx.1⟩ h)]
        have hg : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi * x / 2) ^ 2) 0 2 := by
          simpa [show Real.pi * (2 : ℝ) / 2 = Real.pi by ring] using hasDerivAt_sin_sq_pi_half 2
        exact hg.hasDerivWithinAt.congr_of_eventuallyEq hev
          (by simp [show Real.pi * (2 : ℝ) / 2 = Real.pi by ring])
      have hright : HasDerivWithinAt unitSinKernel 0 (Set.Ici 2) 2 := by
        have heq : Set.EqOn unitSinKernel 0 (Set.Ici 2) := fun x hx ↦ by
          rcases lt_or_eq_of_le hx with hlt | rfl
          · rw [unitSinKernel_eq_ite_Icc,
              ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (not_le.mpr hlt))]; rfl
          · exact unitSinKernel_two
        exact (hasDerivAt_const 2 (0 : ℝ)).hasDerivWithinAt.congr heq unitSinKernel_two
      have hmem : Set.Iic (2 : ℝ) ∪ Set.Ici 2 ∈ 𝓝 2 := by
        rw [Set.Iic_union_Ici]; exact Filter.univ_mem
      exact (hleft.union hright).hasDerivAt hmem
    · have hev : unitSinKernel =ᶠ[𝓝 s] 0 := by
        filter_upwards [Ioi_mem_nhds hs2] with x hx
        rw [unitSinKernel_eq_ite_Icc,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (not_le.mpr hx))]; rfl
      rw [show unitSinKernelDeriv s = 0 from
        ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (not_le.mpr hs2))]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev

/-- Everywhere differentiability of `unitSinKernel`. -/
theorem differentiable_unitSinKernel : Differentiable ℝ unitSinKernel :=
  fun s ↦ (hasDerivAt_unitSinKernel s).differentiableAt

/-- Continuity of `unitSinKernel`. -/
theorem continuous_unitSinKernel : Continuous unitSinKernel :=
  differentiable_unitSinKernel.continuous

private noncomputable def periodicUnitKernel (I : ℕ) (y : ℝ) : ℝ :=
  unitSinKernel (Int.fract (y / (I : ℝ)) * (I : ℝ))

private lemma periodicUnitKernel_add_natCast (I : ℕ) (hI : 0 < I) (y : ℝ) (n : ℤ) :
    periodicUnitKernel I (y + (n : ℝ) * (I : ℝ)) = periodicUnitKernel I y := by
  have hI0 : (I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hI.ne'
  simp only [periodicUnitKernel]; rw [add_div, mul_div_cancel_right₀ _ hI0, Int.fract_add_intCast]

private lemma periodicUnitKernel_eq_on_Ico (I : ℕ) (hI : 0 < I) (m : ℤ) {y : ℝ}
    (hy1 : (m : ℝ) * (I : ℝ) ≤ y) (hy2 : y < ((m : ℝ) + 1) * (I : ℝ)) :
    periodicUnitKernel I y = unitSinKernel (y - (m : ℝ) * (I : ℝ)) := by
  have hIpos : (0 : ℝ) < (I : ℝ) := by exact_mod_cast hI
  have hm : ⌊y / (I : ℝ)⌋ = m := by
    rw [Int.floor_eq_iff, le_div_iff₀ hIpos, div_lt_iff₀ hIpos]; exact ⟨hy1, hy2⟩
  simp only [periodicUnitKernel, Int.fract, hm]; rw [sub_mul, div_mul_cancel₀ _ hIpos.ne']

private lemma periodicUnitKernel_at_int_mul (I : ℕ) (hI : 0 < I) (m : ℤ) :
    periodicUnitKernel I ((m : ℝ) * (I : ℝ)) = 0 := by
  have hIpos : (0 : ℝ) < (I : ℝ) := by exact_mod_cast hI
  rw [periodicUnitKernel_eq_on_Ico I hI m le_rfl (by nlinarith), sub_self, unitSinKernel_zero]

private lemma differentiable_periodicUnitKernel {I : ℕ} (hI : 2 ≤ I) :
    Differentiable ℝ (periodicUnitKernel I) := by
  have hIpos_nat : 0 < I := lt_of_lt_of_le (by omega) hI
  have hIpos : (0 : ℝ) < (I : ℝ) := by exact_mod_cast hIpos_nat
  have hI2 : (2 : ℝ) ≤ (I : ℝ) := by exact_mod_cast hI
  intro y; set m : ℤ := ⌊y / (I : ℝ)⌋
  have hm_le : (m : ℝ) * (I : ℝ) ≤ y := (le_div_iff₀ hIpos).mp (Int.floor_le _)
  have hy_lt : y < ((m : ℝ) + 1) * (I : ℝ) := (div_lt_iff₀ hIpos).mp (Int.lt_floor_add_one _)
  rcases eq_or_lt_of_le hm_le with heq | hlt
  · rw [← heq]
    have hleft : HasDerivWithinAt (periodicUnitKernel I) 0 (Set.Iic ((m : ℝ) * (I : ℝ)))
        ((m : ℝ) * (I : ℝ)) := by
      refine HasDerivWithinAt.Iic_of_Iio ?_
      have hev : periodicUnitKernel I =ᶠ[𝓝[Set.Iio ((m : ℝ) * (I : ℝ))] ((m : ℝ) * (I : ℝ))]
          fun z ↦ unitSinKernel (z - ((m - 1 : ℤ) : ℝ) * (I : ℝ)) := by
        filter_upwards [inter_mem_nhdsWithin (Set.Iio _)
          (Ioi_mem_nhds (by nlinarith : ((m : ℝ) - 1) * (I : ℝ) < (m : ℝ) * (I : ℝ)))] with z hz
        have hlo : (((m - 1 : ℤ) : ℝ) * (I : ℝ)) ≤ z := by push_cast; exact hz.2.le
        have hhi : z < ((((m - 1 : ℤ) : ℝ) + 1) * (I : ℝ)) := by
          have : (((m - 1 : ℤ) : ℝ) + 1) = (m : ℝ) := by push_cast; ring
          rw [this]; exact hz.1
        exact periodicUnitKernel_eq_on_Ico I hIpos_nat (m - 1) hlo hhi
      have hdiff : (m : ℝ) * (I : ℝ) - ((m - 1 : ℤ) : ℝ) * (I : ℝ) = (I : ℝ) := by push_cast; ring
      have hd0 : unitSinKernelDeriv ((m : ℝ) * (I : ℝ) - ((m - 1 : ℤ) : ℝ) * (I : ℝ)) * 1 = 0 := by
        rw [hdiff, mul_one]
        rcases eq_or_lt_of_le hI2 with h2 | hgt
        · rw [← h2]; exact unitSinKernelDeriv_two
        · exact ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (not_le.mpr hgt))
      have hcomp := (hasDerivAt_unitSinKernel
        ((m : ℝ) * (I : ℝ) - ((m - 1 : ℤ) : ℝ) * (I : ℝ))).comp ((m : ℝ) * (I : ℝ))
          ((hasDerivAt_id ((m : ℝ) * (I : ℝ))).sub_const (((m - 1 : ℤ) : ℝ) * (I : ℝ)))
      rw [hd0] at hcomp
      exact hcomp.hasDerivWithinAt.congr_of_eventuallyEq hev (by
        change periodicUnitKernel I ((m : ℝ) * (I : ℝ)) =
          unitSinKernel ((m : ℝ) * (I : ℝ) - ((m - 1 : ℤ) : ℝ) * (I : ℝ))
        rw [periodicUnitKernel_at_int_mul I hIpos_nat m, hdiff,
          unitSinKernel_eq_zero_of_not_mem_Ioo (fun h ↦ not_le.mpr h.2 hI2)])
    have hright : HasDerivWithinAt (periodicUnitKernel I) 0 (Set.Ici ((m : ℝ) * (I : ℝ)))
        ((m : ℝ) * (I : ℝ)) := by
      have hev : periodicUnitKernel I =ᶠ[𝓝[Set.Ici ((m : ℝ) * (I : ℝ))] ((m : ℝ) * (I : ℝ))]
          fun z ↦ unitSinKernel (z - (m : ℝ) * (I : ℝ)) := by
        filter_upwards [inter_mem_nhdsWithin (Set.Ici _)
          (Iio_mem_nhds (by nlinarith : (m : ℝ) * (I : ℝ) < ((m : ℝ) + 1) * (I : ℝ)))] with z hz
        exact periodicUnitKernel_eq_on_Ico I hIpos_nat m hz.1 hz.2
      have hcomp : HasDerivAt (fun z ↦ unitSinKernel (z - (m : ℝ) * (I : ℝ)))
          0 ((m : ℝ) * (I : ℝ)) := by
        have hsub : HasDerivAt (fun z : ℝ ↦ z - (m : ℝ) * (I : ℝ)) 1 ((m : ℝ) * (I : ℝ)) :=
          (hasDerivAt_id ((m : ℝ) * (I : ℝ))).sub_const ((m : ℝ) * (I : ℝ))
        have hc : HasDerivAt (unitSinKernel ∘ fun z : ℝ ↦ z - (m : ℝ) * (I : ℝ))
            (unitSinKernelDeriv ((m : ℝ) * (I : ℝ) - (m : ℝ) * (I : ℝ)) * 1) ((m : ℝ) * (I : ℝ)) :=
          HasDerivAt.comp ((m : ℝ) * (I : ℝ))
            (hasDerivAt_unitSinKernel ((m : ℝ) * (I : ℝ) - (m : ℝ) * (I : ℝ))) hsub
        simpa [Function.comp_def, unitSinKernelDeriv] using hc
      exact hcomp.hasDerivWithinAt.congr_of_eventuallyEq hev (by
        rw [periodicUnitKernel_at_int_mul I hIpos_nat m, sub_self, unitSinKernel_zero])
    have hmem : Set.Iic ((m : ℝ) * (I : ℝ)) ∪ Set.Ici ((m : ℝ) * (I : ℝ)) ∈
        𝓝 ((m : ℝ) * (I : ℝ)) := by rw [Set.Iic_union_Ici]; exact Filter.univ_mem
    exact ((hleft.union hright).hasDerivAt hmem).differentiableAt
  · have hev : periodicUnitKernel I =ᶠ[𝓝 y] fun z ↦ unitSinKernel (z - (m : ℝ) * (I : ℝ)) := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo ⟨hlt, hy_lt⟩] with z hz
      exact periodicUnitKernel_eq_on_Ico I hIpos_nat m hz.1.le hz.2
    exact ((differentiable_unitSinKernel _).comp y
      ((differentiableAt_id).sub_const _)).congr_of_eventuallyEq hev

/-- 1D overlapping LO-POD kernel `k_i(x)` on `[0, L)` divided into `I` overlapping subdomains. -/
noncomputable def lopodKernel1D (I : ℕ) (L : ℝ) (i : ZMod I) (x : ℝ) : ℝ :=
  let Δ := L / (I : ℝ)
  unitSinKernel (Int.fract ((x / Δ - (i.val : ℝ)) / (I : ℝ)) * (I : ℝ))

/-- Definitional expansion of `lopodKernel1D`. -/
theorem lopodKernel1D_def (I : ℕ) (L : ℝ) (i : ZMod I) (x : ℝ) :
    lopodKernel1D I L i x =
      let Δ := L / (I : ℝ)
      unitSinKernel (Int.fract ((x / Δ - (i.val : ℝ)) / (I : ℝ)) * (I : ℝ)) := rfl

private lemma lopodKernel1D_eq_periodicUnitKernel (I : ℕ) (L : ℝ) (i : ZMod I) (x : ℝ) :
    lopodKernel1D I L i x = periodicUnitKernel I (x / (L / (I : ℝ)) - (i.val : ℝ)) := rfl

/-- Nonnegativity of `lopodKernel1D`. -/
theorem lopodKernel1D_nonneg (I : ℕ) (L : ℝ) (i : ZMod I) (x : ℝ) :
    0 ≤ lopodKernel1D I L i x := unitSinKernel_nonneg _

/-- Upper bound `lopodKernel1D I L i x ≤ 1`. -/
theorem lopodKernel1D_le_one (I : ℕ) (L : ℝ) (i : ZMod I) (x : ℝ) :
    lopodKernel1D I L i x ≤ 1 := unitSinKernel_le_one _

/-- Periodicity of `lopodKernel1D` with period `L`. -/
theorem lopodKernel1D_add_period {I : ℕ} (hI : 0 < I) {L : ℝ} (hL : L ≠ 0)
    (i : ZMod I) (x : ℝ) :
    lopodKernel1D I L i (x + L) = lopodKernel1D I L i x := by
  have hI0 : (I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hI.ne'
  rw [lopodKernel1D_eq_periodicUnitKernel, lopodKernel1D_eq_periodicUnitKernel]
  have harg : (x + L) / (L / (I : ℝ)) - (i.val : ℝ) =
      (x / (L / (I : ℝ)) - (i.val : ℝ)) + (1 : ℤ) * (I : ℝ) := by field_simp [hI0, hL]; ring
  rw [harg]; exact periodicUnitKernel_add_natCast I hI _ 1

private lemma zmod_val_one_of_two_le {I : ℕ} (hI : 2 ≤ I) : (1 : ZMod I).val = 1 := by
  simpa using ZMod.val_natCast_of_lt (n := I) (a := 1) (by omega)

private lemma zmod_val_neg_one_of_two_le {I : ℕ} (hI : 2 ≤ I) : (-1 : ZMod I).val = I - 1 := by
  have hneg : (-1 : ZMod I) = ((I - 1 : ℕ) : ZMod I) := by
    rw [neg_eq_iff_add_eq_zero, add_comm, ← Nat.cast_one (R := ZMod I), ← Nat.cast_add,
      Nat.sub_add_cancel (by omega), ZMod.natCast_self]
  rw [hneg, ZMod.val_natCast_of_lt (by omega)]

/-- Shift symmetry across subdomains for `2 ≤ I`: `k_{i + 1}(x + L / I) = k_i(x)`. -/
theorem lopodKernel1D_shift {I : ℕ} [NeZero I] (hI : 2 ≤ I) {L : ℝ} (hL : L ≠ 0)
    (i : ZMod I) (x : ℝ) :
    lopodKernel1D I L (i + 1) (x + L / (I : ℝ)) = lopodKernel1D I L i x := by
  have hIpos : 0 < I := NeZero.pos I
  have hI0 : (I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hIpos.ne'
  have hΔ : L / (I : ℝ) ≠ 0 := div_ne_zero hL hI0
  rw [lopodKernel1D_eq_periodicUnitKernel, lopodKernel1D_eq_periodicUnitKernel]
  rcases Nat.lt_or_ge (i.val + 1) I with hlt | hge
  · have hsucc : (i + 1).val = i.val + 1 := by
      rw [ZMod.val_add, zmod_val_one_of_two_le hI, Nat.mod_eq_of_lt hlt]
    rw [show (x + L / (I : ℝ)) / (L / (I : ℝ)) - ((i + 1).val : ℝ) =
      x / (L / (I : ℝ)) - (i.val : ℝ) by rw [hsucc, add_div, div_self hΔ]; push_cast; ring]
  · have hi_last : i.val + 1 = I := le_antisymm i.val_lt hge
    have hsucc : (i + 1).val = 0 := by
      rw [ZMod.val_add, zmod_val_one_of_two_le hI, hi_last, Nat.mod_self]
    have hiR : (i.val : ℝ) + 1 = (I : ℝ) := by exact_mod_cast hi_last
    rw [show (x + L / (I : ℝ)) / (L / (I : ℝ)) - ((i + 1).val : ℝ) =
      (x / (L / (I : ℝ)) - (i.val : ℝ)) + (1 : ℤ) * (I : ℝ) by
      rw [hsucc, add_div, div_self hΔ]; push_cast; linarith]
    exact periodicUnitKernel_add_natCast I hIpos _ 1

/-- Everywhere differentiability of `lopodKernel1D` for `2 ≤ I`. -/
theorem differentiable_lopodKernel1D {I : ℕ} (hI : 2 ≤ I) (L : ℝ) (i : ZMod I) :
    Differentiable ℝ (lopodKernel1D I L i) :=
  (differentiable_periodicUnitKernel hI).comp ((differentiable_id.div_const _).sub_const _)

/-- Continuity of `lopodKernel1D` for `2 ≤ I`. -/
theorem continuous_lopodKernel1D {I : ℕ} (hI : 2 ≤ I) (L : ℝ) (i : ZMod I) :
    Continuous (lopodKernel1D I L i) := (differentiable_lopodKernel1D hI L i).continuous

/-- **Partition of unity.** For `2 ≤ I`,
`∑ i : ZMod I, lopodKernel1D I L i x = 1` for every `L, x : ℝ`. -/
theorem sum_lopodKernel1D_eq_one {I : ℕ} [NeZero I] (hI : 2 ≤ I) (L x : ℝ) :
    ∑ i : ZMod I, lopodKernel1D I L i x = 1 := by
  have hIpos : (0 : ℝ) < (I : ℝ) := by exact_mod_cast NeZero.pos I
  have hI2 : (2 : ℝ) ≤ (I : ℝ) := by exact_mod_cast hI
  set z : ℝ := x / (L / (I : ℝ))
  set u : ℝ := Int.fract (z / (I : ℝ)) * (I : ℝ)
  have hu0 : 0 ≤ u := mul_nonneg (Int.fract_nonneg _) hIpos.le
  have huI : u < (I : ℝ) := (mul_lt_iff_lt_one_left hIpos).mpr (Int.fract_lt_one _)
  set k_int : ℤ := ⌊u⌋
  have hk_nonneg : 0 ≤ k_int := Int.floor_nonneg.mpr hu0
  have hk_lt : k_int < I := Int.floor_lt.mpr huI
  let k : ℕ := k_int.toNat
  have hk_cast : (k : ℤ) = k_int := Int.toNat_of_nonneg hk_nonneg
  have hk_lt_nat : k < I := by omega
  set s₀ : ℝ := Int.fract u
  have hs0 : 0 ≤ s₀ := Int.fract_nonneg u
  have hs1 : s₀ < 1 := Int.fract_lt_one u
  have hu_eq : u = (k : ℝ) + s₀ := by
    have : u = (k_int : ℝ) + s₀ := (Int.floor_add_fract u).symm
    rwa [← hk_cast] at this
  set q : ℤ := ⌊z / (I : ℝ)⌋
  have hz_eq : z = (q : ℝ) * (I : ℝ) + ((k : ℝ) + s₀) := by
    have hzf := Int.fract_div_mul_self_add_zsmul_eq (I : ℝ) z hIpos.ne'
    change u + q • (I : ℝ) = z at hzf; rw [zsmul_eq_mul, hu_eq] at hzf; linarith
  have hkernel (i : ZMod I) :
      lopodKernel1D I L i x =
        unitSinKernel (Int.fract (((k : ℝ) - (i.val : ℝ) + s₀) / (I : ℝ)) * (I : ℝ)) := by
    change unitSinKernel (Int.fract ((z - (i.val : ℝ)) / (I : ℝ)) * (I : ℝ)) = _
    rw [show (z - (i.val : ℝ)) / (I : ℝ) = ((k : ℝ) - (i.val : ℝ) + s₀) / (I : ℝ) + (q : ℝ) by
      rw [hz_eq]; field_simp [hIpos.ne']; ring, Int.fract_add_intCast]
  let i₀ : ZMod I := (k : ZMod I)
  let i₁ : ZMod I := i₀ - 1
  have hi_ne : i₀ ≠ i₁ := by
    intro h; have h10 : (1 : ZMod I) = 0 := by linear_combination h
    have hv := congrArg ZMod.val h10; rw [zmod_val_one_of_two_le hI, ZMod.val_zero] at hv; omega
  have hi₀_val : i₀.val = k := ZMod.val_natCast_of_lt hk_lt_nat
  have hval_i0 : lopodKernel1D I L i₀ x = unitSinKernel s₀ := by
    rw [hkernel, hi₀_val, show ((k : ℝ) - (k : ℝ) + s₀) / (I : ℝ) = s₀ / (I : ℝ) by ring,
      Int.fract_eq_self.mpr ⟨div_nonneg hs0 hIpos.le, (div_lt_one hIpos).mpr (by linarith)⟩,
      div_mul_cancel₀ _ hIpos.ne']
  have hval_i1 : lopodKernel1D I L i₁ x = unitSinKernel (s₀ + 1) := by
    rw [hkernel]
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · have hi1_val : i₁.val = I - 1 := by simp [i₁, i₀, hk0, zmod_val_neg_one_of_two_le hI]
      have hI1 : ((I - 1 : ℕ) : ℝ) = (I : ℝ) - 1 := by
        have h2 : ((I - 1 : ℕ) : ℝ) + 1 = (I : ℝ) := by exact_mod_cast (by omega : (I - 1) + 1 = I)
        linarith
      rw [hk0, hi1_val, show ((0 : ℕ) - ((I - 1 : ℕ) : ℝ) + s₀) / (I : ℝ) =
        (s₀ + 1) / (I : ℝ) + ((-1 : ℤ) : ℝ) by
        rw [Nat.cast_zero, hI1]; field_simp [hIpos.ne']; ring,
        Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by positivity,
          (div_lt_one hIpos).mpr (by linarith)⟩, div_mul_cancel₀ _ hIpos.ne']
    · have hi1_val : i₁.val = k - 1 := by
        have hsub : ((k - 1 : ℕ) : ZMod I) = i₁ := by
          simp only [i₁, i₀, ← Nat.cast_one (R := ZMod I), ← Nat.cast_sub hkpos]
        rw [← hsub, ZMod.val_natCast_of_lt (by omega)]
      have hk1R : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        have h2 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : (k - 1) + 1 = k)
        linarith
      rw [hi1_val, show ((k : ℝ) - ((k - 1 : ℕ) : ℝ) + s₀) / (I : ℝ) = (s₀ + 1) / (I : ℝ) by
        rw [hk1R]; ring, Int.fract_eq_self.mpr ⟨by positivity,
          (div_lt_one hIpos).mpr (by linarith)⟩, div_mul_cancel₀ _ hIpos.ne']
  have hval_other : ∀ i : ZMod I, i ≠ i₀ → i ≠ i₁ → lopodKernel1D I L i x = 0 := by
    intro i hne0 hne1; rw [hkernel]
    let d : ℕ := (i₀ - i).val
    have hd_lt : d < I := ZMod.val_lt _
    have hd_ne0 : d ≠ 0 := fun hd0 ↦ hne0 (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hd0)).symm
    have hd_ne1 : d ≠ 1 := fun hd1 ↦ hne1 (by
      have h1 : i₀ - i = 1 := ZMod.val_injective I (hd1.trans (zmod_val_one_of_two_le hI).symm)
      linear_combination -h1)
    have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
    have hds_lt : (d : ℝ) + s₀ < (I : ℝ) := by
      have hd_le : (d : ℝ) ≤ (I : ℝ) - 1 := by
        have h2 : (d : ℝ) + 1 ≤ (I : ℝ) := by exact_mod_cast (by omega : d + 1 ≤ I)
        linarith
      linarith
    have hdvd : (I : ℤ) ∣ ((k : ℤ) - (i.val : ℤ) - (d : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      have hzd : (d : ZMod I) = i₀ - i := ZMod.natCast_zmod_val (i₀ - i)
      simp [hzd, i₀]
    obtain ⟨m, hm⟩ := hdvd
    have hmR : (k : ℝ) - (i.val : ℝ) = (d : ℝ) + (I : ℝ) * (m : ℝ) := by
      exact_mod_cast (show (k : ℤ) - (i.val : ℤ) = (d : ℤ) + (I : ℤ) * m by linarith)
    rw [show ((k : ℝ) - (i.val : ℝ) + s₀) / (I : ℝ) = ((d : ℝ) + s₀) / (I : ℝ) + (m : ℝ) by
      rw [hmR]; field_simp [hIpos.ne']; ring, Int.fract_add_intCast,
      Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one hIpos).mpr hds_lt⟩,
      div_mul_cancel₀ _ hIpos.ne']
    exact unitSinKernel_eq_zero_of_not_mem_Ioo (fun h ↦ by linarith [h.2, hd_ge2])
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase (Finset.univ.erase i₀) _
      (Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i₁⟩)]
  have hsum0 : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, lopodKernel1D I L i x = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hi; exact hval_other i hi.2.1 hi.1
  rw [hsum0, add_zero, hval_i0, hval_i1]
  exact unitSinKernel_add_unitSinKernel_add_one hs0 hs1

/-- Pointwise partition-of-unity recovery `∑ i, k_i(x) * u(x) = u(x)`. -/
theorem sum_lopodKernel1D_mul_eq {I : ℕ} [NeZero I] (hI : 2 ≤ I) (L : ℝ)
    (u : ℝ → ℝ) (x : ℝ) : ∑ i : ZMod I, lopodKernel1D I L i x * u x = u x := by
  rw [← Finset.sum_mul, sum_lopodKernel1D_eq_one hI L x, one_mul]

/-- Post-processed local coefficient `U_{ij} = (χ, k_i * u) / (χ, χ)` computed on `[0, L]`. -/
noncomputable def lopodPostProcessCoeff (L : ℝ) (χ k u : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..L, χ x * (k x * u x)) / ∫ x in (0 : ℝ)..L, χ x * χ x

/-- Definitional expansion of `lopodPostProcessCoeff`. -/
theorem lopodPostProcessCoeff_def (L : ℝ) (χ k u : ℝ → ℝ) :
    lopodPostProcessCoeff L χ k u =
      (∫ x in (0 : ℝ)..L, χ x * (k x * u x)) / ∫ x in (0 : ℝ)..L, χ x * χ x := rfl

/-- Summing `lopodPostProcessCoeff` over all overlapping subdomains recovers `(χ, u) / (χ, χ)`. -/
theorem sum_lopodPostProcessCoeff_eq {I : ℕ} [NeZero I] (hI : 2 ≤ I) (L : ℝ)
    (χ u : ℝ → ℝ)
    (hint : ∀ i : ZMod I,
      IntervalIntegrable (fun x ↦ χ x * (lopodKernel1D I L i x * u x)) volume 0 L) :
    ∑ i : ZMod I, lopodPostProcessCoeff L χ (lopodKernel1D I L i) u =
      (∫ x in (0 : ℝ)..L, χ x * u x) / ∫ x in (0 : ℝ)..L, χ x * χ x := by
  simp only [lopodPostProcessCoeff_def, ← Finset.sum_div]
  rw [← intervalIntegral.integral_finsetSum (fun i _ ↦ hint i)]
  congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp_rw [← Finset.mul_sum, sum_lopodKernel1D_mul_eq hI L u x]

/-- Exact recovery of finite-difference coefficients `c g` by summing post-processed local
coefficients against `fdBoxBasis N h g` across all `I` overlapping subdomains. -/
theorem sum_lopodPostProcessCoeff_fdBoxBasis_eq {I N : ℕ} [NeZero I] (hI : 2 ≤ I)
    {h : ℝ} (hh : 0 < h) (c : Fin N → ℝ) (g : Fin N) :
    ∑ i : ZMod I, lopodPostProcessCoeff ((N : ℝ) * h) (fdBoxBasis N h g)
        (lopodKernel1D I ((N : ℝ) * h) i) (fdExpansion N c (fdBoxBasis N h)) = c g := by
  set L : ℝ := (N : ℝ) * h
  have hint : ∀ i : ZMod I, IntervalIntegrable
      (fun x ↦ fdBoxBasis N h g x *
        (lopodKernel1D I L i x * fdExpansion N c (fdBoxBasis N h) x)) volume 0 L := by
    intro i
    refine (intervalIntegrable_fdBoxBasis_mul hh g
      ((continuous_lopodKernel1D hI L i).mul continuous_const) (f := fun x ↦
        lopodKernel1D I L i x * c g)).congr_uIoo ?_
    rw [Set.uIoo_of_le (mul_nonneg (Nat.cast_nonneg N) hh.le)]; intro x _
    by_cases hmem : (g : ℝ) * h ≤ x ∧ x < ((g : ℝ) + 1) * h
    · have h1g : fdBoxBasis N h g x = 1 := by simp [fdBoxBasis_apply, hmem]
      have hexp : fdExpansion N c (fdBoxBasis N h) x = c g := by
        rw [fdExpansion_apply, Finset.sum_eq_single g]
        · rw [h1g, mul_one]
        · intro j _ hjg
          have hmul : fdBoxBasis N h j x * fdBoxBasis N h g x = 0 := fdBoxBasis_mul_ne hh hjg x
          rw [h1g, mul_one] at hmul; rw [hmul, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ g) hm
      dsimp only; rw [h1g, hexp]
    · have hzg : fdBoxBasis N h g x = 0 := by simp [fdBoxBasis_apply, hmem]
      dsimp only; rw [hzg, zero_mul, zero_mul]
  rw [sum_lopodPostProcessCoeff_eq hI L _ _ hint,
    integral_fdBoxBasis_mul_fdExpansion hh c g, fdBoxBasis_orthogonality hh g g,
    ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), mul_div_cancel_right₀ _ hh.ne']

/-- Exact recovery for the cellwise midpoint-rule approximation
`U_{i, g}^{\mathrm{mid}} := k_i(x_g) * c_g`, summing over `i` to `c_g`. -/
theorem sum_lopodMidpointCoeff_eq {I : ℕ} [NeZero I] (hI : 2 ≤ I) (L x_mid c_g : ℝ) :
    ∑ i : ZMod I, lopodKernel1D I L i x_mid * c_g = c_g :=
  sum_lopodKernel1D_mul_eq hI L (fun _ ↦ c_g) x_mid

end LOPODKernel

end Papers.arxiv_2409_08793
