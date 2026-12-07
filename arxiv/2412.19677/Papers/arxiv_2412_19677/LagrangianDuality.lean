module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Deep ReLU networks --
   injectivity capacity upper bounds", arXiv:2412.19677 (v1), https://arxiv.org/abs/2412.19677v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19677.SaddlePointLifted
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lagrangian Weak Duality and Saddle-Point Objectives for Deep ReLU Injectivity

Formalizes the conditionally-complete-lattice weak minimax inequalities, single-letter plain Random
Duality Theory (RDT) Lagrangians and exact Gaussian expectation identities (for 2-layer, 3-layer,
and general `(d + 2)`-layer networks), partially lifted RDT cumulant saddle-point objectives, and
the finite-`n`-to-asymptotic lower-bound bridge for `liftedDualPot2` and `phiBar0TwoScaledBall`
from Mihailo Stojnic, *"Deep ReLU networks -- injectivity capacity upper bounds"*,
`arXiv:2412.19677v1` (Sections 3.1.1, 3.1.2, 3.2, 4.1, and 4.2). Everything in this module is
proved under standard Lean axioms.

## Main declarations

- `sSup_sInf_le_sInf_sSup`, `sInf_sSup_sInf_le_sInf_sSup`: weak minimax inequalities (`(eq:hrd8)`,
  `(eq:3layhrd8)`).
- `lagrangian1_2`, `rdtKernel2`, `rdtObjective2`, `sInf_lagrangian1_2_eq`,
  `integral_sInf_lagrangian1_2_eq_rdtKernel2`: 2-layer plain RDT Lagrangian and expectation.
- `lagrangian1Three`, `rdtKernel3`, `rdtObjective3`, `sInf_lagrangian1_3_eq`,
  `integral_sInf_lagrangian1_3_eq_rdtKernel3`: 3-layer plain RDT Lagrangian and expectation.
- `prevRadius`, `rdtKernelMulti`, `rdtObjectiveMulti`, `rdtKernelMulti_zero_eq_rdtKernel2`,
  `rdtKernelMulti_one_eq_rdtKernel3`: general `(d + 2)`-layer plain RDT kernel and specializations.
- `IsValidPlDual2`, `plRdtKernel2`, `plRdtObjective2AtC3`, `plRdtObjective2`,
  `plRdtObjective2BallAtC3`, `plRdtKernelMulti`, `plRdtObjectiveMulti`,
  `plRdtKernelMulti_zero_eq_plRdtKernel2`: 2-layer and multi-layer partially lifted RDT kernels.
- `liftedCellLowerBound`, `integral_exp_liftedCellLowerBound_eq`,
  `eventually_ge_sub_liftedDualPot2`, `le_limUnder_liftedDualPot2`,
  `plRdtObjective2BallAtC3_le_phiBar0_2ScaledBall`: exact finite-`n` factored Gaussian MGF identity
  and unconditional asymptotic lower bound on `phiBar0TwoScaledBall`.

## Source correspondence

- `lagrangian1_2`, `rdtKernel2`, `rdtObjective2`: `(eq:hrd7)`, `(eq:hrd8)`, `(eq:hrd16)`,
  `(eq:hrd17)`.
- `lagrangian1Three`, `rdtKernel3`, `rdtObjective3`: `(eq:3layhrd7)`, `(eq:3layhrd8)`,
  `(eq:3layhrd16)`, `(eq:3layhrd17)`.
- `rdtKernelMulti`, `rdtObjectiveMulti`: `(eq:3layhrd18)`–`(eq:3layhrd20)`.
- `plRdtKernel2`, `plRdtObjective2`, `plRdtObjective2BallAtC3_le_phiBar0_2ScaledBall`:
  `(eq:plhrd5)`, `(eq:plhrd6)`, `(eq:plhrd16)`, `(eq:plhrd16a0)`, `(eq:plhrd17)`.
- `plRdtKernelMulti`, `plRdtObjectiveMulti`: `(eq:pl3layhrd18)`–`(eq:pl3layhrd20)`.

## Formalization Notes

- In `(eq:3layhrd16)` and `(eq:3layhrd17)`, the subscript `2` on `\gamma_2` in
  `r (\bar{\gamma}_2 + \alpha_2 f_{q,1} - \gamma_2 r_2^2 / r^2)` is clerically omitted; both the
  preceding Lagrangian `(eq:3layhrd7)` (`-\gamma_2 r_2^2 / r`) and the general depth formula
  `(eq:3layhrd19)` retain `\gamma_2`, which `rdtKernel3` uses.
- In `(eq:plhrd16a0)` and `(eq:plhrd17)`, `\log(1 - c_2 / (2 \hat{\gamma}_{sph}))` is a clerical
  subscript typo for `\log(1 - c_3 / (2 \hat{\gamma}_{sph}))` from `(eq:plhrd16)`.
- In `(eq:pl3layhrd19)` and `(eq:pl3layhrd20)`, `+ (\alpha_i^{(0)} / c_3) \log f_{q,1}^{(lift,i)}`
  and `+ (\alpha_l^{(0)} / c_3) \log f_{q,2}^{(lift,l)}` are printed with `+` instead of `-` and
  without the `(c_3 / 2) (1 + \sum_i (r_i^{(0)})^2)` variance-gap term from `(eq:plhrd16a0)`;
  `plRdtKernelMulti` uses the `-` signs and variance-gap term so `d = 0` agrees identically with
  `plRdtKernel2`.
-/

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_19677

public section

/-! ### Part 1: Weak Minimax Duality on `ℝ` -/

/-- Standard weak minimax inequality `sup_y inf_x F x y ≤ inf_x sup_y F x y` on `ℝ` under
boundedness of each inner infimum and inner supremum. -/
theorem sSup_sInf_le_sInf_sSup {α β : Type*} [Nonempty α] [Nonempty β] (F : α → β → ℝ)
    (hbdd_inf : ∀ y : β, BddBelow (Set.range fun x : α ↦ F x y))
    (hbdd_sup : ∀ x : α, BddAbove (Set.range fun y : β ↦ F x y)) :
    (⨆ y : β, ⨅ x : α, F x y) ≤ ⨅ x : α, ⨆ y : β, F x y :=
  ciSup_le fun y ↦ le_ciInf fun x ↦ le_trans (ciInf_le (hbdd_inf y) x) (le_ciSup (hbdd_sup x) y)

/-- Nested weak minimax inequality `inf_u sup_y inf_w F u w y ≤ inf_{(u, w)} sup_y F u w y`
matching `(eq:hrd8)` and `(eq:3layhrd8)`. -/
theorem sInf_sSup_sInf_le_sInf_sSup {U W Y : Type*} [Nonempty U] [Nonempty W] [Nonempty Y]
    (F : U → W → Y → ℝ)
    (hbdd_w : ∀ (u : U) (y : Y), BddBelow (Set.range fun w : W ↦ F u w y))
    (hbdd_y : ∀ (u : U) (w : W), BddAbove (Set.range fun y : Y ↦ F u w y))
    (hbdd_outer : BddBelow (Set.range fun u : U ↦ ⨆ y : Y, ⨅ w : W, F u w y)) :
    (⨅ u : U, ⨆ y : Y, ⨅ w : W, F u w y) ≤ ⨅ p : U × W, ⨆ y : Y, F p.1 p.2 y :=
  le_ciInf fun p ↦ le_trans (ciInf_le hbdd_outer p.1)
    (ciSup_le fun y ↦ le_trans (ciInf_le (hbdd_w p.1 y) p.2) (le_ciSup (hbdd_y p.1 p.2) y))

/-! ### Part 2: Single-Letter Plain RDT Lagrangians and Gaussian Expectations -/

private lemma integral_comp_measurePreserving {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} {f : Ω → Ξ} (hf : MeasurePreserving f μ ν)
    {g : Ξ → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ ω, g (f ω) ∂μ = ∫ ξ, g ξ ∂ν := by
  have hmap := integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hg)
  rw [hf.map_eq] at hmap; exact hmap.symm

private lemma add_fq2Bar_le_fq2InnerObj (g₂ : ℝ) {ν₁ : ℝ} (hν₁ : 0 ≤ ν₁) (u : ℝ) :
    g₂ ^ 2 + fq2Bar g₂ ν₁ ≤ fq2InnerObj g₂ ν₁ u := by
  rw [← sInf_fq2InnerObj_eq_add_fq2Bar g₂ hν₁]
  by_contra hgt; push Not at hgt
  have hbdd : BddBelow {v : ℝ | ∃ w : ℝ, v = fq2InnerObj g₂ ν₁ w} := by
    refine ⟨-ν₁, ?_⟩
    rintro v ⟨w, rfl⟩; rw [fq2InnerObj_def]
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · rw [realSign_of_neg hw]; nlinarith [sq_nonneg (g₂ - w)]
    · rw [realSign_zero]; nlinarith [sq_nonneg g₂]
    · rw [realSign_of_pos hw]; nlinarith [sq_nonneg (g₂ - w)]
  exact not_le_of_gt hgt (csInf_le hbdd ⟨u, rfl⟩)

private lemma sInf_affine_fq2InnerObj {g₂ ν₁ c : ℝ} (hc : 0 ≤ c) (hν₁ : 0 ≤ ν₁)
    {S : Set ℝ} {b : ℝ} (hlow_all : ∀ s ∈ S, b + c * (g₂ ^ 2 + fq2Bar g₂ ν₁) ≤ s)
    (hmem : ∀ u : ℝ, b + c * fq2InnerObj g₂ ν₁ u ∈ S) :
    sInf S = b + c * (g₂ ^ 2 + fq2Bar g₂ ν₁) := by
  have hbdd : BddBelow S := ⟨b + c * (g₂ ^ 2 + fq2Bar g₂ ν₁), hlow_all⟩
  refine le_antisymm ?_ (le_csInf ⟨_, hmem 0⟩ hlow_all)
  rcases hc.eq_or_lt with rfl | hc_pos
  · simpa using csInf_le hbdd (hmem 0)
  · by_contra hgt; push Not at hgt
    let ε := (sInf S - (b + c * (g₂ ^ 2 + fq2Bar g₂ ν₁))) / c
    have hε : 0 < ε := div_pos (sub_pos.mpr hgt) hc_pos
    have hlt_inf : sInf {v : ℝ | ∃ u : ℝ, v = fq2InnerObj g₂ ν₁ u} <
        g₂ ^ 2 + fq2Bar g₂ ν₁ + ε / 2 := by
      rw [sInf_fq2InnerObj_eq_add_fq2Bar g₂ hν₁]; linarith
    obtain ⟨_, ⟨u₀, rfl⟩, hu₀⟩ :=
      exists_lt_of_csInf_lt (⟨_, 0, rfl⟩ : ({v : ℝ | ∃ u : ℝ, v = fq2InnerObj g₂ ν₁ u}).Nonempty)
        hlt_inf
    have hle := csInf_le hbdd (hmem u₀)
    have hmul := mul_lt_mul_of_pos_left hu₀ hc_pos
    have hexp : b + c * (g₂ ^ 2 + fq2Bar g₂ ν₁ + ε / 2) =
        b + c * (g₂ ^ 2 + fq2Bar g₂ ν₁) + (sInf S - (b + c * (g₂ ^ 2 + fq2Bar g₂ ν₁))) / 2 := by
      dsimp [ε]; field_simp [hc_pos.ne']; ring
    linarith

/-- Single-letter 2-layer asymptotic plain RDT Lagrangian `ℒ₁(ν, γ)` from `(eq:hrd7)`, unifying
weak (`2 - α₂`) and strong (`4 - α₂`) injectivity via `2 * mode.threshold 1 - α₂`. -/
noncomputable def lagrangian1_2 (mode : InjectivityMode)
    (α₁ α₂ g₁ g₂ h₂ r gbar1 gbar2 ν γ z t : ℝ) : ℝ :=
  gbar1 + α₁ * ((g₁ - z) ^ 2 / (4 * gbar1) + relu z * h₂ + γ * relu z ^ 2) - 1 +
    gbar2 + α₂ * (r ^ 2 * ((g₂ - t / r) ^ 2 + (4 * gbar2 * ν / r ^ 2) * realSign (t / r)) /
      (4 * gbar2)) - ν * (2 * (mode.threshold 1 : ℝ) - α₂) - γ * r ^ 2

theorem lagrangian1_2_def (mode : InjectivityMode)
    (α₁ α₂ g₁ g₂ h₂ r gbar1 gbar2 ν γ z t : ℝ) :
    lagrangian1_2 mode α₁ α₂ g₁ g₂ h₂ r gbar1 gbar2 ν γ z t =
      gbar1 + α₁ * ((g₁ - z) ^ 2 / (4 * gbar1) + relu z * h₂ + γ * relu z ^ 2) - 1 +
        gbar2 + α₂ * (r ^ 2 * ((g₂ - t / r) ^ 2 + (4 * gbar2 * ν / r ^ 2) * realSign (t / r)) /
          (4 * gbar2)) - ν * (2 * (mode.threshold 1 : ℝ) - α₂) - γ * r ^ 2 := by
  unfold lagrangian1_2; rfl

/-- Deterministic 2-layer plain RDT saddle-point kernel from `(eq:hrd16)` and `(eq:hrd17)`. -/
noncomputable def rdtKernel2 (mode : InjectivityMode) (α₁ α₂ r gbar1 gbar2 ν γ : ℝ) : ℝ :=
  gbar1 + α₁ * fq1 gbar1 γ - γ * r ^ 2 +
    gbar2 + α₂ * (r ^ 2 * fq2 (4 * gbar2 * ν / r ^ 2)) / (4 * gbar2) -
    ν * (2 * (mode.threshold 1 : ℝ) - α₂) - 1

theorem rdtKernel2_def (mode : InjectivityMode) (α₁ α₂ r gbar1 gbar2 ν γ : ℝ) :
    rdtKernel2 mode α₁ α₂ r gbar1 gbar2 ν γ =
      gbar1 + α₁ * fq1 gbar1 γ - γ * r ^ 2 +
        gbar2 + α₂ * (r ^ 2 * fq2 (4 * gbar2 * ν / r ^ 2)) / (4 * gbar2) -
        ν * (2 * (mode.threshold 1 : ℝ) - α₂) - 1 := by
  unfold rdtKernel2; rfl

/-- 2-layer plain RDT saddle-point objective value from `(eq:hrd16)` and `(eq:hrd17)`. -/
noncomputable def rdtObjective2 (mode : InjectivityMode) (α₁ α₂ : ℝ) : ℝ :=
  sInf {val : ℝ | ∃ r gbar1 gbar2 : ℝ, 0 < r ∧ 0 < gbar1 ∧ 0 < gbar2 ∧
    val = sSup {w : ℝ | ∃ ν γ : ℝ, 0 ≤ ν ∧ 0 < 1 + 4 * γ * gbar1 ∧
      w = rdtKernel2 mode α₁ α₂ r gbar1 gbar2 ν γ}}

theorem rdtObjective2_def (mode : InjectivityMode) (α₁ α₂ : ℝ) :
    rdtObjective2 mode α₁ α₂ =
      sInf {val : ℝ | ∃ r gbar1 gbar2 : ℝ, 0 < r ∧ 0 < gbar1 ∧ 0 < gbar2 ∧
        val = sSup {w : ℝ | ∃ ν γ : ℝ, 0 ≤ ν ∧ 0 < 1 + 4 * γ * gbar1 ∧
          w = rdtKernel2 mode α₁ α₂ r gbar1 gbar2 ν γ}} := by
  unfold rdtObjective2; rfl

/-- Exact inner minimization of `lagrangian1_2` over `(z, t) ∈ ℝ × ℝ`. -/
theorem sInf_lagrangian1_2_eq (mode : InjectivityMode) {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (g₁ g₂ h₂ : ℝ) {r gbar1 gbar2 ν γ : ℝ}
    (hr : 0 < r) (hgbar1 : 0 < gbar1) (hgbar2 : 0 < gbar2) (hν : 0 ≤ ν)
    (hden : 0 < 1 + 4 * γ * gbar1) :
    sInf {v : ℝ | ∃ z t : ℝ, v = lagrangian1_2 mode α₁ α₂ g₁ g₂ h₂ r gbar1 gbar2 ν γ z t} =
      gbar1 + α₁ * fq1Bar g₁ h₂ gbar1 γ - γ * r ^ 2 + gbar2 +
        (α₂ * r ^ 2 / (4 * gbar2)) * (g₂ ^ 2 + fq2Bar g₂ (4 * gbar2 * ν / r ^ 2)) -
        ν * (2 * (mode.threshold 1 : ℝ) - α₂) - 1 := by
  let ν₁ := 4 * gbar2 * ν / r ^ 2
  have hν₁ : 0 ≤ ν₁ := by dsimp [ν₁]; positivity
  let c := α₂ * r ^ 2 / (4 * gbar2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let b := gbar1 + α₁ * fq1Bar g₁ h₂ gbar1 γ - γ * r ^ 2 + gbar2 -
    ν * (2 * (mode.threshold 1 : ℝ) - α₂) - 1
  obtain ⟨z₀, hz₀⟩ := exists_fq1InnerObj_eq_fq1Bar (g₁ := g₁) (h₂ := h₂) hgbar1 hden
  have hrew : ∀ z t : ℝ, lagrangian1_2 mode α₁ α₂ g₁ g₂ h₂ r gbar1 gbar2 ν γ z t =
      (gbar1 + α₁ * fq1InnerObj g₁ h₂ gbar1 γ z - γ * r ^ 2 + gbar2 -
        ν * (2 * (mode.threshold 1 : ℝ) - α₂) - 1) + c * fq2InnerObj g₂ ν₁ (t / r) := by
    intro z t; rw [lagrangian1_2_def, fq1InnerObj_def, fq2InnerObj_def]; dsimp [c, ν₁]; ring
  have hres := sInf_affine_fq2InnerObj (g₂ := g₂) hc hν₁
    (S := {v : ℝ | ∃ z t : ℝ, v = lagrangian1_2 mode α₁ α₂ g₁ g₂ h₂ r gbar1 gbar2 ν γ z t})
    (b := b) ?_ ?_
  · rw [hres]; dsimp [b, c, ν₁]; ring
  · rintro _ ⟨z, t, rfl⟩; rw [hrew z t]
    have h1 := mul_le_mul_of_nonneg_left (fq1Bar_le_fq1InnerObj (g₁ := g₁) (h₂ := h₂) hgbar1 hden z)
      hα₁
    have h2 := mul_le_mul_of_nonneg_left (add_fq2Bar_le_fq2InnerObj g₂ hν₁ (t / r)) hc
    dsimp [b]; linarith
  · intro u; exact ⟨z₀, r * u, by rw [hrew z₀ (r * u), hz₀, mul_div_cancel_left₀ u hr.ne']⟩

/-- Exact Gaussian expectation of `inf_{z, t} lagrangian1_2` under `N(0, 1)³`, matching
`(eq:hrd16)` and `(eq:hrd17)`. -/
theorem integral_sInf_lagrangian1_2_eq_rdtKernel2 (mode : InjectivityMode) {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) {r gbar1 gbar2 ν γ : ℝ}
    (hr : 0 < r) (hgbar1 : 0 < gbar1) (hgbar2 : 0 < gbar2) (hν : 0 ≤ ν)
    (hden : 0 < 1 + 4 * γ * gbar1) :
    ∫ p : ℝ × ℝ × ℝ,
      sInf {v : ℝ | ∃ z t : ℝ, v = lagrangian1_2 mode α₁ α₂ p.1 p.2.1 p.2.2 r gbar1 gbar2 ν γ z t}
      ∂((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) =
      rdtKernel2 mode α₁ α₂ r gbar1 gbar2 ν γ := by
  let μ := gaussianReal 0 1
  let μ₃ := μ.prod (μ.prod μ)
  change ∫ p, _ ∂μ₃ = _
  let ν₁ := 4 * gbar2 * ν / r ^ 2
  have hν₁ : 0 ≤ ν₁ := by dsimp [ν₁]; positivity
  let c₀ := gbar1 - γ * r ^ 2 + gbar2 - ν * (2 * (mode.threshold 1 : ℝ) - α₂) - 1
  let c₂ := α₂ * r ^ 2 / (4 * gbar2)
  have hcongr : ∀ p : ℝ × ℝ × ℝ,
      sInf {v : ℝ | ∃ z t : ℝ,
        v = lagrangian1_2 mode α₁ α₂ p.1 p.2.1 p.2.2 r gbar1 gbar2 ν γ z t} =
      (c₀ + α₁ * fq1Bar p.1 p.2.2 gbar1 γ) + c₂ * (p.2.1 ^ 2 + fq2Bar p.2.1 ν₁) := fun p ↦ by
    rw [sInf_lagrangian1_2_eq mode hα₁ hα₂ p.1 p.2.1 p.2.2 hr hgbar1 hgbar2 hν hden]
    dsimp [c₀, c₂, ν₁]; ring
  simp_rw [hcongr]
  have hmp13 : MeasurePreserving (Prod.map id Prod.snd) μ₃ (μ.prod μ) :=
    (MeasurePreserving.id μ).prod measurePreserving_snd
  have hmp2 : MeasurePreserving (Prod.fst ∘ Prod.snd) μ₃ μ :=
    measurePreserving_fst.comp measurePreserving_snd
  have hint_fq1_2d := integrable_fq1Bar_prod hgbar1 hden
  have hint_fq1_3d : Integrable (fun p : ℝ × ℝ × ℝ ↦ fq1Bar p.1 p.2.2 gbar1 γ) μ₃ :=
    hmp13.integrable_comp_of_integrable hint_fq1_2d
  have hint_fq2_1d := integrable_sq_add_fq2Bar hν₁
  have hint_fq2_3d : Integrable (fun p : ℝ × ℝ × ℝ ↦ p.2.1 ^ 2 + fq2Bar p.2.1 ν₁) μ₃ :=
    hmp2.integrable_comp_of_integrable hint_fq2_1d
  have hintA : Integrable (fun p : ℝ × ℝ × ℝ ↦ c₀ + α₁ * fq1Bar p.1 p.2.2 gbar1 γ) μ₃ :=
    (integrable_const c₀).add (hint_fq1_3d.const_mul α₁)
  rw [integral_add hintA (hint_fq2_3d.const_mul c₂),
    integral_add (integrable_const c₀) (hint_fq1_3d.const_mul α₁),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
  have hI1 : ∫ p : ℝ × ℝ × ℝ, fq1Bar p.1 p.2.2 gbar1 γ ∂μ₃ = fq1 gbar1 γ := by
    rw [fq1_def]; exact integral_comp_measurePreserving hmp13 hint_fq1_2d.aestronglyMeasurable
  have hI2 : ∫ p : ℝ × ℝ × ℝ, (p.2.1 ^ 2 + fq2Bar p.2.1 ν₁) ∂μ₃ = fq2 ν₁ := by
    rw [← integral_sq_add_fq2Bar_gaussianReal hν₁]
    exact integral_comp_measurePreserving hmp2 hint_fq2_1d.aestronglyMeasurable
  rw [hI1, hI2, rdtKernel2_def]; dsimp [c₀, c₂, ν₁]; ring

/-- Single-letter 3-layer asymptotic plain RDT Lagrangian `ℒ₁(ν, γ, γ₂)` from `(eq:3layhrd7)`. -/
noncomputable def lagrangian1Three (mode : InjectivityMode)
    (α₁ α₂ α₃ g₁ g₂ g₃ h₂ h₃ r r₂ gbar1 gbar2 gbar3 ν γ γ₂ z t t₁ : ℝ) : ℝ :=
  gbar1 + α₁ * ((g₁ - z) ^ 2 / (4 * gbar1) + relu z * h₂ + γ * relu z ^ 2) +
    r * (gbar2 + α₂ * ((g₂ - t / r) ^ 2 / (4 * gbar2) + relu (t / r) * h₃ +
      γ₂ * relu (t / r) ^ 2)) +
    gbar3 + α₃ * (r₂ ^ 2 * ((g₃ - t₁ / r₂) ^ 2 +
      (4 * gbar3 * ν / r₂ ^ 2) * realSign (t₁ / r₂)) / (4 * gbar3)) -
    ν * (2 * (mode.threshold 1 : ℝ) - α₃) - γ * r ^ 2 - γ₂ * r₂ ^ 2 / r - 1

theorem lagrangian1_3_def (mode : InjectivityMode)
    (α₁ α₂ α₃ g₁ g₂ g₃ h₂ h₃ r r₂ gbar1 gbar2 gbar3 ν γ γ₂ z t t₁ : ℝ) :
    lagrangian1Three mode α₁ α₂ α₃ g₁ g₂ g₃ h₂ h₃ r r₂ gbar1 gbar2 gbar3 ν γ γ₂ z t t₁ =
      gbar1 + α₁ * ((g₁ - z) ^ 2 / (4 * gbar1) + relu z * h₂ + γ * relu z ^ 2) +
        r * (gbar2 + α₂ * ((g₂ - t / r) ^ 2 / (4 * gbar2) + relu (t / r) * h₃ +
          γ₂ * relu (t / r) ^ 2)) +
        gbar3 + α₃ * (r₂ ^ 2 * ((g₃ - t₁ / r₂) ^ 2 +
          (4 * gbar3 * ν / r₂ ^ 2) * realSign (t₁ / r₂)) / (4 * gbar3)) -
        ν * (2 * (mode.threshold 1 : ℝ) - α₃) - γ * r ^ 2 - γ₂ * r₂ ^ 2 / r - 1 := by
  unfold lagrangian1Three; rfl

/-- Deterministic 3-layer plain RDT saddle-point kernel from `(eq:3layhrd7)`, `(eq:3layhrd16)`,
and `(eq:3layhrd17)` (retaining `\gamma_2` from `(eq:3layhrd7)` and `(eq:3layhrd19)`). -/
noncomputable def rdtKernel3 (mode : InjectivityMode)
    (α₁ α₂ α₃ r r₂ gbar1 gbar2 gbar3 ν γ γ₂ : ℝ) : ℝ :=
  gbar1 + α₁ * fq1 gbar1 γ - γ * r ^ 2 +
    r * (gbar2 + α₂ * fq1 gbar2 γ₂ - γ₂ * r₂ ^ 2 / r ^ 2) +
    gbar3 + α₃ * (r₂ ^ 2 * fq2 (4 * gbar3 * ν / r₂ ^ 2)) / (4 * gbar3) -
    ν * (2 * (mode.threshold 1 : ℝ) - α₃) - 1

theorem rdtKernel3_def (mode : InjectivityMode)
    (α₁ α₂ α₃ r r₂ gbar1 gbar2 gbar3 ν γ γ₂ : ℝ) :
    rdtKernel3 mode α₁ α₂ α₃ r r₂ gbar1 gbar2 gbar3 ν γ γ₂ =
      gbar1 + α₁ * fq1 gbar1 γ - γ * r ^ 2 +
        r * (gbar2 + α₂ * fq1 gbar2 γ₂ - γ₂ * r₂ ^ 2 / r ^ 2) +
        gbar3 + α₃ * (r₂ ^ 2 * fq2 (4 * gbar3 * ν / r₂ ^ 2)) / (4 * gbar3) -
        ν * (2 * (mode.threshold 1 : ℝ) - α₃) - 1 := by
  unfold rdtKernel3; rfl

/-- 3-layer plain RDT saddle-point objective value from `(eq:3layhrd16)` and `(eq:3layhrd17)`. -/
noncomputable def rdtObjective3 (mode : InjectivityMode) (α₁ α₂ α₃ : ℝ) : ℝ :=
  sInf {val : ℝ | ∃ r r₂ gbar1 gbar2 gbar3 : ℝ,
    0 < r ∧ 0 < r₂ ∧ 0 < gbar1 ∧ 0 < gbar2 ∧ 0 < gbar3 ∧
    val = sSup {w : ℝ | ∃ ν γ γ₂ : ℝ, 0 ≤ ν ∧ 0 < 1 + 4 * γ * gbar1 ∧ 0 < 1 + 4 * γ₂ * gbar2 ∧
      w = rdtKernel3 mode α₁ α₂ α₃ r r₂ gbar1 gbar2 gbar3 ν γ γ₂}}

theorem rdtObjective3_def (mode : InjectivityMode) (α₁ α₂ α₃ : ℝ) :
    rdtObjective3 mode α₁ α₂ α₃ =
      sInf {val : ℝ | ∃ r r₂ gbar1 gbar2 gbar3 : ℝ,
        0 < r ∧ 0 < r₂ ∧ 0 < gbar1 ∧ 0 < gbar2 ∧ 0 < gbar3 ∧
        val = sSup {w : ℝ | ∃ ν γ γ₂ : ℝ, 0 ≤ ν ∧ 0 < 1 + 4 * γ * gbar1 ∧ 0 < 1 + 4 * γ₂ * gbar2 ∧
          w = rdtKernel3 mode α₁ α₂ α₃ r r₂ gbar1 gbar2 gbar3 ν γ γ₂}} := by
  unfold rdtObjective3; rfl

/-- Exact inner minimization of `lagrangian1Three` over `(z, t, t₁) ∈ ℝ³`. -/
theorem sInf_lagrangian1_3_eq (mode : InjectivityMode) {α₁ α₂ α₃ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hα₃ : 0 ≤ α₃) (g₁ g₂ g₃ h₂ h₃ : ℝ)
    {r r₂ gbar1 gbar2 gbar3 ν γ γ₂ : ℝ}
    (hr : 0 < r) (hr₂ : 0 < r₂) (hgbar1 : 0 < gbar1) (hgbar2 : 0 < gbar2) (hgbar3 : 0 < gbar3)
    (hν : 0 ≤ ν) (hden1 : 0 < 1 + 4 * γ * gbar1) (hden2 : 0 < 1 + 4 * γ₂ * gbar2) :
    sInf {v : ℝ | ∃ z t t₁ : ℝ,
        v = lagrangian1Three mode α₁ α₂ α₃ g₁ g₂ g₃ h₂ h₃ r r₂ gbar1 gbar2 gbar3 ν γ γ₂ z t t₁} =
      gbar1 + α₁ * fq1Bar g₁ h₂ gbar1 γ - γ * r ^ 2 +
        r * (gbar2 + α₂ * fq1Bar g₂ h₃ gbar2 γ₂ - γ₂ * r₂ ^ 2 / r ^ 2) +
        gbar3 + (α₃ * r₂ ^ 2 / (4 * gbar3)) * (g₃ ^ 2 + fq2Bar g₃ (4 * gbar3 * ν / r₂ ^ 2)) -
        ν * (2 * (mode.threshold 1 : ℝ) - α₃) - 1 := by
  let ν₁ := 4 * gbar3 * ν / r₂ ^ 2
  have hν₁ : 0 ≤ ν₁ := by dsimp [ν₁]; positivity
  let c := α₃ * r₂ ^ 2 / (4 * gbar3)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let b := gbar1 + α₁ * fq1Bar g₁ h₂ gbar1 γ - γ * r ^ 2 +
    r * (gbar2 + α₂ * fq1Bar g₂ h₃ gbar2 γ₂ - γ₂ * r₂ ^ 2 / r ^ 2) + gbar3 -
    ν * (2 * (mode.threshold 1 : ℝ) - α₃) - 1
  obtain ⟨z₀, hz₀⟩ := exists_fq1InnerObj_eq_fq1Bar (g₁ := g₁) (h₂ := h₂) hgbar1 hden1
  obtain ⟨w₀, hw₀⟩ := exists_fq1InnerObj_eq_fq1Bar (g₁ := g₂) (h₂ := h₃) hgbar2 hden2
  have hrew : ∀ z t t₁ : ℝ,
      lagrangian1Three mode α₁ α₂ α₃ g₁ g₂ g₃ h₂ h₃ r r₂ gbar1 gbar2 gbar3 ν γ γ₂ z t t₁ =
        (gbar1 + α₁ * fq1InnerObj g₁ h₂ gbar1 γ z - γ * r ^ 2 +
          r * (gbar2 + α₂ * fq1InnerObj g₂ h₃ gbar2 γ₂ (t / r) - γ₂ * r₂ ^ 2 / r ^ 2) + gbar3 -
          ν * (2 * (mode.threshold 1 : ℝ) - α₃) - 1) + c * fq2InnerObj g₃ ν₁ (t₁ / r₂) := by
    intro z t t₁; rw [lagrangian1_3_def, fq1InnerObj_def, fq1InnerObj_def, fq2InnerObj_def]
    dsimp [c, ν₁]; field_simp [hr.ne', hr₂.ne', hgbar1.ne', hgbar2.ne', hgbar3.ne']; ring
  have hres := sInf_affine_fq2InnerObj (g₂ := g₃) hc hν₁
    (S := {v : ℝ | ∃ z t t₁ : ℝ,
      v = lagrangian1Three mode α₁ α₂ α₃ g₁ g₂ g₃ h₂ h₃ r r₂ gbar1 gbar2 gbar3 ν γ γ₂ z t t₁})
    (b := b) ?_ ?_
  · rw [hres]; dsimp [b, c, ν₁]; ring
  · rintro _ ⟨z, t, t₁, rfl⟩; rw [hrew z t t₁]
    have h1 := mul_le_mul_of_nonneg_left
      (fq1Bar_le_fq1InnerObj (g₁ := g₁) (h₂ := h₂) hgbar1 hden1 z) hα₁
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (fq1Bar_le_fq1InnerObj (g₁ := g₂) (h₂ := h₃) hgbar2 hden2 (t / r)) hα₂) hr.le
    have h3 := mul_le_mul_of_nonneg_left (add_fq2Bar_le_fq2InnerObj g₃ hν₁ (t₁ / r₂)) hc
    dsimp [b]; linarith
  · intro u
    exact ⟨z₀, r * w₀, r₂ * u, by
      rw [hrew z₀ (r * w₀) (r₂ * u), hz₀, mul_div_cancel_left₀ w₀ hr.ne', hw₀,
        mul_div_cancel_left₀ u hr₂.ne']⟩

/-- Exact Gaussian expectation of `inf_{z, t, t₁} lagrangian1Three` under `N(0, 1)⁵`, matching
`(eq:3layhrd16)` and `(eq:3layhrd17)`. -/
theorem integral_sInf_lagrangian1_3_eq_rdtKernel3 (mode : InjectivityMode) {α₁ α₂ α₃ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hα₃ : 0 ≤ α₃) {r r₂ gbar1 gbar2 gbar3 ν γ γ₂ : ℝ}
    (hr : 0 < r) (hr₂ : 0 < r₂) (hgbar1 : 0 < gbar1) (hgbar2 : 0 < gbar2) (hgbar3 : 0 < gbar3)
    (hν : 0 ≤ ν) (hden1 : 0 < 1 + 4 * γ * gbar1) (hden2 : 0 < 1 + 4 * γ₂ * gbar2) :
    ∫ p : ℝ × ℝ × ℝ × ℝ × ℝ,
      sInf {v : ℝ | ∃ z t t₁ : ℝ,
        v = lagrangian1Three mode α₁ α₂ α₃ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
          r r₂ gbar1 gbar2 gbar3 ν γ γ₂ z t t₁}
      ∂((gaussianReal 0 1).prod ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod
        ((gaussianReal 0 1).prod (gaussianReal 0 1))))) =
      rdtKernel3 mode α₁ α₂ α₃ r r₂ gbar1 gbar2 gbar3 ν γ γ₂ := by
  let μ := gaussianReal 0 1
  let μ₅ := μ.prod (μ.prod (μ.prod (μ.prod μ)))
  change ∫ p, _ ∂μ₅ = _
  let ν₁ := 4 * gbar3 * ν / r₂ ^ 2
  have hν₁ : 0 ≤ ν₁ := by dsimp [ν₁]; positivity
  let c₀ := gbar1 - γ * r ^ 2 + r * (gbar2 - γ₂ * r₂ ^ 2 / r ^ 2) + gbar3 -
    ν * (2 * (mode.threshold 1 : ℝ) - α₃) - 1
  let c₃ := α₃ * r₂ ^ 2 / (4 * gbar3)
  have hcongr : ∀ p : ℝ × ℝ × ℝ × ℝ × ℝ,
      sInf {v : ℝ | ∃ z t t₁ : ℝ,
        v = lagrangian1Three mode α₁ α₂ α₃ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
          r r₂ gbar1 gbar2 gbar3 ν γ γ₂ z t t₁} =
      ((c₀ + α₁ * fq1Bar p.1 p.2.2.2.1 gbar1 γ) +
        (r * α₂) * fq1Bar p.2.1 p.2.2.2.2 gbar2 γ₂) +
        c₃ * (p.2.2.1 ^ 2 + fq2Bar p.2.2.1 ν₁) := fun p ↦ by
    rw [sInf_lagrangian1_3_eq mode hα₁ hα₂ hα₃ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
      hr hr₂ hgbar1 hgbar2 hgbar3 hν hden1 hden2]; dsimp [c₀, c₃, ν₁]; ring
  simp_rw [hcongr]
  have hmp14 : MeasurePreserving (Prod.map id (Prod.fst ∘ Prod.snd ∘ Prod.snd)) μ₅ (μ.prod μ) :=
    (MeasurePreserving.id μ).prod
      (measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd))
  have hmp25 : MeasurePreserving
      (Prod.map id (Prod.snd ∘ Prod.snd) ∘ Prod.snd) μ₅ (μ.prod μ) :=
    ((MeasurePreserving.id μ).prod (measurePreserving_snd.comp measurePreserving_snd)).comp
      measurePreserving_snd
  have hmp3 : MeasurePreserving (Prod.fst ∘ Prod.snd ∘ Prod.snd) μ₅ μ :=
    measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd)
  have hint1_2d := integrable_fq1Bar_prod hgbar1 hden1
  have hint2_2d := integrable_fq1Bar_prod hgbar2 hden2
  have hint3_1d := integrable_sq_add_fq2Bar hν₁
  have hint1 : Integrable (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦ fq1Bar p.1 p.2.2.2.1 gbar1 γ) μ₅ :=
    hmp14.integrable_comp_of_integrable hint1_2d
  have hint2 : Integrable (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦ fq1Bar p.2.1 p.2.2.2.2 gbar2 γ₂) μ₅ :=
    hmp25.integrable_comp_of_integrable hint2_2d
  have hint3 : Integrable (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.1 ^ 2 + fq2Bar p.2.2.1 ν₁) μ₅ :=
    hmp3.integrable_comp_of_integrable hint3_1d
  have hintA : Integrable (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      c₀ + α₁ * fq1Bar p.1 p.2.2.2.1 gbar1 γ) μ₅ :=
    (integrable_const c₀).add (hint1.const_mul α₁)
  have hintAB : Integrable (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      (c₀ + α₁ * fq1Bar p.1 p.2.2.2.1 gbar1 γ) +
        (r * α₂) * fq1Bar p.2.1 p.2.2.2.2 gbar2 γ₂) μ₅ :=
    hintA.add (hint2.const_mul (r * α₂))
  rw [integral_add hintAB (hint3.const_mul c₃), integral_add hintA (hint2.const_mul (r * α₂)),
    integral_add (integrable_const c₀) (hint1.const_mul α₁),
    integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_const_mul]
  have hI1 : ∫ p : ℝ × ℝ × ℝ × ℝ × ℝ, fq1Bar p.1 p.2.2.2.1 gbar1 γ ∂μ₅ = fq1 gbar1 γ := by
    rw [fq1_def]; exact integral_comp_measurePreserving hmp14 hint1_2d.aestronglyMeasurable
  have hI2 : ∫ p : ℝ × ℝ × ℝ × ℝ × ℝ, fq1Bar p.2.1 p.2.2.2.2 gbar2 γ₂ ∂μ₅ = fq1 gbar2 γ₂ := by
    rw [fq1_def]; exact integral_comp_measurePreserving hmp25 hint2_2d.aestronglyMeasurable
  have hI3 : ∫ p : ℝ × ℝ × ℝ × ℝ × ℝ, (p.2.2.1 ^ 2 + fq2Bar p.2.2.1 ν₁) ∂μ₅ = fq2 ν₁ := by
    rw [← integral_sq_add_fq2Bar_gaussianReal hν₁]
    exact integral_comp_measurePreserving hmp3 hint3_1d.aestronglyMeasurable
  rw [hI1, hI2, hI3, rdtKernel3_def]; dsimp [c₀, c₃, ν₁]; ring

/-- Preceding active-layer radius `r_{i-1}^{(0)}` (`= 1` at `i = 0`, `= r_{i-1}` for `i > 0`) in
`(eq:3layhrd18)` and `(eq:pl3layhrd18)`. -/
def prevRadius {d : ℕ} (rHid : Fin (d + 1) → ℝ) (i : Fin (d + 1)) : ℝ :=
  if h : i.val = 0 then 1 else rHid ⟨i.val - 1, by omega⟩

@[simp]
theorem prevRadius_zero {d : ℕ} (rHid : Fin (d + 1) → ℝ) :
    prevRadius rHid 0 = 1 := by
  unfold prevRadius; simp

@[simp]
theorem prevRadius_succ {d : ℕ} (rHid : Fin (d + 2) → ℝ) (i : Fin (d + 1)) :
    prevRadius rHid i.succ = rHid i.castSucc := by
  unfold prevRadius; exact dite_eq_right (by simp)

/-- General `(d + 2)`-layer plain RDT saddle-point kernel from `(eq:3layhrd19)` and
`(eq:3layhrd20)` (`d = 0` is 2-layer, `d = 1` is 3-layer). -/
noncomputable def rdtKernelMulti (mode : InjectivityMode) {d : ℕ}
    (αHid : Fin (d + 1) → ℝ) (αLast : ℝ)
    (rHid gbarHid : Fin (d + 1) → ℝ) (gbarLast ν : ℝ) (γHid : Fin (d + 1) → ℝ) : ℝ :=
  (∑ i : Fin (d + 1), prevRadius rHid i * (gbarHid i + αHid i * fq1 (gbarHid i) (γHid i) -
      γHid i * rHid i ^ 2 / prevRadius rHid i ^ 2)) + gbarLast +
    αLast * (rHid (Fin.last d) ^ 2 *
      fq2 (4 * gbarLast * ν / rHid (Fin.last d) ^ 2)) / (4 * gbarLast) -
    ν * (2 * (mode.threshold 1 : ℝ) - αLast) - 1

theorem rdtKernelMulti_def (mode : InjectivityMode) {d : ℕ}
    (αHid : Fin (d + 1) → ℝ) (αLast : ℝ)
    (rHid gbarHid : Fin (d + 1) → ℝ) (gbarLast ν : ℝ) (γHid : Fin (d + 1) → ℝ) :
    rdtKernelMulti mode αHid αLast rHid gbarHid gbarLast ν γHid =
      (∑ i : Fin (d + 1), prevRadius rHid i * (gbarHid i + αHid i * fq1 (gbarHid i) (γHid i) -
          γHid i * rHid i ^ 2 / prevRadius rHid i ^ 2)) + gbarLast +
        αLast * (rHid (Fin.last d) ^ 2 *
          fq2 (4 * gbarLast * ν / rHid (Fin.last d) ^ 2)) / (4 * gbarLast) -
        ν * (2 * (mode.threshold 1 : ℝ) - αLast) - 1 := by
  unfold rdtKernelMulti; rfl

/-- General `(d + 2)`-layer plain RDT saddle-point objective value from `(eq:3layhrd19)` and
`(eq:3layhrd20)`. -/
noncomputable def rdtObjectiveMulti (mode : InjectivityMode) {d : ℕ}
    (αHid : Fin (d + 1) → ℝ) (αLast : ℝ) : ℝ :=
  sInf {val : ℝ | ∃ (rHid gbarHid : Fin (d + 1) → ℝ) (gbarLast : ℝ),
    (∀ i, 0 < rHid i) ∧ (∀ i, 0 < gbarHid i) ∧ 0 < gbarLast ∧
    val = sSup {w : ℝ | ∃ (ν : ℝ) (γHid : Fin (d + 1) → ℝ),
      0 ≤ ν ∧ (∀ i, 0 < 1 + 4 * γHid i * gbarHid i) ∧
      w = rdtKernelMulti mode αHid αLast rHid gbarHid gbarLast ν γHid}}

theorem rdtObjectiveMulti_def (mode : InjectivityMode) {d : ℕ}
    (αHid : Fin (d + 1) → ℝ) (αLast : ℝ) :
    rdtObjectiveMulti mode αHid αLast =
      sInf {val : ℝ | ∃ (rHid gbarHid : Fin (d + 1) → ℝ) (gbarLast : ℝ),
        (∀ i, 0 < rHid i) ∧ (∀ i, 0 < gbarHid i) ∧ 0 < gbarLast ∧
        val = sSup {w : ℝ | ∃ (ν : ℝ) (γHid : Fin (d + 1) → ℝ),
          0 ≤ ν ∧ (∀ i, 0 < 1 + 4 * γHid i * gbarHid i) ∧
          w = rdtKernelMulti mode αHid αLast rHid gbarHid gbarLast ν γHid}} := by
  unfold rdtObjectiveMulti; rfl

/-- Exact specialization of `rdtKernelMulti` at `d = 0` (depth 2) to `rdtKernel2`. -/
theorem rdtKernelMulti_zero_eq_rdtKernel2 (mode : InjectivityMode)
    (α₁ α₂ r gbar1 gbar2 ν γ : ℝ) :
    rdtKernelMulti mode ![α₁] α₂ ![r] ![gbar1] gbar2 ν ![γ] =
      rdtKernel2 mode α₁ α₂ r gbar1 gbar2 ν γ := by
  rw [rdtKernelMulti_def, rdtKernel2_def, Fin.sum_univ_one]
  simp only [Fin.isValue, prevRadius_zero, Fin.last_zero, Matrix.cons_val_zero]; ring

/-- Exact specialization of `rdtKernelMulti` at `d = 1` (depth 3) to `rdtKernel3`. -/
theorem rdtKernelMulti_one_eq_rdtKernel3 (mode : InjectivityMode)
    (α₁ α₂ α₃ r r₂ gbar1 gbar2 gbar3 ν γ γ₂ : ℝ) :
    rdtKernelMulti mode ![α₁, α₂] α₃ ![r, r₂] ![gbar1, gbar2] gbar3 ν ![γ, γ₂] =
      rdtKernel3 mode α₁ α₂ α₃ r r₂ gbar1 gbar2 gbar3 ν γ γ₂ := by
  rw [rdtKernelMulti_def, rdtKernel3_def, Fin.sum_univ_two]
  simp only [Fin.isValue, prevRadius_zero]
  have hp1 : prevRadius ![r, r₂] 1 = r := by simpa using prevRadius_succ (d := 0) ![r, r₂] 0
  rw [hp1, show (Fin.last 1 : Fin 2) = 1 from rfl]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-! ### Part 3: Partially Lifted RDT Cumulant Saddle-Point Objectives -/

/-- Integrability domain condition on the dual multipliers `(ν, γ)` for the 2-layer partially
lifted Gaussian MGFs `fq1Lift` and `fq2Lift`. -/
def IsValidPlDual2 (c₃ r gbar1 gbar2 ν γ : ℝ) : Prop :=
  0 ≤ ν ∧ 0 < 1 + 4 * γ * gbar1 ∧ 2 * (c₃ * gbar1 / (1 + 4 * γ * gbar1)) < 1 ∧
    0 < 1 + 4 * γ * gbar1 - 2 * c₃ * gbar1 + 2 * c₃ * γ - c₃ ^ 2 ∧
    0 < 1 + 2 * c₃ * r ^ 2 / (4 * gbar2)

theorem isValidPlDual2_iff (c₃ r gbar1 gbar2 ν γ : ℝ) :
    IsValidPlDual2 c₃ r gbar1 gbar2 ν γ ↔
      0 ≤ ν ∧ 0 < 1 + 4 * γ * gbar1 ∧ 2 * (c₃ * gbar1 / (1 + 4 * γ * gbar1)) < 1 ∧
        0 < 1 + 4 * γ * gbar1 - 2 * c₃ * gbar1 + 2 * c₃ * γ - c₃ ^ 2 ∧
        0 < 1 + 2 * c₃ * r ^ 2 / (4 * gbar2) := by
  unfold IsValidPlDual2; rfl

/-- Nonemptiness witness for `IsValidPlDual2`: `(ν, γ) = (0, c₃ / 2)` is valid for all `c₃ > 0`,
`r > 0`, `gbar1 > 0`, `gbar2 > 0`. -/
theorem isValidPlDual2_zero_half {c₃ r gbar1 gbar2 : ℝ}
    (hc₃ : 0 < c₃) (hr : 0 < r) (hgbar1 : 0 < gbar1) (hgbar2 : 0 < gbar2) :
    IsValidPlDual2 c₃ r gbar1 gbar2 0 (c₃ / 2) := by
  rw [isValidPlDual2_iff]
  have hden : 0 < 1 + 4 * (c₃ / 2) * gbar1 := by positivity
  refine ⟨le_rfl, hden, ?_, ?_, by positivity⟩
  · rw [← mul_div_assoc, div_lt_one hden]; linarith
  · linarith [show 1 + 4 * (c₃ / 2) * gbar1 - 2 * c₃ * gbar1 + 2 * c₃ * (c₃ / 2) - c₃ ^ 2 = 1 by
      ring]

/-- 2-layer partially lifted RDT saddle-point kernel from `(eq:plhrd16)`, `(eq:plhrd16a0)`, and
`(eq:plhrd17)`. -/
noncomputable def plRdtKernel2 (mode : InjectivityMode)
    (α₁ α₂ c₃ r gbar1 gbar2 ν γ : ℝ) : ℝ :=
  c₃ / 2 + c₃ / 2 * r ^ 2 + gbar1 - (α₁ / c₃) * Real.log (fq1Lift c₃ gbar1 γ) - γ * r ^ 2 +
    gbar2 - ν * (2 * (mode.threshold 1 : ℝ) - α₂) -
    (α₂ / c₃) * Real.log (fq2Lift c₃ r gbar2 (4 * gbar2 * ν / r ^ 2)) +
    sphSaddleObj c₃ (gammaSphHat c₃)

theorem plRdtKernel2_def (mode : InjectivityMode) (α₁ α₂ c₃ r gbar1 gbar2 ν γ : ℝ) :
    plRdtKernel2 mode α₁ α₂ c₃ r gbar1 gbar2 ν γ =
      c₃ / 2 + c₃ / 2 * r ^ 2 + gbar1 - (α₁ / c₃) * Real.log (fq1Lift c₃ gbar1 γ) - γ * r ^ 2 +
        gbar2 - ν * (2 * (mode.threshold 1 : ℝ) - α₂) -
        (α₂ / c₃) * Real.log (fq2Lift c₃ r gbar2 (4 * gbar2 * ν / r ^ 2)) +
        sphSaddleObj c₃ (gammaSphHat c₃) := by
  unfold plRdtKernel2; rfl

/-- Fixed-`c₃` 2-layer partially lifted RDT saddle-point objective from `(eq:plhrd16)`. -/
noncomputable def plRdtObjective2AtC3 (mode : InjectivityMode) (α₁ α₂ c₃ : ℝ) : ℝ :=
  sInf {val : ℝ | ∃ r gbar1 gbar2 : ℝ, 0 < r ∧ 0 < gbar1 ∧ 0 < gbar2 ∧
    val = sSup {w : ℝ | ∃ ν γ : ℝ, IsValidPlDual2 c₃ r gbar1 gbar2 ν γ ∧
      w = plRdtKernel2 mode α₁ α₂ c₃ r gbar1 gbar2 ν γ}}

theorem plRdtObjective2AtC3_def (mode : InjectivityMode) (α₁ α₂ c₃ : ℝ) :
    plRdtObjective2AtC3 mode α₁ α₂ c₃ =
      sInf {val : ℝ | ∃ r gbar1 gbar2 : ℝ, 0 < r ∧ 0 < gbar1 ∧ 0 < gbar2 ∧
        val = sSup {w : ℝ | ∃ ν γ : ℝ, IsValidPlDual2 c₃ r gbar1 gbar2 ν γ ∧
          w = plRdtKernel2 mode α₁ α₂ c₃ r gbar1 gbar2 ν γ}} := by
  unfold plRdtObjective2AtC3; rfl

/-- Ball-bounded (`0 < r ≤ R₁`) fixed-`c₃` 2-layer partially lifted RDT saddle-point objective
matching `phiBar0TwoScaledBall`. -/
noncomputable def plRdtObjective2BallAtC3 (mode : InjectivityMode) (α₁ α₂ c₃ R₁ : ℝ) : ℝ :=
  sInf {val : ℝ | ∃ r gbar1 gbar2 : ℝ, 0 < r ∧ r ≤ R₁ ∧ 0 < gbar1 ∧ 0 < gbar2 ∧
    val = sSup {w : ℝ | ∃ ν γ : ℝ, IsValidPlDual2 c₃ r gbar1 gbar2 ν γ ∧
      w = plRdtKernel2 mode α₁ α₂ c₃ r gbar1 gbar2 ν γ}}

theorem plRdtObjective2BallAtC3_def (mode : InjectivityMode) (α₁ α₂ c₃ R₁ : ℝ) :
    plRdtObjective2BallAtC3 mode α₁ α₂ c₃ R₁ =
      sInf {val : ℝ | ∃ r gbar1 gbar2 : ℝ, 0 < r ∧ r ≤ R₁ ∧ 0 < gbar1 ∧ 0 < gbar2 ∧
        val = sSup {w : ℝ | ∃ ν γ : ℝ, IsValidPlDual2 c₃ r gbar1 gbar2 ν γ ∧
          w = plRdtKernel2 mode α₁ α₂ c₃ r gbar1 gbar2 ν γ}} := by
  unfold plRdtObjective2BallAtC3; rfl

/-- 2-layer partially lifted RDT saddle-point objective optimized over `c₃ > 0`, from
`(eq:plhrd16a0)` and `(eq:plhrd17)`. -/
noncomputable def plRdtObjective2 (mode : InjectivityMode) (α₁ α₂ : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ c₃ : ℝ, 0 < c₃ ∧ v = plRdtObjective2AtC3 mode α₁ α₂ c₃}

theorem plRdtObjective2_def (mode : InjectivityMode) (α₁ α₂ : ℝ) :
    plRdtObjective2 mode α₁ α₂ =
      sSup {v : ℝ | ∃ c₃ : ℝ, 0 < c₃ ∧ v = plRdtObjective2AtC3 mode α₁ α₂ c₃} := by
  unfold plRdtObjective2; rfl

/-- General `(d + 2)`-layer partially lifted RDT saddle-point kernel extending `(eq:plhrd16a0)`
and `(eq:plhrd17)` across `(eq:pl3layhrd18)`–`(eq:pl3layhrd20)`. -/
noncomputable def plRdtKernelMulti (mode : InjectivityMode) {d : ℕ}
    (αHid : Fin (d + 1) → ℝ) (αLast c₃ : ℝ)
    (rHid gbarHid : Fin (d + 1) → ℝ) (gbarLast ν : ℝ) (γHid : Fin (d + 1) → ℝ) : ℝ :=
  (c₃ / 2) * (1 + ∑ i : Fin (d + 1), rHid i ^ 2) +
    (∑ i : Fin (d + 1), (gbarHid i * prevRadius rHid i -
      (αHid i / c₃) * Real.log (fq1Lift (c₃ * prevRadius rHid i) (gbarHid i) (γHid i)) -
      γHid i * rHid i ^ 2 / prevRadius rHid i)) + gbarLast -
    (αLast / c₃) * Real.log (fq2Lift c₃ (rHid (Fin.last d)) gbarLast
      (4 * gbarLast * ν / rHid (Fin.last d) ^ 2)) -
    ν * (2 * (mode.threshold 1 : ℝ) - αLast) + sphSaddleObj c₃ (gammaSphHat c₃)

theorem plRdtKernelMulti_def (mode : InjectivityMode) {d : ℕ}
    (αHid : Fin (d + 1) → ℝ) (αLast c₃ : ℝ)
    (rHid gbarHid : Fin (d + 1) → ℝ) (gbarLast ν : ℝ) (γHid : Fin (d + 1) → ℝ) :
    plRdtKernelMulti mode αHid αLast c₃ rHid gbarHid gbarLast ν γHid =
      (c₃ / 2) * (1 + ∑ i : Fin (d + 1), rHid i ^ 2) +
        (∑ i : Fin (d + 1), (gbarHid i * prevRadius rHid i -
          (αHid i / c₃) * Real.log (fq1Lift (c₃ * prevRadius rHid i) (gbarHid i) (γHid i)) -
          γHid i * rHid i ^ 2 / prevRadius rHid i)) + gbarLast -
        (αLast / c₃) * Real.log (fq2Lift c₃ (rHid (Fin.last d)) gbarLast
          (4 * gbarLast * ν / rHid (Fin.last d) ^ 2)) -
        ν * (2 * (mode.threshold 1 : ℝ) - αLast) + sphSaddleObj c₃ (gammaSphHat c₃) := by
  unfold plRdtKernelMulti; rfl

/-- General `(d + 2)`-layer partially lifted RDT saddle-point objective from `(eq:pl3layhrd19)`
and `(eq:pl3layhrd20)`. -/
noncomputable def plRdtObjectiveMulti (mode : InjectivityMode) {d : ℕ}
    (αHid : Fin (d + 1) → ℝ) (αLast : ℝ) : ℝ :=
  sSup {u : ℝ | ∃ c₃ : ℝ, 0 < c₃ ∧ u = sInf {val : ℝ |
    ∃ (rHid gbarHid : Fin (d + 1) → ℝ) (gbarLast : ℝ),
      (∀ i, 0 < rHid i) ∧ (∀ i, 0 < gbarHid i) ∧ 0 < gbarLast ∧
      val = sSup {w : ℝ | ∃ (ν : ℝ) (γHid : Fin (d + 1) → ℝ), 0 ≤ ν ∧
        (∀ i, 0 < 1 + 4 * γHid i * gbarHid i ∧
          2 * ((c₃ * prevRadius rHid i) * gbarHid i / (1 + 4 * γHid i * gbarHid i)) < 1 ∧
          0 < 1 + 4 * γHid i * gbarHid i - 2 * (c₃ * prevRadius rHid i) * gbarHid i +
            2 * (c₃ * prevRadius rHid i) * γHid i - (c₃ * prevRadius rHid i) ^ 2) ∧
        0 < 1 + 2 * c₃ * rHid (Fin.last d) ^ 2 / (4 * gbarLast) ∧
        w = plRdtKernelMulti mode αHid αLast c₃ rHid gbarHid gbarLast ν γHid}}}

theorem plRdtObjectiveMulti_def (mode : InjectivityMode) {d : ℕ}
    (αHid : Fin (d + 1) → ℝ) (αLast : ℝ) :
    plRdtObjectiveMulti mode αHid αLast =
      sSup {u : ℝ | ∃ c₃ : ℝ, 0 < c₃ ∧ u = sInf {val : ℝ |
        ∃ (rHid gbarHid : Fin (d + 1) → ℝ) (gbarLast : ℝ),
          (∀ i, 0 < rHid i) ∧ (∀ i, 0 < gbarHid i) ∧ 0 < gbarLast ∧
          val = sSup {w : ℝ | ∃ (ν : ℝ) (γHid : Fin (d + 1) → ℝ), 0 ≤ ν ∧
            (∀ i, 0 < 1 + 4 * γHid i * gbarHid i ∧
              2 * ((c₃ * prevRadius rHid i) * gbarHid i / (1 + 4 * γHid i * gbarHid i)) < 1 ∧
              0 < 1 + 4 * γHid i * gbarHid i - 2 * (c₃ * prevRadius rHid i) * gbarHid i +
                2 * (c₃ * prevRadius rHid i) * γHid i - (c₃ * prevRadius rHid i) ^ 2) ∧
            0 < 1 + 2 * c₃ * rHid (Fin.last d) ^ 2 / (4 * gbarLast) ∧
            w = plRdtKernelMulti mode αHid αLast c₃ rHid gbarHid gbarLast ν γHid}}} := by
  unfold plRdtObjectiveMulti; rfl

/-- Exact specialization of `plRdtKernelMulti` at `d = 0` (depth 2) to `plRdtKernel2`. -/
theorem plRdtKernelMulti_zero_eq_plRdtKernel2 (mode : InjectivityMode)
    (α₁ α₂ c₃ r gbar1 gbar2 ν γ : ℝ) :
    plRdtKernelMulti mode ![α₁] α₂ c₃ ![r] ![gbar1] gbar2 ν ![γ] =
      plRdtKernel2 mode α₁ α₂ c₃ r gbar1 gbar2 ν γ := by
  rw [plRdtKernelMulti_def, plRdtKernel2_def, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [Fin.isValue, prevRadius_zero, Fin.last_zero, Matrix.cons_val_zero, mul_one]; ring

/-! ### Part 4: Finite-`n` to Asymptotic Bridge for 2-Layer Partially Lifted RDT -/

private noncomputable def posSign (u : ℝ) : ℝ :=
  if 0 < u then 1 else -1

private lemma activeSupportCard_eq_half_sum_one_add_posSign {m : ℕ} (t : Fin m → ℝ)
    {s : ℝ} (hs : 0 < s) :
    (activeSupportCard t : ℝ) = (1 / 2) * ∑ j : Fin m, (1 + posSign (t j / s)) := by
  rw [TauCeti.Probability.activeSupportCard_def, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : 0 < t j
  · have hj' : 0 < t j / s := div_pos hj hs
    simp [posSign, hj, hj']; norm_num
  · have hj' : ¬ 0 < t j / s := mt (div_pos_iff_of_pos_right hs).mp hj
    simp [posSign, hj, hj']

private lemma add_fq2Bar_le_sq_add_mul_posSign (g₂ : ℝ) {ν₁ : ℝ} (hν₁ : 0 ≤ ν₁) (u : ℝ) :
    g₂ ^ 2 + fq2Bar g₂ ν₁ ≤ (g₂ - u) ^ 2 + ν₁ * posSign u := by
  rcases lt_trichotomy 0 u with hu | rfl | hu
  · have h := add_fq2Bar_le_fq2InnerObj g₂ hν₁ u
    rw [fq2InnerObj_def, realSign_of_pos hu] at h
    unfold posSign; rw [ite_eq_left hu]; exact h
  · unfold posSign; simp only [lt_irrefl, ↓reduceIte, sub_zero]; rw [fq2Bar_def]
    split_ifs with hg₀ hga
    · nlinarith [sq_nonneg g₂]
    · linarith
    · push Not at hg₀ hga
      have hsq : 2 * ν₁ ≤ g₂ ^ 2 :=
        (Real.sq_sqrt (by positivity)).symm.le.trans (by nlinarith [Real.sqrt_nonneg (2 * ν₁)])
      linarith
  · have h := add_fq2Bar_le_fq2InnerObj g₂ hν₁ u
    rw [fq2InnerObj_def, realSign_of_neg hu] at h
    unfold posSign; rw [ite_eq_right (not_lt_of_gt hu)]; exact h

private lemma mode_threshold_cast_eq (mode : InjectivityMode) (n : ℕ) :
    (mode.threshold n : ℝ) = (mode.threshold 1 : ℝ) * (n : ℝ) := by
  cases mode <;> simp [Nat.cast_mul]

private lemma exists_euclNorm_eq_and_sum_mul_eq {d : ℕ} [NeZero d] {c : ℝ} (hc : 0 ≤ c)
    (v : Fin d → ℝ) :
    ∃ y : Fin d → ℝ, euclNorm y = c ∧ ∑ i : Fin d, y i * v i = c * euclNorm v := by
  by_cases hv : v = 0
  · subst hv
    refine ⟨c • Pi.single (0 : Fin d) (1 : ℝ), ?_, by simp⟩
    rw [euclNorm_smul, abs_of_nonneg hc, euclNorm_def]; simp [Pi.single_apply]
  · have hnv : 0 < euclNorm v :=
      lt_of_le_of_ne (euclNorm_nonneg v) (Ne.symm (mt (euclNorm_eq_zero_iff v).mp hv))
    refine ⟨(c / euclNorm v) • v, ?_, ?_⟩
    · rw [euclNorm_smul, abs_of_nonneg (div_nonneg hc hnv.le), div_mul_cancel₀ _ hnv.ne']
    · simp only [Pi.smul_apply, smul_eq_mul]
      calc ∑ i : Fin d, c / euclNorm v * v i * v i
          = (c / euclNorm v) * ∑ i : Fin d, v i ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (c / euclNorm v) * euclNorm v ^ 2 := by rw [euclNorm_sq]
        _ = c * euclNorm v := by field_simp [hnv.ne']

private lemma sSup_phiRd2_eq {m₀ m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (G : GaussianDual2 m₀ m₁ m₂) (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) :
    sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
      euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(m₀ : ℝ))⁻¹ ∧ w = phiRd2 G x z t y₁ y₂} =
      (∑ a : Fin m₀, x a * G.2.2.1 a) +
        (√(m₀ : ℝ))⁻¹ * (∑ i : Fin m₁, relu (z i) * G.2.2.2 i) +
        euclNorm (G.1 - z) +
        (√(m₀ : ℝ))⁻¹ * euclNorm (euclNorm (reluVec z) • G.2.1 - t) := by
  let s := √(m₀ : ℝ)
  have hs_nn : 0 ≤ s⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  let C₀ := (∑ a : Fin m₀, x a * G.2.2.1 a) + s⁻¹ * (∑ i : Fin m₁, relu (z i) * G.2.2.2 i)
  let v₁ : Fin m₁ → ℝ := G.1 - z
  let v₂ : Fin m₂ → ℝ := euclNorm (reluVec z) • G.2.1 - t
  have hphi : ∀ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
      phiRd2 G x z t y₁ y₂ = C₀ + (∑ i : Fin m₁, y₁ i * v₁ i) + (∑ j : Fin m₂, y₂ j * v₂ j) := by
    intro y₁ y₂; rw [phiRd2_def]
    have h1 : (∑ i : Fin m₁, y₁ i * G.1 i) - (∑ i : Fin m₁, y₁ i * z i) =
        ∑ i : Fin m₁, y₁ i * v₁ i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [v₁]; ring
    have h2 : euclNorm (reluVec z) * (∑ j : Fin m₂, y₂ j * G.2.1 j) -
        (∑ j : Fin m₂, y₂ j * t j) = ∑ j : Fin m₂, y₂ j * v₂ j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [v₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    dsimp [C₀, s]; linarith
  obtain ⟨y₁₀, hy₁₀_n, hy₁₀_v⟩ := exists_euclNorm_eq_and_sum_mul_eq zero_le_one v₁
  obtain ⟨y₂₀, hy₂₀_n, hy₂₀_v⟩ := exists_euclNorm_eq_and_sum_mul_eq hs_nn v₂
  let W : Set ℝ := {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
    euclNorm y₁ = 1 ∧ euclNorm y₂ = s⁻¹ ∧ w = phiRd2 G x z t y₁ y₂}
  have hub : ∀ w ∈ W, w ≤ C₀ + euclNorm v₁ + s⁻¹ * euclNorm v₂ := by
    rintro w ⟨y₁, y₂, hy₁, hy₂, rfl⟩; rw [hphi y₁ y₂]
    have hb1 := (le_abs_self _).trans (abs_sum_mul_le_euclNorm y₁ v₁)
    have hb2 := (le_abs_self _).trans (abs_sum_mul_le_euclNorm y₂ v₂)
    rw [hy₁, one_mul] at hb1; rw [hy₂] at hb2; linarith
  refine le_antisymm (csSup_le ⟨_, y₁₀, y₂₀, hy₁₀_n, hy₂₀_n, rfl⟩ hub) (le_csSup ⟨_, hub⟩ ?_)
  exact ⟨y₁₀, y₂₀, hy₁₀_n, hy₂₀_n, by rw [hphi y₁₀ y₂₀, hy₁₀_v, hy₂₀_v, one_mul]⟩

private lemma feasible_fRdLifted2AtRBall_nonempty (mode : InjectivityMode) (m₀ m₁ m₂ : ℕ)
    [NeZero m₀] [NeZero m₁] {R₁ R₂ R : ℝ}
    (hR_nn : 0 ≤ R) (hR_le : R ≤ R₁ * √(m₀ : ℝ)) (hR₂ : 0 ≤ R₂) :
    ∃ (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
      euclNorm x = 1 ∧ euclNorm z ≤ R₁ * √(m₀ : ℝ) ∧ euclNorm t ≤ R₂ * (m₀ : ℝ) ∧
      euclNorm (reluVec z) = R ∧ fInj mode m₀ t < 0 := by
  let x₀ : Fin m₀ → ℝ := Pi.single 0 1
  let z₀ : Fin m₁ → ℝ := R • Pi.single 0 1
  let t₀ : Fin m₂ → ℝ := 0
  have hx₀ : euclNorm x₀ = 1 := by rw [euclNorm_def]; simp [x₀, Pi.single_apply]
  have hz₀_n : euclNorm z₀ = R := by
    rw [euclNorm_smul, abs_of_nonneg hR_nn, euclNorm_def]; simp [Pi.single_apply]
  have hz₀_relu : reluVec z₀ = z₀ := by
    ext i; rw [TauCeti.Probability.reluVec_apply, relu_of_nonneg]
    by_cases hi : i = 0
    · subst hi; simp [z₀, hR_nn]
    · simp [z₀, Pi.single_eq_of_ne hi]
  have ht₀_inj : fInj mode m₀ t₀ < 0 := by
    rw [fInj_lt_zero_iff, TauCeti.Probability.activeSupportCard_def]
    have hemp : (Finset.univ.filter fun j : Fin m₂ ↦ (0 : ℝ) < t₀ j) = ∅ := by ext j; simp [t₀]
    rw [hemp, Finset.card_empty]
    have hm₀ : 0 < m₀ := NeZero.pos m₀
    cases mode <;> simp [hm₀]
  refine ⟨x₀, z₀, t₀, hx₀, hz₀_n.le.trans hR_le, ?_, by rw [hz₀_relu, hz₀_n], ht₀_inj⟩
  rw [euclNorm_zero]; positivity

private lemma euclNorm_sub_euclNorm_le {d : ℕ} (u v : Fin d → ℝ) :
    euclNorm u - euclNorm v ≤ euclNorm (u - v) := by
  rw [euclNorm_eq_norm_toLp, euclNorm_eq_norm_toLp, euclNorm_eq_norm_toLp]
  exact norm_sub_norm_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

private lemma euclNorm_sub_le_sqrt_mul_dist {d : ℕ} (u v : Fin d → ℝ) :
    euclNorm (u - v) ≤ √(d : ℝ) * dist u v := by
  have hsum : ∑ i : Fin d, (u i - v i) ^ 2 ≤ (d : ℝ) * dist u v ^ 2 := by
    calc ∑ i : Fin d, (u i - v i) ^ 2
        ≤ ∑ _i : Fin d, dist u v ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hdi : |u i - v i| ≤ dist u v := by
            rw [← Real.dist_eq]; exact dist_le_pi_dist u v i
          nlinarith [abs_nonneg (u i - v i), sq_abs (u i - v i), dist_nonneg (x := u) (y := v)]
      _ = (d : ℝ) * dist u v ^ 2 := by simp
  calc euclNorm (u - v) = √(∑ i : Fin d, (u i - v i) ^ 2) := euclNorm_def (u - v)
    _ ≤ √((d : ℝ) * dist u v ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √(d : ℝ) * dist u v := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq dist_nonneg]

private lemma sum_mul_sub_le_euclNorm_mul_sqrt_dist {d : ℕ} (w u v : Fin d → ℝ) :
    (∑ i : Fin d, w i * u i) - (∑ i : Fin d, w i * v i) ≤
      euclNorm w * √(d : ℝ) * dist u v := by
  have hsub : (∑ i : Fin d, w i * u i) - (∑ i : Fin d, w i * v i) =
      ∑ i : Fin d, w i * (u - v) i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
  rw [hsub, mul_assoc]
  exact (le_abs_self _).trans ((abs_sum_mul_le_euclNorm w (u - v)).trans
    (mul_le_mul_of_nonneg_left (euclNorm_sub_le_sqrt_mul_dist u v) (euclNorm_nonneg w)))

private lemma continuous_fRdLifted2AtRBall (mode : InjectivityMode) {R₁ R₂ R : ℝ}
    {m₀ m₁ m₂ : ℕ} [NeZero m₀] [NeZero m₁] [NeZero m₂]
    (hR_nn : 0 ≤ R) (hR_le : R ≤ R₁ * √(m₀ : ℝ)) (hR₂ : 0 ≤ R₂) :
    Continuous (fun G : GaussianDual2 m₀ m₁ m₂ ↦ fRdLifted2AtRBall mode R₁ R₂ G R) := by
  let s := √(m₀ : ℝ)
  have hs_inv_nn : 0 ≤ s⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  let L := √(m₀ : ℝ) + s⁻¹ * (R * √(m₁ : ℝ)) + √(m₁ : ℝ) + s⁻¹ * (R * √(m₂ : ℝ))
  have hL_nn : 0 ≤ L := by dsimp [L, s]; positivity
  obtain ⟨x₀, z₀, t₀, hx₀, hz₀, ht₀, hrz₀, hinj₀⟩ :=
    feasible_fRdLifted2AtRBall_nonempty mode m₀ m₁ m₂ hR_nn hR_le hR₂
  let innerVal (G : GaussianDual2 m₀ m₁ m₂) (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) :=
    (∑ a : Fin m₀, x a * G.2.2.1 a) + s⁻¹ * (∑ i : Fin m₁, relu (z i) * G.2.2.2 i) +
      euclNorm (G.1 - z) + s⁻¹ * euclNorm (R • G.2.1 - t)
  let feasSet (G : GaussianDual2 m₀ m₁ m₂) : Set ℝ :=
    {v : ℝ | ∃ (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
      euclNorm x = 1 ∧ euclNorm z ≤ R₁ * √(m₀ : ℝ) ∧ euclNorm t ≤ R₂ * (m₀ : ℝ) ∧
      euclNorm (reluVec z) = R ∧ fInj mode m₀ t < 0 ∧
      v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
        euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(m₀ : ℝ))⁻¹ ∧ w = phiRd2 G x z t y₁ y₂}}
  have hstep : ∀ (G G' : GaussianDual2 m₀ m₁ m₂) (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ)
      (t : Fin m₂ → ℝ), euclNorm x = 1 → euclNorm (reluVec z) = R →
      innerVal G x z t - innerVal G' x z t ≤ L * dist G G' := by
    intro G G' x z t hx hrz
    have hd1 : dist G.1 G'.1 ≤ dist G G' := by rw [Prod.dist_eq]; exact le_max_left _ _
    have hd2_0 : dist G.2 G'.2 ≤ dist G G' := by rw [Prod.dist_eq]; exact le_max_right _ _
    have hd2 : dist G.2.1 G'.2.1 ≤ dist G G' :=
      le_trans (by rw [Prod.dist_eq]; exact le_max_left _ _) hd2_0
    have hd3_0 : dist G.2.2 G'.2.2 ≤ dist G G' :=
      le_trans (by rw [Prod.dist_eq]; exact le_max_right _ _) hd2_0
    have hd3 : dist G.2.2.1 G'.2.2.1 ≤ dist G G' :=
      le_trans (by rw [Prod.dist_eq]; exact le_max_left _ _) hd3_0
    have hd4 : dist G.2.2.2 G'.2.2.2 ≤ dist G G' :=
      le_trans (by rw [Prod.dist_eq]; exact le_max_right _ _) hd3_0
    have hA : (∑ a : Fin m₀, x a * G.2.2.1 a) - (∑ a : Fin m₀, x a * G'.2.2.1 a) ≤
        √(m₀ : ℝ) * dist G G' :=
      (sum_mul_sub_le_euclNorm_mul_sqrt_dist x G.2.2.1 G'.2.2.1).trans
        (by rw [hx, one_mul]; exact mul_le_mul_of_nonneg_left hd3 (Real.sqrt_nonneg _))
    have hB : s⁻¹ * (∑ i : Fin m₁, relu (z i) * G.2.2.2 i) -
        s⁻¹ * (∑ i : Fin m₁, relu (z i) * G'.2.2.2 i) ≤ s⁻¹ * (R * √(m₁ : ℝ)) * dist G G' := by
      have hrv : ∀ u : Fin m₁ → ℝ, ∑ i, relu (z i) * u i = ∑ i, reluVec z i * u i := fun u ↦
        Finset.sum_congr rfl fun i _ ↦ by rw [TauCeti.Probability.reluVec_apply]
      rw [hrv G.2.2.2, hrv G'.2.2.2, ← mul_sub, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((sum_mul_sub_le_euclNorm_mul_sqrt_dist (reluVec z) G.2.2.2 G'.2.2.2).trans
          (by rw [hrz]; exact mul_le_mul_of_nonneg_left hd4 (by positivity))) hs_inv_nn
    have hC : euclNorm (G.1 - z) - euclNorm (G'.1 - z) ≤ √(m₁ : ℝ) * dist G G' := by
      calc euclNorm (G.1 - z) - euclNorm (G'.1 - z)
          ≤ euclNorm ((G.1 - z) - (G'.1 - z)) := euclNorm_sub_euclNorm_le _ _
        _ = euclNorm (G.1 - G'.1) := congrArg euclNorm (by ext i; simp)
        _ ≤ √(m₁ : ℝ) * dist G G' :=
            (euclNorm_sub_le_sqrt_mul_dist _ _).trans
              (mul_le_mul_of_nonneg_left hd1 (Real.sqrt_nonneg _))
    have hD : s⁻¹ * euclNorm (R • G.2.1 - t) - s⁻¹ * euclNorm (R • G'.2.1 - t) ≤
        s⁻¹ * (R * √(m₂ : ℝ)) * dist G G' := by
      have hdiff : (R • G.2.1 - t) - (R • G'.2.1 - t) = R • (G.2.1 - G'.2.1) := by
        ext j; simp [mul_sub]
      rw [← mul_sub, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hs_inv_nn
      calc euclNorm (R • G.2.1 - t) - euclNorm (R • G'.2.1 - t)
          ≤ euclNorm ((R • G.2.1 - t) - (R • G'.2.1 - t)) := euclNorm_sub_euclNorm_le _ _
        _ = R * euclNorm (G.2.1 - G'.2.1) := by rw [hdiff, euclNorm_smul, abs_of_nonneg hR_nn]
        _ ≤ R * √(m₂ : ℝ) * dist G G' := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              ((euclNorm_sub_le_sqrt_mul_dist _ _).trans
                (mul_le_mul_of_nonneg_left hd2 (Real.sqrt_nonneg _))) hR_nn
    dsimp [innerVal, L]; linarith
  have hbdd : ∀ G : GaussianDual2 m₀ m₁ m₂, BddBelow (feasSet G) := fun G ↦ by
    refine ⟨-euclNorm G.2.2.1 - s⁻¹ * (R * euclNorm G.2.2.2), ?_⟩
    rintro v ⟨x, z, t, hx, _, _, hrz, _, rfl⟩; rw [sSup_phiRd2_eq, hrz]
    have h1 := neg_le_of_abs_le (abs_sum_mul_le_euclNorm x G.2.2.1)
    rw [hx, one_mul] at h1
    have hrv : ∑ i : Fin m₁, relu (z i) * G.2.2.2 i = ∑ i : Fin m₁, reluVec z i * G.2.2.2 i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [TauCeti.Probability.reluVec_apply]
    have h2 := neg_le_of_abs_le (abs_sum_mul_le_euclNorm (reluVec z) G.2.2.2)
    rw [hrz] at h2
    have h2' := mul_le_mul_of_nonneg_left (hrv.symm ▸ h2) hs_inv_nn
    linarith [euclNorm_nonneg (G.1 - z), mul_nonneg hs_inv_nn (euclNorm_nonneg (R • G.2.1 - t))]
  have hlip_pair : ∀ G G' : GaussianDual2 m₀ m₁ m₂,
      fRdLifted2AtRBall mode R₁ R₂ G R - fRdLifted2AtRBall mode R₁ R₂ G' R ≤ L * dist G G' := by
    intro G G'
    suffices h : fRdLifted2AtRBall mode R₁ R₂ G R - L * dist G G' ≤ sInf (feasSet G') by
      rw [fRdLifted2AtRBall_def (G := G')]; linarith
    refine le_csInf ⟨_, x₀, z₀, t₀, hx₀, hz₀, ht₀, hrz₀, hinj₀, rfl⟩ ?_
    rintro v' ⟨x, z, t, hx, hz, ht, hrz, hinj, rfl⟩
    have hleG : fRdLifted2AtRBall mode R₁ R₂ G R ≤ innerVal G x z t := by
      rw [fRdLifted2AtRBall_def]
      exact (csInf_le (hbdd G) ⟨x, z, t, hx, hz, ht, hrz, hinj, rfl⟩).trans_eq
        (by rw [sSup_phiRd2_eq, hrz])
    rw [sSup_phiRd2_eq, hrz]; linarith [hstep G G' x z t hx hrz]
  let K : ℝ≥0 := ⟨L, hL_nn⟩
  refine (LipschitzWith.of_dist_le_mul (K := K) fun G G' ↦ ?_).continuous
  rw [Real.dist_eq]; change |fRdLifted2AtRBall mode R₁ R₂ G R - fRdLifted2AtRBall mode R₁ R₂ G' R| ≤
    L * dist G G'
  rw [abs_le]
  exact ⟨by have := hlip_pair G' G; rw [dist_comm] at this; linarith, hlip_pair G G'⟩

/-- Single-cell coordinatewise lower-bound surrogate for `fRdLifted2AtRBall` at parameters
`(r, gbar1, gbar2, γ_sph, ν, γ)` and midpoint-discretization slack `δ ≥ 0`. -/
noncomputable def liftedCellLowerBound (mode : InjectivityMode)
    (r gbar1 gbar2 γ_sph ν γ δ : ℝ) {m₀ m₁ m₂ : ℕ} (G : GaussianDual2 m₀ m₁ m₂) : ℝ :=
  let s := √(m₀ : ℝ);
  (-γ_sph * s - (∑ a : Fin m₀, G.2.2.1 a ^ 2) / (4 * γ_sph * s)) +
    ((gbar1 - δ / 4 - γ * r ^ 2) * s +
      s⁻¹ * ∑ i : Fin m₁, fq1Bar (G.1 i) (G.2.2.2 i) gbar1 γ) +
    ((gbar2 - δ / 4 - ν * (2 * (mode.threshold 1 : ℝ) - (m₂ : ℝ) / (m₀ : ℝ))) * s +
      s⁻¹ * (r ^ 2 / (4 * gbar2)) *
        ∑ j : Fin m₂, (G.2.1 j ^ 2 + fq2Bar (G.2.1 j) (4 * gbar2 * ν / r ^ 2)))

theorem liftedCellLowerBound_def (mode : InjectivityMode)
    (r gbar1 gbar2 γ_sph ν γ δ : ℝ) {m₀ m₁ m₂ : ℕ} (G : GaussianDual2 m₀ m₁ m₂) :
    liftedCellLowerBound mode r gbar1 gbar2 γ_sph ν γ δ G =
      (-γ_sph * √(m₀ : ℝ) - (∑ a : Fin m₀, G.2.2.1 a ^ 2) / (4 * γ_sph * √(m₀ : ℝ))) +
        ((gbar1 - δ / 4 - γ * r ^ 2) * √(m₀ : ℝ) +
          (√(m₀ : ℝ))⁻¹ * ∑ i : Fin m₁, fq1Bar (G.1 i) (G.2.2.2 i) gbar1 γ) +
        ((gbar2 - δ / 4 - ν * (2 * (mode.threshold 1 : ℝ) - (m₂ : ℝ) / (m₀ : ℝ))) * √(m₀ : ℝ) +
          (√(m₀ : ℝ))⁻¹ * (r ^ 2 / (4 * gbar2)) *
            ∑ j : Fin m₂, (G.2.1 j ^ 2 + fq2Bar (G.2.1 j) (4 * gbar2 * ν / r ^ 2))) := by
  unfold liftedCellLowerBound; rfl

/-- Exact finite-`n` factored Gaussian moment-generating integral for `liftedCellLowerBound`. -/
theorem integral_exp_liftedCellLowerBound_eq (mode : InjectivityMode)
    {c₃ r gbar1 gbar2 γ_sph ν γ δ : ℝ} {m₀ m₁ m₂ : ℕ} [NeZero m₀]
    (hc₃ : 0 < c₃) (hr : 0 < r) (hgbar1 : 0 < gbar1) (hgbar2 : 0 < gbar2)
    (hγ_sph : c₃ / 2 < γ_sph) (hval : IsValidPlDual2 c₃ r gbar1 gbar2 ν γ) :
    Integrable
        (fun G : GaussianDual2 m₀ m₁ m₂ ↦
          Real.exp (-c₃ * √(m₀ : ℝ) * liftedCellLowerBound mode r gbar1 gbar2 γ_sph ν γ δ G))
        (gaussianDual2Measure m₀ m₁ m₂) ∧
      (∫ G, Real.exp (-c₃ * √(m₀ : ℝ) * liftedCellLowerBound mode r gbar1 gbar2 γ_sph ν γ δ G)
          ∂(gaussianDual2Measure m₀ m₁ m₂) =
        Real.exp (-c₃ * (m₀ : ℝ) *
          (-γ_sph + (gbar1 - δ / 4 - γ * r ^ 2) +
            (gbar2 - δ / 4 - ν * (2 * (mode.threshold 1 : ℝ) - (m₂ : ℝ) / (m₀ : ℝ))))) *
          ((1 - c₃ / (2 * γ_sph)) ^ (-(1 / 2 : ℝ))) ^ m₀ *
          (fq1Lift c₃ gbar1 γ) ^ m₁ *
          (fq2Lift c₃ r gbar2 (4 * gbar2 * ν / r ^ 2)) ^ m₂) := by
  obtain ⟨hν, hden, hb, hquad, hs2⟩ := (isValidPlDual2_iff _ _ _ _ _ _).mp hval
  let s := √(m₀ : ℝ)
  have hm₀_pos : 0 < (m₀ : ℝ) := Nat.cast_pos.mpr (NeZero.pos m₀)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hm₀_pos
  let ν₁ := 4 * gbar2 * ν / r ^ 2
  have hν₁ : 0 ≤ ν₁ := by dsimp [ν₁]; positivity
  let cConst := -c₃ * (m₀ : ℝ) *
    (-γ_sph + (gbar1 - δ / 4 - γ * r ^ 2) +
      (gbar2 - δ / 4 - ν * (2 * (mode.threshold 1 : ℝ) - (m₂ : ℝ) / (m₀ : ℝ))))
  let fA : ℝ → ℝ := fun h ↦ Real.exp (c₃ * h ^ 2 / (4 * γ_sph))
  let fB : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-c₃ * fq1Bar p.1 p.2 gbar1 γ)
  let fC : ℝ → ℝ := fun g ↦ Real.exp (-(c₃ * (r ^ 2 / (4 * gbar2))) * (g ^ 2 + fq2Bar g ν₁))
  let FA : (Fin m₀ → ℝ) → ℝ := fun h₁ ↦ Real.exp cConst * ∏ a : Fin m₀, fA (h₁ a)
  let FB : (Fin m₁ → ℝ) × (Fin m₁ → ℝ) → ℝ := fun p ↦ ∏ i : Fin m₁, fB (p.1 i, p.2 i)
  let FC : (Fin m₂ → ℝ) → ℝ := fun g₂ ↦ ∏ j : Fin m₂, fC (g₂ j)
  have hrew : ∀ G : GaussianDual2 m₀ m₁ m₂,
      Real.exp (-c₃ * s * liftedCellLowerBound mode r gbar1 gbar2 γ_sph ν γ δ G) =
        FA G.2.2.1 * FB (G.1, G.2.2.2) * FC G.2.1 := by
    intro G; rw [liftedCellLowerBound_def]
    have hγs : 0 < γ_sph := by linarith
    have hsc : -c₃ * s *
        ((-γ_sph * s - (∑ a : Fin m₀, G.2.2.1 a ^ 2) / (4 * γ_sph * s)) +
          ((gbar1 - δ / 4 - γ * r ^ 2) * s +
            s⁻¹ * ∑ i : Fin m₁, fq1Bar (G.1 i) (G.2.2.2 i) gbar1 γ) +
          ((gbar2 - δ / 4 - ν * (2 * (mode.threshold 1 : ℝ) - (m₂ : ℝ) / (m₀ : ℝ))) * s +
            s⁻¹ * (r ^ 2 / (4 * gbar2)) *
              ∑ j : Fin m₂, (G.2.1 j ^ 2 + fq2Bar (G.2.1 j) ν₁))) =
        (cConst + (c₃ / (4 * γ_sph)) * ∑ a : Fin m₀, G.2.2.1 a ^ 2) +
          ((-c₃) * ∑ i : Fin m₁, fq1Bar (G.1 i) (G.2.2.2 i) gbar1 γ) +
          (-(c₃ * (r ^ 2 / (4 * gbar2))) *
            ∑ j : Fin m₂, (G.2.1 j ^ 2 + fq2Bar (G.2.1 j) ν₁)) := by
      dsimp [cConst, s] at *
      field_simp [hs_pos.ne', hγs.ne', hgbar2.ne']
      ring_nf; rw [Real.sq_sqrt hm₀_pos.le]; ring
    have hlin : -c₃ * s *
        ((-γ_sph * s - (∑ a : Fin m₀, G.2.2.1 a ^ 2) / (4 * γ_sph * s)) +
          ((gbar1 - δ / 4 - γ * r ^ 2) * s +
            s⁻¹ * ∑ i : Fin m₁, fq1Bar (G.1 i) (G.2.2.2 i) gbar1 γ) +
          ((gbar2 - δ / 4 - ν * (2 * (mode.threshold 1 : ℝ) - (m₂ : ℝ) / (m₀ : ℝ))) * s +
            s⁻¹ * (r ^ 2 / (4 * gbar2)) *
              ∑ j : Fin m₂, (G.2.1 j ^ 2 + fq2Bar (G.2.1 j) ν₁))) =
        (cConst + ∑ a : Fin m₀, c₃ * G.2.2.1 a ^ 2 / (4 * γ_sph)) +
          (∑ i : Fin m₁, -c₃ * fq1Bar (G.1 i) (G.2.2.2 i) gbar1 γ) +
          (∑ j : Fin m₂, -(c₃ * (r ^ 2 / (4 * gbar2))) * (G.2.1 j ^ 2 + fq2Bar (G.2.1 j) ν₁)) := by
      rw [hsc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      have hS₀ : ∑ a : Fin m₀, c₃ / (4 * γ_sph) * G.2.2.1 a ^ 2 =
          ∑ a : Fin m₀, c₃ * G.2.2.1 a ^ 2 / (4 * γ_sph) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hS₀]
    change Real.exp (-c₃ * s * _) = _
    rw [hlin, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_sum, Real.exp_sum, Real.exp_sum]
  have hfA_int := integrable_exp_mul_sq_div_four_gaussianReal hc₃ hγ_sph
  have hfB_int := integrable_exp_fq1Bar_prod hc₃ hgbar1 hden hb hquad
  have hfB_cont : Continuous fB :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_fq1Bar hgbar1 hden))
  have hfB_snd : ∀ x : ℝ, Integrable (fun y : ℝ ↦ fB (x, y)) (gaussianReal 0 1) :=
    fun x ↦ integrable_exp_fq1Bar_snd c₃ x hgbar1 hden hb
  have hfC_int := integrable_exp_fq2Bar_gaussianReal c₃ r gbar2 hν₁
  have hfC_cont : Continuous fC :=
    Real.continuous_exp.comp
      (continuous_const.mul ((continuous_id.pow 2).add (continuous_fq2Bar hν₁)))
  have hFB_i : ∀ i : Fin m₁,
      Continuous (fun p : (Fin m₁ → ℝ) × (Fin m₁ → ℝ) ↦ fB (p.1 i, p.2 i)) :=
    fun i ↦ hfB_cont.comp (by fun_prop)
  have hFC_j : ∀ j : Fin m₂, Continuous (fun g₂ : Fin m₂ → ℝ ↦ fC (g₂ j)) :=
    fun j ↦ hfC_cont.comp (continuous_apply j)
  obtain ⟨hFB_int, hFB_val⟩ := integrable_and_integral_prod_pi_2d m₁
    (fun _ ↦ (Real.exp_pos _).le) hfB_cont hfB_int hfB_snd
  obtain ⟨hint_all, hval_all⟩ := integrable_and_integral_prod_gaussianDual2
    (FA := FA) (FB := FB) (FC := FC)
    (fun _ ↦ mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    (by fun_prop) (by fun_prop) (by fun_prop)
    ((MeasureTheory.Integrable.fintype_prod (f := fun _ ↦ fA) fun _ ↦ hfA_int).const_mul _) hFB_int
    (fun g₁ ↦ MeasureTheory.Integrable.fintype_prod (f := fun i y ↦ fB (g₁ i, y))
      fun i ↦ hfB_snd (g₁ i))
    (MeasureTheory.Integrable.fintype_prod (f := fun _ ↦ fC) fun _ ↦ hfC_int)
  refine ⟨hint_all.congr (Eventually.of_forall fun G ↦ (hrew G).symm), ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hrew), hval_all]
  have hIA : ∫ h₁, FA h₁ ∂(Measure.pi fun _ : Fin m₀ ↦ gaussianReal 0 1) =
      Real.exp cConst * ((1 - c₃ / (2 * γ_sph)) ^ (-(1 / 2 : ℝ))) ^ m₀ := by
    dsimp [FA]
    rw [integral_const_mul, MeasureTheory.integral_fintype_prod_eq_pow fA, Fintype.card_fin]
    exact congrArg (Real.exp cConst * · ^ m₀)
      (integral_exp_mul_sq_div_four_gaussianReal hc₃ hγ_sph)
  have hIC : ∫ g₂, FC g₂ ∂(Measure.pi fun _ : Fin m₂ ↦ gaussianReal 0 1) =
      (fq2Lift c₃ r gbar2 ν₁) ^ m₂ := by
    dsimp [FC]
    rw [MeasureTheory.integral_fintype_prod_eq_pow fC, Fintype.card_fin]
    exact congrArg (· ^ m₂) (integral_exp_fq2Bar_gaussianReal hν₁ hs2)
  rw [hIA, hFB_val, hIC, ← fq1Lift_def]

private lemma exp_neg_fRdLifted2AtRBall_le_sum (mode : InjectivityMode)
    {R₁ R₂ c₃ r γ_sph δ : ℝ} {N : ℕ} [NeZero N] {m₀ m₁ m₂ : ℕ}
    [NeZero m₀] [NeZero m₁] [NeZero m₂]
    (hc₃ : 0 < c₃) (hr : 0 < r) (hrR₁ : r ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hγ_sph : 0 < γ_sph) (hδ : 0 < δ)
    (νMap γMap : Fin N × Fin N → ℝ)
    (hν : ∀ p, 0 ≤ νMap p)
    (hden : ∀ p, 0 < 1 + 4 * γMap p * gridGamma δ p.1)
    (G : GaussianDual2 m₀ m₁ m₂) :
    Real.exp (-c₃ * √(m₀ : ℝ) * fRdLifted2AtRBall mode R₁ R₂ G (r * √(m₀ : ℝ))) ≤
      Real.exp (-c₃ * √(m₀ : ℝ) * liftedOverflowLowerBound c₃ r γ_sph ((N : ℝ) * δ) G) +
        ∑ p : Fin N × Fin N,
          Real.exp (-c₃ * √(m₀ : ℝ) *
            liftedCellLowerBound mode r (gridGamma δ p.1) (gridGamma δ p.2)
              γ_sph (νMap p) (γMap p) δ G) := by
  let s := √(m₀ : ℝ)
  have hm₀_pos : 0 < (m₀ : ℝ) := Nat.cast_pos.mpr (NeZero.pos m₀)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hm₀_pos
  let M := (N : ℝ) * δ
  let menu : Option (Fin N × Fin N) → ℝ := fun q ↦
    match q with
    | none => liftedOverflowLowerBound c₃ r γ_sph M G
    | some p => liftedCellLowerBound mode r (gridGamma δ p.1) (gridGamma δ p.2)
        γ_sph (νMap p) (γMap p) δ G
  have hlow_menu : Finset.univ.inf' Finset.univ_nonempty menu ≤
      fRdLifted2AtRBall mode R₁ R₂ G (r * s) := by
    rw [fRdLifted2AtRBall_def]
    obtain ⟨x₀, z₀, t₀, hx₀, hz₀, ht₀, hrz₀, hinj₀⟩ :=
      feasible_fRdLifted2AtRBall_nonempty mode m₀ m₁ m₂
        (mul_nonneg hr.le hs_pos.le) (mul_le_mul_of_nonneg_right hrR₁ hs_pos.le) hR₂
    refine le_csInf ⟨_, x₀, z₀, t₀, hx₀, hz₀, ht₀, hrz₀, hinj₀, rfl⟩ ?_
    rintro v ⟨x, z, t, hx, _, _, hrz, hinj, rfl⟩
    rw [sSup_phiRd2_eq, hrz]
    have hpartA : -γ_sph * s - (∑ a : Fin m₀, G.2.2.1 a ^ 2) / (4 * γ_sph * s) ≤
        ∑ a : Fin m₀, x a * G.2.2.1 a := by
      have hcs := neg_le_of_abs_le (abs_sum_mul_le_euclNorm x G.2.2.1)
      rw [hx, one_mul] at hcs
      have hsq := sqrt_le_add_div_four
        (Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ sq_nonneg (G.2.2.1 a))
        (mul_pos hγ_sph hs_pos)
      rw [← euclNorm_def, ← mul_assoc] at hsq; linarith
    let u₁ := euclNorm (G.1 - z) / s
    let u₂ := s⁻¹ * euclNorm ((r * s) • G.2.1 - t) / s
    by_cases hu_all : u₁ ≤ M ∧ u₂ ≤ M
    · obtain ⟨k₁, hk₁⟩ := exists_gridGamma_secant_le hδ (div_nonneg (euclNorm_nonneg _) hs_pos.le)
        hu_all.1
      obtain ⟨k₂, hk₂⟩ := exists_gridGamma_secant_le hδ
        (div_nonneg (mul_nonneg (inv_nonneg.mpr hs_pos.le) (euclNorm_nonneg _)) hs_pos.le) hu_all.2
      refine (Finset.inf'_le menu (Finset.mem_univ (some (k₁, k₂)))).trans ?_
      dsimp [menu]; rw [liftedCellLowerBound_def]
      let g1 := gridGamma δ k₁
      let g2 := gridGamma δ k₂
      have hg1 : 0 < g1 := gridGamma_pos hδ k₁
      have hg2 : 0 < g2 := gridGamma_pos hδ k₂
      have hnorm1 : (g1 - δ / 4) * s + (∑ i : Fin m₁, (G.1 i - z i) ^ 2) / (4 * g1 * s) ≤
          euclNorm (G.1 - z) := by
        have hm := mul_le_mul_of_nonneg_right hk₁ hs_pos.le
        have hu1_sq : u₁ ^ 2 / (4 * g1) * s =
            (∑ i : Fin m₁, (G.1 i - z i) ^ 2) / (4 * g1 * s) := by
          dsimp [u₁]; rw [div_pow, euclNorm_sq]
          simp only [Pi.sub_apply]; field_simp [hs_pos.ne', hg1.ne']
        linarith [div_mul_cancel₀ (euclNorm (G.1 - z)) hs_pos.ne']
      have hrz_sq : ∑ i : Fin m₁, relu (z i) ^ 2 = r ^ 2 * (m₀ : ℝ) := by
        have h1 : ∑ i : Fin m₁, relu (z i) ^ 2 = euclNorm (reluVec z) ^ 2 := by
          rw [euclNorm_sq]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [TauCeti.Probability.reluVec_apply]
        rw [h1, hrz, mul_pow, Real.sq_sqrt hm₀_pos.le]
      have hB_cell : (g1 - δ / 4 - γMap (k₁, k₂) * r ^ 2) * s +
          s⁻¹ * ∑ i : Fin m₁, fq1Bar (G.1 i) (G.2.2.2 i) g1 (γMap (k₁, k₂)) ≤
          euclNorm (G.1 - z) + s⁻¹ * ∑ i : Fin m₁, relu (z i) * G.2.2.2 i := by
        have hsum_fq1 : ∑ i : Fin m₁, fq1Bar (G.1 i) (G.2.2.2 i) g1 (γMap (k₁, k₂)) ≤
            ∑ i : Fin m₁, fq1InnerObj (G.1 i) (G.2.2.2 i) g1 (γMap (k₁, k₂)) (z i) :=
          Finset.sum_le_sum fun i _ ↦ fq1Bar_le_fq1InnerObj hg1 (hden (k₁, k₂)) (z i)
        have hsum_eq : s⁻¹ * ∑ i : Fin m₁,
            fq1InnerObj (G.1 i) (G.2.2.2 i) g1 (γMap (k₁, k₂)) (z i) =
            (∑ i : Fin m₁, (G.1 i - z i) ^ 2) / (4 * g1 * s) +
              s⁻¹ * (∑ i : Fin m₁, relu (z i) * G.2.2.2 i) +
              γMap (k₁, k₂) * r ^ 2 * s := by
          simp_rw [fq1InnerObj_def, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
            hrz_sq]
          dsimp [s] at *; field_simp [hs_pos.ne', hg1.ne']
          ring_nf; rw [Real.sq_sqrt hm₀_pos.le]
        linarith [mul_le_mul_of_nonneg_left hsum_fq1 (inv_nonneg.mpr hs_pos.le)]
      have hnorm2 : (g2 - δ / 4) * s +
          s⁻¹ * (r ^ 2 / (4 * g2)) * ∑ j : Fin m₂, (G.2.1 j - t j / (r * s)) ^ 2 ≤
          s⁻¹ * euclNorm ((r * s) • G.2.1 - t) := by
        have hm := mul_le_mul_of_nonneg_right hk₂ hs_pos.le
        have hu2_sq : u₂ ^ 2 / (4 * g2) * s =
            s⁻¹ * (r ^ 2 / (4 * g2)) * ∑ j : Fin m₂, (G.2.1 j - t j / (r * s)) ^ 2 := by
          dsimp [u₂]; rw [div_pow, mul_pow, euclNorm_sq]
          have hterm : ∑ j : Fin m₂, ((r * s) • G.2.1 - t) j ^ 2 =
              (r * s) ^ 2 * ∑ j : Fin m₂, (G.2.1 j - t j / (r * s)) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hr.ne', hs_pos.ne']
          rw [hterm]; field_simp [hs_pos.ne', hg2.ne']
        linarith [div_mul_cancel₀ (s⁻¹ * euclNorm ((r * s) • G.2.1 - t)) hs_pos.ne']
      have hinj_le : (activeSupportCard t : ℝ) ≤ (mode.threshold 1 : ℝ) * (m₀ : ℝ) := by
        rw [← mode_threshold_cast_eq mode m₀]
        exact_mod_cast (fInj_lt_zero_iff mode m₀ t).mp hinj |>.le
      have hcard := activeSupportCard_eq_half_sum_one_add_posSign t (mul_pos hr hs_pos)
      have hν_nonpos : (2 * νMap (k₁, k₂) / s) *
          ((1 / 2) * (∑ j : Fin m₂, (1 + posSign (t j / (r * s)))) -
            (mode.threshold 1 : ℝ) * (m₀ : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith [hν (k₁, k₂)]) hs_pos.le)
          (by linarith)
      have hC_cell : (g2 - δ / 4 - νMap (k₁, k₂) *
          (2 * (mode.threshold 1 : ℝ) - (m₂ : ℝ) / (m₀ : ℝ))) * s +
          s⁻¹ * (r ^ 2 / (4 * g2)) * ∑ j : Fin m₂,
            (G.2.1 j ^ 2 + fq2Bar (G.2.1 j) (4 * g2 * νMap (k₁, k₂) / r ^ 2)) ≤
          s⁻¹ * euclNorm ((r * s) • G.2.1 - t) := by
        let ν₁ := 4 * g2 * νMap (k₁, k₂) / r ^ 2
        have hν₁ : 0 ≤ ν₁ := div_nonneg (mul_nonneg (by positivity) (hν (k₁, k₂))) (sq_nonneg r)
        have hsum_fq2 : ∑ j : Fin m₂, (G.2.1 j ^ 2 + fq2Bar (G.2.1 j) ν₁) ≤
            ∑ j : Fin m₂, ((G.2.1 j - t j / (r * s)) ^ 2 + ν₁ * posSign (t j / (r * s))) :=
          Finset.sum_le_sum fun j _ ↦
            add_fq2Bar_le_sq_add_mul_posSign (G.2.1 j) hν₁ (t j / (r * s))
        have hsum_eq : s⁻¹ * (r ^ 2 / (4 * g2)) *
            ∑ j : Fin m₂, ((G.2.1 j - t j / (r * s)) ^ 2 + ν₁ * posSign (t j / (r * s))) =
            s⁻¹ * (r ^ 2 / (4 * g2)) * ∑ j : Fin m₂, (G.2.1 j - t j / (r * s)) ^ 2 +
              (νMap (k₁, k₂) / s) * ∑ j : Fin m₂, posSign (t j / (r * s)) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          dsimp [ν₁]; field_simp [hs_pos.ne', hg2.ne', hr.ne']
        have hconst_eq : (2 * νMap (k₁, k₂) / s) *
            ((1 / 2) * (∑ j : Fin m₂, (1 + posSign (t j / (r * s)))) -
              (mode.threshold 1 : ℝ) * (m₀ : ℝ)) =
            -νMap (k₁, k₂) * (2 * (mode.threshold 1 : ℝ) - (m₂ : ℝ) / (m₀ : ℝ)) * s +
              (νMap (k₁, k₂) / s) * ∑ j : Fin m₂, posSign (t j / (r * s)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
          dsimp [s] at *; field_simp [hs_pos.ne', hm₀_pos.ne']
          ring_nf; rw [Real.sq_sqrt hm₀_pos.le]; ring_nf
        have hcoef_nn : 0 ≤ s⁻¹ * (r ^ 2 / (4 * g2)) := by positivity
        have hm := mul_le_mul_of_nonneg_left hsum_fq2 hcoef_nn
        dsimp [ν₁] at hm hsum_eq; linarith
      dsimp [s] at hpartA hB_cell hC_cell; linarith
    · have hu_gt : M * s < euclNorm (G.1 - z) + s⁻¹ * euclNorm ((r * s) • G.2.1 - t) := by
        have h1_nn := euclNorm_nonneg (G.1 - z)
        have h2_nn := mul_nonneg (inv_nonneg.mpr hs_pos.le) (euclNorm_nonneg ((r * s) • G.2.1 - t))
        by_cases hu1 : u₁ ≤ M
        · linarith [(lt_div_iff₀ hs_pos).mp (not_le.mp fun h2 ↦ hu_all ⟨hu1, h2⟩)]
        · linarith [(lt_div_iff₀ hs_pos).mp (not_le.mp hu1)]
      refine (Finset.inf'_le menu (Finset.mem_univ none)).trans ?_
      dsimp [menu]; rw [liftedOverflowLowerBound_def]
      have hcs2 : -(r * euclNorm G.2.2.2) ≤ s⁻¹ * ∑ i : Fin m₁, relu (z i) * G.2.2.2 i := by
        have heq : (∑ i : Fin m₁, relu (z i) * G.2.2.2 i) =
            ∑ i : Fin m₁, reluVec z i * G.2.2.2 i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [TauCeti.Probability.reluVec_apply]
        rw [heq]
        have := neg_le_of_abs_le (abs_sum_mul_le_euclNorm (reluVec z) G.2.2.2)
        rw [hrz] at this
        have hm := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hs_pos.le)
        have hcan : s⁻¹ * -(r * s * euclNorm G.2.2.2) = -(r * euclNorm G.2.2.2) := by
          field_simp [hs_pos.ne']
        linarith
      have hsq2 := sqrt_le_add_div_four
        (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (G.2.2.2 i))
        (mul_pos (mul_pos hc₃ hr) hs_pos)
      rw [← euclNorm_def] at hsq2
      have hmul_r : r * euclNorm G.2.2.2 ≤
          c₃ * r ^ 2 * s + (∑ i : Fin m₁, G.2.2.2 i ^ 2) / (4 * c₃ * s) := by
        have hm := mul_le_mul_of_nonneg_left hsq2 hr.le
        have hcan : r * (c₃ * r * s + (∑ i : Fin m₁, G.2.2.2 i ^ 2) / (4 * (c₃ * r * s))) =
            c₃ * r ^ 2 * s + (∑ i : Fin m₁, G.2.2.2 i ^ 2) / (4 * c₃ * s) := by
          field_simp [hc₃.ne', hr.ne', hs_pos.ne']
        linarith
      dsimp [s] at hpartA hu_gt hcs2 hmul_r; linarith
  obtain ⟨q₀, _, hq₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty menu
  have hexp_le : Real.exp (-c₃ * s * fRdLifted2AtRBall mode R₁ R₂ G (r * s)) ≤
      Real.exp (-c₃ * s * menu q₀) := by
    rw [Real.exp_le_exp]; rw [hq₀] at hlow_menu; nlinarith [mul_pos hc₃ hs_pos]
  have hmem_sum : Real.exp (-c₃ * s * menu q₀) ≤
      ∑ q : Option (Fin N × Fin N), Real.exp (-c₃ * s * menu q) :=
    Finset.single_le_sum (f := fun q : Option (Fin N × Fin N) ↦ Real.exp (-c₃ * s * menu q))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ q₀)
  calc Real.exp (-c₃ * s * fRdLifted2AtRBall mode R₁ R₂ G (r * s))
      ≤ ∑ q : Option (Fin N × Fin N), Real.exp (-c₃ * s * menu q) := hexp_le.trans hmem_sum
    _ = Real.exp (-c₃ * s * menu none) + ∑ p : Fin N × Fin N, Real.exp (-c₃ * s * menu (some p)) :=
      Fintype.sum_option fun q ↦ Real.exp (-c₃ * s * menu q)

/-- Unconditional finite-`n`-to-asymptotic lower-bound bridge for `liftedDualPot2`: if `V` minorizes
`sup_{(ν, γ)} plRdtKernel2` for every `(gbar1, gbar2) ∈ (0, ∞)²`, then for every `ε > 0`,
`V - ε ≤ liftedDualPot2 mode R₁ R₂ c₃ r m n` holds eventually along `n → ∞` under
`IsProportionalRegime m ![1, α₁, α₂]`. -/
theorem eventually_ge_sub_liftedDualPot2 (mode : InjectivityMode) {α₁ α₂ R₁ R₂ c₃ r V : ℝ}
    {m : ℕ → Fin 3 → ℕ} (hprop : IsProportionalRegime m ![1, α₁, α₂])
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hc₃ : 0 < c₃) (hr : 0 < r) (hrR₁ : r ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hV : ∀ gbar1 gbar2 : ℝ, 0 < gbar1 → 0 < gbar2 →
      ∃ ν γ : ℝ, IsValidPlDual2 c₃ r gbar1 gbar2 ν γ ∧
        V ≤ plRdtKernel2 mode α₁ α₂ c₃ r gbar1 gbar2 ν γ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, V - ε ≤ liftedDualPot2 mode R₁ R₂ c₃ r m n := by
  obtain ⟨hm₀, _, hlim⟩ := (isProportionalRegime_iff m ![1, α₁, α₂]).mp hprop
  have hlim1 : Tendsto (fun n : ℕ ↦ (m n 1 : ℝ) / (n : ℝ)) atTop (𝓝 α₁) := by simpa using hlim 1
  have hlim2 : Tendsto (fun n : ℕ ↦ (m n 2 : ℝ) / (n : ℝ)) atTop (𝓝 α₂) := by simpa using hlim 2
  let γ_sph := gammaSphHat c₃
  have hγ_sph : c₃ / 2 < γ_sph := half_lt_gammaSphHat c₃
  have hγ_pos : 0 < γ_sph := by linarith [hc₃]
  let δ := ε
  have hδ : 0 < δ := hε
  let M₀ := max 1 (V - c₃ / 2 - c₃ / 2 * r ^ 2 - sphSaddleObj c₃ γ_sph + c₃ * r ^ 2 +
    (α₁ / (2 * c₃)) * Real.log 2 + 1)
  let N : ℕ := max 1 ⌈M₀ / δ⌉₊
  have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le one_pos (le_max_left _ _))⟩
  let M := (N : ℝ) * δ
  have hM_ge : M₀ ≤ M := (div_le_iff₀ hδ).mp
    ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈M₀ / δ⌉₊))
  have hchoice : ∀ p : Fin N × Fin N,
      ∃ q : ℝ × ℝ, IsValidPlDual2 c₃ r (gridGamma δ p.1) (gridGamma δ p.2) q.1 q.2 ∧
        V ≤ plRdtKernel2 mode α₁ α₂ c₃ r (gridGamma δ p.1) (gridGamma δ p.2) q.1 q.2 := fun p ↦ by
    obtain ⟨ν, γ, h1, h2⟩ := hV _ _ (gridGamma_pos hδ p.1) (gridGamma_pos hδ p.2)
    exact ⟨(ν, γ), h1, h2⟩
  choose dualPair hdualValid hdualLe using hchoice
  let νMap : Fin N × Fin N → ℝ := fun p ↦ (dualPair p).1
  let γMap : Fin N × Fin N → ℝ := fun p ↦ (dualPair p).2
  let R_tar := c₃ / 2 + c₃ / 2 * r ^ 2 - V + ε / 2
  let overRate (r₁ : ℝ) : ℝ :=
    γ_sph - (M - c₃ * r ^ 2) - (1 / (2 * c₃)) * Real.log (1 - c₃ / (2 * γ_sph)) +
      (r₁ / (2 * c₃)) * Real.log 2
  let cellRate (r₁ r₂ : ℝ) (p : Fin N × Fin N) : ℝ :=
    -(-γ_sph + (gridGamma δ p.1 - δ / 4 - γMap p * r ^ 2) +
        (gridGamma δ p.2 - δ / 4 - νMap p * (2 * (mode.threshold 1 : ℝ) - r₂))) -
      (1 / (2 * c₃)) * Real.log (1 - c₃ / (2 * γ_sph)) +
      (r₁ / c₃) * Real.log (fq1Lift c₃ (gridGamma δ p.1) (γMap p)) +
      (r₂ / c₃) * Real.log (fq2Lift c₃ r (gridGamma δ p.2) (4 * gridGamma δ p.2 * νMap p / r ^ 2))
  have hover_lt : overRate α₁ < R_tar + ε / 4 := by
    have hM₀_le : V - c₃ / 2 - c₃ / 2 * r ^ 2 - sphSaddleObj c₃ γ_sph + c₃ * r ^ 2 +
        (α₁ / (2 * c₃)) * Real.log 2 + 1 ≤ M₀ := le_max_right _ _
    have hsph : γ_sph - (1 / (2 * c₃)) * Real.log (1 - c₃ / (2 * γ_sph)) =
        -sphSaddleObj c₃ γ_sph := by rw [sphSaddleObj_def]; ring
    dsimp [overRate, R_tar]; linarith
  have hover_ev : ∀ᶠ n : ℕ in atTop, overRate ((m n 1 : ℝ) / (n : ℝ)) < R_tar + ε / 4 := by
    have hcont : Continuous overRate := by fun_prop
    exact ((hcont.tendsto α₁).comp hlim1).eventually (gt_mem_nhds hover_lt)
  have hcell_ev : ∀ p : Fin N × Fin N, ∀ᶠ n : ℕ in atTop,
      cellRate ((m n 1 : ℝ) / (n : ℝ)) ((m n 2 : ℝ) / (n : ℝ)) p < R_tar + ε / 4 := fun p ↦ by
    have hlt_p : cellRate α₁ α₂ p < R_tar + ε / 4 := by
      have hcell_eq : cellRate α₁ α₂ p = c₃ / 2 + c₃ / 2 * r ^ 2 + δ / 2 -
          plRdtKernel2 mode α₁ α₂ c₃ r (gridGamma δ p.1) (gridGamma δ p.2) (νMap p) (γMap p) := by
        dsimp [cellRate, γ_sph]; rw [plRdtKernel2_def, sphSaddleObj_def]; ring
      rw [hcell_eq]; dsimp [R_tar, δ, νMap, γMap] at *; linarith [hdualLe p]
    have hcont : Continuous (fun q : ℝ × ℝ ↦ cellRate q.1 q.2 p) := by fun_prop
    exact ((hcont.tendsto (α₁, α₂)).comp (hlim1.prodMk_nhds hlim2)).eventually (gt_mem_nhds hlt_p)
  have hcard_ev : ∀ᶠ n : ℕ in atTop,
      Real.log ((1 + N * N : ℕ) : ℝ) / (c₃ * (n : ℝ)) ≤ ε / 4 := by
    have ht0 : Tendsto (fun n : ℕ ↦ Real.log ((1 + N * N : ℕ) : ℝ) / (c₃ * (n : ℝ)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.const_mul_atTop hc₃ tendsto_natCast_atTop_atTop)
    exact (ht0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).mono fun _ h ↦ h.le
  have hm1_pos : ∀ᶠ n : ℕ in atTop, 0 < m n 1 :=
    (hlim1.eventually (lt_mem_nhds hα₁)).mono fun n hn ↦ by
      by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hn
  have hm2_pos : ∀ᶠ n : ℕ in atTop, 0 < m n 2 :=
    (hlim2.eventually (lt_mem_nhds hα₂)).mono fun n hn ↦ by
      by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hn
  filter_upwards [Ici_mem_atTop 1, hm1_pos, hm2_pos, hover_ev,
    (Filter.eventually_all.mpr hcell_ev), hcard_ev] with n hn1 hm1 hm2 hover hcells hcard
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
  have : NeZero (m n 0) := ⟨by rw [hm₀ n]; exact Nat.pos_iff_ne_zero.mp hn1⟩
  have : NeZero (m n 1) := ⟨Nat.pos_iff_ne_zero.mp hm1⟩
  have : NeZero (m n 2) := ⟨Nat.pos_iff_ne_zero.mp hm2⟩
  have h1mp : 0 < 1 - c₃ / (2 * γ_sph) := by rw [sub_pos, div_lt_one (by positivity)]; linarith
  let μn := gaussianDual2Measure (m n 0) (m n 1) (m n 2)
  obtain ⟨hint_over, hval_over⟩ := integral_exp_liftedOverflowLowerBound_eq
    (m₀ := m n 0) (m₁ := m n 1) (m₂ := m n 2) (r := r) (M := M) hc₃ hγ_sph
  have hcell_pair := fun p : Fin N × Fin N ↦
    integral_exp_liftedCellLowerBound_eq mode (m₀ := m n 0) (m₁ := m n 1) (m₂ := m n 2)
      (δ := δ) hc₃ hr (gridGamma_pos hδ p.1) (gridGamma_pos hδ p.2) hγ_sph (hdualValid p)
  let cellFn (p : Fin N × Fin N) (G : GaussianDual2 (m n 0) (m n 1) (m n 2)) : ℝ :=
    Real.exp (-c₃ * √(m n 0 : ℝ) *
      liftedCellLowerBound mode r (gridGamma δ p.1) (gridGamma δ p.2) γ_sph (νMap p) (γMap p) δ G)
  let overFn (G : GaussianDual2 (m n 0) (m n 1) (m n 2)) : ℝ :=
    Real.exp (-c₃ * √(m n 0 : ℝ) * liftedOverflowLowerBound c₃ r γ_sph M G)
  let targetFn (G : GaussianDual2 (m n 0) (m n 1) (m n 2)) : ℝ :=
    Real.exp (-c₃ * √(m n 0 : ℝ) * fRdLifted2AtRBall mode R₁ R₂ G (r * √(m n 0 : ℝ)))
  let domFn (G : GaussianDual2 (m n 0) (m n 1) (m n 2)) : ℝ :=
    overFn G + ∑ p : Fin N × Fin N, cellFn p G
  have hdom_int : Integrable domFn μn :=
    hint_over.add (integrable_finsetSum _ fun p _ ↦ (hcell_pair p).1)
  have hp_le : ∀ G, targetFn G ≤ domFn G := fun G ↦
    exp_neg_fRdLifted2AtRBall_le_sum mode hc₃ hr hrR₁ hR₂ hγ_pos hδ νMap γMap
      (fun p ↦ ((isValidPlDual2_iff _ _ _ _ _ _).mp (hdualValid p)).1)
      (fun p ↦ ((isValidPlDual2_iff _ _ _ _ _ _).mp (hdualValid p)).2.1) G
  have htarget_cont : Continuous targetFn :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_fRdLifted2AtRBall mode
        (mul_nonneg hr.le (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_right hrR₁ (Real.sqrt_nonneg _)) hR₂))
  have htarget_int : Integrable targetFn μn :=
    Integrable.mono' hdom_int htarget_cont.aestronglyMeasurable
      (Eventually.of_forall fun G ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hp_le G)
  have htarget_pos : 0 < ∫ G, targetFn G ∂μn := by
    refine (integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) htarget_int).mpr ?_
    have hsupp : Function.support targetFn = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun _ ↦ (Real.exp_pos _).ne'
    rw [hsupp]; simp [μn]
  have hint_le : ∫ G, targetFn G ∂μn ≤
      (∫ G, overFn G ∂μn) + ∑ p : Fin N × Fin N, ∫ G, cellFn p G ∂μn :=
    (integral_mono htarget_int hdom_int hp_le).trans_eq (by
      dsimp only [domFn]
      rw [integral_add (f := overFn) hint_over
          (integrable_finsetSum _ fun p _ ↦ (hcell_pair p).1),
        integral_finsetSum _ fun p _ ↦ (hcell_pair p).1])
  let B_exp := Real.exp (c₃ * (n : ℝ) * (R_tar + ε / 4))
  have hp1 : 0 < (1 - c₃ / (2 * γ_sph)) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos h1mp _
  have hover_bound : ∫ G, overFn G ∂μn ≤ B_exp := by
    change ∫ G, _ ∂(gaussianDual2Measure _ _ _) ≤ _
    rw [hval_over, hm₀ n]
    have hp2 : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos two_pos _
    have hpos_lhs := mul_pos (mul_pos (Real.exp_pos (-c₃ * (n : ℝ) * (-γ_sph + (M - c₃ * r ^ 2))))
      (pow_pos hp1 n)) (pow_pos hp2 (m n 1))
    rw [← Real.exp_log hpos_lhs,
      Real.log_mul (mul_pos (Real.exp_pos _) (pow_pos hp1 n)).ne' (pow_pos hp2 _).ne',
      Real.log_mul (Real.exp_pos _).ne' (pow_pos hp1 n).ne',
      Real.log_exp, Real.log_pow, Real.log_pow, Real.log_rpow h1mp, Real.log_rpow two_pos]
    have hlog_eq : -c₃ * (n : ℝ) * (-γ_sph + (M - c₃ * r ^ 2)) +
        (n : ℝ) * (-(1 / 2 : ℝ) * Real.log (1 - c₃ / (2 * γ_sph))) +
        (m n 1 : ℝ) * ((1 / 2 : ℝ) * Real.log 2) =
        c₃ * (n : ℝ) * overRate ((m n 1 : ℝ) / (n : ℝ)) := by
      dsimp [overRate]; field_simp [hc₃.ne', hn_pos.ne']; ring
    rw [hlog_eq]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hover.le (by positivity))
  have hcell_bound : ∀ p : Fin N × Fin N, ∫ G, cellFn p G ∂μn ≤ B_exp := fun p ↦ by
    change ∫ G, _ ∂(gaussianDual2Measure _ _ _) ≤ _
    rw [(hcell_pair p).2, hm₀ n]
    obtain ⟨hν_p, hden_p, hb_p, hquad_p, hs2_p⟩ :=
      (isValidPlDual2_iff _ _ _ _ _ _).mp (hdualValid p)
    have hfq1_pos := fq1Lift_pos hc₃ (gridGamma_pos hδ p.1) hden_p hb_p hquad_p
    have hfq2_pos := fq2Lift_pos (c₃ := c₃) (r := r) (gbar2 := gridGamma δ p.2)
      (ν₁ := 4 * gridGamma δ p.2 * νMap p / r ^ 2)
      (by have := gridGamma_pos hδ p.2; positivity) hs2_p
    have hpos_lhs := mul_pos (mul_pos (mul_pos
      (Real.exp_pos (-c₃ * (n : ℝ) *
        (-γ_sph + (gridGamma δ p.1 - δ / 4 - γMap p * r ^ 2) +
          (gridGamma δ p.2 - δ / 4 - νMap p *
            (2 * (mode.threshold 1 : ℝ) - (m n 2 : ℝ) / (n : ℝ))))))
      (pow_pos hp1 n)) (pow_pos hfq1_pos (m n 1))) (pow_pos hfq2_pos (m n 2))
    rw [← Real.exp_log hpos_lhs,
      Real.log_mul (mul_pos (mul_pos (Real.exp_pos _) (pow_pos hp1 n)) (pow_pos hfq1_pos _)).ne'
        (pow_pos hfq2_pos _).ne',
      Real.log_mul (mul_pos (Real.exp_pos _) (pow_pos hp1 n)).ne' (pow_pos hfq1_pos _).ne',
      Real.log_mul (Real.exp_pos _).ne' (pow_pos hp1 n).ne',
      Real.log_exp, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_rpow h1mp]
    have hlog_eq : -c₃ * (n : ℝ) *
          (-γ_sph + (gridGamma δ p.1 - δ / 4 - γMap p * r ^ 2) +
            (gridGamma δ p.2 - δ / 4 - νMap p *
              (2 * (mode.threshold 1 : ℝ) - (m n 2 : ℝ) / (n : ℝ)))) +
        (n : ℝ) * (-(1 / 2 : ℝ) * Real.log (1 - c₃ / (2 * γ_sph))) +
        (m n 1 : ℝ) * Real.log (fq1Lift c₃ (gridGamma δ p.1) (γMap p)) +
        (m n 2 : ℝ) * Real.log
          (fq2Lift c₃ r (gridGamma δ p.2) (4 * gridGamma δ p.2 * νMap p / r ^ 2)) =
        c₃ * (n : ℝ) * cellRate ((m n 1 : ℝ) / (n : ℝ)) ((m n 2 : ℝ) / (n : ℝ)) p := by
      dsimp [cellRate]; field_simp [hc₃.ne', hn_pos.ne']; ring
    rw [hlog_eq]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hcells p).le (by positivity))
  have hsum_le : ∫ G, targetFn G ∂μn ≤ ((1 + N * N : ℕ) : ℝ) * B_exp := by
    have hsum_cells : ∑ p : Fin N × Fin N, ∫ G, cellFn p G ∂μn ≤ (N * N : ℕ) * B_exp :=
      (Finset.sum_le_sum fun p _ ↦ hcell_bound p).trans_eq (by simp [Nat.cast_mul])
    linarith [show ((1 + N * N : ℕ) : ℝ) * B_exp = B_exp + (N * N : ℕ) * B_exp by push_cast; ring]
  have hlog_le : (c₃ * (n : ℝ))⁻¹ * Real.log (∫ G, targetFn G ∂μn) ≤ R_tar + ε / 2 := by
    have hcard_pos : 0 < ((1 + N * N : ℕ) : ℝ) := by positivity
    have h1 := Real.log_le_log htarget_pos hsum_le
    rw [Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (mul_pos hc₃ hn_pos).le)
    linarith [show (c₃ * (n : ℝ))⁻¹ *
        (Real.log ((1 + N * N : ℕ) : ℝ) + c₃ * (n : ℝ) * (R_tar + ε / 4)) =
      Real.log ((1 + N * N : ℕ) : ℝ) / (c₃ * (n : ℝ)) + (R_tar + ε / 4) by
        field_simp [hc₃.ne', hn_pos.ne']]
  rw [liftedDualPot2_def]
  have htarget_eq : (∫ G, Real.exp (-c₃ * √(n : ℝ) * fRdLifted2AtRBall mode R₁ R₂ G (r * √(n : ℝ)))
      ∂(gaussianDual2Measure (m n 0) (m n 1) (m n 2))) = ∫ G, targetFn G ∂μn := by
    dsimp [targetFn, μn]; rw [hm₀ n]
  rw [htarget_eq]; dsimp [R_tar] at hlog_le; linarith

/-- Lower bound on `limUnder atTop (liftedDualPot2 mode R₁ R₂ c₃ r m)` when convergent. -/
theorem le_limUnder_liftedDualPot2 (mode : InjectivityMode) {α₁ α₂ R₁ R₂ c₃ r V : ℝ}
    {m : ℕ → Fin 3 → ℕ} (hprop : IsProportionalRegime m ![1, α₁, α₂])
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hc₃ : 0 < c₃) (hr : 0 < r) (hrR₁ : r ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hconv : ∃ L : ℝ, Tendsto (liftedDualPot2 mode R₁ R₂ c₃ r m) atTop (𝓝 L))
    (hV : ∀ gbar1 gbar2 : ℝ, 0 < gbar1 → 0 < gbar2 →
      ∃ ν γ : ℝ, IsValidPlDual2 c₃ r gbar1 gbar2 ν γ ∧
        V ≤ plRdtKernel2 mode α₁ α₂ c₃ r gbar1 gbar2 ν γ) :
    V ≤ limUnder atTop (liftedDualPot2 mode R₁ R₂ c₃ r m) := by
  obtain ⟨L, hL⟩ := hconv; rw [hL.limUnder_eq]
  by_contra hlt; push Not at hlt
  have hle := ge_of_tendsto hL (eventually_ge_sub_liftedDualPot2 mode hprop hα₁ hα₂ hc₃ hr hrR₁ hR₂
    hV (half_pos (sub_pos.mpr hlt)))
  linarith

/-- Unconditional asymptotic lower bound `plRdtObjective2BallAtC3 mode α₁ α₂ c₃ R₁ ≤
phiBar0TwoScaledBall mode R₁ R₂ m c₃` (`(eq:plhrd6)` → `(eq:plhrd16)`) whenever each inner
`(ν, γ)`-supremum is bounded above and `liftedDualPot2` converges along `n → ∞`. -/
theorem plRdtObjective2BallAtC3_le_phiBar0_2ScaledBall (mode : InjectivityMode)
    {α₁ α₂ R₁ R₂ c₃ : ℝ} {m : ℕ → Fin 3 → ℕ}
    (hprop : IsProportionalRegime m ![1, α₁, α₂])
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hc₃ : 0 < c₃) (hR₁ : 0 < R₁) (hR₂ : 0 ≤ R₂)
    (hbdd_sup : ∀ r gbar1 gbar2 : ℝ, 0 < r → r ≤ R₁ → 0 < gbar1 → 0 < gbar2 →
      BddAbove {w : ℝ | ∃ ν γ : ℝ, IsValidPlDual2 c₃ r gbar1 gbar2 ν γ ∧
        w = plRdtKernel2 mode α₁ α₂ c₃ r gbar1 gbar2 ν γ})
    (hconv : ∀ r : ℝ, 0 < r → r ≤ R₁ →
      ∃ L : ℝ, Tendsto (liftedDualPot2 mode R₁ R₂ c₃ r m) atTop (𝓝 L)) :
    plRdtObjective2BallAtC3 mode α₁ α₂ c₃ R₁ ≤ phiBar0TwoScaledBall mode R₁ R₂ m c₃ := by
  rw [phiBar0_2ScaledBall_def]; refine le_csInf ⟨_, R₁, hR₁, le_rfl, rfl⟩ ?_
  have hS_bdd : BddBelow {v : ℝ | ∃ r' g1 g2 : ℝ, 0 < r' ∧ r' ≤ R₁ ∧ 0 < g1 ∧ 0 < g2 ∧
      v = sSup {w : ℝ | ∃ ν γ : ℝ, IsValidPlDual2 c₃ r' g1 g2 ν γ ∧
        w = plRdtKernel2 mode α₁ α₂ c₃ r' g1 g2 ν γ}} := by
    refine ⟨c₃ / 2 - (c₃ / 2) * R₁ ^ 2 - (α₁ / (2 * c₃)) * Real.log 2 +
      sphSaddleObj c₃ (gammaSphHat c₃), ?_⟩
    rintro v ⟨r', g1, g2, hr', hr'R₁, hg1, hg2, rfl⟩
    have hval_c3 : IsValidPlDual2 c₃ r' g1 g2 0 c₃ := by
      rw [isValidPlDual2_iff]; have hd : 0 < 1 + 4 * c₃ * g1 := by positivity
      refine ⟨le_rfl, hd, ?_, by nlinarith [mul_pos hc₃ hg1, sq_nonneg c₃], by positivity⟩
      rw [← mul_div_assoc, div_lt_one hd]; linarith [mul_pos hc₃ hg1]
    refine le_trans ?_ (le_csSup (hbdd_sup r' g1 g2 hr' hr'R₁ hg1 hg2) ⟨0, c₃, hval_c3, rfl⟩)
    rw [plRdtKernel2_def]
    obtain ⟨_, hden1, hb1, hquad1, hs2_1⟩ := (isValidPlDual2_iff _ _ _ _ _ _).mp hval_c3
    have hfq2_one : fq2Lift c₃ r' g2 (4 * g2 * 0 / r' ^ 2) = 1 := by
      rw [mul_zero, zero_div]; exact fq2Lift_zero_eq_one hs2_1
    have hlog1 : Real.log (fq1Lift c₃ g1 c₃) ≤ (1 / 2) * Real.log 2 := by
      have := Real.log_le_log (fq1Lift_pos hc₃ hg1 hden1 hb1 hquad1)
        (fq1Lift_self_le_sqrt_two hc₃ hg1)
      rwa [Real.log_rpow two_pos] at this
    have hmul_log : (α₁ / c₃) * Real.log (fq1Lift c₃ g1 c₃) ≤ (α₁ / (2 * c₃)) * Real.log 2 := by
      have hm := mul_le_mul_of_nonneg_left hlog1 (div_nonneg hα₁.le hc₃.le)
      linarith [show (α₁ / c₃) * ((1 / 2) * Real.log 2) = (α₁ / (2 * c₃)) * Real.log 2 by ring]
    rw [hfq2_one, Real.log_one, mul_zero, zero_mul]
    nlinarith [show r' ^ 2 ≤ R₁ ^ 2 by nlinarith]
  rintro val ⟨r, hr, hrR₁, rfl⟩; by_contra hgt; push Not at hgt
  let δ₀ := (plRdtObjective2BallAtC3 mode α₁ α₂ c₃ R₁ -
    limUnder atTop (liftedDualPot2 mode R₁ R₂ c₃ r m)) / 2
  let V := plRdtObjective2BallAtC3 mode α₁ α₂ c₃ R₁ - δ₀
  have hV_le : V ≤ limUnder atTop (liftedDualPot2 mode R₁ R₂ c₃ r m) := by
    refine le_limUnder_liftedDualPot2 mode hprop hα₁ hα₂ hc₃ hr hrR₁ hR₂ (hconv r hr hrR₁) ?_
    intro gbar1 gbar2 hgbar1 hgbar2
    let W : Set ℝ := {w : ℝ | ∃ ν γ : ℝ, IsValidPlDual2 c₃ r gbar1 gbar2 ν γ ∧
      w = plRdtKernel2 mode α₁ α₂ c₃ r gbar1 gbar2 ν γ}
    have hW_ne : W.Nonempty := ⟨_, 0, c₃ / 2, isValidPlDual2_zero_half hc₃ hr hgbar1 hgbar2, rfl⟩
    have hinf_le : plRdtObjective2BallAtC3 mode α₁ α₂ c₃ R₁ ≤ sSup W := by
      rw [plRdtObjective2BallAtC3_def]
      exact csInf_le hS_bdd ⟨r, gbar1, gbar2, hr, hrR₁, hgbar1, hgbar2, rfl⟩
    obtain ⟨w, ⟨ν, γ, hvalid, rfl⟩, hw⟩ := exists_lt_of_lt_csSup hW_ne
      (show V < sSup W by dsimp [V, δ₀]; linarith)
    exact ⟨ν, γ, hvalid, hw.le⟩
  dsimp [V, δ₀] at hV_le; linarith

end

end Papers.arxiv_2412_19677
