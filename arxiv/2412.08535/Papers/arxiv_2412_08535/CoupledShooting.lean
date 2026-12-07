module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Carrillo, Tommaso Lorenzi, and
   Fiona R. Macfarlane, "Spatial segregation across travelling fronts in individual-based and
   continuum models for the growth of heterogeneous cell populations", arXiv:2412.08535v3 (source
   dated 2025-04-03), https://arxiv.org/abs/2412.08535v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08535.PhasePlane
public import Papers.arxiv_2412_08535.RightFront

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Coupled Front-Rear Shooting Equation and Unique Wave Speed

Existence and uniqueness under standard Lean axioms of the segregated travelling-wave speed `c`
solving the coupled front-rear interface matching problem `p(0⁻) = p(0⁺)` in Step 8 of the
travelling-wave analysis.

## Main declarations

- `criticalWaveSpeed`: upper wave-speed threshold `pbar ^ 2 / (2 * totalRightWeightedMass ...)`
  where the right-front origin pressure `interfacePressure ω μ M c ⟨0, _⟩` reaches `pbar`.
- `coupledShootingDefect`: composite defect
  `shootingDefect α₁ (μ ⟨0, _⟩) pbar G c (interfacePressure ω μ M c ⟨0, _⟩)` along the right-front
  origin-pressure curve.
- `strictMonoOn_coupledShootingDefect`, `continuousOn_coupledShootingDefect`,
  `coupledShootingDefect_criticalWaveSpeed_pos`, `exists_coupledShootingDefect_neg`:
  strict monotonicity, continuity, and opposite signs at small and critical wave speeds.
- `existsUnique_coupledShootingDefect_zero`, `travellingWaveSpeed`, `travellingWaveSpeed_spec`,
  `eq_travellingWaveSpeed_of_coupledShootingDefect_zero`: unique admissible wave speed
  `c* ∈ (0, criticalWaveSpeed ...)` and its canonical selector API.

## Source correspondence

Corresponds to `ArxivVersion.tex` (`arXiv:2412.08535v3`):
- Section 3 (`\label{sec:section4}`, Step 8 of `\label{th:theo1}`) and Appendix B.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Real Set Topology
open scoped intervalIntegral

namespace Papers.arxiv_2412_08535

/-! ### 1. Critical Wave Speed and Coupled Shooting Defect -/

/-- Critical wave speed `pbar ^ 2 / (2 * totalRightWeightedMass hI ω μ M)` at which the
right-front origin pressure `interfacePressure ω μ M c ⟨0, _⟩` reaches `pbar`. -/
noncomputable def criticalWaveSpeed {I : ℕ} (hI : 2 ≤ I) (ω μ M : Fin I → ℝ)
    (pbar : ℝ) : ℝ :=
  pbar ^ 2 / (2 * totalRightWeightedMass hI ω μ M)

/-- Defining equality for `criticalWaveSpeed`. -/
theorem criticalWaveSpeed_def {I : ℕ} (hI : 2 ≤ I) (ω μ M : Fin I → ℝ) (pbar : ℝ) :
    criticalWaveSpeed hI ω μ M pbar = pbar ^ 2 / (2 * totalRightWeightedMass hI ω μ M) := by rfl

/-- Coupled front-rear interface shooting defect
`shootingDefect α₁ (μ ⟨0, _⟩) pbar G c (interfacePressure ω μ M c ⟨0, _⟩)`. -/
noncomputable def coupledShootingDefect {I : ℕ} (hI : 2 ≤ I) (ω μ M : Fin I → ℝ)
    (α₁ pbar : ℝ) (G : ℝ → ℝ) (c : ℝ) : ℝ :=
  shootingDefect α₁ (μ ⟨0, by omega⟩) pbar G c (interfacePressure ω μ M c ⟨0, by omega⟩)

/-- Defining equality for `coupledShootingDefect`. -/
theorem coupledShootingDefect_def {I : ℕ} (hI : 2 ≤ I) (ω μ M : Fin I → ℝ)
    (α₁ pbar : ℝ) (G : ℝ → ℝ) (c : ℝ) :
    coupledShootingDefect hI ω μ M α₁ pbar G c =
      shootingDefect α₁ (μ ⟨0, by omega⟩) pbar G c
        (interfacePressure ω μ M c ⟨0, by omega⟩) := by rfl

section CoupledShootingProperties

variable {I : ℕ} {ω μ M : Fin I → ℝ} {α₁ pbar : ℝ} {G : ℝ → ℝ}

private lemma G_strictAntiOn_Ici (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0) : StrictAntiOn G (Ici 0) :=
  strictAntiOn_of_deriv_neg (convex_Ici 0) hG_diff.continuousOn fun p hp ↦ by
    have hp_pos : 0 < p := by simpa [interior_Ici] using hp
    rw [((hG_diff p hp_pos.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hp_pos)).deriv]
    exact hG_deriv p hp_pos.le

/-- Strict positivity of `criticalWaveSpeed` when `0 < pbar` and `ω, μ, M > 0` on `0 < j.val`. -/
theorem criticalWaveSpeed_pos (hI : 2 ≤ I) (hpbar : 0 < pbar)
    (hω : ∀ j : Fin I, 0 < j.val → 0 < ω j) (hμ : ∀ j : Fin I, 0 < j.val → 0 < μ j)
    (hM : ∀ j : Fin I, 0 < j.val → 0 < M j) :
    0 < criticalWaveSpeed hI ω μ M pbar := by
  rw [criticalWaveSpeed_def]
  have hW := totalRightWeightedMass_pos hI hω hμ hM
  positivity

/-- At `c = criticalWaveSpeed hI ω μ M pbar`, the right-front origin pressure equals `pbar`. -/
theorem interfacePressure_zero_criticalWaveSpeed (hI : 2 ≤ I) (hpbar : 0 ≤ pbar)
    (hω : ∀ j : Fin I, 0 < j.val → 0 < ω j) (hμ : ∀ j : Fin I, 0 < j.val → 0 < μ j)
    (hM : ∀ j : Fin I, 0 < j.val → 0 < M j) :
    interfacePressure ω μ M (criticalWaveSpeed hI ω μ M pbar) ⟨0, by omega⟩ = pbar := by
  have hW := totalRightWeightedMass_pos hI hω hμ hM
  rw [interfacePressure_zero hI, criticalWaveSpeed_def]
  have hcancel : 2 * (pbar ^ 2 / (2 * totalRightWeightedMass hI ω μ M)) *
      totalRightWeightedMass hI ω μ M = pbar ^ 2 := by field_simp [hW.ne']
  rw [hcancel, Real.sqrt_sq hpbar]

/-- For `c ∈ (0, criticalWaveSpeed]`, `interfacePressure ω μ M c ⟨0, _⟩` lies in `(0, pbar]`. -/
theorem interfacePressure_zero_mem_Ioc (hI : 2 ≤ I) (hpbar : 0 < pbar)
    (hω : ∀ j : Fin I, 0 < j.val → 0 < ω j) (hμ : ∀ j : Fin I, 0 < j.val → 0 < μ j)
    (hM : ∀ j : Fin I, 0 < j.val → 0 < M j)
    {c : ℝ} (hc : c ∈ Ioc 0 (criticalWaveSpeed hI ω μ M pbar)) :
    interfacePressure ω μ M c ⟨0, by omega⟩ ∈ Ioc 0 pbar := by
  refine ⟨interfacePressure_pos hc.1 hω hμ hM (show (⟨0, by omega⟩ : Fin I).val + 1 < I by
    dsimp; omega), ?_⟩
  rw [← interfacePressure_zero_criticalWaveSpeed hI hpbar.le hω hμ hM]
  exact (interfacePressure_zero_strictMonoOn hI hω hμ hM).monotoneOn
    hc.1.le (criticalWaveSpeed_pos hI hpbar hω hμ hM).le hc.2

/-- For `c ∈ (0, criticalWaveSpeed)`, `interfacePressure ω μ M c ⟨0, _⟩` lies strictly in
`(0, pbar)`. -/
theorem interfacePressure_zero_mem_Ioo (hI : 2 ≤ I) (hpbar : 0 < pbar)
    (hω : ∀ j : Fin I, 0 < j.val → 0 < ω j) (hμ : ∀ j : Fin I, 0 < j.val → 0 < μ j)
    (hM : ∀ j : Fin I, 0 < j.val → 0 < M j)
    {c : ℝ} (hc : c ∈ Ioo 0 (criticalWaveSpeed hI ω μ M pbar)) :
    interfacePressure ω μ M c ⟨0, by omega⟩ ∈ Ioo 0 pbar := by
  refine ⟨interfacePressure_pos hc.1 hω hμ hM (show (⟨0, by omega⟩ : Fin I).val + 1 < I by
    dsimp; omega), ?_⟩
  rw [← interfacePressure_zero_criticalWaveSpeed hI hpbar.le hω hμ hM]
  exact interfacePressure_zero_strictMonoOn hI hω hμ hM
    hc.1.le (criticalWaveSpeed_pos hI hpbar hω hμ hM).le hc.2

/-- Strict monotonicity of `coupledShootingDefect` on `(0, criticalWaveSpeed]`. -/
theorem strictMonoOn_coupledShootingDefect (hI : 2 ≤ I)
    (hα₁ : 0 < α₁) (hμ0 : 0 < μ ⟨0, by omega⟩) (hpbar : 0 < pbar)
    (hω : ∀ j : Fin I, 0 < j.val → 0 < ω j) (hμ : ∀ j : Fin I, 0 < j.val → 0 < μ j)
    (hM : ∀ j : Fin I, 0 < j.val → 0 < M j)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0)
    (hG_pbar : G pbar = 0) :
    StrictMonoOn (coupledShootingDefect hI ω μ M α₁ pbar G)
      (Ioc 0 (criticalWaveSpeed hI ω μ M pbar)) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  rw [coupledShootingDefect_def, coupledShootingDefect_def]
  have hp₁ := interfacePressure_zero_mem_Ioc hI hpbar hω hμ hM hc₁
  have hp₂ := interfacePressure_zero_mem_Ioc hI hpbar hω hμ hM hc₂
  have hp_lt : interfacePressure ω μ M c₁ ⟨0, by omega⟩ <
      interfacePressure ω μ M c₂ ⟨0, by omega⟩ :=
    interfacePressure_zero_strictMonoOn hI hω hμ hM hc₁.1.le hc₂.1.le hlt
  exact (shootingDefect_strictMono_c hα₁ hμ0 hpbar hc₁.1 hlt hp₁
    hG_diff hG_deriv hG_pbar).trans
    (shootingDefect_strictMono_p hα₁ hμ0 hpbar hc₂.1 hG_diff hG_deriv hG_pbar hp₁ hp₂ hp_lt)

/-- Continuity of `coupledShootingDefect` on `(0, criticalWaveSpeed]`. -/
theorem continuousOn_coupledShootingDefect (hI : 2 ≤ I)
    (hα₁ : 0 < α₁) (hμ0 : 0 < μ ⟨0, by omega⟩) (hpbar : 0 < pbar)
    (hω : ∀ j : Fin I, 0 < j.val → 0 < ω j) (hμ : ∀ j : Fin I, 0 < j.val → 0 < μ j)
    (hM : ∀ j : Fin I, 0 < j.val → 0 < M j)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0)
    (hG_pbar : G pbar = 0) :
    ContinuousOn (coupledShootingDefect hI ω μ M α₁ pbar G)
      (Ioc 0 (criticalWaveSpeed hI ω μ M pbar)) := by
  have hcont_p : Continuous (fun c : ℝ ↦ interfacePressure ω μ M c ⟨0, by omega⟩) := by
    have hfn : (fun c : ℝ ↦ interfacePressure ω μ M c ⟨0, by omega⟩) =
        fun c : ℝ ↦ √(2 * c * totalRightWeightedMass hI ω μ M) :=
      funext fun c ↦ interfacePressure_zero hI ω μ M c
    rw [hfn]; fun_prop
  have hmap : MapsTo (fun c : ℝ ↦ (c, interfacePressure ω μ M c ⟨0, by omega⟩))
      (Ioc 0 (criticalWaveSpeed hI ω μ M pbar)) (Ioi 0 ×ˢ Ioc 0 pbar) :=
    fun c hc ↦ ⟨hc.1, interfacePressure_zero_mem_Ioc hI hpbar hω hμ hM hc⟩
  exact ((continuousOn_shootingDefect hα₁ hμ0 hpbar hG_diff hG_deriv hG_pbar).comp
    (continuousOn_id.prodMk hcont_p.continuousOn) hmap).congr fun c _ ↦ by
      rw [coupledShootingDefect_def]; rfl

/-- Strictly positive value of `coupledShootingDefect` at `criticalWaveSpeed`. -/
theorem coupledShootingDefect_criticalWaveSpeed_pos (hI : 2 ≤ I)
    (hμ0 : 0 < μ ⟨0, by omega⟩) (hpbar : 0 < pbar)
    (hω : ∀ j : Fin I, 0 < j.val → 0 < ω j) (hμ : ∀ j : Fin I, 0 < j.val → 0 < μ j)
    (hM : ∀ j : Fin I, 0 < j.val → 0 < M j) :
    0 < coupledShootingDefect hI ω μ M α₁ pbar G (criticalWaveSpeed hI ω μ M pbar) := by
  have hcrit := criticalWaveSpeed_pos hI hpbar hω hμ hM
  rw [coupledShootingDefect_def, interfacePressure_zero_criticalWaveSpeed hI hpbar.le hω hμ hM,
    shootingDefect_def, rearFlux_pbar, sub_zero]
  positivity

/-- Strictly negative value of `coupledShootingDefect` at sufficiently small positive speeds. -/
theorem exists_coupledShootingDefect_neg (hI : 2 ≤ I)
    (hα₁ : 0 < α₁) (hμ0 : 0 < μ ⟨0, by omega⟩) (hpbar : 0 < pbar)
    (hω : ∀ j : Fin I, 0 < j.val → 0 < ω j) (hμ : ∀ j : Fin I, 0 < j.val → 0 < μ j)
    (hM : ∀ j : Fin I, 0 < j.val → 0 < M j)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0)
    (hG_pbar : G pbar = 0) :
    ∃ c ∈ Ioo 0 (criticalWaveSpeed hI ω μ M pbar),
      coupledShootingDefect hI ω μ M α₁ pbar G c < 0 := by
  set μ₀ : ℝ := μ ⟨0, by omega⟩
  set c_crit : ℝ := criticalWaveSpeed hI ω μ M pbar
  have hc_crit_pos : 0 < c_crit := criticalWaveSpeed_pos hI hpbar hω hμ hM
  obtain ⟨C₁, hC₁, hlin⟩ := rearFlux_le_linear hα₁ hμ0 hpbar hG_diff hG_deriv hG_pbar
  have hanti_G := G_strictAntiOn_Ici hG_diff hG_deriv
  let q₁ : ℝ := pbar / 2
  let q₂ : ℝ := 3 * pbar / 4
  have hq₁_pos : 0 < q₁ := by dsimp [q₁]; positivity
  have hq₁_lt_q₂ : q₁ < q₂ := by dsimp [q₁, q₂]; linarith
  have hq₂_lt_pbar : q₂ < pbar := by dsimp [q₂]; linarith
  have hq₂_pos : 0 < q₂ := by dsimp [q₂]; positivity
  have hm₀_pos : 0 < G q₂ := by
    rw [← hG_pbar]; exact hanti_G hq₂_pos.le hpbar.le hq₂_lt_pbar
  let E₀ : ℝ := (α₁ / μ₀) * ((q₂ - q₁) * (q₁ ^ 2 * G q₂))
  have hE₀_pos : 0 < E₀ := by
    have : 0 < q₂ - q₁ := sub_pos.mpr hq₁_lt_q₂
    dsimp [E₀]; positivity
  have hqG_cont : ContinuousOn (fun q : ℝ ↦ q ^ 2 * G q) (Ici 0) :=
    (continuousOn_id.pow 2).mul hG_diff.continuousOn
  have hE₀_le : ∀ p ∈ Ioc 0 q₁,
      E₀ ≤ (α₁ / μ₀) * ∫ q in p..pbar, q ^ 2 * G q := fun p hp ↦ by
    have hint_all : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        IntervalIntegrable (fun q ↦ q ^ 2 * G q) volume a b := fun a b ha hab ↦
      (hqG_cont.mono (by rw [uIcc_of_le hab]; exact fun _ hu ↦ ha.trans hu.1)).intervalIntegrable
    have hqG_nn : ∀ q ∈ Icc 0 pbar, 0 ≤ q ^ 2 * G q := fun q hq ↦ by
      rcases eq_or_lt_of_le hq.2 with rfl | hlt
      · simp [hG_pbar]
      · have hGq : 0 < G q := by rw [← hG_pbar]; exact hanti_G hq.1 hpbar.le hlt
        positivity
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all p q₁ hp.1.le hp.2) (hint_all q₁ pbar hq₁_pos.le (hq₁_lt_q₂.trans hq₂_lt_pbar).le)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all q₁ q₂ hq₁_pos.le hq₁_lt_q₂.le) (hint_all q₂ pbar hq₂_pos.le hq₂_lt_pbar.le)
    have hnn1 : 0 ≤ ∫ q in p..q₁, q ^ 2 * G q := intervalIntegral.integral_nonneg hp.2
      fun q hq ↦ hqG_nn q ⟨hp.1.le.trans hq.1, hq.2.trans (hq₁_lt_q₂.trans hq₂_lt_pbar).le⟩
    have hnn3 : 0 ≤ ∫ q in q₂..pbar, q ^ 2 * G q :=
      intervalIntegral.integral_nonneg hq₂_lt_pbar.le
        fun q hq ↦ hqG_nn q ⟨hq₂_pos.le.trans hq.1, hq.2⟩
    have hmid : (q₂ - q₁) * (q₁ ^ 2 * G q₂) ≤ ∫ q in q₁..q₂, q ^ 2 * G q := by
      have hconst : ∫ _ in q₁..q₂, (q₁ ^ 2 * G q₂) = (q₂ - q₁) * (q₁ ^ 2 * G q₂) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hq₁_lt_q₂.le
        intervalIntegrable_const (hint_all q₁ q₂ hq₁_pos.le hq₁_lt_q₂.le) fun q hq ↦ ?_
      have hGq : G q₂ ≤ G q := by
        rcases eq_or_lt_of_le hq.2 with rfl | hlt
        · exact le_rfl
        · exact (hanti_G (hq₁_pos.le.trans hq.1) hq₂_pos.le hlt).le
      have hsq : q₁ ^ 2 ≤ q ^ 2 := sq_le_sq' (by linarith [hq.1, hq₁_pos]) hq.1
      exact mul_le_mul hsq hGq hm₀_pos.le (sq_nonneg q)
    have hint_ge : (q₂ - q₁) * (q₁ ^ 2 * G q₂) ≤ ∫ q in p..pbar, q ^ 2 * G q := by linarith
    exact mul_le_mul_of_nonneg_left hint_ge (div_pos hα₁ hμ0).le
  let c₁ : ℝ := c_crit / 4
  let c₂ : ℝ := μ₀ * E₀ / (2 * (√C₁ * pbar ^ 2 + 1))
  let c₃ : ℝ := μ₀ * √E₀ / pbar
  let c : ℝ := min c₁ (min c₂ c₃)
  have hc_pos : 0 < c := lt_min (by dsimp [c₁]; positivity)
    (lt_min (by dsimp [c₂]; positivity) (by dsimp [c₃]; positivity))
  have hc_le_c₁ : c ≤ c₁ := min_le_left _ _
  have hc_le_c₂ : c ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hc_le_c₃ : c ≤ c₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hc_lt_crit : c < c_crit := hc_le_c₁.trans_lt (by dsimp [c₁]; linarith)
  set p : ℝ := interfacePressure ω μ M c ⟨0, by omega⟩
  have hp_pos : 0 < p := interfacePressure_pos hc_pos hω hμ hM
    (show (⟨0, by omega⟩ : Fin I).val + 1 < I by dsimp; omega)
  have hp_le_q₁ : p ≤ q₁ := by
    have hW := totalRightWeightedMass_pos hI hω hμ hM
    have hle_sq : 2 * c * totalRightWeightedMass hI ω μ M ≤ q₁ ^ 2 := by
      have h1 : 2 * c₁ * totalRightWeightedMass hI ω μ M = q₁ ^ 2 := by
        dsimp [c₁, c_crit, q₁]; rw [criticalWaveSpeed_def]; field_simp [hW.ne']; ring
      nlinarith [hW]
    rw [show p = √(2 * c * totalRightWeightedMass hI ω μ M) from
      interfacePressure_zero hI ω μ M c, ← Real.sqrt_sq hq₁_pos.le]
    exact Real.sqrt_le_sqrt hle_sq
  have hp_Ioc : p ∈ Ioc 0 pbar := ⟨hp_pos, hp_le_q₁.trans (by dsimp [q₁]; linarith)⟩
  have hen := rearFlux_energy hα₁ hμ0 hpbar hc_pos hG_diff hG_deriv hG_pbar hp_Ioc
  have hint_rf_le : ∫ q in p..pbar, rearFlux α₁ μ₀ pbar G c q ≤ √C₁ * pbar ^ 2 := by
    have hint_rf : IntervalIntegrable (rearFlux α₁ μ₀ pbar G c) volume p pbar :=
      ((continuousOn_rearFlux hα₁ hμ0 hpbar hc_pos hG_diff hG_deriv hG_pbar).mono
        (by rw [uIcc_of_le hp_Ioc.2]; exact fun _ hq ↦ ⟨hp_pos.trans_le hq.1, hq.2⟩)
        ).intervalIntegrable
    have h1 : ∫ q in p..pbar, rearFlux α₁ μ₀ pbar G c q ≤ ∫ _ in p..pbar, √C₁ * pbar :=
      intervalIntegral.integral_mono_on hp_Ioc.2 hint_rf intervalIntegrable_const fun q hq ↦
        (hlin c hc_pos q ⟨hp_pos.trans_le hq.1, hq.2⟩).trans
          (mul_le_mul_of_nonneg_left (by linarith [hp_pos, hq.1]) (sqrt_nonneg C₁))
    have hconst : ∫ _ in p..pbar, √C₁ * pbar = (pbar - p) * (√C₁ * pbar) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst] at h1
    have hprod_le : (pbar - p) * (√C₁ * pbar) ≤ √C₁ * pbar ^ 2 := by
      have : pbar - p ≤ pbar := by linarith
      calc (pbar - p) * (√C₁ * pbar)
          ≤ pbar * (√C₁ * pbar) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = √C₁ * pbar ^ 2 := by ring
    exact h1.trans hprod_le
  have hdiss_le : (c / μ₀) * ∫ q in p..pbar, rearFlux α₁ μ₀ pbar G c q ≤ E₀ / 2 := by
    have hB_pos : 0 < √C₁ * pbar ^ 2 + 1 := by positivity
    calc (c / μ₀) * ∫ q in p..pbar, rearFlux α₁ μ₀ pbar G c q
        ≤ (c₂ / μ₀) * (√C₁ * pbar ^ 2) := by
          refine mul_le_mul (div_le_div_of_nonneg_right hc_le_c₂ hμ0.le)
            hint_rf_le ?_ (by positivity)
          refine intervalIntegral.integral_nonneg hp_Ioc.2 fun q hq ↦ ?_
          rcases eq_or_lt_of_le hq.2 with rfl | hlt
          · simp
          · exact (rearFlux_pos hα₁ hμ0 hpbar hc_pos hG_diff hG_deriv hG_pbar
              ⟨hp_pos.trans_le hq.1, hlt⟩).le
      _ ≤ E₀ / 2 := by
          dsimp [c₂]
          have hcancel : (μ₀ * E₀ / (2 * (√C₁ * pbar ^ 2 + 1)) / μ₀) * (√C₁ * pbar ^ 2 + 1) =
              E₀ / 2 := by field_simp [hμ0.ne', hB_pos.ne']
          nlinarith [div_pos (mul_pos hμ0 hE₀_pos) (mul_pos (by norm_num : (0 : ℝ) < 2) hB_pos)]
  have hrf_sq : E₀ ≤ (rearFlux α₁ μ₀ pbar G c p) ^ 2 := by
    have hrhs := hE₀_le p ⟨hp_pos, hp_le_q₁⟩
    linarith
  have hrf_nn : 0 ≤ rearFlux α₁ μ₀ pbar G c p :=
    (rearFlux_pos hα₁ hμ0 hpbar hc_pos hG_diff hG_deriv hG_pbar
      ⟨hp_pos, hp_le_q₁.trans_lt (by dsimp [q₁]; linarith)⟩).le
  have hrf_ge : √E₀ ≤ rearFlux α₁ μ₀ pbar G c p := by
    rw [← Real.sqrt_sq hrf_nn]; exact Real.sqrt_le_sqrt hrf_sq
  have hcp_lt : (c / μ₀) * p < √E₀ := by
    calc (c / μ₀) * p
        ≤ (c₃ / μ₀) * q₁ := mul_le_mul (div_le_div_of_nonneg_right hc_le_c₃ hμ0.le)
          hp_le_q₁ hp_pos.le (by positivity)
      _ = √E₀ / 2 := by dsimp [c₃, q₁]; field_simp [hμ0.ne', hpbar.ne']
      _ < √E₀ := half_lt_self (Real.sqrt_pos.mpr hE₀_pos)
  refine ⟨c, ⟨hc_pos, hc_lt_crit⟩, ?_⟩
  rw [coupledShootingDefect_def, shootingDefect_def]
  linarith

/-- **Existence and uniqueness of the travelling-wave speed**: there exists a unique wave speed
`c ∈ (0, criticalWaveSpeed hI ω μ M pbar)` solving `coupledShootingDefect ... c = 0`. -/
theorem existsUnique_coupledShootingDefect_zero (hI : 2 ≤ I)
    (hα₁ : 0 < α₁) (hμ0 : 0 < μ ⟨0, by omega⟩) (hpbar : 0 < pbar)
    (hω : ∀ j : Fin I, 0 < j.val → 0 < ω j) (hμ : ∀ j : Fin I, 0 < j.val → 0 < μ j)
    (hM : ∀ j : Fin I, 0 < j.val → 0 < M j)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0)
    (hG_pbar : G pbar = 0) :
    ∃! c, c ∈ Ioo 0 (criticalWaveSpeed hI ω μ M pbar) ∧
      coupledShootingDefect hI ω μ M α₁ pbar G c = 0 := by
  set Φ := coupledShootingDefect hI ω μ M α₁ pbar G
  set c_crit := criticalWaveSpeed hI ω μ M pbar
  obtain ⟨c_lo, hc_lo, hΦ_neg⟩ := exists_coupledShootingDefect_neg hI hα₁ hμ0 hpbar
    hω hμ hM hG_diff hG_deriv hG_pbar
  have hΦ_pos := coupledShootingDefect_criticalWaveSpeed_pos hI (α₁ := α₁) (G := G)
    hμ0 hpbar hω hμ hM
  have hcont := continuousOn_coupledShootingDefect hI hα₁ hμ0 hpbar hω hμ hM
    hG_diff hG_deriv hG_pbar
  have hmono := strictMonoOn_coupledShootingDefect hI hα₁ hμ0 hpbar hω hμ hM
    hG_diff hG_deriv hG_pbar
  obtain ⟨c, hc_Icc, hc_zero⟩ := intermediate_value_Icc hc_lo.2.le
    (hcont.mono (fun x hx ↦ ⟨hc_lo.1.trans_le hx.1, hx.2⟩))
    ⟨hΦ_neg.le, hΦ_pos.le⟩
  have hc_lt : c < c_crit := lt_of_le_of_ne hc_Icc.2 fun heq ↦ by
    rw [heq] at hc_zero; linarith
  refine ⟨c, ⟨⟨hc_lo.1.trans_le hc_Icc.1, hc_lt⟩, hc_zero⟩, fun c' ⟨hc'_oo, hc'_zero⟩ ↦ ?_⟩
  exact hmono.injOn ⟨hc'_oo.1, hc'_oo.2.le⟩ ⟨hc_lo.1.trans_le hc_Icc.1, hc_lt.le⟩
    (hc'_zero.trans hc_zero.symm)

end CoupledShootingProperties

/-! ### 2. Canonical Wave-Speed Selector `travellingWaveSpeed` -/

/-- Canonical segregated travelling-wave speed `c*` selected as the unique root of
`coupledShootingDefect` in `(0, criticalWaveSpeed hI ω μ M pbar)` when it exists, and `0`
otherwise. -/
noncomputable def travellingWaveSpeed {I : ℕ} (hI : 2 ≤ I) (ω μ M : Fin I → ℝ)
    (α₁ pbar : ℝ) (G : ℝ → ℝ) : ℝ :=
  @dite _ (∃ c, c ∈ Ioo 0 (criticalWaveSpeed hI ω μ M pbar) ∧
      coupledShootingDefect hI ω μ M α₁ pbar G c = 0)
    (Classical.propDecidable _) (fun hex ↦ Classical.choose hex) (fun _ ↦ 0)

/-- Defining equality for `travellingWaveSpeed`. -/
theorem travellingWaveSpeed_def {I : ℕ} (hI : 2 ≤ I) (ω μ M : Fin I → ℝ)
    (α₁ pbar : ℝ) (G : ℝ → ℝ) :
    travellingWaveSpeed hI ω μ M α₁ pbar G =
      @dite _ (∃ c, c ∈ Ioo 0 (criticalWaveSpeed hI ω μ M pbar) ∧
          coupledShootingDefect hI ω μ M α₁ pbar G c = 0)
        (Classical.propDecidable _) (fun hex ↦ Classical.choose hex) (fun _ ↦ 0) := by rfl

section TravellingWaveSpeedAPI

variable {I : ℕ} {ω μ M : Fin I → ℝ} {α₁ pbar : ℝ} {G : ℝ → ℝ}

/-- Specification of `travellingWaveSpeed`: lies in `(0, criticalWaveSpeed ...)` and vanishes
`coupledShootingDefect`. -/
theorem travellingWaveSpeed_spec (hI : 2 ≤ I)
    (hα₁ : 0 < α₁) (hμ0 : 0 < μ ⟨0, by omega⟩) (hpbar : 0 < pbar)
    (hω : ∀ j : Fin I, 0 < j.val → 0 < ω j) (hμ : ∀ j : Fin I, 0 < j.val → 0 < μ j)
    (hM : ∀ j : Fin I, 0 < j.val → 0 < M j)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0)
    (hG_pbar : G pbar = 0) :
    let c := travellingWaveSpeed hI ω μ M α₁ pbar G
    c ∈ Ioo 0 (criticalWaveSpeed hI ω μ M pbar) ∧
      coupledShootingDefect hI ω μ M α₁ pbar G c = 0 := by
  obtain ⟨c, hc, _⟩ := existsUnique_coupledShootingDefect_zero hI hα₁ hμ0 hpbar
    hω hμ hM hG_diff hG_deriv hG_pbar
  have hex : ∃ c', c' ∈ Ioo 0 (criticalWaveSpeed hI ω μ M pbar) ∧
      coupledShootingDefect hI ω μ M α₁ pbar G c' = 0 := ⟨c, hc⟩
  dsimp only; rw [travellingWaveSpeed_def, dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Strict positivity of `travellingWaveSpeed`. -/
theorem travellingWaveSpeed_pos (hI : 2 ≤ I)
    (hα₁ : 0 < α₁) (hμ0 : 0 < μ ⟨0, by omega⟩) (hpbar : 0 < pbar)
    (hω : ∀ j : Fin I, 0 < j.val → 0 < ω j) (hμ : ∀ j : Fin I, 0 < j.val → 0 < μ j)
    (hM : ∀ j : Fin I, 0 < j.val → 0 < M j)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0)
    (hG_pbar : G pbar = 0) :
    0 < travellingWaveSpeed hI ω μ M α₁ pbar G :=
  (travellingWaveSpeed_spec hI hα₁ hμ0 hpbar hω hμ hM hG_diff hG_deriv hG_pbar).1.1

/-- At `c = travellingWaveSpeed`, the origin pressure `interfacePressure ω μ M c ⟨0, _⟩` lies
strictly in `(0, pbar)`. -/
theorem interfacePressure_zero_travellingWaveSpeed_mem_Ioo (hI : 2 ≤ I)
    (hα₁ : 0 < α₁) (hμ0 : 0 < μ ⟨0, by omega⟩) (hpbar : 0 < pbar)
    (hω : ∀ j : Fin I, 0 < j.val → 0 < ω j) (hμ : ∀ j : Fin I, 0 < j.val → 0 < μ j)
    (hM : ∀ j : Fin I, 0 < j.val → 0 < M j)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0)
    (hG_pbar : G pbar = 0) :
    interfacePressure ω μ M (travellingWaveSpeed hI ω μ M α₁ pbar G) ⟨0, by omega⟩ ∈
      Ioo 0 pbar :=
  interfacePressure_zero_mem_Ioo hI hpbar hω hμ hM
    (travellingWaveSpeed_spec hI hα₁ hμ0 hpbar hω hμ hM hG_diff hG_deriv hG_pbar).1

/-- Uniqueness of `travellingWaveSpeed`: any `c ∈ (0, criticalWaveSpeed)` solving
`coupledShootingDefect ... c = 0` equals `travellingWaveSpeed`. -/
theorem eq_travellingWaveSpeed_of_coupledShootingDefect_zero (hI : 2 ≤ I)
    (hα₁ : 0 < α₁) (hμ0 : 0 < μ ⟨0, by omega⟩) (hpbar : 0 < pbar)
    (hω : ∀ j : Fin I, 0 < j.val → 0 < ω j) (hμ : ∀ j : Fin I, 0 < j.val → 0 < μ j)
    (hM : ∀ j : Fin I, 0 < j.val → 0 < M j)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0)
    (hG_pbar : G pbar = 0)
    {c : ℝ} (hc : c ∈ Ioo 0 (criticalWaveSpeed hI ω μ M pbar))
    (hzero : coupledShootingDefect hI ω μ M α₁ pbar G c = 0) :
    c = travellingWaveSpeed hI ω μ M α₁ pbar G := by
  obtain ⟨c₀, hc₀, huniq⟩ := existsUnique_coupledShootingDefect_zero hI hα₁ hμ0 hpbar
    hω hμ hM hG_diff hG_deriv hG_pbar
  exact (huniq c ⟨hc, hzero⟩).trans
    (huniq _ (travellingWaveSpeed_spec hI hα₁ hμ0 hpbar hω hμ hM hG_diff hG_deriv hG_pbar)).symm

end TravellingWaveSpeedAPI

end Papers.arxiv_2412_08535
