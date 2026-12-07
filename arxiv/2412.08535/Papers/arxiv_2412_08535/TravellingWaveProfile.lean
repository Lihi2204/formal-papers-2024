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

public import Papers.arxiv_2412_08535.ContinuumLimit
public import Papers.arxiv_2412_08535.CoupledShooting
public import Papers.arxiv_2412_08535.RearUniqueness
public import Papers.arxiv_2412_08535.RightFrontUniqueness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Monotone.Union

/-!
# Global Segregated Travelling-Wave Profiles and Classical Interior ODEs

Construction under standard Lean axioms of the global segregated travelling-wave interfaces
`travellingWaveInterfaces`, cellular pressure `travellingWavePressure`, and phenotype densities
`travellingWaveDensity`, establishing global continuity, strict monotonicity, far-field limit,
segregated support structure, pointwise constitutive pressure relation, mass conservation, and
classical ODE satisfaction on each open support interval.

## Main declarations

- `travellingWaveInterfaces`, `travellingWavePressure`, `travellingWaveDensity`.
- `continuous_travellingWavePressure`, `strictAntiOn_travellingWavePressure`,
  `travellingWavePressure_pos_of_lt`, `travellingWavePressure_eq_zero_of_ge`,
  `travellingWavePressure_mem_Ico`, `tendsto_travellingWavePressure_atBot`,
  `travellingWavePressure_zero`.
- `isSegregatedDensity_travellingWaveDensity`, `travellingWavePressure_eq_cellularPressure`,
  `integral_travellingWaveDensity`, `isClassicalTWOnOpen_travellingWave`.

## Source correspondence

Corresponds to `ArxivVersion.tex` (`arXiv:2412.08535v3`):
- Section 3: `\label{eq:PDEmodelTW}`–`\label{eq:masscon}`, and Steps 1–7 of `\label{th:theo1}`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Real Set Topology
open scoped intervalIntegral BigOperators

namespace Papers.arxiv_2412_08535

/-! ### 1. Canonical Global Segregated Travelling-Wave Profiles -/

/-- Canonical segregated interface positions `z_0 = 0 < z_1 < ... < z_{I - 1}` evaluated at
`travellingWaveSpeed`. -/
noncomputable def travellingWaveInterfaces {I : ℕ} (hI : 2 ≤ I) (ω μ M : Fin I → ℝ)
    (α₁ pbar : ℝ) (G : ℝ → ℝ) : Fin I → ℝ :=
  interfacePos ω μ M (travellingWaveSpeed hI ω μ M α₁ pbar G)

/-- Defining equality for `travellingWaveInterfaces`. -/
theorem travellingWaveInterfaces_def {I : ℕ} (hI : 2 ≤ I) (ω μ M : Fin I → ℝ)
    (α₁ pbar : ℝ) (G : ℝ → ℝ) :
    travellingWaveInterfaces hI ω μ M α₁ pbar G =
      interfacePos ω μ M (travellingWaveSpeed hI ω μ M α₁ pbar G) := by rfl

/-- Canonical global travelling-wave pressure profile `p(ζ)` gluing `rearPressure` on `(-∞, 0]`
and `rightPressure` on `(0, ∞)` at `c = travellingWaveSpeed`. -/
noncomputable def travellingWavePressure {I : ℕ} (hI : 2 ≤ I) (ω μ M : Fin I → ℝ)
    (α₁ pbar : ℝ) (G : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  let c := travellingWaveSpeed hI ω μ M α₁ pbar G
  if ζ ≤ 0 then
    rearPressure α₁ (μ ⟨0, by omega⟩) pbar G c
      (interfacePressure ω μ M c ⟨0, by omega⟩) ζ
  else
    rightPressure hI ω μ M c ζ

/-- Defining equality for `travellingWavePressure`. -/
theorem travellingWavePressure_def {I : ℕ} (hI : 2 ≤ I) (ω μ M : Fin I → ℝ)
    (α₁ pbar : ℝ) (G : ℝ → ℝ) (ζ : ℝ) :
    travellingWavePressure hI ω μ M α₁ pbar G ζ =
      let c := travellingWaveSpeed hI ω μ M α₁ pbar G
      if ζ ≤ 0 then
        rearPressure α₁ (μ ⟨0, by omega⟩) pbar G c
          (interfacePressure ω μ M c ⟨0, by omega⟩) ζ
      else
        rightPressure hI ω μ M c ζ := by rfl

/-- Canonical segregated phenotype density profile `n_i(ζ)`, equal to `p(ζ) / ω_i` on
`segHalfOpenInterval z i` and `0` elsewhere (vanishing also at `z (I - 1)` where `p = 0`). -/
noncomputable def travellingWaveDensity {I : ℕ} (hI : 2 ≤ I) (ω μ M : Fin I → ℝ)
    (α₁ pbar : ℝ) (G : ℝ → ℝ) (i : Fin I) (ζ : ℝ) : ℝ :=
  Set.indicator (segHalfOpenInterval (travellingWaveInterfaces hI ω μ M α₁ pbar G) i)
    (fun y ↦ travellingWavePressure hI ω μ M α₁ pbar G y / ω i) ζ

/-- Defining equality for `travellingWaveDensity`. -/
theorem travellingWaveDensity_def {I : ℕ} (hI : 2 ≤ I) (ω μ M : Fin I → ℝ)
    (α₁ pbar : ℝ) (G : ℝ → ℝ) (i : Fin I) (ζ : ℝ) :
    travellingWaveDensity hI ω μ M α₁ pbar G i ζ =
      Set.indicator (segHalfOpenInterval (travellingWaveInterfaces hI ω μ M α₁ pbar G) i)
        (fun y ↦ travellingWavePressure hI ω μ M α₁ pbar G y / ω i) ζ := by rfl

/-! ### 2. Regularity, Monotonicity, Constitutive Law, and Mass Conservation -/

section GlobalProfileProperties

variable {I : ℕ} {ω μ M : Fin I → ℝ} {α₁ pbar : ℝ} {G : ℝ → ℝ}

/-- On `(-∞, 0]`, `travellingWavePressure` agrees with `rearPressure`. -/
theorem travellingWavePressure_of_nonpos (hI : 2 ≤ I) (ω μ M : Fin I → ℝ)
    (α₁ pbar : ℝ) (G : ℝ → ℝ) {ζ : ℝ} (hζ : ζ ≤ 0) :
    travellingWavePressure hI ω μ M α₁ pbar G ζ =
      rearPressure α₁ (μ ⟨0, by omega⟩) pbar G (travellingWaveSpeed hI ω μ M α₁ pbar G)
        (interfacePressure ω μ M (travellingWaveSpeed hI ω μ M α₁ pbar G) ⟨0, by omega⟩) ζ := by
  rw [travellingWavePressure_def]; dsimp only; rw [ite_eq_left hζ]

/-- On `[0, ∞)`, `travellingWavePressure` agrees with `rightPressure`. -/
theorem travellingWavePressure_of_nonneg (hI : 2 ≤ I) (ω μ M : Fin I → ℝ)
    (α₁ pbar : ℝ) (G : ℝ → ℝ) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    travellingWavePressure hI ω μ M α₁ pbar G ζ =
      rightPressure hI ω μ M (travellingWaveSpeed hI ω μ M α₁ pbar G) ζ := by
  rw [travellingWavePressure_def]; dsimp only
  rcases eq_or_lt_of_le hζ with rfl | hgt
  · rw [ite_eq_left le_rfl, rearPressure_zero, rightPressure_of_le_zero hI _ _ _ _ le_rfl]
  · rw [ite_eq_right (not_le.mpr hgt)]

@[simp, grind =]
theorem travellingWaveInterfaces_zero (hI : 2 ≤ I) (ω μ M : Fin I → ℝ)
    (α₁ pbar : ℝ) (G : ℝ → ℝ) :
    travellingWaveInterfaces hI ω μ M α₁ pbar G ⟨0, by omega⟩ = 0 := by
  rw [travellingWaveInterfaces_def, interfacePos_zero (by omega : 0 < I)]

/-- Strict monotonicity of `travellingWaveInterfaces`. -/
theorem travellingWaveInterfaces_strictMono (hI : 2 ≤ I)
    (hα₁ : 0 < α₁) (hpbar : 0 < pbar)
    (hω : ∀ i : Fin I, 0 < ω i) (hμ : ∀ i : Fin I, 0 < μ i)
    (hM : ∀ i : Fin I, 0 < i.val → 0 < M i)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0) (hG_pbar : G pbar = 0) :
    StrictMono (travellingWaveInterfaces hI ω μ M α₁ pbar G) := by
  rw [travellingWaveInterfaces_def]
  exact interfacePos_strictMono
    (travellingWaveSpeed_pos hI hα₁ (hμ ⟨0, by omega⟩) hpbar
      (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM hG_diff hG_deriv hG_pbar)
    (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM

/-- Strict positivity of `travellingWaveInterfaces` for every `0 < i.val`. -/
theorem travellingWaveInterfaces_pos (hI : 2 ≤ I)
    (hα₁ : 0 < α₁) (hpbar : 0 < pbar)
    (hω : ∀ i : Fin I, 0 < ω i) (hμ : ∀ i : Fin I, 0 < μ i)
    (hM : ∀ i : Fin I, 0 < i.val → 0 < M i)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0) (hG_pbar : G pbar = 0)
    {i : Fin I} (hi : 0 < i.val) :
    0 < travellingWaveInterfaces hI ω μ M α₁ pbar G i := by
  rw [← travellingWaveInterfaces_zero hI ω μ M α₁ pbar G]
  exact travellingWaveInterfaces_strictMono hI hα₁ hpbar hω hμ hM hG_diff hG_deriv hG_pbar
    (show (⟨0, by omega⟩ : Fin I) < i from hi)

/-- Global continuity of `travellingWavePressure` on `ℝ`. -/
theorem continuous_travellingWavePressure (hI : 2 ≤ I)
    (hα₁ : 0 < α₁) (hpbar : 0 < pbar)
    (hω : ∀ i : Fin I, 0 < ω i) (hμ : ∀ i : Fin I, 0 < μ i)
    (hM : ∀ i : Fin I, 0 < i.val → 0 < M i)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0) (hG_pbar : G pbar = 0) :
    Continuous (travellingWavePressure hI ω μ M α₁ pbar G) := by
  have hc := travellingWaveSpeed_pos hI hα₁ (hμ ⟨0, by omega⟩) hpbar
    (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM hG_diff hG_deriv hG_pbar
  have hp₀ := interfacePressure_zero_travellingWaveSpeed_mem_Ioo hI hα₁ (hμ ⟨0, by omega⟩) hpbar
    (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM hG_diff hG_deriv hG_pbar
  have hL : ContinuousOn (travellingWavePressure hI ω μ M α₁ pbar G) (Iic 0) :=
    (continuous_rearPressure hα₁ (hμ ⟨0, by omega⟩) hpbar hc
      hG_diff hG_deriv hG_pbar hp₀).continuousOn.congr
      fun _ hζ ↦ travellingWavePressure_of_nonpos hI ω μ M α₁ pbar G hζ
  have hR : ContinuousOn (travellingWavePressure hI ω μ M α₁ pbar G) (Ici 0) :=
    (continuousOn_rightPressure hI hc (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM).congr
      fun _ hζ ↦ travellingWavePressure_of_nonneg hI ω μ M α₁ pbar G hζ
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact (hL x hx.le).continuousAt (Iic_mem_nhds hx)
  · exact continuousAt_iff_continuous_left_right.mpr ⟨hL 0 le_rfl, hR 0 le_rfl⟩
  · exact (hR x hx.le).continuousAt (Ici_mem_nhds hx)

/-- Strict antitonicity of `travellingWavePressure` on `(-∞, z (I - 1)]`. -/
theorem strictAntiOn_travellingWavePressure (hI : 2 ≤ I)
    (hα₁ : 0 < α₁) (hpbar : 0 < pbar)
    (hω : ∀ i : Fin I, 0 < ω i) (hμ : ∀ i : Fin I, 0 < μ i)
    (hM : ∀ i : Fin I, 0 < i.val → 0 < M i)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0) (hG_pbar : G pbar = 0) :
    StrictAntiOn (travellingWavePressure hI ω μ M α₁ pbar G)
      (Iic (travellingWaveInterfaces hI ω μ M α₁ pbar G ⟨I - 1, by omega⟩)) := by
  have hc := travellingWaveSpeed_pos hI hα₁ (hμ ⟨0, by omega⟩) hpbar
    (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM hG_diff hG_deriv hG_pbar
  have hp₀ := interfacePressure_zero_travellingWaveSpeed_mem_Ioo hI hα₁ (hμ ⟨0, by omega⟩) hpbar
    (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM hG_diff hG_deriv hG_pbar
  have hz_pos : 0 < travellingWaveInterfaces hI ω μ M α₁ pbar G ⟨I - 1, by omega⟩ :=
    travellingWaveInterfaces_pos hI hα₁ hpbar hω hμ hM hG_diff hG_deriv hG_pbar (by simp; omega)
  have hL : StrictAntiOn (travellingWavePressure hI ω μ M α₁ pbar G) (Iic 0) :=
    (strictAntiOn_rearPressure hα₁ (hμ ⟨0, by omega⟩) hpbar hc hG_diff hG_deriv hG_pbar hp₀).congr
      fun _ hζ ↦ (travellingWavePressure_of_nonpos hI ω μ M α₁ pbar G hζ).symm
  have hR : StrictAntiOn (travellingWavePressure hI ω μ M α₁ pbar G)
      (Icc 0 (travellingWaveInterfaces hI ω μ M α₁ pbar G ⟨I - 1, by omega⟩)) := by
    rw [travellingWaveInterfaces_def]
    exact (strictAntiOn_rightPressure hI hc (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM).congr
      fun _ hζ ↦ (travellingWavePressure_of_nonneg hI ω μ M α₁ pbar G hζ.1).symm
  have hunion : Iic (0 : ℝ) ∪
      Icc 0 (travellingWaveInterfaces hI ω μ M α₁ pbar G ⟨I - 1, by omega⟩) =
      Iic (travellingWaveInterfaces hI ω μ M α₁ pbar G ⟨I - 1, by omega⟩) := by
    ext x; simp only [mem_union, mem_Iic, mem_Icc]; constructor
    · rintro (hx | hx)
      · linarith
      · exact hx.2
    · intro hx
      rcases le_or_gt x 0 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.le, hx⟩
  rw [← hunion]
  exact StrictAntiOn.union hL hR ⟨le_rfl, fun _ hx ↦ hx⟩ ⟨⟨le_rfl, hz_pos.le⟩, fun _ hx ↦ hx.1⟩

/-- `travellingWavePressure` vanishes identically on `[z (I - 1), ∞)`. -/
theorem travellingWavePressure_eq_zero_of_ge (hI : 2 ≤ I)
    (hα₁ : 0 < α₁) (hpbar : 0 < pbar)
    (hω : ∀ i : Fin I, 0 < ω i) (hμ : ∀ i : Fin I, 0 < μ i)
    (hM : ∀ i : Fin I, 0 < i.val → 0 < M i)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0) (hG_pbar : G pbar = 0)
    {ζ : ℝ} (hζ : travellingWaveInterfaces hI ω μ M α₁ pbar G ⟨I - 1, by omega⟩ ≤ ζ) :
    travellingWavePressure hI ω μ M α₁ pbar G ζ = 0 := by
  have hc := travellingWaveSpeed_pos hI hα₁ (hμ ⟨0, by omega⟩) hpbar
    (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM hG_diff hG_deriv hG_pbar
  have hz_pos : 0 < travellingWaveInterfaces hI ω μ M α₁ pbar G ⟨I - 1, by omega⟩ :=
    travellingWaveInterfaces_pos hI hα₁ hpbar hω hμ hM hG_diff hG_deriv hG_pbar (by simp; omega)
  rw [travellingWavePressure_of_nonneg hI ω μ M α₁ pbar G (hz_pos.le.trans hζ)]
  rw [travellingWaveInterfaces_def] at hζ
  exact rightPressure_eq_zero_of_ge hI hc (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM hζ

/-- `travellingWavePressure` is strictly positive on `(-∞, z (I - 1))`. -/
theorem travellingWavePressure_pos_of_lt (hI : 2 ≤ I)
    (hα₁ : 0 < α₁) (hpbar : 0 < pbar)
    (hω : ∀ i : Fin I, 0 < ω i) (hμ : ∀ i : Fin I, 0 < μ i)
    (hM : ∀ i : Fin I, 0 < i.val → 0 < M i)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0) (hG_pbar : G pbar = 0)
    {ζ : ℝ} (hζ : ζ < travellingWaveInterfaces hI ω μ M α₁ pbar G ⟨I - 1, by omega⟩) :
    0 < travellingWavePressure hI ω μ M α₁ pbar G ζ := by
  have hlt := strictAntiOn_travellingWavePressure hI hα₁ hpbar hω hμ hM hG_diff hG_deriv hG_pbar
    hζ.le le_rfl hζ
  rwa [travellingWavePressure_eq_zero_of_ge hI hα₁ hpbar hω hμ hM
    hG_diff hG_deriv hG_pbar le_rfl] at hlt

/-- Every value of `travellingWavePressure` on `ℝ` lies in `[0, pbar)`. -/
theorem travellingWavePressure_mem_Ico (hI : 2 ≤ I)
    (hα₁ : 0 < α₁) (hpbar : 0 < pbar)
    (hω : ∀ i : Fin I, 0 < ω i) (hμ : ∀ i : Fin I, 0 < μ i)
    (hM : ∀ i : Fin I, 0 < i.val → 0 < M i)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0) (hG_pbar : G pbar = 0) (ζ : ℝ) :
    travellingWavePressure hI ω μ M α₁ pbar G ζ ∈ Ico 0 pbar := by
  have hc := travellingWaveSpeed_pos hI hα₁ (hμ ⟨0, by omega⟩) hpbar
    (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM hG_diff hG_deriv hG_pbar
  have hp₀ := interfacePressure_zero_travellingWaveSpeed_mem_Ioo hI hα₁ (hμ ⟨0, by omega⟩) hpbar
    (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM hG_diff hG_deriv hG_pbar
  rcases le_or_gt ζ 0 with hle | hgt
  · rw [travellingWavePressure_of_nonpos hI ω μ M α₁ pbar G hle]
    have hm := rearPressure_mem_Ico hα₁ (hμ ⟨0, by omega⟩) hpbar hc
      hG_diff hG_deriv hG_pbar hp₀ hle
    exact ⟨hp₀.1.le.trans hm.1, hm.2⟩
  · rcases lt_or_ge ζ (travellingWaveInterfaces hI ω μ M α₁ pbar G ⟨I - 1, by omega⟩) with hlt | hge
    · refine ⟨(travellingWavePressure_pos_of_lt hI hα₁ hpbar hω hμ hM
        hG_diff hG_deriv hG_pbar hlt).le, ?_⟩
      have hanti := strictAntiOn_travellingWavePressure hI hα₁ hpbar hω hμ hM
        hG_diff hG_deriv hG_pbar (show (0 : ℝ) ≤ _ from (hgt.trans hlt).le) hlt.le hgt
      have hp0_eq : travellingWavePressure hI ω μ M α₁ pbar G 0 =
          interfacePressure ω μ M (travellingWaveSpeed hI ω μ M α₁ pbar G) ⟨0, by omega⟩ := by
        rw [travellingWavePressure_of_nonpos hI ω μ M α₁ pbar G le_rfl, rearPressure_zero]
      exact hanti.trans (hp0_eq ▸ hp₀.2)
    · rw [travellingWavePressure_eq_zero_of_ge hI hα₁ hpbar hω hμ hM hG_diff hG_deriv hG_pbar hge]
      exact ⟨le_rfl, hpbar⟩

/-- Far-field limit `travellingWavePressure ... ζ → pbar` as `ζ → -∞`. -/
theorem tendsto_travellingWavePressure_atBot (hI : 2 ≤ I)
    (hα₁ : 0 < α₁) (hpbar : 0 < pbar)
    (hω : ∀ i : Fin I, 0 < ω i) (hμ : ∀ i : Fin I, 0 < μ i)
    (hM : ∀ i : Fin I, 0 < i.val → 0 < M i)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0) (hG_pbar : G pbar = 0) :
    Tendsto (travellingWavePressure hI ω μ M α₁ pbar G) atBot (𝓝 pbar) := by
  have hc := travellingWaveSpeed_pos hI hα₁ (hμ ⟨0, by omega⟩) hpbar
    (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM hG_diff hG_deriv hG_pbar
  have hp₀ := interfacePressure_zero_travellingWaveSpeed_mem_Ioo hI hα₁ (hμ ⟨0, by omega⟩) hpbar
    (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM hG_diff hG_deriv hG_pbar
  exact (tendsto_rearPressure_atBot hα₁ (hμ ⟨0, by omega⟩) hpbar hc
    hG_diff hG_deriv hG_pbar hp₀).congr'
    (eventually_of_mem (eventually_le_atBot 0) fun _ hζ ↦
      (travellingWavePressure_of_nonpos hI ω μ M α₁ pbar G hζ).symm)

/-- Origin pressure range `p(0) ∈ (0, pbar)` and closed-form identity
`p(0) = √(2 c ∑_{j > 0} (ω_j / μ_j) M_j)`. -/
theorem travellingWavePressure_zero (hI : 2 ≤ I)
    (hα₁ : 0 < α₁) (hpbar : 0 < pbar)
    (hω : ∀ i : Fin I, 0 < ω i) (hμ : ∀ i : Fin I, 0 < μ i)
    (hM : ∀ i : Fin I, 0 < i.val → 0 < M i)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0) (hG_pbar : G pbar = 0) :
    travellingWavePressure hI ω μ M α₁ pbar G 0 ∈ Ioo 0 pbar ∧
      travellingWavePressure hI ω μ M α₁ pbar G 0 =
        √(2 * travellingWaveSpeed hI ω μ M α₁ pbar G *
          ∑ j ∈ Finset.univ.filter (fun j : Fin I ↦ 0 < j.val), (ω j / μ j) * M j) := by
  have hp₀ := interfacePressure_zero_travellingWaveSpeed_mem_Ioo hI hα₁ (hμ ⟨0, by omega⟩) hpbar
    (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM hG_diff hG_deriv hG_pbar
  rw [travellingWavePressure_of_nonpos hI ω μ M α₁ pbar G le_rfl, rearPressure_zero]
  refine ⟨hp₀, ?_⟩
  rw [interfacePressure_def, tailMassSum_def]
  rfl

/-- `travellingWaveDensity` satisfies `IsSegregatedDensity`. -/
theorem isSegregatedDensity_travellingWaveDensity (hI : 2 ≤ I)
    (hα₁ : 0 < α₁) (hpbar : 0 < pbar)
    (hω : ∀ i : Fin I, 0 < ω i) (hμ : ∀ i : Fin I, 0 < μ i)
    (hM : ∀ i : Fin I, 0 < i.val → 0 < M i)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0) (hG_pbar : G pbar = 0) :
    IsSegregatedDensity (travellingWaveInterfaces hI ω μ M α₁ pbar G)
      (travellingWaveDensity hI ω μ M α₁ pbar G) := by
  set z := travellingWaveInterfaces hI ω μ M α₁ pbar G
  set p := travellingWavePressure hI ω μ M α₁ pbar G
  set n := travellingWaveDensity hI ω μ M α₁ pbar G
  have hz_mono := travellingWaveInterfaces_strictMono hI hα₁ hpbar hω hμ hM
    hG_diff hG_deriv hG_pbar
  have hopen_sub_half : ∀ i : Fin I, segOpenInterval z i ⊆ segHalfOpenInterval z i := by
    intro i ζ hζ; rw [segOpenInterval_def] at hζ; rw [segHalfOpenInterval_def]
    split_ifs at hζ ⊢ <;> [exact Ioo_subset_Ioc_self hζ; exact Iio_subset_Iic_self hζ]
  have hhalf_sub_cl : ∀ i : Fin I, segHalfOpenInterval z i ⊆ closure (segOpenInterval z i) := by
    intro i ζ hζ; rw [segHalfOpenInterval_def] at hζ; rw [closure_segOpenInterval hz_mono]
    split_ifs at hζ ⊢ <;> [exact Ioc_subset_Icc_self hζ; exact hζ]
  have hn_on_open : ∀ i : Fin I, ∀ ζ ∈ segOpenInterval z i, n i ζ = p ζ / ω i := fun i ζ hζ ↦ by
    dsimp [n]; rw [travellingWaveDensity_def, Set.indicator_of_mem (hopen_sub_half i hζ)]
  refine ⟨fun i ζ hζ ↦ ?_, fun i ζ hζ ↦ ?_, fun i j hij ζ ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩
  · rw [hn_on_open i ζ hζ]
    have hζ_lt_zi : ζ < z i := by
      rw [segOpenInterval_def] at hζ; split_ifs at hζ <;> [exact hζ.2; exact hζ]
    have hzi_le : z i ≤ z ⟨I - 1, by omega⟩ :=
      hz_mono.monotone (by change i.val ≤ I - 1; omega)
    exact div_pos (travellingWavePressure_pos_of_lt hI hα₁ hpbar hω hμ hM
      hG_diff hG_deriv hG_pbar (hζ_lt_zi.trans_le hzi_le)) (hω i)
  · dsimp [n]
    rw [travellingWaveDensity_def, Set.indicator_of_notMem (fun hm ↦ hζ (hhalf_sub_cl i hm))]
  · by_cases hmem : ζ ∈ segHalfOpenInterval z i
    · right
      have hnot : ζ ∉ segHalfOpenInterval z j :=
        Set.disjoint_left.mp (pairwise_disjoint_segHalfOpenInterval hz_mono hij) hmem
      dsimp [n]; rw [travellingWaveDensity_def, Set.indicator_of_notMem hnot]
    · left; dsimp [n]; rw [travellingWaveDensity_def, Set.indicator_of_notMem hmem]
  · exact ((continuous_travellingWavePressure hI hα₁ hpbar hω hμ hM
      hG_diff hG_deriv hG_pbar).continuousOn.div continuousOn_const fun _ _ ↦ (hω i).ne').congr
      fun ζ hζ ↦ hn_on_open i ζ hζ
  · intro x hx y hy hxy
    rw [hn_on_open i x hx, hn_on_open i y hy]
    have hy_lt : y < z i := by
      rw [segOpenInterval_def] at hy; split_ifs at hy <;> [exact hy.2; exact hy]
    have hzi_le : z i ≤ z ⟨I - 1, by omega⟩ :=
      hz_mono.monotone (by change i.val ≤ I - 1; omega)
    have hp_lt := strictAntiOn_travellingWavePressure hI hα₁ hpbar hω hμ hM
      hG_diff hG_deriv hG_pbar ((hxy.trans hy_lt).le.trans hzi_le) (hy_lt.le.trans hzi_le) hxy
    exact div_lt_div_of_pos_right hp_lt (hω i)

/-- Pointwise constitutive relation `p(ζ) = cellularPressure ω (fun i ↦ n i ζ)` for all `ζ ∈ ℝ`. -/
theorem travellingWavePressure_eq_cellularPressure (hI : 2 ≤ I)
    (hα₁ : 0 < α₁) (hpbar : 0 < pbar)
    (hω : ∀ i : Fin I, 0 < ω i) (hμ : ∀ i : Fin I, 0 < μ i)
    (hM : ∀ i : Fin I, 0 < i.val → 0 < M i)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0) (hG_pbar : G pbar = 0) (ζ : ℝ) :
    travellingWavePressure hI ω μ M α₁ pbar G ζ =
      cellularPressure ω (fun i ↦ travellingWaveDensity hI ω μ M α₁ pbar G i ζ) := by
  set z := travellingWaveInterfaces hI ω μ M α₁ pbar G
  have hz_mono := travellingWaveInterfaces_strictMono hI hα₁ hpbar hω hμ hM
    hG_diff hG_deriv hG_pbar
  rw [cellularPressure_def]
  rcases le_or_gt ζ (z ⟨I - 1, by omega⟩) with hle | hgt
  · have hmem_u : ζ ∈ ⋃ i : Fin I, segHalfOpenInterval z i := by
      rw [iUnion_segHalfOpenInterval (by omega : 0 < I) hz_mono]; exact hle
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hmem_u
    rw [Finset.sum_eq_single i₀]
    · rw [travellingWaveDensity_def, Set.indicator_of_mem hi₀, mul_div_cancel₀ _ (hω i₀).ne']
    · intro j _ hji
      have hnot : ζ ∉ segHalfOpenInterval z j :=
        Set.disjoint_left.mp (pairwise_disjoint_segHalfOpenInterval hz_mono hji.symm) hi₀
      rw [travellingWaveDensity_def, Set.indicator_of_notMem hnot, mul_zero]
    · exact fun hni ↦ (hni (Finset.mem_univ i₀)).elim
  · rw [travellingWavePressure_eq_zero_of_ge hI hα₁ hpbar hω hμ hM
      hG_diff hG_deriv hG_pbar hgt.le]
    symm; refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hni := (isSegregatedDensity_travellingWaveDensity hI hα₁ hpbar hω hμ hM
      hG_diff hG_deriv hG_pbar).eq_zero_of_gt_last (by omega : 0 < I) hz_mono hgt i
    rw [hni, mul_zero]

/-- Mass conservation `∫ ζ in z (i - 1)..z i, n i ζ = M i` for every `0 < i.val`. -/
theorem integral_travellingWaveDensity (hI : 2 ≤ I)
    (hα₁ : 0 < α₁) (hpbar : 0 < pbar)
    (hω : ∀ i : Fin I, 0 < ω i) (hμ : ∀ i : Fin I, 0 < μ i)
    (hM : ∀ i : Fin I, 0 < i.val → 0 < M i)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0) (hG_pbar : G pbar = 0)
    {i : Fin I} (hi : 0 < i.val) :
    let z := travellingWaveInterfaces hI ω μ M α₁ pbar G
    ∫ ζ in z ⟨i.val - 1, by omega⟩..z i,
      travellingWaveDensity hI ω μ M α₁ pbar G i ζ = M i := by
  intro z
  have hc := travellingWaveSpeed_pos hI hα₁ (hμ ⟨0, by omega⟩) hpbar
    (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM hG_diff hG_deriv hG_pbar
  have hz_mono := travellingWaveInterfaces_strictMono hI hα₁ hpbar hω hμ hM
    hG_diff hG_deriv hG_pbar
  have hab : z ⟨i.val - 1, by omega⟩ < z i := hz_mono (by change i.val - 1 < i.val; omega)
  have hprev_nn : 0 ≤ z ⟨i.val - 1, by omega⟩ := by
    rw [← travellingWaveInterfaces_zero hI ω μ M α₁ pbar G]
    exact hz_mono.monotone (by change 0 ≤ i.val - 1; omega)
  have hcongr : ∫ ζ in z ⟨i.val - 1, by omega⟩..z i,
      travellingWaveDensity hI ω μ M α₁ pbar G i ζ =
      ∫ ζ in z ⟨i.val - 1, by omega⟩..z i,
        (1 / ω i) * rightPressure hI ω μ M (travellingWaveSpeed hI ω μ M α₁ pbar G) ζ := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun ζ hζ ↦ ?_)
    rw [Set.uIoc_of_le hab.le] at hζ
    have hmem : ζ ∈ segHalfOpenInterval z i := by rw [segHalfOpenInterval_pos z hi]; exact hζ
    rw [travellingWaveDensity_def, Set.indicator_of_mem hmem,
      travellingWavePressure_of_nonneg hI ω μ M α₁ pbar G (hprev_nn.trans hζ.1.le), div_eq_inv_mul,
      one_div]
  rw [hcongr, intervalIntegral.integral_const_mul]
  dsimp [z]; rw [travellingWaveInterfaces_def,
    integral_rightPressure_on_seg hI hc (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM hi,
    one_div, inv_mul_cancel_left₀ (hω i).ne']

/-- Classical satisfaction of the travelling-wave ODEs on each open interval `segOpenInterval z i`.
-/
theorem isClassicalTWOnOpen_travellingWave (hI : 2 ≤ I)
    (hα₁ : 0 < α₁) (hpbar : 0 < pbar)
    (hω : ∀ i : Fin I, 0 < ω i) (hμ : ∀ i : Fin I, 0 < μ i)
    (hM : ∀ i : Fin I, 0 < i.val → 0 < M i)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0) (hG_pbar : G pbar = 0) :
    IsClassicalTWOnOpen hI (travellingWaveSpeed hI ω μ M α₁ pbar G) μ (fun q ↦ α₁ * G q)
      (travellingWaveInterfaces hI ω μ M α₁ pbar G)
      (travellingWaveDensity hI ω μ M α₁ pbar G)
      (travellingWavePressure hI ω μ M α₁ pbar G) := by
  set c := travellingWaveSpeed hI ω μ M α₁ pbar G
  set z := travellingWaveInterfaces hI ω μ M α₁ pbar G
  set p := travellingWavePressure hI ω μ M α₁ pbar G
  set n := travellingWaveDensity hI ω μ M α₁ pbar G
  have hc := travellingWaveSpeed_pos hI hα₁ (hμ ⟨0, by omega⟩) hpbar
    (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM hG_diff hG_deriv hG_pbar
  have hp₀ := interfacePressure_zero_travellingWaveSpeed_mem_Ioo hI hα₁ (hμ ⟨0, by omega⟩) hpbar
    (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM hG_diff hG_deriv hG_pbar
  refine ⟨fun ζ hζ ↦ ?_, fun i hi ζ hζ ↦ ?_⟩
  · dsimp [z] at hζ; rw [travellingWaveInterfaces_zero] at hζ
    set pR := rearPressure α₁ (μ ⟨0, by omega⟩) pbar G c (interfacePressure ω μ M c ⟨0, by omega⟩)
    have hp_ev : p =ᶠ[𝓝 ζ] pR := Filter.eventually_of_mem (Iio_mem_nhds hζ) fun y hy ↦
      travellingWavePressure_of_nonpos hI ω μ M α₁ pbar G hy.le
    have hn_ev : n ⟨0, by omega⟩ =ᶠ[𝓝 ζ] fun y ↦ (1 / ω ⟨0, by omega⟩) * pR y :=
      Filter.eventually_of_mem (Iio_mem_nhds hζ) fun y hy ↦ by
        have hm : y ∈ segHalfOpenInterval z ⟨0, by omega⟩ := by
          rw [segHalfOpenInterval_zero (by omega : 0 < I)]; dsimp [z]
          rw [travellingWaveInterfaces_zero]; exact hy.le
        dsimp [n]; rw [travellingWaveDensity_def, Set.indicator_of_mem hm,
          travellingWavePressure_of_nonpos hI ω μ M α₁ pbar G hy.le, one_div, inv_mul_eq_div]
    obtain ⟨hdpR, hdfluxR, hodeR⟩ :=
      rearPressure_ode hα₁ (hμ ⟨0, by omega⟩) hpbar hc hG_diff hG_deriv hG_pbar hp₀ hζ
    have hdp : DifferentiableAt ℝ p ζ :=
      (hdpR.hasDerivAt.congr_of_eventuallyEq hp_ev).differentiableAt
    have hdn : DifferentiableAt ℝ (n ⟨0, by omega⟩) ζ :=
      ((hdpR.hasDerivAt.const_mul _).congr_of_eventuallyEq hn_ev).differentiableAt
    have hflux_ev : (fun y ↦ n ⟨0, by omega⟩ y * deriv p y) =ᶠ[𝓝 ζ]
        fun y ↦ (1 / ω ⟨0, by omega⟩) * (pR y * deriv pR y) := by
      filter_upwards [Iio_mem_nhds hζ, hn_ev] with y hy hny
      have hd_eq : deriv p y = deriv pR y :=
        Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Iio_mem_nhds hy) fun u hu ↦
          travellingWavePressure_of_nonpos hI ω μ M α₁ pbar G hu.le)
      rw [hny, hd_eq, mul_assoc]
    have hdflux : DifferentiableAt ℝ (fun y ↦ n ⟨0, by omega⟩ y * deriv p y) ζ :=
      ((hdfluxR.hasDerivAt.const_mul _).congr_of_eventuallyEq hflux_ev).differentiableAt
    refine ⟨hdn, hdp, hdflux, ?_⟩
    rw [hn_ev.deriv_eq, deriv_const_mul _ hdpR, hflux_ev.deriv_eq, deriv_const_mul _ hdfluxR,
      hn_ev.self_of_nhds, hp_ev.self_of_nhds]
    linear_combination (1 / ω ⟨0, by omega⟩) * hodeR
  · rw [segOpenInterval_pos z hi] at hζ
    have hprev_nn : 0 ≤ z ⟨i.val - 1, by omega⟩ := by
      dsimp [z]; rw [← travellingWaveInterfaces_zero hI ω μ M α₁ pbar G]
      exact (travellingWaveInterfaces_strictMono hI hα₁ hpbar hω hμ hM
        hG_diff hG_deriv hG_pbar).monotone (by change 0 ≤ i.val - 1; omega)
    set pF := rightPressure hI ω μ M c
    have hζF : ζ ∈ Ioo (interfacePos ω μ M c ⟨i.val - 1, by omega⟩) (interfacePos ω μ M c i) := by
      simpa [z, travellingWaveInterfaces_def] using hζ
    have hp_ev : p =ᶠ[𝓝 ζ] pF := Filter.eventually_of_mem (Ioo_mem_nhds hζ.1 hζ.2) fun y hy ↦
      travellingWavePressure_of_nonneg hI ω μ M α₁ pbar G (hprev_nn.trans hy.1.le)
    have hn_ev : n i =ᶠ[𝓝 ζ] fun y ↦ (1 / ω i) * pF y :=
      Filter.eventually_of_mem (Ioo_mem_nhds hζ.1 hζ.2) fun y hy ↦ by
        have hm : y ∈ segHalfOpenInterval z i := by
          rw [segHalfOpenInterval_pos z hi]; exact Ioo_subset_Ioc_self hy
        dsimp [n]; rw [travellingWaveDensity_def, Set.indicator_of_mem hm,
          travellingWavePressure_of_nonneg hI ω μ M α₁ pbar G (hprev_nn.trans hy.1.le),
          one_div, inv_mul_eq_div]
    have hdpF := hasDerivAt_rightPressure_on_Ioo hI hc (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM hi hζF
    have hdp : HasDerivAt p (-c / μ i) ζ := hdpF.congr_of_eventuallyEq hp_ev
    have hdn : HasDerivAt (n i) ((1 / ω i) * (-c / μ i)) ζ :=
      (hdpF.const_mul (1 / ω i)).congr_of_eventuallyEq hn_ev
    have hflux_ev : (fun y ↦ n i y * deriv p y) =ᶠ[𝓝 ζ]
        fun y ↦ (1 / ω i) * (-c / μ i) * pF y := by
      filter_upwards [Ioo_mem_nhds hζ.1 hζ.2, hn_ev] with y hy hny
      have hyF : y ∈ Ioo (interfacePos ω μ M c ⟨i.val - 1, by omega⟩)
          (interfacePos ω μ M c i) := by simpa [z, travellingWaveInterfaces_def] using hy
      have hd_eq : deriv p y = -c / μ i :=
        ((hasDerivAt_rightPressure_on_Ioo hI hc (fun j _ ↦ hω j) (fun j _ ↦ hμ j) hM hi
          hyF).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun u hu ↦
            travellingWavePressure_of_nonneg hI ω μ M α₁ pbar G (hprev_nn.trans hu.1.le))).deriv
      rw [hny, hd_eq]; ring
    have hdflux : HasDerivAt (fun y ↦ n i y * deriv p y)
        ((1 / ω i) * (-c / μ i) * (-c / μ i)) ζ :=
      (hdpF.const_mul ((1 / ω i) * (-c / μ i))).congr_of_eventuallyEq hflux_ev
    refine ⟨hdn.differentiableAt, hdp.differentiableAt, hdflux.differentiableAt, ?_⟩
    rw [hdn.deriv, hdflux.deriv]
    have hμi : μ i ≠ 0 := (hμ i).ne'; field_simp [hμi]; ring

end GlobalProfileProperties

end Papers.arxiv_2412_08535
