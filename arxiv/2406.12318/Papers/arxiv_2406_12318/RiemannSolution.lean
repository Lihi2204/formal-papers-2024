module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka, M. Zafar, "Intrinsic phenomena of
   delta shock waves in a more realistic Chaplygin Aw-Rascle model", arXiv:2406.12318,
   https://arxiv.org/abs/2406.12318, DOI: https://doi.org/10.1080/00036811.2025.2537681.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12318.ElementaryWaves
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase-Plane Decomposition and Global Self-Similar Riemann Solutions ($S+J$ and $R+J$)

This module formalizes the phase-plane region decomposition (Figure 1, Section 2), existence and
uniqueness of the intermediate state $(\varrho_*, \upsilon_*)$, the explicit self-similar Riemann
solutions $S + J$ (Region I, Figure 2(A), `\eqref{p21}`) and $R + J$ (Region II, Figure 2(B),
`\eqref{p31}`–`\eqref{p32}`), and verification of the self-similar weak conservation law
`\eqref{p22}` in Priyanka and M. Zafar (`arXiv:2406.12318`).

## Main declarations

* `Papers.arxiv_2406_12318.InRegionI`, `Papers.arxiv_2406_12318.InRegionII`,
  `Papers.arxiv_2406_12318.inRegionI_or_inRegionII`,
  `Papers.arxiv_2406_12318.not_inRegionI_and_inRegionII`: phase-plane regions $I$ and $II$
  partitioning admissible right states $(\varrho_r, \upsilon_r)$ relative to
  $(\varrho_l, \upsilon_l)$.
* `Papers.arxiv_2406_12318.strictAntiOn_rarefactionVel`,
  `Papers.arxiv_2406_12318.tendsto_rarefactionVel_inv_a_atBot`,
  `Papers.arxiv_2406_12318.tendsto_rarefactionVel_zero_atTop`: monotonicity and boundary limits
  of the 1-wave curve $\varrho \mapsto \upsilon_l + p(\varrho_l) - p(\varrho)$ on $(0, 1/a)$.
* `Papers.arxiv_2406_12318.existsUnique_intermediateDensity_regionI`,
  `Papers.arxiv_2406_12318.existsUnique_intermediateDensity_regionII`,
  `Papers.arxiv_2406_12318.intermediateDensity`,
  `Papers.arxiv_2406_12318.intermediateDensity_regionI_spec`,
  `Papers.arxiv_2406_12318.intermediateDensity_regionII_spec`,
  `Papers.arxiv_2406_12318.intermediateDensity_eq_of_curve`: existence, uniqueness, and density
  bounds of the intermediate state $(\varrho_*, \upsilon_r)$.
* `Papers.arxiv_2406_12318.sjDensity`, `Papers.arxiv_2406_12318.sjVelocity`,
  `Papers.arxiv_2406_12318.isShockWave_intermediate_regionI`,
  `Papers.arxiv_2406_12318.isContactDiscontinuity_intermediate_regionI`,
  `Papers.arxiv_2406_12318.sj_wave_speed_lt`,
  `Papers.arxiv_2406_12318.sj_satisfies_selfSimilar_weak_mass`: explicit $S + J$ Riemann
  solution `\eqref{p21}` in Region I and proof that it satisfies the weak mass conservation law
  `\eqref{p22}` against every compactly supported $C^1$ test function.
* `Papers.arxiv_2406_12318.rarefactionFanDensity`, `Papers.arxiv_2406_12318.rjDensity`,
  `Papers.arxiv_2406_12318.rjVelocity`,
  `Papers.arxiv_2406_12318.isRarefactionWave_intermediate_regionII`,
  `Papers.arxiv_2406_12318.isContactDiscontinuity_intermediate_regionII`,
  `Papers.arxiv_2406_12318.rj_wave_speed_lt`: explicit $R + J$ Riemann solution in Region II.

## Source correspondence

* `Aw_Rascle_Delta_Shock.tex` (`arXiv:2406.12318`):
  * Section 2 (lines 377–385, Figures 1–2): `InRegionI`, `InRegionII`,
    `strictAntiOn_rarefactionVel`, `tendsto_rarefactionVel_inv_a_atBot`,
    `tendsto_rarefactionVel_zero_atTop`.
  * `\eqref{p13}`–`\eqref{p15}`, `\eqref{p21}`–`\eqref{p22}`: `intermediateDensity`, `sjDensity`,
    `sjVelocity`, `sj_wave_speed_lt`, `sj_satisfies_selfSimilar_weak_mass`.
  * `\eqref{p31}`–`\eqref{p33}`: `rarefactionFanDensity`, `rjDensity`, `rjVelocity`,
    `rj_wave_speed_lt`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_12318

open Filter MeasureTheory Set Topology

/-! ### 1. Phase-Plane Regions $I$ and $II$ and Global 1-Wave Curve -/

section PhasePlane

/-- Phase-plane region $I = \{(\varrho, \upsilon) \mid 0 \le \upsilon < \upsilon_l,\;
0 < \varrho < 1/a\}$ from Section 2 (Figure 1), where the Riemann solution consists of a
1-shock $S$ followed by a contact discontinuity $J$. -/
def InRegionI (P : ModelParams) (ρₗ vₗ ρᵣ vᵣ : ℝ) : Prop :=
  0 < ρₗ ∧ P.a * ρₗ < 1 ∧ 0 < ρᵣ ∧ P.a * ρᵣ < 1 ∧ 0 ≤ vᵣ ∧ vᵣ < vₗ

theorem inRegionI_def (P : ModelParams) (ρₗ vₗ ρᵣ vᵣ : ℝ) :
    InRegionI P ρₗ vₗ ρᵣ vᵣ =
      (0 < ρₗ ∧ P.a * ρₗ < 1 ∧ 0 < ρᵣ ∧ P.a * ρᵣ < 1 ∧ 0 ≤ vᵣ ∧ vᵣ < vₗ) := rfl

/-- Phase-plane region $II = \{(\varrho, \upsilon) \mid \upsilon \ge \upsilon_l,\;
0 < \varrho < 1/a\}$ from Section 2 (Figure 1), where the Riemann solution consists of a
1-rarefaction wave $R$ followed by a contact discontinuity $J$. -/
def InRegionII (P : ModelParams) (ρₗ vₗ ρᵣ vᵣ : ℝ) : Prop :=
  0 < ρₗ ∧ P.a * ρₗ < 1 ∧ 0 < ρᵣ ∧ P.a * ρᵣ < 1 ∧ vₗ ≤ vᵣ

theorem inRegionII_def (P : ModelParams) (ρₗ vₗ ρᵣ vᵣ : ℝ) :
    InRegionII P ρₗ vₗ ρᵣ vᵣ =
      (0 < ρₗ ∧ P.a * ρₗ < 1 ∧ 0 < ρᵣ ∧ P.a * ρᵣ < 1 ∧ vₗ ≤ vᵣ) := rfl

/-- Every pair of admissible states lies in either Region $I$ or Region $II$. -/
theorem inRegionI_or_inRegionII {P : ModelParams} {ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hl : IsAdmissibleState P ρₗ vₗ) (hr : IsAdmissibleState P ρᵣ vᵣ) :
    InRegionI P ρₗ vₗ ρᵣ vᵣ ∨ InRegionII P ρₗ vₗ ρᵣ vᵣ := by
  rcases lt_or_ge vᵣ vₗ with hlt | hge
  · exact Or.inl ⟨hl.1, hl.2.1, hr.1, hr.2.1, hr.2.2, hlt⟩
  · exact Or.inr ⟨hl.1, hl.2.1, hr.1, hr.2.1, hge⟩

/-- Regions $I$ and $II$ are disjoint. -/
theorem not_inRegionI_and_inRegionII {P : ModelParams} {ρₗ vₗ ρᵣ vᵣ : ℝ} :
    ¬(InRegionI P ρₗ vₗ ρᵣ vᵣ ∧ InRegionII P ρₗ vₗ ρᵣ vᵣ) := by
  rintro ⟨⟨_, _, _, _, _, hlt⟩, ⟨_, _, _, _, hge⟩⟩
  linarith

/-- The 1-wave curve $\varrho \mapsto \upsilon_l + p(\varrho_l) - p(\varrho)$ is continuous on
$(0, 1/a)$. -/
theorem continuousOn_rarefactionVel (P : ModelParams) (ρₗ vₗ : ℝ) :
    ContinuousOn (rarefactionVel P ρₗ vₗ) (Ioo 0 (1 / P.a)) :=
  continuousOn_const.sub (continuousOn_chaplyginPressure P)

/-- The 1-wave curve $\varrho \mapsto \upsilon_l + p(\varrho_l) - p(\varrho)$ is strictly
decreasing on $(0, 1/a)$ (`\upsilon_\varrho = -p' < 0`). -/
theorem strictAntiOn_rarefactionVel (P : ModelParams) (ρₗ vₗ : ℝ) :
    StrictAntiOn (rarefactionVel P ρₗ vₗ) (Ioo 0 (1 / P.a)) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  simp only [rarefactionVel_def]
  linarith [strictMonoOn_chaplyginPressure P hρ₁ hρ₂ hlt]

/-- Shock-branch boundary limit $\lim_{\varrho \to (1/a)^-} \upsilon_W(\varrho) = -\infty$. -/
theorem tendsto_rarefactionVel_inv_a_atBot (P : ModelParams) (ρₗ vₗ : ℝ) :
    Tendsto (rarefactionVel P ρₗ vₗ) (𝓝[<] (1 / P.a)) atBot :=
  tendsto_atBot.2 fun b ↦
    (tendsto_atTop.1 (tendsto_chaplyginPressure_inv_a_atTop P)
      (vₗ + chaplyginPressure P ρₗ - b)).mono fun _ hρ ↦ by
      simp only [rarefactionVel_def]
      linarith

/-- Rarefaction-branch boundary limit $\lim_{\varrho \to 0^+} \upsilon_W(\varrho) = +\infty$. -/
theorem tendsto_rarefactionVel_zero_atTop (P : ModelParams) (ρₗ vₗ : ℝ) :
    Tendsto (rarefactionVel P ρₗ vₗ) (𝓝[>] 0) atTop :=
  tendsto_atTop.2 fun b ↦
    (tendsto_atBot.1 (tendsto_chaplyginPressure_zero_atBot P)
      (vₗ + chaplyginPressure P ρₗ - b)).mono fun _ hρ ↦ by
      simp only [rarefactionVel_def]
      linarith

end PhasePlane

/-! ### 2. Existence and Uniqueness of the Intermediate State $(\varrho_*, \upsilon_r)$ -/

section IntermediateState

/-- Existence and uniqueness of the intermediate density $\varrho_* \in (\varrho_l, 1/a)$ in
Region $I$ solving $\upsilon_r + p(\varrho_*) = \upsilon_l + p(\varrho_l)$ (`\eqref{p15}`). -/
theorem existsUnique_intermediateDensity_regionI {P : ModelParams} {ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hI : InRegionI P ρₗ vₗ ρᵣ vᵣ) :
    ∃! ρs : ℝ, ρₗ < ρs ∧ ρs < 1 / P.a ∧ rarefactionVel P ρₗ vₗ ρs = vᵣ := by
  obtain ⟨hρₗ_pos, hρₗ_lt, _, _, _, hv_lt⟩ := hI
  have hρₗ_inv : ρₗ < 1 / P.a := (P.lt_inv_a_iff).mpr hρₗ_lt
  have hbot := tendsto_atBot.1 (tendsto_rarefactionVel_inv_a_atBot P ρₗ vₗ) (vᵣ - 1)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hbot)
  set b : ℝ := max ((ρₗ + 1 / P.a) / 2) (1 / P.a - δ / 2)
  have hb_gt : ρₗ < b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hb_lt_inv : b < 1 / P.a := max_lt (by linarith) (by linarith)
  have hb_dist : dist b (1 / P.a) < δ := by
    rw [Real.dist_eq, abs_lt]
    have hb_ge : 1 / P.a - δ / 2 ≤ b := le_max_right _ _
    exact ⟨by linarith, by linarith⟩
  have hb_val : rarefactionVel P ρₗ vₗ b ≤ vᵣ - 1 := hδ hb_dist hb_lt_inv
  have hsub : Icc ρₗ b ⊆ Ioo 0 (1 / P.a) := fun x hx ↦
    ⟨hρₗ_pos.trans_le hx.1, hx.2.trans_lt hb_lt_inv⟩
  have hcont : ContinuousOn (rarefactionVel P ρₗ vₗ) (Icc ρₗ b) :=
    (continuousOn_rarefactionVel P ρₗ vₗ).mono hsub
  have hv_mem : vᵣ ∈ Icc (rarefactionVel P ρₗ vₗ b) (rarefactionVel P ρₗ vₗ ρₗ) := by
    rw [rarefactionVel_self]
    exact ⟨by linarith, hv_lt.le⟩
  obtain ⟨ρs, hρs_mem, hρs_eq⟩ := intermediate_value_Icc' hb_gt.le hcont hv_mem
  have hρs_ne_ρₗ : ρs ≠ ρₗ := by
    rintro rfl
    rw [rarefactionVel_self] at hρs_eq
    linarith
  refine ⟨ρs, ⟨lt_of_le_of_ne hρs_mem.1 hρs_ne_ρₗ.symm, hρs_mem.2.trans_lt hb_lt_inv, hρs_eq⟩, ?_⟩
  rintro ρ' ⟨hρ'_gt, hρ'_lt, hρ'_eq⟩
  exact (strictAntiOn_rarefactionVel P ρₗ vₗ).injOn
    ⟨hρₗ_pos.trans hρ'_gt, hρ'_lt⟩ ⟨hρₗ_pos.trans_le hρs_mem.1, hρs_mem.2.trans_lt hb_lt_inv⟩
    (hρ'_eq.trans hρs_eq.symm)

/-- Existence and uniqueness of the intermediate density $\varrho_* \in (0, \varrho_l]$ in
Region $II$ solving $\upsilon_r + p(\varrho_*) = \upsilon_l + p(\varrho_l)$ (`\eqref{p33}`). -/
theorem existsUnique_intermediateDensity_regionII {P : ModelParams} {ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hII : InRegionII P ρₗ vₗ ρᵣ vᵣ) :
    ∃! ρs : ℝ, 0 < ρs ∧ ρs ≤ ρₗ ∧ rarefactionVel P ρₗ vₗ ρs = vᵣ := by
  obtain ⟨hρₗ_pos, hρₗ_lt, _, _, hv_ge⟩ := hII
  have hρₗ_inv : ρₗ < 1 / P.a := (P.lt_inv_a_iff).mpr hρₗ_lt
  have htop := tendsto_atTop.1 (tendsto_rarefactionVel_zero_atTop P ρₗ vₗ) (vᵣ + 1)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 htop)
  set c : ℝ := min (ρₗ / 2) (δ / 2)
  have hc_pos : 0 < c := lt_min (by linarith) (by linarith)
  have hc_lt : c < ρₗ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hc_dist : dist c 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hc_val : vᵣ + 1 ≤ rarefactionVel P ρₗ vₗ c := hδ hc_dist hc_pos
  have hsub : Icc c ρₗ ⊆ Ioo 0 (1 / P.a) := fun x hx ↦
    ⟨hc_pos.trans_le hx.1, hx.2.trans_lt hρₗ_inv⟩
  have hcont : ContinuousOn (rarefactionVel P ρₗ vₗ) (Icc c ρₗ) :=
    (continuousOn_rarefactionVel P ρₗ vₗ).mono hsub
  have hv_mem : vᵣ ∈ Icc (rarefactionVel P ρₗ vₗ ρₗ) (rarefactionVel P ρₗ vₗ c) := by
    rw [rarefactionVel_self]
    exact ⟨hv_ge, by linarith⟩
  obtain ⟨ρs, hρs_mem, hρs_eq⟩ := intermediate_value_Icc' hc_lt.le hcont hv_mem
  refine ⟨ρs, ⟨hc_pos.trans_le hρs_mem.1, hρs_mem.2, hρs_eq⟩, ?_⟩
  rintro ρ' ⟨hρ'_pos, hρ'_le, hρ'_eq⟩
  exact (strictAntiOn_rarefactionVel P ρₗ vₗ).injOn
    ⟨hρ'_pos, hρ'_le.trans_lt hρₗ_inv⟩ ⟨hc_pos.trans_le hρs_mem.1, hρs_mem.2.trans_lt hρₗ_inv⟩
    (hρ'_eq.trans hρs_eq.symm)

/-- Intermediate density $\varrho_*$ connecting $(\varrho_l, \upsilon_l)$ to velocity $\upsilon_r$
along the 1-wave curve (`\eqref{p15}`, `\eqref{p33}`). -/
def intermediateDensity (P : ModelParams) (ρₗ vₗ vᵣ : ℝ) : ℝ :=
  Function.invFunOn (rarefactionVel P ρₗ vₗ) (Ioo 0 (1 / P.a)) vᵣ

theorem intermediateDensity_def (P : ModelParams) (ρₗ vₗ vᵣ : ℝ) :
    intermediateDensity P ρₗ vₗ vᵣ =
      Function.invFunOn (rarefactionVel P ρₗ vₗ) (Ioo 0 (1 / P.a)) vᵣ := rfl

/-- In Region $I$, `intermediateDensity` lies strictly in $(\varrho_l, 1/a)$ and satisfies the
wave-curve equation $\upsilon_r + p(\varrho_*) = \upsilon_l + p(\varrho_l)$. -/
theorem intermediateDensity_regionI_spec {P : ModelParams} {ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hI : InRegionI P ρₗ vₗ ρᵣ vᵣ) :
    ρₗ < intermediateDensity P ρₗ vₗ vᵣ ∧
      P.a * intermediateDensity P ρₗ vₗ vᵣ < 1 ∧
      vᵣ + chaplyginPressure P (intermediateDensity P ρₗ vₗ vᵣ) =
        vₗ + chaplyginPressure P ρₗ := by
  obtain ⟨ρs, ⟨hρs_gt, hρs_lt, hρs_eq⟩, _⟩ := existsUnique_intermediateDensity_regionI hI
  have hρₗ_pos : 0 < ρₗ := hI.1
  have hmem : ρs ∈ Ioo 0 (1 / P.a) := ⟨hρₗ_pos.trans hρs_gt, hρs_lt⟩
  have hinv_mem := Function.invFunOn_mem (f := rarefactionVel P ρₗ vₗ) (s := Ioo 0 (1 / P.a))
    ⟨ρs, hmem, hρs_eq⟩
  have hinv_eq := Function.invFunOn_eq (f := rarefactionVel P ρₗ vₗ) (s := Ioo 0 (1 / P.a))
    ⟨ρs, hmem, hρs_eq⟩
  have heq : intermediateDensity P ρₗ vₗ vᵣ = ρs :=
    (strictAntiOn_rarefactionVel P ρₗ vₗ).injOn hinv_mem hmem (hinv_eq.trans hρs_eq.symm)
  rw [heq]
  refine ⟨hρs_gt, (P.lt_inv_a_iff).mp hρs_lt, ?_⟩
  rw [← hρs_eq, rarefactionVel_def]
  ring

/-- In Region $II$, `intermediateDensity` lies in $(0, \varrho_l]$ and satisfies the wave-curve
equation $\upsilon_r + p(\varrho_*) = \upsilon_l + p(\varrho_l)$. -/
theorem intermediateDensity_regionII_spec {P : ModelParams} {ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hII : InRegionII P ρₗ vₗ ρᵣ vᵣ) :
    0 < intermediateDensity P ρₗ vₗ vᵣ ∧
      intermediateDensity P ρₗ vₗ vᵣ ≤ ρₗ ∧
      vᵣ + chaplyginPressure P (intermediateDensity P ρₗ vₗ vᵣ) =
        vₗ + chaplyginPressure P ρₗ := by
  obtain ⟨ρs, ⟨hρs_pos, hρs_le, hρs_eq⟩, _⟩ := existsUnique_intermediateDensity_regionII hII
  have hρₗ_inv : ρₗ < 1 / P.a := (P.lt_inv_a_iff).mpr hII.2.1
  have hmem : ρs ∈ Ioo 0 (1 / P.a) := ⟨hρs_pos, hρs_le.trans_lt hρₗ_inv⟩
  have hinv_mem := Function.invFunOn_mem (f := rarefactionVel P ρₗ vₗ) (s := Ioo 0 (1 / P.a))
    ⟨ρs, hmem, hρs_eq⟩
  have hinv_eq := Function.invFunOn_eq (f := rarefactionVel P ρₗ vₗ) (s := Ioo 0 (1 / P.a))
    ⟨ρs, hmem, hρs_eq⟩
  have heq : intermediateDensity P ρₗ vₗ vᵣ = ρs :=
    (strictAntiOn_rarefactionVel P ρₗ vₗ).injOn hinv_mem hmem (hinv_eq.trans hρs_eq.symm)
  rw [heq]
  refine ⟨hρs_pos, hρs_le, ?_⟩
  rw [← hρs_eq, rarefactionVel_def]
  ring

/-- Uniqueness characterization of `intermediateDensity` on $(0, 1/a)$. -/
theorem intermediateDensity_eq_of_curve {P : ModelParams} {ρₗ vₗ vᵣ ρs : ℝ}
    (hρs_pos : 0 < ρs) (hρs_lt : P.a * ρs < 1)
    (hcurve : vᵣ + chaplyginPressure P ρs = vₗ + chaplyginPressure P ρₗ) :
    intermediateDensity P ρₗ vₗ vᵣ = ρs := by
  have hmem : ρs ∈ Ioo 0 (1 / P.a) := ⟨hρs_pos, (P.lt_inv_a_iff).mpr hρs_lt⟩
  have hval : rarefactionVel P ρₗ vₗ ρs = vᵣ := by
    rw [rarefactionVel_def]
    linarith
  have hinv_mem := Function.invFunOn_mem (f := rarefactionVel P ρₗ vₗ) (s := Ioo 0 (1 / P.a))
    ⟨ρs, hmem, hval⟩
  have hinv_eq := Function.invFunOn_eq (f := rarefactionVel P ρₗ vₗ) (s := Ioo 0 (1 / P.a))
    ⟨ρs, hmem, hval⟩
  exact (strictAntiOn_rarefactionVel P ρₗ vₗ).injOn hinv_mem hmem (hinv_eq.trans hval.symm)

end IntermediateState

/-! ### 3. Self-Similar $S + J$ Riemann Solution in Region $I$ (`\eqref{p21}`–`\eqref{p22}`) -/

section ShockContactSolution

/-- Self-similar density profile $\varrho(\zeta)$ of the $S + J$ Riemann solution `\eqref{p21}`
(Figure 2(A)). -/
def sjDensity (P : ModelParams) (ρₗ vₗ ρᵣ vᵣ ζ : ℝ) : ℝ :=
  let ρs := intermediateDensity P ρₗ vₗ vᵣ
  let σ₁ := shockSpeedOne P ρₗ vₗ ρs
  if ζ < σ₁ then ρₗ else if ζ < vᵣ then ρs else ρᵣ

theorem sjDensity_def (P : ModelParams) (ρₗ vₗ ρᵣ vᵣ ζ : ℝ) :
    sjDensity P ρₗ vₗ ρᵣ vᵣ ζ =
      if ζ < shockSpeedOne P ρₗ vₗ (intermediateDensity P ρₗ vₗ vᵣ) then ρₗ
      else if ζ < vᵣ then intermediateDensity P ρₗ vₗ vᵣ else ρᵣ := rfl

/-- Self-similar velocity profile $\upsilon(\zeta)$ of the $S + J$ Riemann solution `\eqref{p21}`
(Figure 2(A)). -/
def sjVelocity (P : ModelParams) (ρₗ vₗ vᵣ ζ : ℝ) : ℝ :=
  let ρs := intermediateDensity P ρₗ vₗ vᵣ
  let σ₁ := shockSpeedOne P ρₗ vₗ ρs
  if ζ < σ₁ then vₗ else vᵣ

theorem sjVelocity_def (P : ModelParams) (ρₗ vₗ vᵣ ζ : ℝ) :
    sjVelocity P ρₗ vₗ vᵣ ζ =
      if ζ < shockSpeedOne P ρₗ vₗ (intermediateDensity P ρₗ vₗ vᵣ) then vₗ else vᵣ := rfl

/-- In Region $I$, the left state $(\varrho_l, \upsilon_l)$ and intermediate state
$(\varrho_*, \upsilon_r)$ are connected by a Lax-admissible 1-shock $S$. -/
theorem isShockWave_intermediate_regionI {P : ModelParams} {ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hI : InRegionI P ρₗ vₗ ρᵣ vᵣ) :
    IsShockWave P ρₗ vₗ (intermediateDensity P ρₗ vₗ vᵣ) vᵣ
      (shockSpeedOne P ρₗ vₗ (intermediateDensity P ρₗ vₗ vᵣ)) := by
  obtain ⟨hρs_gt, hρs_lt, hcurve⟩ := intermediateDensity_regionI_spec hI
  exact ⟨hI.1, hρs_gt, hρs_lt, hcurve, rfl⟩

/-- In Region $I$, the intermediate state $(\varrho_*, \upsilon_r)$ and right state
$(\varrho_r, \upsilon_r)$ are connected by a contact discontinuity $J$ at speed
$\sigma_2 = \upsilon_r$. -/
theorem isContactDiscontinuity_intermediate_regionI {P : ModelParams} {ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hI : InRegionI P ρₗ vₗ ρᵣ vᵣ) :
    IsContactDiscontinuity P (intermediateDensity P ρₗ vₗ vᵣ) vᵣ ρᵣ vᵣ vᵣ := by
  obtain ⟨hρs_gt, hρs_lt, _⟩ := intermediateDensity_regionI_spec hI
  exact ⟨hI.1.trans hρs_gt, hρs_lt, hI.2.2.1, hI.2.2.2.1, rfl, rfl⟩

/-- Strict wave-speed ordering $\sigma_1 < \sigma_2 = \upsilon_r$ for the $S + J$ Riemann
solution in Region $I$. -/
theorem sj_wave_speed_lt {P : ModelParams} {ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hI : InRegionI P ρₗ vₗ ρᵣ vᵣ) :
    shockSpeedOne P ρₗ vₗ (intermediateDensity P ρₗ vₗ vᵣ) < vᵣ :=
  (isShockWave_laxEntropy (isShockWave_intermediate_regionI hI)).2.2

/-- Asymptotic self-similar boundary states `\eqref{p7}` of the $S + J$ solution in Region $I$. -/
theorem sj_boundary_values {P : ModelParams} {ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hI : InRegionI P ρₗ vₗ ρᵣ vᵣ) :
    (∀ ζ < shockSpeedOne P ρₗ vₗ (intermediateDensity P ρₗ vₗ vᵣ),
      sjDensity P ρₗ vₗ ρᵣ vᵣ ζ = ρₗ ∧ sjVelocity P ρₗ vₗ vᵣ ζ = vₗ) ∧
    (∀ ζ > vᵣ,
      sjDensity P ρₗ vₗ ρᵣ vᵣ ζ = ρᵣ ∧ sjVelocity P ρₗ vₗ vᵣ ζ = vᵣ) := by
  have hlt := sj_wave_speed_lt hI
  refine ⟨fun ζ hζ ↦ ⟨by simp [sjDensity_def, hζ], by simp [sjVelocity_def, hζ]⟩, fun ζ hζ ↦ ?_⟩
  have h1 : ¬(ζ < shockSpeedOne P ρₗ vₗ (intermediateDensity P ρₗ vₗ vᵣ)) :=
    not_lt.mpr (by linarith)
  have h2 : ¬(ζ < vᵣ) := not_lt.mpr hζ.le
  exact ⟨by simp [sjDensity_def, h1, h2], by simp [sjVelocity_def, h1]⟩

private lemma hasDerivAt_congr_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hfg : f = g) (heq : f' = g') : HasDerivAt g g' x :=
  hfg ▸ heq ▸ hf

private lemma intervalIntegral_const_advection_piece {ρ₀ v₀ a b : ℝ}
    {φ φ' : ℝ → ℝ} (hφ : ∀ ζ, HasDerivAt φ (φ' ζ) ζ) (hφ'_cont : Continuous φ') :
    ∫ ζ in a..b, (-(ρ₀ * (v₀ - ζ) * φ' ζ) + ρ₀ * φ ζ) =
      ρ₀ * (-(v₀ - b) * φ b + (v₀ - a) * φ a) := by
  have hderiv : ∀ ζ ∈ uIcc a b,
      HasDerivAt (fun x : ℝ ↦ ρ₀ * (-(v₀ - x) * φ x))
        (-(ρ₀ * (v₀ - ζ) * φ' ζ) + ρ₀ * φ ζ) ζ := by
    intro ζ _
    have h1 : HasDerivAt (fun x : ℝ ↦ -(v₀ - x)) 1 ζ :=
      hasDerivAt_congr_eq ((hasDerivAt_const ζ v₀).sub (hasDerivAt_id ζ)).neg rfl (by ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ -(v₀ - x) * φ x)
        (1 * φ ζ + -(v₀ - ζ) * φ' ζ) ζ :=
      h1.mul (hφ ζ)
    exact hasDerivAt_congr_eq (h2.const_mul ρ₀) rfl (by ring)
  have hint : IntervalIntegrable (fun ζ ↦ -(ρ₀ * (v₀ - ζ) * φ' ζ) + ρ₀ * φ ζ) volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    have hφ_cont : Continuous φ := continuous_iff_continuousAt.2 fun ζ ↦ (hφ ζ).continuousAt
    exact ((continuous_const.mul (continuous_const.sub continuous_id)).mul hφ'_cont).neg.add
      (continuous_const.mul hφ_cont)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- **Weak conservation law verification (`\eqref{p22}`)**: for any $C^1$ test function $\phi$
supported in $(-R, R)$ enclosing $[\sigma_1, \upsilon_r]$, the $S + J$ Riemann solution in
Region $I$ satisfies
$-\int_{-R}^R \varrho(\zeta)(\upsilon(\zeta) - \zeta)\,\phi'(\zeta)\,d\zeta +
\int_{-R}^R \varrho(\zeta)\,\phi(\zeta)\,d\zeta = 0$. -/
theorem sj_satisfies_selfSimilar_weak_mass {P : ModelParams} {ρₗ vₗ ρᵣ vᵣ R : ℝ}
    (hI : InRegionI P ρₗ vₗ ρᵣ vᵣ)
    (hR_lo : -R < shockSpeedOne P ρₗ vₗ (intermediateDensity P ρₗ vₗ vᵣ))
    (hR_hi : vᵣ < R)
    {φ φ' : ℝ → ℝ} (hφ : ∀ ζ, HasDerivAt φ (φ' ζ) ζ) (hφ'_cont : Continuous φ')
    (hφ_neg : φ (-R) = 0) (hφ_pos : φ R = 0) :
    ∫ ζ in (-R)..R,
      (-(sjDensity P ρₗ vₗ ρᵣ vᵣ ζ * (sjVelocity P ρₗ vₗ vᵣ ζ - ζ) * φ' ζ) +
        sjDensity P ρₗ vₗ ρᵣ vᵣ ζ * φ ζ) = 0 := by
  set ρs := intermediateDensity P ρₗ vₗ vᵣ
  set σ₁ := shockSpeedOne P ρₗ vₗ ρs
  have hσ_lt : σ₁ < vᵣ := sj_wave_speed_lt hI
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.2 fun ζ ↦ (hφ ζ).continuousAt
  let F : ℝ → ℝ := fun ζ ↦
    -(sjDensity P ρₗ vₗ ρᵣ vᵣ ζ * (sjVelocity P ρₗ vₗ vᵣ ζ - ζ) * φ' ζ) +
      sjDensity P ρₗ vₗ ρᵣ vᵣ ζ * φ ζ
  have hu1 : (uIoo (-R) σ₁).EqOn F (fun ζ ↦ -(ρₗ * (vₗ - ζ) * φ' ζ) + ρₗ * φ ζ) := by
    intro ζ hζ
    rw [uIoo_of_le hR_lo.le] at hζ
    simp only [F, sjDensity_def, sjVelocity_def, ρs, σ₁, hζ.2, ↓reduceIte]
  have hu2 : (uIoo σ₁ vᵣ).EqOn F (fun ζ ↦ -(ρs * (vᵣ - ζ) * φ' ζ) + ρs * φ ζ) := by
    intro ζ hζ
    rw [uIoo_of_le hσ_lt.le] at hζ
    have h1 : ¬(ζ < σ₁) := not_lt.mpr hζ.1.le
    simp only [F, sjDensity_def, sjVelocity_def, ρs, σ₁, h1, hζ.2, ↓reduceIte]
  have hu3 : (uIoo vᵣ R).EqOn F (fun ζ ↦ -(ρᵣ * (vᵣ - ζ) * φ' ζ) + ρᵣ * φ ζ) := by
    intro ζ hζ
    rw [uIoo_of_le hR_hi.le] at hζ
    have h1 : ¬(ζ < σ₁) := not_lt.mpr (by linarith [hζ.1])
    have h2 : ¬(ζ < vᵣ) := not_lt.mpr hζ.1.le
    simp only [F, sjDensity_def, sjVelocity_def, ρs, σ₁, h1, h2, ↓reduceIte]
  have hint1 : IntervalIntegrable F volume (-R) σ₁ := by
    have hc : IntervalIntegrable (fun ζ ↦ -(ρₗ * (vₗ - ζ) * φ' ζ) + ρₗ * φ ζ) volume (-R) σ₁ :=
      (((continuous_const.mul (continuous_const.sub continuous_id)).mul hφ'_cont).neg.add
        (continuous_const.mul hφ_cont)).intervalIntegrable _ _
    exact hc.congr_uIoo hu1.symm
  have hint2 : IntervalIntegrable F volume σ₁ vᵣ := by
    have hc : IntervalIntegrable (fun ζ ↦ -(ρs * (vᵣ - ζ) * φ' ζ) + ρs * φ ζ) volume σ₁ vᵣ :=
      (((continuous_const.mul (continuous_const.sub continuous_id)).mul hφ'_cont).neg.add
        (continuous_const.mul hφ_cont)).intervalIntegrable _ _
    exact hc.congr_uIoo hu2.symm
  have hint3 : IntervalIntegrable F volume vᵣ R := by
    have hc : IntervalIntegrable (fun ζ ↦ -(ρᵣ * (vᵣ - ζ) * φ' ζ) + ρᵣ * φ ζ) volume vᵣ R :=
      (((continuous_const.mul (continuous_const.sub continuous_id)).mul hφ'_cont).neg.add
        (continuous_const.mul hφ_cont)).intervalIntegrable _ _
    exact hc.congr_uIoo hu3.symm
  have hsplit : ∫ ζ in (-R)..R, F ζ =
      ((∫ ζ in (-R)..σ₁, F ζ) + ∫ ζ in σ₁..vᵣ, F ζ) + ∫ ζ in vᵣ..R, F ζ := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    exact (intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3).symm
  have hi1 : ∫ ζ in (-R)..σ₁, F ζ = ρₗ * (-(vₗ - σ₁) * φ σ₁ + (vₗ - (-R)) * φ (-R)) := by
    rw [intervalIntegral.integral_congr_uIoo hu1]
    exact intervalIntegral_const_advection_piece hφ hφ'_cont
  have hi2 : ∫ ζ in σ₁..vᵣ, F ζ = ρs * (-(vᵣ - vᵣ) * φ vᵣ + (vᵣ - σ₁) * φ σ₁) := by
    rw [intervalIntegral.integral_congr_uIoo hu2]
    exact intervalIntegral_const_advection_piece hφ hφ'_cont
  have hi3 : ∫ ζ in vᵣ..R, F ζ = ρᵣ * (-(vᵣ - R) * φ R + (vᵣ - vᵣ) * φ vᵣ) := by
    rw [intervalIntegral.integral_congr_uIoo hu3]
    exact intervalIntegral_const_advection_piece hφ hφ'_cont
  have hrh := (isShockWave_satisfiesRH (isShockWave_intermediate_regionI hI)).1
  change ∫ ζ in (-R)..R, F ζ = 0
  rw [hsplit, hi1, hi2, hi3, hφ_neg, hφ_pos]
  calc
    ρₗ * (-(vₗ - σ₁) * φ σ₁ + (vₗ - -R) * 0) +
        ρs * (-(vᵣ - vᵣ) * φ vᵣ + (vᵣ - σ₁) * φ σ₁) +
        ρᵣ * (-(vᵣ - R) * 0 + (vᵣ - vᵣ) * φ vᵣ)
        = -((-σ₁ * (ρₗ - ρs) + (ρₗ * vₗ - ρs * vᵣ)) * φ σ₁) := by ring
    _ = -(0 * φ σ₁) := by rw [hrh]
    _ = 0 := by ring

end ShockContactSolution

/-! ### 4. Self-Similar $R + J$ Riemann Solution in Region $II$ (`\eqref{p31}`–`\eqref{p32}`) -/

section RarefactionContactSolution

/-- Density profile inside the 1-rarefaction fan inverting
$\zeta = \lambda_1(\varrho, \upsilon(\varrho))$ on $(0, 1/a)$ (`\eqref{p9}`, `\eqref{p31}`). -/
def rarefactionFanDensity (P : ModelParams) (ρₗ vₗ ζ : ℝ) : ℝ :=
  Function.invFunOn (rarefactionCharSpeed P ρₗ vₗ) (Ioo 0 (1 / P.a)) ζ

theorem rarefactionFanDensity_def (P : ModelParams) (ρₗ vₗ ζ : ℝ) :
    rarefactionFanDensity P ρₗ vₗ ζ =
      Function.invFunOn (rarefactionCharSpeed P ρₗ vₗ) (Ioo 0 (1 / P.a)) ζ := rfl

/-- Self-similar density profile $\varrho(\zeta)$ of the $R + J$ Riemann solution in Region $II$
(Figure 2(B), `\eqref{p31}`–`\eqref{p32}`). -/
def rjDensity (P : ModelParams) (ρₗ vₗ ρᵣ vᵣ ζ : ℝ) : ℝ :=
  let ρs := intermediateDensity P ρₗ vₗ vᵣ
  let lamL := charSpeedOne P ρₗ vₗ
  let lamS := charSpeedOne P ρs vᵣ
  if ζ < lamL then ρₗ
  else if ζ ≤ lamS then rarefactionFanDensity P ρₗ vₗ ζ
  else if ζ < vᵣ then ρs
  else ρᵣ

theorem rjDensity_def (P : ModelParams) (ρₗ vₗ ρᵣ vᵣ ζ : ℝ) :
    rjDensity P ρₗ vₗ ρᵣ vᵣ ζ =
      if ζ < charSpeedOne P ρₗ vₗ then ρₗ
      else if ζ ≤ charSpeedOne P (intermediateDensity P ρₗ vₗ vᵣ) vᵣ then
        rarefactionFanDensity P ρₗ vₗ ζ
      else if ζ < vᵣ then intermediateDensity P ρₗ vₗ vᵣ
      else ρᵣ := rfl

/-- Self-similar velocity profile $\upsilon(\zeta)$ of the $R + J$ Riemann solution in Region $II$
(Figure 2(B), `\eqref{p31}`–`\eqref{p32}`). -/
def rjVelocity (P : ModelParams) (ρₗ vₗ vᵣ ζ : ℝ) : ℝ :=
  let ρs := intermediateDensity P ρₗ vₗ vᵣ
  let lamL := charSpeedOne P ρₗ vₗ
  let lamS := charSpeedOne P ρs vᵣ
  if ζ < lamL then vₗ
  else if ζ ≤ lamS then rarefactionVel P ρₗ vₗ (rarefactionFanDensity P ρₗ vₗ ζ)
  else vᵣ

theorem rjVelocity_def (P : ModelParams) (ρₗ vₗ vᵣ ζ : ℝ) :
    rjVelocity P ρₗ vₗ vᵣ ζ =
      if ζ < charSpeedOne P ρₗ vₗ then vₗ
      else if ζ ≤ charSpeedOne P (intermediateDensity P ρₗ vₗ vᵣ) vᵣ then
        rarefactionVel P ρₗ vₗ (rarefactionFanDensity P ρₗ vₗ ζ)
      else vᵣ := rfl

/-- In Region $II$, $(\varrho_l, \upsilon_l)$ and $(\varrho_*, \upsilon_r)$ are connected by a
1-rarefaction wave $R$ (`\eqref{p31}`). -/
theorem isRarefactionWave_intermediate_regionII {P : ModelParams} {ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hII : InRegionII P ρₗ vₗ ρᵣ vᵣ) :
    IsRarefactionWave P ρₗ vₗ (intermediateDensity P ρₗ vₗ vᵣ) vᵣ := by
  obtain ⟨hρs_pos, hρs_le, hcurve⟩ := intermediateDensity_regionII_spec hII
  refine ⟨hρs_pos, hρs_le, hII.2.1, ?_⟩
  rw [rarefactionVel_def]
  linarith

/-- In Region $II$, $(\varrho_*, \upsilon_r)$ and $(\varrho_r, \upsilon_r)$ are connected by a
contact discontinuity $J$ at speed $\sigma_2 = \upsilon_r$ (`\eqref{p32}`). -/
theorem isContactDiscontinuity_intermediate_regionII {P : ModelParams} {ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hII : InRegionII P ρₗ vₗ ρᵣ vᵣ) :
    IsContactDiscontinuity P (intermediateDensity P ρₗ vₗ vᵣ) vᵣ ρᵣ vᵣ vᵣ := by
  obtain ⟨hρs_pos, hρs_le, _⟩ := intermediateDensity_regionII_spec hII
  have hρs_lt : P.a * intermediateDensity P ρₗ vₗ vᵣ < 1 := by nlinarith [P.ha, hII.2.1]
  exact ⟨hρs_pos, hρs_lt, hII.2.2.1, hII.2.2.2.1, rfl, rfl⟩

/-- Wave-fan speed ordering $\lambda_1(\varrho_l, \upsilon_l) \le \lambda_1(\varrho_*, \upsilon_r)
< \sigma_2 = \upsilon_r$ for the $R + J$ Riemann solution in Region $II$. -/
theorem rj_wave_speed_lt {P : ModelParams} {ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hII : InRegionII P ρₗ vₗ ρᵣ vᵣ) :
    charSpeedOne P ρₗ vₗ ≤ charSpeedOne P (intermediateDensity P ρₗ vₗ vᵣ) vᵣ ∧
      charSpeedOne P (intermediateDensity P ρₗ vₗ vᵣ) vᵣ < vᵣ := by
  obtain ⟨hρs_pos, hρs_le, _⟩ := intermediateDensity_regionII_spec hII
  have hρs_lt : P.a * intermediateDensity P ρₗ vₗ vᵣ < 1 := by nlinarith [P.ha, hII.2.1]
  exact ⟨(isRarefactionWave_vel_and_speed_le (isRarefactionWave_intermediate_regionII hII)).2,
    charSpeedOne_lt_charSpeedTwo P vᵣ hρs_pos hρs_lt⟩

/-- Asymptotic self-similar boundary states `\eqref{p7}` of the $R + J$ solution in Region $II$. -/
theorem rj_boundary_values {P : ModelParams} {ρₗ vₗ ρᵣ vᵣ : ℝ}
    (hII : InRegionII P ρₗ vₗ ρᵣ vᵣ) :
    (∀ ζ < charSpeedOne P ρₗ vₗ,
      rjDensity P ρₗ vₗ ρᵣ vᵣ ζ = ρₗ ∧ rjVelocity P ρₗ vₗ vᵣ ζ = vₗ) ∧
    (∀ ζ > vᵣ,
      rjDensity P ρₗ vₗ ρᵣ vᵣ ζ = ρᵣ ∧ rjVelocity P ρₗ vₗ vᵣ ζ = vᵣ) := by
  obtain ⟨h1, h2⟩ := rj_wave_speed_lt hII
  refine ⟨fun ζ hζ ↦ ⟨by simp [rjDensity_def, hζ], by simp [rjVelocity_def, hζ]⟩, fun ζ hζ ↦ ?_⟩
  have ha : ¬(ζ < charSpeedOne P ρₗ vₗ) := not_lt.mpr (by linarith)
  have hb : ¬(ζ ≤ charSpeedOne P (intermediateDensity P ρₗ vₗ vᵣ) vᵣ) := not_le.mpr (by linarith)
  have hc : ¬(ζ < vᵣ) := not_lt.mpr hζ.le
  exact ⟨by simp [rjDensity_def, ha, hb, hc], by simp [rjVelocity_def, ha, hb]⟩

end RarefactionContactSolution

end Papers.arxiv_2406_12318
