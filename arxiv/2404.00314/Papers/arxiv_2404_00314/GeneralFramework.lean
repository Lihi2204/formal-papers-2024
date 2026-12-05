module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toon Ingelaere, Vince Maes, Giovanni
   Samaey, "Cell Escape Probabilities for Markov Processes on a Grid", arXiv:2404.00314 (v1),
   https://arxiv.org/abs/2404.00314v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Measure.Prod

/-!
# General Computation of Cell Escape and Transition Probabilities

Formalization of Sections 1–2 and the general probability framework of Appendix A of
Toon Ingelaere, Vince Maes, and Giovanni Samaey, *Cell Escape Probabilities for Markov Processes on
a Grid* (`arXiv:2404.00314v1`).

## Main declarations

- `Papers.arxiv_2404_00314.translateBack`: backward translation
  $C - \delta = \{x \mid x + \delta \in C\}$.
- `Papers.arxiv_2404_00314.condEscapeProb`: geometric conditional escape probability
  $V(C \setminus (C - \delta)) / V(C)$.
- `Papers.arxiv_2404_00314.condTransitionProb`: geometric conditional transition probability
  $V(C_1 \cap (C_2 - \delta)) / V(C_1)$.
- `Papers.arxiv_2404_00314.IsUniformOnCell`, `Papers.arxiv_2404_00314.IndepOnCell`:
  uniformity of the initial position within a cell and conditional independence of the step.
- `Papers.arxiv_2404_00314.cond_escape_prob_eq_integral`: total-probability integral formulation
  $P(X_0 + \Delta X \notin C \mid X_0 \in C)
    = \int \mathrm{condEscapeProb}(C, \delta)\, p_\Delta(\delta)\, \mathrm{d}\delta$.
- `Papers.arxiv_2404_00314.cond_transition_prob_eq_integral`: transition-probability integral
  $P(X_0 + \Delta X \in C_2 \mid X_0 \in C_1)
    = \int \mathrm{condTransitionProb}(C_1, C_2, \delta)\, p_\Delta(\delta)\, \mathrm{d}\delta$.
- `Papers.arxiv_2404_00314.affineTransform`, `Papers.arxiv_2404_00314.affineTransformInv`:
  local-to-global affine coordinate map $g(\xi) = A\xi + b$ and its inverse
  $g^{-1}(x) = A^{-1}(x - b)$.
- `Papers.arxiv_2404_00314.condEscapeProb_affineTransform`: invariance of conditional escape
  probabilities under invertible affine transformations.
- `Papers.arxiv_2404_00314.integral_condEscapeProb_affineTransform`: local-coordinate
  change-of-variables formula for the total cell escape probability integral.

## Source correspondence

- Section 2: Assumptions 1–2, joint density `\eqref{eq:ass1and2}`, integral formulation
  `\eqref{eq:integral_formulation}`, volume ratio `\eqref{eq:conditional_escape_prob_step1}`–
  `\eqref{eq:conditional_escape_prob_step2}`, local coordinate transform
  `\label{sec: local_coords}`, `\eqref{eq:affine_transform}`–
  `\eqref{eq:integral_formulation_local_coordinates}`.
- Appendix A: general transition probability integral
  `\eqref{eq:transition-prob}` and volume ratio `\eqref{eq:conditional_transition_prob_step2}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_00314

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

section Translation

variable {E : Type*} [AddCommGroup E]

/-- Backward translation $C - \delta = \{x \in E \mid x + \delta \in C\}$ of a cell $C$ by a
step vector $\delta$. -/
def translateBack (C : Set E) (δ : E) : Set E :=
  (fun x ↦ x + δ) ⁻¹' C

lemma translateBack_def (C : Set E) (δ : E) :
    translateBack C δ = (fun x ↦ x + δ) ⁻¹' C := rfl

@[simp]
lemma mem_translateBack {C : Set E} {δ x : E} :
    x ∈ translateBack C δ ↔ x + δ ∈ C := Iff.rfl

@[simp]
lemma translateBack_zero (C : Set E) : translateBack C 0 = C := by
  ext x
  simp

lemma translateBack_eq_image_sub (C : Set E) (δ : E) :
    translateBack C δ = (fun y ↦ y - δ) '' C := by
  ext x
  simp only [mem_translateBack, mem_image]
  constructor
  · intro hx
    exact ⟨x + δ, hx, add_sub_cancel_right x δ⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [sub_add_cancel] using hy

lemma measurableSet_translateBack [MeasurableSpace E] [MeasurableAdd E]
    {C : Set E} (hC : MeasurableSet C) (δ : E) :
    MeasurableSet (translateBack C δ) :=
  (measurable_id.add_const δ) hC

end Translation

section GeometricVolumes

variable {E : Type*} [AddCommGroup E] [MeasureSpace E]

/-- Geometric conditional escape probability $V(C \setminus (C - \delta)) / V(C)$ for a cell
$C$ and displacement $\delta$. -/
noncomputable def condEscapeProb (C : Set E) (δ : E) : ℝ :=
  volume.real (C \ translateBack C δ) / volume.real C

lemma condEscapeProb_def (C : Set E) (δ : E) :
    condEscapeProb C δ = volume.real (C \ translateBack C δ) / volume.real C := rfl

/-- Geometric conditional transition probability $V(C_1 \cap (C_2 - \delta)) / V(C_1)$ from
cell $C_1$ to cell $C_2$ for displacement $\delta$. -/
noncomputable def condTransitionProb (C₁ C₂ : Set E) (δ : E) : ℝ :=
  volume.real (C₁ ∩ translateBack C₂ δ) / volume.real C₁

lemma condTransitionProb_def (C₁ C₂ : Set E) (δ : E) :
    condTransitionProb C₁ C₂ δ = volume.real (C₁ ∩ translateBack C₂ δ) / volume.real C₁ := rfl

lemma condEscapeProb_nonneg (C : Set E) (δ : E) :
    0 ≤ condEscapeProb C δ :=
  div_nonneg measureReal_nonneg measureReal_nonneg

lemma condTransitionProb_nonneg (C₁ C₂ : Set E) (δ : E) :
    0 ≤ condTransitionProb C₁ C₂ δ :=
  div_nonneg measureReal_nonneg measureReal_nonneg

@[simp]
lemma condEscapeProb_zero (C : Set E) :
    condEscapeProb C 0 = 0 := by
  simp [condEscapeProb]

/-- Volume complement identity $V(C \setminus (C - \delta)) = V(C) - V(C \cap (C - \delta))$
for a measurable cell $C$ of finite volume. -/
lemma volume_real_diff_translateBack [MeasurableAdd E] {C : Set E} (hC : MeasurableSet C)
    (hC_fin : volume C ≠ ⊤) (δ : E) :
    volume.real (C \ translateBack C δ) =
      volume.real C - volume.real (C ∩ translateBack C δ) := by
  have hT : MeasurableSet (translateBack C δ) := measurableSet_translateBack hC δ
  have h_sub : C \ translateBack C δ = C \ (C ∩ translateBack C δ) := by
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  rw [h_sub, measureReal_def, measureReal_def, measureReal_def,
    measure_sdiff inter_subset_left (hC.inter hT).nullMeasurableSet
      (ne_top_of_le_ne_top hC_fin (measure_mono inter_subset_left)),
    ENNReal.toReal_sub_of_le (measure_mono inter_subset_left) hC_fin]

/-- Complement relation between conditional escape probability and self-transition probability:
$P(\boldsymbol x_{k+1} \notin C \mid \boldsymbol x_k \in C, \Delta\boldsymbol x_k)
  = 1 - V(C \cap (C - \Delta\boldsymbol x_k)) / V(C)$. -/
theorem condEscapeProb_eq_one_sub_condTransitionProb [MeasurableAdd E] {C : Set E}
    (hC : MeasurableSet C) (hC_pos : 0 < volume.real C) (hC_fin : volume C ≠ ⊤) (δ : E) :
    condEscapeProb C δ = 1 - condTransitionProb C C δ := by
  rw [condEscapeProb_def, condTransitionProb_def, volume_real_diff_translateBack hC hC_fin δ,
    sub_div, div_self hC_pos.ne']

lemma condEscapeProb_le_one (C : Set E) (δ : E) :
    condEscapeProb C δ ≤ 1 := by
  by_cases h0 : volume.real C = 0
  · simp [condEscapeProb_def, h0]
  · have hpos : 0 < volume.real C := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    rw [condEscapeProb_def, div_le_one hpos]
    exact measureReal_mono sdiff_subset (by
      intro htop
      rw [measureReal_def, htop, ENNReal.toReal_top] at h0
      exact h0 rfl)

lemma condTransitionProb_le_one (C₁ C₂ : Set E) (δ : E) :
    condTransitionProb C₁ C₂ δ ≤ 1 := by
  by_cases h0 : volume.real C₁ = 0
  · simp [condTransitionProb_def, h0]
  · have hpos : 0 < volume.real C₁ := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    rw [condTransitionProb_def, div_le_one hpos]
    exact measureReal_mono inter_subset_left (by
      intro htop
      rw [measureReal_def, htop, ENNReal.toReal_top] at h0
      exact h0 rfl)

end GeometricVolumes

section Measurability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E]

/-- Measurability of the function $\delta \mapsto \mathrm{volume.real}(C_1 \cap (C_2 - \delta))$
by Fubini's theorem on $E \times E$. -/
lemma measurable_volume_real_inter_translateBack {C₁ C₂ : Set E}
    (hC₂ : MeasurableSet C₂) (hC₁_fin : volume C₁ ≠ ⊤) :
    Measurable (fun δ : E ↦ volume.real (C₁ ∩ translateBack C₂ δ)) := by
  have : IsFiniteMeasure (volume.restrict C₁) := ⟨by simpa using hC₁_fin.lt_top⟩
  have h_prod : MeasurableSet {p : E × E | p.2 + p.1 ∈ C₂} :=
    (measurable_snd.add measurable_fst) hC₂
  have h_lint : Measurable (fun δ : E ↦
      ∫⁻ x : E, ({p : E × E | p.2 + p.1 ∈ C₂}).indicator 1 (δ, x) ∂(volume.restrict C₁)) :=
    ((measurable_const : Measurable (fun _ : E × E ↦ (1 : ENNReal))).indicator
      h_prod).lintegral_prod_right'
  have h_eq : (fun δ : E ↦ volume.real (C₁ ∩ translateBack C₂ δ)) =
      fun δ : E ↦ (∫⁻ x : E,
        ({p : E × E | p.2 + p.1 ∈ C₂}).indicator 1 (δ, x) ∂(volume.restrict C₁)).toReal := by
    ext δ
    rw [measureReal_def, inter_comm, ← Measure.restrict_apply (measurableSet_translateBack hC₂ δ)]
    congr 1
    have h_sec : ∀ x : E,
        ({p : E × E | p.2 + p.1 ∈ C₂}).indicator (1 : E × E → ENNReal) (δ, x) =
          (translateBack C₂ δ).indicator 1 x := by
      intro x
      by_cases hx : x ∈ translateBack C₂ δ
      · have hx' : (δ, x) ∈ {p : E × E | p.2 + p.1 ∈ C₂} := hx
        simp [hx, hx']
      · have hx' : (δ, x) ∉ {p : E × E | p.2 + p.1 ∈ C₂} := hx
        simp [hx, hx']
    simp_rw [h_sec]
    exact (lintegral_indicator_one (measurableSet_translateBack hC₂ δ)).symm
  rw [h_eq]
  exact h_lint.ennreal_toReal

lemma measurable_condTransitionProb {C₁ C₂ : Set E}
    (hC₂ : MeasurableSet C₂) (hC₁_fin : volume C₁ ≠ ⊤) :
    Measurable (condTransitionProb C₁ C₂) :=
  (measurable_volume_real_inter_translateBack hC₂ hC₁_fin).div_const _

lemma measurable_condEscapeProb {C : Set E} (hC : MeasurableSet C) (hC_pos : 0 < volume.real C)
    (hC_fin : volume C ≠ ⊤) :
    Measurable (condEscapeProb C) := by
  have h_eq : condEscapeProb C = fun δ ↦ 1 - condTransitionProb C C δ := by
    ext δ
    exact condEscapeProb_eq_one_sub_condTransitionProb hC hC_pos hC_fin δ
  rw [h_eq]
  exact measurable_const.sub (measurable_condTransitionProb hC hC_fin)

end Measurability

section ProbabilisticFramework

variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E]

/-- Assumption 1: conditioned on $X_0 \in C$, the position $X_0$ is
uniformly distributed on $C$ with constant density $c = 1 / V(C)$. -/
def IsUniformOnCell (P : Measure Ω) (X₀ : Ω → E) (C : Set E) : Prop :=
  (ProbabilityTheory.cond P (X₀ ⁻¹' C)).map X₀ =
    (ENNReal.ofReal (volume.real C)⁻¹) • volume.restrict C

/-- Assumption 2: conditioned on $X_0 \in C$, the step $\Delta X$ is
independent of $X_0$ and distributed with density $p_\Delta$ with respect to Lebesgue measure. -/
def IndepOnCell (P : Measure Ω) (X₀ ΔX : Ω → E) (C : Set E) (pΔ : E → ℝ) : Prop :=
  IndepFun X₀ ΔX (ProbabilityTheory.cond P (X₀ ⁻¹' C)) ∧
    (ProbabilityTheory.cond P (X₀ ⁻¹' C)).map ΔX =
      volume.withDensity (fun δ ↦ ENNReal.ofReal (pΔ δ))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Joint distribution identity (`\eqref{eq:ass1and2}`): under Assumptions 1 and 2, the joint law
of $(X_0, \Delta X)$ conditioned on $X_0 \in C$ equals the product of the uniform distribution on
$C$ and the step density $p_\Delta$. -/
theorem joint_law_on_cell (P : Measure Ω)
    {X₀ ΔX : Ω → E} (hX₀ : Measurable X₀) (hΔX : Measurable ΔX)
    {C : Set E} {pΔ : E → ℝ}
    (h_unif : IsUniformOnCell P X₀ C) (h_ind : IndepOnCell P X₀ ΔX C pΔ) :
    (ProbabilityTheory.cond P (X₀ ⁻¹' C)).map (fun ω ↦ (X₀ ω, ΔX ω)) =
      ((ENNReal.ofReal (volume.real C)⁻¹) • volume.restrict C).prod
        (volume.withDensity (fun δ ↦ ENNReal.ofReal (pΔ δ))) := by
  rw [h_ind.1.map_prod_eq_prod_map_map hX₀.aemeasurable hΔX.aemeasurable, h_unif, h_ind.2]

/-- General conditional transition probability integral (`\eqref{eq:transition-prob}`,
`\eqref{eq:conditional_transition_prob_step2}`): under Assumptions 1 and 2,
$P(X_0 + \Delta X \in C_2 \mid X_0 \in C_1)
  = \int_E \mathrm{condTransitionProb}(C_1, C_2, \delta)\, p_\Delta(\delta)\, \mathrm{d}\delta$. -/
theorem cond_transition_prob_eq_integral (P : Measure Ω)
    {X₀ ΔX : Ω → E} (hX₀ : Measurable X₀) (hΔX : Measurable ΔX)
    {C₁ C₂ : Set E} (hC₁ : MeasurableSet C₁) (hC₂ : MeasurableSet C₂)
    (hC₁_fin : volume C₁ ≠ ⊤)
    {pΔ : E → ℝ} (hpΔ_meas : Measurable pΔ) (hpΔ_nonneg : ∀ δ, 0 ≤ pΔ δ)
    (hpΔ_int : Integrable pΔ)
    (h_unif : IsUniformOnCell P X₀ C₁) (h_ind : IndepOnCell P X₀ ΔX C₁ pΔ) :
    (ProbabilityTheory.cond P (X₀ ⁻¹' C₁)).real ((fun ω ↦ X₀ ω + ΔX ω) ⁻¹' C₂) =
      ∫ δ : E, condTransitionProb C₁ C₂ δ * pΔ δ := by
  let μC : Measure Ω := ProbabilityTheory.cond P (X₀ ⁻¹' C₁)
  let μ₁ : Measure E := (ENNReal.ofReal (volume.real C₁)⁻¹) • volume.restrict C₁
  let μ₂ : Measure E := volume.withDensity (fun δ ↦ ENNReal.ofReal (pΔ δ))
  have : IsFiniteMeasure (volume.restrict C₁) := ⟨by simpa using hC₁_fin.lt_top⟩
  have : IsFiniteMeasure μ₂ :=
    isFiniteMeasure_withDensity_ofReal hpΔ_int.hasFiniteIntegral
  let S : Set (E × E) := {p : E × E | p.1 + p.2 ∈ C₂}
  have hS : MeasurableSet S := (measurable_fst.add measurable_snd) hC₂
  have h_map_apply : μC ((fun ω ↦ (X₀ ω, ΔX ω)) ⁻¹' S) = (μ₁.prod μ₂) S := by
    rw [← Measure.map_apply (hX₀.prodMk hΔX) hS, joint_law_on_cell P hX₀ hΔX h_unif h_ind]
  have h_sec : ∀ δ : E, μ₁ ((fun x ↦ (x, δ)) ⁻¹' S) =
      ENNReal.ofReal (condTransitionProb C₁ C₂ δ) := by
    intro δ
    have h_eq_set : (fun x ↦ (x, δ)) ⁻¹' S = translateBack C₂ δ := by
      ext x
      simp [S, translateBack]
    rw [h_eq_set]
    simp only [μ₁, smul_apply, smul_eq_mul, Measure.restrict_apply' hC₁,
      condTransitionProb_def, inter_comm]
    have h_fin_inter : volume (C₁ ∩ translateBack C₂ δ) ≠ ⊤ :=
      ne_top_of_le_ne_top hC₁_fin (measure_mono inter_subset_left)
    rw [measureReal_def, measureReal_def,
      ← ENNReal.ofReal_toReal h_fin_inter,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
      div_eq_inv_mul, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  have h_prod_eval : (μ₁.prod μ₂) S =
      ENNReal.ofReal (∫ δ : E, condTransitionProb C₁ C₂ δ * pΔ δ) := by
    rw [Measure.prod_apply_symm hS]
    simp_rw [h_sec]
    rw [lintegral_withDensity_eq_lintegral_mul _ hpΔ_meas.ennreal_ofReal
      ((measurable_condTransitionProb hC₂ hC₁_fin).ennreal_ofReal)]
    simp only [Pi.mul_apply, mul_comm, ← ENNReal.ofReal_mul (hpΔ_nonneg _)]
    simp_rw [mul_comm (pΔ _)]
    have h_int_prod : Integrable (fun δ : E ↦ condTransitionProb C₁ C₂ δ * pΔ δ) := by
      refine hpΔ_int.bdd_mul (c := 1)
        (measurable_condTransitionProb hC₂ hC₁_fin).aestronglyMeasurable ?_
      filter_upwards with δ
      rw [Real.norm_of_nonneg (condTransitionProb_nonneg C₁ C₂ δ)]
      exact condTransitionProb_le_one C₁ C₂ δ
    rw [← ofReal_integral_eq_lintegral_ofReal h_int_prod]
    filter_upwards with δ
    exact mul_nonneg (condTransitionProb_nonneg C₁ C₂ δ) (hpΔ_nonneg δ)
  rw [measureReal_def, show (fun ω ↦ X₀ ω + ΔX ω) ⁻¹' C₂ =
    (fun ω ↦ (X₀ ω, ΔX ω)) ⁻¹' S from rfl, h_map_apply, h_prod_eval,
    ENNReal.toReal_ofReal (integral_nonneg fun δ ↦
      mul_nonneg (condTransitionProb_nonneg C₁ C₂ δ) (hpΔ_nonneg δ))]

/-- Total-probability integral formulation for the cell escape probability
(`\eqref{eq:integral_formulation}`, `\eqref{eq:conditional_escape_prob_step2}`):
under Assumptions 1 and 2, when $P(X_0 \in C) > 0$,
$P(X_0 + \Delta X \notin C \mid X_0 \in C)
  = \int_E \mathrm{condEscapeProb}(C, \delta)\, p_\Delta(\delta)\, \mathrm{d}\delta$. -/
theorem cond_escape_prob_eq_integral (P : Measure Ω) [IsFiniteMeasure P]
    {X₀ ΔX : Ω → E} (hX₀ : Measurable X₀) (hΔX : Measurable ΔX)
    {C : Set E} (hC : MeasurableSet C) (hC_pos : 0 < volume.real C) (hC_fin : volume C ≠ ⊤)
    (h_pos : P (X₀ ⁻¹' C) ≠ 0)
    {pΔ : E → ℝ} (hpΔ_meas : Measurable pΔ) (hpΔ_nonneg : ∀ δ, 0 ≤ pΔ δ)
    (hpΔ_int : Integrable pΔ)
    (h_unif : IsUniformOnCell P X₀ C) (h_ind : IndepOnCell P X₀ ΔX C pΔ) :
    (ProbabilityTheory.cond P (X₀ ⁻¹' C)).real ((fun ω ↦ X₀ ω + ΔX ω) ⁻¹' Cᶜ) =
      ∫ δ : E, condEscapeProb C δ * pΔ δ := by
  let μC : Measure Ω := ProbabilityTheory.cond P (X₀ ⁻¹' C)
  have : IsProbabilityMeasure μC := cond_isProbabilityMeasure h_pos
  have h_compl : μC.real ((fun ω ↦ X₀ ω + ΔX ω) ⁻¹' Cᶜ) =
      1 - μC.real ((fun ω ↦ X₀ ω + ΔX ω) ⁻¹' C) := by
    have h_meas : MeasurableSet ((fun ω ↦ X₀ ω + ΔX ω) ⁻¹' C) := (hX₀.add hΔX) hC
    rw [preimage_compl, measureReal_def, measureReal_def, prob_compl_eq_one_sub h_meas,
      ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]
  have h_tot_pΔ : ∫ δ : E, pΔ δ = 1 := by
    have h_univ : (μC.map ΔX).real univ = 1 := by
      rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    rw [h_ind.2, measureReal_def, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hpΔ_int
        (ae_of_all _ hpΔ_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg hpΔ_nonneg)] at h_univ
    exact h_univ
  rw [h_compl, cond_transition_prob_eq_integral P hX₀ hΔX hC hC hC_fin hpΔ_meas
    hpΔ_nonneg hpΔ_int h_unif h_ind]
  have h_int_trans : Integrable (fun δ : E ↦ condTransitionProb C C δ * pΔ δ) := by
    refine hpΔ_int.bdd_mul (c := 1)
      (measurable_condTransitionProb hC hC_fin).aestronglyMeasurable ?_
    filter_upwards with δ
    rw [Real.norm_of_nonneg (condTransitionProb_nonneg C C δ)]
    exact condTransitionProb_le_one C C δ
  have h_eq_sub : (fun δ : E ↦ condEscapeProb C δ * pΔ δ) =
      fun δ : E ↦ pΔ δ - condTransitionProb C C δ * pΔ δ := by
    ext δ
    rw [condEscapeProb_eq_one_sub_condTransitionProb hC hC_pos hC_fin δ, sub_mul, one_mul]
  rw [h_eq_sub, integral_sub hpΔ_int h_int_trans, h_tot_pΔ]

end ProbabilisticFramework

section LocalCoordinates

variable {n : ℕ}

/-- Local-to-global affine transformation $g(\xi) = A\xi + b$ (`\eqref{eq:affine_transform}`). -/
def affineTransform (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (ξ : Fin n → ℝ) :
    Fin n → ℝ :=
  A.mulVec ξ + b

/-- Global-to-local inverse affine transformation $g^{-1}(x) = A^{-1}(x - b)$. -/
noncomputable def affineTransformInv (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  A⁻¹.mulVec (x - b)

lemma affineTransform_def (A : Matrix (Fin n) (Fin n) ℝ) (b ξ : Fin n → ℝ) :
    affineTransform A b ξ = A.mulVec ξ + b := rfl

lemma affineTransformInv_def (A : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ) :
    affineTransformInv A b x = A⁻¹.mulVec (x - b) := rfl

@[simp]
lemma affineTransformInv_affineTransform {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0)
    (b ξ : Fin n → ℝ) :
    affineTransformInv A b (affineTransform A b ξ) = ξ := by
  simp [affineTransform, affineTransformInv, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul A hA.isUnit]

@[simp]
lemma affineTransform_affineTransformInv {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0)
    (b x : Fin n → ℝ) :
    affineTransform A b (affineTransformInv A b x) = x := by
  simp [affineTransform, affineTransformInv, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv A hA.isUnit]

lemma affineTransform_injective {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0)
    (b : Fin n → ℝ) :
    Function.Injective (affineTransform A b) :=
  Function.LeftInverse.injective (affineTransformInv_affineTransform hA b)

lemma affineTransformInv_image_eq_preimage {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0)
    (b : Fin n → ℝ) (S : Set (Fin n → ℝ)) :
    affineTransformInv A b '' S = affineTransform A b ⁻¹' S := by
  ext ξ
  simp only [mem_image, mem_preimage]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [affineTransform_affineTransformInv hA b x] using hx
  · intro hξ
    exact ⟨affineTransform A b ξ, hξ, affineTransformInv_affineTransform hA b ξ⟩

/-- Translation equivariance under local coordinates (`\eqref{eq:prop1}`):
$g^{-1}(g(U) - \delta) = U - A^{-1}\delta$. -/
theorem affineTransformInv_translateBack_image {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0)
    (b : Fin n → ℝ) (U : Set (Fin n → ℝ)) (δ : Fin n → ℝ) :
    affineTransformInv A b '' translateBack (affineTransform A b '' U) δ =
      translateBack U (A⁻¹.mulVec δ) := by
  rw [affineTransformInv_image_eq_preimage hA b]
  ext ξ
  simp only [mem_preimage, mem_translateBack, mem_image, affineTransform]
  constructor
  · rintro ⟨η, hηU, h_eq⟩
    have h_diff : A.mulVec η = A.mulVec (ξ + A⁻¹.mulVec δ) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA.isUnit,
        Matrix.one_mulVec]
      calc
        A.mulVec η = (A.mulVec η + b) - b := (add_sub_cancel_right _ b).symm
        _ = (A.mulVec ξ + b + δ) - b := by rw [h_eq]
        _ = A.mulVec ξ + δ := by abel
    have hη_eq : η = ξ + A⁻¹.mulVec δ := by
      have := congrArg (A⁻¹.mulVec) h_diff
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA.isUnit] using this
    rwa [← hη_eq]
  · intro hξ
    refine ⟨ξ + A⁻¹.mulVec δ, hξ, ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA.isUnit,
      Matrix.one_mulVec]
    abel

/-- Volume scaling under an affine transformation:
$V(g(S)) = |\det A| \cdot V(S)$. -/
theorem volume_real_affineTransform_image (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (S : Set (Fin n → ℝ)) :
    volume.real (affineTransform A b '' S) = |A.det| * volume.real S := by
  have h_img : affineTransform A b '' S =
      (fun y ↦ y + (-b)) ⁻¹' ((Matrix.toLin' A) '' S) := by
    ext x
    simp only [mem_image, mem_preimage, affineTransform, Matrix.toLin'_apply]
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      refine ⟨ξ, hξ, ?_⟩
      abel
    · rintro ⟨ξ, hξ, h_eq⟩
      refine ⟨ξ, hξ, ?_⟩
      calc
        A.mulVec ξ + b = (x + -b) + b := by rw [h_eq]
        _ = x := by abel
  rw [h_img, measureReal_def, measureReal_def,
    measure_preimage_add_right volume (-b) ((Matrix.toLin' A) '' S),
    Measure.addHaar_image_linearMap volume (Matrix.toLin' A) S,
    LinearMap.det_toLin',
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Preservation of volume ratios under invertible affine transformations (`\eqref{eq:prop2}`):
$V(g(S_1)) / V(g(S_2)) = V(S_1) / V(S_2)$. -/
theorem volume_real_ratio_affineTransform {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0)
    (b : Fin n → ℝ) (S₁ S₂ : Set (Fin n → ℝ)) :
    volume.real (affineTransform A b '' S₁) / volume.real (affineTransform A b '' S₂) =
      volume.real S₁ / volume.real S₂ := by
  rw [volume_real_affineTransform_image A b S₁, volume_real_affineTransform_image A b S₂,
    mul_div_mul_left _ _ (abs_ne_zero.mpr hA)]

/-- Invariance of conditional escape probabilities under invertible affine transformations
(`\eqref{eq:conditional_escape_prob_step3}`, `\eqref{eq:equivalence_localglobal}`):
$\mathrm{condEscapeProb}(g(U), \delta) = \mathrm{condEscapeProb}(U, A^{-1}\delta)$. -/
theorem condEscapeProb_affineTransform {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0)
    (b : Fin n → ℝ) (U : Set (Fin n → ℝ)) (δ : Fin n → ℝ) :
    condEscapeProb (affineTransform A b '' U) δ = condEscapeProb U (A⁻¹.mulVec δ) := by
  have h_inv_img := affineTransformInv_translateBack_image hA b U δ
  have h_diff_img : affineTransform A b '' U \ translateBack (affineTransform A b '' U) δ =
      affineTransform A b '' (U \ translateBack U (A⁻¹.mulVec δ)) := by
    ext x
    simp only [mem_sdiff, mem_image]
    constructor
    · rintro ⟨⟨ξ, hξU, rfl⟩, hx_not⟩
      refine ⟨ξ, ⟨hξU, fun hξT ↦ hx_not ?_⟩, rfl⟩
      have h_mem : affineTransformInv A b (affineTransform A b ξ) ∈
          translateBack U (A⁻¹.mulVec δ) := by
        rwa [affineTransformInv_affineTransform hA b ξ]
      rw [← h_inv_img, mem_image] at h_mem
      rcases h_mem with ⟨y, hyT, hy_eq⟩
      have hy_x : y = affineTransform A b ξ := by
        rw [← affineTransform_affineTransformInv hA b y, hy_eq,
          affineTransform_affineTransformInv hA b _]
      rwa [← hy_x]
    · rintro ⟨ξ, ⟨hξU, hξT⟩, rfl⟩
      refine ⟨⟨ξ, hξU, rfl⟩, fun hxT ↦ hξT ?_⟩
      rw [← affineTransformInv_affineTransform hA b ξ, ← h_inv_img]
      exact ⟨affineTransform A b ξ, hxT, rfl⟩
  rw [condEscapeProb_def, h_diff_img,
    volume_real_ratio_affineTransform hA b (U \ translateBack U (A⁻¹.mulVec δ)) U,
    condEscapeProb_def]

/-- Integral formulation in local coordinates (`\eqref{eq:integral_formulation_local_coordinates}`):
$\int_{\mathbb{R}^n} \mathrm{condEscapeProb}(g(U), \delta)\, p_\Delta(\delta)\, \mathrm{d}\delta
  = \int_{\mathbb{R}^n} \mathrm{condEscapeProb}(U, \xi)\, p_\Delta(A\xi)\, |\det A|\,
    \mathrm{d}\xi$. -/
theorem integral_condEscapeProb_affineTransform {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0)
    (b : Fin n → ℝ) (U : Set (Fin n → ℝ)) (pΔ : (Fin n → ℝ) → ℝ) :
    ∫ δ : Fin n → ℝ, condEscapeProb (affineTransform A b '' U) δ * pΔ δ =
      ∫ ξ : Fin n → ℝ, condEscapeProb U ξ * pΔ (A.mulVec ξ) * |A.det| := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := (Matrix.toLin' A).toContinuousLinearMap
  have hL_inj : Function.Injective L := by
    intro ξ₁ ξ₂ h
    have h' : A.mulVec ξ₁ = A.mulVec ξ₂ := h
    have := congrArg (A⁻¹.mulVec) h'
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA.isUnit] using this
  have hL_surj : Function.Surjective L := by
    intro y
    refine ⟨A⁻¹.mulVec y, ?_⟩
    simp [L, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA.isUnit]
  have hL_range : L '' univ = univ := image_univ.trans hL_surj.range_eq
  have h_cov := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun ξ _ ↦ L.hasFDerivAt.hasFDerivWithinAt) hL_inj.injOn
    (fun δ ↦ condEscapeProb (affineTransform A b '' U) δ * pΔ δ)
  rw [hL_range] at h_cov
  simp only [Measure.restrict_univ] at h_cov
  rw [h_cov]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  have h_det : |(L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).det| = |A.det| := by
    change |(Matrix.toLin' A).det| = |A.det|
    rw [LinearMap.det_toLin']
  have h_L_apply : L ξ = A.mulVec ξ := rfl
  rw [h_det, h_L_apply, condEscapeProb_affineTransform hA b U (A.mulVec ξ),
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA.isUnit, Matrix.one_mulVec,
    smul_eq_mul]
  ring

end LocalCoordinates

end Papers.arxiv_2404_00314
