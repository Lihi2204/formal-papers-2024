module

/- Source paper attribution (adapted work):
   Adapted from: Marcello Basili and Luca Pratelli, "A new approach for Imprecise
   Probabilities", arXiv:2402.02556 (v1), https://arxiv.org/abs/2402.02556.
   Copyright (c) 2024 Marcello Basili, Luca Pratelli. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied. -/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2402_02556.ZIntervalProbability

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Conditional Interval Probability Measures

This module formalizes Section 4 ("Conditional Interval Probability Measures"), the Section 8
updating-rule closure property, and Appendix 9.5 ("Proof Proposition 18") of Marcello Basili and
Luca Pratelli, *"A new approach for Imprecise Probabilities"* (`arXiv:2402.02556v1`), in Lean with
standard axioms. Conditioning a non-increasing uncertainty family $\mathcal{Y} = (Y_H)_H$ on a
non-negligible event $H$ updates $P$ via $\mathbf{1}_H + Y_H$ normalized by
$P(H) + \mathbb{E}^P[Y_H]$ (`updatedMeasure`), whose induced interval measure equals
`condIntervalProbOfFamily`. For a weak complementation $\psi$, updating reduces to
$P[\cdot \mid (\psi H)^c]$, giving closed-form blockwise formulas, the conditional IPCC 7-bin
scale, and Dempster–Shafer conditional belief and plausibility.

## Main declarations

- `updatedDensity`, `integral_updatedDensity`, `intervalProbOfFamily_ne_pure_zero_iff`,
  `condIntervalProbOfFamily`, `condIntervalProbOfFamily_snd`, `condIntervalProbOfFamily_length`,
  `updatedMeasure`, `isProbabilityMeasure_updatedMeasure`,
  `condIntervalProbOfFamily_eq_intervalProbOfFamily_updatedMeasure`,
  `isIntervalProbMeasure_condIntervalProbOfFamily`, `leftMeasure_condIntervalProbOfFamily`,
  `literalEq19CondProb`, `literalEq19CondProb_eq_condIntervalProbOfFamily_iff`,
  `umbrella_literalEq19CondProb_counterexample`: uncertainty-family updating and conditioning.
- `condIntervalProbOfWeakCompl`, `condIntervalProbOfWeakCompl_snd`,
  `condIntervalProbOfWeakCompl_length`, `intervalProbOfWeakCompl_ne_pure_zero_iff`,
  `updatedMeasure_weakComplUncertaintyFamily`,
  `condIntervalProbOfFamily_weakComplUncertaintyFamily`,
  `isIntervalProbMeasure_condIntervalProbOfWeakCompl`, `leftMeasure_condIntervalProbOfWeakCompl`,
  `condIntervalProbOfWeakCompl_snd_eq_one_sub`, `condIntervalProbOfWeakCompl_zCompl_empty`,
  `condIntervalProbOfWeakCompl_zCompl_univ`, `condIntervalProbOfWeakCompl_compl_apply`,
  `condIntervalProbOfWeakCompl_self`: weak-complementation and $\mathcal{Z}$-conditioning.
- `condIntervalProbOfWeakCompl_zCompl_of_subset_ne`,
  `condIntervalProbOfWeakCompl_zCompl_of_subset_eq`, `condIntervalProbOfWeakCompl_zCompl_block`,
  `umbrella_prop18_empty_counterexamples`: blockwise $\mathcal{Z}$-conditional formulas.
- `condIntervalProbOfWeakCompl_of_apply_eq_compl`,
  `condIntervalProbOfWeakCompl_eq_pure_iff_of_apply_eq_compl`,
  `umbrella_line530_literal_counterexample`, `condIntervalProbOfWeakCompl_ipccEvent`,
  `condIntervalProbOfWeakCompl_ipccEvent_length_lt`,
  `ipccProb_condIntervalProbOfWeakCompl_ipccEvent`, `IsSuperadditiveCapacity`, `dempsterShaferCond`,
  `umbrellaUnanimityCapacity_dempsterShaferCond_not_additive`, `inter_compl_union_self`,
  `dempsterShaferCond_compl_apply`, `condIntervalProbOfWeakCompl_fst_eq_dempsterShaferCond`,
  `condIntervalProbOfWeakCompl_snd_eq_one_sub_dempsterShaferCond`, `zeroWidthRatioCondProb`,
  `umbrella_zeroWidthRatioCondProb_counterexample`: classical-complement specialization, IPCC
  scale, Dempster–Shafer bridge, and zero-width ratio counterexample.

## Source correspondence

Anchored to `main.tex` (`arXiv:2402.02556v1`):

- Section 4, Eq. (19) & Section 8 (lines 496–499, 769): `updatedDensity`,
  `condIntervalProbOfFamily`, `updatedMeasure`, `isProbabilityMeasure_updatedMeasure`,
  `condIntervalProbOfFamily_eq_intervalProbOfFamily_updatedMeasure`,
  `isIntervalProbMeasure_condIntervalProbOfFamily`, `literalEq19CondProb`,
  `literalEq19CondProb_eq_condIntervalProbOfFamily_iff`,
  `umbrella_literalEq19CondProb_counterexample`.
- Section 4, Eqs. (20)–(21) & lines 508–510: `condIntervalProbOfWeakCompl`,
  `condIntervalProbOfFamily_weakComplUncertaintyFamily`,
  `isIntervalProbMeasure_condIntervalProbOfWeakCompl`, `condIntervalProbOfWeakCompl_snd_eq_one_sub`,
  `condIntervalProbOfWeakCompl_zCompl_empty`, `condIntervalProbOfWeakCompl_zCompl_univ`,
  `condIntervalProbOfWeakCompl_compl_apply`, `condIntervalProbOfWeakCompl_self`.
- Section 4, Proposition 18, Eqs. (22)–(23) & Appendix 9.5 (lines 514–528, 853–871):
  `condIntervalProbOfWeakCompl_zCompl_of_subset_ne`,
  `condIntervalProbOfWeakCompl_zCompl_of_subset_eq`, `condIntervalProbOfWeakCompl_zCompl_block`,
  `umbrella_prop18_empty_counterexamples`.
- Section 4, lines 530–561 (classical complement, Example 17, Remark 19, zero-width ratio):
  `condIntervalProbOfWeakCompl_of_apply_eq_compl`,
  `condIntervalProbOfWeakCompl_eq_pure_iff_of_apply_eq_compl`,
  `umbrella_line530_literal_counterexample`, `condIntervalProbOfWeakCompl_ipccEvent`,
  `condIntervalProbOfWeakCompl_ipccEvent_length_le`,
  `condIntervalProbOfWeakCompl_ipccEvent_length_lt`,
  `ipccProb_condIntervalProbOfWeakCompl_ipccEvent`, `IsSuperadditiveCapacity`, `dempsterShaferCond`,
  `dempsterShaferCond_measureReal`, `umbrellaUnanimityCapacity_dempsterShaferCond_not_additive`,
  `inter_compl_union_self`, `dempsterShaferCond_compl_apply`,
  `condIntervalProbOfWeakCompl_fst_eq_dempsterShaferCond`,
  `condIntervalProbOfWeakCompl_snd_eq_one_sub_dempsterShaferCond`, `zeroWidthRatioCondProb`,
  `umbrella_zeroWidthRatioCondProb_counterexample`.

## Formalization Notes

Three statement discrepancies in Section 4 of `arXiv:2402.02556v1` are formalized with explicit
counterexamples on `UmbrellaSpace` alongside their consistent formulations:

1. Eq. (19) (`main.tex` line 498) prints left numerator $P(A \cap H)$ rather than
   $\mathbb{E}^P[\mathbf{1}_A (\mathbf{1}_H + Y_H)]$ used in Eq. (20) and lines 121, 508, 519, 553,
   740, and 769 (`condIntervalProbOfFamily`). Agreement holds iff $\int_A Y_H \, \mathrm{d}P = 0$
   (`literalEq19CondProb_eq_condIntervalProbOfFamily_iff`);
   `umbrella_literalEq19CondProb_counterexample` exhibits $[1 / 3, 1] \neq [1, 1]$ on `Set.univ`
   and $[0, 2 / 3] \neq [1 / 3, 2 / 3]$ on `{(true, true)}`.
2. Proposition 18 (`main.tex` lines 514–526) requires $A$ and $H$ to be nonempty in Eqs. (22)–(23)
   (`condIntervalProbOfWeakCompl_zCompl_of_subset_ne`,
   `condIntervalProbOfWeakCompl_zCompl_of_subset_eq`), witnessed for `A = ∅` and for `H = ∅` in
   `umbrella_prop18_empty_counterexamples`; `condIntervalProbOfWeakCompl_zCompl_block` holds
   unconditionally.
3. Lines 530–532 write $(\psi_{\mathcal{Z}}(A))^c$ instead of $A_{\psi_{\mathcal{Z}}}$ when
   $\psi_{\mathcal{Z}}(H) = H^c$ (`condIntervalProbOfWeakCompl_of_apply_eq_compl`,
   `condIntervalProbOfWeakCompl_eq_pure_iff_of_apply_eq_compl`), refuted at `A = H` in
   `umbrella_line530_literal_counterexample`.
-/

public section

namespace Papers.arxiv_2402_02556

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Set-level updating weights, Dempster–Shafer ratio, and zero-width ratio -/

section PlainDefinitions
variable {Ω : Type*}

/-- Unnormalized updating weight $\mathbf{1}_H(\omega) + Y_H(\omega)$ for $Y$ and $H$. -/
noncomputable def updatedDensity (Y : Set Ω → Ω → ℝ) (H : Set Ω) (ω : Ω) : ℝ :=
  H.indicator 1 ω + Y H ω
theorem updatedDensity_def (Y : Set Ω → Ω → ℝ) (H : Set Ω) (ω : Ω) :
    updatedDensity Y H ω = H.indicator 1 ω + Y H ω := by rfl
@[simp] theorem updatedDensity_of_mem (Y : Set Ω → Ω → ℝ) {H : Set Ω} {ω : Ω} (hω : ω ∈ H) :
    updatedDensity Y H ω = 1 + Y H ω := by simp [updatedDensity_def, hω]
@[simp] theorem updatedDensity_of_notMem (Y : Set Ω → Ω → ℝ) {H : Set Ω} {ω : Ω} (hω : ω ∉ H) :
    updatedDensity Y H ω = Y H ω := by simp [updatedDensity_def, hω]
private lemma indicator_one_mem_Icc (A : Set Ω) (ω : Ω) :
    A.indicator (1 : Ω → ℝ) ω ∈ Set.Icc (0 : ℝ) 1 := by by_cases hω : ω ∈ A <;> simp [hω]

/-- Dempster–Shafer conditional capacity `(ν ((A ∩ H) ∪ Hᶜ) - ν Hᶜ) / (1 - ν Hᶜ)`. -/
noncomputable def dempsterShaferCond (ν : Set Ω → ℝ) (A H : Set Ω) : ℝ :=
  (ν ((A ∩ H) ∪ Hᶜ) - ν Hᶜ) / (1 - ν Hᶜ)
theorem dempsterShaferCond_def (ν : Set Ω → ℝ) (A H : Set Ω) :
    dempsterShaferCond ν A H = (ν ((A ∩ H) ∪ Hᶜ) - ν Hᶜ) / (1 - ν Hᶜ) := by rfl
/-- Boolean identity `(A ∩ Bᶜ) ∪ B = A ∪ B` for weak-complementation Dempster–Shafer updating. -/
theorem inter_compl_union_self (A B : Set Ω) : (A ∩ Bᶜ) ∪ B = A ∪ B := by
  ext x; by_cases hx : x ∈ B <;> simp [hx]
/-- Replacing $H$ by $(\psi H)^c$ in `dempsterShaferCond` gives
$(\nu(A \cup \psi H) - \nu(\psi H)) / (1 - \nu(\psi H))$. -/
theorem dempsterShaferCond_compl_apply (ν : Set Ω → ℝ) (ψ : Set Ω → Set Ω) (A H : Set Ω) :
    dempsterShaferCond ν A (ψ H)ᶜ = (ν (A ∪ ψ H) - ν (ψ H)) / (1 - ν (ψ H)) := by
  rw [dempsterShaferCond_def, compl_compl, inter_compl_union_self]

/-- Candidate zero-width ratio interval $[Q_l(A \cap H) / Q_l(H), Q_r(A \cap H) / Q_l(H)]$. -/
noncomputable def zeroWidthRatioCondProb (Q : Set Ω → NonemptyInterval ℝ)
    (A H : Set Ω) : NonemptyInterval ℝ :=
  ⟨((Q (A ∩ H)).fst / (Q H).fst, max ((Q (A ∩ H)).fst / (Q H).fst) ((Q (A ∩ H)).snd / (Q H).fst)),
    le_max_left _ _⟩
theorem zeroWidthRatioCondProb_def (Q : Set Ω → NonemptyInterval ℝ) (A H : Set Ω) :
    zeroWidthRatioCondProb Q A H = ⟨((Q (A ∩ H)).fst / (Q H).fst,
      max ((Q (A ∩ H)).fst / (Q H).fst) ((Q (A ∩ H)).snd / (Q H).fst)), le_max_left _ _⟩ := by rfl
@[simp, grind =] theorem zeroWidthRatioCondProb_fst (Q : Set Ω → NonemptyInterval ℝ)
    (A H : Set Ω) : (zeroWidthRatioCondProb Q A H).fst = (Q (A ∩ H)).fst / (Q H).fst := by rfl
/-- Whenever $0 \le Q_l(H)$, `(zeroWidthRatioCondProb Q A H).snd = Q_r(A ∩ H) / Q_l(H)`. -/
theorem zeroWidthRatioCondProb_snd (Q : Set Ω → NonemptyInterval ℝ) (A : Set Ω)
    {H : Set Ω} (hH : 0 ≤ (Q H).fst) :
    (zeroWidthRatioCondProb Q A H).snd = (Q (A ∩ H)).snd / (Q H).fst := by
  change max _ _ = _; exact max_eq_right (div_le_div_of_nonneg_right (Q (A ∩ H)).fst_le_snd hH)

end PlainDefinitions

/-! ### 2. Updated measure, uncertainty-family conditioning, and weak complementation -/

section MeasurableConditioning
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma measurable_indicator_one {A : Set Ω} (hA : MeasurableSet A) :
    Measurable (A.indicator (1 : Ω → ℝ)) := (measurable_const : Measurable (1 : Ω → ℝ)).indicator hA
private lemma integrable_indicator_one_fn (P : Measure Ω) [IsFiniteMeasure P] {A : Set Ω}
    (hA : MeasurableSet A) : Integrable (A.indicator (1 : Ω → ℝ)) P :=
  (integrable_const (1 : ℝ)).indicator hA

namespace IsNonIncreasingUncertaintyFamily
variable {Y : Set Ω → Ω → ℝ}
/-- On a measurable event $H$, `updatedDensity Y H` equals $1$ at every point of $H$. -/
theorem updatedDensity_eq_one_of_mem (hY : IsNonIncreasingUncertaintyFamily Y) {H : Set Ω}
    (hH : MeasurableSet H) {ω : Ω} (hω : ω ∈ H) : updatedDensity Y H ω = 1 := by
  rw [updatedDensity_of_mem Y hω, hY.eq_zero_of_mem hH hω, add_zero]
/-- Measurability of `updatedDensity Y H` for a measurable event $H$. -/
theorem measurable_updatedDensity (hY : IsNonIncreasingUncertaintyFamily Y) {H : Set Ω}
    (hH : MeasurableSet H) : Measurable (updatedDensity Y H) :=
  (measurable_indicator_one hH).add (hY.measurable hH)
/-- Pointwise `[0, 1]` bounds for `updatedDensity Y H` on a measurable event $H$. -/
theorem updatedDensity_mem_Icc (hY : IsNonIncreasingUncertaintyFamily Y) {H : Set Ω}
    (hH : MeasurableSet H) (ω : Ω) : updatedDensity Y H ω ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hω : ω ∈ H
  · rw [hY.updatedDensity_eq_one_of_mem hH hω]; exact ⟨zero_le_one, le_rfl⟩
  · rw [updatedDensity_of_notMem Y hω]; exact hY.mem_Icc hH ω
/-- Nonnegativity of `updatedDensity Y H` for a measurable event $H$. -/
theorem updatedDensity_nonneg (hY : IsNonIncreasingUncertaintyFamily Y) {H : Set Ω}
    (hH : MeasurableSet H) (ω : Ω) : 0 ≤ updatedDensity Y H ω := (hY.updatedDensity_mem_Icc hH ω).1
/-- Upper bound `updatedDensity Y H ω ≤ 1` for a measurable event $H$. -/
theorem updatedDensity_le_one (hY : IsNonIncreasingUncertaintyFamily Y) {H : Set Ω}
    (hH : MeasurableSet H) (ω : Ω) : updatedDensity Y H ω ≤ 1 := (hY.updatedDensity_mem_Icc hH ω).2
/-- Bochner integrability of `updatedDensity Y H` under any finite measure $P$. -/
theorem integrable_updatedDensity (hY : IsNonIncreasingUncertaintyFamily Y) (P : Measure Ω)
    [IsFiniteMeasure P] {H : Set Ω} (hH : MeasurableSet H) : Integrable (updatedDensity Y H) P :=
  (integrable_indicator_one_fn P hH).add (hY.integrable P hH)
end IsNonIncreasingUncertaintyFamily

private lemma integrable_mul_updatedDensity (P : Measure Ω) [IsFiniteMeasure P]
    {Y : Set Ω → Ω → ℝ} (hY : IsNonIncreasingUncertaintyFamily Y) {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) {H : Set Ω} (hH : MeasurableSet H) :
    Integrable (fun ω ↦ f ω * updatedDensity Y H ω) P := by
  refine (integrable_const (1 : ℝ)).mono'
    (hf.mul (hY.measurable_updatedDensity hH)).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (mul_nonneg (hb ω).1 (hY.updatedDensity_nonneg hH ω))]
  exact (mul_le_of_le_one_right (hb ω).1 (hY.updatedDensity_le_one hH ω)).trans (hb ω).2

/-- Under a finite measure $P$, `∫ updatedDensity Y H ∂P = P.real H + ∫ Y H ∂P`. -/
theorem integral_updatedDensity (P : Measure Ω) [IsFiniteMeasure P] {Y : Set Ω → Ω → ℝ}
    (hY : IsNonIncreasingUncertaintyFamily Y) {H : Set Ω} (hH : MeasurableSet H) :
    ∫ ω, updatedDensity Y H ω ∂P = P.real H + ∫ ω, Y H ω ∂P := by
  change ∫ ω, H.indicator (1 : Ω → ℝ) ω + Y H ω ∂P = P.real H + ∫ ω, Y H ω ∂P
  rw [integral_add (integrable_indicator_one_fn P hH) (hY.integrable P hH),
    integral_indicator_one hH]

/-- For a non-increasing uncertainty family $Y$ and measurable $H$, $P_{\mathcal{Y}}(H) \neq [0, 0]$
iff $0 < P(H) + \int Y_H \, \mathrm{d}P$. -/
theorem intervalProbOfFamily_ne_pure_zero_iff (P : Measure Ω) {Y : Set Ω → Ω → ℝ}
    (hY : IsNonIncreasingUncertaintyFamily Y) {H : Set Ω} (hH : MeasurableSet H) :
    intervalProbOfFamily P Y H ≠ NonemptyInterval.pure 0 ↔ 0 < P.real H + ∫ ω, Y H ω ∂P := by
  have h0_fst : (0 : ℝ) ≤ P.real H := measureReal_nonneg
  have h0_int : (0 : ℝ) ≤ ∫ ω, Y H ω ∂P := integral_nonneg (hY.nonneg hH)
  rw [ne_eq, NonemptyInterval.ext_iff, Prod.ext_iff]
  simp only [intervalProbOfFamily_fst, intervalProbOfFamily_snd P hY hH,
    NonemptyInterval.pure_fst, NonemptyInterval.pure_snd]
  exact ⟨fun hne ↦ by by_contra hle; exact hne ⟨by linarith, by linarith⟩,
    fun hpos ⟨_, hsnd⟩ ↦ by linarith⟩

/-- Conditional interval probability of $A$ given $H$ relative to $P_{\mathcal{Y}}$. -/
noncomputable def condIntervalProbOfFamily (P : Measure Ω) (Y : Set Ω → Ω → ℝ)
    (A H : Set Ω) : NonemptyInterval ℝ :=
  ⟨((∫ ω, A.indicator 1 ω * updatedDensity Y H ω ∂P) / (intervalProbOfFamily P Y H).snd,
      max ((∫ ω, A.indicator 1 ω * updatedDensity Y H ω ∂P) / (intervalProbOfFamily P Y H).snd)
        ((∫ ω, updatedDensity Y A ω * updatedDensity Y H ω ∂P) /
          (intervalProbOfFamily P Y H).snd)), le_max_left _ _⟩
theorem condIntervalProbOfFamily_def (P : Measure Ω) (Y : Set Ω → Ω → ℝ) (A H : Set Ω) :
    condIntervalProbOfFamily P Y A H =
      ⟨((∫ ω, A.indicator 1 ω * updatedDensity Y H ω ∂P) / (intervalProbOfFamily P Y H).snd,
          max ((∫ ω, A.indicator 1 ω * updatedDensity Y H ω ∂P) / (intervalProbOfFamily P Y H).snd)
            ((∫ ω, updatedDensity Y A ω * updatedDensity Y H ω ∂P) /
              (intervalProbOfFamily P Y H).snd)), le_max_left _ _⟩ := by rfl
@[simp, grind =] theorem condIntervalProbOfFamily_fst (P : Measure Ω) (Y : Set Ω → Ω → ℝ)
    (A H : Set Ω) : (condIntervalProbOfFamily P Y A H).fst =
      (∫ ω, A.indicator 1 ω * updatedDensity Y H ω ∂P) / (intervalProbOfFamily P Y H).snd := by rfl

/-- Right endpoint of `condIntervalProbOfFamily P Y A H` for measurable events $A$ and $H$. -/
theorem condIntervalProbOfFamily_snd (P : Measure Ω) [IsFiniteMeasure P] {Y : Set Ω → Ω → ℝ}
    (hY : IsNonIncreasingUncertaintyFamily Y) {A H : Set Ω}
    (hA : MeasurableSet A) (hH : MeasurableSet H) : (condIntervalProbOfFamily P Y A H).snd =
      (∫ ω, updatedDensity Y A ω * updatedDensity Y H ω ∂P) / (P.real H + ∫ ω, Y H ω ∂P) := by
  change max _ _ = _; rw [intervalProbOfFamily_snd P hY hH]
  refine max_eq_right (div_le_div_of_nonneg_right (integral_mono
    (integrable_mul_updatedDensity P hY (measurable_indicator_one hA) (indicator_one_mem_Icc A) hH)
    (integrable_mul_updatedDensity P hY (hY.measurable_updatedDensity hA)
      (hY.updatedDensity_mem_Icc hA) hH) fun ω ↦ mul_le_mul_of_nonneg_right
        (updatedDensity_def Y A ω ▸ le_add_of_nonneg_right (hY.nonneg hA ω))
        (hY.updatedDensity_nonneg hH ω))
    (add_nonneg measureReal_nonneg (integral_nonneg (hY.nonneg hH))))

/-- Width of `condIntervalProbOfFamily P Y A H` for measurable events $A$ and $H$. -/
theorem condIntervalProbOfFamily_length (P : Measure Ω) [IsFiniteMeasure P] {Y : Set Ω → Ω → ℝ}
    (hY : IsNonIncreasingUncertaintyFamily Y) {A H : Set Ω}
    (hA : MeasurableSet A) (hH : MeasurableSet H) : (condIntervalProbOfFamily P Y A H).length =
      (∫ ω, Y A ω * updatedDensity Y H ω ∂P) / (P.real H + ∫ ω, Y H ω ∂P) := by
  rw [NonemptyInterval.length, condIntervalProbOfFamily_snd P hY hA hH,
    condIntervalProbOfFamily_fst, intervalProbOfFamily_snd P hY hH, ← sub_div, ← integral_sub
      (integrable_mul_updatedDensity P hY (hY.measurable_updatedDensity hA)
        (hY.updatedDensity_mem_Icc hA) hH)
      (integrable_mul_updatedDensity P hY (measurable_indicator_one hA)
        (indicator_one_mem_Icc A) hH)]
  congr 2 with ω; rw [updatedDensity_def]; ring

/-- Updated measure obtained from $P$ by weighting with `updatedDensity Y H` and normalizing. -/
noncomputable def updatedMeasure (P : Measure Ω) (Y : Set Ω → Ω → ℝ) (H : Set Ω) : Measure Ω :=
  (∫⁻ ω, ENNReal.ofReal (updatedDensity Y H ω) ∂P)⁻¹ •
    P.withDensity (fun ω ↦ ENNReal.ofReal (updatedDensity Y H ω))
theorem updatedMeasure_def (P : Measure Ω) (Y : Set Ω → Ω → ℝ) (H : Set Ω) :
    updatedMeasure P Y H = (∫⁻ ω, ENNReal.ofReal (updatedDensity Y H ω) ∂P)⁻¹ •
      P.withDensity (fun ω ↦ ENNReal.ofReal (updatedDensity Y H ω)) := by rfl
private lemma lintegral_ofReal_updatedDensity (P : Measure Ω) [IsFiniteMeasure P]
    {Y : Set Ω → Ω → ℝ} (hY : IsNonIncreasingUncertaintyFamily Y) {H : Set Ω}
    (hH : MeasurableSet H) : ∫⁻ ω, ENNReal.ofReal (updatedDensity Y H ω) ∂P =
      ENNReal.ofReal (P.real H + ∫ ω, Y H ω ∂P) := by
  rw [← integral_updatedDensity P hY hH,
    ofReal_integral_eq_lintegral_ofReal (hY.integrable_updatedDensity P hH)
      (Filter.Eventually.of_forall (hY.updatedDensity_nonneg hH))]

/-- `updatedMeasure P Y H` is a probability measure when $P$ is finite and
$P_{\mathcal{Y}}(H) \neq [0, 0]$. -/
theorem isProbabilityMeasure_updatedMeasure {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Set Ω → Ω → ℝ} (hY : IsNonIncreasingUncertaintyFamily Y) {H : Set Ω}
    (hH : MeasurableSet H) (hne : intervalProbOfFamily P Y H ≠ NonemptyInterval.pure 0) :
    IsProbabilityMeasure (updatedMeasure P Y H) := by
  have hpos := (intervalProbOfFamily_ne_pure_zero_iff P hY hH).mp hne
  refine ⟨?_⟩; rw [updatedMeasure_def, smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_eq_mul, lintegral_ofReal_updatedDensity P hY hH]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

/-- Conditioning $P_{\mathcal{Y}}$ on $H$ coincides on measurable $A$ with evaluating
`intervalProbOfFamily` under `updatedMeasure P Y H`. -/
theorem condIntervalProbOfFamily_eq_intervalProbOfFamily_updatedMeasure {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Set Ω → Ω → ℝ} (hY : IsNonIncreasingUncertaintyFamily Y)
    {A H : Set Ω} (hA : MeasurableSet A) (hH : MeasurableSet H)
    (hne : intervalProbOfFamily P Y H ≠ NonemptyInterval.pure 0) :
    condIntervalProbOfFamily P Y A H = intervalProbOfFamily (updatedMeasure P Y H) Y A := by
  have := isProbabilityMeasure_updatedMeasure hY hH hne
  let c : ℝ := P.real H + ∫ ω, Y H ω ∂P
  have hc : 0 < c := (intervalProbOfFamily_ne_pure_zero_iff P hY hH).mp hne
  have hupd_eq : updatedMeasure P Y H = (Real.toNNReal c⁻¹) •
      P.withDensity (fun ω ↦ ENNReal.ofReal (updatedDensity Y H ω)) := by
    rw [updatedMeasure_def, lintegral_ofReal_updatedDensity P hY hH, ← ENNReal.ofReal_inv_of_pos hc]
    rfl
  have hint_wd (g : Ω → ℝ) :
      ∫ ω, g ω ∂(updatedMeasure P Y H) = (∫ ω, g ω * updatedDensity Y H ω ∂P) / c := by
    rw [hupd_eq, integral_smul_nnreal_measure, integral_withDensity_eq_integral_toReal_smul
      (hY.measurable_updatedDensity hH).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), NNReal.smul_def,
      Real.coe_toNNReal c⁻¹ (inv_nonneg.mpr hc.le), smul_eq_mul, div_eq_inv_mul]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hY.updatedDensity_nonneg hH ω), mul_comm]
  have hreal_A : (updatedMeasure P Y H).real A =
      (∫ ω, A.indicator (1 : Ω → ℝ) ω * updatedDensity Y H ω ∂P) / c := by
    rw [← integral_indicator_one (μ := updatedMeasure P Y H) hA, hint_wd]
  ext : 1; refine Prod.ext ?_ ?_
  · rw [condIntervalProbOfFamily_fst, intervalProbOfFamily_snd P hY hH, intervalProbOfFamily_fst,
      hreal_A]
  · rw [condIntervalProbOfFamily_snd P hY hA hH, intervalProbOfFamily_snd _ hY hA, hreal_A,
      hint_wd, ← add_div, ← integral_add
        (integrable_mul_updatedDensity P hY (measurable_indicator_one hA)
          (indicator_one_mem_Icc A) hH)
        (integrable_mul_updatedDensity P hY (hY.measurable hA) (hY.mem_Icc hA) hH)]
    dsimp only [c]; congr 2 with ω; rw [updatedDensity_def]; ring

/-- Updating rule closure: `fun A ↦ condIntervalProbOfFamily P Y A H` is an interval probability
measure when $P_{\mathcal{Y}}(H) \neq [0, 0]$. -/
theorem isIntervalProbMeasure_condIntervalProbOfFamily {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Set Ω → Ω → ℝ} (hY : IsNonIncreasingUncertaintyFamily Y) {H : Set Ω}
    (hH : MeasurableSet H) (hne : intervalProbOfFamily P Y H ≠ NonemptyInterval.pure 0) :
    IsIntervalProbMeasure (fun A ↦ condIntervalProbOfFamily P Y A H) := by
  have hprob := isProbabilityMeasure_updatedMeasure hY hH hne
  have hI := isIntervalProbMeasure_intervalProbOfFamily (P := updatedMeasure P Y H) hY
  refine isIntervalProbMeasure_iff.mpr
    ⟨fun A hA ↦ ?_, ⟨updatedMeasure P Y H, hprob, fun A hA ↦ ?_⟩, fun A B hA hB hAB ↦ ?_⟩
  · rw [condIntervalProbOfFamily_eq_intervalProbOfFamily_updatedMeasure hY hA hH hne]
    exact ⟨hI.fst_nonneg hA, hI.snd_le_one hA⟩
  · rw [condIntervalProbOfFamily_eq_intervalProbOfFamily_updatedMeasure hY hA hH hne,
      intervalProbOfFamily_fst]
  · rw [condIntervalProbOfFamily_eq_intervalProbOfFamily_updatedMeasure hY hA hH hne,
      condIntervalProbOfFamily_eq_intervalProbOfFamily_updatedMeasure hY hB hH hne]
    exact hI.length_antitone hA hB hAB

/-- The left-endpoint measure of `fun A ↦ condIntervalProbOfFamily P Y A H` is
`updatedMeasure P Y H`. -/
theorem leftMeasure_condIntervalProbOfFamily {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Set Ω → Ω → ℝ} (hY : IsNonIncreasingUncertaintyFamily Y) {H : Set Ω}
    (hH : MeasurableSet H) (hne : intervalProbOfFamily P Y H ≠ NonemptyInterval.pure 0) :
    (isIntervalProbMeasure_condIntervalProbOfFamily hY hH hne).leftMeasure =
      updatedMeasure P Y H := by
  have := isProbabilityMeasure_updatedMeasure hY hH hne
  refine IsIntervalProbMeasure.leftMeasure_eq_of_real _ fun A hA ↦ ?_
  rw [condIntervalProbOfFamily_eq_intervalProbOfFamily_updatedMeasure hY hA hH hne,
    intervalProbOfFamily_fst]

/-- Unadjusted conditional interval expression with left numerator $P(A \cap H)$. -/
noncomputable def literalEq19CondProb (P : Measure Ω) (Y : Set Ω → Ω → ℝ)
    (A H : Set Ω) : NonemptyInterval ℝ :=
  ⟨(P.real (A ∩ H) / (intervalProbOfFamily P Y H).snd,
      max (P.real (A ∩ H) / (intervalProbOfFamily P Y H).snd)
        ((∫ ω, updatedDensity Y A ω * updatedDensity Y H ω ∂P) /
          (intervalProbOfFamily P Y H).snd)), le_max_left _ _⟩
theorem literalEq19CondProb_def (P : Measure Ω) (Y : Set Ω → Ω → ℝ) (A H : Set Ω) :
    literalEq19CondProb P Y A H = ⟨(P.real (A ∩ H) / (intervalProbOfFamily P Y H).snd,
      max (P.real (A ∩ H) / (intervalProbOfFamily P Y H).snd)
        ((∫ ω, updatedDensity Y A ω * updatedDensity Y H ω ∂P) /
          (intervalProbOfFamily P Y H).snd)), le_max_left _ _⟩ := by rfl
@[simp, grind =] theorem literalEq19CondProb_fst (P : Measure Ω) (Y : Set Ω → Ω → ℝ)
    (A H : Set Ω) :
    (literalEq19CondProb P Y A H).fst = P.real (A ∩ H) / (intervalProbOfFamily P Y H).snd := by rfl

private lemma integral_indicator_mul_updatedDensity (P : Measure Ω) [IsFiniteMeasure P]
    {Y : Set Ω → Ω → ℝ} (hY : IsNonIncreasingUncertaintyFamily Y) {A H : Set Ω}
    (hA : MeasurableSet A) (hH : MeasurableSet H) :
    ∫ ω, A.indicator 1 ω * updatedDensity Y H ω ∂P = P.real (A ∩ H) + ∫ ω in A, Y H ω ∂P := by
  have hsplit : (fun ω ↦ A.indicator (1 : Ω → ℝ) ω * updatedDensity Y H ω) =
      fun ω ↦ (A ∩ H).indicator (1 : Ω → ℝ) ω + A.indicator (Y H) ω := by
    ext ω; by_cases hωA : ω ∈ A <;> by_cases hωH : ω ∈ H <;> simp [hωA, hωH]
  rw [hsplit, integral_add (integrable_indicator_one_fn P (hA.inter hH))
      ((hY.integrable P hH).indicator hA), integral_indicator_one (hA.inter hH),
    integral_indicator hA]

/-- Right endpoint of `literalEq19CondProb P Y A H`, matching `condIntervalProbOfFamily_snd`. -/
theorem literalEq19CondProb_snd (P : Measure Ω) [IsFiniteMeasure P] {Y : Set Ω → Ω → ℝ}
    (hY : IsNonIncreasingUncertaintyFamily Y) {A H : Set Ω}
    (hA : MeasurableSet A) (hH : MeasurableSet H) :
    (literalEq19CondProb P Y A H).snd = (condIntervalProbOfFamily P Y A H).snd := by
  change max _ _ = _; rw [intervalProbOfFamily_snd P hY hH, condIntervalProbOfFamily_snd P hY hA hH]
  refine max_eq_right ((le_trans ?_ (condIntervalProbOfFamily P Y A H).fst_le_snd).trans_eq
    (condIntervalProbOfFamily_snd P hY hA hH))
  rw [condIntervalProbOfFamily_fst, intervalProbOfFamily_snd P hY hH,
    integral_indicator_mul_updatedDensity P hY hA hH]
  exact div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (setIntegral_nonneg hA fun ω _ ↦ hY.nonneg hH ω))
    (add_nonneg measureReal_nonneg (integral_nonneg (hY.nonneg hH)))

/-- `literalEq19CondProb P Y A H` agrees with `condIntervalProbOfFamily P Y A H` iff
$\int_A Y_H \, \mathrm{d}P = 0$. -/
theorem literalEq19CondProb_eq_condIntervalProbOfFamily_iff (P : Measure Ω) [IsFiniteMeasure P]
    {Y : Set Ω → Ω → ℝ} (hY : IsNonIncreasingUncertaintyFamily Y) {A H : Set Ω}
    (hA : MeasurableSet A) (hH : MeasurableSet H) :
    literalEq19CondProb P Y A H = condIntervalProbOfFamily P Y A H ↔ ∫ ω in A, Y H ω ∂P = 0 := by
  rw [NonemptyInterval.ext_iff, Prod.ext_iff, literalEq19CondProb_snd P hY hA hH, and_iff_left rfl,
    literalEq19CondProb_fst, condIntervalProbOfFamily_fst, intervalProbOfFamily_snd P hY hH,
    integral_indicator_mul_updatedDensity P hY hA hH]
  let d := P.real H + ∫ ω, Y H ω ∂P
  change P.real (A ∩ H) / d = (P.real (A ∩ H) + ∫ ω in A, Y H ω ∂P) / d ↔ _
  by_cases hd : d = 0
  · have hint0 : ∫ ω, Y H ω ∂P = 0 := le_antisymm
      (by linarith [measureReal_nonneg (μ := P) (s := H)]) (integral_nonneg (hY.nonneg hH))
    have hset0 : ∫ ω in A, Y H ω ∂P = 0 := le_antisymm
      ((setIntegral_le_integral (hY.integrable P hH)
        (Filter.Eventually.of_forall (hY.nonneg hH))).trans_eq hint0)
      (setIntegral_nonneg hA fun ω _ ↦ hY.nonneg hH ω)
    simp [hd, hset0]
  · rw [div_left_inj₀ hd]; exact ⟨fun h ↦ by linarith, fun h ↦ by rw [h, add_zero]⟩

/-- Whenever $A \subseteq H$, `literalEq19CondProb` agrees with `condIntervalProbOfFamily`. -/
theorem literalEq19CondProb_eq_of_subset (P : Measure Ω) [IsFiniteMeasure P] {Y : Set Ω → Ω → ℝ}
    (hY : IsNonIncreasingUncertaintyFamily Y) {A H : Set Ω} (hA : MeasurableSet A)
    (hH : MeasurableSet H) (hAH : A ⊆ H) :
    literalEq19CondProb P Y A H = condIntervalProbOfFamily P Y A H :=
  (literalEq19CondProb_eq_condIntervalProbOfFamily_iff P hY hA hH).mpr
    (setIntegral_eq_zero_of_forall_eq_zero fun _ hω ↦ hY.eq_zero_of_mem hH (hAH hω))
/-- Whenever $\int Y_H \, \mathrm{d}P = 0$, `literalEq19CondProb` agrees with
`condIntervalProbOfFamily`. -/
theorem literalEq19CondProb_eq_of_integral_eq_zero (P : Measure Ω) [IsFiniteMeasure P]
    {Y : Set Ω → Ω → ℝ} (hY : IsNonIncreasingUncertaintyFamily Y) {A H : Set Ω}
    (hA : MeasurableSet A) (hH : MeasurableSet H) (h0 : ∫ ω, Y H ω ∂P = 0) :
    literalEq19CondProb P Y A H = condIntervalProbOfFamily P Y A H :=
  (literalEq19CondProb_eq_condIntervalProbOfFamily_iff P hY hA hH).mpr
    (le_antisymm ((setIntegral_le_integral (hY.integrable P hH)
      (Filter.Eventually.of_forall (hY.nonneg hH))).trans_eq h0)
      (setIntegral_nonneg hA fun ω _ ↦ hY.nonneg hH ω))

private lemma cond_real_apply (P : Measure Ω) {s : Set Ω} (hs : MeasurableSet s) (t : Set Ω) :
    (P[|s]).real t = P.real (t ∩ s) / P.real s := by
  rw [Measure.real, cond_apply hs, Set.inter_comm, ← ENNReal.div_eq_inv_mul, ENNReal.toReal_div,
    Measure.real, Measure.real]

/-- Conditional interval probability of $A$ given $H$ under a weak complementation $\psi$. -/
noncomputable def condIntervalProbOfWeakCompl (P : Measure Ω) (ψ : Set Ω → Set Ω)
    (A H : Set Ω) : NonemptyInterval ℝ :=
  ⟨((P[|(ψ H)ᶜ]).real A, max ((P[|(ψ H)ᶜ]).real A) ((P[|(ψ H)ᶜ]).real (ψ A)ᶜ)), le_max_left _ _⟩
theorem condIntervalProbOfWeakCompl_def (P : Measure Ω) (ψ : Set Ω → Set Ω) (A H : Set Ω) :
    condIntervalProbOfWeakCompl P ψ A H = ⟨((P[|(ψ H)ᶜ]).real A,
      max ((P[|(ψ H)ᶜ]).real A) ((P[|(ψ H)ᶜ]).real (ψ A)ᶜ)), le_max_left _ _⟩ := by rfl
@[simp, grind =] theorem condIntervalProbOfWeakCompl_fst (P : Measure Ω) (ψ : Set Ω → Set Ω)
    (A H : Set Ω) : (condIntervalProbOfWeakCompl P ψ A H).fst = (P[|(ψ H)ᶜ]).real A := by rfl

/-- Right endpoint of `condIntervalProbOfWeakCompl P ψ A H` for measurable $A$. -/
theorem condIntervalProbOfWeakCompl_snd (P : Measure Ω) {ψ : Set Ω → Set Ω}
    (hψ : IsWeakComplementation (measurableBooleanSubalgebra Ω) ψ) {A : Set Ω}
    (hA : MeasurableSet A) (H : Set Ω) :
    (condIntervalProbOfWeakCompl P ψ A H).snd = (P[|(ψ H)ᶜ]).real (ψ A)ᶜ := by
  change max _ _ = _; exact max_eq_right (measureReal_mono
    (Set.subset_compl_comm.mp (hψ.subset_compl (mem_measurableBooleanSubalgebra.mpr hA))))
/-- Width of `condIntervalProbOfWeakCompl P ψ A H` for measurable $A$. -/
theorem condIntervalProbOfWeakCompl_length (P : Measure Ω) {ψ : Set Ω → Set Ω}
    (hψ : IsWeakComplementation (measurableBooleanSubalgebra Ω) ψ) {A : Set Ω}
    (hA : MeasurableSet A) (H : Set Ω) :
    (condIntervalProbOfWeakCompl P ψ A H).length = (P[|(ψ H)ᶜ]).real (uncertainSet ψ A) := by
  have hA' := mem_measurableBooleanSubalgebra.mpr hA
  rw [NonemptyInterval.length, condIntervalProbOfWeakCompl_snd P hψ hA H,
    condIntervalProbOfWeakCompl_fst, compl_apply_eq_union_uncertainSet hψ hA',
    measureReal_union (disjoint_self_uncertainSet ψ A)
      (mem_measurableBooleanSubalgebra.mp (hψ.uncertainSet_mem hA')), add_sub_cancel_left]
/-- On measurable $A$, `condIntervalProbOfWeakCompl P ψ A H` equals
`intervalProbOfWeakCompl P[|(ψ H)ᶜ] ψ A`. -/
theorem condIntervalProbOfWeakCompl_eq_intervalProbOfWeakCompl_cond (P : Measure Ω)
    {ψ : Set Ω → Set Ω} (hψ : IsWeakComplementation (measurableBooleanSubalgebra Ω) ψ)
    {A : Set Ω} (hA : MeasurableSet A) (H : Set Ω) :
    condIntervalProbOfWeakCompl P ψ A H = intervalProbOfWeakCompl (P[|(ψ H)ᶜ]) ψ A := by
  have hA' := mem_measurableBooleanSubalgebra.mpr hA
  ext : 1; refine Prod.ext (by simp) ?_
  rw [condIntervalProbOfWeakCompl_snd P hψ hA H, intervalProbOfWeakCompl_snd,
    compl_apply_eq_union_uncertainSet hψ hA', measureReal_union (disjoint_self_uncertainSet ψ A)
      (mem_measurableBooleanSubalgebra.mp (hψ.uncertainSet_mem hA'))]

/-- Under a finite measure $P$, $P_\psi(H) \neq [0, 0]$ for measurable $H$ iff
$P((\psi H)^c) \neq 0$. -/
theorem intervalProbOfWeakCompl_ne_pure_zero_iff (P : Measure Ω) [IsFiniteMeasure P]
    {ψ : Set Ω → Set Ω} (hψ : IsWeakComplementation (measurableBooleanSubalgebra Ω) ψ)
    {H : Set Ω} (hH : MeasurableSet H) :
    intervalProbOfWeakCompl P ψ H ≠ NonemptyInterval.pure 0 ↔ P (ψ H)ᶜ ≠ 0 := by
  rw [ne_eq, NonemptyInterval.ext_iff, Prod.ext_iff,
    intervalProbOfWeakCompl_snd_eq_fst_compl_apply P hψ hH]
  simp only [intervalProbOfWeakCompl_fst, NonemptyInterval.pure_fst, NonemptyInterval.pure_snd,
    not_iff_not]
  have hle : P.real H ≤ P.real (ψ H)ᶜ := measureReal_mono
    (Set.subset_compl_comm.mp (hψ.subset_compl (mem_measurableBooleanSubalgebra.mpr hH)))
  exact ⟨fun ⟨_, h⟩ ↦ (measureReal_eq_zero_iff).mp h, fun h ↦ by
    have hr := (measureReal_eq_zero_iff (μ := P)).mpr h
    exact ⟨le_antisymm (hle.trans_eq hr) measureReal_nonneg, hr⟩⟩

/-- For a weak complementation $\psi$ and measurable $H$, `updatedDensity` of
`weakComplUncertaintyFamily ψ` on $H$ is $\mathbf{1}_{(\psi H)^c}$. -/
theorem updatedDensity_weakComplUncertaintyFamily {ψ : Set Ω → Set Ω}
    (hψ : IsWeakComplementation (measurableBooleanSubalgebra Ω) ψ) {H : Set Ω}
    (hH : MeasurableSet H) :
    updatedDensity (weakComplUncertaintyFamily ψ) H = ((ψ H)ᶜ).indicator 1 := by
  ext ω; rw [updatedDensity_def, weakComplUncertaintyFamily_def,
    compl_apply_eq_union_uncertainSet hψ (mem_measurableBooleanSubalgebra.mpr hH)]
  exact (congrFun (Set.indicator_union_of_disjoint (disjoint_self_uncertainSet ψ H) 1) ω).symm
/-- `updatedMeasure` of `weakComplUncertaintyFamily ψ` on measurable $H$ equals `P[|(ψ H)ᶜ]`. -/
theorem updatedMeasure_weakComplUncertaintyFamily (P : Measure Ω) {ψ : Set Ω → Set Ω}
    (hψ : IsWeakComplementation (measurableBooleanSubalgebra Ω) ψ) {H : Set Ω}
    (hH : MeasurableSet H) : updatedMeasure P (weakComplUncertaintyFamily ψ) H = P[|(ψ H)ᶜ] := by
  have hψHc :=
    (mem_measurableBooleanSubalgebra.mp (hψ.mem (mem_measurableBooleanSubalgebra.mpr hH))).compl
  have hfn : (fun ω ↦ ENNReal.ofReal (updatedDensity (weakComplUncertaintyFamily ψ) H ω)) =
      ((ψ H)ᶜ).indicator 1 := by
    rw [updatedDensity_weakComplUncertaintyFamily hψ hH]
    ext ω; by_cases hω : ω ∈ (ψ H)ᶜ <;> simp [hω]
  rw [updatedMeasure_def, hfn, lintegral_indicator_one hψHc, withDensity_indicator_one hψHc]; rfl
/-- Bridge identifying `condIntervalProbOfFamily` on `weakComplUncertaintyFamily ψ` with
`condIntervalProbOfWeakCompl P ψ A H` when $P((\psi H)^c) \neq 0$. -/
theorem condIntervalProbOfFamily_weakComplUncertaintyFamily (P : Measure Ω) [IsFiniteMeasure P]
    {ψ : Set Ω → Set Ω} (hψ : IsWeakComplementation (measurableBooleanSubalgebra Ω) ψ)
    {A H : Set Ω} (hA : MeasurableSet A) (hH : MeasurableSet H) (hc : P (ψ H)ᶜ ≠ 0) :
    condIntervalProbOfFamily P (weakComplUncertaintyFamily ψ) A H =
      condIntervalProbOfWeakCompl P ψ A H := by
  have hY := isNonIncreasingUncertaintyFamily_weakComplUncertaintyFamily hψ
  have hne : intervalProbOfFamily P (weakComplUncertaintyFamily ψ) H ≠ NonemptyInterval.pure 0 := by
    rw [← intervalProbOfWeakCompl_eq_intervalProbOfFamily P hψ hH]
    exact (intervalProbOfWeakCompl_ne_pure_zero_iff P hψ hH).mpr hc
  rw [condIntervalProbOfFamily_eq_intervalProbOfFamily_updatedMeasure hY hA hH hne,
    updatedMeasure_weakComplUncertaintyFamily P hψ hH,
    ← intervalProbOfWeakCompl_eq_intervalProbOfFamily _ hψ hA,
    condIntervalProbOfWeakCompl_eq_intervalProbOfWeakCompl_cond P hψ hA H]

/-- `fun A ↦ condIntervalProbOfWeakCompl P ψ A H` is an interval probability measure when
$P((\psi H)^c) \neq 0$. -/
theorem isIntervalProbMeasure_condIntervalProbOfWeakCompl {P : Measure Ω} [IsFiniteMeasure P]
    {ψ : Set Ω → Set Ω} (hψ : IsWeakComplementation (measurableBooleanSubalgebra Ω) ψ)
    {H : Set Ω} (hc : P (ψ H)ᶜ ≠ 0) :
    IsIntervalProbMeasure (fun A ↦ condIntervalProbOfWeakCompl P ψ A H) := by
  have hprob : IsProbabilityMeasure (P[|(ψ H)ᶜ]) := cond_isProbabilityMeasure hc
  have hI := isIntervalProbMeasure_intervalProbOfWeakCompl (P := P[|(ψ H)ᶜ]) hψ
  refine isIntervalProbMeasure_iff.mpr
    ⟨fun A hA ↦ ?_, ⟨P[|(ψ H)ᶜ], hprob, fun _ _ ↦ rfl⟩, fun A B hA hB hAB ↦ ?_⟩
  · rw [condIntervalProbOfWeakCompl_eq_intervalProbOfWeakCompl_cond P hψ hA H]
    exact ⟨hI.fst_nonneg hA, hI.snd_le_one hA⟩
  · rw [condIntervalProbOfWeakCompl_eq_intervalProbOfWeakCompl_cond P hψ hA H,
      condIntervalProbOfWeakCompl_eq_intervalProbOfWeakCompl_cond P hψ hB H]
    exact hI.length_antitone hA hB hAB
/-- The left-endpoint measure of `fun A ↦ condIntervalProbOfWeakCompl P ψ A H` is `P[|(ψ H)ᶜ]`. -/
theorem leftMeasure_condIntervalProbOfWeakCompl {P : Measure Ω} [IsFiniteMeasure P]
    {ψ : Set Ω → Set Ω} (hψ : IsWeakComplementation (measurableBooleanSubalgebra Ω) ψ)
    {H : Set Ω} (hc : P (ψ H)ᶜ ≠ 0) :
    (isIntervalProbMeasure_condIntervalProbOfWeakCompl hψ hc).leftMeasure = P[|(ψ H)ᶜ] := by
  have := cond_isProbabilityMeasure hc
  exact IsIntervalProbMeasure.leftMeasure_eq_of_real _ fun _ _ ↦ rfl
/-- Duality rule: $P((\psi A)^c \mid (\psi H)^c) = 1 - P(\psi A \mid (\psi H)^c)$ equals
`(condIntervalProbOfWeakCompl P ψ A H).snd` when $P((\psi H)^c) \neq 0$. -/
theorem condIntervalProbOfWeakCompl_snd_eq_one_sub (P : Measure Ω) [IsFiniteMeasure P]
    {ψ : Set Ω → Set Ω} (hψ : IsWeakComplementation (measurableBooleanSubalgebra Ω) ψ)
    {A H : Set Ω} (hA : MeasurableSet A) (hc : P (ψ H)ᶜ ≠ 0) :
    (P[|(ψ H)ᶜ]).real (ψ A)ᶜ = 1 - (P[|(ψ H)ᶜ]).real (ψ A) ∧
      (condIntervalProbOfWeakCompl P ψ A H).snd = 1 - (P[|(ψ H)ᶜ]).real (ψ A) := by
  have := cond_isProbabilityMeasure hc
  have hcompl : (P[|(ψ H)ᶜ]).real (ψ A)ᶜ = 1 - (P[|(ψ H)ᶜ]).real (ψ A) := probReal_compl_eq_one_sub
    (mem_measurableBooleanSubalgebra.mp (hψ.mem (mem_measurableBooleanSubalgebra.mpr hA)))
  exact ⟨hcompl, (condIntervalProbOfWeakCompl_snd P hψ hA H).trans hcompl⟩

/-- Conditioning $\emptyset$ on $H$ yields $[0, 1]$ when $P((\psi_{\mathcal{Z}}(H))^c) \neq 0$. -/
theorem condIntervalProbOfWeakCompl_zCompl_empty (P : Measure Ω) [IsFiniteMeasure P]
    (mathcalZ : Set (Set Ω)) {H : Set Ω} (hc : P (zCompl mathcalZ H)ᶜ ≠ 0) :
    condIntervalProbOfWeakCompl P (zCompl mathcalZ) ∅ H = ⟨(0, 1), zero_le_one⟩ := by
  have := cond_isProbabilityMeasure hc
  ext : 1; refine Prod.ext (by simp) ?_; change max _ _ = 1; simp
/-- Conditioning `Set.univ` on $H$ yields $[1, 1]$ when $P((\psi_{\mathcal{Z}}(H))^c) \neq 0$. -/
theorem condIntervalProbOfWeakCompl_zCompl_univ (P : Measure Ω) [IsFiniteMeasure P]
    (mathcalZ : Set (Set Ω)) {H : Set Ω} (hc : P (zCompl mathcalZ H)ᶜ ≠ 0) :
    condIntervalProbOfWeakCompl P (zCompl mathcalZ) Set.univ H = NonemptyInterval.pure 1 := by
  have := cond_isProbabilityMeasure hc
  ext : 1; refine Prod.ext (by simp) ?_; change max _ _ = 1; simp
/-- Conditioning $(\psi H)^c$ on $H$ yields $[1, 1]$ when $P((\psi H)^c) \neq 0$. -/
theorem condIntervalProbOfWeakCompl_compl_apply (P : Measure Ω) [IsFiniteMeasure P]
    (ψ : Set Ω → Set Ω) {H : Set Ω} (hc : P (ψ H)ᶜ ≠ 0) :
    condIntervalProbOfWeakCompl P ψ (ψ H)ᶜ H = NonemptyInterval.pure 1 := by
  have hself : (P[|(ψ H)ᶜ]).real (ψ H)ᶜ = 1 := by
    rw [Measure.real, cond_apply_self hc (measure_ne_top P _), ENNReal.toReal_one]
  ext : 1; refine Prod.ext (by simp [hself]) ?_
  change max ((P[|(ψ H)ᶜ]).real (ψ H)ᶜ) _ = _; simp [hself]
/-- Self-conditioning identity: `condIntervalProbOfWeakCompl P ψ H H = [P(H) / (1 - P(ψ H)), 1]`. -/
theorem condIntervalProbOfWeakCompl_self (P : Measure Ω) [IsProbabilityMeasure P]
    {ψ : Set Ω → Set Ω} (hψ : IsWeakComplementation (measurableBooleanSubalgebra Ω) ψ)
    {H : Set Ω} (hH : MeasurableSet H) (hc : P (ψ H)ᶜ ≠ 0) : condIntervalProbOfWeakCompl P ψ H H =
      ⟨(P.real H / (1 - P.real (ψ H)), 1), by
        have hψH : MeasurableSet (ψ H) :=
          mem_measurableBooleanSubalgebra.mp (hψ.mem (mem_measurableBooleanSubalgebra.mpr hH))
        rw [← probReal_compl_eq_one_sub hψH]
        exact div_le_one_of_le₀ (measureReal_mono
          (Set.subset_compl_comm.mp (hψ.subset_compl (mem_measurableBooleanSubalgebra.mpr hH))))
          measureReal_nonneg⟩ := by
  have hψH := mem_measurableBooleanSubalgebra.mp (hψ.mem (mem_measurableBooleanSubalgebra.mpr hH))
  have hsub := Set.subset_compl_comm.mp (hψ.subset_compl (mem_measurableBooleanSubalgebra.mpr hH))
  ext : 1; refine Prod.ext ?_ ?_
  · rw [condIntervalProbOfWeakCompl_fst, cond_real_apply P hψH.compl H,
      Set.inter_eq_self_of_subset_left hsub, probReal_compl_eq_one_sub hψH]
  · rw [condIntervalProbOfWeakCompl_snd P hψ hH H, Measure.real,
      cond_apply_self hc (measure_ne_top P _), ENNReal.toReal_one]

/-- When $\psi H = H^c$, `condIntervalProbOfWeakCompl P ψ A H` equals
$[P(A \mid H), P(A \mid H) + P(A_\psi \mid H)]$. -/
theorem condIntervalProbOfWeakCompl_of_apply_eq_compl (P : Measure Ω) {ψ : Set Ω → Set Ω}
    (hψ : IsWeakComplementation (measurableBooleanSubalgebra Ω) ψ) {A H : Set Ω}
    (hA : MeasurableSet A) (hψH : ψ H = Hᶜ) : condIntervalProbOfWeakCompl P ψ A H =
      ⟨((P[|H]).real A, (P[|H]).real A + (P[|H]).real (uncertainSet ψ A)),
        le_add_of_nonneg_right measureReal_nonneg⟩ := by
  rw [condIntervalProbOfWeakCompl_eq_intervalProbOfWeakCompl_cond P hψ hA H, hψH, compl_compl,
    intervalProbOfWeakCompl_def]
/-- Left endpoint of `condIntervalProbOfWeakCompl P ψ A H` when $\psi H = H^c$. -/
theorem condIntervalProbOfWeakCompl_fst_of_apply_eq_compl (P : Measure Ω) {ψ : Set Ω → Set Ω}
    (A : Set Ω) {H : Set Ω} (hψH : ψ H = Hᶜ) :
    (condIntervalProbOfWeakCompl P ψ A H).fst = (P[|H]).real A := by
  rw [condIntervalProbOfWeakCompl_fst, hψH, compl_compl]
/-- Right endpoint of `condIntervalProbOfWeakCompl P ψ A H` when $\psi H = H^c$. -/
theorem condIntervalProbOfWeakCompl_snd_of_apply_eq_compl (P : Measure Ω) {ψ : Set Ω → Set Ω}
    (hψ : IsWeakComplementation (measurableBooleanSubalgebra Ω) ψ) {A H : Set Ω}
    (hA : MeasurableSet A) (hψH : ψ H = Hᶜ) : (condIntervalProbOfWeakCompl P ψ A H).snd =
      (P[|H]).real A + (P[|H]).real (uncertainSet ψ A) := by
  rw [condIntervalProbOfWeakCompl_of_apply_eq_compl P hψ hA hψH]
/-- When $\psi H = H^c$, `condIntervalProbOfWeakCompl P ψ A H` is degenerate iff
$P(A_\psi \cap H) = 0$. -/
theorem condIntervalProbOfWeakCompl_eq_pure_iff_of_apply_eq_compl (P : Measure Ω)
    [IsFiniteMeasure P] {ψ : Set Ω → Set Ω}
    (hψ : IsWeakComplementation (measurableBooleanSubalgebra Ω) ψ) {A H : Set Ω}
    (hA : MeasurableSet A) (hH : MeasurableSet H) (hψH : ψ H = Hᶜ) :
    condIntervalProbOfWeakCompl P ψ A H = NonemptyInterval.pure ((P[|H]).real A) ↔
      P (uncertainSet ψ A ∩ H) = 0 := by
  rw [condIntervalProbOfWeakCompl_eq_intervalProbOfWeakCompl_cond P hψ hA H, hψH, compl_compl,
    intervalProbOfWeakCompl_eq_pure_iff, cond_apply hH, Set.inter_comm, mul_eq_zero,
    ENNReal.inv_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (measure_ne_top P H), Or.inr⟩

/-- A superadditive capacity is a normalized capacity with $\nu(H) + \nu(H^c) \le 1$ on measurable
events. -/
def IsSuperadditiveCapacity (ν : Set Ω → ℝ) : Prop :=
  IsNormalizedCapacity ν ∧ ∀ ⦃H : Set Ω⦄, MeasurableSet H → ν H + ν Hᶜ ≤ 1
theorem isSuperadditiveCapacity_def (ν : Set Ω → ℝ) : IsSuperadditiveCapacity ν =
    (IsNormalizedCapacity ν ∧ ∀ ⦃H : Set Ω⦄, MeasurableSet H → ν H + ν Hᶜ ≤ 1) := by rfl
@[simp, grind =] theorem isSuperadditiveCapacity_iff {ν : Set Ω → ℝ} : IsSuperadditiveCapacity ν ↔
    IsNormalizedCapacity ν ∧ ∀ ⦃H : Set Ω⦄, MeasurableSet H → ν H + ν Hᶜ ≤ 1 := by rfl
/-- Every probability measure `P` defines a superadditive capacity via `P.real`. -/
theorem isSuperadditiveCapacity_measureReal (P : Measure Ω) [IsProbabilityMeasure P] :
    IsSuperadditiveCapacity P.real :=
  ⟨isNormalizedCapacity_measureReal P, fun _ hH ↦
    (measureReal_add_measureReal_compl hH).trans_le probReal_univ.le⟩
/-- For a probability measure $P$ and measurable $H$, `dempsterShaferCond P.real A H` equals
`(P[|H]).real A`. -/
theorem dempsterShaferCond_measureReal (P : Measure Ω) [IsProbabilityMeasure P] (A : Set Ω)
    {H : Set Ω} (hH : MeasurableSet H) : dempsterShaferCond P.real A H = (P[|H]).real A := by
  have hdisj : Disjoint (A ∩ H) Hᶜ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1.2
  rw [dempsterShaferCond_def, measureReal_union hdisj hH.compl, add_sub_cancel_right,
    probReal_compl_eq_one_sub hH, sub_sub_cancel, cond_real_apply P hH A]
/-- Left-endpoint Dempster–Shafer representation of `condIntervalProbOfWeakCompl P ψ A H`. -/
theorem condIntervalProbOfWeakCompl_fst_eq_dempsterShaferCond (P : Measure Ω)
    [IsProbabilityMeasure P] {ψ : Set Ω → Set Ω}
    (hψ : IsWeakComplementation (measurableBooleanSubalgebra Ω) ψ) (A : Set Ω) {H : Set Ω}
    (hH : MeasurableSet H) :
    (condIntervalProbOfWeakCompl P ψ A H).fst = dempsterShaferCond P.real A (ψ H)ᶜ ∧
      (condIntervalProbOfWeakCompl P ψ A H).fst =
        (P.real (A ∪ ψ H) - P.real (ψ H)) / (1 - P.real (ψ H)) := by
  have hψH := mem_measurableBooleanSubalgebra.mp (hψ.mem (mem_measurableBooleanSubalgebra.mpr hH))
  have h1 := (dempsterShaferCond_measureReal P A hψH.compl).symm
  exact ⟨h1, h1.trans (dempsterShaferCond_compl_apply P.real ψ A H)⟩
/-- Right-endpoint Dempster–Shafer plausibility representation via duality when
$P((\psi H)^c) \neq 0$. -/
theorem condIntervalProbOfWeakCompl_snd_eq_one_sub_dempsterShaferCond (P : Measure Ω)
    [IsProbabilityMeasure P] {ψ : Set Ω → Set Ω}
    (hψ : IsWeakComplementation (measurableBooleanSubalgebra Ω) ψ) {A H : Set Ω}
    (hA : MeasurableSet A) (hH : MeasurableSet H) (hc : P (ψ H)ᶜ ≠ 0) :
    (condIntervalProbOfWeakCompl P ψ A H).snd = 1 - dempsterShaferCond P.real (ψ A) (ψ H)ᶜ := by
  have hψH := mem_measurableBooleanSubalgebra.mp (hψ.mem (mem_measurableBooleanSubalgebra.mpr hH))
  rw [(condIntervalProbOfWeakCompl_snd_eq_one_sub P hψ hA hc).2,
    dempsterShaferCond_measureReal P (ψ A) hψH.compl]
/-- Left endpoint of `zeroWidthRatioCondProb Q A H` for an interval probability measure $Q$. -/
theorem zeroWidthRatioCondProb_fst_eq_cond {Q : Set Ω → NonemptyInterval ℝ}
    (hQ : IsIntervalProbMeasure Q) {A H : Set Ω} (hA : MeasurableSet A) (hH : MeasurableSet H) :
    (zeroWidthRatioCondProb Q A H).fst = (hQ.leftMeasure[|H]).real A := by
  rw [zeroWidthRatioCondProb_fst, ← hQ.leftMeasure_real (hA.inter hH),
    ← hQ.leftMeasure_real hH, cond_real_apply hQ.leftMeasure hH A]

end MeasurableConditioning

/-! ### 3. Blockwise conditional $\mathcal{Z}$-interval probabilities -/

section BlockConditioning
variable {Ω ι : Type*} [MeasurableSpace Ω]

private lemma measureReal_compl_zCompl_of_subset (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : ι → Set Ω} (hZ : IndexedPartition Z) (hZ_meas : ∀ i, MeasurableSet (Z i)) {n : ι}
    {H : Set Ω} (hHZ : H ⊆ Z n) (hH_ne : H.Nonempty) :
    P.real (zCompl (Set.range Z) H)ᶜ = P.real H + 1 - P.real (Z n) := by
  rw [compl_zCompl_eq_union_uncertainSet, uncertainSet_zCompl_range_eq_compl_of_subset hZ hHZ hH_ne,
    measureReal_union (Set.disjoint_compl_right_iff_subset.mpr hHZ) (hZ_meas n).compl,
    probReal_compl_eq_one_sub (hZ_meas n)]; ring

private lemma cond_zCompl_of_subset_aux (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : ι → Set Ω} (hZ : IndexedPartition Z) (hZ_meas : ∀ i, MeasurableSet (Z i)) {m n : ι}
    {A H : Set Ω} (hA : MeasurableSet A) (hH : MeasurableSet H) (hAZ : A ⊆ Z m) (hHZ : H ⊆ Z n)
    (hA_ne : A.Nonempty) (hH_ne : H.Nonempty)
    (hne : intervalProbOfWeakCompl P (zCompl (Set.range Z)) H ≠ NonemptyInterval.pure 0) :
    (condIntervalProbOfWeakCompl P (zCompl (Set.range Z)) A H).fst =
        P.real (A ∩ (zCompl (Set.range Z) H)ᶜ) / (P.real H + 1 - P.real (Z n)) ∧
      (condIntervalProbOfWeakCompl P (zCompl (Set.range Z)) A H).snd =
        (P.real H + 1 - P.real (Z n) -
          P.real (zCompl (Set.range Z) A ∩ (zCompl (Set.range Z) H)ᶜ)) /
          (P.real H + 1 - P.real (Z n)) := by
  have hsnd : (intervalProbOfWeakCompl P (zCompl (Set.range Z)) H).snd =
      P.real H + 1 - P.real (Z n) := by
    rw [intervalProbOfWeakCompl_snd, uncertainSet_zCompl_range_eq_compl_of_subset hZ hHZ hH_ne,
      probReal_compl_eq_one_sub (hZ_meas n)]; ring
  have hle : P.real H ≤ P.real H + 1 - P.real (Z n) := by
    linarith [measureReal_le_one (μ := P) (s := Z n)]
  have hd_ne : P.real H + 1 - P.real (Z n) ≠ 0 := fun h0 ↦ hne <| by
    rw [NonemptyInterval.ext_iff, Prod.ext_iff, intervalProbOfWeakCompl_fst, hsnd,
      NonemptyInterval.pure_fst, NonemptyInterval.pure_snd]
    exact ⟨le_antisymm (hle.trans_eq h0) measureReal_nonneg, h0⟩
  have hden := measureReal_compl_zCompl_of_subset P hZ hZ_meas hHZ hH_ne
  have hc : P (zCompl (Set.range Z) H)ᶜ ≠ 0 := by rw [← measureReal_ne_zero_iff, hden]; exact hd_ne
  have := cond_isProbabilityMeasure hc
  have hψA_meas : MeasurableSet (zCompl (Set.range Z) A) :=
    zCompl_range_eq_inter_compl_of_subset hZ hAZ hA_ne ▸ (hZ_meas m).inter hA.compl
  have hψH_meas : MeasurableSet (zCompl (Set.range Z) H) :=
    zCompl_range_eq_inter_compl_of_subset hZ hHZ hH_ne ▸ (hZ_meas n).inter hH.compl
  refine ⟨by rw [condIntervalProbOfWeakCompl_fst, cond_real_apply P hψH_meas.compl, hden], ?_⟩
  change max _ _ = _
  rw [max_eq_right (measureReal_mono (Set.subset_compl_comm.mp (zCompl_subset_compl _ A))),
    probReal_compl_eq_one_sub hψA_meas, cond_real_apply P hψH_meas.compl, hden, one_sub_div hd_ne]

/-- Cross-block conditional $\mathcal{Z}$-interval probability ($m \neq n$) for nonempty measurable
$A \subseteq Z_m$ and non-negligible nonempty measurable $H \subseteq Z_n$. -/
theorem condIntervalProbOfWeakCompl_zCompl_of_subset_ne (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : ι → Set Ω} (hZ : IndexedPartition Z) (hZ_meas : ∀ i, MeasurableSet (Z i))
    {m n : ι} (hmn : m ≠ n) {A H : Set Ω} (hA : MeasurableSet A) (hH : MeasurableSet H)
    (hAZ : A ⊆ Z m) (hHZ : H ⊆ Z n) (hA_ne : A.Nonempty) (hH_ne : H.Nonempty)
    (hne : intervalProbOfWeakCompl P (zCompl (Set.range Z)) H ≠ NonemptyInterval.pure 0) :
    condIntervalProbOfWeakCompl P (zCompl (Set.range Z)) A H =
      ⟨(P.real A / (P.real H + 1 - P.real (Z n)),
          (P.real H + 1 - P.real (Z n) - P.real (Z m ∩ Aᶜ)) / (P.real H + 1 - P.real (Z n))), by
        have hsum_Zm : P.real A + P.real (Z m ∩ Aᶜ) = P.real (Z m) := by
          simpa [Set.inter_eq_self_of_subset_right hAZ, Set.sdiff_eq] using
            measureReal_inter_add_sdiff (μ := P) (s := Z m) hA
        have hsum_Zmn : P.real (Z m) + P.real (Z n) ≤ 1 :=
          (measureReal_union (μ := P) (hZ.disjoint hmn) (hZ_meas n)).symm.trans_le
            measureReal_le_one
        exact div_le_div_of_nonneg_right (by linarith [measureReal_nonneg (μ := P) (s := H)])
          (by linarith [measureReal_nonneg (μ := P) (s := H),
            measureReal_le_one (μ := P) (s := Z n)])⟩ := by
  obtain ⟨hfst, hsnd⟩ := cond_zCompl_of_subset_aux P hZ hZ_meas hA hH hAZ hHZ hA_ne hH_ne hne
  have hψA := zCompl_range_eq_inter_compl_of_subset hZ hAZ hA_ne
  have hψH := zCompl_range_eq_inter_compl_of_subset hZ hHZ hH_ne
  have hdisj := hZ.disjoint hmn
  ext : 1; refine Prod.ext (hfst.trans ?_) (hsnd.trans ?_)
  · rw [Set.inter_eq_self_of_subset_left (hψH ▸ Set.subset_compl_iff_disjoint_right.mpr
      ((hdisj.mono_left hAZ).mono_right Set.inter_subset_left))]
  · rw [Set.inter_eq_self_of_subset_left (hψA ▸ hψH ▸ Set.subset_compl_iff_disjoint_right.mpr
      ((hdisj.mono_left Set.inter_subset_left).mono_right Set.inter_subset_left)), hψA]

/-- Same-block conditional $\mathcal{Z}$-interval probability ($m = n$) for nonempty measurable
$A \subseteq Z_n$ and non-negligible nonempty measurable $H \subseteq Z_n$. -/
theorem condIntervalProbOfWeakCompl_zCompl_of_subset_eq (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : ι → Set Ω} (hZ : IndexedPartition Z) (hZ_meas : ∀ i, MeasurableSet (Z i))
    {n : ι} {A H : Set Ω} (hA : MeasurableSet A) (hH : MeasurableSet H)
    (hAZ : A ⊆ Z n) (hHZ : H ⊆ Z n) (hA_ne : A.Nonempty) (hH_ne : H.Nonempty)
    (hne : intervalProbOfWeakCompl P (zCompl (Set.range Z)) H ≠ NonemptyInterval.pure 0) :
    condIntervalProbOfWeakCompl P (zCompl (Set.range Z)) A H =
      ⟨(P.real (A ∩ H) / (P.real H + 1 - P.real (Z n)),
          (P.real (A ∩ H) + 1 - P.real (Z n)) / (P.real H + 1 - P.real (Z n))),
        div_le_div_of_nonneg_right (by linarith [measureReal_le_one (μ := P) (s := Z n)])
          (by linarith [measureReal_nonneg (μ := P) (s := H),
            measureReal_le_one (μ := P) (s := Z n)])⟩ := by
  obtain ⟨hfst, hsnd⟩ := cond_zCompl_of_subset_aux P hZ hZ_meas hA hH hAZ hHZ hA_ne hH_ne hne
  have hHc : (zCompl (Set.range Z) H)ᶜ = H ∪ (Z n)ᶜ := by
    rw [compl_zCompl_eq_union_uncertainSet,
      uncertainSet_zCompl_range_eq_compl_of_subset hZ hHZ hH_ne]
  have hinter_A : A ∩ (zCompl (Set.range Z) H)ᶜ = A ∩ H := by
    rw [hHc]; ext ω; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
    exact ⟨fun ⟨ha, h⟩ ↦ ⟨ha, h.elim id fun hnc ↦ False.elim (hnc (hAZ ha))⟩,
      fun ⟨ha, hh⟩ ↦ ⟨ha, Or.inl hh⟩⟩
  have hinter_ψA : zCompl (Set.range Z) A ∩ (zCompl (Set.range Z) H)ᶜ = H ∩ Aᶜ := by
    rw [zCompl_range_eq_inter_compl_of_subset hZ hAZ hA_ne, hHc]
    ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union]
    exact ⟨fun ⟨⟨hzn, hna⟩, h⟩ ↦ ⟨h.elim id fun hnc ↦ False.elim (hnc hzn), hna⟩,
      fun ⟨hh, hna⟩ ↦ ⟨⟨hHZ hh, hna⟩, Or.inl hh⟩⟩
  have hH_split : P.real (H ∩ Aᶜ) = P.real H - P.real (A ∩ H) := by
    have h := measureReal_inter_add_sdiff (μ := P) (s := H) hA
    rw [Set.inter_comm H A, Set.sdiff_eq] at h; linarith
  ext : 1; refine Prod.ext (hfst.trans (by rw [hinter_A])) (hsnd.trans ?_)
  rw [hinter_ψA, hH_split]; ring_nf

/-- Unconditional block conditioning identity: for any measurable indexed partition $Z$ and all
$m, n$, $P_{\psi_{\mathcal{Z}}}(Z_m \mid Z_n) = [P(Z_m), 1] = P_{\psi_{\mathcal{Z}}}(Z_m)$. -/
theorem condIntervalProbOfWeakCompl_zCompl_block (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : ι → Set Ω} (hZ : IndexedPartition Z) (hZ_meas : ∀ i, MeasurableSet (Z i)) (m n : ι) :
    condIntervalProbOfWeakCompl P (zCompl (Set.range Z)) (Z m) (Z n) =
        ⟨(P.real (Z m), 1), measureReal_le_one⟩ ∧
      condIntervalProbOfWeakCompl P (zCompl (Set.range Z)) (Z m) (Z n) =
        intervalProbOfWeakCompl P (zCompl (Set.range Z)) (Z m) := by
  have hcond_eq : condIntervalProbOfWeakCompl P (zCompl (Set.range Z)) (Z m) (Z n) =
      ⟨(P.real (Z m), 1), measureReal_le_one⟩ := by
    ext : 1; refine Prod.ext
      (by rw [condIntervalProbOfWeakCompl_fst, zCompl_range_apply hZ n, Set.compl_empty, cond_univ])
      ?_
    change max _ _ = 1
    rw [zCompl_range_apply hZ n, zCompl_range_apply hZ m, Set.compl_empty, cond_univ, probReal_univ]
    exact max_eq_right measureReal_le_one
  refine ⟨hcond_eq, hcond_eq.trans (NonemptyInterval.ext (Prod.ext (by simp) ?_))⟩
  change 1 = (intervalProbOfWeakCompl P (zCompl (Set.range Z)) (Z m)).snd
  rw [intervalProbOfWeakCompl_snd, uncertainSet_def, zCompl_range_apply hZ m, Set.sdiff_empty,
    measureReal_add_measureReal_compl (hZ_meas m), probReal_univ]

end BlockConditioning

/-! ### 4. IPCC conditional scale and `UmbrellaSpace` counterexamples -/

section IpccConditioning

private lemma filter_le_eq_insert (k : Fin 7) :
    Finset.univ.filter (· ≤ k) = insert k (Finset.univ.filter (· < k)) := by
  ext i; simp [le_iff_eq_or_lt]
private lemma compl_zCompl_ipccEvent_subset_of_lt {Ω : Type*} {Z W : Fin 7 → Set Ω}
    (hZ : IndexedPartition Z) (hW_ne : ∀ j, (W j).Nonempty) (hW_sub : ∀ j, W j ⊆ Z j)
    {m n : Fin 7} (hmn : m < n) :
    (zCompl (Set.range Z) (ipccEvent Z W m))ᶜ ⊆ (zCompl (Set.range Z) (ipccEvent Z W n))ᶜ := by
  rw [compl_zCompl_eq_union_uncertainSet, compl_zCompl_eq_union_uncertainSet,
    uncertainSet_zCompl_ipccEvent hZ hW_ne hW_sub m,
    uncertainSet_zCompl_ipccEvent hZ hW_ne hW_sub n]
  rintro ω (hωm | hωZm)
  · rcases mem_ipccEvent.mp hωm with ⟨i, him, hωi⟩ | ⟨j, _, hωj⟩
    · exact Or.inl (mem_ipccEvent.mpr (Or.inl ⟨i, him.trans hmn, hωi⟩))
    · rcases lt_trichotomy j n with hjn | rfl | hnj
      exacts [Or.inl (mem_ipccEvent.mpr (Or.inl ⟨j, hjn, hW_sub j hωj⟩)),
        Or.inr (hW_sub j hωj), Or.inl (mem_ipccEvent.mpr (Or.inr ⟨j, hnj, hωj⟩))]
  · exact Or.inl (mem_ipccEvent.mpr (Or.inl ⟨m, hmn, hωZm⟩))

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma measureReal_compl_zCompl_ipccEvent (P : Measure Ω) [IsFiniteMeasure P]
    {Z W : Fin 7 → Set Ω} (hZ : IndexedPartition Z) (hZ_meas : ∀ i, MeasurableSet (Z i))
    (hW_meas : ∀ j, MeasurableSet (W j)) (hW_ne : ∀ j, (W j).Nonempty)
    (hW_sub : ∀ j, W j ⊆ Z j) (hW_null : ∀ j, P (W j) = 0) (k : Fin 7) :
    P.real (zCompl (Set.range Z) (ipccEvent Z W k))ᶜ =
      ∑ i ∈ Finset.univ.filter (· ≤ k), P.real (Z i) := by
  rw [compl_zCompl_eq_union_uncertainSet, measureReal_union (disjoint_self_uncertainSet _ _)
      (uncertainSet_zCompl_ipccEvent hZ hW_ne hW_sub k ▸ hZ_meas k),
    measureReal_ipccEvent P hZ hZ_meas hW_meas hW_sub hW_null k,
    uncertainSet_zCompl_ipccEvent hZ hW_ne hW_sub k, filter_le_eq_insert k,
    Finset.sum_insert (by simp), add_comm]

/-- Conditional IPCC 7-bin scale formula for $m < n$ when $\sum_{i \le n} P(Z_i) > 0$. -/
theorem condIntervalProbOfWeakCompl_ipccEvent (P : Measure Ω) [IsFiniteMeasure P]
    {Z W : Fin 7 → Set Ω} (hZ : IndexedPartition Z) (hZ_meas : ∀ i, MeasurableSet (Z i))
    (hW_meas : ∀ j, MeasurableSet (W j)) (hW_ne : ∀ j, (W j).Nonempty)
    (hW_sub : ∀ j, W j ⊆ Z j) (hW_null : ∀ j, P (W j) = 0) {m n : Fin 7} (hmn : m < n)
    (hpos : 0 < ∑ i ∈ Finset.univ.filter (· ≤ n), P.real (Z i)) :
    condIntervalProbOfWeakCompl P (zCompl (Set.range Z)) (ipccEvent Z W m) (ipccEvent Z W n) =
      ⟨((∑ i ∈ Finset.univ.filter (· < m), P.real (Z i)) /
          (∑ i ∈ Finset.univ.filter (· ≤ n), P.real (Z i)),
        (∑ i ∈ Finset.univ.filter (· ≤ m), P.real (Z i)) /
          (∑ i ∈ Finset.univ.filter (· ≤ n), P.real (Z i))),
        div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.le⟩)
          fun _ _ _ ↦ measureReal_nonneg) hpos.le⟩ := by
  have hψ := isWeakComplementation_zCompl_measurableBooleanSubalgebra (Set.countable_range Z)
    (by rintro _ ⟨i, rfl⟩; exact hZ_meas i)
  have hn_m := mem_measurableBooleanSubalgebra.mpr (measurableSet_ipccEvent hZ_meas hW_meas n)
  have hψHn_meas := (mem_measurableBooleanSubalgebra.mp (hψ.mem hn_m)).compl
  have hsub_compl := compl_zCompl_ipccEvent_subset_of_lt hZ hW_ne hW_sub hmn
  ext : 1; refine Prod.ext ?_ ?_
  · rw [condIntervalProbOfWeakCompl_fst, cond_real_apply P hψHn_meas,
      Set.inter_eq_self_of_subset_left
        ((Set.subset_compl_comm.mp (zCompl_subset_compl _ _)).trans hsub_compl),
      measureReal_ipccEvent P hZ hZ_meas hW_meas hW_sub hW_null m,
      measureReal_compl_zCompl_ipccEvent P hZ hZ_meas hW_meas hW_ne hW_sub hW_null n]
  · rw [condIntervalProbOfWeakCompl_snd P hψ (measurableSet_ipccEvent hZ_meas hW_meas m),
      cond_real_apply P hψHn_meas, Set.inter_eq_self_of_subset_left hsub_compl,
      measureReal_compl_zCompl_ipccEvent P hZ hZ_meas hW_meas hW_ne hW_sub hW_null m,
      measureReal_compl_zCompl_ipccEvent P hZ hZ_meas hW_meas hW_ne hW_sub hW_null n]

private lemma cond_ipccEvent_length (P : Measure Ω) [IsFiniteMeasure P]
    {Z W : Fin 7 → Set Ω} (hZ : IndexedPartition Z) (hZ_meas : ∀ i, MeasurableSet (Z i))
    (hW_meas : ∀ j, MeasurableSet (W j)) (hW_ne : ∀ j, (W j).Nonempty)
    (hW_sub : ∀ j, W j ⊆ Z j) (hW_null : ∀ j, P (W j) = 0) {m n : Fin 7} (hmn : m < n)
    (hpos : 0 < ∑ i ∈ Finset.univ.filter (· ≤ n), P.real (Z i)) :
    (condIntervalProbOfWeakCompl P (zCompl (Set.range Z))
      (ipccEvent Z W m) (ipccEvent Z W n)).length =
      P.real (Z m) / (∑ i ∈ Finset.univ.filter (· ≤ n), P.real (Z i)) := by
  rw [condIntervalProbOfWeakCompl_ipccEvent P hZ hZ_meas hW_meas hW_ne hW_sub hW_null hmn hpos,
    NonemptyInterval.length]
  dsimp only; rw [← sub_div, filter_le_eq_insert m, Finset.sum_insert (by simp),
    add_sub_cancel_right]

/-- Conditioning $H_m$ on $H_n$ ($m < n$) never decreases interval width. -/
theorem condIntervalProbOfWeakCompl_ipccEvent_length_le (P : Measure Ω) [IsProbabilityMeasure P]
    {Z W : Fin 7 → Set Ω} (hZ : IndexedPartition Z) (hZ_meas : ∀ i, MeasurableSet (Z i))
    (hW_meas : ∀ j, MeasurableSet (W j)) (hW_ne : ∀ j, (W j).Nonempty)
    (hW_sub : ∀ j, W j ⊆ Z j) (hW_null : ∀ j, P (W j) = 0) {m n : Fin 7} (hmn : m < n)
    (hpos : 0 < ∑ i ∈ Finset.univ.filter (· ≤ n), P.real (Z i)) :
    (intervalProbOfWeakCompl P (zCompl (Set.range Z)) (ipccEvent Z W m)).length ≤
      (condIntervalProbOfWeakCompl P (zCompl (Set.range Z))
        (ipccEvent Z W m) (ipccEvent Z W n)).length := by
  rw [intervalProbOfWeakCompl_length, uncertainSet_zCompl_ipccEvent hZ hW_ne hW_sub m,
    cond_ipccEvent_length P hZ hZ_meas hW_meas hW_ne hW_sub hW_null hmn hpos, le_div_iff₀ hpos]
  exact mul_le_of_le_one_right measureReal_nonneg
    ((measureReal_compl_zCompl_ipccEvent P hZ hZ_meas hW_meas hW_ne hW_sub hW_null n).symm.trans_le
      measureReal_le_one)

/-- Strict width increase on the IPCC scale when $m < n$, $0 < P(Z_m)$, and
$\sum_{i \le n} P(Z_i) < 1$. -/
theorem condIntervalProbOfWeakCompl_ipccEvent_length_lt (P : Measure Ω) [IsProbabilityMeasure P]
    {Z W : Fin 7 → Set Ω} (hZ : IndexedPartition Z) (hZ_meas : ∀ i, MeasurableSet (Z i))
    (hW_meas : ∀ j, MeasurableSet (W j)) (hW_ne : ∀ j, (W j).Nonempty)
    (hW_sub : ∀ j, W j ⊆ Z j) (hW_null : ∀ j, P (W j) = 0) {m n : Fin 7} (hmn : m < n)
    (hZm_pos : 0 < P.real (Z m)) (hsum_lt : ∑ i ∈ Finset.univ.filter (· ≤ n), P.real (Z i) < 1) :
    (intervalProbOfWeakCompl P (zCompl (Set.range Z)) (ipccEvent Z W m)).length <
        (condIntervalProbOfWeakCompl P (zCompl (Set.range Z))
          (ipccEvent Z W m) (ipccEvent Z W n)).length ∧
      condIntervalProbOfWeakCompl P (zCompl (Set.range Z)) (ipccEvent Z W m) (ipccEvent Z W n) ≠
        intervalProbOfWeakCompl P (zCompl (Set.range Z)) (ipccEvent Z W m) := by
  have hpos : 0 < ∑ i ∈ Finset.univ.filter (· ≤ n), P.real (Z i) :=
    lt_of_lt_of_le hZm_pos (Finset.single_le_sum (fun _ _ ↦ measureReal_nonneg)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmn.le⟩))
  have hlt : (intervalProbOfWeakCompl P (zCompl (Set.range Z)) (ipccEvent Z W m)).length <
      (condIntervalProbOfWeakCompl P (zCompl (Set.range Z))
        (ipccEvent Z W m) (ipccEvent Z W n)).length := by
    rw [intervalProbOfWeakCompl_length, uncertainSet_zCompl_ipccEvent hZ hW_ne hW_sub m,
      cond_ipccEvent_length P hZ hZ_meas hW_meas hW_ne hW_sub hW_null hmn hpos, lt_div_iff₀ hpos]
    exact mul_lt_of_lt_one_right hZm_pos hsum_lt
  exact ⟨hlt, fun hEq ↦ hlt.ne (congrArg NonemptyInterval.length hEq).symm⟩

end IpccConditioning

private lemma ipccProb_sum_le_pos (n : Fin 7) :
    0 < ∑ i ∈ Finset.univ.filter (· ≤ n), ipccProb.real (ipccBlock i) := by
  have hpos0 : 0 < ipccProb.real (ipccBlock 0) := by
    rw [ipccProb_real_block, ipccWeight_def]; norm_num
  exact lt_of_lt_of_le hpos0 (Finset.single_le_sum (fun _ _ ↦ measureReal_nonneg) (by simp))
/-- Concrete conditional interval formula on `ipccProb` for every pair $m < n$ in `Fin 7`. -/
theorem ipccProb_condIntervalProbOfWeakCompl_ipccEvent {m n : Fin 7} (hmn : m < n) :
    condIntervalProbOfWeakCompl ipccProb (zCompl (Set.range ipccBlock))
        (ipccEvent ipccBlock ipccNullSub m) (ipccEvent ipccBlock ipccNullSub n) =
      ⟨((∑ i ∈ Finset.univ.filter (· < m), ipccProb.real (ipccBlock i)) /
          (∑ i ∈ Finset.univ.filter (· ≤ n), ipccProb.real (ipccBlock i)),
        (∑ i ∈ Finset.univ.filter (· ≤ m), ipccProb.real (ipccBlock i)) /
          (∑ i ∈ Finset.univ.filter (· ≤ n), ipccProb.real (ipccBlock i))),
        div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.le⟩)
          fun _ _ _ ↦ measureReal_nonneg) (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)⟩ :=
  condIntervalProbOfWeakCompl_ipccEvent ipccProb ipccBlockIndexedPartition
    (fun _ ↦ .of_discrete) (fun _ ↦ .of_discrete)
    (fun j ↦ ipccNullSub_def j ▸ Set.singleton_nonempty _)
    (fun j _ hx ↦ mem_ipccBlock.mpr (by rw [mem_ipccNullSub.mp hx])) ipccProb_nullSub hmn
    (ipccProb_sum_le_pos n)
/-- On `ipccProb`, for $m < n < 6$, conditioning $H_m$ on $H_n$ strictly increases width. -/
theorem ipccProb_condIntervalProbOfWeakCompl_ipccEvent_length_lt {m n : Fin 7}
    (hmn : m < n) (hn6 : n < 6) :
    (intervalProbOfWeakCompl ipccProb (zCompl (Set.range ipccBlock))
        (ipccEvent ipccBlock ipccNullSub m)).length <
      (condIntervalProbOfWeakCompl ipccProb (zCompl (Set.range ipccBlock))
        (ipccEvent ipccBlock ipccNullSub m) (ipccEvent ipccBlock ipccNullSub n)).length := by
  have hm_pos : 0 < ipccProb.real (ipccBlock m) := by
    rw [ipccProb_real_block]; fin_cases m <;> simp [ipccWeight_def]
  have hsum_lt : ∑ i ∈ Finset.univ.filter (· ≤ n), ipccProb.real (ipccBlock i) < 1 := by
    fin_cases n <;> first | exact absurd hn6 (lt_irrefl _) |
      (rw [Finset.sum_filter, Fin.sum_univ_seven]
       simp only [ipccProb_real_block, ipccWeight_def, Fin.isValue]; norm_num)
  exact (condIntervalProbOfWeakCompl_ipccEvent_length_lt ipccProb ipccBlockIndexedPartition
    (fun _ ↦ .of_discrete) (fun _ ↦ .of_discrete)
    (fun j ↦ ipccNullSub_def j ▸ Set.singleton_nonempty _)
    (fun j _ hx ↦ mem_ipccBlock.mpr (by rw [mem_ipccNullSub.mp hx]))
    ipccProb_nullSub hmn hm_pos hsum_lt).1

private lemma umbrella_isWeakComplementation :
    IsWeakComplementation (measurableBooleanSubalgebra UmbrellaSpace) (zCompl umbrellaPartition) :=
  isWeakComplementation_zCompl_measurableBooleanSubalgebra (Set.to_countable _)
    fun _ _ ↦ .of_discrete
private lemma umbrella_true_false_compl_real_and_ne_zero :
    umbrellaUniformProb.real (zCompl umbrellaPartition {(true, false)})ᶜ = 3 / 4 ∧
      umbrellaUniformProb (zCompl umbrellaPartition {(true, false)})ᶜ ≠ 0 := by
  have hr : umbrellaUniformProb.real (zCompl umbrellaPartition {(true, false)})ᶜ = 3 / 4 := by
    rw [zCompl_umbrella_true_false, probReal_compl_eq_one_sub .of_discrete,
      umbrellaUniformProb_real_singleton]; norm_num
  exact ⟨hr, by rw [← measureReal_ne_zero_iff, hr]; norm_num⟩
private lemma umbrella_Z1_diff_tt :
    umbrellaBlock 1 ∩ ({(true, true)} : Set UmbrellaSpace)ᶜ = {(false, false)} ∧
      zCompl (Set.range umbrellaBlock) {(true, true)} = {(false, false)} := by
  have h1 : umbrellaBlock 1 ∩ ({(true, true)} : Set UmbrellaSpace)ᶜ = {(false, false)} := by
    ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [umbrellaZ1_def]
  exact ⟨h1, (zCompl_range_eq_inter_compl_of_subset umbrellaBlockIndexedPartition (n := 1)
    (by simp [umbrellaZ1_def]) (Set.singleton_nonempty _)).trans h1⟩
private lemma umbrella_pair_tt_real :
    umbrellaUniformProb.real ({(false, true), (true, true)} : Set UmbrellaSpace) = 1 / 2 := by
  rw [← Set.singleton_union, measureReal_union (by simp) .of_discrete,
    umbrellaUniformProb_real_singleton, umbrellaUniformProb_real_singleton]; norm_num

/-- Counterexample on `UmbrellaSpace` showing that `literalEq19CondProb` with `H = {(true, false)}`
gives $[1 / 3, 1] \neq [1, 1]$ at `Set.univ` (failing `IsIntervalProbMeasure`) and $[0, 2 / 3]$
rather than $[1 / 3, 2 / 3]$ at `{(true, true)}`. -/
theorem umbrella_literalEq19CondProb_counterexample :
    let P := umbrellaUniformProb; let ψ := zCompl umbrellaPartition
    let Y := weakComplUncertaintyFamily ψ; let H : Set UmbrellaSpace := {(true, false)}
    intervalProbOfFamily P Y H ≠ NonemptyInterval.pure 0 ∧
      literalEq19CondProb P Y Set.univ H = ⟨(1 / 3, 1), by norm_num⟩ ∧
      literalEq19CondProb P Y Set.univ H ≠ NonemptyInterval.pure 1 ∧
      ¬ IsIntervalProbMeasure (fun A ↦ literalEq19CondProb P Y A H) ∧
      literalEq19CondProb P Y {(true, true)} H = ⟨(0, 2 / 3), by norm_num⟩ ∧
      condIntervalProbOfFamily P Y {(true, true)} H = ⟨(1 / 3, 2 / 3), by norm_num⟩ ∧
      literalEq19CondProb P Y {(true, true)} H ≠ condIntervalProbOfFamily P Y {(true, true)} H := by
  intro P ψ Y H
  have hψ := umbrella_isWeakComplementation
  have hY := isNonIncreasingUncertaintyFamily_weakComplUncertaintyFamily hψ
  obtain ⟨hPHc_real, hc⟩ := umbrella_true_false_compl_real_and_ne_zero
  have hne_w := (intervalProbOfWeakCompl_ne_pure_zero_iff P hψ .of_discrete).mpr hc
  have hne : intervalProbOfFamily P Y H ≠ NonemptyInterval.pure 0 := by
    rwa [← intervalProbOfWeakCompl_eq_intervalProbOfFamily P hψ .of_discrete]
  have hden : (intervalProbOfFamily P Y H).snd = 3 / 4 := by
    rw [← intervalProbOfWeakCompl_eq_intervalProbOfFamily P hψ .of_discrete,
      intervalProbOfWeakCompl_snd_eq_fst_compl_apply P hψ .of_discrete,
      intervalProbOfWeakCompl_fst, hPHc_real]
  have hcond_tt :
      condIntervalProbOfFamily P Y {(true, true)} H = ⟨(1 / 3, 2 / 3), by norm_num⟩ := by
    rw [condIntervalProbOfFamily_weakComplUncertaintyFamily P hψ .of_discrete .of_discrete hc,
      umbrellaPartition_def, condIntervalProbOfWeakCompl_zCompl_of_subset_ne P
        umbrellaBlockIndexedPartition (fun _ ↦ .of_discrete) (m := 1) (n := 0) (by decide)
        .of_discrete .of_discrete (by simp [umbrellaZ1_def]) (by simp [umbrellaZ0_def])
        (Set.singleton_nonempty _) (Set.singleton_nonempty _) (umbrellaPartition_def ▸ hne_w)]
    ext : 1; refine Prod.ext ?_ ?_ <;>
    · dsimp only [P]; simp only [umbrella_Z1_diff_tt.1, umbrellaBlock_zero,
        umbrellaUniformProb_real_singleton, umbrellaUniformProb_real_umbrellaZ0]; norm_num
  have hlit_univ : literalEq19CondProb P Y Set.univ H = ⟨(1 / 3, 1), by norm_num⟩ := by
    ext : 1; refine Prod.ext ?_ ?_
    · rw [literalEq19CondProb_fst, Set.univ_inter, hden]
      dsimp only [P, H]; rw [umbrellaUniformProb_real_singleton]; norm_num
    · rw [literalEq19CondProb_snd P hY .of_discrete .of_discrete,
        condIntervalProbOfFamily_weakComplUncertaintyFamily P hψ .of_discrete .of_discrete hc,
        condIntervalProbOfWeakCompl_zCompl_univ P umbrellaPartition hc]; simp
  have hlit_tt : literalEq19CondProb P Y {(true, true)} H = ⟨(0, 2 / 3), by norm_num⟩ := by
    ext : 1; refine Prod.ext ?_
      (by rw [literalEq19CondProb_snd P hY .of_discrete .of_discrete, hcond_tt])
    have hinter : ({(true, true)} ∩ H : Set UmbrellaSpace) = ∅ := by ext x; simp [H]
    rw [literalEq19CondProb_fst, hinter, measureReal_empty, zero_div]
  have hnot_pure : literalEq19CondProb P Y Set.univ H ≠ NonemptyInterval.pure 1 := by
    rw [hlit_univ, ne_eq, NonemptyInterval.ext_iff, Prod.ext_iff]; norm_num
  refine ⟨hne, hlit_univ, hnot_pure, fun hI ↦ hnot_pure hI.apply_univ, hlit_tt, hcond_tt, ?_⟩
  rw [hlit_tt, hcond_tt, ne_eq, NonemptyInterval.ext_iff, Prod.ext_iff]; norm_num

/-- Counterexamples on `UmbrellaSpace` demonstrating that nonemptiness of $A$ and $H$ is essential
in the blockwise conditional formulas (`A = ∅` gives $[0, 1]$ vs $[0, 1 / 3]$ and $[0, 2 / 3]$;
`H = ∅` gives $[1 / 4, 3 / 4]$ vs $[1 / 2, 1 / 2]$ and $[0, 1]$). -/
theorem umbrella_prop18_empty_counterexamples :
    let P := umbrellaUniformProb; let Z := umbrellaBlock; let ψ := zCompl (Set.range Z)
    let H₁ : Set UmbrellaSpace := {(true, false)}; let A₂ : Set UmbrellaSpace := {(true, true)}
    intervalProbOfWeakCompl P ψ H₁ ≠ NonemptyInterval.pure 0 ∧
      condIntervalProbOfWeakCompl P ψ ∅ H₁ = ⟨(0, 1), zero_le_one⟩ ∧
      P.real ∅ / (P.real H₁ + 1 - P.real (Z 0)) = 0 ∧
      (P.real H₁ + 1 - P.real (Z 0) - P.real (Z 1 ∩ (∅ : Set UmbrellaSpace)ᶜ)) /
          (P.real H₁ + 1 - P.real (Z 0)) = 1 / 3 ∧
      (P.real (∅ ∩ H₁) + 1 - P.real (Z 0)) / (P.real H₁ + 1 - P.real (Z 0)) = 2 / 3 ∧
      intervalProbOfWeakCompl P ψ ∅ ≠ NonemptyInterval.pure 0 ∧
      condIntervalProbOfWeakCompl P ψ A₂ ∅ = ⟨(1 / 4, 3 / 4), by norm_num⟩ ∧
      P.real A₂ / (P.real (∅ : Set UmbrellaSpace) + 1 - P.real (Z 0)) = 1 / 2 ∧
      (P.real (∅ : Set UmbrellaSpace) + 1 - P.real (Z 0) - P.real (Z 1 ∩ A₂ᶜ)) /
          (P.real (∅ : Set UmbrellaSpace) + 1 - P.real (Z 0)) = 1 / 2 ∧
      P.real (A₂ ∩ ∅) / (P.real (∅ : Set UmbrellaSpace) + 1 - P.real (Z 1)) = 0 ∧
      (P.real (A₂ ∩ ∅) + 1 - P.real (Z 1)) /
          (P.real (∅ : Set UmbrellaSpace) + 1 - P.real (Z 1)) = 1 := by
  intro P Z ψ H₁ A₂
  have hc₁ : P (ψ H₁)ᶜ ≠ 0 := by
    dsimp only [P, ψ, Z, H₁]; rw [← umbrellaPartition_def]
    exact umbrella_true_false_compl_real_and_ne_zero.2
  have hψ : IsWeakComplementation (measurableBooleanSubalgebra UmbrellaSpace) ψ := by
    dsimp only [ψ, Z]; rw [← umbrellaPartition_def]; exact umbrella_isWeakComplementation
  have hne_emp : intervalProbOfWeakCompl P ψ ∅ ≠ NonemptyInterval.pure 0 := by
    dsimp only [P, ψ]; rw [intervalProbOfWeakCompl_zCompl_empty, ne_eq, NonemptyInterval.ext_iff,
      Prod.ext_iff]; norm_num
  have hcond_A2 : condIntervalProbOfWeakCompl P ψ A₂ ∅ = ⟨(1 / 4, 3 / 4), by norm_num⟩ := by
    ext : 1; refine Prod.ext ?_ ?_
    · rw [condIntervalProbOfWeakCompl_fst]; dsimp only [P, ψ, A₂]
      rw [zCompl_empty, Set.compl_empty, cond_univ, umbrellaUniformProb_real_singleton]
    · rw [condIntervalProbOfWeakCompl_snd P hψ .of_discrete ∅]; dsimp only [P, ψ, Z, A₂]
      rw [umbrella_Z1_diff_tt.2, zCompl_empty, Set.compl_empty, cond_univ,
        probReal_compl_eq_one_sub .of_discrete, umbrellaUniformProb_real_singleton]; norm_num
  refine ⟨(intervalProbOfWeakCompl_ne_pure_zero_iff P hψ .of_discrete).mpr hc₁,
    condIntervalProbOfWeakCompl_zCompl_empty P (Set.range Z) hc₁, by simp, ?_, ?_, hne_emp,
    hcond_A2, ?_, ?_, by simp, ?_⟩ <;>
  · dsimp only [P, Z, H₁, A₂]; try rw [umbrella_Z1_diff_tt.1]
    simp only [umbrellaBlock_zero, umbrellaBlock_one, Set.compl_empty, Set.inter_univ,
      Set.empty_inter, Set.inter_empty, measureReal_empty, umbrellaUniformProb_real_singleton,
      umbrellaUniformProb_real_umbrellaZ0, umbrellaUniformProb_real_umbrellaZ1]; norm_num

/-- Counterexample on `UmbrellaSpace` with `H = {(false, true), (true, true)}` and `A = H` showing
$\psi_{\mathcal{Z}}(H) = H^c$ and $P_{\psi_{\mathcal{Z}}}(H \mid H) = [1, 1]$, while the unreduced
$(\psi_{\mathcal{Z}}(A))^c$ expression gives right endpoint $2 > 1$ and mass $1 / 2$. -/
theorem umbrella_line530_literal_counterexample :
    let P := umbrellaUniformProb; let ψ := zCompl umbrellaPartition
    let H : Set UmbrellaSpace := {(false, true), (true, true)}
    ψ H = Hᶜ ∧ P H ≠ 0 ∧ condIntervalProbOfWeakCompl P ψ H H = NonemptyInterval.pure 1 ∧
      (P[|H]).real H + (P[|H]).real (ψ H)ᶜ = 2 ∧
      P.real ((ψ H)ᶜ ∩ H) = 1 / 2 ∧ P ((ψ H)ᶜ ∩ H) ≠ 0 := by
  intro P ψ H
  have hψH_compl : (ψ H)ᶜ = H := by
    rw [compl_zCompl_eq_union_uncertainSet, uncertainSet_umbrella_pair_tt, Set.union_empty]
  have hPH_real : P.real H = 1 / 2 := umbrella_pair_tt_real
  have hPH : P H ≠ 0 := by rw [← measureReal_ne_zero_iff, hPH_real]; norm_num
  have hself : (P[|H]).real H = 1 := by
    rw [Measure.real, cond_apply_self hPH (measure_ne_top P H), ENNReal.toReal_one]
  refine ⟨compl_inj_iff.mp (by rw [hψH_compl, compl_compl]), hPH, ?_,
    by rw [hψH_compl, hself]; norm_num, by rw [hψH_compl, Set.inter_self, hPH_real],
    by rw [hψH_compl, Set.inter_self]; exact hPH⟩
  have h := condIntervalProbOfWeakCompl_compl_apply P ψ (H := H) (hψH_compl.symm ▸ hPH)
  rwa [hψH_compl] at h

/-- `umbrellaUnanimityCapacity` is a superadditive capacity on `UmbrellaSpace`. -/
theorem isSuperadditiveCapacity_umbrellaUnanimityCapacity :
    IsSuperadditiveCapacity umbrellaUnanimityCapacity := by
  refine ⟨umbrellaUnanimityCapacity_not_atom_snd_and_not_antitone.1, fun H _ ↦ ?_⟩
  rw [umbrellaUnanimityCapacity_def, umbrellaUnanimityCapacity_def]; split_ifs with h1 h2 h2
  exacts [False.elim ((Set.univ_nonempty (α := UmbrellaSpace)).ne_empty
    (by simpa [h1] using h2.symm)), by norm_num, by norm_num, by norm_num]
/-- Non-Bayesian witness: `umbrellaUnanimityCapacity` is superadditive with $\nu(Z_0^c) \neq 1$, yet
`fun A ↦ dempsterShaferCond umbrellaUnanimityCapacity A umbrellaZ0` is strictly superadditive and
agrees with no probability measure. -/
theorem umbrellaUnanimityCapacity_dempsterShaferCond_not_additive :
    let ν := umbrellaUnanimityCapacity
    IsSuperadditiveCapacity ν ∧ ν umbrellaZ0ᶜ ≠ 1 ∧
      Disjoint ({(false, true)} : Set UmbrellaSpace) {(true, false)} ∧
      dempsterShaferCond ν {(false, true)} umbrellaZ0 = 0 ∧
      dempsterShaferCond ν {(true, false)} umbrellaZ0 = 0 ∧
      dempsterShaferCond ν ({(false, true)} ∪ {(true, false)}) umbrellaZ0 = 1 ∧
      ¬ ∃ μ : Measure UmbrellaSpace, IsProbabilityMeasure μ ∧
        ∀ A, dempsterShaferCond ν A umbrellaZ0 = μ.real A := by
  intro ν
  have hnot_univ {S : Set UmbrellaSpace} {x : UmbrellaSpace} (hx : x ∉ S) : ν S = 0 := by
    dsimp only [ν]; rw [umbrellaUnanimityCapacity_def]; split_ifs with h
    exacts [False.elim (hx (h ▸ Set.mem_univ x)), rfl]
  have hZc : ν umbrellaZ0ᶜ = 0 := hnot_univ (x := (false, true)) (by simp [umbrellaZ0_def])
  have h1 : dempsterShaferCond ν {(false, true)} umbrellaZ0 = 0 := by
    rw [dempsterShaferCond_def, hZc, hnot_univ (x := (true, false)) (by simp [umbrellaZ0_def])]
    norm_num
  have h2 : dempsterShaferCond ν {(true, false)} umbrellaZ0 = 0 := by
    rw [dempsterShaferCond_def, hZc, hnot_univ (x := (false, true)) (by simp [umbrellaZ0_def])]
    norm_num
  have h12 : dempsterShaferCond ν ({(false, true)} ∪ {(true, false)}) umbrellaZ0 = 1 := by
    have hunion : (({(false, true)} ∪ {(true, false)}) ∩ umbrellaZ0) ∪ umbrellaZ0ᶜ = Set.univ := by
      ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [umbrellaZ0_def]
    rw [dempsterShaferCond_def, hunion, hZc]; dsimp only [ν]; rw [umbrellaUnanimityCapacity_def]
    simp
  refine ⟨isSuperadditiveCapacity_umbrellaUnanimityCapacity, by rw [hZc]; norm_num, by simp,
    h1, h2, h12, fun ⟨μ, _, heq⟩ ↦ ?_⟩
  have hadd := measureReal_union (μ := μ)
    (by simp : Disjoint ({(false, true)} : Set UmbrellaSpace) {(true, false)}) .of_discrete
  rw [← heq, ← heq, ← heq, h1, h2, h12] at hadd; norm_num at hadd

/-- Counterexample on `UmbrellaSpace` showing that for $Q = P_{\psi_{\mathcal{Z}}}$ and
`H = {(false, true), (true, true)}`, $|Q(H)| = 0$ and $Q_l(H) = 1 / 2$ yet
`(zeroWidthRatioCondProb Q {(false, true)} H).snd = 3 / 2 > 1`, failing `IsIntervalProbMeasure`. -/
theorem umbrella_zeroWidthRatioCondProb_counterexample :
    let Q := intervalProbOfWeakCompl umbrellaUniformProb (zCompl umbrellaPartition)
    let H : Set UmbrellaSpace := {(false, true), (true, true)}
    let A : Set UmbrellaSpace := {(false, true)}
    IsIntervalProbMeasure Q ∧ (Q H).length = 0 ∧ (Q H).fst = 1 / 2 ∧
      (zeroWidthRatioCondProb Q A H).snd = 3 / 2 ∧ 1 < (zeroWidthRatioCondProb Q A H).snd ∧
      ¬ IsIntervalProbMeasure (fun E ↦ zeroWidthRatioCondProb Q E H) := by
  intro Q H A
  have hQ : IsIntervalProbMeasure Q :=
    isIntervalProbMeasure_intervalProbOfWeakCompl umbrella_isWeakComplementation
  have hlen : (Q H).length = 0 := by
    rw [intervalProbOfWeakCompl_length, uncertainSet_umbrella_pair_tt, measureReal_empty]
  have hfst_H : (Q H).fst = 1 / 2 := by
    rw [intervalProbOfWeakCompl_fst]; exact umbrella_pair_tt_real
  have hsnd_AH : (zeroWidthRatioCondProb Q A H).snd = 3 / 2 := by
    have hinter : A ∩ H = A := by ext x; simp [A, H]
    rw [zeroWidthRatioCondProb_snd Q A (hfst_H.symm ▸ by norm_num), hinter, hfst_H,
      intervalProbOfWeakCompl_snd, uncertainSet_umbrella_false_true,
      umbrellaUniformProb_real_singleton, umbrellaUniformProb_real_umbrellaZ1]; norm_num
  refine ⟨hQ, hlen, hfst_H, hsnd_AH, by rw [hsnd_AH]; norm_num, fun hI ↦ ?_⟩
  linarith [hI.snd_le_one (H := A) .of_discrete, hsnd_AH]

end Papers.arxiv_2402_02556
