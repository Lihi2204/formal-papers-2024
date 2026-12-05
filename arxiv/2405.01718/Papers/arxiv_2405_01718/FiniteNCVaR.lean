module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Ni and Lifeng Lai, "Robust Risk-Sensitive Reinforcement Learning with Conditional
Value-at-Risk", arXiv:2405.01718 (v1), https://arxiv.org/abs/2405.01718. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Control.PiecewiseLinear
public import Papers.arxiv_2405_01718.Defs

import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Finite-State NCVaR, Perturbation Sets, and Budget Witnesses

Finite-state Nested Conditional Value-at-Risk (`finNCVaR`), trajectory-level $\mathrm{NCVaR}$
objectives (`ncvarTrajectoryPolicyVal`, `ncvarTrajectoryOptVal`), one-step likelihood-ratio
perturbation sets (`ncvarXiSet`), equivalence to probability-weighted box constraints
(`ncvarXiSetEquivWeightedBox`), and concrete witnesses for `IsDecisionDependentBudget` on
`Fin 2 × Bool` from Xinyi Ni and Lifeng Lai, *Robust Risk-Sensitive Reinforcement Learning with
Conditional Value-at-Risk* (`arXiv:2405.01718v1`).

## Main declarations

* `finNCVaRAmbiguitySet`, `finNCVaR`,
  `convex_finNCVaRAmbiguitySet`,
  `isClosed_finNCVaRAmbiguitySet`,
  `isCompact_finNCVaRAmbiguitySet`,
  `finNCVaRAmbiguitySet_nonempty_iff`, `finNCVaR_eq_ncvar`,
  `finNCVaR_const_eq_finCVaR`, `ncvarTrajectoryPolicyVal`,
  `ncvarTrajectoryOptVal`.
* `ncvarXiSet`, `convex_ncvarXiSet`,
  `isClosed_ncvarXiSet`, `isCompact_ncvarXiSet`,
  `nonempty_ncvarXiSet_iff`, `ncvarXiSetEquivWeightedBox`.
* `exists_isDecisionDependentBudget_fin2_bool`,
  `exists_not_isDecisionDependentBudget_fin2_bool`.

## Source correspondence

* Section 4: Assumption `\label{asu:budget}`
  (`exists_isDecisionDependentBudget_fin2_bool`), Definition `\label{def:NCVaR}` /
  `\eqref{eq:ncvar_def}` (`finNCVaRAmbiguitySet`, `finNCVaR`, `finNCVaR_eq_ncvar`),
  `\eqref{eq:ncvar_prob}` (`ncvarTrajectoryPolicyVal`, `ncvarTrajectoryOptVal`), and Theorem
  `\label{thm:EVaRdec}` (`ncvarXiSet`, `ncvarXiSetEquivWeightedBox`).
-/

public section

open Filter MeasureTheory Set ProbabilityTheory PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2405_01718

universe u

section FiniteNCVaR

private lemma fin_pmf_ac_of_zero {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hqp : ∀ ω, p ω = 0 → q ω = 0) : hq.toPMF.toMeasure ≪ hp.toPMF.toMeasure := by
  classical
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  rw [PMF.toMeasure_apply_fintype] at hs ⊢
  refine Finset.sum_eq_zero fun ω _ ↦ ?_
  by_cases hω : ω ∈ s
  · have hle_sum : hp.toPMF ω ≤ ∑ ω' : Ω, s.indicator hp.toPMF ω' := by
      simpa [hω] using Finset.single_le_sum (f := fun ω' : Ω ↦ s.indicator hp.toPMF ω')
        (fun _ _ ↦ bot_le) (Finset.mem_univ ω)
    have hP0 : hp.toPMF ω = 0 := le_antisymm (hle_sum.trans_eq hs) bot_le
    have hp0 : p ω = 0 := by
      have h1 : (hp.toPMF ω).toReal = 0 := by simp [hP0]
      rwa [hp.toReal_toPMF_apply] at h1
    simp [hω, hqp ω hp0]
  · simp [hω]

private lemma fin_integral_pmf_mul {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {q : Ω → ℝ} (hq : IsProbDist q) (Z : Ω → ℝ) :
    ∫ ω, Z ω ∂hq.toPMF.toMeasure = ∑ ω, q ω * Z ω := by
  let _ : IsProbabilityMeasure hq.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure hq.toPMF
  rw [integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun ω _ ↦ by
    rw [MeasureTheory.measureReal_def,
      PMF.toMeasure_apply_singleton _ ω (measurableSet_singleton ω),
      hq.toReal_toPMF_apply, smul_eq_mul]

private lemma fin_isProbDist_of_measure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (Q : Measure Ω) [IsProbabilityMeasure Q] :
    IsProbDist (fun ω ↦ (Q {ω}).toReal) :=
  ⟨fun _ ↦ ENNReal.toReal_nonneg, by
    rw [← ENNReal.toReal_sum (fun ω _ ↦ measure_ne_top Q {ω}), sum_measure_singleton,
      Finset.coe_univ, measure_univ, ENNReal.toReal_one]⟩

private lemma fin_measure_eq_pmf {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (Q : Measure Ω) [IsProbabilityMeasure Q] :
    (fin_isProbDist_of_measure Q).toPMF.toMeasure = Q :=
  Measure.ext_of_singleton fun ω ↦ by
    rw [PMF.toMeasure_apply_singleton _ ω (measurableSet_singleton ω),
      (fin_isProbDist_of_measure Q).toPMF_apply, ENNReal.ofReal_toReal (measure_ne_top Q {ω})]

private lemma fin_rnDeriv_toReal_eq_div {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {ω : Ω} (hp_pos : 0 < p ω) :
    (hq.toPMF.toMeasure.rnDeriv hp.toPMF.toMeasure ω).toReal = q ω / p ω := by
  have hPne : hp.toPMF.toMeasure {ω} ≠ 0 := by
    rw [PMF.toMeasure_apply_singleton _ ω (measurableSet_singleton ω), hp.toPMF_apply]
    exact (ENNReal.ofReal_pos.mpr hp_pos).ne'
  rw [Measure.rnDeriv_eq_measure_singleton_div hPne (measure_ne_top _ _), ENNReal.toReal_div,
    PMF.toMeasure_apply_singleton _ ω (measurableSet_singleton ω),
    PMF.toMeasure_apply_singleton _ ω (measurableSet_singleton ω),
    hq.toReal_toPMF_apply, hp.toReal_toPMF_apply]

/-- Finite-state $\mathrm{NCVaR}$ ambiguity set around probability distribution $p : \Omega \to
\mathbb{R}$ at confidence level $\alpha$ and budget $\kappa : \Omega \to \mathbb{R}$. -/
def finNCVaRAmbiguitySet {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (α : ℝ)
    (κ : Ω → ℝ) : Set (Ω → ℝ) :=
  {q : Ω → ℝ | IsProbDist q ∧ ∀ ω, q ω ≤ (κ ω / α) * p ω}

lemma finNCVaRAmbiguitySet_def {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (α : ℝ) (κ : Ω → ℝ) :
    finNCVaRAmbiguitySet p α κ = {q : Ω → ℝ | IsProbDist q ∧ ∀ ω, q ω ≤ (κ ω / α) * p ω} := by
  rfl

@[simp, grind =] lemma mem_finNCVaRAmbiguitySet_iff {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    {α : ℝ} {κ : Ω → ℝ} {q : Ω → ℝ} :
    q ∈ finNCVaRAmbiguitySet p α κ ↔ IsProbDist q ∧ ∀ ω, q ω ≤ (κ ω / α) * p ω := by rfl

/-- Finite-state Nested Conditional Value-at-Risk ($\mathrm{NCVaR}$) of $Z : \Omega \to \mathbb{R}$
under probability distribution $p$, confidence level $\alpha$, and budget $\kappa$. -/
noncomputable def finNCVaR {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (α : ℝ)
    (κ : Ω → ℝ) (Z : Ω → ℝ) : ℝ :=
  sSup ((fun q : Ω → ℝ ↦ ∑ ω, q ω * Z ω) '' finNCVaRAmbiguitySet p α κ)

lemma finNCVaR_def {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (α : ℝ) (κ : Ω → ℝ) (Z : Ω → ℝ) :
    finNCVaR p α κ Z =
      sSup ((fun q : Ω → ℝ ↦ ∑ ω, q ω * Z ω) '' finNCVaRAmbiguitySet p α κ) := by rfl

@[simp, grind =] lemma finNCVaR_apply {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (α : ℝ)
    (κ : Ω → ℝ) (Z : Ω → ℝ) : finNCVaR p α κ Z =
      sSup ((fun q : Ω → ℝ ↦ ∑ ω, q ω * Z ω) '' finNCVaRAmbiguitySet p α κ) := by rfl

/-- `finNCVaRAmbiguitySet p α κ` is convex in `Ω → ℝ`. -/
theorem convex_finNCVaRAmbiguitySet {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (α : ℝ)
    (κ : Ω → ℝ) : Convex ℝ (finNCVaRAmbiguitySet p α κ) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  rw [mem_finNCVaRAmbiguitySet_iff] at hq₁ hq₂ ⊢
  refine ⟨⟨fun ω ↦ add_nonneg (mul_nonneg ha (hq₁.1.nonneg ω)) (mul_nonneg hb (hq₂.1.nonneg ω)),
      ?_⟩, fun ω ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hq₁.1.sum_eq_one, hq₂.1.sum_eq_one, mul_one]
    exact hab
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * q₁ ω + b * q₂ ω
        ≤ a * ((κ ω / α) * p ω) + b * ((κ ω / α) * p ω) :=
          add_le_add (mul_le_mul_of_nonneg_left (hq₁.2 ω) ha)
            (mul_le_mul_of_nonneg_left (hq₂.2 ω) hb)
      _ = (κ ω / α) * p ω := by rw [← add_mul, hab, one_mul]

/-- `finNCVaRAmbiguitySet p α κ` is closed in the product topology on `Ω → ℝ`. -/
theorem isClosed_finNCVaRAmbiguitySet {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (α : ℝ)
    (κ : Ω → ℝ) : IsClosed (finNCVaRAmbiguitySet p α κ) := by
  have heq : finNCVaRAmbiguitySet p α κ =
      (⋂ ω : Ω, {q : Ω → ℝ | 0 ≤ q ω}) ∩ {q : Ω → ℝ | ∑ ω : Ω, q ω = 1} ∩
        ⋂ ω : Ω, {q : Ω → ℝ | q ω ≤ (κ ω / α) * p ω} := by
    ext q; simp [finNCVaRAmbiguitySet_def, isProbDist_iff, and_assoc]
  rw [heq]
  exact ((isClosed_iInter fun ω ↦ isClosed_le continuous_const (continuous_apply ω)).inter
    (isClosed_eq (by fun_prop) continuous_const)).inter
    (isClosed_iInter fun ω ↦ isClosed_le (continuous_apply ω) continuous_const)

/-- `finNCVaRAmbiguitySet p α κ` is compact in the product topology on `Ω → ℝ`. -/
theorem isCompact_finNCVaRAmbiguitySet {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (α : ℝ)
    (κ : Ω → ℝ) : IsCompact (finNCVaRAmbiguitySet p α κ) :=
  (isCompact_univ_pi fun _ : Ω ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_finNCVaRAmbiguitySet p α κ) fun _ hq ω _ ↦
      (mem_finNCVaRAmbiguitySet_iff.mp hq).1.mem_Icc ω

/-- Feasibility characterization of `finNCVaRAmbiguitySet p α κ`: for a probability distribution
$p$, $0 < \alpha$, and nonnegative $\kappa$, the ambiguity set is nonempty if and only if
$\alpha \le \sum_\omega p(\omega) \kappa(\omega)$. -/
theorem finNCVaRAmbiguitySet_nonempty_iff {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : IsProbDist p) {α : ℝ} (hα : 0 < α) {κ : Ω → ℝ} (hκ : ∀ ω, 0 ≤ κ ω) :
    (finNCVaRAmbiguitySet p α κ).Nonempty ↔ α ≤ ∑ ω, p ω * κ ω := by
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun hsum ↦ ?_⟩
  · rw [mem_finNCVaRAmbiguitySet_iff] at hq
    have h1 : (1 : ℝ) ≤ (∑ ω, p ω * κ ω) / α := by
      calc (1 : ℝ) = ∑ ω, q ω := hq.1.sum_eq_one.symm
        _ ≤ ∑ ω, (κ ω / α) * p ω := Finset.sum_le_sum fun ω _ ↦ hq.2 ω
        _ = (∑ ω, p ω * κ ω) / α := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun ω _ ↦ by ring
    exact (one_le_div hα).mp h1
  · set M : ℝ := ∑ ω, p ω * κ ω
    have hM : 0 < M := hα.trans_le hsum
    refine ⟨fun ω ↦ (p ω * κ ω) / M, mem_finNCVaRAmbiguitySet_iff.mpr
      ⟨⟨fun ω ↦ div_nonneg (mul_nonneg (hp.nonneg ω) (hκ ω)) hM.le, ?_⟩, fun ω ↦ ?_⟩⟩
    · rw [← Finset.sum_div, div_self hM.ne']
    · have hinv : M⁻¹ ≤ α⁻¹ := inv_anti₀ hα hsum
      calc (p ω * κ ω) / M = (κ ω * M⁻¹) * p ω := by ring
        _ ≤ (κ ω * α⁻¹) * p ω :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (hκ ω)) (hp.nonneg ω)
        _ = (κ ω / α) * p ω := by ring

private lemma mem_ncvarRiskBudget_toPMF {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (α : ℝ) (κ : Ω → ℝ) (hle : ∀ ω, q ω ≤ (κ ω / α) * p ω) :
    hq.toPMF.toMeasure ∈ ncvarRiskBudget hp.toPMF.toMeasure α κ := by
  classical
  rw [mem_ncvarRiskBudget_iff]
  set P := hp.toPMF.toMeasure
  refine ⟨PMF.toMeasure.isProbabilityMeasure hq.toPMF, fin_pmf_ac_of_zero hp hq fun ω hp0 ↦
    le_antisymm ((hle ω).trans_eq (by rw [hp0, mul_zero])) (hq.nonneg ω), ?_⟩
  rw [ae_iff, PMF.toMeasure_apply_fintype]
  refine Finset.sum_eq_zero fun ω _ ↦ ?_
  rw [Set.indicator_apply]; split_ifs with hmem
  · simp only [Set.mem_ofPred_eq, not_le] at hmem
    by_cases hp0 : p ω = 0
    · simp [hp0]
    · have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm hp0)
      exact absurd (by rw [fin_rnDeriv_toReal_eq_div hp hq hp_pos, div_le_iff₀ hp_pos]; exact hle ω)
        hmem.not_ge
  · rfl

private lemma exists_finNCVaRAmbiguitySet_of_mem {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    {α : ℝ} {κ : Ω → ℝ} {Q : Measure Ω} (hQ : Q ∈ ncvarRiskBudget hp.toPMF.toMeasure α κ) :
    ∃ q ∈ finNCVaRAmbiguitySet p α κ, ∃ hq : IsProbDist q, hq.toPMF.toMeasure = Q := by
  classical
  rw [mem_ncvarRiskBudget_iff] at hQ
  obtain ⟨hQ_prob, hQP, hrn⟩ := hQ; set P := hp.toPMF.toMeasure
  let q : Ω → ℝ := fun ω ↦ (Q {ω}).toReal
  have hq : IsProbDist q := fin_isProbDist_of_measure Q
  have hmeasure_eq : hq.toPMF.toMeasure = Q := fin_measure_eq_pmf Q
  refine ⟨q, mem_finNCVaRAmbiguitySet_iff.mpr ⟨hq, fun ω ↦ ?_⟩, hq, hmeasure_eq⟩
  by_cases hp0 : p ω = 0
  · have hP0 : P {ω} = 0 := by
      rw [PMF.toMeasure_apply_singleton _ ω (measurableSet_singleton ω)]; simp [hp0]
    simp [q, hQP hP0, hp0]
  · have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm hp0)
    have hPne : P {ω} ≠ 0 := by
      rw [PMF.toMeasure_apply_singleton _ ω (measurableSet_singleton ω), hp.toPMF_apply]
      exact (ENNReal.ofReal_pos.mpr hp_pos).ne'
    have hrn_ω : (Q.rnDeriv P ω).toReal ≤ κ ω / α := by
      by_contra! hgt
      exact hPne (le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr
        (by simpa using hgt))).trans_eq (ae_iff.mp hrn)) bot_le)
    have hrn_eq : (Q.rnDeriv P ω).toReal = q ω / p ω := by
      simpa [hmeasure_eq] using fin_rnDeriv_toReal_eq_div hp hq hp_pos
    rwa [hrn_eq, div_le_iff₀ hp_pos] at hrn_ω

/-- **Bridge identifying `finNCVaR` with measure-theoretic `ncvar`** on finite discrete spaces.
-/
theorem finNCVaR_eq_ncvar {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    (α : ℝ) (κ Z : Ω → ℝ) :
    finNCVaR p α κ Z = ncvar hp.toPMF.toMeasure α κ Z := by
  let _ : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure hp.toPMF
  rw [finNCVaR_apply, ncvar_apply]
  congr 1; ext y; simp only [Set.mem_image]
  constructor
  · rintro ⟨q, hq_mem, rfl⟩
    rw [mem_finNCVaRAmbiguitySet_iff] at hq_mem
    exact ⟨hq_mem.1.toPMF.toMeasure, mem_ncvarRiskBudget_toPMF hp hq_mem.1 α κ hq_mem.2,
      fin_integral_pmf_mul hq_mem.1 Z⟩
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨q, hq_mem, hq, rfl⟩ := exists_finNCVaRAmbiguitySet_of_mem hp hQ
    exact ⟨q, hq_mem, (fin_integral_pmf_mul hq Z).symm⟩

/-- With a constant budget $\kappa(\omega) \equiv K$ satisfying $0 < \alpha \le K$,
`finNCVaR p α (fun _ ↦ K) Z` reduces to `finCVaR p (1 - α / K) Z`. -/
theorem finNCVaR_const_eq_finCVaR {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {p : Ω → ℝ} (hp : IsProbDist p) {α : ℝ} (K : ℝ) (hα : 0 < α) (hK : α ≤ K) (Z : Ω → ℝ) :
    finNCVaR p α (fun _ ↦ K) Z = finCVaR p (1 - α / K) Z := by
  have hset : finNCVaRAmbiguitySet p α (fun _ ↦ K) = finRnAmbiguitySet p (α / K)⁻¹ := by
    ext q; simp [inv_div]
  rw [finNCVaR_apply, hset]
  rcases hK.eq_or_lt with rfl | hlt
  · have h1 : (α / α)⁻¹ = 1 := by rw [div_self hα.ne', inv_one]
    have h0 : 1 - α / α = 0 := by rw [div_self hα.ne', sub_self]
    rw [h1, h0, finCVaR_of_nonpos p le_rfl Z, ← sum_mul_eq_sSup_finRnAmbiguitySet_one hp Z]
  · have hK_pos : 0 < K := hα.trans hlt
    exact (finCVaR_eq_sSup_finRnAmbiguitySet hp ⟨div_pos hα hK_pos, (div_lt_one hK_pos).mpr hlt⟩
      Z).symm

private lemma self_mem_finNCVaRAmbiguitySet {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : IsProbDist p) {α : ℝ} (hα : 0 < α) {κ : Ω → ℝ} (hκ : ∀ ω, α ≤ κ ω) :
    p ∈ finNCVaRAmbiguitySet p α κ :=
  mem_finNCVaRAmbiguitySet_iff.mpr ⟨hp, fun ω ↦
    le_mul_of_one_le_left (hp.nonneg ω) ((one_le_div hα).mpr (hκ ω))⟩

private lemma bddAbove_finNCVaR_image {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (α : ℝ)
    (κ Z : Ω → ℝ) :
    BddAbove ((fun q : Ω → ℝ ↦ ∑ ω, q ω * Z ω) '' finNCVaRAmbiguitySet p α κ) :=
  ((isCompact_finNCVaRAmbiguitySet p α κ).image (by fun_prop)).bddAbove

private lemma sum_mul_le_finNCVaR {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {α : ℝ} {κ : Ω → ℝ}
    (p_mem : p ∈ finNCVaRAmbiguitySet p α κ) (Z : Ω → ℝ) {q : Ω → ℝ}
    (hq : q ∈ finNCVaRAmbiguitySet p α κ) :
    ∑ ω, q ω * Z ω ≤ finNCVaR p α κ Z := by
  have _ := p_mem
  rw [finNCVaR_apply]
  exact le_csSup (bddAbove_finNCVaR_image p α κ Z) ⟨q, hq, rfl⟩

private lemma finNCVaR_le_of_forall {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : IsProbDist p) {α : ℝ} (hα : 0 < α) {κ : Ω → ℝ} (hκ : ∀ ω, α ≤ κ ω)
    (Z : Ω → ℝ) {b : ℝ} (hb : ∀ q ∈ finNCVaRAmbiguitySet p α κ, ∑ ω, q ω * Z ω ≤ b) :
    finNCVaR p α κ Z ≤ b := by
  rw [finNCVaR_apply]
  exact csSup_le ⟨∑ ω, p ω * Z ω, ⟨p, self_mem_finNCVaRAmbiguitySet hp hα hκ, rfl⟩⟩
    (by rintro _ ⟨q, hq, rfl⟩; exact hb q hq)

/-- **Monotonicity of finite-state $\mathrm{NCVaR}$** whenever $0 < \alpha \le \kappa$. -/
theorem finNCVaR_mono {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    {α : ℝ} (hα : 0 < α) {κ : Ω → ℝ} (hκ : ∀ ω, α ≤ κ ω)
    {X Y : Ω → ℝ} (hXY : X ≤ Y) : finNCVaR p α κ X ≤ finNCVaR p α κ Y :=
  finNCVaR_le_of_forall hp hα hκ X fun _ hq ↦
    (Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hXY ω)
      ((mem_finNCVaRAmbiguitySet_iff.mp hq).1.nonneg ω)).trans
      (sum_mul_le_finNCVaR (self_mem_finNCVaRAmbiguitySet hp hα hκ) Y hq)

/-- **Cash-translation equivariance of finite-state $\mathrm{NCVaR}$** whenever
$0 < \alpha \le \kappa$. -/
theorem finNCVaR_add_const {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    {α : ℝ} (hα : 0 < α) {κ : Ω → ℝ} (hκ : ∀ ω, α ≤ κ ω) (X : Ω → ℝ) (c : ℝ) :
    finNCVaR p α κ (fun ω ↦ X ω + c) = finNCVaR p α κ X + c := by
  have hshift : ∀ q ∈ finNCVaRAmbiguitySet p α κ,
      ∑ ω, q ω * (X ω + c) = (∑ ω, q ω * X ω) + c := fun q hq ↦ by
    have hq1 := (mem_finNCVaRAmbiguitySet_iff.mp hq).1.sum_eq_one
    calc ∑ ω, q ω * (X ω + c)
        = (∑ ω, q ω * X ω) + (∑ ω, q ω) * c := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      _ = (∑ ω, q ω * X ω) + c := by rw [hq1, one_mul]
  have hp_mem := self_mem_finNCVaRAmbiguitySet hp hα hκ
  refine le_antisymm
    (finNCVaR_le_of_forall hp hα hκ (fun ω ↦ X ω + c) fun q hq ↦ by
      rw [hshift q hq]; linarith [sum_mul_le_finNCVaR hp_mem X hq])
    (by
      have h2 := finNCVaR_le_of_forall hp hα hκ X (b := finNCVaR p α κ (fun ω ↦ X ω + c) - c)
        fun q hq ↦ by
          rw [le_sub_iff_add_le, ← hshift q hq]
          exact sum_mul_le_finNCVaR hp_mem (fun ω ↦ X ω + c) hq
      linarith)

/-- **Positive homogeneity of finite-state $\mathrm{NCVaR}$** for $0 \le c$ whenever
$0 < \alpha \le \kappa$. -/
theorem finNCVaR_const_smul_of_nonneg {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    {α : ℝ} (hα : 0 < α) {κ : Ω → ℝ} (hκ : ∀ ω, α ≤ κ ω) (X : Ω → ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    finNCVaR p α κ (c • X) = c * finNCVaR p α κ X := by
  have hp_mem := self_mem_finNCVaRAmbiguitySet hp hα hκ
  rcases hc.eq_or_lt with rfl | hc_pos
  · have h0 : (0 : ℝ) • X = fun _ ↦ 0 := by ext ω; simp
    rw [h0, zero_mul]
    exact le_antisymm
      (finNCVaR_le_of_forall hp hα hκ (fun _ ↦ 0) fun q _ ↦ by simp)
      (by simpa using sum_mul_le_finNCVaR hp_mem (fun _ ↦ 0) hp_mem)
  · have hsmul : ∀ q : Ω → ℝ, ∑ ω, q ω * (c • X) ω = c * ∑ ω, q ω * X ω := fun q ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]; ring
    have h2 := finNCVaR_le_of_forall hp hα hκ X (b := finNCVaR p α κ (c • X) / c) fun q hq ↦ by
      rw [le_div_iff₀' hc_pos, ← hsmul q]; exact sum_mul_le_finNCVaR hp_mem (c • X) hq
    exact le_antisymm
      (finNCVaR_le_of_forall hp hα hκ (c • X) fun q hq ↦ by
        rw [hsmul q]; exact mul_le_mul_of_nonneg_left (sum_mul_le_finNCVaR hp_mem X hq) hc_pos.le)
      ((le_div_iff₀' hc_pos).mp h2)

/-- **Subadditivity of finite-state $\mathrm{NCVaR}$** whenever $0 < \alpha \le \kappa$. -/
theorem finNCVaR_add_le {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    {α : ℝ} (hα : 0 < α) {κ : Ω → ℝ} (hκ : ∀ ω, α ≤ κ ω) (X Y : Ω → ℝ) :
    finNCVaR p α κ (X + Y) ≤ finNCVaR p α κ X + finNCVaR p α κ Y := by
  have hp_mem := self_mem_finNCVaRAmbiguitySet hp hα hκ
  refine finNCVaR_le_of_forall hp hα hκ (X + Y) fun q hq ↦ ?_
  rw [show ∑ ω, q ω * (X + Y) ω = (∑ ω, q ω * X ω) + ∑ ω, q ω * Y ω by
    simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]]
  exact add_le_add (sum_mul_le_finNCVaR hp_mem X hq) (sum_mul_le_finNCVaR hp_mem Y hq)

/-- **Coherency of finite-state $\mathrm{NCVaR}$** (`IsCoherentRiskMeasure`) on `Ω → ℝ` whenever
$0 < \alpha \le \kappa(\omega)$ everywhere. -/
theorem isCoherentRiskMeasure_finNCVaR {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    {α : ℝ} (hα : 0 < α) {κ : Ω → ℝ} (hκ : ∀ ω, α ≤ κ ω) :
    IsCoherentRiskMeasure (1 : Ω → ℝ) (finNCVaR p α κ) := by
  rw [isCoherentRiskMeasure_def, isMonetaryRiskMeasure_def]
  refine ⟨⟨fun _ _ h ↦ finNCVaR_mono hp hα hκ h, fun X c ↦ ?_⟩,
    fun c hc X ↦ finNCVaR_const_smul_of_nonneg hp hα hκ X hc,
    fun X Y ↦ finNCVaR_add_le hp hα hκ X Y⟩
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one] using finNCVaR_add_const hp hα hκ X c

end FiniteNCVaR

section TrajectoryNCVaR

variable {S A : Type u} [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Countable S] [Countable A]

/-- Trajectory-level $\mathrm{NCVaR}$ policy evaluation for transition kernel $P$, stage cost
$C$, trajectory budget $\kappa : (\mathbb{N} \to S \times A) \to \mathbb{R}$, discount factor
$\gamma$, confidence level $\alpha$, policy $\pi$, and initial state $x_0$. -/
noncomputable def ncvarTrajectoryPolicyVal (P : S → A → PMF S) (C : S → A → ℝ)
    (κ : (ℕ → S × A) → ℝ) (γ α : ℝ) (π : MDP.HistoryPolicy S A) (x₀ : S) : ℝ :=
  ncvar (MDP.trajMeasure P π x₀) α κ (MDP.discountedReturn C γ)

lemma ncvarTrajectoryPolicyVal_def (P : S → A → PMF S) (C : S → A → ℝ)
    (κ : (ℕ → S × A) → ℝ) (γ α : ℝ) (π : MDP.HistoryPolicy S A) (x₀ : S) :
    ncvarTrajectoryPolicyVal P C κ γ α π x₀ =
      ncvar (MDP.trajMeasure P π x₀) α κ (MDP.discountedReturn C γ) := by rfl

@[simp, grind =] lemma ncvarTrajectoryPolicyVal_apply (P : S → A → PMF S) (C : S → A → ℝ)
    (κ : (ℕ → S × A) → ℝ) (γ α : ℝ) (π : MDP.HistoryPolicy S A) (x₀ : S) :
    ncvarTrajectoryPolicyVal P C κ γ α π x₀ =
      ncvar (MDP.trajMeasure P π x₀) α κ (MDP.discountedReturn C γ) := by rfl

/-- Trajectory-level optimal $\mathrm{NCVaR}$ value over history-dependent randomized policies. -/
noncomputable def ncvarTrajectoryOptVal (P : S → A → PMF S) (C : S → A → ℝ)
    (κ : (ℕ → S × A) → ℝ) (γ α : ℝ) (x₀ : S) : ℝ :=
  sInf (Set.range fun π : MDP.HistoryPolicy S A ↦ ncvarTrajectoryPolicyVal P C κ γ α π x₀)

lemma ncvarTrajectoryOptVal_def (P : S → A → PMF S) (C : S → A → ℝ)
    (κ : (ℕ → S × A) → ℝ) (γ α : ℝ) (x₀ : S) : ncvarTrajectoryOptVal P C κ γ α x₀ =
      sInf (Set.range fun π : MDP.HistoryPolicy S A ↦ ncvarTrajectoryPolicyVal P C κ γ α π x₀) := by
  rfl

@[simp, grind =] lemma ncvarTrajectoryOptVal_apply (P : S → A → PMF S) (C : S → A → ℝ)
    (κ : (ℕ → S × A) → ℝ) (γ α : ℝ) (x₀ : S) : ncvarTrajectoryOptVal P C κ γ α x₀ =
      sInf (Set.range fun π : MDP.HistoryPolicy S A ↦ ncvarTrajectoryPolicyVal P C κ γ α π x₀) := by
  rfl

end TrajectoryNCVaR

section NCVaRPerturbationSet

/-- One-step $\mathrm{NCVaR}$ transition likelihood-ratio perturbation set around nominal
next-state distribution $p : S \to \mathbb{R}$ at confidence level $y$ and state-action budget
$\kappa_{x,a}$. -/
def ncvarXiSet {S : Type*} [Fintype S] (y κxa : ℝ) (p : S → ℝ) : Set (S → ℝ) :=
  {ξ : S → ℝ | (∀ x', 0 ≤ ξ x' ∧ ξ x' ≤ κxa / y) ∧ ∑ x', ξ x' * p x' = 1}

lemma ncvarXiSet_def {S : Type*} [Fintype S] (y κxa : ℝ) (p : S → ℝ) :
    ncvarXiSet y κxa p =
      {ξ : S → ℝ | (∀ x', 0 ≤ ξ x' ∧ ξ x' ≤ κxa / y) ∧ ∑ x', ξ x' * p x' = 1} := by rfl

@[simp, grind =] lemma mem_ncvarXiSet_iff {S : Type*} [Fintype S] {y κxa : ℝ} {p : S → ℝ}
    {ξ : S → ℝ} :
    ξ ∈ ncvarXiSet y κxa p ↔ (∀ x', 0 ≤ ξ x' ∧ ξ x' ≤ κxa / y) ∧ ∑ x', ξ x' * p x' = 1 := by
  rfl

/-- `ncvarXiSet y κxa p` is convex in `S → ℝ`. -/
theorem convex_ncvarXiSet {S : Type*} [Fintype S] (y κxa : ℝ) (p : S → ℝ) :
    Convex ℝ (ncvarXiSet y κxa p) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ a b ha hb hab
  rw [mem_ncvarXiSet_iff] at hξ₁ hξ₂ ⊢
  refine ⟨fun x' ↦ ⟨add_nonneg (mul_nonneg ha (hξ₁.1 x').1) (mul_nonneg hb (hξ₂.1 x').1), ?_⟩, ?_⟩
  · calc a * ξ₁ x' + b * ξ₂ x'
        ≤ a * (κxa / y) + b * (κxa / y) :=
          add_le_add (mul_le_mul_of_nonneg_left (hξ₁.1 x').2 ha)
            (mul_le_mul_of_nonneg_left (hξ₂.1 x').2 hb)
      _ = κxa / y := by rw [← add_mul, hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ x', (a * ξ₁ x' + b * ξ₂ x') * p x'
        = a * ∑ x', ξ₁ x' * p x' + b * ∑ x', ξ₂ x' * p x' := by
          simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
          exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun x' _ ↦ by ring)
            (Finset.sum_congr rfl fun x' _ ↦ by ring)
      _ = 1 := by rw [hξ₁.2, hξ₂.2, mul_one, mul_one, hab]

/-- `ncvarXiSet y κxa p` is closed in the product topology on `S → ℝ`. -/
theorem isClosed_ncvarXiSet {S : Type*} [Fintype S] (y κxa : ℝ) (p : S → ℝ) :
    IsClosed (ncvarXiSet y κxa p) := by
  have heq : ncvarXiSet y κxa p =
      (⋂ x' : S, {ξ : S → ℝ | 0 ≤ ξ x'}) ∩ (⋂ x' : S, {ξ : S → ℝ | ξ x' ≤ κxa / y}) ∩
        {ξ : S → ℝ | ∑ x' : S, ξ x' * p x' = 1} := by
    ext ξ; simp [ncvarXiSet_def, forall_and, and_assoc]
  rw [heq]
  exact ((isClosed_iInter fun x' ↦ isClosed_le continuous_const (continuous_apply x')).inter
    (isClosed_iInter fun x' ↦ isClosed_le (continuous_apply x') continuous_const)).inter
    (isClosed_eq (by fun_prop) continuous_const)

/-- `ncvarXiSet y κxa p` is compact in the product topology on `S → ℝ`. -/
theorem isCompact_ncvarXiSet {S : Type*} [Fintype S] (y κxa : ℝ) (p : S → ℝ) :
    IsCompact (ncvarXiSet y κxa p) :=
  (isCompact_univ_pi fun _ : S ↦ isCompact_Icc (a := (0 : ℝ)) (b := κxa / y)).of_isClosed_subset
    (isClosed_ncvarXiSet y κxa p) fun _ hξ x' _ ↦ (mem_ncvarXiSet_iff.mp hξ).1 x'

/-- Feasibility characterization of `ncvarXiSet y κxa p`: for a probability distribution $p$ and
$0 < y$, `ncvarXiSet y κxa p` is nonempty if and only if $y \le \kappa_{x,a}$. -/
theorem nonempty_ncvarXiSet_iff {S : Type*} [Fintype S] {y κxa : ℝ} (hy : 0 < y)
    {p : S → ℝ} (hp : IsProbDist p) :
    (ncvarXiSet y κxa p).Nonempty ↔ y ≤ κxa := by
  refine ⟨fun ⟨ξ, hξ⟩ ↦ ?_, fun hyκ ↦ ?_⟩
  · rw [mem_ncvarXiSet_iff] at hξ
    have h1 : (1 : ℝ) ≤ κxa / y := by
      calc (1 : ℝ) = ∑ x', ξ x' * p x' := hξ.2.symm
        _ ≤ ∑ x', (κxa / y) * p x' :=
            Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_right (hξ.1 x').2 (hp.nonneg x')
        _ = κxa / y := by rw [← Finset.mul_sum, hp.sum_eq_one, mul_one]
    exact (one_le_div hy).mp h1
  · exact ⟨fun _ ↦ 1, mem_ncvarXiSet_iff.mpr
      ⟨fun _ ↦ ⟨zero_le_one, (one_le_div hy).mpr hyκ⟩, by simp [hp.sum_eq_one]⟩⟩

/-- Explicit equivalence between `ncvarXiSet y κxa p` and
`weightedBoxConstraint p (fun _ ↦ κxa) y` for $0 < y$, given by scaling $\xi \mapsto y \cdot \xi$.
-/
noncomputable def ncvarXiSetEquivWeightedBox {S : Type*} [Fintype S] {y : ℝ} (hy : 0 < y)
    (κxa : ℝ) (p : S → ℝ) :
    ncvarXiSet y κxa p ≃ weightedBoxConstraint p (fun _ ↦ κxa) y where
  toFun ξ := ⟨fun x' ↦ y * ξ.1 x', by
    have hξ := mem_ncvarXiSet_iff.mp ξ.2
    rw [mem_weightedBoxConstraint_iff]
    refine ⟨fun x' ↦ ⟨mul_nonneg hy.le (hξ.1 x').1, ?_⟩, ?_⟩
    · exact (mul_le_mul_of_nonneg_left (hξ.1 x').2 hy.le).trans_eq (mul_div_cancel₀ κxa hy.ne')
    · calc ∑ x', p x' * (y * ξ.1 x') = y * ∑ x', ξ.1 x' * p x' := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x' _ ↦ by ring
        _ = y := by rw [hξ.2, mul_one]⟩
  invFun u := ⟨fun x' ↦ u.1 x' / y, by
    rw [mem_ncvarXiSet_iff]
    refine ⟨fun x' ↦ ⟨div_nonneg (u.2.1 x').1 hy.le, div_le_div_of_nonneg_right (u.2.1 x').2 hy.le⟩,
      ?_⟩
    calc ∑ x', (u.1 x' / y) * p x' = (∑ x', p x' * u.1 x') / y := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x' _ ↦ by ring
      _ = 1 := by rw [u.2.2, div_self hy.ne']⟩
  left_inv ξ := by ext x'; dsimp only; exact mul_div_cancel_left₀ (ξ.1 x') hy.ne'
  right_inv u := by ext x'; dsimp only; exact mul_div_cancel₀ (u.1 x') hy.ne'

@[simp, grind =] lemma ncvarXiSetEquivWeightedBox_apply {S : Type*} [Fintype S] {y : ℝ}
    (hy : 0 < y) (κxa : ℝ) (p : S → ℝ) (ξ : ncvarXiSet y κxa p) (x' : S) :
    (ncvarXiSetEquivWeightedBox hy κxa p ξ).1 x' = y * ξ.1 x' := by rfl

@[simp, grind =] lemma ncvarXiSetEquivWeightedBox_symm_apply {S : Type*} [Fintype S] {y : ℝ}
    (hy : 0 < y) (κxa : ℝ) (p : S → ℝ) (u : weightedBoxConstraint p (fun _ ↦ κxa) y)
    (x' : S) : ((ncvarXiSetEquivWeightedBox hy κxa p).symm u).1 x' = u.1 x' / y := by rfl

end NCVaRPerturbationSet

section BudgetWitnesses

/-- Positive witness for `IsDecisionDependentBudget` on `Fin 2 × Bool`. -/
theorem exists_isDecisionDependentBudget_fin2_bool :
    ∃ κ : Fin 2 → Bool → ℝ, IsDecisionDependentBudget κ 2 ∧ κ 0 true ≠ κ 0 false := by
  refine ⟨fun _ a ↦ if a then 2 else 3 / 2, isDecisionDependentBudget_iff.mpr
    ⟨by norm_num, fun _ a ↦ ?_⟩, by norm_num⟩
  cases a <;> constructor <;> norm_num

/-- Negative witness for `IsDecisionDependentBudget` on `Fin 2 × Bool`. -/
theorem exists_not_isDecisionDependentBudget_fin2_bool :
    ∃ κ : Fin 2 → Bool → ℝ, ¬ IsDecisionDependentBudget κ 2 := by
  refine ⟨fun x a ↦ if x = 0 ∧ a = true then 1 / 2 else 1, fun h ↦ ?_⟩
  have h0 := h.one_le 0 true
  norm_num at h0

end BudgetWitnesses

end Papers.arxiv_2405_01718
