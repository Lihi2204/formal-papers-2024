module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flora C. Shi, Stephen Bates, Martin J.
   Wainwright, "Sharp Results for Hypothesis Testing with Risk-Sensitive Agents",
   arXiv:2412.16452 (v1), https://arxiv.org/abs/2412.16452. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16452.ConservativeAndLinear
public import Papers.arxiv_2412_16452.StaircaseSharpness
public import Papers.arxiv_2412_16452.MaximinOptimality

import Papers.arxiv_2412_16452.NonVacuity
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Counterexamples to Source Discrepancies and Non-Vacuity Witnesses

Four verified counterexamples to literal discrepancies in Shi, Bates, and Wainwright
(`arXiv:2412.16452v1`) under all standing hypotheses, plus positive non-vacuity checks for
Staircase Sharpness (`StaircaseSharpness`) and Maximin Optimality (`MaximinOptimality`).

## Main declarations

* `erratum_composite_condIndep_counterexample`: `Fin 3` composite counterexample
  (`main.tex:1970-1980`).
* `erratum_corLinearBound_partTwo_counterexample`: risk-neutral bound (`main.tex:580-594`).
* `erratum_sharpness_missing_idealOptIn_counterexample`: missing ideal-agent participation
  (`main.tex:920-926` `\label{th:sharpness}`, `1248-1262` `\label{ThmStaircase}`).
* `erratum_corPosNull_kappa_lt_tau_counterexample`: envelope inversion `κ < τ`
  (`main.tex:1008-1018` `\label{CorPosNull}`, `1104-1121` `\label{PropPriorElicit}`).
* `nonVacuity_staircase_twoThresholds`, `nonVacuity_propMaximin_optimal_and_suboptimal`:
  positive Section 3.3 and Section 3.4 witnesses.

## Formalization Notes

All four counterexamples are documented in `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2412_16452

/-! ### Private discrete-kernel, measurability, and integration helpers -/

private lemma hasCondIndep_of_ae_const {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    (P : Kernel Θ Ω) [IsMarkovKernel P] {X R : Ω → ℝ} (hR : ∀ θ, ∃ c, R =ᵐ[P θ] fun _ ↦ c) :
    HasCondIndepEvidenceReward P X R :=
  hasCondIndepEvidenceReward_iff.mpr fun θ ↦ let ⟨c, hc⟩ := hR θ
    (indepFun_const_right (μ := P θ) X c).congr Filter.EventuallyEq.rfl hc.symm

private lemma constReward_standing {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    (H : HypothesisPartition Θ) (P : Kernel Θ Ω) [IsMarkovKernel P] (X : Ω → ℝ) {c C : ℝ}
    (hcC : C ≤ c) : HasNonDominatingCost P (fun _ ↦ c) C ∧
    IsStochasticallyMonotoneReward H P (fun _ ↦ c) ∧ HasCondIndepEvidenceReward P X (fun _ ↦ c) :=
  ⟨hasNonDominatingCost_iff.mpr ⟨fun _ ↦ integrable_const c,
    fun _ ↦ by simpa [probReal_univ] using hcC⟩,
   isStochasticallyMonotoneReward_iff.mpr fun _ _ _ _ r ↦ by by_cases hr : r ≤ c <;> simp [hr],
   hasCondIndepEvidenceReward_iff.mpr fun θ ↦ indepFun_const_right (μ := P θ) X c⟩

private lemma approvalProb_mixture_dirac {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    (P : Kernel Θ Ω) {X : Ω → ℝ} (hX : Measurable X) {θ : Θ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    {ω₁ ω₂ : Ω} (hP : P θ = mixturePrior p (Measure.dirac ω₁) (Measure.dirac ω₂)) (τ : ℝ) :
    approvalProb P X θ τ =
      p * (if X ω₁ ≤ τ then 1 else 0) + (1 - p) * (if X ω₂ ≤ τ then 1 else 0) := by
  rw [approvalProb_def, hP, mixturePrior_real_apply hp _ _ (approvalSet X τ), Measure.real,
    Measure.real, Measure.dirac_apply' ω₁ (measurableSet_approvalSet hX τ),
    Measure.dirac_apply' ω₂ (measurableSet_approvalSet hX τ)]
  by_cases h1 : X ω₁ ≤ τ <;> by_cases h2 : X ω₂ ≤ τ <;> simp [h1, h2]

private lemma ae_eq_const_of_mixture_dirac {Ω : Type*} [MeasurableSpace Ω] (p : ℝ) (a b : Ω)
    {f : Ω → ℝ} (hf : Measurable f) {c : ℝ} (ha : f a = c) (hb : f b = c) :
    f =ᵐ[mixturePrior p (Measure.dirac a) (Measure.dirac b)] fun _ ↦ c := by
  have hm : MeasurableSet {ω : Ω | f ω ≠ c} := ((MeasurableSet.singleton c).preimage hf).compl
  rw [Filter.EventuallyEq, ae_iff, mixturePrior_apply, Measure.dirac_apply' a hm,
    Measure.dirac_apply' b hm]; simp [ha, hb]

private lemma ae_mem_mixture_dirac {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : ℝ) (a b : Ω) :
    ∀ᵐ x ∂mixturePrior p (Measure.dirac a) (Measure.dirac b), x = a ∨ x = b := by
  have hm : MeasurableSet ({a, b} : Set Ω)ᶜ := ((MeasurableSet.singleton b).insert a).compl
  rw [ae_iff, show {x : Ω | ¬ (x = a ∨ x = b)} = ({a, b} : Set Ω)ᶜ by ext; simp,
    mixturePrior_apply, Measure.dirac_apply' a hm, Measure.dirac_apply' b hm]; simp

private lemma integral_mixture_dirac {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (a b : Ω) {g : Ω → ℝ} (hg : Measurable g) :
    ∫ ω, g ω ∂(mixturePrior p (Measure.dirac a) (Measure.dirac b)) = p * g a + (1 - p) * g b := by
  rw [integral_mixturePrior hp (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac' g a hg.stronglyMeasurable, integral_dirac' g b hg.stronglyMeasurable]

private lemma integrable_mixture_dirac {a b : ℝ} (p : ℝ) (f : ℝ → ℝ) :
    Integrable f (mixturePrior p (Measure.dirac a) (Measure.dirac b)) := by
  rw [mixturePrior_def]; exact ((integrable_dirac eNorm_lt_top).smul_measure
    ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)

private lemma pointwiseUtilityGain_id_of_ae {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    (P : Kernel Θ Ω) [IsMarkovKernel P] {W₀ C : ℝ} {R : Ω → ℝ} {θ : Θ} {c : ℝ}
    (hR : R =ᵐ[P θ] fun _ ↦ c) : pointwiseUtilityGain P id W₀ C R θ = c := by
  have hae : (fun ω ↦ id (W₀ + R ω - C)) =ᵐ[P θ] fun _ ↦ W₀ + c - C :=
    hR.mono fun ω hω ↦ by dsimp [id]; rw [hω]
  rw [pointwiseUtilityGain_def, integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  dsimp [id]; ring

private lemma optsIn_twoPoint_constReward_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Kernel Bool Ω) [IsMarkovKernel P] {X : Ω → ℝ} (hX : Measurable X)
    {W₀ C Rconst q₀ τ : ℝ} (hq₀ : q₀ ∈ Icc (0 : ℝ) 1) (hRnn : 0 ≤ Rconst) :
    OptsIn P (mixturePrior q₀ (Measure.dirac false) (Measure.dirac true)) id W₀ C X
      (fun _ ↦ Rconst) τ ↔ C ≤ q₀ * (approvalProb P X false τ * Rconst) +
        (1 - q₀) * (approvalProb P X true τ * Rconst) := by
  have hΔ (b : Bool) : compositeUtilityGain P (Measure.dirac b) id W₀ C (fun _ ↦ Rconst) =
      Rconst := by rw [compositeUtilityGain_dirac, pointwiseUtilityGain_def]; simp [probReal_univ]
  rw [optsIn_iff, expectedOptInUtility_mixturePrior_of_uncorrelated hq₀ (Measure.dirac false)
    (Measure.dirac true) hX measurable_const
    (hasCondIndep_of_ae_const P fun _ ↦ ⟨Rconst, Filter.EventuallyEq.rfl⟩) monotoneOn_id τ
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ hRnn) (integrable_const _) (integrable_const _)
    (hasUncorrelatedRegimeGain_dirac P id W₀ C X _ false τ)
    (hasUncorrelatedRegimeGain_dirac P id W₀ C X _ true τ), optInLinearFun_def,
    compositeApprovalProb_dirac, compositeApprovalProb_dirac, hΔ false, hΔ true]
  dsimp [id]; constructor <;> intro h <;> linarith

private lemma boolTwoPoint_constReward_props (P : Kernel Bool ℝ) {p₀ x₀ p₁ C Rconst : ℝ}
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hp₀ : p₀ ∈ Icc (0 : ℝ) 1) (hpx : p₀ ≤ x₀)
    (hp₁ : p₁ ∈ Icc (0 : ℝ) 1) (hp : p₀ < p₁) (hcC : C ≤ Rconst)
    (hPf : P false = mixturePrior p₀ (Measure.dirac x₀) (Measure.dirac 2))
    (hPt : P true = mixturePrior p₁ (Measure.dirac 0) (Measure.dirac 2)) :
    IsMarkovKernel P ∧ HasNonDominatingCost P (fun _ ↦ Rconst) C ∧
    IsStochasticallyMonotoneReward HypothesisPartition.twoPoint P (fun _ ↦ Rconst) ∧
    HasCondIndepEvidenceReward P id (fun _ ↦ Rconst) ∧
    IsSuperUniformNull HypothesisPartition.twoPoint P id ∧
    (∀ t ∈ Icc (0 : ℝ) 1, approvalProb P id false t < approvalProb P id true t) ∧
    approvalProb P id false x₀ = p₀ ∧ approvalProb P id true x₀ = p₁ := by
  have hPM : IsMarkovKernel P := ⟨fun b ↦ by
    cases b <;> [rw [hPf]; rw [hPt]] <;> exact isProbabilityMeasure_mixturePrior ‹_› _ _⟩
  obtain ⟨hNDC, hStoch, hIndep⟩ := constReward_standing HypothesisPartition.twoPoint P id hcC
  have hf (t : ℝ) := approvalProb_mixture_dirac P measurable_id hp₀ hPf t
  have ht_eq (t : ℝ) := approvalProb_mixture_dirac P measurable_id hp₁ hPt t
  refine ⟨hPM, hNDC, hStoch, hIndep, isSuperUniformNull_iff.mpr fun b hb t ht ↦ ?_,
    fun t ht ↦ ?_, ?_, ?_⟩
  · obtain rfl : b = false := by simpa using hb
    rw [hf t]; dsimp only [id]; split_ifs <;> linarith [hpx, ht.1, ht.2]
  · rw [hf t, ht_eq t]; dsimp only [id]; split_ifs <;> linarith [hp₀.1, ht.1, ht.2]
  · rw [hf x₀]; dsimp only [id]; rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
      ite_eq_right_iff.mpr fun h ↦ absurd (h.trans hx₀.2) (by norm_num)]; ring
  · rw [ht_eq x₀]; dsimp only [id]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx₀.1 h,
      ite_eq_right_iff.mpr fun h ↦ absurd (h.trans hx₀.2) (by norm_num)]; ring

/-! ### Erratum 1: Conditional independence `X ⟂ R | θ` on composite `Θ` (`main.tex:1970-1980`) -/

/-- Three-point composite counterexample (`Θ = Fin 3`, `H.nullSet = {0, 1}`, `H.altSet = {2}`,
`U = id`, `W₀ = 10`, `C = 1`, `τ = 1 / 5`, `q₀ = 99 / 100`) satisfying `IsMarkovKernel`,
`HasNonDominatingCost`, `IsStochasticallyMonotoneReward`, `HasCondIndepEvidenceReward`,
`IsSuperUniformNull`, strict composite power on `[0, 1]`, `0 < β₀ < Δ^deny / Δ₀`, and `OptsIn`,
while violating `HasUncorrelatedRegimeGain` and both unguarded bounds (`priorNullBound = 80 / 89 <
q₀` and `knownBetaBound = 16 / 25 < 99 / 104 = bayesFDR`). -/
theorem erratum_composite_condIndep_counterexample :
    let H : HypothesisPartition (Fin 3) := {
      nullSet := {0, 1}, altSet := {2}
      measurableSet_nullSet := (MeasurableSet.singleton 1).insert 0
      measurableSet_altSet := MeasurableSet.singleton 2
      disjoint := Set.disjoint_iff.mpr fun x ⟨hx₀, hx₁⟩ ↦ by fin_cases x <;> simp_all
      union_eq_univ := by ext x; fin_cases x <;> simp
    }
    let P : Kernel (Fin 3) (ℝ × ℝ) := Kernel.ofFunOfCountable fun θ ↦ match θ with
      | 0 => Measure.dirac ((2 : ℝ), (1 : ℝ))
      | 1 => mixturePrior (1 / 5) (Measure.dirac ((1 / 5 : ℝ), (10 : ℝ)))
          (Measure.dirac ((2 : ℝ), (10 : ℝ)))
      | 2 => mixturePrior (1 / 2) (Measure.dirac ((0 : ℝ), (10 : ℝ)))
          (Measure.dirac ((2 : ℝ), (10 : ℝ)))
    let X : ℝ × ℝ → ℝ := Prod.fst
    let R : ℝ × ℝ → ℝ := Prod.snd
    let Q₀ : Measure (Fin 3) := mixturePrior (1 / 2) (Measure.dirac 0) (Measure.dirac 1)
    let Q₁ : Measure (Fin 3) := Measure.dirac 2
    let q₀ : ℝ := 99 / 100
    let Q : Measure (Fin 3) := mixturePrior q₀ Q₀ Q₁
    let β₀ := compositeApprovalProb P Q₀ X (1 / 5)
    let β₁ := compositeApprovalProb P Q₁ X (1 / 5)
    let Δ₀ := compositeUtilityGain P Q₀ id 10 1 R
    let Δ₁ := compositeUtilityGain P Q₁ id 10 1 R
    let Δdeny := denyUtilityLoss id 10 1
    IsMarkovKernel P ∧ IsProbabilityMeasure Q₀ ∧ IsProbabilityMeasure Q₁ ∧
    IsProbabilityMeasure Q ∧ Q₀ H.nullSet = 1 ∧ Q₁ H.altSet = 1 ∧
    HasNonDominatingCost P R 1 ∧ IsStochasticallyMonotoneReward H P R ∧
    HasCondIndepEvidenceReward P X R ∧ IsSuperUniformNull H P X ∧
    (∀ t ∈ Icc (0 : ℝ) 1, compositeApprovalProb P Q₀ X t < compositeApprovalProb P Q₁ X t) ∧
    0 < Δdeny ∧ 0 < Δ₁ ∧ 0 < β₀ ∧ β₀ < Δdeny / Δ₀ ∧ β₀ = 1 / 10 ∧
    OptsIn P Q id 10 1 X R (1 / 5) ∧ ¬ HasUncorrelatedRegimeGain P Q₀ id 10 1 X R (1 / 5) ∧
    priorNullBound β₀ β₁ Δ₀ Δ₁ Δdeny = 80 / 89 ∧ priorNullBound β₀ β₁ Δ₀ Δ₁ Δdeny < q₀ ∧
    knownBetaBound β₀ β₁ Δ₀ Δ₁ Δdeny = 16 / 25 ∧ bayesFDR H P Q X (1 / 5) = 99 / 104 ∧
    knownBetaBound β₀ β₁ Δ₀ Δ₁ Δdeny < bayesFDR H P Q X (1 / 5) := by
  intro H P X R Q₀ Q₁ q₀ Q β₀ β₁ Δ₀ Δ₁ Δdeny
  have hP_markov : IsMarkovKernel P := ⟨fun θ ↦ by fin_cases θ <;> first
    | exact (inferInstance : IsProbabilityMeasure (Measure.dirac ((2 : ℝ), (1 : ℝ))))
    | exact isProbabilityMeasure_mixturePrior (by norm_num) _ _⟩
  have hQ₀_prob : IsProbabilityMeasure Q₀ := isProbabilityMeasure_mixturePrior (by norm_num) _ _
  have hQ₁_prob : IsProbabilityMeasure Q₁ := inferInstance
  have hQ₀_supp : Q₀ H.nullSet = 1 := by
    dsimp [Q₀]; rw [mixturePrior_apply, Measure.dirac_apply' _ H.measurableSet_nullSet,
      Measure.dirac_apply' _ H.measurableSet_nullSet, indicator_of_mem (by simp [H]),
      indicator_of_mem (by simp [H])]; simp only [Pi.one_apply, mul_one]
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hQ₁_supp : Q₁ H.altSet = 1 := by simp [Q₁, H]
  have hR_ae (θ : Fin 3) : R =ᵐ[P θ] fun _ ↦ if θ = 0 then (1 : ℝ) else 10 := by
    fin_cases θ
    · dsimp; have hm : MeasurableSet {ω : ℝ × ℝ | R ω ≠ 1} :=
        ((MeasurableSet.singleton (1 : ℝ)).preimage measurable_snd).compl
      rw [Filter.EventuallyEq, ae_iff]; change (Measure.dirac ((2 : ℝ), (1 : ℝ))) _ = 0
      rw [Measure.dirac_apply' _ hm]; simp [R]
    · exact ae_eq_const_of_mixture_dirac (1 / 5) _ _ measurable_snd rfl (by simp)
    · exact ae_eq_const_of_mixture_dirac (1 / 2) _ _ measurable_snd rfl (by simp)
  have hNDC : HasNonDominatingCost P R 1 := hasNonDominatingCost_iff.mpr
    ⟨fun θ ↦ (integrable_const _).congr (hR_ae θ).symm, fun θ ↦ by
      rw [integral_congr_ae (hR_ae θ), integral_const, probReal_univ, one_smul]
      fin_cases θ <;> norm_num⟩
  have hStoch : IsStochasticallyMonotoneReward H P R := isStochasticallyMonotoneReward_iff.mpr
    fun θ₀ hθ₀ θ₁ hθ₁ r ↦ by
      obtain rfl : θ₁ = 2 := by simpa [H] using hθ₁
      have hprob (θ : Fin 3) : (P θ) {ω | r ≤ R ω} =
          if r ≤ if θ = 0 then 1 else 10 then 1 else 0 := by
        have hs : {ω | r ≤ R ω} =ᵐ[P θ]
            (if r ≤ if θ = 0 then 1 else 10 then (univ : Set (ℝ × ℝ)) else ∅) := by
          filter_upwards [hR_ae θ] with ω hω
          by_cases hr : r ≤ if θ = 0 then (1 : ℝ) else 10 <;> simp [hω, hr]
        rw [measure_congr hs]; split_ifs <;> simp
      rw [hprob 2]; rcases (by simpa [H] using hθ₀ : θ₀ = 0 ∨ θ₀ = 1) with rfl | rfl
      · rw [hprob 0]; split_ifs <;> simp_all; linarith
      · rw [hprob 1]; simp
  have hIndep := hasCondIndep_of_ae_const P (X := X) (R := R) fun θ ↦ ⟨_, hR_ae θ⟩
  have hb0_le : ∀ t ≤ (1 : ℝ), approvalProb P X 0 t = 0 := fun t ht ↦ by
    rw [approvalProb_def]; change (Measure.dirac ((2 : ℝ), (1 : ℝ))).real (approvalSet X t) = 0
    rw [Measure.real, Measure.dirac_apply' _ (measurableSet_approvalSet measurable_fst t),
      indicator_of_notMem (by simp only [mem_approvalSet_iff]; linarith)]; simp
  have hb1_le : ∀ t ≤ (1 : ℝ), approvalProb P X 1 t = if 1 / 5 ≤ t then 1 / 5 else 0 := fun t _ ↦
    by rw [approvalProb_mixture_dirac P measurable_fst (by norm_num) rfl t]; dsimp [X]
       split_ifs <;> linarith
  have hb2_icc : ∀ t ∈ Icc (0 : ℝ) 1, approvalProb P X 2 t = 1 / 2 := fun t ht ↦ by
    rw [approvalProb_mixture_dirac P measurable_fst (by norm_num) rfl t]; dsimp [X]
    split_ifs <;> linarith [ht.1, ht.2]
  have hQ₀_int (f : Fin 3 → ℝ) : ∫ θ, f θ ∂Q₀ = (1 / 2) * f 0 + (1 / 2) * f 1 := by
    dsimp [Q₀]; rw [integral_mixture_dirac (by norm_num) 0 1 (measurable_of_countable _)]; ring
  have hc₀_eq (t : ℝ) : compositeApprovalProb P Q₀ X t =
      (1 / 2) * approvalProb P X 0 t + (1 / 2) * approvalProb P X 1 t := by
    rw [compositeApprovalProb_def, hQ₀_int]
  have hSU : IsSuperUniformNull H P X := isSuperUniformNull_iff.mpr fun θ hθ t ht ↦ by
    rcases (by simpa [H] using hθ : θ = 0 ∨ θ = 1) with rfl | rfl
    · rw [hb0_le t ht.2]; exact ht.1
    · rw [hb1_le t ht.2]; split_ifs <;> linarith [ht.1]
  have hpow_all : ∀ t ∈ Icc (0 : ℝ) 1,
      compositeApprovalProb P Q₀ X t < compositeApprovalProb P Q₁ X t := fun t ht ↦ by
    dsimp [Q₁]; rw [hc₀_eq, compositeApprovalProb_dirac, hb0_le t ht.2, hb2_icc t ht,
      hb1_le t ht.2]; split_ifs <;> linarith
  have hβ₀_eq : β₀ = 1 / 10 := by
    dsimp [β₀]; rw [hc₀_eq, hb0_le _ (by norm_num), hb1_le _ (by norm_num)]; norm_num
  have hβ₁_eq : β₁ = 1 / 2 := by
    dsimp [β₁, Q₁]; rw [compositeApprovalProb_dirac, hb2_icc _ (by norm_num)]
  have hp (θ : Fin 3) := pointwiseUtilityGain_id_of_ae P (W₀ := 10) (C := 1) (hR_ae θ)
  have hΔ₀_eq : Δ₀ = 11 / 2 := by
    dsimp [Δ₀]; rw [compositeUtilityGain_def, hQ₀_int, hp 0, hp 1]; norm_num
  have hΔ₁_eq : Δ₁ = 10 := by dsimp [Δ₁, Q₁]; rw [compositeUtilityGain_dirac, hp 2]; norm_num
  have hΔdeny_eq : Δdeny = 1 := by
    dsimp only [Δdeny]; rw [denyUtilityLoss_def]; simp only [id_eq]; norm_num
  have hγ₀_eq : compositeApprovalUtilityGain P Q₀ id 10 1 X R (1 / 5) = 1 := by
    rw [compositeApprovalUtilityGain_def, hQ₀_int, hb0_le _ (by norm_num), hb1_le _ (by norm_num),
      hp 0, hp 1]; norm_num
  have hγ₁_eq : compositeApprovalUtilityGain P Q₁ id 10 1 X R (1 / 5) = 5 := by
    dsimp [Q₁]; rw [compositeApprovalUtilityGain_dirac, hb2_icc _ (by norm_num), hp 2]; norm_num
  have hR_bnd (θ : Fin 3) : ∀ᵐ ω ∂(P θ), 0 ≤ R ω ∧ R ω ≤ 10 :=
    (hR_ae θ).mono fun _ h ↦ by fin_cases θ <;> simp at h <;> constructor <;> linarith
  have hint_const (Q' : Measure (Fin 3)) [IsProbabilityMeasure Q'] :
      Integrable (fun z : Fin 3 × (ℝ × ℝ) ↦ id (10 + R z.2 - 1)) (Q' ⊗ₘ P) :=
    (integrable_const (19 : ℝ)).mono' ((measurable_const.add
      (measurable_snd.comp measurable_snd)).sub measurable_const).aestronglyMeasurable
      ((Measure.ae_compProd_of_ae_ae
        ((measurableSet_le measurable_const (measurable_snd.comp measurable_snd)).inter
          (measurableSet_le (measurable_snd.comp measurable_snd) measurable_const))
        (Filter.Eventually.of_forall hR_bnd)).mono fun z ⟨h0, h10⟩ ↦ by
          change 0 ≤ R z.2 at h0; change R z.2 ≤ 10 at h10
          rw [Real.norm_of_nonneg (by dsimp [id]; linarith)]; dsimp [id]; linarith)
  have hopt : OptsIn P Q id 10 1 X R (1 / 5) := by
    rw [optsIn_iff]; dsimp [Q]
    rw [expectedOptInUtility_mixturePrior (by norm_num) Q₀ Q₁ measurable_fst measurable_snd hIndep
      monotoneOn_id (1 / 5) (fun θ ↦ (hR_bnd θ).mono fun _ h ↦ h.1) (hint_const Q₀)
      (hint_const Q₁), optInLinearFun_def, hγ₀_eq, hγ₁_eq]; dsimp [id, q₀]; norm_num
  have hunc : ¬ HasUncorrelatedRegimeGain P Q₀ id 10 1 X R (1 / 5) := by
    rw [hasUncorrelatedRegimeGain_iff]
    change compositeApprovalUtilityGain P Q₀ id 10 1 X R (1 / 5) ≠ β₀ * Δ₀
    rw [hγ₀_eq, hβ₀_eq, hΔ₀_eq]; norm_num
  have hprior : priorNullBound β₀ β₁ Δ₀ Δ₁ Δdeny = 80 / 89 := by
    rw [priorNullBound_def, hβ₀_eq, hβ₁_eq, hΔ₀_eq, hΔ₁_eq, hΔdeny_eq]; norm_num
  have hbound : knownBetaBound β₀ β₁ Δ₀ Δ₁ Δdeny = 16 / 25 := by
    rw [knownBetaBound_def, hβ₀_eq, hβ₁_eq, hΔ₀_eq, hΔ₁_eq, hΔdeny_eq]; norm_num
  have hfdr : bayesFDR H P Q X (1 / 5) = 99 / 104 := by
    dsimp [Q]; rw [bayesFDR_mixturePrior_eq_fdrCurve H P (by norm_num) Q₀ Q₁ hQ₀_supp hQ₁_supp
      measurable_fst (1 / 5)]
    change fdrCurve β₀ β₁ q₀ = _; rw [fdrCurve_def, hβ₀_eq, hβ₁_eq]; dsimp [q₀]; norm_num
  refine ⟨hP_markov, hQ₀_prob, hQ₁_prob, isProbabilityMeasure_mixturePrior (by norm_num) Q₀ Q₁,
    hQ₀_supp, hQ₁_supp, hNDC, hStoch, hIndep, hSU, hpow_all, by linarith, by linarith,
    by linarith, ?_, hβ₀_eq, hopt, hunc, hprior, ?_, hbound, hfdr, ?_⟩ <;>
    [rw [hβ₀_eq, hΔdeny_eq, hΔ₀_eq]; (rw [hprior]; dsimp [q₀]); rw [hbound, hfdr]] <;> norm_num

/-! ### Erratum 2: Bound `(II)` of `CorLinearBound` without `τ * Rconst ≤ C` (`main.tex:580-594`)
-/

/-- Binary risk-neutral counterexample (`W₀ = 10`, `C = 1`, `R ≡ 2`, `τ = 4 / 5`, `q₀ = 1 / 10`)
satisfying all standing hypotheses and `OptsIn`, where `τ * Rconst > C` causes the linear envelope
`(τ * Rconst / C) * ((Rconst - C) / ((1 - τ) * Rconst)) = 4` to fall strictly below the exact
simple-versus-simple bound `32 / 5` (and `((1 : ℝ) - 1) * 2 = 0` at `τ = 1`). -/
theorem erratum_corLinearBound_partTwo_counterexample :
    let H := HypothesisPartition.twoPoint
    let P : Kernel Bool ℝ := Kernel.ofFunOfCountable fun b : Bool ↦
      if b then mixturePrior (9 / 10) (Measure.dirac (0 : ℝ)) (Measure.dirac 2)
      else mixturePrior (4 / 5) (Measure.dirac (4 / 5 : ℝ)) (Measure.dirac 2)
    let X : ℝ → ℝ := id
    let R : ℝ → ℝ := fun _ ↦ 2
    let Q : Measure Bool := mixturePrior (1 / 10) (Measure.dirac false) (Measure.dirac true)
    let τ : ℝ := 4 / 5
    let boundI := (approvalProb P X false τ * 2 / 1) *
      ((approvalProb P X true τ * 2 - 1) /
        ((approvalProb P X true τ - approvalProb P X false τ) * 2))
    let boundII := (τ * 2 / 1) * ((2 - 1) / ((1 - τ) * 2))
    IsMarkovKernel P ∧ IsProbabilityMeasure Q ∧ HasNonDominatingCost P R 1 ∧
    IsStochasticallyMonotoneReward H P R ∧ HasCondIndepEvidenceReward P X R ∧
    IsSuperUniformNull H P X ∧
    (∀ t ∈ Icc (0 : ℝ) 1, approvalProb P X false t < approvalProb P X true t) ∧
    approvalProb P X false τ = 4 / 5 ∧ approvalProb P X true τ = 9 / 10 ∧
    OptsIn P Q id 10 1 X R τ ∧ boundII = 4 ∧ boundI = 32 / 5 ∧ boundII < boundI ∧
    ((1 : ℝ) - 1) * 2 = 0 := by
  intro H P X R Q τ boundI boundII
  obtain ⟨hP_markov, hNDC, hStoch, hIndep, hSU, hpow_all, hβ₀_eq, hβ₁_eq⟩ :=
    boolTwoPoint_constReward_props P (p₀ := 4 / 5) (x₀ := 4 / 5) (p₁ := 9 / 10) (C := 1)
      (Rconst := 2) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      rfl rfl
  have hopt : OptsIn P Q id 10 1 X R τ := by
    dsimp [Q, R]; rw [optsIn_twoPoint_constReward_iff P measurable_id (by norm_num) (by norm_num),
      hβ₀_eq, hβ₁_eq]; norm_num
  have hII : boundII = 4 := by dsimp [boundII, τ]; norm_num
  have hI : boundI = 32 / 5 := by dsimp [boundI]; rw [hβ₀_eq, hβ₁_eq]; norm_num
  exact ⟨hP_markov, isProbabilityMeasure_mixturePrior (by norm_num) _ _, hNDC, hStoch, hIndep,
    hSU, hpow_all, hβ₀_eq, hβ₁_eq, hopt, hII, hI, by linarith, by norm_num⟩

/-! ### Erratum 3: Missing ideal-agent opt-in in `th:sharpness` & `ThmStaircase` -/

/-- Binary counterexample (`W₀ = 10`, `C = 5`, `R ≡ 6`, `τ = 1 / 10`, `β₀ = 1 / 20`,
`β₁ = 1 / 5`) satisfying all standing hypotheses and `0 < β₀(τ) < Δ^deny / Δ₀`, yet violating
`Δ^deny ≤ β₁(τ) Δ₁`: no prior `q₀ ∈ [0, 1]` satisfies `OptsIn`, `knownBetaBound = -19 / 75 <
bayesFDR`, and for `K = 1` no `1`-component mixture satisfies `simplePsi = mixtureAgentFDR`. -/
theorem erratum_sharpness_missing_idealOptIn_counterexample :
    let H := HypothesisPartition.twoPoint
    let P : Kernel Bool ℝ := Kernel.ofFunOfCountable fun b : Bool ↦
      if b then mixturePrior (1 / 5) (Measure.dirac (0 : ℝ)) (Measure.dirac 2)
      else mixturePrior (1 / 20) (Measure.dirac (1 / 10 : ℝ)) (Measure.dirac 2)
    let X : ℝ → ℝ := id
    let R : ℝ → ℝ := fun _ ↦ 6
    let τ : ℝ := 1 / 10
    let τ_seq : Fin 1 → ℝ := fun _ ↦ τ
    IsMarkovKernel P ∧ HasNonDominatingCost P R 5 ∧
    IsStochasticallyMonotoneReward H P R ∧ HasCondIndepEvidenceReward P X R ∧
    IsSuperUniformNull H P X ∧
    (∀ t ∈ Icc (0 : ℝ) 1, approvalProb P X false t < approvalProb P X true t) ∧
    approvalProb P X false τ = 1 / 20 ∧ approvalProb P X true τ = 1 / 5 ∧
    0 < approvalProb P X false τ ∧
    approvalProb P X false τ <
      denyUtilityLoss id 10 5 / compositeUtilityGain P (Measure.dirac false) id 10 5 R ∧
    approvalProb P X true τ * 6 < 5 ∧
    (∀ q₀ ∈ Icc (0 : ℝ) 1,
      ¬ OptsIn P (mixturePrior q₀ (Measure.dirac false) (Measure.dirac true)) id 10 5 X R τ) ∧
    knownBetaBound (approvalProb P X false τ) (approvalProb P X true τ) 6 6 5 = -19 / 75 ∧
    (∀ q₀ ∈ Icc (0 : ℝ) 1,
      knownBetaBound (approvalProb P X false τ) (approvalProb P X true τ) 6 6 5 <
        bayesFDR H P (mixturePrior q₀ (Measure.dirac false) (Measure.dirac true)) X τ) ∧
    StrictMono τ_seq ∧
    (∀ (q₀ π : Fin 1 → ℝ),
      (∀ i, q₀ i ∈ Icc (0 : ℝ) 1) → (∀ i, π i ∈ Icc (0 : ℝ) 1) → (∑ i : Fin 1, π i = 1) →
      simplePsi P id 10 5 X R false true (τ_seq ⟨0, Nat.zero_lt_one⟩) ≠
        mixtureAgentFDR H P id 10 5 X R false true q₀ π (τ_seq ⟨0, Nat.zero_lt_one⟩)) := by
  intro H P X R τ τ_seq
  obtain ⟨hP_markov, hNDC, hStoch, hIndep, hSU, hpow_all, hβ₀_eq, hβ₁_eq⟩ :=
    boolTwoPoint_constReward_props P (p₀ := 1 / 20) (x₀ := 1 / 10) (p₁ := 1 / 5) (C := 5)
      (Rconst := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl rfl
  have hΔ₀_eq : compositeUtilityGain P (Measure.dirac false) id 10 5 R = 6 := by
    rw [compositeUtilityGain_dirac, pointwiseUtilityGain_id_of_ae P Filter.EventuallyEq.rfl]
  have hΔdeny_eq : denyUtilityLoss id 10 5 = 5 := by
    rw [denyUtilityLoss_def]; simp only [id_eq]; norm_num
  have hno_opt : ∀ q₀ ∈ Icc (0 : ℝ) 1,
      ¬ OptsIn P (mixturePrior q₀ (Measure.dirac false) (Measure.dirac true)) id 10 5 X R τ :=
    fun q₀ hq₀ hopt ↦ by
      dsimp [R] at hopt
      rw [optsIn_twoPoint_constReward_iff P measurable_id hq₀ (by norm_num),
        hβ₀_eq, hβ₁_eq] at hopt
      nlinarith [hq₀.1, hq₀.2]
  have hkbb : knownBetaBound (approvalProb P X false τ) (approvalProb P X true τ) 6 6 5 =
      -19 / 75 := by rw [knownBetaBound_def, hβ₀_eq, hβ₁_eq]; norm_num
  have hpsi_eq : simplePsi P id 10 5 X R false true (τ_seq ⟨0, Nat.zero_lt_one⟩) = -19 / 75 := by
    rw [simplePsi_def, pointwiseUtilityGain_id_of_ae P (θ := false) Filter.EventuallyEq.rfl,
      pointwiseUtilityGain_id_of_ae P (θ := true) Filter.EventuallyEq.rfl, hΔdeny_eq, hkbb]
  refine ⟨hP_markov, hNDC, hStoch, hIndep, hSU, hpow_all, hβ₀_eq, hβ₁_eq, by linarith,
    by rw [hβ₀_eq, hΔ₀_eq, hΔdeny_eq]; norm_num, by linarith, hno_opt, hkbb,
    (fun q₀ _ ↦ hkbb.symm ▸ by
      linarith [bayesFDR_nonneg H P
        (mixturePrior q₀ (Measure.dirac false) (Measure.dirac true)) X τ]),
    (fun a b hab ↦ by omega), fun q₀ π _ hπ _ hEq ↦ by
      linarith [hpsi_eq, hEq, mixtureAgentFDR_nonneg H P id 10 5 X R false true q₀
        (fun i ↦ (hπ i).1) (τ_seq ⟨0, Nat.zero_lt_one⟩)]⟩

/-! ### Erratum 4: Missing `τ < κ` and `τ * Δ₀ ≤ Δ^deny` in `CorPosNull` & `PropPriorElicit(II)`
-/

/-- Binary counterexample (`W₀ = 10`, `C = 1`, `R ≡ 2`, `τ = 4 / 5`, `κ = 3 / 5`, `q₀ = 1 / 10`)
satisfying all standing hypotheses, `β̄₁(τ) ≤ κ`, `0 < β̄₀(τ) * Δ₀ < Δ^deny`, and `OptsIn`, yet
violating `τ < κ` and `τ * Δ₀ ≤ Δ^deny`, so both `knownBetaBound τ κ 2 2 1 = -4 / 5 < 1 / 55 =
bayesFDR` and `priorNullBound τ κ 2 2 1 = -1 / 2 < q₀` fail strictly. -/
theorem erratum_corPosNull_kappa_lt_tau_counterexample :
    let H := HypothesisPartition.twoPoint
    let P : Kernel Bool ℝ := Kernel.ofFunOfCountable fun b : Bool ↦
      if b then mixturePrior (3 / 5) (Measure.dirac (0 : ℝ)) (Measure.dirac 2)
      else mixturePrior (1 / 10) (Measure.dirac (4 / 5 : ℝ)) (Measure.dirac 2)
    let X : ℝ → ℝ := id
    let R : ℝ → ℝ := fun _ ↦ 2
    let Q₀ : Measure Bool := Measure.dirac false
    let Q₁ : Measure Bool := Measure.dirac true
    let q₀ : ℝ := 1 / 10
    let Q : Measure Bool := mixturePrior q₀ Q₀ Q₁
    let τ : ℝ := 4 / 5
    let κ : ℝ := 3 / 5
    IsMarkovKernel P ∧ IsProbabilityMeasure Q ∧ HasNonDominatingCost P R 1 ∧
    IsStochasticallyMonotoneReward H P R ∧ HasCondIndepEvidenceReward P X R ∧
    IsSuperUniformNull H P X ∧
    (∀ t ∈ Icc (0 : ℝ) 1, approvalProb P X false t < approvalProb P X true t) ∧
    compositeApprovalProb P Q₁ X τ ≤ κ ∧ 0 < compositeApprovalProb P Q₀ X τ ∧
    compositeApprovalProb P Q₀ X τ * 2 < 1 ∧ OptsIn P Q id 10 1 X R τ ∧
    knownBetaBound τ κ 2 2 1 = -4 / 5 ∧ bayesFDR H P Q X τ = 1 / 55 ∧
    knownBetaBound τ κ 2 2 1 < bayesFDR H P Q X τ ∧
    priorNullBound τ κ 2 2 1 = -1 / 2 ∧ priorNullBound τ κ 2 2 1 < q₀ := by
  intro H P X R Q₀ Q₁ q₀ Q τ κ
  obtain ⟨hP_markov, hNDC, hStoch, hIndep, hSU, hpow_all, hβ₀_eq, hβ₁_eq⟩ :=
    boolTwoPoint_constReward_props P (p₀ := 1 / 10) (x₀ := 4 / 5) (p₁ := 3 / 5) (C := 1)
      (Rconst := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl rfl
  have hc₀ : compositeApprovalProb P Q₀ X τ = 1 / 10 := by
    dsimp [Q₀]; rw [compositeApprovalProb_dirac, hβ₀_eq]
  have hc₁ : compositeApprovalProb P Q₁ X τ = 3 / 5 := by
    dsimp [Q₁]; rw [compositeApprovalProb_dirac, hβ₁_eq]
  have hopt : OptsIn P Q id 10 1 X R τ := by
    dsimp [Q, Q₀, Q₁, R]
    rw [optsIn_twoPoint_constReward_iff P measurable_id (by norm_num) (by norm_num),
      hβ₀_eq, hβ₁_eq]; dsimp [q₀]; norm_num
  have hkbb : knownBetaBound τ κ 2 2 1 = -4 / 5 := by
    rw [knownBetaBound_def]; dsimp [τ, κ]; norm_num
  have hfdr : bayesFDR H P Q X τ = 1 / 55 := by
    dsimp [Q]; rw [bayesFDR_mixturePrior_eq_fdrCurve H P (by norm_num) Q₀ Q₁
      (by simp [Q₀, H]) (by simp [Q₁, H]) measurable_id τ, fdrCurve_def, hc₀, hc₁]
    dsimp [q₀]; norm_num
  have hprior : priorNullBound τ κ 2 2 1 = -1 / 2 := by
    rw [priorNullBound_def]; dsimp [τ, κ]; norm_num
  exact ⟨hP_markov, isProbabilityMeasure_mixturePrior (by norm_num) _ _, hNDC, hStoch, hIndep,
    hSU, hpow_all, by rw [hc₁], by linarith, by linarith, hopt, hkbb, hfdr, by linarith,
    hprior, by dsimp [q₀]; linarith⟩

private lemma supApprovalProb_twoPoint {Ω : Type*} [MeasurableSpace Ω] (P : Kernel Bool Ω)
    (X : Ω → ℝ) (τ : ℝ) : supNullApprovalProb HypothesisPartition.twoPoint P X τ =
      approvalProb P X false τ ∧
    supAltApprovalProb HypothesisPartition.twoPoint P X τ = approvalProb P X true τ :=
  ⟨by rw [supNullApprovalProb_def, HypothesisPartition.twoPoint_nullSet, image_singleton,
    csSup_singleton], by rw [supAltApprovalProb_def, HypothesisPartition.twoPoint_altSet,
    image_singleton, csSup_singleton]⟩

private lemma knownBetaBound_mono_beta₁ {β₀ β₁ β₁' Δ₀ Δ₁ Δdeny : ℝ} (hβ₀ : 0 ≤ β₀)
    (hβlt : β₀ < β₁) (hβle : β₁ ≤ β₁') (hΔ₀ : 0 ≤ Δ₀) (hΔle : Δ₀ ≤ Δ₁) (hΔdeny : 0 < Δdeny)
    (hideal : Δdeny ≤ β₁ * Δ₁) (hnondeg : β₀ * Δ₀ ≤ Δdeny) :
    knownBetaBound β₀ β₁ Δ₀ Δ₁ Δdeny ≤ knownBetaBound β₀ β₁' Δ₀ Δ₁ Δdeny :=
  knownBetaBound_mono hβ₀ le_rfl hβle hβlt (lt_of_lt_of_le hβlt hβle) hΔ₀ le_rfl le_rfl hΔle
    hΔle hΔdeny hideal hnondeg

/-! ### Positive non-vacuity checks for `StaircaseSharpness` and `MaximinOptimality` -/

private lemma crraUtility_half_eval_9_25_36_64 :
    crraUtility (1 / 2) 9 = 6 ∧ crraUtility (1 / 2) 25 = 10 ∧
      crraUtility (1 / 2) 36 = 12 ∧ crraUtility (1 / 2) 64 = 16 := by
  have h (a : ℝ) (ha : 0 ≤ a) : crraUtility (1 / 2) (a ^ 2) = 2 * a := by
    rw [crraUtility_half_apply, Real.sqrt_sq ha]
  exact ⟨by have := h 3 (by norm_num); norm_num at this; exact this,
    by have := h 5 (by norm_num); norm_num at this; exact this,
    by have := h 6 (by norm_num); norm_num at this; exact this,
    by have := h 8 (by norm_num); norm_num at this; exact this⟩

private lemma gaussianMean_two_power_ge_half_one_quarter :
    1 / 2 ≤ (gaussianReal 2 1).real (approvalSet gaussianMeanPValue (1 / 4)) := by
  rw [gaussianMeanTestPower_eq 2 (by norm_num) (by norm_num)]
  have hs := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  have hq : stdNormalUpperQuantile (1 / 4) ≤ 2 := by
    rw [← hs.le_iff_le, cdf_gaussianReal_stdNormalUpperQuantile (by norm_num) (by norm_num)]
    linarith [three_quarters_le_cdf_gaussianReal_two]
  linarith [(monotone_cdf (gaussianReal 0 1))
      (by linarith : stdNormalUpperQuantile (1 / 4) - 2 ≤ 0),
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]

private lemma gaussianMean_two_power_gt_half_one_third :
    1 / 2 < (gaussianReal 2 1).real (approvalSet gaussianMeanPValue (1 / 3)) := by
  rw [gaussianMeanTestPower_eq 2 (by norm_num) (by norm_num)]
  have hs := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  have hq : stdNormalUpperQuantile (1 / 3) < 2 := by
    rw [← hs.lt_iff_lt, cdf_gaussianReal_stdNormalUpperQuantile (by norm_num) (by norm_num)]
    linarith [three_quarters_le_cdf_gaussianReal_two]
  linarith [hs (by linarith : stdNormalUpperQuantile (1 / 3) - 2 < 0),
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]

private lemma gaussianMean_two_power_ge_three_quarters_half :
    3 / 4 ≤ (gaussianReal 2 1).real (approvalSet gaussianMeanPValue (1 / 2)) := by
  rw [gaussianMeanTestPower_eq 2 (by norm_num) (by norm_num), stdNormalUpperQuantile_apply,
    show (1 - (1 : ℝ) / 2) = 1 / 2 by norm_num, stdNormalQuantile_one_half, zero_sub,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  linarith [three_quarters_le_cdf_gaussianReal_two]

private lemma measurable_gaussianMeanPValue_err : Measurable gaussianMeanPValue := by
  rw [show gaussianMeanPValue = fun z ↦ 1 - cdf (gaussianReal 0 1) z from
    funext gaussianMeanPValue_def]
  exact measurable_const.sub (monotone_cdf (gaussianReal 0 1)).measurable

/-- Positive non-vacuity witness for multi-threshold staircase sharpness:
with `K = 2` strictly increasing thresholds `![1 / 4, 1 / 3]` on continuous Gaussian mean testing
(`θ₁ = 2`, CRRA `γ = 1 / 2`, `W₀ = 25`, `C = 16`, `R = 55`), `thmStaircase_strictMono` produces a
`2`-component agent mixture matching `simplePsi > 0` exactly at `1 / 4` and within `1 / 10` at
`1 / 3`. -/
theorem nonVacuity_staircase_twoThresholds :
    let H := HypothesisPartition.twoPoint
    let P : Kernel Bool ℝ := Kernel.ofFunOfCountable fun b : Bool ↦
      gaussianReal (if b then (2 : ℝ) else 0) 1
    let X := gaussianMeanPValue
    let R : ℝ → ℝ := fun _ ↦ 55
    let U := crraUtility (1 / 2)
    let τ : Fin 2 → ℝ := ![1 / 4, 1 / 3]
    let ε : ℝ := 1 / 10
    IsMarkovKernel P ∧ IsSuperUniformNull H P X ∧ HasNonDominatingCost P R 16 ∧
    IsStochasticallyMonotoneReward H P R ∧ HasCondIndepEvidenceReward P X R ∧
    ConcaveOn ℝ (Ici (25 - 16)) U ∧ MonotoneOn U (Ici (25 - 16)) ∧ StrictMono τ ∧
    (∀ i : Fin 2, approvalProb P X false (τ i) < approvalProb P X true (τ i)) ∧
    (∀ i : Fin 2, approvalProb P X false (τ i) * pointwiseUtilityGain P U 25 16 R false <
      denyUtilityLoss U 25 16) ∧
    denyUtilityLoss U 25 16 ≤
      approvalProb P X true (τ 0) * pointwiseUtilityGain P U 25 16 R true ∧
    0 < simplePsi P U 25 16 X R false true (τ 0) ∧
    0 < simplePsi P U 25 16 X R false true (τ 1) ∧
    ∃ (q₀ π : Fin 2 → ℝ),
      (∀ i, q₀ i ∈ Icc (0 : ℝ) 1) ∧ (∀ i, π i ∈ Icc (0 : ℝ) 1) ∧ (∑ i : Fin 2, π i = 1) ∧
      simplePsi P U 25 16 X R false true (τ 0) =
        mixtureAgentFDR H P U 25 16 X R false true q₀ π (τ 0) ∧
      ∀ i : Fin 2, 0 < i.val →
        simplePsi P U 25 16 X R false true (τ i) ≤
          mixtureAgentFDR H P U 25 16 X R false true q₀ π (τ i) + ε := by
  intro H P X R U τ ε
  have hP_eq : P = gaussianMeanKernel 2 := by dsimp [P]; rw [gaussianMeanKernel_def]
  have hP_markov : IsMarkovKernel P := by rw [hP_eq]; infer_instance
  obtain ⟨hNDC, hStoch, hIndep⟩ := constReward_standing H P X (c := 55) (C := 16) (by norm_num)
  have hU_conc : ConcaveOn ℝ (Ici (25 - 16)) U := (concaveOn_crraUtility (γ := 1 / 2)
    (by norm_num)).subset (fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx) (convex_Ici _)
  have hU_mono : MonotoneOn U (Ici (25 - 16)) := (monotoneOn_crraUtility (γ := 1 / 2)
    (by norm_num)).mono fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx
  have hstrict : StrictMono τ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [τ] at hij ⊢; norm_num
  obtain ⟨hU9, hU25, _, hU64⟩ : U 9 = 6 ∧ U 25 = 10 ∧ U 36 = 12 ∧ U 64 = 16 :=
    crraUtility_half_eval_9_25_36_64
  have hΔdeny : denyUtilityLoss U 25 16 = 4 := by rw [denyUtilityLoss_def]; norm_num [hU25, hU9]
  have hΔ_val : ∀ θ, pointwiseUtilityGain P U 25 16 R θ = 10 := fun _ ↦ by
    rw [pointwiseUtilityGain_def]; dsimp [R]; rw [integral_const, probReal_univ, one_smul]
    norm_num [hU64, hU9]
  have hβ₀_0 : approvalProb P X false (τ 0) = 1 / 4 := by
    rw [approvalProb_def, hP_eq, gaussianMeanKernel_apply]
    simpa [τ, X] using gaussianMean_nullApprovalProb_eq (τ := 1 / 4) (by norm_num) (by norm_num)
  have hβ₀_1 : approvalProb P X false (τ 1) = 1 / 3 := by
    rw [approvalProb_def, hP_eq, gaussianMeanKernel_apply]
    simpa [τ, X] using gaussianMean_nullApprovalProb_eq (τ := 1 / 3) (by norm_num) (by norm_num)
  have hβ₁_0 : 1 / 2 ≤ approvalProb P X true (τ 0) := by
    rw [approvalProb_def, hP_eq, gaussianMeanKernel_apply]
    simpa [τ, X] using gaussianMean_two_power_ge_half_one_quarter
  have hβ₁_1 : 1 / 2 < approvalProb P X true (τ 1) := by
    rw [approvalProb_def, hP_eq, gaussianMeanKernel_apply]
    simpa [τ, X] using gaussianMean_two_power_gt_half_one_third
  have hpow : ∀ i : Fin 2, approvalProb P X false (τ i) < approvalProb P X true (τ i) :=
    Fin.forall_fin_two.mpr ⟨by linarith, by linarith⟩
  have hnondeg : ∀ i : Fin 2, approvalProb P X false (τ i) *
      pointwiseUtilityGain P U 25 16 R false < denyUtilityLoss U 25 16 :=
    Fin.forall_fin_two.mpr ⟨by rw [hΔ_val false, hΔdeny, hβ₀_0]; norm_num,
      by rw [hΔ_val false, hΔdeny, hβ₀_1]; norm_num⟩
  have hideal : denyUtilityLoss U 25 16 ≤
      approvalProb P X true (τ 0) * pointwiseUtilityGain P U 25 16 R true := by
    rw [hΔdeny, hΔ_val true]; linarith
  have hpsi_pos : ∀ i : Fin 2, 0 < simplePsi P U 25 16 X R false true (τ i) := by
    have mk (i : Fin 2) (h0 : 0 < approvalProb P X false (τ i))
        (h1 : 0 < approvalProb P X true (τ i) * 10 - 4) :
        0 < simplePsi P U 25 16 X R false true (τ i) := by
      rw [simplePsi_def, knownBetaBound_def, hΔ_val false, hΔ_val true, hΔdeny]
      exact mul_pos h0 (div_pos h1 (knownBetaBound_denom_pos (Δ₀ := 10) (Δ₁ := 10)
        (approvalProb_nonneg P X false (τ i)) (hpow i) le_rfl (by norm_num : (0 : ℝ) < 4)))
    exact Fin.forall_fin_two.mpr
      ⟨mk 0 (by linarith) (by linarith), mk 1 (by linarith) (by linarith)⟩
  exact ⟨hP_markov,
    by dsimp [H, X]; rw [hP_eq, gaussianMeanKernel_def]; exact gaussianMean_isSuperUniformNull,
    hNDC, hStoch, hIndep, hU_conc, hU_mono, hstrict, hpow, hnondeg, hideal,
    hpsi_pos 0, hpsi_pos 1, thmStaircase_strictMono (H := H) (θ₀ := false) (θ₁ := true)
      (by simp [H]) (by simp [H]) measurable_gaussianMeanPValue_err measurable_const hStoch hIndep
      hU_mono (by linarith) (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by norm_num)
      (fun _ ↦ integrable_const _) (by rw [hΔ_val true]; norm_num)
      Nat.zero_lt_two τ hstrict hpow hnondeg hideal (by norm_num : (0 : ℝ) < ε)⟩

/-- Positive non-vacuity witness for maximin-optimal and suboptimal thresholds:
on the non-constant stochastic-reward CRRA (`γ = 1 / 2`) continuous Gaussian model with principal
weights `(ω₀, ω₁) = (5, 3)` (`ω₁ / (ω₁ + ω₀) = 3 / 8`), applying `propMaximin` establishes both
`IsMaximinOptimal` at `τ = 1 / 3` (`0 < tildePsi ≤ 4 / 11 < 3 / 8`) and `¬ IsMaximinOptimal` at
`τ = 1 / 2` (`3 / 8 < 8 / 17 ≤ tildePsi`). -/
theorem nonVacuity_propMaximin_optimal_and_suboptimal :
    let H := HypothesisPartition.twoPoint
    let ν₀ : Measure ℝ := mixturePrior (1 / 2) (Measure.dirac (16 : ℝ)) (Measure.dirac 27)
    let ν₁ : Measure ℝ := mixturePrior (1 / 2) (Measure.dirac (27 : ℝ)) (Measure.dirac 55)
    let P : Kernel Bool (ℝ × ℝ) := Kernel.ofFunOfCountable fun b : Bool ↦
      (gaussianReal (if b then (2 : ℝ) else 0) 1).prod (if b then ν₁ else ν₀)
    let X : ℝ × ℝ → ℝ := fun ω ↦ gaussianMeanPValue ω.1
    let R : ℝ × ℝ → ℝ := Prod.snd
    let U := crraUtility (1 / 2)
    let Δ₀ := (∫ r, U (25 + r - 16) ∂ν₀) - U (25 - 16)
    let Δ₁ := (∫ r, U (25 + r - 16) ∂ν₁) - U (25 - 16)
    let Δdeny := denyUtilityLoss U 25 16
    (∀ θ : Bool, ¬ ∃ c : ℝ, R =ᵐ[P θ] fun _ ↦ c) ∧
    IsMarkovKernel P ∧ IsSuperUniformNull H P X ∧ HasNonDominatingCost P R 16 ∧
    IsStochasticallyMonotoneReward H P R ∧ HasCondIndepEvidenceReward P X R ∧
    ConcaveOn ℝ (Ici (25 - 16)) U ∧ MonotoneOn U (Ici (25 - 16)) ∧
    (∀ θ ∈ H.nullSet, (P θ).map R = ν₀) ∧ (∀ θ ∈ H.altSet, (P θ).map R = ν₁) ∧
    Δ₀ = 5 ∧ Δ₁ = 8 ∧ Δdeny = 4 ∧
    supNullApprovalProb H P X (1 / 3) < supAltApprovalProb H P X (1 / 3) ∧
    0 < tildePsi H P X (1 / 3) Δ₀ Δ₁ Δdeny ∧ tildePsi H P X (1 / 3) Δ₀ Δ₁ Δdeny ≤ 4 / 11 ∧
    tildePsi H P X (1 / 3) Δ₀ Δ₁ Δdeny ≤ 3 / (3 + 5) ∧
    IsMaximinOptimal H P U 25 16 X R 5 3 (1 / 3) ∧
    supNullApprovalProb H P X (1 / 2) < supAltApprovalProb H P X (1 / 2) ∧
    8 / 17 ≤ tildePsi H P X (1 / 2) Δ₀ Δ₁ Δdeny ∧
    3 / (3 + 5) < tildePsi H P X (1 / 2) Δ₀ Δ₁ Δdeny ∧
    ¬ IsMaximinOptimal H P U 25 16 X R 5 3 (1 / 2) := by
  intro H ν₀ ν₁ P X R U Δ₀ Δ₁ Δdeny
  have hP_eq : P = stochasticGaussianKernel := by
    dsimp [P]; rw [stochasticGaussianKernel_def]
    congr 1 with b; cases b <;> simp [stochasticRewardLaw_def, twoPointEquiprobable_def, ν₀, ν₁]
  have hX_eq : X = gaussianMeanPValue ∘ Prod.fst := rfl
  have hP_markov : IsMarkovKernel P := by rw [hP_eq]; infer_instance
  obtain ⟨hnonconst, hSU, hNDC, hStoch, hIndep, hU_conc, hU_mono, _⟩ :=
    nonVacuity_stochasticReward_joint
  have hStoch' : IsStochasticallyMonotoneReward H P R := hP_eq ▸ hStoch
  have hIndep' : HasCondIndepEvidenceReward P X R := hP_eq ▸ hX_eq ▸ hIndep
  have hν₀_prob : IsProbabilityMeasure ν₀ := isProbabilityMeasure_mixturePrior (by norm_num) _ _
  have hν₁_prob : IsProbabilityMeasure ν₁ := isProbabilityMeasure_mixturePrior (by norm_num) _ _
  have hR_law₀ : ∀ θ ∈ H.nullSet, (P θ).map R = ν₀ := fun θ hθ ↦ by
    obtain rfl : θ = false := by simpa [H] using hθ
    dsimp [P, R]; rw [Kernel.ofFunOfCountable, Kernel.coe_mk]; simp [Measure.map_snd_prod]
  have hR_law₁ : ∀ θ ∈ H.altSet, (P θ).map R = ν₁ := fun θ hθ ↦ by
    obtain rfl : θ = true := by simpa [H] using hθ
    dsimp [P, R]; rw [Kernel.ofFunOfCountable, Kernel.coe_mk]; simp [Measure.map_snd_prod]
  have hU_meas : Measurable (fun r : ℝ ↦ U (25 + r - 16)) := by
    rw [show U = fun w ↦ 2 * √w from funext crraUtility_half_apply]
    exact measurable_const.mul (Real.continuous_sqrt.measurable.comp
      ((measurable_const.add measurable_id).sub measurable_const))
  obtain ⟨hU9, hU25, hU36, hU64⟩ : U 9 = 6 ∧ U 25 = 10 ∧ U 36 = 12 ∧ U 64 = 16 :=
    crraUtility_half_eval_9_25_36_64
  have hΔ₀_eq : Δ₀ = 5 := by
    dsimp [Δ₀, ν₀]; rw [integral_mixture_dirac (by norm_num) 16 27 hU_meas]
    norm_num [hU25, hU36, hU9]
  have hΔ₁_eq : Δ₁ = 8 := by
    dsimp [Δ₁, ν₁]; rw [integral_mixture_dirac (by norm_num) 27 55 hU_meas]
    norm_num [hU36, hU64, hU9]
  have hΔdeny_eq : Δdeny = 4 := by
    rw [show Δdeny = denyUtilityLoss U 25 16 from rfl, denyUtilityLoss_def]; norm_num [hU25, hU9]
  have happ_eq (b : Bool) (τ : ℝ) : approvalProb P X b τ =
      (gaussianReal (if b then (2 : ℝ) else 0) 1).real (approvalSet gaussianMeanPValue τ) := by
    have hset : approvalSet X τ = approvalSet gaussianMeanPValue τ ×ˢ univ := by ext ω; simp [X]
    dsimp [P]; rw [approvalProb_def, hset, Kernel.ofFunOfCountable, Kernel.coe_mk, Measure.real,
      Measure.real]; cases b <;> simp [Measure.prod_prod]
  have hβ₀ (τ : ℝ) (h0 : 0 < τ) (h1 : τ < 1) : approvalProb P X false τ = τ := by
    rw [happ_eq false]; simpa using gaussianMean_nullApprovalProb_eq h0 h1
  have hβ₀_third := hβ₀ (1 / 3) (by norm_num) (by norm_num)
  have hβ₀_half := hβ₀ (1 / 2) (by norm_num) (by norm_num)
  have hβ₁_third_gt : 1 / 2 < approvalProb P X true (1 / 3) := by
    rw [happ_eq true]; simpa using gaussianMean_two_power_gt_half_one_third
  have hβ₁_half_ge : 3 / 4 ≤ approvalProb P X true (1 / 2) := by
    rw [happ_eq true]; simpa using gaussianMean_two_power_ge_three_quarters_half
  have hsup_lt (τ : ℝ) (h : approvalProb P X false τ < approvalProb P X true τ) :
      supNullApprovalProb H P X τ < supAltApprovalProb H P X τ := by
    rwa [(supApprovalProb_twoPoint P X τ).1, (supApprovalProb_twoPoint P X τ).2]
  have hsup_third := hsup_lt (1 / 3) (by linarith)
  have hsup_half := hsup_lt (1 / 2) (by linarith)
  have htilde_eq (τ : ℝ) : tildePsi H P X τ Δ₀ Δ₁ Δdeny =
      knownBetaBound (approvalProb P X false τ) (approvalProb P X true τ) 5 8 4 := by
    rw [tildePsi_def, (supApprovalProb_twoPoint P X τ).1, (supApprovalProb_twoPoint P X τ).2,
      hΔ₀_eq, hΔ₁_eq, hΔdeny_eq]
  have htilde_third_pos : 0 < tildePsi H P X (1 / 3) Δ₀ Δ₁ Δdeny := by
    rw [htilde_eq, knownBetaBound_def, hβ₀_third]
    exact mul_pos (by norm_num) (div_pos (by linarith) (knownBetaBound_denom_pos (β₀ := 1 / 3)
      (β₁ := approvalProb P X true (1 / 3)) (Δ₀ := 5) (Δ₁ := 8) (Δdeny := 4)
      (by norm_num) (by linarith) (by norm_num) (by norm_num)))
  have htilde_third_le : tildePsi H P X (1 / 3) Δ₀ Δ₁ Δdeny ≤ 4 / 11 := by
    rw [htilde_eq, hβ₀_third]
    linarith [knownBetaBound_mono_beta₁ (β₀ := 1 / 3) (β₁ := approvalProb P X true (1 / 3))
      (β₁' := 1) (Δ₀ := 5) (Δ₁ := 8) (Δdeny := 4) (by norm_num) (by linarith)
      (approvalProb_le_one P X true (1 / 3)) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by norm_num),
      show knownBetaBound (1 / 3 : ℝ) 1 5 8 4 = 4 / 11 by rw [knownBetaBound_def]; norm_num]
  have htilde_half_ge : 8 / 17 ≤ tildePsi H P X (1 / 2) Δ₀ Δ₁ Δdeny := by
    rw [htilde_eq, hβ₀_half]
    linarith [knownBetaBound_mono_beta₁ (β₀ := 1 / 2) (β₁ := 3 / 4)
      (β₁' := approvalProb P X true (1 / 2)) (Δ₀ := 5) (Δ₁ := 8) (Δdeny := 4) (by norm_num)
      (by norm_num) hβ₁_half_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
      show knownBetaBound (1 / 2 : ℝ) (3 / 4) 5 8 4 = 8 / 17 by rw [knownBetaBound_def]; norm_num]
  have hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω := fun θ ↦
    ae_of_ae_map measurable_snd.aemeasurable <| by
      cases θ
      · rw [hR_law₀ false (by simp [H])]
        exact (ae_mem_mixture_dirac _ 16 27).mono fun r h ↦ by
          rcases h with rfl | rfl <;> norm_num
      · rw [hR_law₁ true (by simp [H])]
        exact (ae_mem_mixture_dirac _ 27 55).mono fun r h ↦ by
          rcases h with rfl | rfl <;> norm_num
  have hpm (τ : ℝ) (hsup : supNullApprovalProb H P X τ < supAltApprovalProb H P X τ) :
      IsMaximinOptimal H P U 25 16 X R 5 3 τ ↔ tildePsi H P X τ Δ₀ Δ₁ Δdeny ≤ 3 / (3 + 5) :=
    propMaximin (H := H) (P := P) ⟨false, by simp [H]⟩ ⟨true, by simp [H]⟩
      (measurable_gaussianMeanPValue_err.comp measurable_fst) measurable_snd hStoch' hIndep'
      hU_mono (by linarith) hR_nn hR_law₀ hR_law₁ (integrable_mixture_dirac _ _)
      (integrable_mixture_dirac _ _) (by norm_num) (by norm_num) hsup
  exact ⟨hP_eq ▸ hnonconst, hP_markov, hP_eq ▸ hX_eq ▸ hSU, hP_eq ▸ hNDC, hStoch', hIndep',
    hU_conc, hU_mono, hR_law₀, hR_law₁, hΔ₀_eq, hΔ₁_eq, hΔdeny_eq, hsup_third, htilde_third_pos,
    htilde_third_le, by linarith, (hpm (1 / 3) hsup_third).mpr (by linarith), hsup_half,
    htilde_half_ge, by linarith, by rw [hpm (1 / 2) hsup_half]; linarith⟩

end Papers.arxiv_2412_16452
