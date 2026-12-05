/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shai Ben-David, Alex Bie, Gautam Kamath,
   Tosca Lechner, "Distribution Learnability and Robustness", arXiv:2406.17814 (v1),
   https://arxiv.org/abs/2406.17814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2406_17814.Defs
public import Papers.arxiv_2406_17814.LowerBound
public import Papers.arxiv_2406_17814.Privacy
public import Papers.arxiv_2406_17814.SampleCompression

import PaperLib.InformationTheory.DifferentialPrivacy.Basic
import PaperLib.InformationTheory.DifferentialPrivacy.GroupPrivacy
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Non-Degenerate Joint-Hypothesis Witnesses (`arXiv:2406.17814v1`)

This module provides unconditional, non-degenerate (two-point, non-singleton) witnesses
simultaneously satisfying the paper-local predicates used in the main theorems:
- `IsTvPacking` (`prop:packing`)
- `IsPureDPLearnable` (`thm:pure-dp->?`, `thm:pure-dp->robust-pure-dp`, `thm:dp-theorems`)
- `IsAlphaSubtractivelyRobustlyLearnable` (`thm:general`, `thm:informal:general`)
- `IsKnownSubtractivelyRobustlyLearnable` (`cor:general`, `thm:jor22_subtractive`)
- `HasMeasurableRobustCompressionWith` and `HasAlphaRobustCompression`
  (`abhlmp_compression_implies_robust_learning`,
   `abhlmp_discrete_compression_implies_robust_learning`)

All declarations are encapsulated inside `namespace Papers.«arxiv-2406.17814»`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory MeasurableSpace
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2406_17814

/-- Non-degenerate two-distribution benchmark class `{δ_{(0,0)}, δ_{(1,0)}}` on `ℕ × ℕ`. -/
def twoPointClass : Set (ProbabilityMeasure (ℕ × ℕ)) :=
  {diracNatPair (0, 0), diracNatPair (1, 0)}

/-- Unfolding formula for `twoPointClass`. -/
lemma twoPointClass_def :
    twoPointClass = {diracNatPair (0, 0), diracNatPair (1, 0)} := by
  unfold twoPointClass; rfl

private lemma diracNatPair_zero_ne_one : diracNatPair (0, 0) ≠ diracNatPair (1, 0) := by
  intro h
  have hmem := congrArg
    (fun p : ProbabilityMeasure (ℕ × ℕ) ↦ (p : Measure (ℕ × ℕ)).real {(0, 0)}) h
  simp only [diracNatPair_real_singleton] at hmem
  norm_num at hmem

private lemma probTvDist_dirac_ne_witness {z w : ℕ × ℕ} (hzw : z ≠ w) :
    probTvDist (diracNatPair z : Measure (ℕ × ℕ)) (diracNatPair w : Measure (ℕ × ℕ)) = 1 := by
  rw [toMeasure_diracNatPair, toMeasure_diracNatPair, probTvDist_dirac_left,
    Measure.real_def, Measure.dirac_apply' _ (measurableSet_singleton z)]
  simp [hzw]

/-- Unconditional non-degenerate `1/2`-packing witness for `IsTvPacking` (`prop:packing`). -/
theorem nonvacuity_tvPacking :
    ∃ P : Finset (ProbabilityMeasure (ℕ × ℕ)),
      IsTvPacking twoPointClass (1 / 2) P ∧ P.card = 2 := by
  classical
  let P : Finset (ProbabilityMeasure (ℕ × ℕ)) := {diracNatPair (0, 0), diracNatPair (1, 0)}
  refine ⟨P, (isTvPacking_iff twoPointClass (1 / 2) P).mpr ⟨?_, ?_⟩, ?_⟩
  · intro q hq
    simp only [P, Finset.coe_insert, Finset.coe_singleton] at hq
    exact hq
  · intro p hp q hq hpq
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact absurd rfl hpq
    · rw [probTvDist_dirac_ne_witness (by decide)]; norm_num
    · rw [probTvDist_dirac_ne_witness (by decide)]; norm_num
    · exact absurd rfl hpq
  · exact Finset.card_pair diracNatPair_zero_ne_one

private def twoPointFin (i : Fin 2) : ProbabilityMeasure (ℕ × ℕ) :=
  if i = 0 then diracNatPair (0, 0) else diracNatPair (1, 0)

private def twoPointScore (n : ℕ) (S : Fin n → ℕ × ℕ) (i : Fin 2) : ℝ :=
  ((Finset.univ.filter fun t : Fin n ↦ S t = (i.1, 0)).card : ℝ) / (n : ℝ)

private lemma twoPointScore_sens {n : ℕ} (hn : 0 < n) :
    HasSensitivity AdjacentDatasets (twoPointScore n) (1 / (n : ℝ)) := by
  rw [hasSensitivity_iff]
  intro S S' hAdj i
  rw [adjacentDatasets_iff] at hAdj
  rcases hAdj with ⟨t₀, hEq⟩
  let f : (Fin n → ℕ × ℕ) → Fin n → ℝ := fun T t ↦ if T t = (i.1, 0) then 1 else 0
  have hscore : ∀ T : Fin n → ℕ × ℕ,
      twoPointScore n T i = (∑ t : Fin n, f T t) / (n : ℝ) := by
    intro T
    dsimp [twoPointScore, f]
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [hscore S, hscore S', ← sub_div, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single t₀ (fun t _ ht ↦ by simp [f, hEq t ht])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [abs_div, abs_of_pos (a := (n : ℝ)) (Nat.cast_pos.mpr hn)]
  have habs1 : |f S t₀ - f S' t₀| ≤ 1 := by
    dsimp [f]
    split_ifs <;> norm_num
  exact div_le_div_of_nonneg_right habs1 (Nat.cast_nonneg n)

private def twoPointExpKernel (ε : ℝ) (n : ℕ) :
    Kernel (Fin n → ℕ × ℕ) (ProbabilityMeasure (ℕ × ℕ)) :=
  let hM := expMechanism_isDiscreteMarkovKernel (twoPointScore n) (1 / (n : ℝ)) ε
  Kernel.mk (fun S ↦ ((hM.toMeasure S).map twoPointFin)) (by
    classical
    refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
    have hfun : (fun S : Fin n → ℕ × ℕ ↦ ((hM.toMeasure S).map twoPointFin) E) = fun S ↦
        ENNReal.ofReal (∑ i : Fin 2,
          if twoPointFin i ∈ E then
            expMechanism (twoPointScore n) (1 / (n : ℝ)) ε S i else 0) := by
      ext S
      rw [Measure.map_apply (measurable_of_finite twoPointFin) hE]
      have _ := hM.toMeasure_isProbabilityMeasure S
      rw [← ofReal_measureReal (measure_ne_top _ _),
        hM.measureReal_toMeasure_eq_sum S (twoPointFin ⁻¹' E)]
      congr 1
    rw [hfun]
    refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun i _ ↦ ?_)
    by_cases hi : twoPointFin i ∈ E
    · simp only [hi, ↓reduceIte, expMechanism_apply, expMechanismZ_apply]
      have hExp : ∀ j : Fin 2, Measurable
          (fun S : Fin n → ℕ × ℕ ↦
            Real.exp (ε * twoPointScore n S j / (2 * (1 / (n : ℝ))))) := fun j ↦
        Real.measurable_exp.comp
          ((measurable_const.mul (measurable_of_countable _)).div_const _)
      exact (hExp i).div (Finset.measurable_sum _ fun j _ ↦ hExp j)
    · simp only [hi, ↓reduceIte, measurable_const])

private lemma isMarkovKernel_twoPointExpKernel (ε : ℝ) (n : ℕ) :
    IsMarkovKernel (twoPointExpKernel ε n) :=
  IsMarkovKernel.mk fun S ↦ by
    have _ :=
      (expMechanism_isDiscreteMarkovKernel (twoPointScore n) (1 / (n : ℝ)) ε
        ).toMeasure_isProbabilityMeasure S
    exact (Measure.isProbabilityMeasure_map_iff (measurable_of_finite twoPointFin).aemeasurable).mpr
      inferInstance

private lemma pi_diracNatPair_const {n : ℕ} (z : ℕ × ℕ) :
    (Measure.pi fun _ : Fin n ↦ (diracNatPair z : Measure (ℕ × ℕ))) =
      Measure.dirac (fun _ : Fin n ↦ z) := by
  rw [toMeasure_diracNatPair]
  symm
  refine Measure.pi_eq (fun s _ ↦ ?_) |>.symm
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete)]
  by_cases hmem : (fun _ : Fin n ↦ z) ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hmem, Pi.one_apply]
    have hz : ∀ i : Fin n, z ∈ s i := fun i ↦ hmem i (Set.mem_univ i)
    simp [hz]
  · rw [Set.indicator_of_notMem hmem]
    simp only [Set.mem_univ_pi, not_forall] at hmem
    obtain ⟨i₀, hi₀⟩ := hmem
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀)]
    simp [hi₀]

private lemma twoPointExpKernel_learns {α β ε : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) (hε0 : 0 < ε)
    {n : ℕ} (hn : max 1 ⌈2 * Real.log (1 / β) / ε⌉₊ ≤ n) (i : Fin 2) :
    LearnsDist (twoPointExpKernel ε n) (twoPointFin i) (twoPointFin i) α β := by
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)) hn
  have h_all : twoPointFin i = diracNatPair (i.1, 0) := by
    fin_cases i <;> rfl
  let S₀ : Fin n → ℕ × ℕ := fun _ ↦ (i.1, 0)
  have hpi : (Measure.pi fun _ : Fin n ↦ (twoPointFin i : Measure (ℕ × ℕ))) = Measure.dirac S₀ := by
    rw [h_all, pi_diracNatPair_const]
  rw [learnsDist_iff, hpi, Measure.dirac_bind (Kernel.measurable _)]
  have h_mem : twoPointFin i ∈
      {q : ProbabilityMeasure (ℕ × ℕ) |
        probTvDist (q : Measure (ℕ × ℕ)) (twoPointFin i : Measure (ℕ × ℕ)) ≤ α} := by
    simp only [Set.mem_ofPred_eq, probTvDist_self]
    exact hα0.le
  have hM := expMechanism_isDiscreteMarkovKernel (twoPointScore n) (1 / (n : ℝ)) ε
  have h_meas_ball : MeasurableSet {q : ProbabilityMeasure (ℕ × ℕ) |
      probTvDist (q : Measure (ℕ × ℕ)) (twoPointFin i : Measure (ℕ × ℕ)) ≤ α} :=
    measurableSet_ball_probTvDist (twoPointFin i) α
  have hge_exp : expMechanism (twoPointScore n) (1 / (n : ℝ)) ε S₀ i ≤
      (twoPointExpKernel ε n S₀).real
        {q : ProbabilityMeasure (ℕ × ℕ) |
          probTvDist (q : Measure (ℕ × ℕ)) (twoPointFin i : Measure (ℕ × ℕ)) ≤ α} := by
    change expMechanism (twoPointScore n) (1 / (n : ℝ)) ε S₀ i ≤
      ((hM.toMeasure S₀).map twoPointFin).real
        {q : ProbabilityMeasure (ℕ × ℕ) |
          probTvDist (q : Measure (ℕ × ℕ)) (twoPointFin i : Measure (ℕ × ℕ)) ≤ α}
    rw [measureReal_def, Measure.map_apply (measurable_of_finite twoPointFin) h_meas_ball]
    have _ := hM.toMeasure_isProbabilityMeasure S₀
    rw [← measureReal_def, hM.measureReal_toMeasure_eq_sum S₀ (twoPointFin ⁻¹' _)]
    have hmem_pre : i ∈ twoPointFin ⁻¹'
        {q : ProbabilityMeasure (ℕ × ℕ) |
          probTvDist (q : Measure (ℕ × ℕ)) (twoPointFin i : Measure (ℕ × ℕ)) ≤ α} := h_mem
    have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ (twoPointFin ⁻¹'
        {q : ProbabilityMeasure (ℕ × ℕ) |
          probTvDist (q : Measure (ℕ × ℕ)) (twoPointFin i : Measure (ℕ × ℕ)) ≤ α}).indicator
        (expMechanism (twoPointScore n) (1 / (n : ℝ)) ε S₀) j := fun j _ ↦
      Set.indicator_nonneg (fun k _ ↦ by
        rw [expMechanism_apply, expMechanismZ_apply]
        exact div_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)) j
    have hle := Finset.single_le_sum hnonneg (Finset.mem_univ i)
    simpa only [Set.indicator_of_mem hmem_pre] using hle
  have hscore_i : twoPointScore n S₀ i = 1 := by
    dsimp [twoPointScore, S₀]
    rw [Finset.filter_true_of_mem (fun _ _ ↦ rfl), Finset.card_univ, Fintype.card_fin]
    exact div_self (a := (n : ℝ)) (Nat.cast_ne_zero.mpr hn_pos.ne')
  have hscore_other : ∀ j : Fin 2, j ≠ i → twoPointScore n S₀ j = 0 := by
    intro j hji
    have hemp : Finset.univ.filter (fun t : Fin n ↦ S₀ t = (j.1, 0)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t _ heq
      have hij : i.1 = j.1 := (Prod.mk.inj heq).1
      exact hji (Fin.ext hij.symm)
    dsimp [twoPointScore]
    rw [hemp, Finset.card_empty]
    simp
  have hZ : expMechanismZ (twoPointScore n) (1 / (n : ℝ)) ε S₀ =
      Real.exp (ε * (n : ℝ) / 2) + 1 := by
    rw [expMechanismZ_apply, Fin.sum_univ_two]
    fin_cases i
    · have h0 := hscore_i
      have h1 := hscore_other 1 (by decide)
      dsimp at h0 h1
      rw [h0, h1]
      have heq1 : ε * 1 / (2 * (1 / (n : ℝ))) = ε * (n : ℝ) / 2 := by field_simp [hn_pos.ne']
      have heq0 : ε * 0 / (2 * (1 / (n : ℝ))) = 0 := by ring
      rw [heq1, heq0, Real.exp_zero]
    · have h1 := hscore_i
      have h0 := hscore_other 0 (by decide)
      dsimp at h0 h1
      rw [h0, h1]
      have heq1 : ε * 1 / (2 * (1 / (n : ℝ))) = ε * (n : ℝ) / 2 := by field_simp [hn_pos.ne']
      have heq0 : ε * 0 / (2 * (1 / (n : ℝ))) = 0 := by ring
      rw [heq1, heq0, Real.exp_zero, add_comm]
  have hexp_eq : expMechanism (twoPointScore n) (1 / (n : ℝ)) ε S₀ i =
      Real.exp (ε * (n : ℝ) / 2) / (Real.exp (ε * (n : ℝ) / 2) + 1) := by
    rw [expMechanism_apply, hZ, hscore_i]
    congr 1
    field_simp [hn_pos.ne']
  have h_ceil : 2 * Real.log (1 / β) / ε ≤ (n : ℝ) := by
    have hle : (Nat.ceil (2 * Real.log (1 / β) / ε) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_max_right 1 _).trans hn
    exact (Nat.le_ceil _).trans hle
  have hlog : Real.log (1 / β) ≤ ε * (n : ℝ) / 2 := by
    have hmul := mul_le_mul_of_nonneg_left h_ceil hε0.le
    have : ε * (2 * Real.log (1 / β) / ε) / 2 = Real.log (1 / β) := by field_simp [hε0.ne']
    linarith
  have h_exp_le : Real.exp (- (ε * (n : ℝ) / 2)) ≤ β := by
    rw [← Real.exp_log hβ0, Real.exp_le_exp]
    have hlog' : -Real.log (1 / β) = Real.log β := by rw [one_div, Real.log_inv, neg_neg]
    linarith
  have hprob_ge :
      1 - β ≤ Real.exp (ε * (n : ℝ) / 2) / (Real.exp (ε * (n : ℝ) / 2) + 1) := by
    have hexp_pos : 0 < Real.exp (ε * (n : ℝ) / 2) := Real.exp_pos _
    have hdenom_pos : 0 < Real.exp (ε * (n : ℝ) / 2) + 1 := by positivity
    rw [le_div_iff₀ hdenom_pos]
    have h1 : 1 ≤ β * Real.exp (ε * (n : ℝ) / 2) := by
      rw [← mul_le_mul_iff_right₀ (Real.exp_pos (- (ε * (n : ℝ) / 2)))]
      calc Real.exp (- (ε * (n : ℝ) / 2)) * 1
          = Real.exp (- (ε * (n : ℝ) / 2)) := mul_one _
        _ ≤ β := h_exp_le
        _ = β * (Real.exp (ε * (n : ℝ) / 2) * Real.exp (- (ε * (n : ℝ) / 2))) := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ = Real.exp (- (ε * (n : ℝ) / 2)) * (β * Real.exp (ε * (n : ℝ) / 2)) := by ring
    nlinarith
  exact hprob_ge.trans (hexp_eq ▸ hge_exp)

/-- Unconditional non-degenerate pure DP learnability and robustness witnesses
on `twoPointClass`. -/
theorem nonvacuity_pureDP_and_robustness :
    twoPointClass.Nonempty ∧
      IsPureDPLearnable twoPointClass ∧
      IsPureDPAlphaRobustlyLearnable twoPointClass 3 ∧
      IsAlphaRobustlyLearnable twoPointClass 3 ∧
      IsAlphaSubtractivelyRobustlyLearnable twoPointClass 3 ∧
      IsKnownSubtractivelyRobustlyLearnable twoPointClass (1 / 4) 3 := by
  have hne : twoPointClass.Nonempty := ⟨diracNatPair (0, 0), Or.inl rfl⟩
  have hdp : IsPureDPLearnable twoPointClass := by
    rw [isPureDPLearnable_iff]
    refine ⟨fun _ _ ε n ↦ twoPointExpKernel ε n,
      fun _ _ ε n ↦ isMarkovKernel_twoPointExpKernel ε n,
      fun _ β ε ↦ max 1 ⌈2 * Real.log (1 / β) / ε⌉₊,
      fun α β ε hα0 _ hβ0 _ hε0 _ n hn ↦ ⟨?_, fun p hp ↦ ?_⟩⟩
    · have hn_pos : 0 < n :=
        lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)) hn
      have hΔ_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
      have hM := expMechanism_isDiscreteMarkovKernel (twoPointScore n) (1 / (n : ℝ)) ε
      have hdp_disc : IsDifferentiallyPrivate hM.toMeasure ε 0 :=
        (isPureDP_expMechanism (twoPointScore_sens hn_pos) hΔ_pos hε0.le
          ).isDifferentiallyPrivate_toMeasure hM
      exact hdp_disc.map (measurable_of_finite twoPointFin)
    · rcases hp with rfl | rfl
      · exact twoPointExpKernel_learns hα0 hβ0 hε0 hn 0
      · exact twoPointExpKernel_learns hα0 hβ0 hε0 hn 1
  have hpure3 : IsPureDPAlphaRobustlyLearnable twoPointClass 3 :=
    thm_pure_dp_robust_pure_dp hne hdp
  have hrob3 : IsAlphaRobustlyLearnable twoPointClass 3 := thm_pure_dp_robust hne hdp
  have hsub3 : IsAlphaSubtractivelyRobustlyLearnable twoPointClass 3 :=
    hrob3.subtractive (by norm_num)
  have hknown : IsKnownSubtractivelyRobustlyLearnable twoPointClass (1 / 4) 3 :=
    hsub3.knownSubtractive (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hne, hdp, hpure3, hrob3, hsub3, hknown⟩

/-- Unconditional non-degenerate robust sample-compression witness on `twoPointClass`. -/
theorem nonvacuity_robustCompression :
    twoPointClass.Nonempty ∧
      HasMeasurableRobustCompressionWith twoPointClass (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1)
        (1 / 4) ∧
      HasAlphaRobustCompression twoPointClass 8 := by
  let J : SampleDecoder (ℕ × ℕ) :=
    ⟨fun L _ ↦ match L with
      | (0, 0) :: _ => diracNatPair (0, 0)
      | _ => diracNatPair (1, 0)⟩
  have hJ_meas : J.IsMeasurable := sampleDecoder_isMeasurable_of_discrete J
  have hcomp : HasMeasurableRobustCompressionWith twoPointClass
      (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (1 / 4) := by
    refine (hasMeasurableRobustCompressionWith_iff _ _ _ _ _).mpr ⟨by norm_num, J, hJ_meas, ?_⟩
    intro q hq p hpq ε hε0 _
    have hsub_ge : ∀ z : ℕ × ℕ, q = diracNatPair z →
        (3 / 4 : ℝ) ≤ (p : Measure (ℕ × ℕ)).real {z} := by
      intro z hqz
      subst hqz
      rw [probTvDist_comm, toMeasure_diracNatPair, probTvDist_dirac_left] at hpq
      linarith
    have h_event_ge : ∀ z : ℕ × ℕ, q = diracNatPair z →
        (p : Measure (ℕ × ℕ)).real {z} ≤
          (Measure.pi fun _ : Fin 1 ↦ (p : Measure (ℕ × ℕ))).real
            {S : Fin 1 → ℕ × ℕ | ∃ (L : List (ℕ × ℕ)) (B : List Bool),
              L.length ≤ 1 ∧ B.length ≤ 0 ∧ (∀ x ∈ L, ∃ i, S i = x) ∧
                probTvDist (J.decode L B : Measure (ℕ × ℕ)) (p : Measure (ℕ × ℕ)) ≤
                  probTvDist (p : Measure (ℕ × ℕ)) (q : Measure (ℕ × ℕ)) + ε} := by
      intro z hqz
      have hev : {S : Fin 1 → ℕ × ℕ | S 0 = z} ⊆
          {S : Fin 1 → ℕ × ℕ | ∃ (L : List (ℕ × ℕ)) (B : List Bool),
            L.length ≤ 1 ∧ B.length ≤ 0 ∧ (∀ x ∈ L, ∃ i, S i = x) ∧
              probTvDist (J.decode L B : Measure (ℕ × ℕ)) (p : Measure (ℕ × ℕ)) ≤
                probTvDist (p : Measure (ℕ × ℕ)) (q : Measure (ℕ × ℕ)) + ε} := by
        intro S hS
        refine ⟨[S 0], [], by simp, by simp, fun x hx ↦ ⟨0, (List.mem_singleton.mp hx).symm⟩, ?_⟩
        rw [show S 0 = z from hS]
        rcases hq with hq0 | hq1
        · have hz0 : z = (0, 0) := by
            have heq := hqz.symm.trans hq0
            by_contra hne
            have hcmp := congrArg (fun m : ProbabilityMeasure (ℕ × ℕ) ↦
              (m : Measure (ℕ × ℕ)).real {z}) heq
            simp [hne] at hcmp
          subst hz0
          change probTvDist (diracNatPair (0, 0) : Measure (ℕ × ℕ)) (p : Measure (ℕ × ℕ)) ≤
            probTvDist (p : Measure (ℕ × ℕ)) (q : Measure (ℕ × ℕ)) + ε
          rw [← hqz, probTvDist_comm (q : Measure (ℕ × ℕ)) (p : Measure (ℕ × ℕ))]
          linarith
        · have hz1 : z = (1, 0) := by
            have heq := hqz.symm.trans hq1
            by_contra hne
            have hcmp := congrArg (fun m : ProbabilityMeasure (ℕ × ℕ) ↦
              (m : Measure (ℕ × ℕ)).real {z}) heq
            simp [hne] at hcmp
          subst hz1
          change probTvDist (diracNatPair (1, 0) : Measure (ℕ × ℕ)) (p : Measure (ℕ × ℕ)) ≤
            probTvDist (p : Measure (ℕ × ℕ)) (q : Measure (ℕ × ℕ)) + ε
          rw [← hqz, probTvDist_comm (q : Measure (ℕ × ℕ)) (p : Measure (ℕ × ℕ))]
          linarith
      have hpre : (Measure.pi fun _ : Fin 1 ↦ (p : Measure (ℕ × ℕ))).real
          {S : Fin 1 → ℕ × ℕ | S 0 = z} = (p : Measure (ℕ × ℕ)).real {z} := by
        have hbox : {S : Fin 1 → ℕ × ℕ | S 0 = z} =
            Set.univ.pi fun _ : Fin 1 ↦ ({z} : Set (ℕ × ℕ)) := by
          ext S
          simp [Fin.forall_fin_one]
        rw [hbox, measureReal_def, Measure.pi_pi, Fin.prod_univ_one]
        simp [measureReal_def]
      rw [← hpre]
      exact measureReal_mono hev
    rcases hq with hq0 | hq1
    · have h34 := hsub_ge (0, 0) hq0
      have hev := h_event_ge (0, 0) hq0
      linarith
    · have h34 := hsub_ge (1, 0) hq1
      have hev := h_event_ge (1, 0) hq1
      linarith
  have halpha : HasAlphaRobustCompression twoPointClass 8 := by
    rw [hasAlphaRobustCompression_def]
    exact ⟨_, _, _, 1 / 4, by norm_num, by norm_num, hcomp.to_hasRobustCompressionWith⟩
  exact ⟨⟨diracNatPair (0, 0), Or.inl rfl⟩, hcomp, halpha⟩

/-- Unconditional non-degenerate joint witness for `prop_packing` (`Arxiv_version.tex:1188-1195`)
exhibiting a size-2 `1/2`-TV packing of `twoPointClass` alongside a `(1 / 2, 0)`-DP Markov kernel
achieving accuracy `(1 / 2) / 2` with failure probability at most `1 / 10`. -/
theorem nonvacuity_propPacking :
    ∃ (P : Finset (ProbabilityMeasure (ℕ × ℕ))) (n : ℕ)
      (A : Kernel (Fin n → ℕ × ℕ) (ProbabilityMeasure (ℕ × ℕ))),
      IsMarkovKernel A ∧ IsTvPacking twoPointClass (1 / 2) P ∧ P.card = 2 ∧
        IsDifferentiallyPrivate
          (fun S ↦ (A S : Measure (ProbabilityMeasure (ℕ × ℕ)))) (1 / 2) 0 ∧
        ∀ p ∈ twoPointClass, LearnsDist A p p ((1 / 2) / 2) (1 / 10) := by
  classical
  obtain ⟨P, hP_pack, hP_card⟩ := nonvacuity_tvPacking
  let n : ℕ := max 1 ⌈2 * Real.log (1 / (1 / 10 : ℝ)) / (1 / 2 : ℝ)⌉₊
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hΔ_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hM := expMechanism_isDiscreteMarkovKernel (twoPointScore n) (1 / (n : ℝ)) (1 / 2)
  have hdp_disc : IsDifferentiallyPrivate hM.toMeasure (1 / 2) 0 :=
    (isPureDP_expMechanism (twoPointScore_sens hn_pos) hΔ_pos (by norm_num)
      ).isDifferentiallyPrivate_toMeasure hM
  have hdp_map : IsDifferentiallyPrivate
      (fun S ↦ (twoPointExpKernel (1 / 2) n S : Measure (ProbabilityMeasure (ℕ × ℕ))))
      (1 / 2) 0 :=
    hdp_disc.map (measurable_of_finite twoPointFin)
  refine ⟨P, n, twoPointExpKernel (1 / 2) n, isMarkovKernel_twoPointExpKernel (1 / 2) n,
    hP_pack, hP_card, hdp_map, fun p hp ↦ ?_⟩
  have hlearn : ∀ i : Fin 2, LearnsDist (twoPointExpKernel (1 / 2) n) (twoPointFin i)
      (twoPointFin i) ((1 / 2) / 2) (1 / 10) := fun i ↦
    twoPointExpKernel_learns (by norm_num) (by norm_num) (by norm_num) le_rfl i
  rcases hp with rfl | rfl
  · exact hlearn 0
  · exact hlearn 1

/-- Unconditional non-degenerate witnesses on `twoPointClass` for realizable learnability,
approximate DP learnability, Huber additive robustness, subtractive robustness, and all three
known-corruption learnability notions across every `η ∈ (0, 1)`. -/
theorem nonvacuity_learnability_and_knownCorruption :
    twoPointClass.Nonempty ∧
      IsRealizablyLearnable twoPointClass ∧
      IsApproxDPLearnable twoPointClass ∧
      IsAlphaHuberAdditivelyRobustlyLearnable twoPointClass 4 ∧
      IsSubtractivelyRobustlyLearnable twoPointClass ∧
      (∀ η : ℝ, 0 < η → η < 1 → IsKnownRobustlyLearnable twoPointClass η 3) ∧
      (∀ η : ℝ, 0 < η → η < 1 → IsKnownAdditivelyRobustlyLearnable twoPointClass η 3) ∧
      (∀ η : ℝ, 0 < η → η < 1 → IsKnownSubtractivelyRobustlyLearnable twoPointClass η 3) := by
  obtain ⟨hne, hdp, _, hrob3, hsub3, _⟩ := nonvacuity_pureDP_and_robustness
  have happrox : IsApproxDPLearnable twoPointClass := hdp.approxDP
  have hreal : IsRealizablyLearnable twoPointClass := happrox.realizable
  have hadd3 : IsAlphaAdditivelyRobustlyLearnable twoPointClass 3 :=
    hrob3.additive (by norm_num)
  have hhuber4 : IsAlphaHuberAdditivelyRobustlyLearnable twoPointClass 4 := by
    simpa only [show (3 : ℝ) + 1 = 4 by norm_num] using hadd3.huber
  have hsubEx : IsSubtractivelyRobustlyLearnable twoPointClass :=
    (isSubtractivelyRobustlyLearnable_iff twoPointClass).mpr ⟨3, hsub3⟩
  refine ⟨hne, hreal, happrox, hhuber4, hsubEx,
    fun η hη0 hη1 ↦ hrob3.knownRobust (by norm_num) hη0 hη1,
    fun η hη0 hη1 ↦ hadd3.knownAdditive (by norm_num) hη0 hη1,
    fun η hη0 hη1 ↦ hsub3.knownSubtractive (by norm_num) hη0 hη1⟩

/-- Unconditional non-degenerate witness for `HasMeasurableRealizableCompressionWith`
(`abhlmp_realizable_compression_implies_learning`) on `twoPointClass`. -/
theorem nonvacuity_measurableRealizableCompression :
    HasMeasurableRealizableCompressionWith twoPointClass
      (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) := by
  obtain ⟨_, hcomp, _⟩ := nonvacuity_robustCompression
  rcases (hasMeasurableRobustCompressionWith_iff _ _ _ _ _).mp hcomp with ⟨_, J, hJ_meas, hJ⟩
  refine (hasMeasurableRealizableCompressionWith_iff _ _ _ _).mpr ⟨J, hJ_meas, ?_⟩
  intro q hq ε hε0 hε1
  have hq_dist := hJ hq q (by rw [probTvDist_self]; norm_num) hε0 hε1
  simpa only [probTvDist_self, zero_add] using hq_dist

end Papers.arxiv_2406_17814

end
