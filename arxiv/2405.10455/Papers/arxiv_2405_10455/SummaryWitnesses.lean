module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Calvillo, Luc Devroye, Gábor
   Lugosi, "Subtractive random forests with two choices", arXiv:2405.10455,
   https://arxiv.org/abs/2405.10455. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10455.KChoice

import Mathlib.Analysis.PSeries
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Summary consistency tables and non-vacuity regime witnesses

Formalization of the Section 1.4 summary consistency table (`Surf2arXiv.tex:551-582`) and its
Section 5 `k`-choice generalization (`Surf2arXiv.tex:1088`), together with concrete
infinite-product probability-space witnesses demonstrating that all tail-regime, positivity,
aperiodicity, and joint `Uniform(0, 1)` preference hypotheses are jointly satisfiable.

## Main declarations

* `two_choice_summary_table`: Section 1.4 summary table across all 17 filled cells.
* `k_choice_summary_table`: Section 5 `c`-choice (`c ≥ 2`) summary table across all 17 filled cells.
* `light_regime_witness`, `moderate_regime_configThree_witness`, `heavy_regime_witness`,
  `k_moderate_regime_configThree_witness`, `k_heavy_regime_witness`: non-vacuity witnesses.
* `corollary_surf_counterexample_without_q1_pos`: counterexample showing `corollary_surf`
  fails when `q_1 = 0`, even for an aperiodic bounded delay law (`q_2 = q_3 = 1/2`).

## Source correspondence

* Section 1.4 (`Surf2arXiv.tex:551-582`): summary consistency table (`two_choice_summary_table`).
* Section 5 (`Surf2arXiv.tex:1088`): `k`-choice summary consistency classification.
* Sections 2, 3, 4.1 (`Surf2arXiv.tex:661-667, 693, 922`): `q_1 > 0` necessity in
  `corollary_surf`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_10455

/-! ### Section 1.4 and Section 5 summary consistency tables (`Surf2arXiv.tex:551-582, 1088`) -/

/-- Complete Section 1.4 summary consistency classification (`Surf2arXiv.tex:561-581`) for the
two-choice subtractive random forest across all 17 filled cells of the light, moderate, and
heavy-tail regimes. (The heavy-tail tightness cell for `(R_n)` is left open in the paper.) -/
theorem two_choice_summary_table {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : ℕ → Ω → ℕ}
    (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k))
    (hindep : iIndepFun (fun p : Bool × ℕ => if p.1 then Z p.2 else W p.2) P)
    (hidZ : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hidW : ∀ k, IdentDistrib (W k) (Z 0) P P)
    (hpos : P.map (Z 0) {0} = 0) :
    let L : ℕ → Ω → ℤ := fun n ω => leftmostLeaf (fun k => Z k ω) (fun k => W k ω) n
    let R : ℕ → Ω → ℤ := fun n ω => rightmostLeaf (fun k => Z k ω) (fun k => W k ω) n
    let Λ : ℕ → Ω → ℕ := fun n ω => numLeaves (fun k => Z k ω) (fun k => W k ω) n
    (Integrable (fun ω => (Z 0 ω : ℝ)) P →
      ¬IsStronglyConsistentConfigTwo P L ∧ ¬IsStronglyConsistentConfigThree P Λ ∧
      IsStronglyConsistentConfigOne P R ∧
      ¬IsWeaklyConsistentConfigTwo P L ∧ ¬IsWeaklyConsistentConfigThree P Λ ∧
      IsWeaklyConsistentConfigOne P R) ∧
    ((¬Integrable (fun ω => (Z 0 ω : ℝ)) P ∧
      Integrable (fun ω => ((min (Z 0 ω) (W 0 ω) : ℕ) : ℝ)) P) →
      ((∀ i : ℕ, 1 ≤ i → 0 < qProb (P.map (Z 0)) i) →
        IsStronglyConsistentConfigTwo P L ∧ IsWeaklyConsistentConfigTwo P L) ∧
      (IsAperiodicDist (P.map (Z 0)) →
        IsStronglyConsistentConfigThree P Λ ∧ IsWeaklyConsistentConfigThree P Λ) ∧
      IsStronglyConsistentConfigOne P R ∧ IsWeaklyConsistentConfigOne P R) ∧
    (¬Integrable (fun ω => ((min (Z 0 ω) (W 0 ω) : ℕ) : ℝ)) P →
      ((∀ i : ℕ, 1 ≤ i → 0 < qProb (P.map (Z 0)) i) →
        IsStronglyConsistentConfigTwo P L ∧ IsWeaklyConsistentConfigTwo P L) ∧
      ¬IsStronglyConsistentConfigThree P Λ ∧ ¬IsStronglyConsistentConfigOne P R ∧
      (Summable (fun n : ℕ => (rProb (P.map (Z 0)) n) ^ 2) →
        IsWeaklyConsistentConfigThree P Λ)) := by
  intro L R Λ
  have hindZ : iIndepFun Z P :=
    hindep.precomp (g := fun k : ℕ => (true, k)) fun _ _ h => (Prod.mk.inj h).2
  refine ⟨?_, ?_, ?_⟩
  · intro hintZ
    have hlight := thm_M_bounded_as hZ hW hidZ hidW hintZ
    exact ⟨hlight.2.2.2.2.1, hlight.2.2.2.2.2.2, hlight.2.1, hlight.2.2.2.1,
      hlight.2.2.2.2.2.1, isStronglyConsistentConfigOne.weak
        (fun n => measurable_rightmostLeaf hZ hW n) hlight.2.1⟩
  · rintro ⟨hinfZ, hintMin⟩
    have hR1 := as_thm_Emin_lt_infty_part1 hZ hW hindep hidZ hidW hintMin
    refine ⟨fun hq => ⟨M_diverges_as W hZ hindZ hidZ hinfZ hq,
        M_diverges_weak hZ hW hindZ hidZ hinfZ hq⟩,
      fun haper => ⟨L_to_infinity_as hZ hW hindep hidZ hidW hpos haper hinfZ hintMin,
        weak_behavior_case_2 hZ hW hindep hidZ hidW hpos haper hinfZ hintMin⟩,
      hR1, isStronglyConsistentConfigOne.weak (fun n => measurable_rightmostLeaf hZ hW n) hR1⟩
  · intro hinfMin
    have hinfZ : ¬Integrable (fun ω => (Z 0 ω : ℝ)) P := fun hintZ =>
      hinfMin (hintZ.mono' (measurable_from_top.comp ((hZ 0).min (hW 0))).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact Nat.cast_le.2 (min_le_left _ _)))
    exact ⟨fun hq => ⟨M_diverges_as W hZ hindZ hidZ hinfZ hq,
        M_diverges_weak hZ hW hindZ hidZ hinfZ hq⟩,
      (as_thm_Emin_eq_infty hZ hW hindep hidZ hidW hinfMin).2,
      (as_thm_Emin_lt_infty_part2 hZ hW hindep hidZ hidW hinfMin).2,
      fun hsum => weak_thm_Emin_eq_infty hZ hW hindep hidZ hidW hpos hsum⟩

/-- Section 5 summary consistency classification (`Surf2arXiv.tex:1088`) for the `c`-choice
(`c ≥ 2`) model across all 17 filled cells of the light, moderate, and heavy-tail regimes. -/
theorem k_choice_summary_table {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℕ} [NeZero c] (hc : 2 ≤ c) {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k))
    (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P)
    (hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P)
    (hpos : P.map (Z 0 0) {0} = 0) :
    let L : ℕ → Ω → ℤ := fun n ω => kLeftmostLeaf (fun i r => Z i r ω) n
    let R : ℕ → Ω → ℤ := fun n ω => kRightmostLeaf (fun i r => Z i r ω) n
    let Λ : ℕ → Ω → ℕ := fun n ω => kNumLeaves (fun i r => Z i r ω) n
    let Zmin : Ω → ℕ := fun ω => Finset.univ.inf' Finset.univ_nonempty (fun i => Z i 0 ω)
    (Integrable (fun ω => (Z 0 0 ω : ℝ)) P →
      ¬IsStronglyConsistentConfigTwo P L ∧ ¬IsStronglyConsistentConfigThree P Λ ∧
      IsStronglyConsistentConfigOne P R ∧
      ¬IsWeaklyConsistentConfigTwo P L ∧ ¬IsWeaklyConsistentConfigThree P Λ ∧
      IsWeaklyConsistentConfigOne P R) ∧
    ((¬Integrable (fun ω => (Z 0 0 ω : ℝ)) P ∧
      Integrable (fun ω => (Zmin ω : ℝ)) P) →
      ((∀ i : ℕ, 1 ≤ i → 0 < qProb (P.map (Z 0 0)) i) →
        IsStronglyConsistentConfigTwo P L ∧ IsWeaklyConsistentConfigTwo P L) ∧
      (IsAperiodicDist (P.map (Z 0 0)) →
        IsStronglyConsistentConfigThree P Λ ∧ IsWeaklyConsistentConfigThree P Λ) ∧
      IsStronglyConsistentConfigOne P R ∧ IsWeaklyConsistentConfigOne P R) ∧
    (¬Integrable (fun ω => (Zmin ω : ℝ)) P →
      ((∀ i : ℕ, 1 ≤ i → 0 < qProb (P.map (Z 0 0)) i) →
        IsStronglyConsistentConfigTwo P L ∧ IsWeaklyConsistentConfigTwo P L) ∧
      ¬IsStronglyConsistentConfigThree P Λ ∧ ¬IsStronglyConsistentConfigOne P R ∧
      (Summable (fun n : ℕ => (rProb (P.map (Z 0 0)) n) ^ 2) →
        IsWeaklyConsistentConfigThree P Λ)) := by
  intro L R Λ Zmin
  refine ⟨?_, ?_, ?_⟩
  · intro hintZ
    have hlight := k_thm_M_bounded_as hZ hid hintZ
    exact ⟨hlight.2.2.2.2.1, hlight.2.2.2.2.2.2, hlight.2.1, hlight.2.2.2.1,
      hlight.2.2.2.2.2.1, isStronglyConsistentConfigOne.weak
        (fun n => measurable_kRightmostLeaf hZ n) hlight.2.1⟩
  · rintro ⟨hinfZ, hintMin⟩
    have hR1 := k_as_thm_Emin_lt_infty_part1 hZ hindep hid hintMin
    refine ⟨fun hq => ⟨k_M_diverges_as hZ hindep hid hinfZ hq,
        k_M_diverges_weak hZ hindep hid hinfZ hq⟩,
      fun haper => ⟨k_L_to_infinity_as hc hZ hindep hid hpos haper hinfZ hintMin,
        k_weak_behavior_case_2 hc hZ hindep hid hpos haper hinfZ hintMin⟩,
      hR1, isStronglyConsistentConfigOne.weak (fun n => measurable_kRightmostLeaf hZ n) hR1⟩
  · intro hinfMin
    have hinfZ : ¬Integrable (fun ω => (Z 0 0 ω : ℝ)) P := fun hintZ =>
      hinfMin (hintZ.mono'
        (measurable_from_top.comp ((measurable_of_countable (f := fun x : Fin c → ℕ =>
          Finset.univ.inf' Finset.univ_nonempty x)).comp
            (measurable_pi_iff.2 fun i => hZ i 0))).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact Nat.cast_le.2 (Finset.inf'_le (fun i => Z i 0 ω) (Finset.mem_univ 0))))
    exact ⟨fun hq => ⟨k_M_diverges_as hZ hindep hid hinfZ hq,
        k_M_diverges_weak hZ hindep hid hinfZ hq⟩,
      (k_as_thm_Emin_eq_infty hZ hindep hid hinfMin).2,
      (k_as_thm_Emin_lt_infty_part2 hZ hindep hid hinfMin).2,
      fun hsum => k_weak_thm_Emin_eq_infty hc hZ hindep hid hpos hsum⟩

/-! ### Non-vacuity probability-space witnesses -/

private noncomputable def pmfOfWeights (w : ℕ → ℝ≥0) (hw : Summable w) (hw1 : 0 < w 1) :
    PMF ℕ := by
  let S : ℝ≥0 := ∑' k : ℕ, w k
  have hS_pos : 0 < S := hw1.trans_le (hw.le_tsum 1 fun _ _ => zero_le)
  refine ⟨fun k => ((w k / S : ℝ≥0) : ℝ≥0∞), ?_⟩
  rw [← ENNReal.coe_one, ENNReal.hasSum_coe]
  have h1 : HasSum (fun k : ℕ => w k / S) (S / S) := (hw.hasSum).div_const S
  rwa [div_self hS_pos.ne'] at h1

private lemma pmfOfWeights_apply (w : ℕ → ℝ≥0) (hw : Summable w) (hw1 : 0 < w 1) (k : ℕ) :
    (pmfOfWeights w hw hw1) k = ((w k / (∑' j : ℕ, w j) : ℝ≥0) : ℝ≥0∞) := rfl

private lemma pmfOfWeights_apply_zero (w : ℕ → ℝ≥0) (hw : Summable w) (hw1 : 0 < w 1)
    (hw0 : w 0 = 0) : (pmfOfWeights w hw hw1).toMeasure {0} = 0 := by
  rw [(pmfOfWeights w hw hw1).toMeasure_apply_singleton 0 (measurableSet_singleton 0),
    pmfOfWeights_apply, hw0, zero_div, ENNReal.coe_zero]

private lemma pmfOfWeights_qProb (w : ℕ → ℝ≥0) (hw : Summable w) (hw1 : 0 < w 1) (k : ℕ) :
    qProb (pmfOfWeights w hw hw1).toMeasure k = (w k : ℝ) / ((∑' j : ℕ, w j : ℝ≥0) : ℝ) := by
  rw [qProb_def, measureReal_def,
    (pmfOfWeights w hw hw1).toMeasure_apply_singleton k (measurableSet_singleton k),
    pmfOfWeights_apply, ENNReal.coe_toReal, NNReal.coe_div]

private lemma isAperiodicDist_of_pos_one {μ : Measure ℕ} (h1 : 0 < μ {1}) :
    IsAperiodicDist μ := by
  rw [isAperiodicDist_def]
  exact Nat.eq_one_of_dvd_one (Nat.setGcd_dvd_of_mem (by simpa using h1))

private lemma pareto_weights_summable (α : ℝ) (hα : 0 < α) :
    Summable (fun k : ℕ => if k = 0 then (0 : ℝ≥0) else Real.toNNReal ((k : ℝ) ^ (-(1 + α)))) := by
  let w : ℕ → ℝ≥0 := fun k => if k = 0 then 0 else Real.toNNReal ((k : ℝ) ^ (-(1 + α)))
  refine NNReal.summable_coe.1 ?_
  refine (summable_nat_add_iff (f := fun k : ℕ => (w k : ℝ)) 1).1 ?_
  have hr : Summable (fun k : ℕ => (k : ℝ) ^ (-(1 + α))) := Real.summable_nat_rpow.2 (by linarith)
  have hshift : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(1 + α))) :=
    (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) ^ (-(1 + α))) 1).2 hr
  refine hshift.congr fun k => ?_
  have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
  have hp : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ (-(1 + α)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  simp only [w, hne, ↓reduceIte, Real.coe_toNNReal _ hp]

private noncomputable def paretoDelayLaw (α : ℝ) (hα : 0 < α) : Measure ℕ :=
  (pmfOfWeights
    (fun k : ℕ => if k = 0 then 0 else Real.toNNReal ((k : ℝ) ^ (-(1 + α))))
    (pareto_weights_summable α hα) (by simp)).toMeasure

private lemma paretoDelayLaw_props (α : ℝ) (hα : 0 < α) :
    IsProbabilityMeasure (paretoDelayLaw α hα) ∧
    paretoDelayLaw α hα {0} = 0 ∧
    (∀ i : ℕ, 1 ≤ i → 0 < qProb (paretoDelayLaw α hα) i) ∧
    IsAperiodicDist (paretoDelayLaw α hα) ∧
    HasParetoTails (paretoDelayLaw α hα) α := by
  let w : ℕ → ℝ≥0 := fun k => if k = 0 then 0 else Real.toNNReal ((k : ℝ) ^ (-(1 + α)))
  have hw := pareto_weights_summable α hα
  have hw1 : 0 < w 1 := by simp [w]
  have hlaw : paretoDelayLaw α hα = (pmfOfWeights w hw hw1).toMeasure := rfl
  have hprob : IsProbabilityMeasure (paretoDelayLaw α hα) := by rw [hlaw]; infer_instance
  have h0 : paretoDelayLaw α hα {0} = 0 := by
    rw [hlaw]; exact pmfOfWeights_apply_zero w hw hw1 rfl
  let S : ℝ := ((∑' j : ℕ, w j : ℝ≥0) : ℝ)
  have hS_pos : 0 < S :=
    NNReal.coe_pos.2 (hw1.trans_le (hw.le_tsum 1 fun _ _ => zero_le))
  have hq_eq : ∀ i : ℕ, 1 ≤ i → qProb (paretoDelayLaw α hα) i = (i : ℝ) ^ (-(1 + α)) / S :=
    fun i hi => by
      rw [hlaw, pmfOfWeights_qProb w hw hw1 i]
      simp [w, Nat.ne_of_gt hi, S, Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg i) _)]
  have hq_pos : ∀ i : ℕ, 1 ≤ i → 0 < qProb (paretoDelayLaw α hα) i := fun i hi => by
    rw [hq_eq i hi]
    exact div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 hi) _) hS_pos
  have h1_pos : 0 < paretoDelayLaw α hα {1} := by
    have hq1 := hq_pos 1 le_rfl
    rw [qProb_def, measureReal_def] at hq1
    exact pos_iff_ne_zero.2 fun hz => by simp [hz] at hq1
  refine ⟨hprob, h0, hq_pos, isAperiodicDist_of_pos_one h1_pos, ?_⟩
  rw [hasParetoTails_def]
  refine ⟨hα, S⁻¹, S⁻¹, 1, inv_pos.2 hS_pos, inv_pos.2 hS_pos, fun n _ hn1 => ?_⟩
  rw [hq_eq n hn1, div_eq_inv_mul, mul_comm S⁻¹ _]
  exact ⟨le_rfl, le_rfl⟩

private lemma iIndepFun_eval_infinitePi_local {ι : Type*} {μ : Measure ℕ}
    [IsProbabilityMeasure μ] :
    iIndepFun (fun (i : ι) (x : ι → ℕ) => x i) (Measure.infinitePi fun _ : ι => μ) := by
  have hi := iIndepFun_infinitePi (P := fun _ : ι => μ) (X := fun _ (n : ℕ) => n)
    (fun _ => measurable_id)
  simpa only using hi

private lemma boolInfinitePi_props (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    let P : Measure (Bool × ℕ → ℕ) := Measure.infinitePi fun _ => μ
    let Z : ℕ → (Bool × ℕ → ℕ) → ℕ := fun k ω => ω (true, k)
    let W : ℕ → (Bool × ℕ → ℕ) → ℕ := fun k ω => ω (false, k)
    (∀ k, Measurable (Z k)) ∧ (∀ k, Measurable (W k)) ∧
    iIndepFun (fun p : Bool × ℕ => if p.1 then Z p.2 else W p.2) P ∧
    (∀ k, IdentDistrib (Z k) (Z 0) P P) ∧ (∀ k, IdentDistrib (W k) (Z 0) P P) ∧
    (∀ k, P.map (Z k) = μ) ∧ (∀ k, P.map (W k) = μ) := by
  intro P Z W
  have hZ : ∀ k, Measurable (Z k) := fun k => measurable_pi_apply (true, k)
  have hW : ∀ k, Measurable (W k) := fun k => measurable_pi_apply (false, k)
  have hind : iIndepFun (fun p : Bool × ℕ => if p.1 then Z p.2 else W p.2) P := by
    convert iIndepFun_eval_infinitePi_local (ι := Bool × ℕ) (μ := μ) using 2 with ⟨b, k⟩ ω
    cases b <;> rfl
  have hmapZ : ∀ k, P.map (Z k) = μ := fun k =>
    Measure.infinitePi_map_eval (μ := fun _ => μ) (true, k)
  have hmapW : ∀ k, P.map (W k) = μ := fun k =>
    Measure.infinitePi_map_eval (μ := fun _ => μ) (false, k)
  refine ⟨hZ, hW, hind,
    fun k => ⟨(hZ k).aemeasurable, (hZ 0).aemeasurable, by rw [hmapZ k, hmapZ 0]⟩,
    fun k => ⟨(hW k).aemeasurable, (hZ 0).aemeasurable, by rw [hmapW k, hmapZ 0]⟩,
    hmapZ, hmapW⟩

/-- Concrete non-vacuity witness for the light-tail regime (`thm_M_bounded_as`, `th1_surf`,
`corollary_surf`): geometric delays `q_k ∝ (1/2)^k` on `Measure.infinitePi` satisfy `E Z < ∞`,
`μ {0} = 0`, `q_i > 0` for all `i ≥ 1`, and aperiodicity. -/
theorem light_regime_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z W : ℕ → Ω → ℕ),
      (∀ k, Measurable (Z k)) ∧ (∀ k, Measurable (W k)) ∧
      iIndepFun (fun p : Bool × ℕ => if p.1 then Z p.2 else W p.2) P ∧
      (∀ k, IdentDistrib (Z k) (Z 0) P P) ∧ (∀ k, IdentDistrib (W k) (Z 0) P P) ∧
      P.map (Z 0) {0} = 0 ∧ IsAperiodicDist (P.map (Z 0)) ∧
      (∀ i : ℕ, 1 ≤ i → 0 < qProb (P.map (Z 0)) i) ∧
      Integrable (fun ω => (Z 0 ω : ℝ)) P := by
  let w : ℕ → ℝ≥0 := fun k => if k = 0 then 0 else (1 / 2 : ℝ≥0) ^ k
  have hw : Summable w := NNReal.summable_coe.1 <|
    (summable_nat_add_iff (f := fun k : ℕ => (w k : ℝ)) 1).1 <| by
      have hs := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective Nat.succ_injective
      refine hs.congr fun k => ?_
      simp [w, Nat.succ_eq_add_one]
  have hw1 : 0 < w 1 := by simp [w]
  let μ : Measure ℕ := (pmfOfWeights w hw hw1).toMeasure
  have hμ : IsProbabilityMeasure μ := inferInstance
  let Ω := Bool × ℕ → ℕ
  let P : Measure Ω := Measure.infinitePi fun _ : Bool × ℕ => μ
  have hP : IsProbabilityMeasure P := inferInstance
  let Z : ℕ → Ω → ℕ := fun k ω => ω (true, k)
  let W : ℕ → Ω → ℕ := fun k ω => ω (false, k)
  obtain ⟨hZ, hW, hind, hidZ, hidW, hmapZ, _⟩ := boolInfinitePi_props μ
  have hmap0 : P.map (Z 0) = μ := hmapZ 0
  have h0 : μ {0} = 0 := pmfOfWeights_apply_zero w hw hw1 rfl
  let S : ℝ := ((∑' j : ℕ, w j : ℝ≥0) : ℝ)
  have hS_pos : 0 < S :=
    NNReal.coe_pos.2 (hw1.trans_le (hw.le_tsum 1 fun _ _ => zero_le))
  have hq_pos : ∀ i : ℕ, 1 ≤ i → 0 < qProb μ i := fun i hi => by
    rw [pmfOfWeights_qProb w hw hw1 i]
    have hwi : (0 : ℝ) < (w i : ℝ) := by simp [w, Nat.ne_of_gt hi]
    exact div_pos hwi hS_pos
  have h1_pos : 0 < μ {1} := by
    have hq1 := hq_pos 1 le_rfl
    rw [qProb_def, measureReal_def] at hq1
    exact pos_iff_ne_zero.2 fun hz => by simp [hz] at hq1
  have hint : Integrable (fun ω => (Z 0 ω : ℝ)) P := by
    rw [integrable_natCast_iff_summable_tail (hZ 0)]
    have htail_eq : ∀ k : ℕ, P.real {ω | k + 1 ≤ Z 0 ω} =
        ∑' m : ℕ, qProb μ (k + 1 + m) := fun k => by
      have hm1 : P.real {ω | k + 1 ≤ Z 0 ω} = μ.real (Set.Ici (k + 1)) := by
        rw [measureReal_def, measureReal_def, ← hmap0,
          Measure.map_apply (hZ 0) measurableSet_Ici]; rfl
      rw [hm1]
      have hunion : Set.Ici (k + 1) = ⋃ m : ℕ, ({k + 1 + m} : Set ℕ) := by
        ext j; simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_singleton_iff]
        exact ⟨fun hj => ⟨j - (k + 1), by omega⟩, fun ⟨m, hm⟩ => by omega⟩
      have hdisj : Pairwise fun m₁ m₂ : ℕ => Disjoint ({k + 1 + m₁} : Set ℕ) {k + 1 + m₂} :=
        fun _ _ h => by simpa [Set.disjoint_singleton] using (by omega : k + 1 + _ ≠ k + 1 + _)
      have hmeas : μ (Set.Ici (k + 1)) = ∑' m : ℕ, μ {k + 1 + m} := by
        rw [hunion, measure_iUnion hdisj (fun _ => measurableSet_singleton _)]
      rw [measureReal_def, hmeas, ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
      simp_rw [qProb_def, measureReal_def]
    have hbound : ∀ k : ℕ, P.real {ω | k + 1 ≤ Z 0 ω} ≤ (2 / S) * (1 / 2 : ℝ) ^ (k + 1) := by
      intro k
      rw [htail_eq k]
      have hq_shift : ∀ m : ℕ, qProb μ (k + 1 + m) = ((1 / 2 : ℝ) ^ (k + 1 + m)) / S := fun m => by
        rw [pmfOfWeights_qProb w hw hw1 (k + 1 + m)]
        simp [w, S]
      simp_rw [hq_shift, pow_add _ (k + 1), mul_div_assoc]
      have hsum_tail : (∑' m : ℕ, (1 / 2 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) ^ m / S)) =
          (1 / 2 : ℝ) ^ (k + 1) * (∑' m : ℕ, ((1 / 2 : ℝ) ^ m / S)) := tsum_mul_left
      rw [hsum_tail, tsum_div_const, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      have heq : (1 / 2 : ℝ) ^ (k + 1) * ((1 - 1 / 2)⁻¹ / S) = (2 / S) * (1 / 2 : ℝ) ^ (k + 1) := by
        ring
      exact heq.le
    exact Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) hbound
      (((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        Nat.succ_injective).mul_left (2 / S))
  refine ⟨Ω, inferInstance, P, hP, Z, W, hZ, hW, hind, hidZ, hidW, ?_, ?_, ?_, hint⟩
  · rw [hmap0]; exact h0
  · rw [hmap0]; exact isAperiodicDist_of_pos_one h1_pos
  · intro i hi; rw [hmap0]; exact hq_pos i hi

/-- Concrete non-vacuity witness for the moderate-tail regime and configuration (iii) preference
model (`M_diverges_as`, `as_thm_Emin_lt_infty_part1`, `weak_behavior_case_2`, `L_to_infinity_as`,
`ae_tendsto_prefVal_moderate_configThree`): Pareto delays (`α = 3/4`) and independent
`Uniform(0, 1)` preferences on `P.prod P_U`. -/
theorem moderate_regime_configThree_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z W : ℕ → Ω → ℕ) (U : ℤ → Ω → ℝ),
      (∀ k, Measurable (Z k)) ∧ (∀ k, Measurable (W k)) ∧
      iIndepFun (fun p : Bool × ℕ => if p.1 then Z p.2 else W p.2) P ∧
      (∀ k, IdentDistrib (Z k) (Z 0) P P) ∧ (∀ k, IdentDistrib (W k) (Z 0) P P) ∧
      P.map (Z 0) {0} = 0 ∧ IsAperiodicDist (P.map (Z 0)) ∧
      (∀ i : ℕ, 1 ≤ i → 0 < qProb (P.map (Z 0)) i) ∧
      ¬Integrable (fun ω => (Z 0 ω : ℝ)) P ∧
      Integrable (fun ω => ((min (Z 0 ω) (W 0 ω) : ℕ) : ℝ)) P ∧
      (∀ i ≤ 0, Measurable (U i)) ∧
      (∀ i ≤ 0, P.map (U i) = volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      iIndepFun (fun i : {i : ℤ // i ≤ 0} => U i.1) P ∧
      IndepFun (fun ω => (fun k => Z k ω, fun k => W k ω))
        (fun ω (i : {i : ℤ // i ≤ 0}) => U i.1 ω) P := by
  obtain ⟨hμ_prob, h0, hq_pos, haper, hpar⟩ := paretoDelayLaw_props (3 / 4) (by norm_num)
  let μ : Measure ℕ := paretoDelayLaw (3 / 4) (by norm_num)
  let P_ZW : Measure (Bool × ℕ → ℕ) := Measure.infinitePi fun _ => μ
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hν : IsProbabilityMeasure ν := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
    norm_num⟩
  let P_U : Measure ({i : ℤ // i ≤ 0} → ℝ) := Measure.infinitePi fun _ => ν
  let Ω := (Bool × ℕ → ℕ) × ({i : ℤ // i ≤ 0} → ℝ)
  let P : Measure Ω := P_ZW.prod P_U
  let Z : ℕ → Ω → ℕ := fun k ω => ω.1 (true, k)
  let W : ℕ → Ω → ℕ := fun k ω => ω.1 (false, k)
  let U : ℤ → Ω → ℝ := fun i ω => if hi : i ≤ 0 then ω.2 ⟨i, hi⟩ else 0
  have hZ : ∀ k, Measurable (Z k) := fun k => (measurable_pi_apply (true, k)).comp measurable_fst
  have hW : ∀ k, Measurable (W k) := fun k => (measurable_pi_apply (false, k)).comp measurable_fst
  have hU : ∀ i ≤ 0, Measurable (U i) := fun i hi => by
    have heq : U i = fun ω : Ω => ω.2 ⟨i, hi⟩ := by ext ω; simp [U, hi]
    rw [heq]
    exact (measurable_pi_apply (X := fun _ : {j : ℤ // j ≤ 0} => ℝ) ⟨i, hi⟩).comp measurable_snd
  have hf_ZW : MeasurePreserving Prod.fst P P_ZW := MeasureTheory.measurePreserving_fst
  have hf_U : MeasurePreserving Prod.snd P P_U := MeasureTheory.measurePreserving_snd
  have hmap_ZW : P.map (fun ω (p : Bool × ℕ) => if p.1 then Z p.2 ω else W p.2 ω) = P_ZW := by
    have heq : (fun ω (p : Bool × ℕ) => if p.1 then Z p.2 ω else W p.2 ω) = Prod.fst := by
      ext ω ⟨b, k⟩; cases b <;> rfl
    rw [heq, hf_ZW.map_eq]
  have hmap_coord : ∀ p : Bool × ℕ, P.map (fun ω => if p.1 then Z p.2 ω else W p.2 ω) = μ :=
    fun ⟨b, k⟩ => by
      have heq : (fun ω : Ω => if b then Z k ω else W k ω) =
          (fun x : Bool × ℕ → ℕ => x (b, k)) ∘ Prod.fst := by
        ext ω; cases b <;> rfl
      rw [heq, ← Measure.map_map (measurable_pi_apply (b, k)) measurable_fst, hf_ZW.map_eq,
        Measure.infinitePi_map_eval]
  have hindZW : iIndepFun (fun p : Bool × ℕ => if p.1 then Z p.2 else W p.2) P := by
    rw [show (fun p : Bool × ℕ => if p.1 then Z p.2 else W p.2) =
        fun p ω => if p.1 then Z p.2 ω else W p.2 ω from by ext ⟨b, k⟩ ω; cases b <;> rfl]
    have hm : ∀ p : Bool × ℕ, Measurable (fun ω => if p.1 then Z p.2 ω else W p.2 ω) :=
      fun ⟨b, k⟩ => by cases b <;> [exact hW k; exact hZ k]
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm, hmap_ZW]
    dsimp only [P_ZW]
    congr 1; funext p; exact (hmap_coord p).symm
  have hmapZ : ∀ r, P.map (Z r) = μ := fun r => by simpa using hmap_coord (true, r)
  have hmapW : ∀ r, P.map (W r) = μ := fun r => by simpa using hmap_coord (false, r)
  have hidZ : ∀ k, IdentDistrib (Z k) (Z 0) P P := fun k =>
    ⟨(hZ k).aemeasurable, (hZ 0).aemeasurable, by
      change P.map (fun ω => ω.1 (true, k)) = P.map (fun ω => ω.1 (true, 0))
      rw [hmapZ k, hmapZ 0]⟩
  have hidW : ∀ k, IdentDistrib (W k) (Z 0) P P := fun k =>
    ⟨(hW k).aemeasurable, (hZ 0).aemeasurable, by
      change P.map (fun ω => ω.1 (false, k)) = P.map (fun ω => ω.1 (true, 0))
      rw [hmapW k, hmapZ 0]⟩
  have hmapZ0 : P.map (Z 0) = μ := hmapZ 0
  have hind0 : IndepFun (Z 0) (W 0) P := by
    simpa using hindZW.indepFun (i := (true, 0)) (j := (false, 0)) (by simp)
  have hparZ : HasParetoTails (P.map (Z 0)) (3 / 4) := by rw [hmapZ0]; exact hpar
  have hreg := pareto_regimes (hZ 0) (hW 0) hind0 (hidW 0) hparZ
  have hU_law : ∀ i ≤ 0, P.map (U i) = ν := fun i hi => by
    have heq : U i = (fun y : {j : ℤ // j ≤ 0} → ℝ => y ⟨i, hi⟩) ∘ Prod.snd := by
      ext ω; simp [U, hi]
    rw [heq, ← Measure.map_map
        (measurable_pi_apply (X := fun _ : {j : ℤ // j ≤ 0} => ℝ) ⟨i, hi⟩) measurable_snd,
      hf_U.map_eq, Measure.infinitePi_map_eval]
  have hU_indep : iIndepFun (fun i : {i : ℤ // i ≤ 0} => U i.1) P := by
    let G : {i : ℤ // i ≤ 0} → Ω → ℝ := fun i => U i.1
    have hm : ∀ i, Measurable (G i) := fun i => hU i.1 i.2
    change iIndepFun G P
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
    have heq : (fun ω (i : {i : ℤ // i ≤ 0}) => G i ω) = Prod.snd := by
      ext ω i; simp [G, U, i.2]
    rw [heq, hf_U.map_eq]
    dsimp only [P_U]
    congr 1; funext i; exact (hU_law i.1 i.2).symm
  have hZWU_indep : IndepFun (fun ω => (fun k => Z k ω, fun k => W k ω))
      (fun ω (i : {i : ℤ // i ≤ 0}) => U i.1 ω) P := by
    have hfst_snd : IndepFun (Prod.fst : Ω → Bool × ℕ → ℕ) Prod.snd P :=
      (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable).2 <| by
          rw [show (fun ω : Ω => (ω.1, ω.2)) = id from rfl, Measure.map_id,
            hf_ZW.map_eq, hf_U.map_eq]
    have h1 : Measurable (fun x : Bool × ℕ → ℕ => (fun k => x (true, k), fun k => x (false, k))) :=
      (measurable_pi_iff.2 fun k => measurable_pi_apply (true, k)).prodMk
        (measurable_pi_iff.2 fun k => measurable_pi_apply (false, k))
    have h2 : Measurable (id : ({i : ℤ // i ≤ 0} → ℝ) → ({i : ℤ // i ≤ 0} → ℝ)) := measurable_id
    have heq : (fun ω (i : {i : ℤ // i ≤ 0}) => U i.1 ω) = fun ω => id ω.2 := by
      ext ω i; simp [U, i.2]
    rw [heq]
    exact hfst_snd.comp h1 h2
  refine ⟨Ω, inferInstance, P, inferInstance, Z, W, U, hZ, hW, hindZW, hidZ, hidW, ?_, ?_, ?_,
    (hreg.2.1 (by norm_num)).1, (hreg.2.1 (by norm_num)).2, hU, hU_law, hU_indep, hZWU_indep⟩
  · rw [hmapZ0]; exact h0
  · rw [hmapZ0]; exact haper
  · intro i hi; rw [hmapZ0]; exact hq_pos i hi

/-- Concrete non-vacuity witness for the heavy-tail regime (`M_diverges_as`,
`as_thm_Emin_eq_infty`, `as_thm_Emin_lt_infty_part2`, `weak_thm_Emin_eq_infty`): Pareto delays with
`α = 1/3` satisfy `E min(Z, W) = ∞`, `μ {0} = 0`, `q_i > 0` for all `i ≥ 1`, aperiodicity, and
`∑_{n ≥ 0} r_n^2 < ∞`. -/
theorem heavy_regime_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z W : ℕ → Ω → ℕ),
      (∀ k, Measurable (Z k)) ∧ (∀ k, Measurable (W k)) ∧
      iIndepFun (fun p : Bool × ℕ => if p.1 then Z p.2 else W p.2) P ∧
      (∀ k, IdentDistrib (Z k) (Z 0) P P) ∧ (∀ k, IdentDistrib (W k) (Z 0) P P) ∧
      P.map (Z 0) {0} = 0 ∧ IsAperiodicDist (P.map (Z 0)) ∧
      (∀ i : ℕ, 1 ≤ i → 0 < qProb (P.map (Z 0)) i) ∧
      ¬Integrable (fun ω => ((min (Z 0 ω) (W 0 ω) : ℕ) : ℝ)) P ∧
      Summable (fun n : ℕ => (rProb (P.map (Z 0)) n) ^ 2) := by
  obtain ⟨_, h0, hq_pos, haper, hpar⟩ := paretoDelayLaw_props (1 / 3) (by norm_num)
  let μ : Measure ℕ := paretoDelayLaw (1 / 3) (by norm_num)
  let Ω := Bool × ℕ → ℕ
  let P : Measure Ω := Measure.infinitePi fun _ : Bool × ℕ => μ
  let Z : ℕ → Ω → ℕ := fun k ω => ω (true, k)
  let W : ℕ → Ω → ℕ := fun k ω => ω (false, k)
  obtain ⟨hZ, hW, hind, hidZ, hidW, hmapZ, _⟩ := boolInfinitePi_props μ
  have hmap0 : P.map (Z 0) = μ := hmapZ 0
  have hind0 : IndepFun (Z 0) (W 0) P := by
    simpa using hind.indepFun (i := (true, 0)) (j := (false, 0)) (by simp)
  have hpar0 : HasParetoTails (P.map (Z 0)) (1 / 3) := by rw [hmap0]; exact hpar
  have hreg := pareto_regimes (hZ 0) (hW 0) hind0 (hidW 0) hpar0
  refine ⟨Ω, inferInstance, P, inferInstance, Z, W, hZ, hW, hind, hidZ, hidW, ?_, ?_, ?_,
    hreg.2.2.1 (by norm_num), hreg.2.2.2 (by norm_num)⟩
  · rw [hmap0]; exact h0
  · rw [hmap0]; exact haper
  · intro i hi; rw [hmap0]; exact hq_pos i hi

/-- Concrete non-vacuity witness for the `c`-choice (`c ≥ 2`) moderate-tail regime and
configuration (iii) (`k_M_diverges_as`, `k_L_to_infinity_as`, `k_as_thm_Emin_lt_infty_part1`,
`ae_tendsto_kPrefVal_moderate_configThree`): Pareto delays (`α = 3/4`) and independent
`Uniform(0, 1)` preferences satisfy all hypotheses jointly for every `c ≥ 2`. -/
theorem k_moderate_regime_configThree_witness {c : ℕ} [NeZero c] (hc : 2 ≤ c) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : Fin c → ℕ → Ω → ℕ) (U : ℤ → Ω → ℝ),
      (∀ i k, Measurable (Z i k)) ∧
      iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P ∧
      (∀ i k, IdentDistrib (Z i k) (Z 0 0) P P) ∧
      P.map (Z 0 0) {0} = 0 ∧ IsAperiodicDist (P.map (Z 0 0)) ∧
      (∀ i : ℕ, 1 ≤ i → 0 < qProb (P.map (Z 0 0)) i) ∧
      ¬Integrable (fun ω => (Z 0 0 ω : ℝ)) P ∧
      Integrable (fun ω =>
        ((Finset.univ.inf' Finset.univ_nonempty (fun i => Z i 0 ω) : ℕ) : ℝ)) P ∧
      (∀ i ≤ 0, Measurable (U i)) ∧
      (∀ i ≤ 0, P.map (U i) = volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      iIndepFun (fun i : {i : ℤ // i ≤ 0} => U i.1) P ∧
      IndepFun (fun ω i k => Z i k ω) (fun ω (i : {i : ℤ // i ≤ 0}) => U i.1 ω) P := by
  obtain ⟨_, h0, hq_pos, haper, hpar⟩ := paretoDelayLaw_props (3 / 4) (by norm_num)
  let μ : Measure ℕ := paretoDelayLaw (3 / 4) (by norm_num)
  let P_Z : Measure (Fin c × ℕ → ℕ) := Measure.infinitePi fun _ => μ
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hν : IsProbabilityMeasure ν := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
    norm_num⟩
  let P_U : Measure ({i : ℤ // i ≤ 0} → ℝ) := Measure.infinitePi fun _ => ν
  let Ω := (Fin c × ℕ → ℕ) × ({i : ℤ // i ≤ 0} → ℝ)
  let P : Measure Ω := P_Z.prod P_U
  let Z : Fin c → ℕ → Ω → ℕ := fun i k ω => ω.1 (i, k)
  let U : ℤ → Ω → ℝ := fun i ω => if hi : i ≤ 0 then ω.2 ⟨i, hi⟩ else 0
  have hZ : ∀ i k, Measurable (Z i k) := fun i k =>
    (measurable_pi_apply (i, k)).comp measurable_fst
  have hU : ∀ i ≤ 0, Measurable (U i) := fun i hi => by
    have heq : U i = fun ω : Ω => ω.2 ⟨i, hi⟩ := by ext ω; simp [U, hi]
    rw [heq]
    exact (measurable_pi_apply (X := fun _ : {j : ℤ // j ≤ 0} => ℝ) ⟨i, hi⟩).comp measurable_snd
  have hf_Z : MeasurePreserving Prod.fst P P_Z := MeasureTheory.measurePreserving_fst
  have hf_U : MeasurePreserving Prod.snd P P_U := MeasureTheory.measurePreserving_snd
  have hmap_coord : ∀ p : Fin c × ℕ, P.map (fun ω => Z p.1 p.2 ω) = μ := fun p => by
    change P.map ((fun x : Fin c × ℕ → ℕ => x p) ∘ Prod.fst) = μ
    rw [← Measure.map_map (measurable_pi_apply p) measurable_fst, hf_Z.map_eq,
      Measure.infinitePi_map_eval]
  have hindZ : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun p : Fin c × ℕ => Z p.1 p.2)
      fun p => hZ p.1 p.2]
    change P.map Prod.fst = _
    rw [hf_Z.map_eq]
    dsimp only [P_Z]
    congr 1; funext p; exact (hmap_coord p).symm
  have hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P := fun i k =>
    ⟨(hZ i k).aemeasurable, (hZ 0 0).aemeasurable, by
      change P.map (fun ω => ω.1 (i, k)) = P.map (fun ω => ω.1 (0, 0))
      rw [hmap_coord (i, k), hmap_coord (0, 0)]⟩
  have hmapZ0 : P.map (Z 0 0) = μ := hmap_coord (0, 0)
  let i₀ : Fin c := ⟨0, by omega⟩
  let i₁ : Fin c := ⟨1, by omega⟩
  have hind01 : IndepFun (Z i₀ 0) (Z i₁ 0) P :=
    hindZ.indepFun (i := (i₀, 0)) (j := (i₁, 0)) (by simp [i₀, i₁, Fin.ext_iff])
  have hid01 : IdentDistrib (Z i₁ 0) (Z i₀ 0) P P := (hid i₁ 0).trans (hid i₀ 0).symm
  have hpar_i0 : HasParetoTails (P.map (Z i₀ 0)) (3 / 4) := by
    rw [(hid i₀ 0).map_eq, hmapZ0]; exact hpar
  have hreg := pareto_regimes (hZ i₀ 0) (hZ i₁ 0) hind01 hid01 hpar_i0
  have hinfZ : ¬Integrable (fun ω => (Z 0 0 ω : ℝ)) P := by
    have h0eq : Z i₀ 0 = Z 0 0 := rfl
    exact h0eq ▸ (hreg.2.1 (by norm_num)).1
  have hZmin_meas : Measurable fun ω => Finset.univ.inf' Finset.univ_nonempty (fun i => Z i 0 ω) :=
    (measurable_of_countable (f := fun x : Fin c → ℕ =>
      Finset.univ.inf' Finset.univ_nonempty x)).comp (measurable_pi_iff.2 fun i => hZ i 0)
  have hint_min : Integrable (fun ω =>
      ((Finset.univ.inf' Finset.univ_nonempty (fun i => Z i 0 ω) : ℕ) : ℝ)) P := by
    refine (hreg.2.1 (by norm_num)).2.mono'
      (measurable_from_top.comp hZmin_meas).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.2 (le_min (Finset.inf'_le (fun i => Z i 0 ω) (Finset.mem_univ i₀))
      (Finset.inf'_le (fun i => Z i 0 ω) (Finset.mem_univ i₁)))
  have hU_law : ∀ i ≤ 0, P.map (U i) = ν := fun i hi => by
    have heq : U i = (fun y : {j : ℤ // j ≤ 0} → ℝ => y ⟨i, hi⟩) ∘ Prod.snd := by
      ext ω; simp [U, hi]
    rw [heq, ← Measure.map_map
        (measurable_pi_apply (X := fun _ : {j : ℤ // j ≤ 0} => ℝ) ⟨i, hi⟩) measurable_snd,
      hf_U.map_eq, Measure.infinitePi_map_eval]
  have hU_indep : iIndepFun (fun i : {i : ℤ // i ≤ 0} => U i.1) P := by
    let G : {i : ℤ // i ≤ 0} → Ω → ℝ := fun i => U i.1
    have hm : ∀ i, Measurable (G i) := fun i => hU i.1 i.2
    change iIndepFun G P
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
    have heq : (fun ω (i : {i : ℤ // i ≤ 0}) => G i ω) = Prod.snd := by
      ext ω i; simp [G, U, i.2]
    rw [heq, hf_U.map_eq]
    dsimp only [P_U]
    congr 1; funext i; exact (hU_law i.1 i.2).symm
  have hZU_indep : IndepFun (fun ω i k => Z i k ω)
      (fun ω (i : {i : ℤ // i ≤ 0}) => U i.1 ω) P := by
    have hfst_snd : IndepFun (Prod.fst : Ω → Fin c × ℕ → ℕ) Prod.snd P :=
      (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable).2 <| by
          rw [show (fun ω : Ω => (ω.1, ω.2)) = id from rfl, Measure.map_id,
            hf_Z.map_eq, hf_U.map_eq]
    have h1 : Measurable (fun x : Fin c × ℕ → ℕ => fun i k => x (i, k)) :=
      measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => measurable_pi_apply (i, k)
    have h2 : Measurable (id : ({i : ℤ // i ≤ 0} → ℝ) → ({i : ℤ // i ≤ 0} → ℝ)) := measurable_id
    have heq : (fun ω (i : {i : ℤ // i ≤ 0}) => U i.1 ω) = fun ω => id ω.2 := by
      ext ω i; simp [U, i.2]
    rw [heq]
    exact hfst_snd.comp h1 h2
  refine ⟨Ω, inferInstance, P, inferInstance, Z, U, hZ, hindZ, hid, ?_, ?_, ?_, hinfZ, hint_min,
    hU, hU_law, hU_indep, hZU_indep⟩
  · rw [hmapZ0]; exact h0
  · rw [hmapZ0]; exact haper
  · intro i hi; rw [hmapZ0]; exact hq_pos i hi

/-- Concrete non-vacuity witness for the `c`-choice (`c ≥ 2`) heavy-tail regime
(`k_as_thm_Emin_eq_infty`, `k_as_thm_Emin_lt_infty_part2`, `k_weak_thm_Emin_eq_infty`):
Pareto delays with `α = 1 / (2 * c)` satisfy `E min_{1 ≤ i ≤ c} Z^(i) = ∞`, `μ {0} = 0`,
`q_i > 0` for all `i ≥ 1`, aperiodicity, and `∑_{n ≥ 0} r_n^2 < ∞`. -/
theorem k_heavy_regime_witness {c : ℕ} [NeZero c] (hc : 2 ≤ c) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : Fin c → ℕ → Ω → ℕ),
      (∀ i k, Measurable (Z i k)) ∧
      iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P ∧
      (∀ i k, IdentDistrib (Z i k) (Z 0 0) P P) ∧
      P.map (Z 0 0) {0} = 0 ∧ IsAperiodicDist (P.map (Z 0 0)) ∧
      (∀ i : ℕ, 1 ≤ i → 0 < qProb (P.map (Z 0 0)) i) ∧
      ¬Integrable (fun ω =>
        ((Finset.univ.inf' Finset.univ_nonempty (fun i => Z i 0 ω) : ℕ) : ℝ)) P ∧
      Summable (fun n : ℕ => (rProb (P.map (Z 0 0)) n) ^ 2) := by
  let α : ℝ := 1 / (2 * (c : ℝ))
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hα : 0 < α := by positivity
  obtain ⟨hμ_prob, h0, hq_pos, haper, hpar⟩ := paretoDelayLaw_props α hα
  let μ : Measure ℕ := paretoDelayLaw α hα
  let Ω := Fin c × ℕ → ℕ
  let P : Measure Ω := Measure.infinitePi fun _ : Fin c × ℕ => μ
  let Z : Fin c → ℕ → Ω → ℕ := fun i k ω => ω (i, k)
  have hZ : ∀ i k, Measurable (Z i k) := fun i k => measurable_pi_apply (i, k)
  have hind : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P :=
    iIndepFun_eval_infinitePi_local (ι := Fin c × ℕ) (μ := μ)
  have hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P := fun i k =>
    ⟨(hZ i k).aemeasurable, (hZ 0 0).aemeasurable, by
      change P.map (fun ω => ω (i, k)) = P.map (fun ω => ω (0, 0))
      rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
  have hmap0 : P.map (Z 0 0) = μ := Measure.infinitePi_map_eval (μ := fun _ => μ) (0, 0)
  let i₀ : Fin c := ⟨0, by omega⟩
  let i₁ : Fin c := ⟨1, by omega⟩
  have hind01 : IndepFun (Z i₀ 0) (Z i₁ 0) P :=
    hind.indepFun (i := (i₀, 0)) (j := (i₁, 0)) (by simp [i₀, i₁, Fin.ext_iff])
  have hid01 : IdentDistrib (Z i₁ 0) (Z i₀ 0) P P := (hid i₁ 0).trans (hid i₀ 0).symm
  have hpar_i0 : HasParetoTails (P.map (Z i₀ 0)) α := by
    rw [(hid i₀ 0).map_eq, hmap0]; exact hpar
  have hreg := pareto_regimes (hZ i₀ 0) (hZ i₁ 0) hind01 hid01 hpar_i0
  have hα_lt : α < 1 / 2 := by
    dsimp [α]
    have hc_gt : (1 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 1 < c)
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hr_sq : Summable (fun n : ℕ => (rProb (P.map (Z 0 0)) n) ^ 2) := by
    have h0eq : Z i₀ 0 = Z 0 0 := rfl
    simpa [h0eq] using hreg.2.2.2 ⟨hα, hα_lt⟩
  have hinf_min : ¬Integrable (fun ω =>
      ((Finset.univ.inf' Finset.univ_nonempty (fun i => Z i 0 ω) : ℕ) : ℝ)) P := by
    have hind0 := hind.precomp (g := fun i : Fin c => (i, 0)) fun _ _ h => (Prod.mk.inj h).1
    rw [integrable_min_iff_summable_tail_pow (fun i => hZ i 0) hind0 (fun i => hid i 0)]
    obtain ⟨d₁, _, M, hd₁, _, hp_bds⟩ := hasParetoTails_pProb_bounds hpar
    let M₀ : ℕ := max 1 M
    intro hsum
    have hshift : Summable (fun k : ℕ => (P.real {ω | k + M₀ ≤ Z 0 0 ω}) ^ c) := by
      have hsh := (summable_nat_add_iff
        (f := fun k : ℕ => (P.real {ω | k + 1 ≤ Z 0 0 ω}) ^ c) (M₀ - 1)).2 hsum
      refine hsh.congr fun k => ?_
      have heq : k + (M₀ - 1) + 1 = k + M₀ := by omega
      rw [heq]
    have hpow_sum : Summable (fun k : ℕ => ((k + M₀ : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
      refine Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (by positivity) _) (fun k => ?_)
        (hshift.mul_left (d₁ ^ c)⁻¹)
      have hn1 : 1 ≤ k + M₀ := by omega
      have htail_eq : P.real {ω | k + M₀ ≤ Z 0 0 ω} = pProb μ (k + M₀) := by
        rw [pProb_def, measureReal_def, measureReal_def, ← hmap0,
          Measure.map_apply (hZ 0 0) measurableSet_Ici]; rfl
      have hlow := (hp_bds (k + M₀) (by omega) hn1).1
      have hpow_c : ((k + M₀ : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) =
          (((k + M₀ : ℕ) : ℝ) ^ (-α)) ^ c := by
        rw [← Real.rpow_natCast _ c, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; dsimp [α]; field_simp [hc_pos.ne']
      have hpow_le := pow_le_pow_left₀ (mul_nonneg hd₁.le (Real.rpow_nonneg (by positivity) _))
        (hlow.trans_eq htail_eq.symm) c
      rw [mul_pow, ← hpow_c] at hpow_le
      calc ((k + M₀ : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
          = (d₁ ^ c)⁻¹ * (d₁ ^ c * ((k + M₀ : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
            field_simp [(pow_pos hd₁ c).ne']
        _ ≤ (d₁ ^ c)⁻¹ * (P.real {ω | k + M₀ ≤ Z 0 0 ω}) ^ c :=
            mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.2 (pow_nonneg hd₁.le c))
    have hnot : ¬Summable (fun k : ℕ => ((k + M₀ : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
      rw [summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) ^ (-(1 / 2 : ℝ))) M₀,
        Real.summable_nat_rpow]
      norm_num
    exact hnot hpow_sum
  refine ⟨Ω, inferInstance, P, inferInstance, Z, hZ, hind, hid, ?_, ?_, ?_, hinf_min, hr_sq⟩
  · rw [hmap0]; exact h0
  · rw [hmap0]; exact haper
  · intro i hi; rw [hmap0]; exact hq_pos i hi

/-- Errata counterexample showing that `corollary_surf` (`Surf2arXiv.tex:661-667`, invoked without
checking `q_1 > 0` at `Surf2arXiv.tex:693, 922`) fails when `q_1 = 0`, even for an aperiodic,
bounded delay law (`q_2 = q_3 = 1/2`): no positive `N` satisfies `N ∈ S_{N+1}`. -/
theorem corollary_surf_counterexample_without_q1_pos :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z W : ℕ → Ω → ℕ),
      (∀ k, Measurable (Z k)) ∧ (∀ k, Measurable (W k)) ∧
      iIndepFun (fun p : Bool × ℕ => if p.1 then Z p.2 else W p.2) P ∧
      (∀ k, IdentDistrib (Z k) (Z 0) P P) ∧ (∀ k, IdentDistrib (W k) (Z 0) P P) ∧
      P.map (Z 0) {0} = 0 ∧ IsAperiodicDist (P.map (Z 0)) ∧
      qProb (P.map (Z 0)) 1 = 0 ∧
      Integrable (fun ω => (Z 0 ω : ℝ)) P ∧
      Integrable (fun ω => ((min (Z 0 ω) (W 0 ω) : ℕ) : ℝ)) P ∧
      ¬∃ N : Ω → ℕ, (∀ᵐ ω ∂P, 1 ≤ N ω) ∧
        (∀ᵐ ω ∂P, ∀ n : ℕ, N ω ≤ n →
          (N ω : ℤ) ∈ sChain (fun k => Z k ω) (fun k => W k ω) n) := by
  let w : ℕ → ℝ≥0 := fun k => if k = 2 ∨ k = 3 then 1 else 0
  have hw : Summable w := summable_of_ne_finset_zero (s := ({2, 3} : Finset ℕ)) fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [w, hk.1, hk.2]
  have hw2 : 0 < w 2 := by simp [w]
  let S : ℝ≥0 := ∑' k : ℕ, w k
  have hS_pos : 0 < S := hw2.trans_le (hw.le_tsum 2 fun _ _ => zero_le)
  have hS_eq : S = 2 := by
    have hsum : S = ∑ k ∈ ({2, 3} : Finset ℕ), w k :=
      tsum_eq_sum fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [w, hk.1, hk.2]
    rw [hsum, Finset.sum_pair (by norm_num)]
    norm_num [w]
  let p : PMF ℕ := ⟨fun k => ((w k / S : ℝ≥0) : ℝ≥0∞), by
    rw [← ENNReal.coe_one, ENNReal.hasSum_coe]
    have h1 : HasSum (fun k : ℕ => w k / S) (S / S) := (hw.hasSum).div_const S
    rwa [div_self hS_pos.ne'] at h1⟩
  let μ : Measure ℕ := p.toMeasure
  have hμ_sing : ∀ k : ℕ, μ {k} = ((w k / 2 : ℝ≥0) : ℝ≥0∞) := fun k => by
    rw [p.toMeasure_apply_singleton k (measurableSet_singleton k)]
    change ((w k / S : ℝ≥0) : ℝ≥0∞) = _
    rw [hS_eq]
  have h0 : μ {0} = 0 := by rw [hμ_sing 0]; simp [w]
  have hq1 : qProb μ 1 = 0 := by rw [qProb_def, measureReal_def, hμ_sing 1]; simp [w]
  have haper : IsAperiodicDist μ := by
    rw [isAperiodicDist_def]
    have h2 : 0 < μ {2} := by rw [hμ_sing 2]; norm_num [w]
    have h3 : 0 < μ {3} := by rw [hμ_sing 3]; norm_num [w]
    have hdvd2 := Nat.setGcd_dvd_of_mem (s := {i : ℕ | 0 < μ {i}}) h2
    have hdvd3 := Nat.setGcd_dvd_of_mem (s := {i : ℕ | 0 < μ {i}}) h3
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hdvd2).1 hdvd3)
  let Ω := Bool × ℕ → ℕ
  let P : Measure Ω := Measure.infinitePi fun _ : Bool × ℕ => μ
  let Z : ℕ → Ω → ℕ := fun k ω => ω (true, k)
  let W : ℕ → Ω → ℕ := fun k ω => ω (false, k)
  obtain ⟨hZ, hW, hind, hidZ, hidW, hmapZ, hmapW⟩ := boolInfinitePi_props μ
  have hmap0 : P.map (Z 0) = μ := hmapZ 0
  have hle3 : ∀ᵐ ω ∂P, Z 0 ω ≤ 3 := by
    rw [ae_iff]
    have hset : {ω : Ω | ¬Z 0 ω ≤ 3} = Z 0 ⁻¹' Set.Ici 4 := by ext ω; simp; omega
    rw [hset, ← Measure.map_apply (hZ 0) measurableSet_Ici, hmap0]
    have hunion : (Set.Ici 4 : Set ℕ) = ⋃ m : ℕ, ({4 + m} : Set ℕ) := by
      ext j; simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_singleton_iff]
      exact ⟨fun hj => ⟨j - 4, by omega⟩, fun ⟨m, hm⟩ => by omega⟩
    rw [hunion]
    exact measure_iUnion_null fun m => by
      rw [hμ_sing (4 + m)]
      simp [w, show 4 + m ≠ 2 by omega, show 4 + m ≠ 3 by omega]
  have hintZ : Integrable (fun ω => (Z 0 ω : ℝ)) P :=
    (integrable_const (3 : ℝ)).mono' (measurable_from_top.comp (hZ 0)).aestronglyMeasurable
      (hle3.mono fun ω hω => by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast hω)
  have hintMin : Integrable (fun ω => ((min (Z 0 ω) (W 0 ω) : ℕ) : ℝ)) P :=
    hintZ.mono' (measurable_from_top.comp ((hZ 0).min (hW 0))).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.2 (min_le_left _ _))
  have hae_ge2 : ∀ᵐ ω ∂P, ∀ k : ℕ, 2 ≤ Z k ω ∧ 2 ≤ W k ω := by
    rw [ae_all_iff]; intro k
    have h01 : μ ({0, 1} : Set ℕ) = 0 := by
      rw [← Set.union_singleton]
      exact measure_union_null (by rw [hμ_sing 1]; simp [w]) (by rw [hμ_sing 0]; simp [w])
    have hm01 : MeasurableSet ({0, 1} : Set ℕ) :=
      (measurableSet_singleton 0).insert 1
    have hZk : ∀ᵐ ω ∂P, 2 ≤ Z k ω := ae_iff.2 (by
      rw [show {ω : Ω | ¬2 ≤ Z k ω} = Z k ⁻¹' ({0, 1} : Set ℕ) by ext ω; simp; omega,
        ← Measure.map_apply (hZ k) hm01, hmapZ k]
      exact h01)
    have hWk : ∀ᵐ ω ∂P, 2 ≤ W k ω := ae_iff.2 (by
      rw [show {ω : Ω | ¬2 ≤ W k ω} = W k ⁻¹' ({0, 1} : Set ℕ) by ext ω; simp; omega,
        ← Measure.map_apply (hW k) hm01, hmapW k]
      exact h01)
    exact hZk.and hWk
  refine ⟨Ω, inferInstance, P, inferInstance, Z, W, hZ, hW, hind, hidZ, hidW,
    hmap0 ▸ h0, hmap0 ▸ haper, hmap0 ▸ hq1, hintZ, hintMin, ?_⟩
  rintro ⟨N, hN1, hN⟩
  obtain ⟨ω, ⟨⟨hge2, h1⟩, hchain⟩⟩ := ((hae_ge2.and hN1).and hN).exists
  have hmem := hchain (N ω + 1) (Nat.le_succ (N ω))
  rw [sChain_def, zChain_pos _ (by omega : (1 : ℤ) ≤ ((N ω + 1 : ℕ) : ℤ)),
    Finset.mem_insert] at hmem
  rcases hmem with h_eq | h_tail
  · omega
  · have hle := le_of_mem_zChain h_tail
    rw [Int.toNat_natCast] at hle
    have h2 : 2 ≤ min (Z (N ω + 1) ω) (W (N ω + 1) ω) :=
      le_min (hge2 (N ω + 1)).1 (hge2 (N ω + 1)).2
    omega

end Papers.arxiv_2405_10455

end

end
