module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sridharan, Seung Won Wilson Yoo,
   "Online Learning with Unknown Constraints", arXiv:2403.04033 (v1),
   https://arxiv.org/abs/2403.04033. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04033.Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Optimistic-to-Pessimistic Relaxation Mappings for Finite, Linear, and GLM Constraints

Formalization of Sections 5.1–5.3 (`sec_examples.tex`) and Appendix C.1 (`sec_appendix.tex`) of
Karthik Sridharan and Seung Won Wilson Yoo, *"Online Learning with Unknown Constraints"*
(`arXiv:2403.04033v1`), proved under standard Lean axioms:

1. **Finite action spaces (Section 5.1, Lemma 5.1)**: `IsActionSeparatedOn`, `mabMaxWidthAction`,
   `mabRedistribute`, `mabMapping`, `isSupportedProbMeasure_mabMapping`, and `optimalKappa ≤ 1 / Δ₀`
   with zero-denominator compatibility (`mab_optimalKappa_le`, `mab_stepTradeoff_le_zero`,
   `mab_stepTradeoff_optimalKappa_le_zero`).
2. **Linear constraints & duality (Section 5.2, Lemma C.1, Lemma 5.2)**: `linearConstraintClass`,
   `unitLinearConstraintClass`, `initialSafeClass_linearConstraintClass_eq`, `ℓ₁`/`ℓ_∞` duality
   (`l1Ball_dual_safeParams_eq_linfUnitBall`), `scalingFactor` (upper semicontinuity & Borel
   measurability), `linearScalingMapping`, Lemma C.1 (`le_scalingFactor_pessimisticSet_linear`),
   and `optimalKappa ≤ D_ℓ * D_a / b` (`linear_optimalKappa_le`, `linear_stepTradeoff_le_zero`,
   `linear_stepTradeoff_optimalKappa_le_zero`).
3. **Generalized linear constraints (Section 5.3, Lemma C.2, Lemma 5.5)**: `glmConstraintClass`,
   MVT derivative bounds (`link_sub_mem_Icc_of_deriv_mem_Icc`), Lemma C.2
   (`le_scalingFactor_pessimisticSet_glm`), equation (`eq:ap:glmscalinglowerbound`)
   (`glm_classWidth_smul_ge`), and `optimalKappa ≤ (c_high / c_low) * D_ℓ * D_a / (b * c_low)`
   (`glm_optimalKappa_le`, `glm_stepTradeoff_le_zero`, `glm_stepTradeoff_optimalKappa_le_zero`).

## Source correspondence

- `sec_examples.tex`: `\label{as:ex:mab}`,
  `ℓ₁`/`ℓ_∞` remark (lines 56–58), `\label{lem:ex:glmrelaxation}`.
- `sec_appendix.tex`: `\label{lem:ap:scaling}`,
  `\label{eq:ap:glmscalinglowerbound}` (lines 345–512).
-/

public section

namespace Papers.arxiv_2403_04033

open MeasureTheory
open scoped ENNReal

/-! ### Private Tradeoff, Continuity, and Integrability Helpers -/

private lemma ratio_and_stepTradeoff_of_loss_diff_le_mul_width {A X Y : Type*}
    [MeasurableSpace A] {ℓ : A → X → Y → ℝ} {pTilde p : Measure A} {G : Set (A × X → ℝ)}
    {x : X} {K : ℝ} (hK : 0 ≤ K)
    (hle : ∀ y : Y, (∫ a, ℓ a x y ∂p) - (∫ a, ℓ a x y ∂pTilde) ≤
      K * (∫ a, ProbabilityTheory.classWidth G (a, x) ∂p)) :
    (∀ y : Y, ((∫ a, ℓ a x y ∂p) - (∫ a, ℓ a x y ∂pTilde)) /
      (∫ a, ProbabilityTheory.classWidth G (a, x) ∂p) ≤ K) ∧
    (∫ a, ProbabilityTheory.classWidth G (a, x) ∂p = 0 →
      ∀ y : Y, (∫ a, ℓ a x y ∂p) - (∫ a, ℓ a x y ∂pTilde) ≤ 0) ∧
    (∀ κ ≥ K, stepTradeoff ℓ κ pTilde p G x ≤ 0) := by
  set den := ∫ a, ProbabilityTheory.classWidth G (a, x) ∂p
  have hden0 : 0 ≤ den := integral_nonneg fun a ↦ ProbabilityTheory.classWidth_nonneg G (a, x)
  refine ⟨fun y ↦ ?_, fun h0 y ↦ by linarith [hle y, show K * den = 0 by rw [h0, mul_zero]],
      fun κ hκ ↦ ?_⟩
  · rcases eq_or_lt_of_le hden0 with hden_eq | hden_pos
    · rw [← hden_eq, div_zero]; exact hK
    · exact (div_le_iff₀ hden_pos).mpr (hle y)
  · rw [stepTradeoff_def]
    have hsup : sSup (Set.range fun y : Y ↦ (∫ a, ℓ a x y ∂p) - (∫ a, ℓ a x y ∂pTilde)) ≤
        κ * den := Real.sSup_le
      (by rintro _ ⟨y, rfl⟩; exact (hle y).trans (mul_le_mul_of_nonneg_right hκ hden0))
      (mul_nonneg (hK.trans hκ) hden0)
    linarith

private lemma continuousOn_of_lipschitzOn {E : Type*} [SeminormedAddCommGroup E] {S : Set E}
    {g : E → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ a ∈ S, ∀ a' ∈ S, |g a - g a'| ≤ K * ‖a - a'‖) : ContinuousOn g S := by
  rw [Metric.continuousOn_iff]; intro a ha ε hε
  refine ⟨ε / (K + 1), div_pos hε (by linarith), fun a' ha' hdist ↦ ?_⟩
  rw [Real.dist_eq]; rw [dist_eq_norm] at hdist
  have h1 := hlip a' ha' a ha; have h2 := mul_le_mul_of_nonneg_left hdist.le hK
  have h3 : K * (ε / (K + 1)) < (K + 1) * (ε / (K + 1)) :=
    mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
  have h4 : (K + 1) * (ε / (K + 1)) = ε := mul_div_cancel₀ ε (by linarith); linarith

private lemma classWidth_lipschitzOn {E : Type*} [SeminormedAddCommGroup E] {S : Set E}
    {G : Set (E × Unit → ℝ)} {L B : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ f ∈ G, ∀ a ∈ S, ∀ a' ∈ S, |f (a, ()) - f (a', ())| ≤ L * ‖a - a'‖)
    (hbdd : ∀ f ∈ G, ∀ a ∈ S, |f (a, ())| ≤ B) :
    ∀ a ∈ S, ∀ a' ∈ S,
      |ProbabilityTheory.classWidth G (a, ()) - ProbabilityTheory.classWidth G (a', ())| ≤
        2 * L * ‖a - a'‖ := by
  have hhalf : ∀ a ∈ S, ∀ a' ∈ S,
      ProbabilityTheory.classWidth G (a, ()) - ProbabilityTheory.classWidth G (a', ()) ≤
        2 * L * ‖a - a'‖ := fun a ha a' ha' ↦ by
    have hba' := ProbabilityTheory.bddAbove_diff_of_abs_le (G := G) (u := (a', ())) fun f hf ↦
      hbdd f hf a' ha'
    have hle : ProbabilityTheory.classWidth G (a, ()) ≤
        ProbabilityTheory.classWidth G (a', ()) + 2 * L * ‖a - a'‖ :=
      ProbabilityTheory.classWidth_le
        (add_nonneg (ProbabilityTheory.classWidth_nonneg G (a', ())) (by positivity))
        fun f hf f' hf' ↦ by
          linarith [ProbabilityTheory.sub_le_classWidth hba' hf hf',
            (abs_le.mp (hlip f hf a ha a' ha')).2, (abs_le.mp (hlip f' hf' a ha a' ha')).1]
    linarith
  exact fun a ha a' ha' ↦
    abs_sub_le_iff.mpr ⟨hhalf a ha a' ha', by simpa [norm_sub_rev] using hhalf a' ha' a ha⟩

private lemma isClosed_pessimisticSet_of_continuousOn {E X : Type*} [TopologicalSpace E]
    {X_act : Set E} {G : Set (E × X → ℝ)} {x : X} (hX : IsClosed X_act)
    (hcont : ∀ f ∈ G, ContinuousOn (fun a ↦ f (a, x)) X_act) :
    IsClosed (pessimisticSet X_act G x) := by
  have heq : pessimisticSet X_act G x =
      X_act ∩ ⋂ f ∈ G, (X_act ∩ (fun a ↦ f (a, x)) ⁻¹' Set.Iic 0) := by
    ext a; simp only [mem_pessimisticSet_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_Iic]
    exact ⟨fun ⟨ha, hf⟩ ↦ ⟨ha, fun f hm ↦ ⟨ha, hf f hm⟩⟩,
      fun ⟨ha, hf⟩ ↦ ⟨ha, fun f hm ↦ (hf f hm).2⟩⟩
  rw [heq]; exact hX.inter (isClosed_biInter fun f hf ↦
    (hcont f hf).preimage_isClosed_of_isClosed hX isClosed_Iic)

private lemma integrable_of_continuousOn_bounded_supported {d : ℕ}
    {X_act : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hX : IsClosed X_act)
    (hμ : IsSupportedProbMeasure μ X_act) (hg : ContinuousOn g X_act)
    (hbdd : ∀ a ∈ X_act, |g a| ≤ C) : Integrable g μ := by
  have : IsProbabilityMeasure μ := (isSupportedProbMeasure_iff.mp hμ).1
  have haesm : AEStronglyMeasurable g μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_mem_of_isSupportedProbMeasure hμ)]
    exact hg.aestronglyMeasurable hX.measurableSet
  refine Integrable.of_bound haesm C ?_
  filter_upwards [ae_mem_of_isSupportedProbMeasure hμ] with a ha
  simpa [Real.norm_eq_abs] using hbdd a ha

/-! ### Section 5.1: Finite Action Spaces and Explore-Then-Exploit Mapping -/

/-- **Assumption 5.1 (`as:ex:mab`)**: distinct functions in `F₀` are separated by at least
`Δ₀ > 0` on some initial safe action `a ∈ A₀` across contexts.

Note: `sec_examples.tex` line 9 writes `f(a) - f(a)` by typographical slip for the distinct-pair
separation `|f(a) - f'(a)| ≥ Δ₀` (`f ≠ f'`). -/
def IsActionSeparatedOn {A X : Type*} (F₀ : Set (A × X → ℝ)) (A₀ : Set A) (Δ₀ : ℝ) : Prop :=
  0 < Δ₀ ∧ ∀ f ∈ F₀, ∀ f' ∈ F₀, f ≠ f' → ∃ a ∈ A₀, ∀ x : X, Δ₀ ≤ |f (a, x) - f' (a, x)|

/-- Definitional expansion of `IsActionSeparatedOn`. -/
theorem isActionSeparatedOn_def {A X : Type*} (F₀ : Set (A × X → ℝ)) (A₀ : Set A) (Δ₀ : ℝ) :
    IsActionSeparatedOn F₀ A₀ Δ₀ = (0 < Δ₀ ∧ ∀ f ∈ F₀, ∀ f' ∈ F₀, f ≠ f' →
      ∃ a ∈ A₀, ∀ x : X, Δ₀ ≤ |f (a, x) - f' (a, x)|) := by rfl

/-- Characterization of `IsActionSeparatedOn`. -/
@[simp]
theorem isActionSeparatedOn_iff {A X : Type*} {F₀ : Set (A × X → ℝ)} {A₀ : Set A} {Δ₀ : ℝ} :
    IsActionSeparatedOn F₀ A₀ Δ₀ ↔ 0 < Δ₀ ∧ ∀ f ∈ F₀, ∀ f' ∈ F₀, f ≠ f' →
      ∃ a ∈ A₀, ∀ x : X, Δ₀ ≤ |f (a, x) - f' (a, x)| := by rfl

/-- Context-free (`Unit`) characterization of `IsActionSeparatedOn`. -/
theorem isActionSeparatedOn_unit_iff {A : Type*} {F₀ : Set (A × Unit → ℝ)} {A₀ : Set A}
    {Δ₀ : ℝ} :
    IsActionSeparatedOn F₀ A₀ Δ₀ ↔
      0 < Δ₀ ∧ ∀ f ∈ F₀, ∀ f' ∈ F₀, f ≠ f' → ∃ a ∈ A₀, Δ₀ ≤ |f (a, ()) - f' (a, ())| := by
  rw [isActionSeparatedOn_iff]
  refine and_congr_right fun _ ↦ ⟨fun h f hf f' hf' hne ↦ ?_, fun h f hf f' hf' hne ↦ ?_⟩
  · obtain ⟨a, ha, hx⟩ := h f hf f' hf' hne; exact ⟨a, ha, hx ()⟩
  · obtain ⟨a, ha, hx⟩ := h f hf f' hf' hne; exact ⟨a, ha, fun ⟨⟩ ↦ hx⟩

/-- An action `a_Δ ∈ P_t` maximizing `classWidth F_t (·, x)` over nonempty finite `P_t`
(repaired from `argmax_{a ∈ A}` in `sec_examples.tex` line 14 so `mabMapping` stays in `P_t`). -/
noncomputable def mabMaxWidthAction {A X : Type*} [Fintype A] (P_t : Set A) (hP : P_t.Nonempty)
    (F_t : Set (A × X → ℝ)) (x : X) : A := by
  classical
  exact (Finset.exists_max_image P_t.toFinset
    (fun a ↦ ProbabilityTheory.classWidth F_t (a, x)) (Set.toFinset_nonempty.mpr hP)).choose

/-- `mabMaxWidthAction` always belongs to `P_t`. -/
theorem mabMaxWidthAction_mem {A X : Type*} [Fintype A] {P_t : Set A} (hP : P_t.Nonempty)
    (F_t : Set (A × X → ℝ)) (x : X) : mabMaxWidthAction P_t hP F_t x ∈ P_t := by
  classical
  exact Set.mem_toFinset.mp (Finset.exists_max_image P_t.toFinset
    (fun a ↦ ProbabilityTheory.classWidth F_t (a, x))
    (Set.toFinset_nonempty.mpr hP)).choose_spec.1

/-- Every action `a ∈ P_t` has width at most the width at `mabMaxWidthAction P_t hP F_t x`. -/
theorem le_classWidth_mabMaxWidthAction {A X : Type*} [Fintype A] {P_t : Set A}
    (hP : P_t.Nonempty) (F_t : Set (A × X → ℝ)) (x : X) {a : A} (ha : a ∈ P_t) :
    ProbabilityTheory.classWidth F_t (a, x) ≤
      ProbabilityTheory.classWidth F_t (mabMaxWidthAction P_t hP F_t x, x) := by
  classical
  exact (Finset.exists_max_image P_t.toFinset
    (fun a' ↦ ProbabilityTheory.classWidth F_t (a', x))
    (Set.toFinset_nonempty.mpr hP)).choose_spec.2 a (Set.mem_toFinset.mpr ha)

/-- Uniform redistribution `pTilde'` (`sec_examples.tex`, lines 16-20) restricting `pTilde` to
`P_t` and distributing `pTilde P_tᶜ` uniformly across `P_t`. -/
noncomputable def mabRedistribute {A : Type*} [Fintype A] [MeasurableSpace A]
    (pTilde : Measure A) (P_t : Set A) : Measure A := by
  classical
  exact pTilde.restrict P_t +
    (pTilde P_tᶜ / (P_t.toFinset.card : ℝ≥0∞)) • ∑ a ∈ P_t.toFinset, Measure.dirac a

/-- Definitional expansion of `mabRedistribute`. -/
theorem mabRedistribute_def {A : Type*} [Fintype A] [MeasurableSpace A]
    (pTilde : Measure A) (P_t : Set A) [DecidablePred (· ∈ P_t)] :
    mabRedistribute pTilde P_t = pTilde.restrict P_t +
      (pTilde P_tᶜ / (P_t.toFinset.card : ℝ≥0∞)) • ∑ a ∈ P_t.toFinset, Measure.dirac a := by
  classical
  unfold mabRedistribute
  have h1 : (let _ := Classical.decPred (· ∈ P_t); P_t.toFinset) = P_t.toFinset := by ext x; simp
  rw [h1]

/-- Real singleton mass of `mabRedistribute` at `a ∈ P_t` equals
`pTilde.real {a} + pTilde.real P_tᶜ / |P_t|`. -/
theorem mabRedistribute_real_singleton_of_mem {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (pTilde : Measure A) [IsFiniteMeasure pTilde] {P_t : Set A}
    [DecidablePred (· ∈ P_t)] {a : A} (ha : a ∈ P_t) :
    (mabRedistribute pTilde P_t).real {a} =
      pTilde.real {a} + pTilde.real P_tᶜ / (P_t.toFinset.card : ℝ) := by
  rw [mabRedistribute_def]
  have hcard_pos : 0 < P_t.toFinset.card := Finset.card_pos.mpr ⟨a, Set.mem_toFinset.mpr ha⟩
  have hcard_ne0 : (P_t.toFinset.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hsum : (∑ b ∈ P_t.toFinset, Measure.dirac b) {a} = 1 := by
    rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single a]
    · simp
    · intro b _ hba; rw [Measure.dirac_apply' b (measurableSet_singleton a)]; simp [hba]
    · intro hnot; exact False.elim (hnot (Set.mem_toFinset.mpr ha))
  have hres : pTilde.restrict P_t {a} = pTilde {a} := by
    rw [Measure.restrict_apply (measurableSet_singleton a),
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr ha)]
  rw [measureReal_def, add_apply, smul_apply, smul_eq_mul, hres, hsum, mul_one,
    ENNReal.toReal_add (measure_ne_top pTilde {a})
      (ENNReal.div_ne_top (measure_ne_top pTilde P_tᶜ) hcard_ne0),
    ENNReal.toReal_div, ENNReal.toReal_natCast, measureReal_def, measureReal_def]

/-- Real singleton mass of `mabRedistribute` outside `P_t` is `0`. -/
theorem mabRedistribute_real_singleton_of_notMem {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (pTilde : Measure A) {P_t : Set A} {a : A} (ha : a ∉ P_t) :
    (mabRedistribute pTilde P_t).real {a} = 0 := by
  classical
  let _ : DecidablePred (· ∈ P_t) := Classical.decPred _
  rw [mabRedistribute_def, measureReal_def, add_apply, smul_apply, smul_eq_mul,
    FunLike.coe_sum, Finset.sum_apply]
  have h1 : pTilde.restrict P_t {a} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton a),
      Set.singleton_inter_eq_empty.mpr ha, measure_empty]
  have h2 : ∑ b ∈ P_t.toFinset, Measure.dirac b {a} = 0 := Finset.sum_eq_zero fun b hb ↦ by
    have hba : b ≠ a := fun h ↦ ha (h ▸ Set.mem_toFinset.mp hb)
    rw [Measure.dirac_apply' b (measurableSet_singleton a)]; simp [hba]
  rw [h1, h2, mul_zero, add_zero, ENNReal.toReal_zero]

/-- When `pTilde` is a probability measure and `P_t` is nonempty, `mabRedistribute pTilde P_t` is
a probability measure supported on `P_t`. -/
theorem isSupportedProbMeasure_mabRedistribute {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {pTilde : Measure A} [IsProbabilityMeasure pTilde]
    {P_t : Set A} (hP : P_t.Nonempty) :
    IsSupportedProbMeasure (mabRedistribute pTilde P_t) P_t := by
  classical
  let _ : DecidablePred (· ∈ P_t) := Classical.decPred _
  have hP_meas : MeasurableSet P_t := P_t.toFinite.measurableSet
  have hcard_pos : 0 < P_t.toFinset.card := Finset.card_pos.mpr (Set.toFinset_nonempty.mpr hP)
  have hcard_ne0 : (P_t.toFinset.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  rw [isSupportedProbMeasure_def, mabRedistribute_def]; refine ⟨⟨?_⟩, ?_⟩
  · rw [add_apply, smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    have hsum : ∑ a ∈ P_t.toFinset, (Measure.dirac a) Set.univ = (P_t.toFinset.card : ℝ≥0∞) := by
      simp
    rw [hsum, ENNReal.div_mul_cancel hcard_ne0 (ENNReal.natCast_ne_top _),
      measure_add_measure_compl hP_meas, measure_univ]
  · rw [add_apply, smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
    have h1 : pTilde.restrict P_t P_tᶜ = 0 := by
      rw [Measure.restrict_apply hP_meas.compl, Set.compl_inter_self, measure_empty]
    have h2 : ∑ a ∈ P_t.toFinset, Measure.dirac a P_tᶜ = 0 := Finset.sum_eq_zero fun a ha ↦ by
      rw [Measure.dirac_apply' a hP_meas.compl]; simp [Set.mem_toFinset.mp ha]
    rw [h1, h2, mul_zero, add_zero]

/-- Whenever `pTilde` is already supported on `P_t`, `mabRedistribute pTilde P_t = pTilde`. -/
theorem mabRedistribute_eq_self_of_isSupportedProbMeasure {A : Type*} [Fintype A]
    [MeasurableSpace A] {pTilde : Measure A} {P_t : Set A}
    (hp : IsSupportedProbMeasure pTilde P_t) : mabRedistribute pTilde P_t = pTilde := by
  classical
  let _ : DecidablePred (· ∈ P_t) := Classical.decPred _
  rw [mabRedistribute_def]
  have hnull : pTilde P_tᶜ = 0 := (isSupportedProbMeasure_iff.mp hp).2
  have hres : pTilde.restrict P_t = pTilde :=
    Measure.restrict_eq_self_of_ae_mem (ae_mem_of_isSupportedProbMeasure hp)
  simp [hnull, hres]

/-- **Explore-then-exploit mapping (`eq:ex:mabmapping`, Section 5.1)**: outputs `Measure.dirac
(mabMaxWidthAction P_t hP F_t x)` when `P_t` is nonempty and `F_t.Nontrivial`, and
`mabRedistribute pTilde P_t` when `F_t.Subsingleton`. -/
noncomputable def mabMapping {A X : Type*} [Fintype A] [MeasurableSpace A]
    (pTilde : Measure A) (P_t : Set A) (F_t : Set (A × X → ℝ)) (x : X) : Measure A := by
  classical
  exact if hP : P_t.Nonempty then
    if F_t.Nontrivial then Measure.dirac (mabMaxWidthAction P_t hP F_t x)
    else mabRedistribute pTilde P_t
  else pTilde

/-- Definitional expansion of `mabMapping` on nonempty `P_t`. -/
theorem mabMapping_of_nonempty {A X : Type*} [Fintype A] [MeasurableSpace A]
    (pTilde : Measure A) {P_t : Set A} (hP : P_t.Nonempty) (F_t : Set (A × X → ℝ)) (x : X)
    [Decidable F_t.Nontrivial] :
    mabMapping pTilde P_t F_t x =
      if F_t.Nontrivial then Measure.dirac (mabMaxWidthAction P_t hP F_t x)
      else mabRedistribute pTilde P_t := by
  simp only [mabMapping, hP, ↓reduceDIte]; split_ifs <;> rfl

/-- Explore branch of `mabMapping` when `P_t` is nonempty and `F_t` is nontrivial. -/
theorem mabMapping_of_nontrivial {A X : Type*} [Fintype A] [MeasurableSpace A]
    (pTilde : Measure A) {P_t : Set A} (hP : P_t.Nonempty) {F_t : Set (A × X → ℝ)}
    (hF : F_t.Nontrivial) (x : X) :
    mabMapping pTilde P_t F_t x = Measure.dirac (mabMaxWidthAction P_t hP F_t x) := by
  classical
  simp only [mabMapping_of_nonempty pTilde hP F_t x, hF, ↓reduceIte]

/-- Exploit branch of `mabMapping` when `P_t` is nonempty and `F_t` is a subsingleton. -/
theorem mabMapping_of_subsingleton {A X : Type*} [Fintype A] [MeasurableSpace A]
    (pTilde : Measure A) {P_t : Set A} (hP : P_t.Nonempty) {F_t : Set (A × X → ℝ)}
    (hF : F_t.Subsingleton) (x : X) :
    mabMapping pTilde P_t F_t x = mabRedistribute pTilde P_t := by
  classical
  have hnot : ¬ F_t.Nontrivial := Set.not_nontrivial_iff.mpr hF
  simp only [mabMapping_of_nonempty pTilde hP F_t x, hnot, ↓reduceIte]

/-- `mabMapping` produces a probability measure supported on `P_t` whenever `pTilde` is a
probability measure and `P_t` is nonempty. -/
theorem isSupportedProbMeasure_mabMapping {A X : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {pTilde : Measure A} [IsProbabilityMeasure pTilde]
    {P_t : Set A} (hP : P_t.Nonempty) (F_t : Set (A × X → ℝ)) (x : X) :
    IsSupportedProbMeasure (mabMapping pTilde P_t F_t x) P_t := by
  by_cases hF : F_t.Nontrivial
  · rw [mabMapping_of_nontrivial pTilde hP hF x]
    exact isSupportedProbMeasure_dirac (mabMaxWidthAction_mem hP F_t x)
  · rw [mabMapping_of_subsingleton pTilde hP (Set.not_nontrivial_iff.mp hF) x]
    exact isSupportedProbMeasure_mabRedistribute hP

/-- When `G` has at most one element (`G.Subsingleton`), `pessimisticSet` and `optimisticSet`
coincide. -/
theorem pessimisticSet_eq_optimisticSet_of_subsingleton {A X : Type*} (A_set : Set A)
    {G : Set (A × X → ℝ)} (hG : G.Subsingleton) (x : X) :
    pessimisticSet A_set G x = optimisticSet A_set G x := by
  rcases hG.eq_empty_or_singleton with rfl | ⟨f, rfl⟩ <;>
    · ext a; simp [pessimisticSet_def, optimisticSet_def]

/-- Zero-denominator compatibility (`sec_appendix.tex`, lines 351-354): under Assumption 5.1, if
expected width under `mabMapping` vanishes, then `F_t.Subsingleton`, `P_t = O_t`, and
`mabMapping pTilde P_t F_t x = pTilde`. -/
theorem mabMapping_eq_self_of_width_zero {A X : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {A_set A₀ : Set A} {F₀ F_t : Set (A × X → ℝ)}
    {Δ₀ B_f : ℝ} {x : X} {pTilde : Measure A}
    (hsep : IsActionSeparatedOn F₀ A₀ Δ₀) (hA₀_pess : A₀ ⊆ pessimisticSet A_set F_t x)
    (hF_sub : F_t ⊆ F₀) (hF_bdd : ∀ f ∈ F₀, ∀ u : A × X, |f u| ≤ B_f)
    (hp : IsSupportedProbMeasure pTilde (optimisticSet A_set F_t x))
    (hzero : ∫ a, ProbabilityTheory.classWidth F_t (a, x)
      ∂(mabMapping pTilde (pessimisticSet A_set F_t x) F_t x) = 0) :
    F_t.Subsingleton ∧
      pessimisticSet A_set F_t x = optimisticSet A_set F_t x ∧
      mabMapping pTilde (pessimisticSet A_set F_t x) F_t x = pTilde := by
  set P_t := pessimisticSet A_set F_t x; set O_t := optimisticSet A_set F_t x
  have hsub : F_t.Subsingleton := by
    by_contra hnot
    obtain ⟨f₁, hf₁, f₂, hf₂, hne⟩ := Set.not_subsingleton_iff.mp hnot
    obtain ⟨a₀, ha₀, hsep_a₀⟩ := hsep.2 f₁ (hF_sub hf₁) f₂ (hF_sub hf₂) hne
    have hP_ne : P_t.Nonempty := ⟨a₀, hA₀_pess ha₀⟩
    rw [mabMapping_of_nontrivial pTilde hP_ne ⟨f₁, hf₁, f₂, hf₂, hne⟩ x, integral_dirac] at hzero
    have hbdd_a₀ := ProbabilityTheory.bddAbove_diff_of_abs_le (G := F_t) (u := (a₀, x))
      fun f hf ↦ hF_bdd f (hF_sub hf) (a₀, x)
    have hpos : 0 < ProbabilityTheory.classWidth F_t (mabMaxWidthAction P_t hP_ne F_t x, x) :=
      hsep.1.trans_le (((hsep_a₀ x).trans
        (ProbabilityTheory.abs_sub_le_classWidth hbdd_a₀ hf₁ hf₂)).trans
          (le_classWidth_mabMaxWidthAction hP_ne F_t x (hA₀_pess ha₀)))
    linarith
  have heq : P_t = O_t := pessimisticSet_eq_optimisticSet_of_subsingleton A_set hsub x
  have hpP : IsSupportedProbMeasure pTilde P_t := heq ▸ hp
  refine ⟨hsub, heq, ?_⟩
  rw [mabMapping_of_subsingleton pTilde (nonempty_of_isSupportedProbMeasure hpP) hsub x,
    mabRedistribute_eq_self_of_isSupportedProbMeasure hpP]

/-- Core per-round inequality for Lemma 5.1: for `[0, 1]`-valued losses on `A_set` and any
`pTilde` supported on `optimisticSet A_set F_t x`, the expected loss increase under `mabMapping`
is at most `(1 / Δ₀)` times the expected width under `mabMapping`. -/
theorem mab_loss_diff_le_inv_sep_mul_width {A X Y : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {A_set A₀ : Set A} {F₀ F_t : Set (A × X → ℝ)}
    {ℓ : A → X → Y → ℝ} {Δ₀ B_f : ℝ} {x : X} {pTilde : Measure A} (y : Y)
    (hsep : IsActionSeparatedOn F₀ A₀ Δ₀) (hA₀_pess : A₀ ⊆ pessimisticSet A_set F_t x)
    (hF_sub : F_t ⊆ F₀) (hF_bdd : ∀ f ∈ F₀, ∀ u : A × X, |f u| ≤ B_f)
    (hℓ : ∀ a ∈ A_set, ℓ a x y ∈ Set.Icc (0 : ℝ) 1)
    (hp : IsSupportedProbMeasure pTilde (optimisticSet A_set F_t x)) :
    (∫ a, ℓ a x y ∂(mabMapping pTilde (pessimisticSet A_set F_t x) F_t x)) -
        (∫ a, ℓ a x y ∂pTilde) ≤
      (1 / Δ₀) * ∫ a, ProbabilityTheory.classWidth F_t (a, x)
        ∂(mabMapping pTilde (pessimisticSet A_set F_t x) F_t x) := by
  set P_t := pessimisticSet A_set F_t x; set O_t := optimisticSet A_set F_t x
  have hΔ₀ : 0 < Δ₀ := hsep.1
  by_cases hF : F_t.Nontrivial
  · obtain ⟨f₁, hf₁, f₂, hf₂, hne⟩ := hF
    obtain ⟨a₀, ha₀, hsep_a₀⟩ := hsep.2 f₁ (hF_sub hf₁) f₂ (hF_sub hf₂) hne
    have ha₀_P : a₀ ∈ P_t := hA₀_pess ha₀; have hP_ne : P_t.Nonempty := ⟨a₀, ha₀_P⟩
    rw [mabMapping_of_nontrivial pTilde hP_ne ⟨f₁, hf₁, f₂, hf₂, hne⟩ x,
      integral_dirac, integral_dirac]
    have hℓ_le := (hℓ _ (pessimisticSet_subset A_set F_t x (mabMaxWidthAction_mem hP_ne F_t x))).2
    have hℓ_int_nn : 0 ≤ ∫ a, ℓ a x y ∂pTilde := integral_nonneg_of_ae (by
      filter_upwards [ae_mem_of_isSupportedProbMeasure hp] with a haO
      exact (hℓ a (optimisticSet_subset A_set F_t x haO)).1)
    have hbdd_a₀ := ProbabilityTheory.bddAbove_diff_of_abs_le (G := F_t) (u := (a₀, x))
      fun f hf ↦ hF_bdd f (hF_sub hf) (a₀, x)
    have hw_max :=
      ((hsep_a₀ x).trans (ProbabilityTheory.abs_sub_le_classWidth hbdd_a₀ hf₁ hf₂)).trans
        (le_classWidth_mabMaxWidthAction hP_ne F_t x ha₀_P)
    have hmul : 1 ≤ (1 / Δ₀) *
        ProbabilityTheory.classWidth F_t (mabMaxWidthAction P_t hP_ne F_t x, x) :=
      calc
        (1 : ℝ) = (1 / Δ₀) * Δ₀ := by field_simp [hΔ₀.ne']
        _ ≤ (1 / Δ₀) * ProbabilityTheory.classWidth F_t (mabMaxWidthAction P_t hP_ne F_t x, x) :=
          mul_le_mul_of_nonneg_left hw_max (by positivity)
    linarith
  · have hsub : F_t.Subsingleton := Set.not_nontrivial_iff.mp hF
    have heq : P_t = O_t := pessimisticSet_eq_optimisticSet_of_subsingleton A_set hsub x
    have hpP : IsSupportedProbMeasure pTilde P_t := heq ▸ hp
    rw [mabMapping_of_subsingleton pTilde (nonempty_of_isSupportedProbMeasure hpP) hsub x,
      mabRedistribute_eq_self_of_isSupportedProbMeasure hpP, sub_self]
    exact mul_nonneg (by positivity)
      (integral_nonneg fun a ↦ ProbabilityTheory.classWidth_nonneg F_t (a, x))

private lemma mab_ratio_package {A X Y : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {A_set A₀ : Set A} {F₀ F_t : Set (A × X → ℝ)}
    {ℓ : A → X → Y → ℝ} {Δ₀ B_f : ℝ} {x : X} {pTilde : Measure A}
    (hsep : IsActionSeparatedOn F₀ A₀ Δ₀) (hA₀_pess : A₀ ⊆ pessimisticSet A_set F_t x)
    (hF_sub : F_t ⊆ F₀) (hF_bdd : ∀ f ∈ F₀, ∀ u : A × X, |f u| ≤ B_f)
    (hℓ : ∀ a ∈ A_set, ∀ y : Y, ℓ a x y ∈ Set.Icc (0 : ℝ) 1)
    (hp : IsSupportedProbMeasure pTilde (optimisticSet A_set F_t x)) :
    (∀ y : Y, ((∫ a, ℓ a x y ∂(mabMapping pTilde (pessimisticSet A_set F_t x) F_t x)) -
        (∫ a, ℓ a x y ∂pTilde)) /
      (∫ a, ProbabilityTheory.classWidth F_t (a, x)
        ∂(mabMapping pTilde (pessimisticSet A_set F_t x) F_t x)) ≤ 1 / Δ₀) ∧
    (∫ a, ProbabilityTheory.classWidth F_t (a, x)
      ∂(mabMapping pTilde (pessimisticSet A_set F_t x) F_t x) = 0 →
      ∀ y : Y, (∫ a, ℓ a x y ∂(mabMapping pTilde (pessimisticSet A_set F_t x) F_t x)) -
        (∫ a, ℓ a x y ∂pTilde) ≤ 0) ∧
    (∀ κ ≥ 1 / Δ₀,
      stepTradeoff ℓ κ pTilde (mabMapping pTilde (pessimisticSet A_set F_t x) F_t x) F_t x ≤ 0) :=
  ratio_and_stepTradeoff_of_loss_diff_le_mul_width (K := 1 / Δ₀)
    (by have := hsep.1; positivity)
    fun y ↦ mab_loss_diff_le_inv_sep_mul_width y hsep hA₀_pess hF_sub hF_bdd
      (fun a ha ↦ hℓ a ha y) hp

/-- **Lemma 5.1 (`lem:ex:mabrelaxation`, `stepTradeoff` for `κ ≥ 1 / Δ₀`)**. -/
theorem mab_stepTradeoff_le_zero {A X Y : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {A_set A₀ : Set A} {F₀ F_t : Set (A × X → ℝ)}
    {ℓ : A → X → Y → ℝ} {Δ₀ B_f κ : ℝ} {x : X} {pTilde : Measure A}
    (hsep : IsActionSeparatedOn F₀ A₀ Δ₀) (hA₀_pess : A₀ ⊆ pessimisticSet A_set F_t x)
    (hF_sub : F_t ⊆ F₀) (hF_bdd : ∀ f ∈ F₀, ∀ u : A × X, |f u| ≤ B_f)
    (hℓ : ∀ a ∈ A_set, ∀ y : Y, ℓ a x y ∈ Set.Icc (0 : ℝ) 1)
    (hp : IsSupportedProbMeasure pTilde (optimisticSet A_set F_t x)) (hκ : 1 / Δ₀ ≤ κ) :
    stepTradeoff ℓ κ pTilde (mabMapping pTilde (pessimisticSet A_set F_t x) F_t x) F_t x ≤ 0 :=
  (mab_ratio_package hsep hA₀_pess hF_sub hF_bdd hℓ hp).2.2 κ hκ

/-- Zero-width compatibility for `mabMapping`: whenever expected width under `mabMapping` is `0`,
expected loss under `mabMapping` does not exceed expected loss under `pTilde`. -/
theorem mab_loss_diff_le_zero_of_width_zero {A X Y : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {A_set A₀ : Set A} {F₀ F_t : Set (A × X → ℝ)}
    {ℓ : A → X → Y → ℝ} {Δ₀ B_f : ℝ} {x : X} {pTilde : Measure A}
    (hsep : IsActionSeparatedOn F₀ A₀ Δ₀) (hA₀_pess : A₀ ⊆ pessimisticSet A_set F_t x)
    (hF_sub : F_t ⊆ F₀) (hF_bdd : ∀ f ∈ F₀, ∀ u : A × X, |f u| ≤ B_f)
    (hℓ : ∀ a ∈ A_set, ∀ y : Y, ℓ a x y ∈ Set.Icc (0 : ℝ) 1)
    (hp : IsSupportedProbMeasure pTilde (optimisticSet A_set F_t x))
    (hzero : ∫ a, ProbabilityTheory.classWidth F_t (a, x)
      ∂(mabMapping pTilde (pessimisticSet A_set F_t x) F_t x) = 0) (y : Y) :
    (∫ a, ℓ a x y ∂(mabMapping pTilde (pessimisticSet A_set F_t x) F_t x)) -
      (∫ a, ℓ a x y ∂pTilde) ≤ 0 :=
  (mab_ratio_package hsep hA₀_pess hF_sub hF_bdd hℓ hp).2.1 hzero y

/-- **Lemma 5.1 (`lem:ex:mabrelaxation`, optimistic-domain `optimalKappa`)**. -/
theorem mab_optimalKappa_le {A X Y : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {A_set A₀ : Set A} {F F_₀ : Set (A × X → ℝ)}
    {F_seq : ℕ → Set (A × X → ℝ)} {ℓ : A → X → Y → ℝ} {T : ℕ} {Δ₀ B_f : ℝ}
    (hsep : IsActionSeparatedOn F_₀ A₀ Δ₀) (hA₀_sub : A₀ ⊆ A_set)
    (hF₀_safe : F_₀ ⊆ initialSafeClass F A₀) (hF_seq : ∀ t < T, F_seq t ⊆ F_₀)
    (hF_bdd : ∀ f ∈ F_₀, ∀ u : A × X, |f u| ≤ B_f)
    (hℓ : ∀ a ∈ A_set, ∀ x : X, ∀ y : Y, ℓ a x y ∈ Set.Icc (0 : ℝ) 1) :
    optimalKappa A_set ℓ T F_seq (fun _ ↦ mabMapping) ≤ 1 / Δ₀ := by
  rw [optimalKappa_def]
  refine optimalKappaOn_le (by have := hsep.1; positivity) fun t ht x q hp y ↦ ?_
  exact (mab_ratio_package hsep
    (initialSafe_subset_pessimisticSet hA₀_sub ((hF_seq t ht).trans hF₀_safe) x)
    (hF_seq t ht) hF_bdd (fun a ha ↦ hℓ a ha x) hp).1 y

/-- **Lemma 5.1 (`lem:ex:mabrelaxation`, literal pessimistic-domain `literalPessimisticKappa`)**.
-/
theorem mab_literalPessimisticKappa_le {A X Y : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {A_set A₀ : Set A} {F F_₀ : Set (A × X → ℝ)}
    {F_seq : ℕ → Set (A × X → ℝ)} {ℓ : A → X → Y → ℝ} {T : ℕ} {Δ₀ B_f : ℝ}
    (hsep : IsActionSeparatedOn F_₀ A₀ Δ₀) (hA₀_sub : A₀ ⊆ A_set)
    (hF₀_safe : F_₀ ⊆ initialSafeClass F A₀) (hF_seq : ∀ t < T, F_seq t ⊆ F_₀)
    (hF_bdd : ∀ f ∈ F_₀, ∀ u : A × X, |f u| ≤ B_f)
    (hℓ : ∀ a ∈ A_set, ∀ x : X, ∀ y : Y, ℓ a x y ∈ Set.Icc (0 : ℝ) 1) :
    literalPessimisticKappa A_set ℓ T F_seq (fun _ ↦ mabMapping) ≤ 1 / Δ₀ := by
  rw [literalPessimisticKappa_def]
  refine optimalKappaOn_le (by have := hsep.1; positivity) fun t ht x q hp y ↦ ?_
  have hp_opt := hp.mono (pessimisticSet_subset_optimisticSet (L := -B_f) fun a _ g hg ↦
    (abs_le.mp (hF_bdd g (hF_seq t ht hg) (a, x))).1)
  exact (mab_ratio_package hsep
    (initialSafe_subset_pessimisticSet hA₀_sub ((hF_seq t ht).trans hF₀_safe) x)
    (hF_seq t ht) hF_bdd (fun a ha ↦ hℓ a ha x) hp_opt).1 y

/-- **Lemma 5.1 (`lem:ex:mabrelaxation`, `stepTradeoff` at `optimalKappa`)**. -/
theorem mab_stepTradeoff_optimalKappa_le_zero {A X Y : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {A_set A₀ : Set A} {F F_₀ : Set (A × X → ℝ)}
    {F_seq : ℕ → Set (A × X → ℝ)} {ℓ : A → X → Y → ℝ} {T t : ℕ} {Δ₀ B_f : ℝ}
    {x : X} {pTilde : Measure A}
    (hsep : IsActionSeparatedOn F_₀ A₀ Δ₀) (hA₀_sub : A₀ ⊆ A_set)
    (hF₀_safe : F_₀ ⊆ initialSafeClass F A₀) (hF_seq : ∀ s < T, F_seq s ⊆ F_₀)
    (hF_bdd : ∀ f ∈ F_₀, ∀ u : A × X, |f u| ≤ B_f)
    (hℓ : ∀ a ∈ A_set, ∀ x' : X, ∀ y : Y, ℓ a x' y ∈ Set.Icc (0 : ℝ) 1)
    (ht : t < T) (hp : IsSupportedProbMeasure pTilde (optimisticSet A_set (F_seq t) x)) :
    stepTradeoff ℓ (optimalKappa A_set ℓ T F_seq (fun _ ↦ mabMapping)) pTilde
      (mabMapping pTilde (pessimisticSet A_set (F_seq t) x) (F_seq t) x) (F_seq t) x ≤ 0 := by
  rw [optimalKappa_def]
  refine stepTradeoff_optimalKappaOn_le_zero (K := 1 / Δ₀) (fun s hs x' q hq y ↦ ?_) ht hp
    fun hzero y ↦ ?_
  · exact (mab_ratio_package hsep
      (initialSafe_subset_pessimisticSet hA₀_sub ((hF_seq s hs).trans hF₀_safe) x')
      (hF_seq s hs) hF_bdd (fun a ha ↦ hℓ a ha x') hq).1 y
  · exact (mab_ratio_package hsep
      (initialSafe_subset_pessimisticSet hA₀_sub ((hF_seq t ht).trans hF₀_safe) x)
      (hF_seq t ht) hF_bdd (fun a ha ↦ hℓ a ha x) hp).2.1 hzero y

/-! ### Section 5.2: Linear Constraints, `ℓ₁`/`ℓ_∞` Duality, and Radial Scaling Mapping -/

/-- Full context-free linear constraint class `{(a, x) ↦ ⟪w, a⟫ - b | w ∈ ℝ^d}`
(`sec_examples.tex`, lines 35-37). -/
def linearConstraintClass (d : ℕ) (b : ℝ) : Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ) :=
  {f | ∃ w : EuclideanSpace ℝ (Fin d), ∀ p, f p = @inner ℝ _ _ w p.1 - b}

/-- Definitional expansion of `linearConstraintClass`. -/
theorem linearConstraintClass_def (d : ℕ) (b : ℝ) : linearConstraintClass d b =
    {f | ∃ w : EuclideanSpace ℝ (Fin d), ∀ p, f p = @inner ℝ _ _ w p.1 - b} := by rfl

/-- Membership characterization for `linearConstraintClass`. -/
@[simp] theorem mem_linearConstraintClass_iff {d : ℕ} {b : ℝ}
    {f : EuclideanSpace ℝ (Fin d) × Unit → ℝ} : f ∈ linearConstraintClass d b ↔
    ∃ w : EuclideanSpace ℝ (Fin d), ∀ p, f p = @inner ℝ _ _ w p.1 - b := by rfl

/-- Unit-ball linear constraint class `{(a, x) ↦ ⟪w, a⟫ - b | ‖w‖ ≤ 1}` (`sec_examples.tex`,
line 38). -/
def unitLinearConstraintClass (d : ℕ) (b : ℝ) : Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ) :=
  {f | ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ 1 ∧ ∀ p, f p = @inner ℝ _ _ w p.1 - b}

/-- Definitional expansion of `unitLinearConstraintClass`. -/
theorem unitLinearConstraintClass_def (d : ℕ) (b : ℝ) : unitLinearConstraintClass d b =
    {f | ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ 1 ∧ ∀ p, f p = @inner ℝ _ _ w p.1 - b} := by rfl

/-- Membership characterization for `unitLinearConstraintClass`. -/
@[simp] theorem mem_unitLinearConstraintClass_iff {d : ℕ} {b : ℝ}
    {f : EuclideanSpace ℝ (Fin d) × Unit → ℝ} : f ∈ unitLinearConstraintClass d b ↔
    ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ 1 ∧ ∀ p, f p = @inner ℝ _ _ w p.1 - b := by rfl

/-- Every function in `unitLinearConstraintClass d b` belongs to `linearConstraintClass d b`. -/
theorem unitLinearConstraintClass_subset (d : ℕ) (b : ℝ) :
    unitLinearConstraintClass d b ⊆ linearConstraintClass d b := fun _ ⟨w, _, hw⟩ ↦ ⟨w, hw⟩

/-- When `A₀` contains `{a | ‖a‖ ≤ b}` (`0 < b`), every function in
`initialSafeClass (linearConstraintClass d b) A₀` has parameter norm `‖w‖ ≤ 1`. -/
theorem initialSafeClass_linearConstraintClass_subset {d : ℕ} {b : ℝ}
    {A₀ : Set (EuclideanSpace ℝ (Fin d))} (hb : 0 < b)
    (hball : {a : EuclideanSpace ℝ (Fin d) | ‖a‖ ≤ b} ⊆ A₀) :
    initialSafeClass (linearConstraintClass d b) A₀ ⊆ unitLinearConstraintClass d b := by
  intro f hf; rw [mem_initialSafeClass_iff, mem_linearConstraintClass_iff] at hf
  obtain ⟨⟨w, hfw⟩, hsafe⟩ := hf; rw [mem_unitLinearConstraintClass_iff]; refine ⟨w, ?_, hfw⟩
  by_cases hw0 : w = 0
  · simp [hw0]
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let a : EuclideanSpace ℝ (Fin d) := (b / ‖w‖) • w
    have ha_norm : ‖a‖ ≤ b := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hb hwn), div_mul_cancel₀ b hwn.ne']
    have ha_safe := hsafe a (hball ha_norm) ()
    rw [hfw (a, ()), inner_smul_right, real_inner_self_eq_norm_sq] at ha_safe
    rw [show b / ‖w‖ * ‖w‖ ^ 2 = b * ‖w‖ by field_simp [hwn.ne']] at ha_safe; nlinarith

/-- Conversely, when `A₀ ⊆ {a | ‖a‖ ≤ b}`, every function in `unitLinearConstraintClass d b` is
safe on `A₀`. -/
theorem subset_initialSafeClass_linearConstraintClass {d : ℕ} {b : ℝ}
    {A₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hA₀ : A₀ ⊆ {a : EuclideanSpace ℝ (Fin d) | ‖a‖ ≤ b}) :
    unitLinearConstraintClass d b ⊆ initialSafeClass (linearConstraintClass d b) A₀ := by
  intro f hf; rw [mem_unitLinearConstraintClass_iff] at hf; obtain ⟨w, hw, hfw⟩ := hf
  rw [mem_initialSafeClass_iff, mem_linearConstraintClass_iff]; refine ⟨⟨w, hfw⟩, fun a ha _ ↦ ?_⟩
  rw [hfw (a, ())]
  linarith [real_inner_le_norm w a, mul_le_mul hw (hA₀ ha) (norm_nonneg a) zero_le_one]

/-- Exact characterization of `initialSafeClass (linearConstraintClass d b) A₀` when `A₀` equals
`{a | ‖a‖ ≤ b}` (`0 < b`, `sec_examples.tex`, line 38). -/
theorem initialSafeClass_linearConstraintClass_eq {d : ℕ} {b : ℝ}
    {A₀ : Set (EuclideanSpace ℝ (Fin d))} (hb : 0 < b)
    (hA₀ : A₀ = {a : EuclideanSpace ℝ (Fin d) | ‖a‖ ≤ b}) :
    initialSafeClass (linearConstraintClass d b) A₀ = unitLinearConstraintClass d b :=
  Set.Subset.antisymm (initialSafeClass_linearConstraintClass_subset hb hA₀.ge)
    (subset_initialSafeClass_linearConstraintClass hA₀.le)

/-- **Remark (`ℓ₁`/`ℓ_∞` duality, `sec_examples.tex`, lines 56-58)**: when the initial safe set is
the `ℓ₁` ball `{a : Fin d → ℝ | ∑ i, |a i| ≤ b}` (`0 < b`), the dual safe linear parameter set
`{w : Fin d → ℝ | ∀ a, (∑ i, |a i|) ≤ b → w ⬝ᵥ a ≤ b}` is the unit `ℓ_∞` ball
`{w | ∀ i, |w i| ≤ 1}`. -/
theorem l1Ball_dual_safeParams_eq_linfUnitBall (d : ℕ) {b : ℝ} (hb : 0 < b) :
    {w : Fin d → ℝ | ∀ a : Fin d → ℝ, (∑ i : Fin d, |a i|) ≤ b → w ⬝ᵥ a ≤ b} =
      {w : Fin d → ℝ | ∀ i : Fin d, |w i| ≤ 1} := by
  ext w; change (∀ a : Fin d → ℝ, (∑ i : Fin d, |a i|) ≤ b → w ⬝ᵥ a ≤ b) ↔ ∀ i : Fin d, |w i| ≤ 1
  refine ⟨fun hw i ↦ abs_le.mpr ⟨?_, ?_⟩, fun hw a ha ↦ ?_⟩
  · have ha₂ : (∑ j : Fin d, |Pi.single i (-b) j|) ≤ b := by
      rw [Fintype.sum_eq_single i (fun j hj ↦ by simp [hj])]; simp [abs_of_pos hb]
    have hle := hw (Pi.single i (-b)) ha₂; simp at hle; nlinarith
  · have ha₁ : (∑ j : Fin d, |Pi.single i b j|) ≤ b := by
      rw [Fintype.sum_eq_single i (fun j hj ↦ by simp [hj])]; simp [abs_of_pos hb]
    have hle := hw (Pi.single i b) ha₁; simp at hle; nlinarith
  · calc w ⬝ᵥ a = ∑ i : Fin d, w i * a i := rfl
      _ ≤ ∑ i : Fin d, |w i * a i| := Finset.sum_le_sum fun i _ ↦ le_abs_self _
      _ = ∑ i : Fin d, |w i| * |a i| := by simp_rw [abs_mul]
      _ ≤ ∑ i : Fin d, 1 * |a i| :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw i) (abs_nonneg _)
      _ = ∑ i : Fin d, |a i| := by simp
      _ ≤ b := ha

/-- Radial scaling factor `γ_t(aTilde) = sup {γ ∈ [0, 1] | γ • aTilde ∈ P_t}` projecting an
optimistic action toward `0` into `P_t` (`sec_examples.tex`, line 40). -/
noncomputable def scalingFactor {d : ℕ} (P_t : Set (EuclideanSpace ℝ (Fin d)))
    (aTilde : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {γ ∈ Set.Icc (0 : ℝ) 1 | γ • aTilde ∈ P_t}

/-- Definitional expansion of `scalingFactor`. -/
theorem scalingFactor_def {d : ℕ} (P_t : Set (EuclideanSpace ℝ (Fin d)))
    (aTilde : EuclideanSpace ℝ (Fin d)) :
    scalingFactor P_t aTilde = sSup {γ ∈ Set.Icc (0 : ℝ) 1 | γ • aTilde ∈ P_t} := by rfl

/-- `scalingFactor P_t aTilde` always lies in `[0, 1]`. -/
theorem scalingFactor_mem_Icc {d : ℕ} (P_t : Set (EuclideanSpace ℝ (Fin d)))
    (aTilde : EuclideanSpace ℝ (Fin d)) : scalingFactor P_t aTilde ∈ Set.Icc (0 : ℝ) 1 := by
  rw [scalingFactor_def]
  exact ⟨Real.sSup_nonneg fun _ hγ ↦ hγ.1.1, Real.sSup_le (fun _ hγ ↦ hγ.1.2) zero_le_one⟩

/-- Any `γ ∈ [0, 1]` satisfying `γ • aTilde ∈ P_t` is at most `scalingFactor P_t aTilde`. -/
theorem le_scalingFactor_of_mem {d : ℕ} {P_t : Set (EuclideanSpace ℝ (Fin d))}
    {aTilde : EuclideanSpace ℝ (Fin d)} {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hmem : γ • aTilde ∈ P_t) : γ ≤ scalingFactor P_t aTilde := by
  rw [scalingFactor_def]; exact le_csSup ⟨1, fun _ h ↦ h.1.2⟩ ⟨hγ, hmem⟩

/-- Whenever `aTilde ∈ P_t`, `scalingFactor P_t aTilde = 1`. -/
theorem scalingFactor_eq_one_of_mem {d : ℕ} {P_t : Set (EuclideanSpace ℝ (Fin d))}
    {aTilde : EuclideanSpace ℝ (Fin d)} (ha : aTilde ∈ P_t) : scalingFactor P_t aTilde = 1 :=
  le_antisymm (scalingFactor_mem_Icc P_t aTilde).2
    (le_scalingFactor_of_mem ⟨zero_le_one, le_rfl⟩ (by simpa using ha))

/-- When `0 ∈ P_t` and `P_t` is closed, `scalingFactor P_t aTilde • aTilde ∈ P_t`. -/
theorem scalingFactor_smul_mem {d : ℕ} {P_t : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ P_t) (hP : IsClosed P_t)
    (aTilde : EuclideanSpace ℝ (Fin d)) : scalingFactor P_t aTilde • aTilde ∈ P_t := by
  have hS : IsClosed {γ ∈ Set.Icc (0 : ℝ) 1 | γ • aTilde ∈ P_t} :=
    isClosed_Icc.inter (hP.preimage (continuous_id.smul continuous_const))
  exact (hS.csSup_mem ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using h0⟩ ⟨1, fun _ h ↦ h.1.2⟩).2

/-- For closed `P_t`, `scalingFactor P_t` is upper semicontinuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem upperSemicontinuous_scalingFactor {d : ℕ} {P_t : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsClosed P_t) : UpperSemicontinuous (scalingFactor P_t) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]; intro c
  rcases le_or_gt c 0 with hc0 | hc0
  · have huniv : scalingFactor P_t ⁻¹' Set.Ici c = Set.univ :=
      Set.eq_univ_of_forall fun a ↦ hc0.trans (scalingFactor_mem_Icc P_t a).1
    rw [huniv]; exact isClosed_univ
  · let K := Set.Icc c (1 : ℝ); have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
    let F : Set (K × EuclideanSpace ℝ (Fin d)) := {p | (p.1 : ℝ) • p.2 ∈ P_t}
    have himg : IsClosed (Prod.snd '' F) := isClosedMap_snd_of_compactSpace F
      (hP.preimage ((continuous_subtype_val.comp continuous_fst).smul continuous_snd))
    suffices hpre : scalingFactor P_t ⁻¹' Set.Ici c = Prod.snd '' F by rw [hpre]; exact himg
    ext a; constructor
    · intro hca; change c ≤ scalingFactor P_t a at hca; rw [scalingFactor_def] at hca
      set S : Set ℝ := {γ ∈ Set.Icc (0 : ℝ) 1 | γ • a ∈ P_t}
      by_cases hSne : S.Nonempty
      · have hS : IsClosed S :=
          isClosed_Icc.inter (hP.preimage (continuous_id.smul continuous_const))
        have hmem := hS.csSup_mem hSne ⟨1, fun _ h ↦ h.1.2⟩
        exact ⟨(⟨sSup S, hca, hmem.1.2⟩, a), hmem.2, rfl⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hSne; rw [hSne, Real.sSup_empty] at hca; linarith
    · rintro ⟨⟨⟨γ, hγK⟩, b⟩, hFb, rfl⟩
      exact hγK.1.trans (le_scalingFactor_of_mem ⟨hc0.le.trans hγK.1, hγK.2⟩ hFb)

/-- Borel measurability of `scalingFactor P_t` for closed `P_t`. -/
theorem measurable_scalingFactor {d : ℕ} {P_t : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsClosed P_t) : Measurable (scalingFactor P_t) :=
  (upperSemicontinuous_scalingFactor hP).measurable

/-- Borel measurability of `aTilde ↦ scalingFactor P_t aTilde • aTilde` for closed `P_t`. -/
theorem measurable_scalingFactor_smul {d : ℕ} {P_t : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsClosed P_t) :
    Measurable (fun aTilde : EuclideanSpace ℝ (Fin d) ↦ scalingFactor P_t aTilde • aTilde) :=
  (measurable_scalingFactor hP).smul measurable_id

/-- Pushforward distribution `M_t(pTilde, P_t)` of `aTilde ↦ scalingFactor P_t aTilde • aTilde`
(`sec_examples.tex`, Lemma 5.2). -/
noncomputable def linearScalingMapping {d : ℕ} (pTilde : Measure (EuclideanSpace ℝ (Fin d)))
    (P_t : Set (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.map (fun aTilde ↦ scalingFactor P_t aTilde • aTilde) pTilde

/-- Definitional expansion of `linearScalingMapping`. -/
theorem linearScalingMapping_def {d : ℕ} (pTilde : Measure (EuclideanSpace ℝ (Fin d)))
    (P_t : Set (EuclideanSpace ℝ (Fin d))) : linearScalingMapping pTilde P_t =
    Measure.map (fun aTilde ↦ scalingFactor P_t aTilde • aTilde) pTilde := by rfl

/-- When `0 ∈ P_t`, `P_t` is closed, and `pTilde` is a probability measure supported on `S`,
`linearScalingMapping pTilde P_t` is a probability measure supported on `P_t`. -/
theorem isSupportedProbMeasure_linearScalingMapping {d : ℕ}
    {pTilde : Measure (EuclideanSpace ℝ (Fin d))} {S P_t : Set (EuclideanSpace ℝ (Fin d))}
    (hp : IsSupportedProbMeasure pTilde S) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ P_t)
    (hP : IsClosed P_t) : IsSupportedProbMeasure (linearScalingMapping pTilde P_t) P_t :=
  isSupportedProbMeasure_map hp (measurable_scalingFactor_smul hP) hP.measurableSet
    fun a _ ↦ scalingFactor_smul_mem h0 hP a

private lemma scaling_loss_diff_le_mul_width_of_pointwise {d : ℕ} {Y : Type*}
    {D_ℓ D_a L B K : ℝ} {X_act : Set (EuclideanSpace ℝ (Fin d))}
    {F_t : Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    {ℓ : EuclideanSpace ℝ (Fin d) → Unit → Y → ℝ}
    {pTilde : Measure (EuclideanSpace ℝ (Fin d))} (y : Y)
    (hD_ℓ : 0 ≤ D_ℓ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hX_closed : IsClosed X_act) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act)
    (hX_bdd : ∀ a ∈ X_act, ‖a‖ ≤ D_a)
    (hℓ_lip : ∀ a ∈ X_act, ∀ a' ∈ X_act, |ℓ a () y - ℓ a' () y| ≤ D_ℓ * ‖a - a'‖)
    (hF_lip : ∀ f ∈ F_t, ∀ a ∈ X_act, ∀ a' ∈ X_act, |f (a, ()) - f (a', ())| ≤ L * ‖a - a'‖)
    (hF_bdd : ∀ f ∈ F_t, ∀ a ∈ X_act, |f (a, ())| ≤ B) (hF_zero : ∀ f ∈ F_t, f (0, ()) ≤ 0)
    (hp : IsSupportedProbMeasure pTilde (optimisticSet X_act F_t ()))
    (hpt : ∀ aTilde ∈ optimisticSet X_act F_t (),
      D_ℓ * D_a * (1 - scalingFactor (pessimisticSet X_act F_t ()) aTilde) ≤
        K * ProbabilityTheory.classWidth F_t
          (scalingFactor (pessimisticSet X_act F_t ()) aTilde • aTilde, ())) :
    (∫ a, ℓ a () y ∂(linearScalingMapping pTilde (pessimisticSet X_act F_t ()))) -
        (∫ a, ℓ a () y ∂pTilde) ≤
      K * ∫ a, ProbabilityTheory.classWidth F_t (a, ())
        ∂(linearScalingMapping pTilde (pessimisticSet X_act F_t ())) := by
  set P_t := pessimisticSet X_act F_t (); set p := linearScalingMapping pTilde P_t
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun a ↦ scalingFactor P_t a • a
  have hP_closed : IsClosed P_t := isClosed_pessimisticSet_of_continuousOn hX_closed fun f hf ↦
    continuousOn_of_lipschitzOn hL (hF_lip f hf)
  have h0_P : (0 : EuclideanSpace ℝ (Fin d)) ∈ P_t := mem_pessimisticSet_iff.mpr ⟨h0, hF_zero⟩
  have hφ_meas : Measurable φ := measurable_scalingFactor_smul hP_closed
  have hp_X := (isSupportedProbMeasure_linearScalingMapping hp h0_P hP_closed).mono
    (pessimisticSet_subset X_act F_t ())
  have hpTilde_X := hp.mono (optimisticSet_subset X_act F_t ())
  have hℓ_cont := continuousOn_of_lipschitzOn hD_ℓ hℓ_lip
  have hℓ_bdd : ∀ a ∈ X_act, |ℓ a () y| ≤ |ℓ 0 () y| + D_ℓ * D_a := fun a ha ↦ by
    have h1 := hℓ_lip a ha 0 h0
    have h2 : D_ℓ * ‖a - 0‖ ≤ D_ℓ * D_a := by
      rw [sub_zero]; exact mul_le_mul_of_nonneg_left (hX_bdd a ha) hD_ℓ
    linarith [abs_sub_abs_le_abs_sub (ℓ a () y) (ℓ 0 () y)]
  have hW_cont : ContinuousOn (fun a ↦ ProbabilityTheory.classWidth F_t (a, ())) X_act :=
    continuousOn_of_lipschitzOn (by positivity) (classWidth_lipschitzOn hL hF_lip hF_bdd)
  have hW_bdd : ∀ a ∈ X_act, |ProbabilityTheory.classWidth F_t (a, ())| ≤ 2 * B := fun a ha ↦ by
    rw [abs_of_nonneg (ProbabilityTheory.classWidth_nonneg F_t (a, ()))]
    exact ProbabilityTheory.classWidth_le_two_mul hB fun f hf ↦ hF_bdd f hf a ha
  have hInt_ℓ_p := integrable_of_continuousOn_bounded_supported hX_closed hp_X hℓ_cont hℓ_bdd
  have hInt_ℓ_q := integrable_of_continuousOn_bounded_supported hX_closed hpTilde_X hℓ_cont hℓ_bdd
  have hInt_W_p := integrable_of_continuousOn_bounded_supported hX_closed hp_X hW_cont hW_bdd
  have hInt_ℓ_c : Integrable (fun aTilde ↦ ℓ (φ aTilde) () y) pTilde :=
    (integrable_map_measure hInt_ℓ_p.aestronglyMeasurable hφ_meas.aemeasurable).mp hInt_ℓ_p
  have hInt_W_c :
      Integrable (fun aTilde ↦ ProbabilityTheory.classWidth F_t (φ aTilde, ())) pTilde :=
    (integrable_map_measure hInt_W_p.aestronglyMeasurable hφ_meas.aemeasurable).mp hInt_W_p
  have hp_eq : p = Measure.map φ pTilde := rfl
  rw [hp_eq, integral_map hφ_meas.aemeasurable hInt_ℓ_p.aestronglyMeasurable,
    integral_map hφ_meas.aemeasurable hInt_W_p.aestronglyMeasurable,
    ← integral_sub hInt_ℓ_c hInt_ℓ_q, ← integral_const_mul]
  refine integral_mono_ae (hInt_ℓ_c.sub hInt_ℓ_q) (hInt_W_c.const_mul _) ?_
  filter_upwards [ae_mem_of_isSupportedProbMeasure hp] with aTilde haO
  have haX := optimisticSet_subset X_act F_t () haO
  have hφX := pessimisticSet_subset X_act F_t () (scalingFactor_smul_mem h0_P hP_closed aTilde)
  set γ := scalingFactor P_t aTilde; have hγ_Icc := scalingFactor_mem_Icc P_t aTilde
  have hnorm_diff : ‖φ aTilde - aTilde‖ ≤ (1 - γ) * D_a := by
    have hsub : φ aTilde - aTilde = (γ - 1) • aTilde := by dsimp only [φ]; rw [sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith [hγ_Icc.2]), neg_sub]
    exact mul_le_mul_of_nonneg_left (hX_bdd aTilde haX) (by linarith [hγ_Icc.2])
  have hlip_step : ℓ (φ aTilde) () y - ℓ aTilde () y ≤ D_ℓ * D_a * (1 - γ) := by
    linarith [(abs_le.mp (hℓ_lip (φ aTilde) hφX aTilde haX)).2,
      mul_le_mul_of_nonneg_left hnorm_diff hD_ℓ]
  exact hlip_step.trans (hpt aTilde haO)

/-- Positive homogeneity of `classWidth` for linear constraint subclasses: for `0 ≤ γ` and
`F_t ⊆ unitLinearConstraintClass d b`,
`classWidth F_t (γ • a, ()) = γ * classWidth F_t (a, ())`. -/
theorem classWidth_linear_smul {d : ℕ} {b γ : ℝ}
    {F_t : Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    (hF : F_t ⊆ unitLinearConstraintClass d b) (hγ : 0 ≤ γ) (a : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.classWidth F_t (γ • a, ()) =
      γ * ProbabilityTheory.classWidth F_t (a, ()) := by
  have hdiff : ∀ f ∈ F_t, ∀ f' ∈ F_t,
      f (γ • a, ()) - f' (γ • a, ()) = γ * (f (a, ()) - f' (a, ())) := fun f hf f' hf' ↦ by
    obtain ⟨w, _, hfw⟩ := hF hf; obtain ⟨w', _, hf'w⟩ := hF hf'
    rw [hfw (γ • a, ()), hf'w (γ • a, ()), hfw (a, ()), hf'w (a, ()),
      inner_smul_right, inner_smul_right]; ring
  have hbdd : ∀ x : EuclideanSpace ℝ (Fin d),
      BddAbove {r : ℝ | ∃ f ∈ F_t, ∃ f' ∈ F_t, r = f (x, ()) - f' (x, ())} := fun x ↦ by
    refine ProbabilityTheory.bddAbove_diff_of_abs_le (B := ‖x‖ + |b|) fun f hf ↦ ?_
    obtain ⟨w, hw, hfw⟩ := hF hf; rw [hfw (x, ())]
    linarith [abs_real_inner_le_norm w x, mul_le_mul_of_nonneg_right hw (norm_nonneg x),
      abs_sub (inner ℝ w x) b]
  refine le_antisymm ?_ ?_
  · refine ProbabilityTheory.classWidth_le
      (mul_nonneg hγ (ProbabilityTheory.classWidth_nonneg F_t (a, ()))) fun f hf f' hf' ↦ ?_
    rw [hdiff f hf f' hf']
    exact mul_le_mul_of_nonneg_left (ProbabilityTheory.sub_le_classWidth (hbdd a) hf hf') hγ
  · rcases eq_or_lt_of_le hγ with rfl | hγ_pos
    · simp [ProbabilityTheory.classWidth_nonneg]
    · rw [← le_div_iff₀' hγ_pos]
      refine ProbabilityTheory.classWidth_le
        (div_nonneg (ProbabilityTheory.classWidth_nonneg F_t (γ • a, ())) hγ_pos.le)
        fun f hf f' hf' ↦ ?_
      rw [le_div_iff₀' hγ_pos, ← hdiff f hf f' hf']
      exact ProbabilityTheory.sub_le_classWidth (hbdd (γ • a)) hf hf'

/-- **Lemma C.1 (`lem:ap:scaling`)**: for `0 < b`, convex `X_act` containing `0`,
`F_t ⊆ unitLinearConstraintClass d b`, and `aTilde ∈ optimisticSet X_act F_t ()`,
`b / (b + classWidth F_t (aTilde, ())) ≤ scalingFactor (pessimisticSet X_act F_t ()) aTilde`. -/
theorem le_scalingFactor_pessimisticSet_linear {d : ℕ} {b : ℝ}
    {X_act : Set (EuclideanSpace ℝ (Fin d))} {F_t : Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    {aTilde : EuclideanSpace ℝ (Fin d)} (hb : 0 < b)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act) (hconv : Convex ℝ X_act)
    (hF : F_t ⊆ unitLinearConstraintClass d b) (ha : aTilde ∈ optimisticSet X_act F_t ()) :
    b / (b + ProbabilityTheory.classWidth F_t (aTilde, ())) ≤
      scalingFactor (pessimisticSet X_act F_t ()) aTilde := by
  set Δ := ProbabilityTheory.classWidth F_t (aTilde, ())
  have hΔ0 := ProbabilityTheory.classWidth_nonneg F_t (aTilde, ())
  have hden : 0 < b + Δ := by linarith
  set α := b / (b + Δ)
  have hα_Icc : α ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hb.le hden.le, (div_le_one hden).mpr (by linarith)⟩
  have haX : aTilde ∈ X_act := (mem_optimisticSet_iff.mp ha).1
  have hαX : α • aTilde ∈ X_act := by
    simpa using hconv h0 haX (sub_nonneg.mpr hα_Icc.2) hα_Icc.1 (by ring)
  have hB : ∀ g ∈ F_t, |g (aTilde, ())| ≤ ‖aTilde‖ + |b| := fun g hg ↦ by
    obtain ⟨w, hw, hgw⟩ := hF hg; rw [hgw (aTilde, ())]
    linarith [abs_real_inner_le_norm w aTilde,
      mul_le_mul_of_nonneg_right hw (norm_nonneg aTilde), abs_sub (inner ℝ w aTilde) b]
  refine le_scalingFactor_of_mem hα_Icc (mem_pessimisticSet_iff.mpr ⟨hαX, fun f hf ↦ ?_⟩)
  have hf_le := eval_le_classWidth_of_mem_optimisticSet ha hf hB
  obtain ⟨w, _, hfw⟩ := hF hf; rw [hfw (aTilde, ())] at hf_le
  rw [hfw (α • aTilde, ()), inner_smul_right]
  have hmul := mul_le_mul_of_nonneg_left (by linarith : @inner ℝ _ _ w aTilde ≤ b + Δ) hα_Icc.1
  linarith [div_mul_cancel₀ b hden.ne']

/-- **Lemma C.1 (`lem:ap:scaling`, `initialSafeClass` form)**: when `{a | ‖a‖ ≤ b} ⊆ A₀` and
`F_t ⊆ initialSafeClass (linearConstraintClass d b) A₀`, `scalingFactor` satisfies
`b / (b + classWidth F_t (aTilde, ())) ≤ scalingFactor (pessimisticSet X_act F_t ()) aTilde`. -/
theorem le_scalingFactor_pessimisticSet_initialSafe_linear {d : ℕ} {b : ℝ}
    {X_act A₀ : Set (EuclideanSpace ℝ (Fin d))}
    {F_t : Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)} {aTilde : EuclideanSpace ℝ (Fin d)}
    (hb : 0 < b) (hball : {a : EuclideanSpace ℝ (Fin d) | ‖a‖ ≤ b} ⊆ A₀)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act) (hconv : Convex ℝ X_act)
    (hF : F_t ⊆ initialSafeClass (linearConstraintClass d b) A₀)
    (ha : aTilde ∈ optimisticSet X_act F_t ()) :
    b / (b + ProbabilityTheory.classWidth F_t (aTilde, ())) ≤
      scalingFactor (pessimisticSet X_act F_t ()) aTilde :=
  le_scalingFactor_pessimisticSet_linear hb h0 hconv
    (hF.trans (initialSafeClass_linearConstraintClass_subset hb hball)) ha

/-- Core per-round expectation bound for Lemma 5.2: under Assumption 5.2 and
`F_t ⊆ unitLinearConstraintClass d b`, the expected loss difference under `linearScalingMapping`
is at most `(D_ℓ * D_a / b)` times the expected width under `linearScalingMapping`. -/
theorem linear_loss_diff_le_mul_width {d : ℕ} {Y : Type*} {b D_ℓ D_a : ℝ}
    {X_act : Set (EuclideanSpace ℝ (Fin d))} {F_t : Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    {ℓ : EuclideanSpace ℝ (Fin d) → Unit → Y → ℝ}
    {pTilde : Measure (EuclideanSpace ℝ (Fin d))} (y : Y)
    (hb : 0 < b) (hD_ℓ : 0 ≤ D_ℓ) (hD_a : 0 ≤ D_a) (hX_closed : IsClosed X_act)
    (hconv : Convex ℝ X_act) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act)
    (hX_bdd : ∀ a ∈ X_act, ‖a‖ ≤ D_a)
    (hℓ_lip : ∀ a ∈ X_act, ∀ a' ∈ X_act, |ℓ a () y - ℓ a' () y| ≤ D_ℓ * ‖a - a'‖)
    (hF : F_t ⊆ unitLinearConstraintClass d b)
    (hp : IsSupportedProbMeasure pTilde (optimisticSet X_act F_t ())) :
    (∫ a, ℓ a () y ∂(linearScalingMapping pTilde (pessimisticSet X_act F_t ()))) -
        (∫ a, ℓ a () y ∂pTilde) ≤
      (D_ℓ * D_a / b) * ∫ a, ProbabilityTheory.classWidth F_t (a, ())
        ∂(linearScalingMapping pTilde (pessimisticSet X_act F_t ())) := by
  refine scaling_loss_diff_le_mul_width_of_pointwise (L := 1) (B := D_a + b) y hD_ℓ zero_le_one
    (by positivity) hX_closed h0 hX_bdd hℓ_lip (fun f hf a _ a' _ ↦ ?_) (fun f hf a ha ↦ ?_)
    (fun f hf ↦ ?_) hp fun aTilde haO ↦ ?_
  · obtain ⟨w, hw, hfw⟩ := hF hf
    rw [hfw (a, ()), hfw (a', ()), show (@inner ℝ _ _ w a - b) - (@inner ℝ _ _ w a' - b) =
      @inner ℝ _ _ w (a - a') by rw [inner_sub_right]; ring]
    exact (abs_real_inner_le_norm w (a - a')).trans
      (mul_le_mul_of_nonneg_right hw (norm_nonneg (a - a')))
  · obtain ⟨w, hw, hfw⟩ := hF hf; rw [hfw (a, ())]
    have h1 := (abs_real_inner_le_norm w a).trans
      (by simpa using mul_le_mul hw (hX_bdd a ha) (norm_nonneg a) zero_le_one)
    obtain ⟨hlo, hhi⟩ := abs_le.mp h1; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨w, _, hfw⟩ := hF hf; rw [hfw (0, ()), inner_zero_right]; linarith
  · set P_t := pessimisticSet X_act F_t (); set γ := scalingFactor P_t aTilde
    set Δ := ProbabilityTheory.classWidth F_t (aTilde, ())
    have hγ_Icc := scalingFactor_mem_Icc P_t aTilde
    have hΔ0 := ProbabilityTheory.classWidth_nonneg F_t (aTilde, ())
    have hb_mul : b * (1 - γ) ≤ γ * Δ := by
      have h := (div_le_iff₀ (by linarith : 0 < b + Δ)).mp
        (le_scalingFactor_pessimisticSet_linear hb h0 hconv hF haO)
      nlinarith
    rw [classWidth_linear_smul hF hγ_Icc.1 aTilde]
    calc D_ℓ * D_a * (1 - γ) = (D_ℓ * D_a / b) * (b * (1 - γ)) := by field_simp [hb.ne']
      _ ≤ (D_ℓ * D_a / b) * (γ * Δ) := mul_le_mul_of_nonneg_left hb_mul (by positivity)

private lemma linear_ratio_package {d : ℕ} {Y : Type*} {b D_ℓ D_a : ℝ}
    {X_act : Set (EuclideanSpace ℝ (Fin d))} {F_t : Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    {ℓ : EuclideanSpace ℝ (Fin d) → Unit → Y → ℝ}
    {pTilde : Measure (EuclideanSpace ℝ (Fin d))}
    (hb : 0 < b) (hD_ℓ : 0 ≤ D_ℓ) (hD_a : 0 ≤ D_a) (hX_closed : IsClosed X_act)
    (hconv : Convex ℝ X_act) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act)
    (hX_bdd : ∀ a ∈ X_act, ‖a‖ ≤ D_a)
    (hℓ_lip : ∀ a ∈ X_act, ∀ a' ∈ X_act, ∀ y : Y, |ℓ a () y - ℓ a' () y| ≤ D_ℓ * ‖a - a'‖)
    (hF : F_t ⊆ unitLinearConstraintClass d b)
    (hp : IsSupportedProbMeasure pTilde (optimisticSet X_act F_t ())) :
    (∀ y : Y, ((∫ a, ℓ a () y ∂(linearScalingMapping pTilde (pessimisticSet X_act F_t ()))) -
        (∫ a, ℓ a () y ∂pTilde)) /
      (∫ a, ProbabilityTheory.classWidth F_t (a, ())
        ∂(linearScalingMapping pTilde (pessimisticSet X_act F_t ()))) ≤ D_ℓ * D_a / b) ∧
    (∫ a, ProbabilityTheory.classWidth F_t (a, ())
      ∂(linearScalingMapping pTilde (pessimisticSet X_act F_t ())) = 0 →
      ∀ y : Y, (∫ a, ℓ a () y ∂(linearScalingMapping pTilde (pessimisticSet X_act F_t ()))) -
        (∫ a, ℓ a () y ∂pTilde) ≤ 0) ∧
    (∀ κ ≥ D_ℓ * D_a / b,
      stepTradeoff ℓ κ pTilde (linearScalingMapping pTilde (pessimisticSet X_act F_t ())) F_t () ≤
        0) :=
  ratio_and_stepTradeoff_of_loss_diff_le_mul_width (K := D_ℓ * D_a / b) (by positivity)
    fun y ↦ linear_loss_diff_le_mul_width y hb hD_ℓ hD_a hX_closed hconv h0 hX_bdd
      (fun a ha a' ha' ↦ hℓ_lip a ha a' ha' y) hF hp

/-- **Lemma 5.2 (`lem:ex:linearrelaxation`, `stepTradeoff` for `κ ≥ D_ℓ * D_a / b`)**. -/
theorem linear_stepTradeoff_le_zero {d : ℕ} {Y : Type*} {b D_ℓ D_a κ : ℝ}
    {X_act : Set (EuclideanSpace ℝ (Fin d))} {F_t : Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    {ℓ : EuclideanSpace ℝ (Fin d) → Unit → Y → ℝ}
    {pTilde : Measure (EuclideanSpace ℝ (Fin d))}
    (hb : 0 < b) (hD_ℓ : 0 ≤ D_ℓ) (hD_a : 0 ≤ D_a) (hX_closed : IsClosed X_act)
    (hconv : Convex ℝ X_act) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act)
    (hX_bdd : ∀ a ∈ X_act, ‖a‖ ≤ D_a)
    (hℓ_lip : ∀ a ∈ X_act, ∀ a' ∈ X_act, ∀ y : Y, |ℓ a () y - ℓ a' () y| ≤ D_ℓ * ‖a - a'‖)
    (hF : F_t ⊆ unitLinearConstraintClass d b)
    (hp : IsSupportedProbMeasure pTilde (optimisticSet X_act F_t ())) (hκ : D_ℓ * D_a / b ≤ κ) :
    stepTradeoff ℓ κ pTilde (linearScalingMapping pTilde (pessimisticSet X_act F_t ())) F_t () ≤
      0 :=
  (linear_ratio_package hb hD_ℓ hD_a hX_closed hconv h0 hX_bdd hℓ_lip hF hp).2.2 κ hκ

/-- **Lemma 5.2 (`lem:ex:linearrelaxation`, optimistic-domain `optimalKappa`)**. -/
theorem linear_optimalKappa_le {d : ℕ} {Y : Type*} {b D_ℓ D_a : ℝ}
    {X_act : Set (EuclideanSpace ℝ (Fin d))}
    {F_seq : ℕ → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    {ℓ : EuclideanSpace ℝ (Fin d) → Unit → Y → ℝ} {T : ℕ}
    (hb : 0 < b) (hD_ℓ : 0 ≤ D_ℓ) (hD_a : 0 ≤ D_a) (hX_closed : IsClosed X_act)
    (hconv : Convex ℝ X_act) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act)
    (hX_bdd : ∀ a ∈ X_act, ‖a‖ ≤ D_a)
    (hℓ_lip : ∀ a ∈ X_act, ∀ a' ∈ X_act, ∀ y : Y, |ℓ a () y - ℓ a' () y| ≤ D_ℓ * ‖a - a'‖)
    (hF_seq : ∀ t < T, F_seq t ⊆ unitLinearConstraintClass d b) :
    optimalKappa X_act ℓ T F_seq (fun _ pTilde P_t _ _ ↦ linearScalingMapping pTilde P_t) ≤
      D_ℓ * D_a / b := by
  rw [optimalKappa_def]; refine optimalKappaOn_le (by positivity) fun t ht x pTilde hp y ↦ ?_
  cases x
  exact (linear_ratio_package hb hD_ℓ hD_a hX_closed hconv h0 hX_bdd hℓ_lip
    (hF_seq t ht) hp).1 y

/-- **Lemma 5.2 (`lem:ex:linearrelaxation`, literal pessimistic-domain
`literalPessimisticKappa`)**. -/
theorem linear_literalPessimisticKappa_le {d : ℕ} {Y : Type*} {b D_ℓ D_a : ℝ}
    {X_act : Set (EuclideanSpace ℝ (Fin d))}
    {F_seq : ℕ → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    {ℓ : EuclideanSpace ℝ (Fin d) → Unit → Y → ℝ} {T : ℕ}
    (hb : 0 < b) (hD_ℓ : 0 ≤ D_ℓ) (hD_a : 0 ≤ D_a) (hX_closed : IsClosed X_act)
    (hconv : Convex ℝ X_act) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act)
    (hX_bdd : ∀ a ∈ X_act, ‖a‖ ≤ D_a)
    (hℓ_lip : ∀ a ∈ X_act, ∀ a' ∈ X_act, ∀ y : Y, |ℓ a () y - ℓ a' () y| ≤ D_ℓ * ‖a - a'‖)
    (hF_seq : ∀ t < T, F_seq t ⊆ unitLinearConstraintClass d b) :
    literalPessimisticKappa X_act ℓ T F_seq
      (fun _ pTilde P_t _ _ ↦ linearScalingMapping pTilde P_t) ≤ D_ℓ * D_a / b := by
  rw [literalPessimisticKappa_def]
  refine optimalKappaOn_le (by positivity) fun t ht x pTilde hp y ↦ ?_
  cases x
  have hp_opt : IsSupportedProbMeasure pTilde (optimisticSet X_act (F_seq t) ()) := by
    refine hp.mono (pessimisticSet_subset_optimisticSet (L := -(D_a + b)) fun a ha g hg ↦ ?_)
    obtain ⟨w, hw, hgw⟩ := hF_seq t ht hg; rw [hgw (a, ())]
    have h1 := (abs_real_inner_le_norm w a).trans
      (by simpa using mul_le_mul hw (hX_bdd a ha) (norm_nonneg a) zero_le_one)
    linarith [(abs_le.mp h1).1]
  exact (linear_ratio_package hb hD_ℓ hD_a hX_closed hconv h0 hX_bdd hℓ_lip
    (hF_seq t ht) hp_opt).1 y

/-- **Lemma 5.2 (`lem:ex:linearrelaxation`, `stepTradeoff` at `optimalKappa`)**. -/
theorem linear_stepTradeoff_optimalKappa_le_zero {d : ℕ} {Y : Type*} {b D_ℓ D_a : ℝ}
    {X_act : Set (EuclideanSpace ℝ (Fin d))}
    {F_seq : ℕ → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    {ℓ : EuclideanSpace ℝ (Fin d) → Unit → Y → ℝ} {T t : ℕ}
    {pTilde : Measure (EuclideanSpace ℝ (Fin d))}
    (hb : 0 < b) (hD_ℓ : 0 ≤ D_ℓ) (hD_a : 0 ≤ D_a) (hX_closed : IsClosed X_act)
    (hconv : Convex ℝ X_act) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act)
    (hX_bdd : ∀ a ∈ X_act, ‖a‖ ≤ D_a)
    (hℓ_lip : ∀ a ∈ X_act, ∀ a' ∈ X_act, ∀ y : Y, |ℓ a () y - ℓ a' () y| ≤ D_ℓ * ‖a - a'‖)
    (hF_seq : ∀ s < T, F_seq s ⊆ unitLinearConstraintClass d b) (ht : t < T)
    (hp : IsSupportedProbMeasure pTilde (optimisticSet X_act (F_seq t) ())) :
    stepTradeoff ℓ
      (optimalKappa X_act ℓ T F_seq (fun _ q P_t _ _ ↦ linearScalingMapping q P_t))
      pTilde (linearScalingMapping pTilde (pessimisticSet X_act (F_seq t) ())) (F_seq t) () ≤
        0 := by
  rw [optimalKappa_def]
  refine stepTradeoff_optimalKappaOn_le_zero (K := D_ℓ * D_a / b)
    (fun s hs x' q hq y ↦ by
      cases x'
      exact (linear_ratio_package hb hD_ℓ hD_a hX_closed hconv h0 hX_bdd hℓ_lip
        (hF_seq s hs) hq).1 y) ht hp
    fun hzero y ↦ (linear_ratio_package hb hD_ℓ hD_a hX_closed hconv h0 hX_bdd hℓ_lip
      (hF_seq t ht) hp).2.1 hzero y

/-! ### Section 5.3: Generalized Linear Constraints -/

/-- Context-free generalized linear constraint class
`{(a, x) ↦ σ(⟪w, a⟫ - b) | w ∈ ℝ^d, ‖w‖ ≤ 1}` (`sec_examples.tex`, lines 63-65).

Note: for `‖w‖ ≤ 1`, `‖a‖ ≤ D_a`, and `0 ≤ b`, `⟪w, a⟫ - b ∈ [-(D_a + b), D_a + b]`. -/
def glmConstraintClass (d : ℕ) (σ : ℝ → ℝ) (b : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ) :=
  {f | ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ 1 ∧ ∀ p, f p = σ (@inner ℝ _ _ w p.1 - b)}

/-- Definitional expansion of `glmConstraintClass`. -/
theorem glmConstraintClass_def (d : ℕ) (σ : ℝ → ℝ) (b : ℝ) :
    glmConstraintClass d σ b =
      {f | ∃ w : EuclideanSpace ℝ (Fin d),
        ‖w‖ ≤ 1 ∧ ∀ p, f p = σ (@inner ℝ _ _ w p.1 - b)} := by rfl

/-- Membership characterization for `glmConstraintClass`. -/
@[simp]
theorem mem_glmConstraintClass_iff {d : ℕ} {σ : ℝ → ℝ} {b : ℝ}
    {f : EuclideanSpace ℝ (Fin d) × Unit → ℝ} :
    f ∈ glmConstraintClass d σ b ↔
      ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ 1 ∧ ∀ p, f p = σ (@inner ℝ _ _ w p.1 - b) := by rfl

private lemma inner_sub_mem_Icc {d : ℕ} {b D_a : ℝ} {w a : EuclideanSpace ℝ (Fin d)}
    (hb : 0 ≤ b) (hw : ‖w‖ ≤ 1) (ha : ‖a‖ ≤ D_a) :
    @inner ℝ _ _ w a - b ∈ Set.Icc (-(D_a + b)) (D_a + b) := by
  have h1 := abs_real_inner_le_norm w a
  have h2 : ‖w‖ * ‖a‖ ≤ 1 * D_a := mul_le_mul hw ha (norm_nonneg a) zero_le_one
  obtain ⟨hlo, hhi⟩ := abs_le.mp (h1.trans (by linarith) : |@inner ℝ _ _ w a| ≤ D_a)
  exact ⟨by linarith, by linarith⟩

/-- Mean-value difference bounds on `Set.Icc L U`: if `σ` is differentiable on `[L, U]` with
`c_low ≤ deriv σ z ≤ c_high` on `[L, U]`, then for `u, v ∈ [L, U]` with `v ≤ u`,
`c_low * (u - v) ≤ σ u - σ v ≤ c_high * (u - v)`. -/
theorem link_sub_mem_Icc_of_deriv_mem_Icc {σ : ℝ → ℝ} {L U c_low c_high u v : ℝ}
    (hσ_diff : DifferentiableOn ℝ σ (Set.Icc L U))
    (hσ_deriv : ∀ z ∈ Set.Icc L U, c_low ≤ deriv σ z ∧ deriv σ z ≤ c_high)
    (hu : u ∈ Set.Icc L U) (hv : v ∈ Set.Icc L U) (hvu : v ≤ u) :
    c_low * (u - v) ≤ σ u - σ v ∧ σ u - σ v ≤ c_high * (u - v) := by
  have hconv : Convex ℝ (Set.Icc L U) := convex_Icc L U
  have hcont := hσ_diff.continuousOn
  have hdiff_int := hσ_diff.mono interior_subset
  exact ⟨Convex.mul_sub_le_image_sub_of_le_deriv hconv hcont hdiff_int
      (fun z hz ↦ (hσ_deriv z (interior_subset hz)).1) v hv u hu hvu,
    Convex.image_sub_le_mul_sub_of_deriv_le hconv hcont hdiff_int
      (fun z hz ↦ (hσ_deriv z (interior_subset hz)).2) v hv u hu hvu⟩

/-- Lipschitz bound `|σ u - σ v| ≤ c_high * |u - v|` on `Set.Icc L U`. -/
theorem abs_link_sub_le_of_deriv_mem_Icc {σ : ℝ → ℝ} {L U c_low c_high u v : ℝ}
    (hc_low : 0 ≤ c_low) (hσ_diff : DifferentiableOn ℝ σ (Set.Icc L U))
    (hσ_deriv : ∀ z ∈ Set.Icc L U, c_low ≤ deriv σ z ∧ deriv σ z ≤ c_high)
    (hu : u ∈ Set.Icc L U) (hv : v ∈ Set.Icc L U) : |σ u - σ v| ≤ c_high * |u - v| := by
  rcases le_total v u with hvu | huv
  · obtain ⟨hlo, hhi⟩ := link_sub_mem_Icc_of_deriv_mem_Icc hσ_diff hσ_deriv hu hv hvu
    rw [abs_of_nonneg ((mul_nonneg hc_low (sub_nonneg.mpr hvu)).trans hlo),
      abs_of_nonneg (sub_nonneg.mpr hvu)]; exact hhi
  · obtain ⟨hlo, hhi⟩ := link_sub_mem_Icc_of_deriv_mem_Icc hσ_diff hσ_deriv hv hu huv
    rw [abs_sub_comm, abs_of_nonneg ((mul_nonneg hc_low (sub_nonneg.mpr huv)).trans hlo),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]; exact hhi

/-- **Lemma C.2 (`lem:ap:glmscaling`)**: for `F_t ⊆ glmConstraintClass d σ b` with `σ 0 = 0`,
`0 < c_low ≤ deriv σ z ≤ c_high` on `[-(D_a + b), D_a + b]`, and `aTilde ∈ optimisticSet`,
`b / (b + (1 / c_low) * classWidth F_t (aTilde, ())) ≤
  scalingFactor (pessimisticSet X_act F_t ()) aTilde`. -/
theorem le_scalingFactor_pessimisticSet_glm {d : ℕ} {σ : ℝ → ℝ} {b D_a c_low c_high : ℝ}
    {X_act : Set (EuclideanSpace ℝ (Fin d))} {F_t : Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    {aTilde : EuclideanSpace ℝ (Fin d)} (hb : 0 < b) (hD_a : 0 ≤ D_a) (hc_low : 0 < c_low)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act) (hconv : Convex ℝ X_act)
    (hX_bdd : ∀ a ∈ X_act, ‖a‖ ≤ D_a) (hσ0 : σ 0 = 0)
    (hσ_diff : DifferentiableOn ℝ σ (Set.Icc (-(D_a + b)) (D_a + b)))
    (hσ_deriv : ∀ z ∈ Set.Icc (-(D_a + b)) (D_a + b), c_low ≤ deriv σ z ∧ deriv σ z ≤ c_high)
    (hF : F_t ⊆ glmConstraintClass d σ b) (ha : aTilde ∈ optimisticSet X_act F_t ()) :
    b / (b + (1 / c_low) * ProbabilityTheory.classWidth F_t (aTilde, ())) ≤
      scalingFactor (pessimisticSet X_act F_t ()) aTilde := by
  set Δ := ProbabilityTheory.classWidth F_t (aTilde, ())
  have hΔ0 := ProbabilityTheory.classWidth_nonneg F_t (aTilde, ())
  have hden : 0 < b + (1 / c_low) * Δ := by positivity
  set α := b / (b + (1 / c_low) * Δ)
  have hα_Icc : α ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hb.le hden.le,
      (div_le_one hden).mpr (by linarith [show 0 ≤ (1 / c_low) * Δ by positivity])⟩
  have haX : aTilde ∈ X_act := (mem_optimisticSet_iff.mp ha).1
  have hαX : α • aTilde ∈ X_act := by
    simpa using hconv h0 haX (sub_nonneg.mpr hα_Icc.2) hα_Icc.1 (by ring)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-(D_a + b)) (D_a + b) := ⟨by linarith, by linarith⟩
  have hc_high : 0 < c_high := hc_low.trans_le ((hσ_deriv 0 h0_mem).1.trans (hσ_deriv 0 h0_mem).2)
  have hB : ∀ g ∈ F_t, |g (aTilde, ())| ≤ c_high * (D_a + b) := fun g hg ↦ by
    obtain ⟨w, hw, hgw⟩ := hF hg
    rw [hgw (aTilde, ()), ← sub_zero (σ (@inner ℝ _ _ w aTilde - b)), ← hσ0]
    have hz := inner_sub_mem_Icc hb.le hw (hX_bdd aTilde haX)
    have habs := abs_link_sub_le_of_deriv_mem_Icc hc_low.le hσ_diff hσ_deriv hz h0_mem
    rw [sub_zero] at habs; exact habs.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hz) hc_high.le)
  refine le_scalingFactor_of_mem hα_Icc (mem_pessimisticSet_iff.mpr ⟨hαX, fun f hf ↦ ?_⟩)
  have hf_le := eval_le_classWidth_of_mem_optimisticSet ha hf hB
  obtain ⟨w, hw, hfw⟩ := hF hf; rw [hfw (aTilde, ())] at hf_le
  set z := @inner ℝ _ _ w aTilde - b
  have hz_mem := inner_sub_mem_Icc hb.le hw (hX_bdd aTilde haX)
  have hcz_le : c_low * z ≤ Δ := by
    rcases le_or_gt z 0 with hz0 | hz0
    · exact (mul_nonpos_of_nonneg_of_nonpos hc_low.le hz0).trans hΔ0
    · obtain ⟨hlo, _⟩ := link_sub_mem_Icc_of_deriv_mem_Icc hσ_diff hσ_deriv hz_mem h0_mem hz0.le
      rw [hσ0, sub_zero, sub_zero] at hlo; exact hlo.trans hf_le
  have hinner_le : @inner ℝ _ _ w aTilde ≤ b + (1 / c_low) * Δ := by
    have hdiv : z ≤ (1 / c_low) * Δ := by rw [one_div_mul_eq_div, le_div_iff₀' hc_low]; exact hcz_le
    linarith [show @inner ℝ _ _ w aTilde = b + z by dsimp [z]; ring]
  have hα_inner : @inner ℝ _ _ w (α • aTilde) - b ≤ 0 := by
    rw [inner_smul_right]; have hmul := mul_le_mul_of_nonneg_left hinner_le hα_Icc.1
    linarith [div_mul_cancel₀ b hden.ne']
  have hzα_mem := inner_sub_mem_Icc hb.le hw (hX_bdd (α • aTilde) hαX)
  obtain ⟨hlo_α, _⟩ := link_sub_mem_Icc_of_deriv_mem_Icc hσ_diff hσ_deriv h0_mem hzα_mem hα_inner
  rw [hσ0, zero_sub, zero_sub] at hlo_α; rw [hfw (α • aTilde, ())]
  linarith [mul_nonneg hc_low.le (neg_nonneg.mpr hα_inner)]

/-- **Equation (`eq:ap:glmscalinglowerbound`, `sec_appendix.tex`, lines 465-472)**: for
`α ∈ [0, 1]`, `‖a‖ ≤ D_a`, and `F_t ⊆ glmConstraintClass d σ b`,
`(1 / (c_high / c_low)) * α * classWidth F_t (a, ()) ≤ classWidth F_t (α • a, ())`. -/
theorem glm_classWidth_smul_ge {d : ℕ} {σ : ℝ → ℝ} {b D_a c_low c_high α : ℝ}
    {F_t : Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)} {a : EuclideanSpace ℝ (Fin d)}
    (hb : 0 ≤ b) (hc_low : 0 < c_low) (hα : α ∈ Set.Icc (0 : ℝ) 1) (ha : ‖a‖ ≤ D_a)
    (hσ_diff : DifferentiableOn ℝ σ (Set.Icc (-(D_a + b)) (D_a + b)))
    (hσ_deriv : ∀ z ∈ Set.Icc (-(D_a + b)) (D_a + b), c_low ≤ deriv σ z ∧ deriv σ z ≤ c_high)
    (hF : F_t ⊆ glmConstraintClass d σ b) :
    (1 / (c_high / c_low)) * α * ProbabilityTheory.classWidth F_t (a, ()) ≤
      ProbabilityTheory.classWidth F_t (α • a, ()) := by
  have hD_a : 0 ≤ D_a := (norm_nonneg a).trans ha
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-(D_a + b)) (D_a + b) := ⟨by linarith, by linarith⟩
  have hc_high : 0 < c_high := hc_low.trans_le ((hσ_deriv 0 h0_mem).1.trans (hσ_deriv 0 h0_mem).2)
  set r := c_high / c_low; have hr_pos : 0 < r := div_pos hc_high hc_low
  have hαa : ‖α • a‖ ≤ D_a := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα.1]
    exact (mul_le_mul_of_nonneg_right hα.2 (norm_nonneg a)).trans (by simpa using ha)
  have hbdd_α : BddAbove
      {v : ℝ | ∃ f ∈ F_t, ∃ f' ∈ F_t, v = f (α • a, ()) - f' (α • a, ())} := by
    refine ProbabilityTheory.bddAbove_diff_of_abs_le
      (B := |σ 0| + c_high * (D_a + b)) fun f hf ↦ ?_
    obtain ⟨w, hw, hfw⟩ := hF hf; rw [hfw (α • a, ())]
    have hz := inner_sub_mem_Icc hb hw hαa
    have habs := abs_link_sub_le_of_deriv_mem_Icc hc_low.le hσ_diff hσ_deriv hz h0_mem
    rw [sub_zero] at habs
    have hmul := habs.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hz) hc_high.le)
    linarith [abs_sub_abs_le_abs_sub (σ (@inner ℝ _ _ w (α • a) - b)) (σ 0)]
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · simp [ProbabilityTheory.classWidth_nonneg]
  · have hcoef_pos : 0 < (1 / r) * α := mul_pos (one_div_pos.mpr hr_pos) hα_pos
    rw [← le_div_iff₀' hcoef_pos]
    refine ProbabilityTheory.classWidth_le
      (div_nonneg (ProbabilityTheory.classWidth_nonneg F_t (α • a, ())) hcoef_pos.le)
      fun f hf f' hf' ↦ ?_
    rw [le_div_iff₀' hcoef_pos]
    obtain ⟨w₁, hw₁, hfw₁⟩ := hF hf; obtain ⟨w₂, hw₂, hfw₂⟩ := hF hf'
    rw [hfw₁ (a, ()), hfw₂ (a, ())]
    set u₁ := @inner ℝ _ _ w₁ a - b; set u₂ := @inner ℝ _ _ w₂ a - b
    have hu₁ := inner_sub_mem_Icc hb hw₁ ha; have hu₂ := inner_sub_mem_Icc hb hw₂ ha
    rcases lt_or_ge u₁ u₂ with hlt | hge
    · obtain ⟨hlo, _⟩ := link_sub_mem_Icc_of_deriv_mem_Icc hσ_diff hσ_deriv hu₂ hu₁ hlt.le
      have hnonpos : σ u₁ - σ u₂ ≤ 0 := by linarith [mul_nonneg hc_low.le (sub_nonneg.mpr hlt.le)]
      exact (mul_nonpos_of_nonneg_of_nonpos hcoef_pos.le hnonpos).trans
        (ProbabilityTheory.classWidth_nonneg F_t (α • a, ()))
    · obtain ⟨_, hhi⟩ := link_sub_mem_Icc_of_deriv_mem_Icc hσ_diff hσ_deriv hu₁ hu₂ hge
      set v₁ := @inner ℝ _ _ w₁ (α • a) - b; set v₂ := @inner ℝ _ _ w₂ (α • a) - b
      have hv_diff : v₁ - v₂ = α * (u₁ - u₂) := by
        dsimp [v₁, v₂, u₁, u₂]; rw [inner_smul_right, inner_smul_right]; ring
      have hv_ge : v₂ ≤ v₁ := by linarith [mul_nonneg hα_pos.le (sub_nonneg.mpr hge)]
      obtain ⟨hlo_v, _⟩ := link_sub_mem_Icc_of_deriv_mem_Icc hσ_diff hσ_deriv
        (inner_sub_mem_Icc hb hw₁ hαa) (inner_sub_mem_Icc hb hw₂ hαa) hv_ge
      have hsub_w : σ v₁ - σ v₂ ≤ ProbabilityTheory.classWidth F_t (α • a, ()) := by
        rw [← hfw₁ (α • a, ()), ← hfw₂ (α • a, ())]
        exact ProbabilityTheory.sub_le_classWidth hbdd_α hf hf'
      calc
        (1 / r) * α * (σ u₁ - σ u₂)
          ≤ (1 / r) * α * (c_high * (u₁ - u₂)) := mul_le_mul_of_nonneg_left hhi hcoef_pos.le
        _ = c_low * (v₁ - v₂) := by rw [hv_diff]; dsimp [r]; field_simp [hc_low.ne', hc_high.ne']
        _ ≤ σ v₁ - σ v₂ := hlo_v
        _ ≤ ProbabilityTheory.classWidth F_t (α • a, ()) := hsub_w

/-- Core per-round expectation bound for Lemma 5.5: under Assumption 5.2, `σ 0 = 0`, derivative
bounds `0 < c_low ≤ deriv σ z ≤ c_high` on `[-(D_a + b), D_a + b]`, and
`F_t ⊆ glmConstraintClass d σ b`, the expected loss difference under `linearScalingMapping` is at
most `((c_high / c_low) * D_ℓ * D_a / (b * c_low))` times expected width. -/
theorem glm_loss_diff_le_mul_width {d : ℕ} {Y : Type*} {σ : ℝ → ℝ}
    {b D_ℓ D_a c_low c_high : ℝ} {X_act : Set (EuclideanSpace ℝ (Fin d))}
    {F_t : Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    {ℓ : EuclideanSpace ℝ (Fin d) → Unit → Y → ℝ}
    {pTilde : Measure (EuclideanSpace ℝ (Fin d))} (y : Y)
    (hb : 0 < b) (hD_ℓ : 0 ≤ D_ℓ) (hD_a : 0 ≤ D_a) (hc_low : 0 < c_low)
    (hX_closed : IsClosed X_act) (hconv : Convex ℝ X_act)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act) (hX_bdd : ∀ a ∈ X_act, ‖a‖ ≤ D_a)
    (hℓ_lip : ∀ a ∈ X_act, ∀ a' ∈ X_act, |ℓ a () y - ℓ a' () y| ≤ D_ℓ * ‖a - a'‖)
    (hσ0 : σ 0 = 0) (hσ_diff : DifferentiableOn ℝ σ (Set.Icc (-(D_a + b)) (D_a + b)))
    (hσ_deriv : ∀ z ∈ Set.Icc (-(D_a + b)) (D_a + b), c_low ≤ deriv σ z ∧ deriv σ z ≤ c_high)
    (hF : F_t ⊆ glmConstraintClass d σ b)
    (hp : IsSupportedProbMeasure pTilde (optimisticSet X_act F_t ())) :
    (∫ a, ℓ a () y ∂(linearScalingMapping pTilde (pessimisticSet X_act F_t ()))) -
        (∫ a, ℓ a () y ∂pTilde) ≤
      ((c_high / c_low) * D_ℓ * D_a / (b * c_low)) *
        ∫ a, ProbabilityTheory.classWidth F_t (a, ())
          ∂(linearScalingMapping pTilde (pessimisticSet X_act F_t ())) := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-(D_a + b)) (D_a + b) := ⟨by linarith, by linarith⟩
  have hc_high : 0 < c_high := hc_low.trans_le ((hσ_deriv 0 h0_mem).1.trans (hσ_deriv 0 h0_mem).2)
  refine scaling_loss_diff_le_mul_width_of_pointwise (L := c_high) (B := c_high * (D_a + b))
    y hD_ℓ hc_high.le (by positivity) hX_closed h0 hX_bdd hℓ_lip
    (fun f hf a ha a' ha' ↦ ?_) (fun f hf a ha ↦ ?_) (fun f hf ↦ ?_) hp fun aTilde haO ↦ ?_
  · obtain ⟨w, hw, hfw⟩ := hF hf; rw [hfw (a, ()), hfw (a', ())]
    have h1 := abs_link_sub_le_of_deriv_mem_Icc hc_low.le hσ_diff hσ_deriv
      (inner_sub_mem_Icc hb.le hw (hX_bdd a ha)) (inner_sub_mem_Icc hb.le hw (hX_bdd a' ha'))
    have h2 : |(@inner ℝ _ _ w a - b) - (@inner ℝ _ _ w a' - b)| ≤ ‖a - a'‖ := by
      rw [show (@inner ℝ _ _ w a - b) - (@inner ℝ _ _ w a' - b) =
        @inner ℝ _ _ w (a - a') by rw [inner_sub_right]; ring]
      exact (abs_real_inner_le_norm w (a - a')).trans
        (by simpa using mul_le_mul_of_nonneg_right hw (norm_nonneg (a - a')))
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hc_high.le)
  · obtain ⟨w, hw, hfw⟩ := hF hf
    rw [hfw (a, ()), ← sub_zero (σ (@inner ℝ _ _ w a - b)), ← hσ0]
    have hz := inner_sub_mem_Icc hb.le hw (hX_bdd a ha)
    have habs := abs_link_sub_le_of_deriv_mem_Icc hc_low.le hσ_diff hσ_deriv hz h0_mem
    rw [sub_zero] at habs; exact habs.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hz) hc_high.le)
  · obtain ⟨w, _, hfw⟩ := hF hf; rw [hfw (0, ()), inner_zero_right, zero_sub]
    have hnb : -b ∈ Set.Icc (-(D_a + b)) (D_a + b) := ⟨by linarith, by linarith⟩
    obtain ⟨hlo, _⟩ := link_sub_mem_Icc_of_deriv_mem_Icc hσ_diff hσ_deriv h0_mem hnb (by linarith)
    rw [hσ0, zero_sub, zero_sub, neg_neg] at hlo; linarith [mul_pos hc_low hb]
  · set r := c_high / c_low; have hr_pos : 0 < r := div_pos hc_high hc_low
    set P_t := pessimisticSet X_act F_t (); set γ := scalingFactor P_t aTilde
    set Δ := ProbabilityTheory.classWidth F_t (aTilde, ())
    have hγ_Icc := scalingFactor_mem_Icc P_t aTilde
    have hΔ0 := ProbabilityTheory.classWidth_nonneg F_t (aTilde, ())
    have hden_pos : 0 < b + (1 / c_low) * Δ := by positivity
    have hγ_lb := le_scalingFactor_pessimisticSet_glm hb hD_a hc_low h0 hconv hX_bdd hσ0 hσ_diff
      hσ_deriv hF haO
    have hb_mul : b * c_low * (1 - γ) ≤ γ * Δ := by
      have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hden_pos).mp hγ_lb) hc_low.le
      have hrw : c_low * (γ * (b + (1 / c_low) * Δ)) = b * c_low * γ + γ * Δ := by
        field_simp [hc_low.ne']
      linarith
    have hw_lb := glm_classWidth_smul_ge hb.le hc_low hγ_Icc
      (hX_bdd aTilde (optimisticSet_subset X_act F_t () haO)) hσ_diff hσ_deriv hF
    have hrw_lb : γ * Δ ≤ r * ProbabilityTheory.classWidth F_t (γ • aTilde, ()) := by
      have hmul : r * ((1 / r) * γ * Δ) ≤ r * ProbabilityTheory.classWidth F_t (γ • aTilde, ()) :=
        mul_le_mul_of_nonneg_left hw_lb hr_pos.le
      have hlhs : r * ((1 / r) * γ * Δ) = γ * Δ := by field_simp [hr_pos.ne']
      linarith
    have hbc : 0 < b * c_low := mul_pos hb hc_low
    calc
      D_ℓ * D_a * (1 - γ) = (D_ℓ * D_a / (b * c_low)) * (b * c_low * (1 - γ)) := by
        field_simp [hbc.ne']
      _ ≤ (D_ℓ * D_a / (b * c_low)) * (r * ProbabilityTheory.classWidth F_t (γ • aTilde, ())) :=
        mul_le_mul_of_nonneg_left (hb_mul.trans hrw_lb) (by positivity)
      _ = (r * D_ℓ * D_a / (b * c_low)) * ProbabilityTheory.classWidth F_t (γ • aTilde, ()) := by
        ring

private lemma glm_ratio_package {d : ℕ} {Y : Type*} {σ : ℝ → ℝ}
    {b D_ℓ D_a c_low c_high : ℝ} {X_act : Set (EuclideanSpace ℝ (Fin d))}
    {F_t : Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    {ℓ : EuclideanSpace ℝ (Fin d) → Unit → Y → ℝ}
    {pTilde : Measure (EuclideanSpace ℝ (Fin d))}
    (hb : 0 < b) (hD_ℓ : 0 ≤ D_ℓ) (hD_a : 0 ≤ D_a) (hc_low : 0 < c_low)
    (hX_closed : IsClosed X_act) (hconv : Convex ℝ X_act)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act) (hX_bdd : ∀ a ∈ X_act, ‖a‖ ≤ D_a)
    (hℓ_lip : ∀ a ∈ X_act, ∀ a' ∈ X_act, ∀ y : Y, |ℓ a () y - ℓ a' () y| ≤ D_ℓ * ‖a - a'‖)
    (hσ0 : σ 0 = 0) (hσ_diff : DifferentiableOn ℝ σ (Set.Icc (-(D_a + b)) (D_a + b)))
    (hσ_deriv : ∀ z ∈ Set.Icc (-(D_a + b)) (D_a + b), c_low ≤ deriv σ z ∧ deriv σ z ≤ c_high)
    (hF : F_t ⊆ glmConstraintClass d σ b)
    (hp : IsSupportedProbMeasure pTilde (optimisticSet X_act F_t ())) :
    (∀ y : Y, ((∫ a, ℓ a () y ∂(linearScalingMapping pTilde (pessimisticSet X_act F_t ()))) -
        (∫ a, ℓ a () y ∂pTilde)) /
      (∫ a, ProbabilityTheory.classWidth F_t (a, ())
        ∂(linearScalingMapping pTilde (pessimisticSet X_act F_t ()))) ≤
      (c_high / c_low) * D_ℓ * D_a / (b * c_low)) ∧
    (∫ a, ProbabilityTheory.classWidth F_t (a, ())
      ∂(linearScalingMapping pTilde (pessimisticSet X_act F_t ())) = 0 →
      ∀ y : Y, (∫ a, ℓ a () y ∂(linearScalingMapping pTilde (pessimisticSet X_act F_t ()))) -
        (∫ a, ℓ a () y ∂pTilde) ≤ 0) ∧
    (∀ κ ≥ (c_high / c_low) * D_ℓ * D_a / (b * c_low),
      stepTradeoff ℓ κ pTilde (linearScalingMapping pTilde (pessimisticSet X_act F_t ())) F_t () ≤
        0) := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-(D_a + b)) (D_a + b) := ⟨by linarith, by linarith⟩
  have hc_high : 0 < c_high := hc_low.trans_le ((hσ_deriv 0 h0_mem).1.trans (hσ_deriv 0 h0_mem).2)
  exact ratio_and_stepTradeoff_of_loss_diff_le_mul_width
    (K := (c_high / c_low) * D_ℓ * D_a / (b * c_low)) (by positivity)
    fun y ↦ glm_loss_diff_le_mul_width y hb hD_ℓ hD_a hc_low hX_closed hconv h0 hX_bdd
      (fun a ha a' ha' ↦ hℓ_lip a ha a' ha' y) hσ0 hσ_diff hσ_deriv hF hp

/-- **Lemma 5.5 (`lem:ex:glmrelaxation`, `stepTradeoff` for
`κ ≥ (c_high / c_low) * D_ℓ * D_a / (b * c_low)`)**. -/
theorem glm_stepTradeoff_le_zero {d : ℕ} {Y : Type*} {σ : ℝ → ℝ}
    {b D_ℓ D_a c_low c_high κ : ℝ} {X_act : Set (EuclideanSpace ℝ (Fin d))}
    {F_t : Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    {ℓ : EuclideanSpace ℝ (Fin d) → Unit → Y → ℝ}
    {pTilde : Measure (EuclideanSpace ℝ (Fin d))}
    (hb : 0 < b) (hD_ℓ : 0 ≤ D_ℓ) (hD_a : 0 ≤ D_a) (hc_low : 0 < c_low)
    (hX_closed : IsClosed X_act) (hconv : Convex ℝ X_act)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act) (hX_bdd : ∀ a ∈ X_act, ‖a‖ ≤ D_a)
    (hℓ_lip : ∀ a ∈ X_act, ∀ a' ∈ X_act, ∀ y : Y, |ℓ a () y - ℓ a' () y| ≤ D_ℓ * ‖a - a'‖)
    (hσ0 : σ 0 = 0) (hσ_diff : DifferentiableOn ℝ σ (Set.Icc (-(D_a + b)) (D_a + b)))
    (hσ_deriv : ∀ z ∈ Set.Icc (-(D_a + b)) (D_a + b), c_low ≤ deriv σ z ∧ deriv σ z ≤ c_high)
    (hF : F_t ⊆ glmConstraintClass d σ b)
    (hp : IsSupportedProbMeasure pTilde (optimisticSet X_act F_t ()))
    (hκ : (c_high / c_low) * D_ℓ * D_a / (b * c_low) ≤ κ) :
    stepTradeoff ℓ κ pTilde (linearScalingMapping pTilde (pessimisticSet X_act F_t ())) F_t () ≤
      0 :=
  (glm_ratio_package hb hD_ℓ hD_a hc_low hX_closed hconv h0 hX_bdd hℓ_lip hσ0 hσ_diff
    hσ_deriv hF hp).2.2 κ hκ

/-- **Lemma 5.5 (`lem:ex:glmrelaxation`, optimistic-domain `optimalKappa`)**. -/
theorem glm_optimalKappa_le {d : ℕ} {Y : Type*} {σ : ℝ → ℝ} {b D_ℓ D_a c_low c_high : ℝ}
    {X_act : Set (EuclideanSpace ℝ (Fin d))}
    {F_seq : ℕ → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    {ℓ : EuclideanSpace ℝ (Fin d) → Unit → Y → ℝ} {T : ℕ}
    (hb : 0 < b) (hD_ℓ : 0 ≤ D_ℓ) (hD_a : 0 ≤ D_a) (hc_low : 0 < c_low)
    (hX_closed : IsClosed X_act) (hconv : Convex ℝ X_act)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act) (hX_bdd : ∀ a ∈ X_act, ‖a‖ ≤ D_a)
    (hℓ_lip : ∀ a ∈ X_act, ∀ a' ∈ X_act, ∀ y : Y, |ℓ a () y - ℓ a' () y| ≤ D_ℓ * ‖a - a'‖)
    (hσ0 : σ 0 = 0) (hσ_diff : DifferentiableOn ℝ σ (Set.Icc (-(D_a + b)) (D_a + b)))
    (hσ_deriv : ∀ z ∈ Set.Icc (-(D_a + b)) (D_a + b), c_low ≤ deriv σ z ∧ deriv σ z ≤ c_high)
    (hF_seq : ∀ t < T, F_seq t ⊆ glmConstraintClass d σ b) :
    optimalKappa X_act ℓ T F_seq (fun _ pTilde P_t _ _ ↦ linearScalingMapping pTilde P_t) ≤
      (c_high / c_low) * D_ℓ * D_a / (b * c_low) := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-(D_a + b)) (D_a + b) := ⟨by linarith, by linarith⟩
  have hc_high : 0 < c_high := hc_low.trans_le ((hσ_deriv 0 h0_mem).1.trans (hσ_deriv 0 h0_mem).2)
  rw [optimalKappa_def]; refine optimalKappaOn_le (by positivity) fun t ht x pTilde hp y ↦ ?_
  cases x
  exact (glm_ratio_package hb hD_ℓ hD_a hc_low hX_closed hconv h0 hX_bdd hℓ_lip hσ0 hσ_diff
    hσ_deriv (hF_seq t ht) hp).1 y

/-- **Lemma 5.5 (`lem:ex:glmrelaxation`, literal pessimistic-domain
`literalPessimisticKappa`)**. -/
theorem glm_literalPessimisticKappa_le {d : ℕ} {Y : Type*} {σ : ℝ → ℝ}
    {b D_ℓ D_a c_low c_high : ℝ} {X_act : Set (EuclideanSpace ℝ (Fin d))}
    {F_seq : ℕ → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    {ℓ : EuclideanSpace ℝ (Fin d) → Unit → Y → ℝ} {T : ℕ}
    (hb : 0 < b) (hD_ℓ : 0 ≤ D_ℓ) (hD_a : 0 ≤ D_a) (hc_low : 0 < c_low)
    (hX_closed : IsClosed X_act) (hconv : Convex ℝ X_act)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act) (hX_bdd : ∀ a ∈ X_act, ‖a‖ ≤ D_a)
    (hℓ_lip : ∀ a ∈ X_act, ∀ a' ∈ X_act, ∀ y : Y, |ℓ a () y - ℓ a' () y| ≤ D_ℓ * ‖a - a'‖)
    (hσ0 : σ 0 = 0) (hσ_diff : DifferentiableOn ℝ σ (Set.Icc (-(D_a + b)) (D_a + b)))
    (hσ_deriv : ∀ z ∈ Set.Icc (-(D_a + b)) (D_a + b), c_low ≤ deriv σ z ∧ deriv σ z ≤ c_high)
    (hF_seq : ∀ t < T, F_seq t ⊆ glmConstraintClass d σ b) :
    literalPessimisticKappa X_act ℓ T F_seq
      (fun _ pTilde P_t _ _ ↦ linearScalingMapping pTilde P_t) ≤
      (c_high / c_low) * D_ℓ * D_a / (b * c_low) := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-(D_a + b)) (D_a + b) := ⟨by linarith, by linarith⟩
  have hc_high : 0 < c_high := hc_low.trans_le ((hσ_deriv 0 h0_mem).1.trans (hσ_deriv 0 h0_mem).2)
  rw [literalPessimisticKappa_def]
  refine optimalKappaOn_le (by positivity) fun t ht x pTilde hp y ↦ ?_
  cases x
  have hp_opt : IsSupportedProbMeasure pTilde (optimisticSet X_act (F_seq t) ()) := by
    refine hp.mono (pessimisticSet_subset_optimisticSet
      (L := -(c_high * (D_a + b))) fun a ha g hg ↦ ?_)
    obtain ⟨w, hw, hgw⟩ := hF_seq t ht hg; rw [hgw (a, ())]
    have hz := inner_sub_mem_Icc hb.le hw (hX_bdd a ha)
    have habs := abs_link_sub_le_of_deriv_mem_Icc hc_low.le hσ_diff hσ_deriv hz h0_mem
    rw [hσ0, sub_zero, sub_zero] at habs
    exact (abs_le.mp (habs.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hz) hc_high.le))).1
  exact (glm_ratio_package hb hD_ℓ hD_a hc_low hX_closed hconv h0 hX_bdd hℓ_lip hσ0 hσ_diff
    hσ_deriv (hF_seq t ht) hp_opt).1 y

/-- **Lemma 5.5 (`lem:ex:glmrelaxation`, `stepTradeoff` at `optimalKappa`)**. -/
theorem glm_stepTradeoff_optimalKappa_le_zero {d : ℕ} {Y : Type*} {σ : ℝ → ℝ}
    {b D_ℓ D_a c_low c_high : ℝ} {X_act : Set (EuclideanSpace ℝ (Fin d))}
    {F_seq : ℕ → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    {ℓ : EuclideanSpace ℝ (Fin d) → Unit → Y → ℝ} {T t : ℕ}
    {pTilde : Measure (EuclideanSpace ℝ (Fin d))}
    (hb : 0 < b) (hD_ℓ : 0 ≤ D_ℓ) (hD_a : 0 ≤ D_a) (hc_low : 0 < c_low)
    (hX_closed : IsClosed X_act) (hconv : Convex ℝ X_act)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act) (hX_bdd : ∀ a ∈ X_act, ‖a‖ ≤ D_a)
    (hℓ_lip : ∀ a ∈ X_act, ∀ a' ∈ X_act, ∀ y : Y, |ℓ a () y - ℓ a' () y| ≤ D_ℓ * ‖a - a'‖)
    (hσ0 : σ 0 = 0) (hσ_diff : DifferentiableOn ℝ σ (Set.Icc (-(D_a + b)) (D_a + b)))
    (hσ_deriv : ∀ z ∈ Set.Icc (-(D_a + b)) (D_a + b), c_low ≤ deriv σ z ∧ deriv σ z ≤ c_high)
    (hF_seq : ∀ s < T, F_seq s ⊆ glmConstraintClass d σ b) (ht : t < T)
    (hp : IsSupportedProbMeasure pTilde (optimisticSet X_act (F_seq t) ())) :
    stepTradeoff ℓ
      (optimalKappa X_act ℓ T F_seq (fun _ q P_t _ _ ↦ linearScalingMapping q P_t))
      pTilde (linearScalingMapping pTilde (pessimisticSet X_act (F_seq t) ())) (F_seq t) () ≤
        0 := by
  rw [optimalKappa_def]
  refine stepTradeoff_optimalKappaOn_le_zero
    (K := (c_high / c_low) * D_ℓ * D_a / (b * c_low))
    (fun s hs x' q hq y ↦ by
      cases x'
      exact (glm_ratio_package hb hD_ℓ hD_a hc_low hX_closed hconv h0 hX_bdd hℓ_lip hσ0 hσ_diff
        hσ_deriv (hF_seq s hs) hq).1 y) ht hp
    fun hzero y ↦ (glm_ratio_package hb hD_ℓ hD_a hc_low hX_closed hconv h0 hX_bdd hℓ_lip hσ0
      hσ_diff hσ_deriv (hF_seq t ht) hp).2.1 hzero y

/-- When `D_a + b ≤ 1`, derivative bounds on `[-1, 1]` directly imply Lemma 5.5 (`optimalKappa ≤
(c_high / c_low) * D_ℓ * D_a / (b * c_low)`). -/
theorem glm_optimalKappa_le_of_add_le_one {d : ℕ} {Y : Type*} {σ : ℝ → ℝ}
    {b D_ℓ D_a c_low c_high : ℝ} {X_act : Set (EuclideanSpace ℝ (Fin d))}
    {F_seq : ℕ → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)}
    {ℓ : EuclideanSpace ℝ (Fin d) → Unit → Y → ℝ} {T : ℕ}
    (hb : 0 < b) (hD_ℓ : 0 ≤ D_ℓ) (hD_a : 0 ≤ D_a) (hsum : D_a + b ≤ 1) (hc_low : 0 < c_low)
    (hX_closed : IsClosed X_act) (hconv : Convex ℝ X_act)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act) (hX_bdd : ∀ a ∈ X_act, ‖a‖ ≤ D_a)
    (hℓ_lip : ∀ a ∈ X_act, ∀ a' ∈ X_act, ∀ y : Y, |ℓ a () y - ℓ a' () y| ≤ D_ℓ * ‖a - a'‖)
    (hσ0 : σ 0 = 0) (hσ_diff : DifferentiableOn ℝ σ (Set.Icc (-1) 1))
    (hσ_deriv : ∀ z ∈ Set.Icc (-1 : ℝ) 1, c_low ≤ deriv σ z ∧ deriv σ z ≤ c_high)
    (hF_seq : ∀ t < T, F_seq t ⊆ glmConstraintClass d σ b) :
    optimalKappa X_act ℓ T F_seq (fun _ pTilde P_t _ _ ↦ linearScalingMapping pTilde P_t) ≤
      (c_high / c_low) * D_ℓ * D_a / (b * c_low) := by
  have hsub : Set.Icc (-(D_a + b)) (D_a + b) ⊆ Set.Icc (-1 : ℝ) 1 :=
    Set.Icc_subset_Icc (by linarith) hsum
  exact glm_optimalKappa_le hb hD_ℓ hD_a hc_low hX_closed hconv h0 hX_bdd hℓ_lip hσ0
    (hσ_diff.mono hsub) (fun z hz ↦ hσ_deriv z (hsub hz)) hF_seq

/-! ### Non-Degenerate Intended-Domain Witness -/

/-- Non-degenerate 2D Euclidean witness (`d = 2`) verifying that `unitLinearConstraintClass 2
(1 / 2)` on `Metric.closedBall 0 1` admits a strictly optimistic point
`aTilde ∈ optimisticSet \ pessimisticSet` with `1 / 5 ≤ scalingFactor P_t aTilde < 1`. -/
theorem exists_nontrivial_linear_scaling_witness :
    ∃ (X_act : Set (EuclideanSpace ℝ (Fin 2)))
      (F_t : Set (EuclideanSpace ℝ (Fin 2) × Unit → ℝ)) (aTilde : EuclideanSpace ℝ (Fin 2)),
      IsClosed X_act ∧ Convex ℝ X_act ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ X_act ∧
      F_t = unitLinearConstraintClass 2 (1 / 2) ∧ aTilde ∈ optimisticSet X_act F_t () ∧
      aTilde ∉ pessimisticSet X_act F_t () ∧
      (1 / 5 : ℝ) ≤ scalingFactor (pessimisticSet X_act F_t ()) aTilde ∧
      scalingFactor (pessimisticSet X_act F_t ()) aTilde < 1 := by
  let X_act : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let F_t := unitLinearConstraintClass 2 (1 / 2)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have h0_X : (0 : EuclideanSpace ℝ (Fin 2)) ∈ X_act := by simp [X_act]
  have hconv : Convex ℝ X_act := convex_closedBall 0 1
  have hclosed : IsClosed X_act := Metric.isClosed_closedBall
  let f_neg : EuclideanSpace ℝ (Fin 2) × Unit → ℝ := fun p ↦ @inner ℝ _ _ (-e₀) p.1 - (1 / 2 : ℝ)
  let f_pos : EuclideanSpace ℝ (Fin 2) × Unit → ℝ := fun p ↦ @inner ℝ _ _ e₀ p.1 - (1 / 2 : ℝ)
  have he₀_opt : e₀ ∈ optimisticSet X_act F_t () := by
    refine mem_optimisticSet_of_exists_le_zero (L := -(3 / 2 : ℝ)) (by simp [X_act, he₀_norm])
      (fun g hg ↦ ?_) ⟨f_neg, ⟨-e₀, by simp [he₀_norm], fun _ ↦ rfl⟩, ?_⟩
    · obtain ⟨w, hw, hgw⟩ := hg; rw [hgw (e₀, ())]
      have h1 := abs_real_inner_le_norm w e₀; rw [he₀_norm, mul_one] at h1
      linarith [(abs_le.mp (h1.trans hw)).1]
    · dsimp [f_neg]; rw [inner_neg_left, real_inner_self_eq_norm_sq, he₀_norm]; norm_num
  have he₀_not_pess : e₀ ∉ pessimisticSet X_act F_t () := fun hpess ↦ by
    have hle := (mem_pessimisticSet_iff.mp hpess).2 f_pos ⟨e₀, by simp [he₀_norm], fun _ ↦ rfl⟩
    dsimp [f_pos] at hle; rw [real_inner_self_eq_norm_sq, he₀_norm] at hle; norm_num at hle
  have hlb_scale := le_scalingFactor_pessimisticSet_linear (b := 1 / 2) (by norm_num) h0_X hconv
    Set.Subset.rfl he₀_opt
  have hw_le : ProbabilityTheory.classWidth F_t (e₀, ()) ≤ 2 := by
    refine ProbabilityTheory.classWidth_le (by norm_num) fun g hg g' hg' ↦ ?_
    obtain ⟨w, hw, hgw⟩ := hg; obtain ⟨w', hw', hg'w⟩ := hg'; rw [hgw (e₀, ()), hg'w (e₀, ())]
    have h1 := real_inner_le_norm w e₀; have h2 := abs_real_inner_le_norm w' e₀
    rw [he₀_norm, mul_one] at h1 h2; linarith [h1.trans hw, (abs_le.mp (h2.trans hw')).1]
  have h15 : (1 / 5 : ℝ) ≤ (1 / 2) / (1 / 2 + ProbabilityTheory.classWidth F_t (e₀, ())) := by
    have hnn := ProbabilityTheory.classWidth_nonneg F_t (e₀, ())
    rw [le_div_iff₀ (by linarith)]; linarith
  have hP_closed : IsClosed (pessimisticSet X_act F_t ()) := by
    refine isClosed_pessimisticSet_of_continuousOn hclosed fun g hg ↦ ?_
    obtain ⟨w, _, hgw⟩ := hg
    exact ((continuous_const.inner continuous_id).sub continuous_const).continuousOn.congr
      fun a _ ↦ hgw (a, ())
  have h0_P : (0 : EuclideanSpace ℝ (Fin 2)) ∈ pessimisticSet X_act F_t () := by
    refine mem_pessimisticSet_iff.mpr ⟨h0_X, fun g hg ↦ ?_⟩
    obtain ⟨w, _, hgw⟩ := hg; rw [hgw (0, ()), inner_zero_right]; norm_num
  have hlt1 : scalingFactor (pessimisticSet X_act F_t ()) e₀ < 1 := by
    refine lt_of_le_of_ne (scalingFactor_mem_Icc _ _).2 fun h1 ↦ he₀_not_pess ?_
    simpa [h1] using scalingFactor_smul_mem h0_P hP_closed e₀
  exact ⟨X_act, F_t, e₀, hclosed, hconv, h0_X, rfl, he₀_opt, he₀_not_pess,
    h15.trans hlb_scale, hlt1⟩

end Papers.arxiv_2403_04033
