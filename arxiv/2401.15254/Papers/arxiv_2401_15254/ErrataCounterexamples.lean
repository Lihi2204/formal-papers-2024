module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Guille-Escuret, Eugene Ndiaye,
   "Finite Sample Confidence Regions for Linear Regression Parameters Using Arbitrary
   Predictors", arXiv:2401.15254 (v1), https://arxiv.org/abs/2401.15254. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15254.IntendedDomainWitnesses

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Formal Source Discrepancy Counterexamples

This module constructs compiling Lean counterexamples under standard Lean axioms for two source
statement discrepancies in Guille-Escuret and Ndiaye (`arXiv:2401.15254v1`):
1. The positive-only threshold set `{k ∈ [n_te] : S_{n_te}(k, b) ≥ 1 - α}` in Eq. (9)
   (Section 4.2) can be empty when `(1 - b) ^ n_te > α`.
2. Literal pairwise conditional independence `∀ i ≠ j, (ε_i ⊥ ε_j | X_i)` in Assumption 1
   (Section 3.1) does not imply the finite-sample binomial coverage bound of Theorem 1 without
   joint conditional independence given `X_1, ..., X_n`.

## Main declarations

* `Papers.arxiv_2401_15254.erratum_eq9_empty_threshold_counterexample`: Lean counterexample
  for the positive-only threshold set in Eq. (9) of `arXiv:2401.15254v1`.
* `Papers.arxiv_2401_15254.erratum_assum1_pairwise_counterexample`: Lean counterexample
  for literal pairwise conditional independence in Assumption 1 of `arXiv:2401.15254v1`.

## Source correspondence

* `erratum_eq9_empty_threshold_counterexample` addresses Eq. (9) in Section 4.2 of
  `arXiv:2401.15254v1`.
* `erratum_assum1_pairwise_counterexample` addresses Assumption 1 in Section 3.1 of
  `arXiv:2401.15254v1`.

## Formalization Notes

* See `README.md#formalization-notes` for full mathematical explanations and repairs.
-/

@[expose] public section

namespace Papers.arxiv_2401_15254

open Finset MeasureTheory ProbabilityTheory

open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory

attribute [local instance] Classical.propDecidable

/-! ### Formal Source Discrepancy Counterexamples -/

/-- Counterexample showing that restricting the confidence threshold search to positive integers
`{1, ..., n}` yields an empty set for `n = 3`, `b = 1 / 2`, `α = 1 / 10` (making the positive-only
threshold default to `0`), as well as for `b = 0` across all `n ≥ 1` and `α ∈ (0, 1)`. -/
theorem erratum_eq9_empty_threshold_counterexample :
    {k : ℕ | 1 ≤ k ∧ k ≤ 3 ∧ 1 - (1 / 10 : ℝ) ≤ binomTail 3 k (1 / 2)} = ∅ ∧
    kThresholdPositive 3 (1 / 10) (1 / 2) = 0 ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ α : ℝ, 0 < α → α < 1 →
      {k : ℕ | 1 ≤ k ∧ k ≤ n ∧ 1 - α ≤ binomTail n k 0} = ∅) := by
  refine ⟨kThresholdPositive_empty_example, ?_, kThresholdPositive_empty_of_zero⟩
  rw [kThresholdPositive_def, kThresholdPositive_empty_example]
  simp

private lemma ennreal_eq_of_toReal_eq {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (h : a.toReal = b.toReal) : a = b := by
  rcases (ENNReal.toReal_eq_toReal_iff a b).mp h with h | ⟨_, h⟩ | ⟨h, _⟩
  · exact h
  · exact absurd h hb
  · exact absurd h ha

private lemma bool3_measure_eq (s : Set (Bool × Bool × Bool)) :
    ((1 / 8 : ℝ≥0∞) • Measure.count) s =
      (1 / 8 : ℝ≥0∞) *
        ((Finset.univ.filter (fun ω : Bool × Bool × Bool => ω ∈ s)).card : ℝ≥0∞) := by
  rw [smul_apply, smul_eq_mul, Measure.count_apply_finite s (Set.toFinite s)]
  exact congrArg (fun n : ℕ => (1 / 8 : ℝ≥0∞) * (n : ℝ≥0∞))
    (congrArg Finset.card (Finset.ext fun ω => by simp))

private lemma bool3_measureReal_eq (s : Set (Bool × Bool × Bool)) :
    ((1 / 8 : ℝ≥0∞) • Measure.count).real s =
      (1 / 8 : ℝ) *
        ((Finset.univ.filter (fun ω : Bool × Bool × Bool => ω ∈ s)).card : ℝ) := by
  rw [measureReal_def, bool3_measure_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast]; norm_num

private lemma bool3_measure_univ :
    ((1 / 8 : ℝ≥0∞) • (Measure.count : Measure (Bool × Bool × Bool))) Set.univ = 1 := by
  rw [bool3_measure_eq Set.univ, Finset.card_filter]
  simp only [one_div, Set.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool, Nat.reduceMul, smul_eq_mul, mul_one, Nat.cast_ofNat]
  rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private lemma bool3_measure_singleton (ω : Bool × Bool × Bool) :
    ((1 / 8 : ℝ≥0∞) • (Measure.count : Measure (Bool × Bool × Bool))) {ω} = 1 / 8 := by
  rw [bool3_measure_eq {ω}, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  rcases ω with ⟨u, v, w⟩; cases u <;> cases v <;> cases w <;> simp

private lemma bool3_setIntegral_eq (U : Set (Bool × Bool × Bool))
    (f : (Bool × Bool × Bool) → ℝ) :
    ∫ ω in U, f ω ∂((1 / 8 : ℝ≥0∞) • Measure.count) =
      ∑ ω : Bool × Bool × Bool, if ω ∈ U then (1 / 8 : ℝ) * f ω else 0 := by
  have hP : IsFiniteMeasure ((1 / 8 : ℝ≥0∞) • (Measure.count : Measure (Bool × Bool × Bool))) :=
    ⟨by rw [bool3_measure_univ]; exact ENNReal.one_lt_top⟩
  rw [← integral_indicator (Set.toFinite U).measurableSet, integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [measureReal_def, bool3_measure_singleton ω, smul_eq_mul]
  by_cases hω : ω ∈ U <;> simp [hω, mul_comm]

private lemma bool3_condExp_proj
    (proj : (Bool × Bool × Bool) → Bool)
    (hbal : ∀ b : Bool, (Finset.univ.filter (fun ω : Bool × Bool × Bool => proj ω = b)).card = 4)
    (Xf : (Bool × Bool × Bool) → EuclideanSpace ℝ (Fin 1))
    (hXf : ∀ ω, Xf ω = EuclideanSpace.single 0 (boolSign (proj ω)))
    (A : Set (Bool × Bool × Bool)) :
    let P : Measure (Bool × Bool × Bool) := (1 / 8 : ℝ≥0∞) • Measure.count
    let g : (Bool × Bool × Bool) → ℝ := fun ω =>
      ((Finset.univ.filter (fun ω' : Bool × Bool × Bool =>
        proj ω' = proj ω ∧ ω' ∈ A)).card : ℝ) / 4
    P⟦A | MeasurableSpace.comap Xf inferInstance⟧ =ᵐ[P] g := by
  intro P g
  have hP : IsFiniteMeasure P := ⟨by rw [bool3_measure_univ]; exact ENNReal.one_lt_top⟩
  have hXf_meas : Measurable Xf := Measurable.of_discrete
  refine (ae_eq_condExp_of_forall_setIntegral_eq hXf_meas.comap_le
    (Integrable.indicator (integrable_const (1 : ℝ)) (Set.toFinite A).measurableSet)
    (fun _ _ _ => (Integrable.of_finite : Integrable g P).integrableOn) ?_ ?_).symm
  · rintro U ⟨B, -, rfl⟩ _
    rw [bool3_setIntegral_eq, bool3_setIntegral_eq]
    simp only [g, Set.indicator_apply, Set.mem_preimage, Finset.card_filter, Nat.cast_sum,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_div]
    have hsplit :
        (∑ ω : Bool × Bool × Bool,
          if Xf ω ∈ B then (1 / 8 : ℝ) * ∑ x : Bool × Bool × Bool,
            (if proj x = proj ω ∧ x ∈ A then (1 : ℝ) else 0) / 4 else 0) =
          ∑ ω : Bool × Bool × Bool, ∑ x : Bool × Bool × Bool,
            if Xf ω ∈ B ∧ proj x = proj ω ∧ x ∈ A then (1 / 8 : ℝ) * (1 / 4 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hB : Xf ω ∈ B
      · simp only [hB, ite_true, true_and, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : proj x = proj ω ∧ x ∈ A <;> simp [hx, div_eq_mul_inv]
      · simp [hB]
    have hsplitR :
        (∑ ω : Bool × Bool × Bool,
          if Xf ω ∈ B then (1 / 8 : ℝ) * (if ω ∈ A then 1 else 0) else 0) =
          ∑ ω : Bool × Bool × Bool,
            if Xf ω ∈ B ∧ ω ∈ A then (1 / 8 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hB : Xf ω ∈ B <;> by_cases hA : ω ∈ A <;> simp [hB, hA]
    rw [hsplit, hsplitR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    by_cases hA : ω' ∈ A
    · have hsum_eq :
          (∑ ω : Bool × Bool × Bool,
            if Xf ω ∈ B ∧ proj ω' = proj ω ∧ ω' ∈ A then (1 / 8 : ℝ) * (1 / 4 : ℝ) else 0) =
            ∑ ω ∈ Finset.univ.filter (fun ω : Bool × Bool × Bool => proj ω = proj ω'),
              if Xf ω ∈ B then (1 / 8 : ℝ) * (1 / 4 : ℝ) else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hp : proj ω = proj ω'
        · have hp' : proj ω' = proj ω := hp.symm
          by_cases hB : Xf ω ∈ B
          · simp only [hA, hp', hB, and_self, ite_true]
          · simp only [hB, false_and, ite_false, ite_self]
        · have hp' : proj ω' ≠ proj ω := fun h => hp h.symm
          simp only [hp, hp', false_and, and_false, ite_false]
      rw [hsum_eq]
      by_cases hB : Xf ω' ∈ B
      · have hL : (if Xf ω' ∈ B ∧ ω' ∈ A then (1 / 8 : ℝ) else 0) = (1 / 8 : ℝ) := by
          simp [hB, hA]
        have hall : ∀ ω ∈ Finset.univ.filter (fun ω : Bool × Bool × Bool => proj ω = proj ω'),
            (if Xf ω ∈ B then (1 / 8 : ℝ) * (1 / 4 : ℝ) else 0) = (1 / 8 : ℝ) * (1 / 4 : ℝ) := by
          intro ω hω
          have hmem : Xf ω ∈ B := by
            rw [hXf, (Finset.mem_filter.mp hω).2, ← hXf]
            exact hB
          simp [hmem]
        rw [hL, Finset.sum_congr rfl hall, Finset.sum_const, hbal (proj ω'), nsmul_eq_mul]
        norm_num
      · have hL : (if Xf ω' ∈ B ∧ ω' ∈ A then (1 / 8 : ℝ) else 0) = 0 := by
          simp [hB]
        have hnone : ∀ ω ∈ Finset.univ.filter (fun ω : Bool × Bool × Bool => proj ω = proj ω'),
            (if Xf ω ∈ B then (1 / 8 : ℝ) * (1 / 4 : ℝ) else 0) = 0 := by
          intro ω hω
          have hnot : ¬ (Xf ω ∈ B) := fun hmem => by
            rw [hXf, (Finset.mem_filter.mp hω).2, ← hXf] at hmem
            exact hB hmem
          simp [hnot]
        rw [hL, Finset.sum_congr rfl hnone, Finset.sum_const_zero]
    · simp [hA]
  · let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x =>
      ((Finset.univ.filter (fun ω' : Bool × Bool × Bool =>
        proj ω' = (if x 0 = 1 then true else false) ∧ ω' ∈ A)).card : ℝ) / 4
    have hφ_meas : Measurable φ :=
      (Measurable.of_discrete : Measurable fun b : Bool =>
        ((Finset.univ.filter (fun ω' : Bool × Bool × Bool =>
          proj ω' = b ∧ ω' ∈ A)).card : ℝ) / 4).comp
        (Measurable.ite ((measurableSet_singleton (1 : ℝ)).preimage
          (PiLp.continuous_apply 2 (fun _ => ℝ) 0).measurable) measurable_const measurable_const)
    rw [show g = φ ∘ Xf from funext fun ω => by
      simp only [g, φ, Function.comp_apply, hXf]
      cases h : proj ω
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp [boolSign_false, hne]
      · simp [boolSign_true]]
    exact (hφ_meas.stronglyMeasurable.comp_measurable
      (Measurable.of_comap_le le_rfl)).aestronglyMeasurable

private lemma bool3_filter_card_real (p : (Bool × Bool × Bool) → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : ℝ) =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, if p (a, b, c) then (1 : ℝ) else 0 := by
  rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by split_ifs <;> simp

private noncomputable def bool3ProjCount
    (A : Set (Bool × Bool × Bool)) (fst : Bool) (u : Bool) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
    if (if fst then a else b) = u ∧ (a, b, c) ∈ A then 1 else 0

private lemma bool3_filter_proj_eq (A : Set (Bool × Bool × Bool)) (fst : Bool) (u : Bool)
    [DecidablePred (fun ω : Bool × Bool × Bool =>
      (if fst then ω.1 else ω.2.1) = u ∧ ω ∈ A)] :
    ((Finset.univ.filter (fun ω : Bool × Bool × Bool =>
      (if fst then ω.1 else ω.2.1) = u ∧ ω ∈ A)).card : ℝ) = bool3ProjCount A fst u := by
  rw [bool3_filter_card_real]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  by_cases h : (if fst then a else b) = u ∧ (a, b, c) ∈ A <;> simp [h]

private lemma bool3_condIndep_eval (s t : Set ℝ) (u : Bool) :
    let ε₀ : (Bool × Bool × Bool) → ℝ := fun ω => boolSign ω.2.2
    let ε₁ : (Bool × Bool × Bool) → ℝ :=
      fun ω => boolSign ω.1 * boolSign ω.2.1 * boolSign ω.2.2
    (bool3ProjCount (ε₀ ⁻¹' s ∩ ε₁ ⁻¹' t) true u / 4 =
      (bool3ProjCount (ε₀ ⁻¹' s) true u / 4) * (bool3ProjCount (ε₁ ⁻¹' t) true u / 4)) ∧
    (bool3ProjCount (ε₁ ⁻¹' s ∩ ε₀ ⁻¹' t) false u / 4 =
      (bool3ProjCount (ε₁ ⁻¹' s) false u / 4) * (bool3ProjCount (ε₀ ⁻¹' t) false u / 4)) := by
  intro ε₀ ε₁
  simp only [bool3ProjCount, Fintype.sum_bool, Set.mem_inter_iff, Set.mem_preimage, ε₀, ε₁,
    boolSign_true, boolSign_false, mul_one, mul_neg, neg_neg, ite_true]
  cases u <;> (by_cases hp1 : (1 : ℝ) ∈ s <;> by_cases hp2 : (-1 : ℝ) ∈ s <;>
    by_cases hq1 : (1 : ℝ) ∈ t <;> by_cases hq2 : (-1 : ℝ) ∈ t <;>
    simp only [hp1, hp2, hq1, hq2, Bool.true_eq_false, Bool.false_eq_true,
      and_self, and_true, and_false, ↓reduceIte] <;> norm_num)

/-- Counterexample demonstrating that pairwise conditional independence `∀ i ≠ j, (ε_i ⊥ ε_j | X_i)`
does not suffice for finite-sample coverage without joint conditional independence given
`X_1, ..., X_n`. On the 8-point uniform space `Bool × Bool × Bool` (`d = 1`, `m = 2`, `θStar = 0`,
`b = 1 / 2`), the covariates `X_0, X_1` are i.i.d. uniform `±1`, `(X_0, ε_0)` and `(X_1, ε_1)`
share the same joint law, both conditional quantile balance assumptions hold with `b = 1 / 2`,
`(ε_i ⊥ ε_j | X_i)` holds for all `i ≠ j`, and `Yhat` is a deterministic function of `(X_0, X_1)`,
yet `coverageCount ... 0 ≤ 1` everywhere while `binomTail 2 2 (1 / 2) = 1 / 4 > 0`. -/
theorem erratum_assum1_pairwise_counterexample :
    let Ω := Bool × Bool × Bool
    let P : Measure Ω := (1 / 8 : ℝ≥0∞) • Measure.count
    let X : Fin 2 → Ω → EuclideanSpace ℝ (Fin 1) := ![
      fun ω => EuclideanSpace.single 0 (boolSign ω.1),
      fun ω => EuclideanSpace.single 0 (boolSign ω.2.1)]
    let ε : Fin 2 → Ω → ℝ := ![
      fun ω => boolSign ω.2.2,
      fun ω => boolSign ω.1 * boolSign ω.2.1 * boolSign ω.2.2]
    let Y : Fin 2 → Ω → ℝ := fun i ω => linearResponse 0 (X i ω) (ε i ω)
    let Yhat : Fin 2 → Ω → ℝ := ![
      fun _ => (2 : ℝ),
      fun ω => -2 * (X 0 ω 0) * (X 1 ω 0)]
    have hP : IsProbabilityMeasure P := ⟨by exact bool3_measure_univ⟩
    have hX : ∀ i, Measurable (X i) := fun _ => Measurable.of_discrete
    have hX_vec : Measurable (fun ω i => X i ω) := measurable_pi_iff.mpr hX
    ProbabilityTheory.iIndepFun X P ∧
    P.map (fun ω => (X 0 ω, ε 0 ω)) = P.map (fun ω => (X 1 ω, ε 1 ω)) ∧
    (∀ i, ∀ᵐ x ∂(P.map (X i)), (1 / 2 : ℝ) ≤ noiseQuantileBalance (ε i) (X i) P x) ∧
    (∀ i x, (P.map (X i)) {x} ≠ 0 →
      (1 / 2 : ℝ) ≤ noiseQuantileBalance (ε i) (X i) P x) ∧
    (∀ i ω, (1 / 2 : ℝ) ≤ noiseQuantileBalance (ε i) (X i) P (X i ω)) ∧
    (∀ i, (1 / 2 : ℝ) ≤ ∫ ω, noiseQuantileBalance (ε i) (X i) P (X i ω) ∂P) ∧
    (∀ x : EuclideanSpace ℝ (Fin 1),
      condQuantileBalance
        (ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin 1))
          (rademacherBoolMeasure.map boolSign)) x = 1 / 2) ∧
    (∀ i j : Fin 2, i ≠ j → (ε i) ⟂ᵢ[X i, hX i; P] (ε j)) ∧
    ((fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P] (fun ω i => Yhat i ω)) ∧
    (P.real {ω | 2 ≤ coverageCount (fun i => X i ω) (fun i => Y i ω)
      (fun i => Yhat i ω) 0} = 0 ∧ 0 < binomTail 2 2 (1 / 2)) := by
  intro Ω P X ε Y Yhat hP hX hX_vec
  have hε : ∀ i, Measurable (ε i) := fun _ => Measurable.of_discrete
  have hY : ∀ i, Measurable (Y i) := fun _ => Measurable.of_discrete
  have hX_indep : ProbabilityTheory.iIndepFun X P := by
    rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have hneg : EuclideanSpace.single (0 : Fin 1) (-1 : ℝ) = -e₀ := by
      ext j; fin_cases j; simp [e₀]
    have h0_mem : ∀ ω : Bool × Bool × Bool, ω ∈ X 0 ⁻¹' sets 0 ↔
        (if ω.1 then e₀ ∈ sets 0 else (-e₀) ∈ sets 0) := fun ω => by
      rw [Set.mem_preimage]; cases h : ω.1 <;> simp [h, X, e₀, hneg]
    have h1_mem : ∀ ω : Bool × Bool × Bool, ω ∈ X 1 ⁻¹' sets 1 ↔
        (if ω.2.1 then e₀ ∈ sets 1 else (-e₀) ∈ sets 1) := fun ω => by
      rw [Set.mem_preimage]; cases h : ω.2.1 <;> simp [h, X, e₀, hneg]
    by_cases h0S : (0 : Fin 2) ∈ S <;> by_cases h1S : (1 : Fin 2) ∈ S
    · rw [show S = {0, 1} from Finset.ext fun i => by fin_cases i <;> simp [h0S, h1S],
        Finset.prod_pair (by decide)]
      simp only [Finset.mem_insert, Finset.mem_singleton, Set.iInter_iInter_eq_or_left,
        Set.iInter_iInter_eq_left]
      refine ennreal_eq_of_toReal_eq (measure_ne_top _ _)
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) ?_
      rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def,
        bool3_measureReal_eq, bool3_measureReal_eq, bool3_measureReal_eq,
        bool3_filter_card_real, bool3_filter_card_real, bool3_filter_card_real]
      simp only [Set.mem_inter_iff, h0_mem, h1_mem, Fintype.sum_bool]
      by_cases h0p : e₀ ∈ sets 0 <;> by_cases h0n : -e₀ ∈ sets 0 <;>
        by_cases h1p : e₀ ∈ sets 1 <;> by_cases h1n : -e₀ ∈ sets 1 <;>
        simp [h0p, h0n, h1p, h1n] <;> norm_num
    · rw [show S = {0} from Finset.ext fun i => by fin_cases i <;> simp [h0S, h1S]]; simp
    · rw [show S = {1} from Finset.ext fun i => by fin_cases i <;> simp [h0S, h1S]]; simp
    · rw [show S = ∅ from Finset.ext fun i => by fin_cases i <;> simp [h0S, h1S]]; simp
  have hmap_eq : P.map (fun ω => (X 0 ω, ε 0 ω)) = P.map (fun ω => (X 1 ω, ε 1 ω)) := by
    let τ : Ω → Ω := fun ω => (ω.2.1, ω.1, (ω.1 == (ω.2.1 == ω.2.2)))
    have hτ_inv : ∀ ω : Ω, τ (τ ω) = ω := fun ⟨u, v, w⟩ => by
      cases u <;> cases v <;> cases w <;> rfl
    have hτ_meas : Measurable τ := Measurable.of_discrete
    have hτ_mp : MeasurePreserving τ P P := ⟨hτ_meas, by
      ext s _
      rw [Measure.map_apply hτ_meas (Set.toFinite s).measurableSet,
        bool3_measure_eq, bool3_measure_eq]
      congr 2
      exact Finset.card_bij (fun ω _ => τ ω)
        (fun ω hω => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩)
        (fun ω₁ _ ω₂ _ h => by rw [← hτ_inv ω₁, ← hτ_inv ω₂, h])
        (fun ω hω => ⟨τ ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa [hτ_inv] using (Finset.mem_filter.mp hω).2⟩, hτ_inv ω⟩)⟩
    have hcomp : (fun ω => (X 1 (τ ω), ε 1 (τ ω))) = (fun ω => (X 0 ω, ε 0 ω)) := by
      ext ω
      · simp [X, τ]
      · simp only [ε, Matrix.cons_val_one, Matrix.cons_val_zero, τ]
        rcases ω with ⟨u, v, w⟩; cases u <;> cases v <;> cases w <;> norm_num
    conv_rhs => rw [← hτ_mp.map_eq]
    rw [Measure.map_map ((hX 1).prodMk (hε 1)) hτ_meas]
    exact congrArg (fun f => P.map f) hcomp.symm
  let κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin 1)) ℝ :=
    ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin 1)) (rademacherBoolMeasure.map boolSign)
  have hκ_bal : ∀ x : EuclideanSpace ℝ (Fin 1), condQuantileBalance κ x = 1 / 2 := fun x =>
    condQuantileBalance_const_eq_half_of_symmetric _ boolSign_map_neg
      (by
        rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0)]
        simp [rademacherBoolMeasure_def])
      x
  have h0_disint : P.map (fun ω => (X 0 ω, ε 0 ω)) = P.map (X 0) ⊗ₘ κ := by
    let f₀ : Bool → EuclideanSpace ℝ (Fin 1) := fun b => EuclideanSpace.single 0 (boolSign b)
    have hf₀ : Measurable f₀ := Measurable.of_discrete
    have hmap_X0 : P.map (X 0) = rademacherBoolMeasure.map f₀ := by
      ext s hs
      refine ennreal_eq_of_toReal_eq (measure_ne_top _ _) (measure_ne_top _ _) ?_
      rw [← measureReal_def, ← measureReal_def, measureReal_def, measureReal_def,
        Measure.map_apply (hX 0) hs, Measure.map_apply hf₀ hs, ← measureReal_def,
        bool3_measureReal_eq, bool3_filter_card_real]
      simp only [Set.mem_preimage, Fintype.sum_bool,
        show ∀ u v w, X 0 (u, v, w) = f₀ u from fun _ _ _ => rfl]
      by_cases ht : f₀ true ∈ s <;> by_cases hf : f₀ false ∈ s <;>
        simp [rademacherBoolMeasure_def, ht, hf, ENNReal.toReal_add] <;> norm_num
    have hmap_bool2 : P.map (fun ω : Ω => (ω.1, ω.2.2)) =
        rademacherBoolMeasure.prod rademacherBoolMeasure := by
      refine (Measure.prod_eq fun s t hs ht => ?_).symm
      refine ennreal_eq_of_toReal_eq (measure_ne_top _ _)
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) ?_
      rw [← measureReal_def, ENNReal.toReal_mul]
      change (P.map (fun ω => (ω.1, ω.2.2))).real (s ×ˢ t) =
        rademacherBoolMeasure.real s * rademacherBoolMeasure.real t
      rw [measureReal_def, Measure.map_apply Measurable.of_discrete (hs.prod ht),
        ← measureReal_def, bool3_measureReal_eq, bool3_filter_card_real,
        measureReal_def, measureReal_def]
      simp only [Set.mem_preimage, Set.mem_prod, Fintype.sum_bool]
      by_cases hst : true ∈ s <;> by_cases hsf : false ∈ s <;>
        by_cases htt : true ∈ t <;> by_cases htf : false ∈ t <;>
        simp [rademacherBoolMeasure_def, hst, hsf, htt, htf, ENNReal.toReal_add] <;> norm_num
    rw [show P.map (fun ω => (X 0 ω, ε 0 ω)) =
        (rademacherBoolMeasure.map f₀).prod (rademacherBoolMeasure.map boolSign) from by
      rw [Measure.map_prod_map rademacherBoolMeasure rademacherBoolMeasure
          hf₀ measurable_boolSign, ← hmap_bool2,
        Measure.map_map (hf₀.prodMap measurable_boolSign) Measurable.of_discrete]; rfl,
      ← hmap_X0, Measure.compProd_const]
  have h1_disint : P.map (fun ω => (X 1 ω, ε 1 ω)) = P.map (X 1) ⊗ₘ κ := by
    rw [← hmap_eq, show P.map (X 1) = P.map (X 0) from by
      rw [show X 1 = Prod.fst ∘ (fun ω => (X 1 ω, ε 1 ω)) from rfl,
        ← Measure.map_map measurable_fst ((hX 1).prodMk (hε 1)), ← hmap_eq,
        Measure.map_map measurable_fst ((hX 0).prodMk (hε 0))]; rfl, h0_disint]
  have h_cond : ∀ i, ProbabilityTheory.condDistrib (ε i) (X i) P =ᵐ[P.map (X i)] κ := fun i => by
    fin_cases i
    · exact condDistrib_ae_eq_of_measure_eq_compProd
        (hX 0).aemeasurable (hε 0).aemeasurable h0_disint
    · exact condDistrib_ae_eq_of_measure_eq_compProd
        (hX 1).aemeasurable (hε 1).aemeasurable h1_disint
  have hA2_ae : ∀ i, ∀ᵐ x ∂(P.map (X i)), (1 / 2 : ℝ) ≤ noiseQuantileBalance (ε i) (X i) P x :=
    fun i => by filter_upwards [h_cond i] with x hx; rw [noiseQuantileBalance_def,
      condQuantileBalance_def, hx, ← condQuantileBalance_def, hκ_bal x]
  have hA2_atom : ∀ i x, (P.map (X i)) {x} ≠ 0 →
      (1 / 2 : ℝ) ≤ noiseQuantileBalance (ε i) (X i) P x := fun i x hx => by
    have hae := h_cond i
    rw [Filter.EventuallyEq, ae_iff] at hae
    have hx_eq : ProbabilityTheory.condDistrib (ε i) (X i) P x = κ x := by
      by_contra hne
      exact hx (measure_mono_null (Set.singleton_subset_iff.mpr hne) hae)
    rw [noiseQuantileBalance_def, condQuantileBalance_def, hx_eq,
      ← condQuantileBalance_def, hκ_bal x]
  have hX_atom_pos : ∀ i ω, (P.map (X i)) {X i ω} ≠ 0 := fun i ω h0 => by
    rw [Measure.map_apply (hX i) (measurableSet_singleton (X i ω))] at h0
    have hle : P {ω} ≤ P (X i ⁻¹' {X i ω}) := measure_mono (Set.singleton_subset_iff.mpr rfl)
    rw [h0, nonpos_iff_eq_zero, bool3_measure_singleton ω] at hle; norm_num at hle
  have hPairCI : ∀ i j : Fin 2, i ≠ j → (ε i) ⟂ᵢ[X i, hX i; P] (ε j) := by
    let proj : Fin 2 → Ω → Bool := fun i ω => if i == 0 then ω.1 else ω.2.1
    have hbal : ∀ i b, (Finset.univ.filter (fun ω : Ω => proj i ω = b)).card = 4 := fun i b =>
      Nat.cast_injective (R := ℝ) (by
        rw [bool3_filter_card_real]; fin_cases i <;> cases b <;> simp [proj] <;> norm_num)
    have hXf : ∀ i ω, X i ω = EuclideanSpace.single 0 (boolSign (proj i ω)) :=
      fun i ω => by fin_cases i <;> rfl
    intro i j hij
    rw [ProbabilityTheory.condIndepFun_iff_condExp_inter_preimage_eq_mul (hε i) (hε j)]
    intro s t _ _
    refine (bool3_condExp_proj (proj i) (hbal i) (X i) (hXf i) (ε i ⁻¹' s ∩ ε j ⁻¹' t)).trans
      (Filter.EventuallyEq.trans ?_
        ((bool3_condExp_proj (proj i) (hbal i) (X i) (hXf i) (ε i ⁻¹' s)).mul
          (bool3_condExp_proj (proj i) (hbal i) (X i) (hXf i) (ε j ⁻¹' t))).symm)
    refine ae_of_all P fun ω => ?_
    dsimp only
    fin_cases i <;> fin_cases j <;> dsimp at hij ⊢
    · exact absurd rfl hij
    · dsimp only [proj, ε]
      rw [bool3_filter_proj_eq _ ((0 : Fin 2) == 0), bool3_filter_proj_eq _ ((0 : Fin 2) == 0),
        bool3_filter_proj_eq _ ((0 : Fin 2) == 0)]
      exact (bool3_condIndep_eval s t ω.1).1
    · dsimp only [proj, ε]
      rw [bool3_filter_proj_eq _ ((1 : Fin 2) == 0), bool3_filter_proj_eq _ ((1 : Fin 2) == 0),
        bool3_filter_proj_eq _ ((1 : Fin 2) == 0)]
      exact (bool3_condIndep_eval s t ω.2.1).2
    · exact absurd rfl hij
  let pred : (Fin 2 → EuclideanSpace ℝ (Fin 1)) → Unit → Fin 2 → ℝ :=
    fun x _ => ![2, -2 * (x 0 0) * (x 1 0)]
  have hpred : Measurable fun x : Fin 2 → EuclideanSpace ℝ (Fin 1) => pred x () :=
    measurable_pi_iff.mpr fun i => by
      fin_cases i
      · exact measurable_const
      · exact (((PiLp.continuous_apply 2 (fun _ => ℝ) 0).measurable.comp
          (measurable_pi_apply 0)).const_mul (-2)).mul
          ((PiLp.continuous_apply 2 (fun _ => ℝ) 0).measurable.comp (measurable_pi_apply 1))
  have hPredCI : (fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P] (fun ω i => Yhat i ω) :=
    (funext fun ω => funext fun i => by fin_cases i <;> rfl :
        (fun ω i => pred (fun j => X j ω) () i) = fun ω i => Yhat i ω) ▸
      condIndepFun_of_deterministic_pred hX_vec (measurable_pi_iff.mpr hY) pred () hpred
  refine ⟨hX_indep, hmap_eq, hA2_ae, hA2_atom,
    fun i ω => hA2_atom i (X i ω) (hX_atom_pos i ω),
    fun i => expectation_ge_of_ae_ge (ε i) (X i) (hX i) P
      (ae_of_ae_map (hX i).aemeasurable (hA2_ae i)),
    hκ_bal, hPairCI, hPredCI, ?_, by rw [binomTail_self]; norm_num⟩
  rw [show {ω | 2 ≤ coverageCount (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω) 0} =
      ∅ from Set.ext fun ω => by
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, coverageCount_def]
    by_contra hlt
    let S := Finset.univ.filter (fun i : Fin 2 =>
      ⟪(0 : EuclideanSpace ℝ (Fin 1)), X i ω⟫_ℝ ∈ residualInterval (Y i ω) (Yhat i ω))
    have hlt' : 2 ≤ S.card := Nat.not_lt.mp hlt
    have hmem : ∀ i : Fin 2, i ∈ S := fun i => by_contra fun hi => by
      have hle := (Finset.card_le_card (fun j hj => by
        fin_cases i <;> fin_cases j <;> simp_all :
        S ⊆ ({1 - i} : Finset (Fin 2)))).trans_eq (Finset.card_singleton _)
      exact absurd hlt' (by omega)
    have h0_ri := (Finset.mem_filter.mp (hmem 0)).2
    have h1_ri := (Finset.mem_filter.mp (hmem 1)).2
    rcases ω with ⟨u, v, w⟩
    cases u <;> cases v <;> cases w <;>
      simp [mem_residualInterval_iff, Y, linearResponse_def, ε, Yhat, X,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0_ri h1_ri <;>
      linarith,
    measureReal_empty]

end Papers.arxiv_2401_15254
