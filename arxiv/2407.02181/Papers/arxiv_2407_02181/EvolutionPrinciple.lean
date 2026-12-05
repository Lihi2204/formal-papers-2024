module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Giordano, "A mathematical definition
   of complex adaptive system as interaction space", arXiv:2407.02181 (v1),
   https://arxiv.org/abs/2407.02181. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2407_02181.InteractionSpace

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Unification, Diversification, and the Generalized Evolution Principle

This module formalizes unification and diversification forces, the Generalized Evolution Principle
(CAS adaptation and emergent patterns), special-case reductions to Shannon entropy maximization
and expected-cost minimization, unattained emergent patterns, and the spring-clock vs. wound-clock
example from Paolo Giordano, *A mathematical definition of complex adaptive system as interaction
space* (`arXiv:2407.02181v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_02181.unificationForce`, `Papers.arxiv_2407_02181.unificationForceReal`:
  expected-cost unification forces in `EReal` (general measurable nonnegative costs) and `ℝ`
  (integrable and finite-population specializations).
- `Papers.arxiv_2407_02181.diversificationForce`,
  `Papers.arxiv_2407_02181.diversificationForceReal`: base-2 Shannon entropy diversification
  forces in `ℝ≥0∞` and `ℝ`, together with finite-sum and independent-product additivity laws.
- `Papers.arxiv_2407_02181.InteractionSpace.IsBetterAdapted`,
  `Papers.arxiv_2407_02181.InteractionSpace.IsEmergentPattern`: the Generalized Evolution
  Principle (CAS adaptation between times `s` and `t`, and global emergent patterns).
- `Papers.arxiv_2407_02181.InteractionSpace.isEmergentPattern_iff_of_const_cost`,
  `Papers.arxiv_2407_02181.InteractionSpace.isEmergentPattern_iff_of_dirac_diversification`:
  reductions to entropy maximization and expected-cost minimization.
- `Papers.arxiv_2407_02181.exists_unattained_emergent_pattern_and_better_adapted`,
  `Papers.arxiv_2407_02181.springClock_not_isBetterAdapted_and_woundClock_isBetterAdapted`:
  intended-domain witnesses for unattained emergent patterns and non-adaptive vs. adaptive clocks.

## Source correspondence

- `IS_cas.tex` (`arXiv:2407.02181v1`), Section 3:
  `unificationForce`, `unificationForceReal`, `unificationForceReal_eq_neg_sum`,
  `diversificationForce`, `diversificationForceReal`, `diversificationForceReal_prod`.
- `IS_cas.tex` (`arXiv:2407.02181v1`), Section 5:
  `InteractionSpace.IsBetterAdapted`, `InteractionSpace.IsEmergentPattern`,
  `InteractionSpace.isEmergentPattern_iff_of_const_cost`,
  `InteractionSpace.isEmergentPattern_iff_of_dirac_diversification`,
  `exists_unattained_emergent_pattern_and_better_adapted`,
  `springClock_not_isBetterAdapted_and_woundClock_isBetterAdapted`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_02181

open MeasureTheory InformationTheory
open scoped ENNReal NNReal

/-! ### Unification and diversification forces -/

/-- Expected nonnegative unification cost `E_P[C] = \int^- e, C(e)\, dP(e) ∈ ℝ≥0∞`. -/
noncomputable def expectedCostENNReal {α : Type*} [MeasurableSpace α]
    (P : ProbabilityMeasure α) (C : α → ℝ) : ℝ≥0∞ :=
  ∫⁻ e, ENNReal.ofReal (C e) ∂(P : Measure α)

lemma expectedCostENNReal_def {α : Type*} [MeasurableSpace α]
    (P : ProbabilityMeasure α) (C : α → ℝ) :
    expectedCostENNReal P C = ∫⁻ e, ENNReal.ofReal (C e) ∂(P : Measure α) := by rfl

/-- Unification force `U_P = -E_P[C] ∈ EReal`, well-defined without integrability truncation for
all measurable nonnegative cost functions `C : α → ℝ`. -/
noncomputable def unificationForce {α : Type*} [MeasurableSpace α]
    (P : ProbabilityMeasure α) (C : α → ℝ) : EReal :=
  -(expectedCostENNReal P C : EReal)

lemma unificationForce_def {α : Type*} [MeasurableSpace α]
    (P : ProbabilityMeasure α) (C : α → ℝ) :
    unificationForce P C = -(expectedCostENNReal P C : EReal) := by rfl

@[simp]
lemma le_unificationForce_iff {α : Type*} [MeasurableSpace α]
    (P₁ P₂ : ProbabilityMeasure α) (C₁ C₂ : α → ℝ) :
    unificationForce P₁ C₁ ≤ unificationForce P₂ C₂ ↔
      expectedCostENNReal P₂ C₂ ≤ expectedCostENNReal P₁ C₁ := by
  simp [unificationForce]

/-- Real-valued unification force `U_P = -\int C\, dP ∈ ℝ` for integrable cost functions. -/
noncomputable def unificationForceReal {α : Type*} [MeasurableSpace α]
    (P : ProbabilityMeasure α) (C : α → ℝ) : ℝ :=
  -∫ e, C e ∂(P : Measure α)

lemma unificationForceReal_def {α : Type*} [MeasurableSpace α]
    (P : ProbabilityMeasure α) (C : α → ℝ) :
    unificationForceReal P C = -∫ e, C e ∂(P : Measure α) := by rfl

/-- For an integrable nonnegative cost function `C`, the `EReal` unification force coincides
with the coercion of `unificationForceReal`. -/
theorem unificationForce_eq_coe_unificationForceReal {α : Type*} [MeasurableSpace α]
    (P : ProbabilityMeasure α) {C : α → ℝ} (hC_nonneg : ∀ e, 0 ≤ C e)
    (hC_int : Integrable C (P : Measure α)) :
    unificationForce P C = (unificationForceReal P C : EReal) := by
  rw [unificationForce_def, unificationForceReal_def, expectedCostENNReal_def,
    ← ofReal_integral_eq_lintegral_ofReal hC_int (Filter.Eventually.of_forall hC_nonneg)]
  have h_int_nonneg : 0 ≤ ∫ e, C e ∂(P : Measure α) :=
    integral_nonneg hC_nonneg
  rw [EReal.coe_ennreal_ofReal, max_eq_left h_int_nonneg, EReal.coe_neg]

/-- Finite-population formula `U_P(y) = -\sum_{e ∈ P} P(e) \cdot C(e)` for real unification
forces. -/
theorem unificationForceReal_eq_neg_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : ProbabilityMeasure α) (C : α → ℝ) :
    unificationForceReal P C = -∑ e : α, (P : Measure α).real {e} * C e := by
  rw [unificationForceReal_def, integral_fintype Integrable.of_finite]
  simp [smul_eq_mul]

/-- Finite-population `EReal` unification force equals the real unification force. -/
theorem unificationForce_eq_coe_of_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : ProbabilityMeasure α) {C : α → ℝ}
    (hC_nonneg : ∀ e, 0 ≤ C e) :
    unificationForce P C = (unificationForceReal P C : EReal) :=
  unificationForce_eq_coe_unificationForceReal P hC_nonneg Integrable.of_finite

/-- Base-2 discrete Shannon entropy diversification force `D_{I_P}(Q) = H_2(Q) ∈ ℝ≥0∞`. -/
noncomputable def diversificationForce {β : Type*} [MeasurableSpace β]
    (Q : ProbabilityMeasure β) : ℝ≥0∞ :=
  shannonEntropy (Q : Measure β) / ENNReal.ofReal (Real.log 2)

lemma diversificationForce_def {β : Type*} [MeasurableSpace β]
    (Q : ProbabilityMeasure β) :
    diversificationForce Q = shannonEntropy (Q : Measure β) / ENNReal.ofReal (Real.log 2) := by rfl

/-- Finite-interaction base-2 diversification force
`D_{I_P}(Q) = -\sum_{i ∈ I_P} Q(i) \log_2 Q(i) ∈ ℝ`. -/
noncomputable def diversificationForceReal {β : Type*} [Fintype β] [MeasurableSpace β]
    (Q : ProbabilityMeasure β) : ℝ :=
  -∑ i : β, (Q : Measure β).real {i} * Real.logb 2 ((Q : Measure β).real {i})

lemma diversificationForceReal_def {β : Type*} [Fintype β] [MeasurableSpace β]
    (Q : ProbabilityMeasure β) :
    diversificationForceReal Q =
      -∑ i : β, (Q : Measure β).real {i} * Real.logb 2 ((Q : Measure β).real {i}) := by rfl

/-- Finite base-2 diversification force equals `shannonEntropyReal` divided by `Real.log 2`. -/
theorem diversificationForceReal_eq_shannonEntropyReal_div_log_two
    {β : Type*} [Fintype β] [MeasurableSpace β] (Q : ProbabilityMeasure β) :
    diversificationForceReal Q = shannonEntropyReal (Q : Measure β) / Real.log 2 := by
  rw [diversificationForceReal_def, shannonEntropyReal_def, Finset.sum_div,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.logb, Real.negMulLog]
  ring

/-- Nonnegativity of the finite base-2 diversification force. -/
theorem diversificationForceReal_nonneg {β : Type*} [Fintype β] [MeasurableSpace β]
    (Q : ProbabilityMeasure β) : 0 ≤ diversificationForceReal Q := by
  rw [diversificationForceReal_eq_shannonEntropyReal_div_log_two]
  exact div_nonneg (shannonEntropyReal_nonneg (Q : Measure β)) (Real.log_nonneg (by norm_num))

/-- Bridge between `diversificationForce` in `ℝ≥0∞` and `diversificationForceReal` in `ℝ` for
finite adaptive interaction families. -/
theorem diversificationForce_eq_ofReal_diversificationForceReal
    {β : Type*} [Fintype β] [MeasurableSpace β] (Q : ProbabilityMeasure β) :
    diversificationForce Q = ENNReal.ofReal (diversificationForceReal Q) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [diversificationForce_def, diversificationForceReal_eq_shannonEntropyReal_div_log_two,
    shannonEntropy_eq_ofReal_shannonEntropyReal (Q : Measure β),
    ENNReal.ofReal_div_of_pos hlog2]

/-- Monotonicity equivalence between `diversificationForce` and `diversificationForceReal` on
finite adaptive interaction families. -/
theorem diversificationForce_le_iff_real {β : Type*} [Fintype β] [MeasurableSpace β]
    (Q₁ Q₂ : ProbabilityMeasure β) :
    diversificationForce Q₁ ≤ diversificationForce Q₂ ↔
      diversificationForceReal Q₁ ≤ diversificationForceReal Q₂ := by
  rw [diversificationForce_eq_ofReal_diversificationForceReal,
    diversificationForce_eq_ofReal_diversificationForceReal,
    ENNReal.ofReal_le_ofReal_iff (diversificationForceReal_nonneg Q₂)]

/-- Upper bound `D_{I_P}(Q) ≤ \log_2 |I_P|` on finite adaptive interaction families. -/
theorem diversificationForceReal_le_logb_card {β : Type*} [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (Q : ProbabilityMeasure β) :
    diversificationForceReal Q ≤ Real.logb 2 (Fintype.card β) := by
  rw [diversificationForceReal_eq_shannonEntropyReal_div_log_two, Real.logb]
  exact div_le_div_of_nonneg_right (shannonEntropyReal_le_log_card (Q : Measure β))
    (Real.log_nonneg (by norm_num))

/-- Diversification force of a Dirac probability measure vanishes. -/
@[simp]
theorem diversificationForce_dirac {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    (b : β) :
    diversificationForce (Measure.dirac b).toProbabilityMeasure = 0 := by
  simp [diversificationForce_def, shannonEntropy_dirac]

/-- Additivity of base-2 diversification forces for independent interaction families `J` and `K`
equipped with the product probability distribution `Q_J ⊗ Q_K`. -/
theorem diversificationForceReal_prod {J K : Type*} [Fintype J] [Fintype K]
    [MeasurableSpace J] [MeasurableSpace K] [MeasurableSingletonClass J]
    [MeasurableSingletonClass K] (QJ : ProbabilityMeasure J) (QK : ProbabilityMeasure K) :
    diversificationForceReal ((QJ : Measure J).prod (QK : Measure K)).toProbabilityMeasure =
      diversificationForceReal QJ + diversificationForceReal QK := by
  have hsumJ : ∑ j : J, (QJ : Measure J).real {j} = 1 := by
    have h : ∫ _ : J, (1 : ℝ) ∂(QJ : Measure J) = 1 := by simp
    rw [integral_fintype Integrable.of_finite] at h
    simpa using h
  have hsumK : ∑ k : K, (QK : Measure K).real {k} = 1 := by
    have h : ∫ _ : K, (1 : ℝ) ∂(QK : Measure K) = 1 := by simp
    rw [integral_fintype Integrable.of_finite] at h
    simpa using h
  rw [diversificationForceReal_eq_shannonEntropyReal_div_log_two,
    diversificationForceReal_eq_shannonEntropyReal_div_log_two,
    diversificationForceReal_eq_shannonEntropyReal_div_log_two, ← add_div]
  congr 1
  simp only [Measure.coe_toProbabilityMeasure]
  rw [shannonEntropyReal_def, shannonEntropyReal_def, shannonEntropyReal_def,
    Fintype.sum_prod_type]
  have hterm : ∀ j : J, ∀ k : K,
      Real.negMulLog (((QJ : Measure J).prod (QK : Measure K)).real {(j, k)}) =
        (QK : Measure K).real {k} * Real.negMulLog ((QJ : Measure J).real {j}) +
          (QJ : Measure J).real {j} * Real.negMulLog ((QK : Measure K).real {k}) := by
    intro j k
    have hprod : ((QJ : Measure J).prod (QK : Measure K)).real {(j, k)} =
        (QJ : Measure J).real {j} * (QK : Measure K).real {k} := by
      have hset : ({(j, k)} : Set (J × K)) = ({j} : Set J) ×ˢ ({k} : Set K) := by
        ext ⟨a, b⟩
        simp [Prod.ext_iff]
      rw [hset, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def]
    rw [hprod, Real.negMulLog_mul]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hsumK, one_mul, ← Finset.sum_mul, hsumJ, one_mul]

/-- Additivity of `ℝ≥0∞`-valued base-2 diversification forces for independent finite interaction
families `J` and `K` equipped with the product probability distribution `Q_J ⊗ Q_K`. -/
theorem diversificationForce_prod {J K : Type*} [Finite J] [Finite K]
    [MeasurableSpace J] [MeasurableSpace K] [MeasurableSingletonClass J]
    [MeasurableSingletonClass K] (QJ : ProbabilityMeasure J) (QK : ProbabilityMeasure K) :
    diversificationForce ((QJ : Measure J).prod (QK : Measure K)).toProbabilityMeasure =
      diversificationForce QJ + diversificationForce QK := by
  cases nonempty_fintype J
  cases nonempty_fintype K
  rw [diversificationForce_eq_ofReal_diversificationForceReal,
    diversificationForce_eq_ofReal_diversificationForceReal,
    diversificationForce_eq_ofReal_diversificationForceReal,
    diversificationForceReal_prod,
    ENNReal.ofReal_add (diversificationForceReal_nonneg QJ) (diversificationForceReal_nonneg QK)]

/-! ### Generalized Evolution Principle (CAS) and Emergent Patterns -/

namespace InteractionSpace

variable {E I : Type*} [MeasurableSpace E] [MeasurableSpace I]
  (IS : InteractionSpace E I)

/-- Generalized Evolution Principle (CAS): in sample `ω ∈ Ω` at time `t`, population `P ⊆ E`
is better adapted than at time `s` with respect to adaptive interactions `I_P`, cost-averaging
probabilities `P_prob`, unification costs `C_cost`, and diversification probabilities `Q_prob`
in the global trajectory space `M`. -/
def IsBetterAdapted {Ω : Type*} [MeasurableSpace Ω] {P : Set E} {I_P : Set I}
    (proc : IS.StochasticRealization Ω) (M : IS.GlobalTrajectorySpace P I_P)
    (hM : proc.AdmitsTrajectorySpace M) {k : ℕ}
    (P_prob : M.Carrier → Fin k → ProbabilityMeasure P)
    (C_cost : M.Carrier → Fin k → P → ℝ)
    (Q_prob : M.GoodsCarrier → ProbabilityMeasure I_P)
    (ω : Ω) (s t : IS.timeInterval) : Prop :=
  IS.IsPopulationInteractionFamily P I_P ∧
    (∀ y j, Measurable (C_cost y j)) ∧
    (∀ y j e, 0 ≤ C_cost y j e) ∧
    (∀ j : Fin k,
      unificationForce (P_prob (proc.sampleTrajectory hM ω s) j)
          (C_cost (proc.sampleTrajectory hM ω s) j) ≤
        unificationForce (P_prob (proc.sampleTrajectory hM ω t) j)
          (C_cost (proc.sampleTrajectory hM ω t) j)) ∧
    diversificationForce (Q_prob (proc.sampleGoods hM ω s)) ≤
      diversificationForce (Q_prob (proc.sampleGoods hM ω t))

lemma isBetterAdapted_def {Ω : Type*} [MeasurableSpace Ω] {P : Set E} {I_P : Set I}
    (proc : IS.StochasticRealization Ω) (M : IS.GlobalTrajectorySpace P I_P)
    (hM : proc.AdmitsTrajectorySpace M) {k : ℕ}
    (P_prob : M.Carrier → Fin k → ProbabilityMeasure P)
    (C_cost : M.Carrier → Fin k → P → ℝ)
    (Q_prob : M.GoodsCarrier → ProbabilityMeasure I_P)
    (ω : Ω) (s t : IS.timeInterval) :
    IS.IsBetterAdapted proc M hM P_prob C_cost Q_prob ω s t ↔
      IS.IsPopulationInteractionFamily P I_P ∧
        (∀ y j, Measurable (C_cost y j)) ∧
        (∀ y j e, 0 ≤ C_cost y j e) ∧
        (∀ j : Fin k,
          unificationForce (P_prob (proc.sampleTrajectory hM ω s) j)
              (C_cost (proc.sampleTrajectory hM ω s) j) ≤
            unificationForce (P_prob (proc.sampleTrajectory hM ω t) j)
              (C_cost (proc.sampleTrajectory hM ω t) j)) ∧
        diversificationForce (Q_prob (proc.sampleGoods hM ω s)) ≤
          diversificationForce (Q_prob (proc.sampleGoods hM ω t)) := by rfl

/-- A global trajectory `y_bar ∈ \bar{M}_{P, I_P}` is an emergent pattern for `P` if it
dominates all sample unification and diversification forces across all `ω ∈ Ω` and all times
`s ∈ [tst, tend]`. -/
def IsEmergentPattern {Ω : Type*} [MeasurableSpace Ω] {P : Set E} {I_P : Set I}
    (proc : IS.StochasticRealization Ω) (M : IS.GlobalTrajectorySpace P I_P)
    (hM : proc.AdmitsTrajectorySpace M) {k : ℕ}
    (P_prob : M.Carrier → Fin k → ProbabilityMeasure P)
    (C_cost : M.Carrier → Fin k → P → ℝ)
    (Q_prob : M.GoodsCarrier → ProbabilityMeasure I_P)
    (y_bar : M.Carrier) : Prop :=
  IS.IsPopulationInteractionFamily P I_P ∧
    (∀ y j, Measurable (C_cost y j)) ∧
    (∀ y j e, 0 ≤ C_cost y j e) ∧
    (∀ ω : Ω, ∀ s : IS.timeInterval, ∀ j : Fin k,
      unificationForce (P_prob (proc.sampleTrajectory hM ω s) j)
          (C_cost (proc.sampleTrajectory hM ω s) j) ≤
        unificationForce (P_prob y_bar j) (C_cost y_bar j)) ∧
    (∀ ω : Ω, ∀ s : IS.timeInterval,
      diversificationForce (Q_prob (proc.sampleGoods hM ω s)) ≤
        diversificationForce (Q_prob (M.goodsOf y_bar)))

lemma isEmergentPattern_def {Ω : Type*} [MeasurableSpace Ω] {P : Set E} {I_P : Set I}
    (proc : IS.StochasticRealization Ω) (M : IS.GlobalTrajectorySpace P I_P)
    (hM : proc.AdmitsTrajectorySpace M) {k : ℕ}
    (P_prob : M.Carrier → Fin k → ProbabilityMeasure P)
    (C_cost : M.Carrier → Fin k → P → ℝ)
    (Q_prob : M.GoodsCarrier → ProbabilityMeasure I_P)
    (y_bar : M.Carrier) :
    IS.IsEmergentPattern proc M hM P_prob C_cost Q_prob y_bar ↔
      IS.IsPopulationInteractionFamily P I_P ∧
        (∀ y j, Measurable (C_cost y j)) ∧
        (∀ y j e, 0 ≤ C_cost y j e) ∧
        (∀ ω : Ω, ∀ s : IS.timeInterval, ∀ j : Fin k,
          unificationForce (P_prob (proc.sampleTrajectory hM ω s) j)
              (C_cost (proc.sampleTrajectory hM ω s) j) ≤
            unificationForce (P_prob y_bar j) (C_cost y_bar j)) ∧
        (∀ ω : Ω, ∀ s : IS.timeInterval,
          diversificationForce (Q_prob (proc.sampleGoods hM ω s)) ≤
            diversificationForce (Q_prob (M.goodsOf y_bar))) := by rfl

/-- When the unification cost `C_y^j(e) = c j ≥ 0` is independent of both the entity `e ∈ P` and
the global trajectory `y`, the emergent-pattern condition reduces to Shannon entropy
maximization of `Q_prob`. -/
theorem isEmergentPattern_iff_of_const_cost
    {Ω : Type*} [MeasurableSpace Ω] {P : Set E} {I_P : Set I}
    (proc : IS.StochasticRealization Ω) (M : IS.GlobalTrajectorySpace P I_P)
    (hM : proc.AdmitsTrajectorySpace M) {k : ℕ}
    (P_prob : M.Carrier → Fin k → ProbabilityMeasure P)
    (c : Fin k → ℝ) (hc : ∀ j, 0 ≤ c j)
    (Q_prob : M.GoodsCarrier → ProbabilityMeasure I_P)
    (hpop : IS.IsPopulationInteractionFamily P I_P)
    (y_bar : M.Carrier) :
    IS.IsEmergentPattern proc M hM P_prob (fun _ j _ ↦ c j) Q_prob y_bar ↔
      ∀ ω : Ω, ∀ s : IS.timeInterval,
        diversificationForce (Q_prob (proc.sampleGoods hM ω s)) ≤
          diversificationForce (Q_prob (M.goodsOf y_bar)) := by
  have hconst : ∀ (μ : ProbabilityMeasure P) (j : Fin k),
      expectedCostENNReal μ (fun _ : P ↦ c j) = ENNReal.ofReal (c j) := by
    intro μ j
    simp [expectedCostENNReal_def]
  constructor
  · exact fun h ↦ h.2.2.2.2
  · intro hdiv
    refine ⟨hpop, fun _ _ ↦ measurable_const, fun _ j _ ↦ hc j, ?_, hdiv⟩
    intro ω s j
    simp [hconst]

/-- When diversification probabilities are deterministic Dirac measures `δ_{i₀}` (zero entropy),
the emergent-pattern condition reduces to expected-cost minimization across all samples and
times. -/
theorem isEmergentPattern_iff_of_dirac_diversification
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass I]
    {P : Set E} {I_P : Set I}
    (proc : IS.StochasticRealization Ω) (M : IS.GlobalTrajectorySpace P I_P)
    (hM : proc.AdmitsTrajectorySpace M) {k : ℕ}
    (P_prob : M.Carrier → Fin k → ProbabilityMeasure P)
    (C_cost : M.Carrier → Fin k → P → ℝ)
    (hC_meas : ∀ y j, Measurable (C_cost y j))
    (hC_nonneg : ∀ y j e, 0 ≤ C_cost y j e)
    (hpop : IS.IsPopulationInteractionFamily P I_P)
    (i₀ : I_P) (y_bar : M.Carrier) :
    IS.IsEmergentPattern proc M hM P_prob C_cost
        (fun _ ↦ (Measure.dirac i₀).toProbabilityMeasure) y_bar ↔
      ∀ ω : Ω, ∀ s : IS.timeInterval, ∀ j : Fin k,
        expectedCostENNReal (P_prob y_bar j) (C_cost y_bar j) ≤
          expectedCostENNReal (P_prob (proc.sampleTrajectory hM ω s) j)
            (C_cost (proc.sampleTrajectory hM ω s) j) := by
  constructor
  · intro h ω s j
    exact (le_unificationForce_iff _ _ _ _).mp (h.2.2.2.1 ω s j)
  · intro hmin
    refine ⟨hpop, hC_meas, hC_nonneg, ?_, ?_⟩
    · intro ω s j
      exact (le_unificationForce_iff _ _ _ _).mpr (hmin ω s j)
    · intro ω s
      simp

end InteractionSpace

/-! ### Non-vacuity witnesses: unattained emergent patterns and spring-clock vs. wound-clock -/

/-- Concrete two-entity interaction space demonstrating both strict adaptation improvement
between `startTime` and `endTime` and the existence of an emergent pattern `y_bar` that is never
attained by any sample trajectory `Y_P(ω)|_{[0, s]}`. -/
theorem exists_unattained_emergent_pattern_and_better_adapted :
    ∃ (IS : InteractionSpace.{0, 0, 0, 0} Bool Bool)
      (proc : IS.StochasticRealization Unit)
      (M : IS.GlobalTrajectorySpace ({true} : Set Bool) (Set.univ : Set Bool))
      (hM : proc.AdmitsTrajectorySpace M)
      (P_prob : M.Carrier → Fin 1 → ProbabilityMeasure ({true} : Set Bool))
      (C_cost : M.Carrier → Fin 1 → ({true} : Set Bool) → ℝ)
      (Q_prob : M.GoodsCarrier → ProbabilityMeasure (Set.univ : Set Bool))
      (y_bar : M.Carrier),
      IS.IsBetterAdapted proc M hM P_prob C_cost Q_prob () IS.startTime IS.endTime ∧
      IS.IsEmergentPattern proc M hM P_prob C_cost Q_prob y_bar ∧
      (∀ ω s, proc.sampleTrajectory hM ω s ≠ y_bar) := by
  let IS : InteractionSpace.{0, 0, 0, 0} Bool Bool :=
    { tst := 0
      tend := 1
      tst_le_tend := by norm_num
      agents := fun _ ↦ {true}
      propagator := fun b ↦ b
      patient := fun _ ↦ false
      Resource := fun _ ↦ ℝ
      ProperSpace := fun _ ↦ ℝ }
  let act0 : Bool → Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨1, by norm_num, by norm_num⟩
  let proc : IS.StochasticRealization Unit :=
    { prob := (Measure.dirac ()).toProbabilityMeasure
      entityMap := fun _ t _ ↦ (act0, (fun _ ↦ t.1), t.1)
      occTimes := fun _ _ t ↦ (t, t, t)
      neighborhood := fun _ _ _ ↦ Set.univ }
  let M : IS.GlobalTrajectorySpace ({true} : Set Bool) (Set.univ : Set Bool) :=
    { entityPaths := fun _ ↦ Set.univ
      timePaths := fun _ ↦ Set.univ
      neighPaths := fun _ ↦ Set.univ }
  have hM : proc.AdmitsTrajectorySpace M := fun _ _ ↦ ⟨trivial, trivial, trivial⟩
  let eTrue : ({true} : Set Bool) := ⟨true, rfl⟩
  let P_prob : M.Carrier → Fin 1 → ProbabilityMeasure ({true} : Set Bool) :=
    fun _ _ ↦ (Measure.dirac eTrue).toProbabilityMeasure
  have h0_mem : ∀ y : M.Carrier, (0 : ℝ) ∈ IS.upToInterval y.1 := fun y ↦ ⟨le_rfl, y.1.2.1⟩
  let C_cost : M.Carrier → Fin 1 → ({true} : Set Bool) → ℝ :=
    fun y _ _ ↦ max 0 (2 - (M.entityValueAt y ⟨0, h0_mem y⟩ eTrue).2.2 - y.1.1)
  let iTrue : (Set.univ : Set Bool) := ⟨true, trivial⟩
  let Q_prob : M.GoodsCarrier → ProbabilityMeasure (Set.univ : Set Bool) :=
    fun γ ↦ if γ.1.1 = 0 then
      (Measure.dirac iTrue).toProbabilityMeasure
    else
      (PMF.uniformFintype (Set.univ : Set Bool)).toMeasure.toProbabilityMeasure
  let idealEntity : IS.PopulationPathAt ({true} : Set Bool) (Set.univ : Set Bool) IS.endTime :=
    fun _ ↦ (fun _ ↦ (act0, (fun _ ↦ 2), 2), fun _ ↦ 2)
  let y_bar : M.Carrier :=
    ⟨IS.endTime, ⟨(idealEntity, proc.restrictTimePath Set.univ () IS.endTime,
      proc.restrictNeighPath Set.univ () IS.endTime), trivial, trivial, trivial⟩⟩
  have hpop : IS.IsPopulationInteractionFamily ({true} : Set Bool) (Set.univ : Set Bool) :=
    IS.isPopulationInteractionFamily_iff.mpr fun _ _ ↦ ⟨true, rfl, rfl⟩
  refine ⟨IS, proc, M, hM, P_prob, C_cost, Q_prob, y_bar, ?_, ?_, ?_⟩
  · refine ⟨hpop, fun _ _ ↦ measurable_const,
      fun _ _ _ ↦ le_max_left _ _, ?_, ?_⟩
    · intro j
      rw [le_unificationForce_iff]
      have hs : C_cost (proc.sampleTrajectory hM () IS.startTime) j eTrue = 2 := by
        simp [C_cost, proc, IS]
      have ht : C_cost (proc.sampleTrajectory hM () IS.endTime) j eTrue = 1 := by
        simp [C_cost, proc, IS]
        norm_num
      simp [expectedCostENNReal_def, P_prob, hs, ht]
    · have hs0 : (proc.sampleGoods hM () IS.startTime).1.1 = 0 := by simp [IS]
      simp only [Q_prob, hs0, ↓reduceIte, diversificationForce_dirac, zero_le]
  · refine ⟨hpop, fun _ _ ↦ measurable_const,
      fun _ _ _ ↦ le_max_left _ _, ?_, ?_⟩
    · intro _ s j
      rw [le_unificationForce_iff]
      have hy : C_cost y_bar j eTrue = 0 := by
        simp [C_cost, y_bar, idealEntity, IS]
      simp [expectedCostENNReal_def, P_prob, hy]
    · intro _ s
      have hy1 : (y_bar.1 : ℝ) ≠ 0 := by simp [y_bar, IS]
      by_cases hs0 : (s : ℝ) = 0
      · simp [Q_prob, hs0, hy1]
      · simp [Q_prob, hs0, hy1]
  · intro ⟨⟩ s h_eq
    have hfst : s = IS.endTime := by
      have h := congrArg Sigma.fst h_eq
      simpa [y_bar] using h
    subst hfst
    have hval := congrArg
      (fun z : M.Carrier ↦ (M.entityValueAt z ⟨0, h0_mem z⟩ eTrue).2.2) h_eq
    simp [proc, y_bar, idealEntity, IS] at hval

/-- Unwound spring-driven clock vs. wound clock: an unwound spring-driven clock with increasing
speed-deviation cost and deterministic resource extraction fails `IsBetterAdapted` between
`startTime` and `endTime`, whereas adding a winding agent that eliminates speed error satisfies
`IsBetterAdapted`. -/
theorem springClock_not_isBetterAdapted_and_woundClock_isBetterAdapted :
    ∃ (IS : InteractionSpace.{0, 0, 0, 0} (Fin 3) Unit)
      (procUnwound procWound : IS.StochasticRealization Unit)
      (M : IS.GlobalTrajectorySpace ({0, 1} : Set (Fin 3)) Set.univ)
      (hUnwound : procUnwound.AdmitsTrajectorySpace M)
      (hWound : procWound.AdmitsTrajectorySpace M)
      (P_prob : M.Carrier → Fin 1 → ProbabilityMeasure ({0, 1} : Set (Fin 3)))
      (C_cost : M.Carrier → Fin 1 → ({0, 1} : Set (Fin 3)) → ℝ)
      (Q_prob : M.GoodsCarrier → ProbabilityMeasure (Set.univ : Set Unit)),
      ¬ IS.IsBetterAdapted procUnwound M hUnwound P_prob C_cost Q_prob
          () IS.startTime IS.endTime ∧
      IS.IsBetterAdapted procWound M hWound P_prob C_cost Q_prob
          () IS.startTime IS.endTime := by
  let IS : InteractionSpace.{0, 0, 0, 0} (Fin 3) Unit :=
    { tst := 0
      tend := 1
      tst_le_tend := by norm_num
      agents := fun _ ↦ {0, 2}
      propagator := fun _ ↦ 0
      patient := fun _ ↦ 1
      Resource := fun _ ↦ ℝ
      ProperSpace := fun _ ↦ ℝ }
  let act1 : Unit → Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨1, by norm_num, by norm_num⟩
  let procUnwound : IS.StochasticRealization Unit :=
    { prob := (Measure.dirac ()).toProbabilityMeasure
      entityMap := fun _ t _ ↦ (act1, (fun _ ↦ 1 - t.1), t.1)
      occTimes := fun _ _ t ↦ (t, t, t)
      neighborhood := fun _ _ _ ↦ {0, 1} }
  let procWound : IS.StochasticRealization Unit :=
    { prob := (Measure.dirac ()).toProbabilityMeasure
      entityMap := fun _ t _ ↦ (act1, (fun _ ↦ 1), 1 - t.1)
      occTimes := fun _ _ t ↦ (t, t, t)
      neighborhood := fun _ _ _ ↦ Set.univ }
  let M : IS.GlobalTrajectorySpace ({0, 1} : Set (Fin 3)) Set.univ :=
    { entityPaths := fun _ ↦ Set.univ
      timePaths := fun _ ↦ Set.univ
      neighPaths := fun _ ↦ Set.univ }
  have hUnwound : procUnwound.AdmitsTrajectorySpace M := fun _ _ ↦ ⟨trivial, trivial, trivial⟩
  have hWound : procWound.AdmitsTrajectorySpace M := fun _ _ ↦ ⟨trivial, trivial, trivial⟩
  let hand : ({0, 1} : Set (Fin 3)) := ⟨1, by simp⟩
  let P_prob : M.Carrier → Fin 1 → ProbabilityMeasure ({0, 1} : Set (Fin 3)) :=
    fun _ _ ↦ (Measure.dirac hand).toProbabilityMeasure
  have ht_mem : ∀ y : M.Carrier, y.1.1 ∈ IS.upToInterval y.1 := fun y ↦ ⟨y.1.2.1, le_rfl⟩
  let C_cost : M.Carrier → Fin 1 → ({0, 1} : Set (Fin 3)) → ℝ :=
    fun y _ e ↦ max 0 (M.entityValueAt y ⟨y.1.1, ht_mem y⟩ e).2.2
  let uInteraction : (Set.univ : Set Unit) := ⟨(), trivial⟩
  let Q_prob : M.GoodsCarrier → ProbabilityMeasure (Set.univ : Set Unit) :=
    fun _ ↦ (Measure.dirac uInteraction).toProbabilityMeasure
  refine ⟨IS, procUnwound, procWound, M, hUnwound, hWound, P_prob, C_cost, Q_prob, ?_, ?_⟩
  · intro h
    have hunif := (le_unificationForce_iff _ _ _ _).mp (h.2.2.2.1 0)
    have hs : C_cost (procUnwound.sampleTrajectory hUnwound () IS.startTime) 0 hand = 0 := by
      simp [C_cost, procUnwound, IS]
    have ht : C_cost (procUnwound.sampleTrajectory hUnwound () IS.endTime) 0 hand = 1 := by
      simp [C_cost, procUnwound, IS]
    have hlhs : expectedCostENNReal
        (P_prob (procUnwound.sampleTrajectory hUnwound () IS.endTime) 0)
        (C_cost (procUnwound.sampleTrajectory hUnwound () IS.endTime) 0) = 1 := by
      simp [expectedCostENNReal_def, P_prob, ht]
    have hrhs : expectedCostENNReal
        (P_prob (procUnwound.sampleTrajectory hUnwound () IS.startTime) 0)
        (C_cost (procUnwound.sampleTrajectory hUnwound () IS.startTime) 0) = 0 := by
      simp [expectedCostENNReal_def, P_prob, hs]
    rw [hlhs, hrhs] at hunif
    exact not_le_of_gt zero_lt_one hunif
  · have : DiscreteMeasurableSpace ({0, 1} : Set (Fin 3)) := inferInstance
    refine ⟨IS.isPopulationInteractionFamily_iff.mpr fun _ _ ↦ ⟨0, by simp [IS], by simp⟩,
      fun _ _ ↦ Measurable.of_discrete, fun _ _ _ ↦ le_max_left _ _, ?_, le_rfl⟩
    intro j
    rw [le_unificationForce_iff]
    have hs : C_cost (procWound.sampleTrajectory hWound () IS.startTime) j hand = 1 := by
      simp [C_cost, procWound, IS]
    have ht : C_cost (procWound.sampleTrajectory hWound () IS.endTime) j hand = 0 := by
      simp [C_cost, procWound, IS]
    simp [expectedCostENNReal_def, P_prob, hs, ht]

end Papers.arxiv_2407_02181
