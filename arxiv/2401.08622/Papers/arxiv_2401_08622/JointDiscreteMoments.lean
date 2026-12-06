module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lakshman Mahto, "Introduction to
   probability and statistics: a computational framework of randomness", arXiv:2401.08622 (v1),
   https://arxiv.org/abs/2401.08622. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08622.DiscreteDistributions
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Jointly Discrete Distributions, Conditioning, Expectation, and Moments

Formalizes `dist.tex` (lines 417–947, including `MPMF-02.png`, `CPMF-01.png`, `CPMF-02.png`,
`CPMF-03.png`, `JPMF-04.png`, `BTPMF-01.png`) under standard Lean axioms:
- joint PMFs (`jointPMF`, `jointPMF_def`, `jointPMF_apply`), marginalization
  (`marginalPMF_eq_tsum`), event conditioning (`condEventPMF`, `condEventPMF_def`,
  `condEventPMF_apply`, `condEventPMF_eq_div` wrapping `ProbabilityTheory.cond_apply`), and
  two-dice examples (`twoDiceMeasure`, `twoDiceMeasure_def`);
- conditional PMFs (`condPMF`, `condPMF_def`, `condPMF_apply`), chain rule, Bayes' rule,
  Professor May (`ex:may-01`), binary string posterior, independence factorization, two-dice
  `(X, Y)` vs `(X, T)`, and two-step geometric-binomial coin tossing.

Also proves the erratum for printed marginal entries in `tab:jpmfdice-04`
(`dist.tex:855-867`).
-/

public section

namespace Papers.arxiv_2401_08622

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory unitInterval

/-! ### 1. Joint PMF, Marginals, and Event Conditioning -/

section JointAndMarginalPMF

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

/-- Joint probability mass function `p_{(X,Y)}(x, y) = P(X = x, Y = y)` of two random variables. -/
noncomputable def jointPMF (P : Measure Ω) (X : Ω → α) (Y : Ω → β) (x : α) (y : β) : ℝ :=
  (P.map (fun ω ↦ (X ω, Y ω))).real {(x, y)}

theorem jointPMF_def (P : Measure Ω) (X : Ω → α) (Y : Ω → β) :
    jointPMF P X Y = fun x y ↦ (P.map (fun ω ↦ (X ω, Y ω))).real {(x, y)} := by rfl

@[simp]
theorem jointPMF_apply (P : Measure Ω) (X : Ω → α) (Y : Ω → β) (x : α) (y : β) :
    jointPMF P X Y x y = (P.map (fun ω ↦ (X ω, Y ω))).real {(x, y)} := by rfl

private lemma jointPMF_eq_inter {P : Measure Ω} [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (x : α) (y : β) :
    jointPMF P X Y x y = P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) := by
  rw [jointPMF_apply, measureReal_def,
    Measure.map_apply_of_aemeasurable (hX.prodMk hY) (measurableSet_singleton (x, y)),
    measureReal_def]
  congr 2; ext ω; simp

/-- Properties of a joint PMF: `[0, 1]` bounds, total sum `1`, and event probability formula. -/
theorem jointPMF_properties {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) {SX : Set α} {SY : Set β} (hSX : SX.Countable) (hSY : SY.Countable)
    (hsuppX : ∀ᵐ ω ∂P, X ω ∈ SX) (hsuppY : ∀ᵐ ω ∂P, Y ω ∈ SY) :
    (∀ x y, 0 ≤ jointPMF P X Y x y ∧ jointPMF P X Y x y ≤ 1) ∧
      HasSum (fun z : ↥(SX ×ˢ SY) ↦ jointPMF P X Y z.1.1 z.1.2) 1 ∧
      (∀ B : Set (α × β), MeasurableSet B →
        P.real ((fun ω ↦ (X ω, Y ω)) ⁻¹' B) =
          ∑' z : ↥((SX ×ˢ SY) ∩ B), jointPMF P X Y z.1.1 z.1.2) := by
  have hXY := hX.prodMk hY
  have hsupp : ∀ᵐ ω ∂P, (X ω, Y ω) ∈ SX ×ˢ SY := by
    filter_upwards [hsuppX, hsuppY] with ω hx hy; exact ⟨hx, hy⟩
  refine ⟨fun x y ↦ discretePMF_nonneg_le_one hXY (x, y), ?_, fun B hB ↦ ?_⟩
  · simpa [jointPMF] using (discretePMF_hasSum_one hXY (hSX.prod hSY) hsupp).1
  · simpa [jointPMF] using discretePMF_preimage_real_eq_tsum hXY (hSX.prod hSY) hsupp hB

private lemma marginal_fst_eq_tsum {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {SX : Set α} {SY : Set β}
    (hSX : SX.Countable) (hSY : SY.Countable)
    (hsuppX : ∀ᵐ ω ∂P, X ω ∈ SX) (hsuppY : ∀ᵐ ω ∂P, Y ω ∈ SY) (x : α) :
    HasSum (fun y : SY ↦ jointPMF P X Y x y.1) ((P.map X).real {x}) ∧
      (P.map X).real {x} = ∑' y : SY, jointPMF P X Y x y.1 := by
  have hXY := hX.prodMk hY
  have hsupp : ∀ᵐ ω ∂P, (X ω, Y ω) ∈ SX ×ˢ SY := by
    filter_upwards [hsuppX, hsuppY] with ω hx hy; exact ⟨hx, hy⟩
  by_cases hx : x ∈ SX
  · have hprob : (P.map X).real {x} = (P.map (fun ω ↦ (X ω, Y ω))).real ({x} ×ˢ Set.univ) := by
      simp_rw [measureReal_def, Measure.map_apply_of_aemeasurable hX (measurableSet_singleton x),
        Measure.map_apply_of_aemeasurable hXY ((measurableSet_singleton x).prod MeasurableSet.univ)]
      congr 2; ext ω; simp
    let e : SY ≃ ↥((SX ×ˢ SY) ∩ ({x} ×ˢ Set.univ)) :=
      ⟨fun y ↦ ⟨(x, y.1), ⟨hx, y.2⟩, rfl, trivial⟩, fun z ↦ ⟨z.1.2, z.2.1.2⟩,
        fun _ ↦ rfl, fun z ↦ by ext <;> [exact z.2.2.1.symm; rfl]⟩
    have hfun : (fun y : SY ↦ jointPMF P X Y x y.1) =
        (fun z : ↥((SX ×ˢ SY) ∩ ({x} ×ˢ Set.univ)) ↦
          (P.map (fun ω ↦ (X ω, Y ω))).real {z.1}) ∘ e := by
      ext y; simp [e, jointPMF_apply]
    have hs : HasSum (fun y : SY ↦ jointPMF P X Y x y.1) ((P.map X).real {x}) := by
      rw [hprob, hfun]
      exact (Equiv.hasSum_iff e).2 (discretePMF_measureReal_eq_tsum hXY
        (hSX.prod hSY) hsupp ({x} ×ˢ Set.univ)).1
    exact ⟨hs, hs.tsum_eq.symm⟩
  · have hzero : (P.map X).real {x} = 0 := by
      rw [measureReal_def, Measure.map_apply_of_aemeasurable hX (measurableSet_singleton x),
        measure_mono_null (fun ω hω ↦ by simp_all) (ae_iff.mp hsuppX), ENNReal.toReal_zero]
    have hterm : ∀ y : SY, jointPMF P X Y x y.1 = 0 := fun y ↦ by
      rw [jointPMF_eq_inter hX hY, measureReal_eq_zero_iff]
      exact measure_mono_null (fun ω hω ↦ by simp_all) (ae_iff.mp hsuppX)
    have hs : HasSum (fun y : SY ↦ jointPMF P X Y x y.1) ((P.map X).real {x}) := by
      rw [hzero]; simp only [hterm]; exact hasSum_zero
    exact ⟨hs, hs.tsum_eq.symm⟩

/-- Marginalization of a joint PMF recovers `p_X(x)` and `p_Y(y)` (`MPMF-02.png`). -/
theorem marginalPMF_eq_tsum {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) {SX : Set α} {SY : Set β} (hSX : SX.Countable) (hSY : SY.Countable)
    (hsuppX : ∀ᵐ ω ∂P, X ω ∈ SX) (hsuppY : ∀ᵐ ω ∂P, Y ω ∈ SY) :
    (∀ x : α, HasSum (fun y : SY ↦ jointPMF P X Y x y.1) ((P.map X).real {x}) ∧
        (P.map X).real {x} = ∑' y : SY, jointPMF P X Y x y.1) ∧
      (∀ y : β, HasSum (fun x : SX ↦ jointPMF P X Y x.1 y) ((P.map Y).real {y}) ∧
        (P.map Y).real {y} = ∑' x : SX, jointPMF P X Y x.1 y) := by
  refine ⟨marginal_fst_eq_tsum hX hY hSX hSY hsuppX hsuppY, fun y ↦ ?_⟩
  have heq : (fun x : SX ↦ jointPMF P X Y x.1 y) = fun x : SX ↦ jointPMF P Y X y x.1 := by
    ext x; rw [jointPMF_eq_inter hX hY, jointPMF_eq_inter hY hX, Set.inter_comm]
  rw [heq]; exact marginal_fst_eq_tsum hY hX hSY hSX hsuppY hsuppX y

private abbrev dieSet : Finset ℤ := Finset.Icc 1 6
private abbrev twoDiceBox : Finset (ℤ × ℤ) := dieSet ×ˢ dieSet

/-- Canonical two fair 6-sided dice sample space on `ℤ × ℤ`. -/
noncomputable def twoDiceMeasure : Measure (ℤ × ℤ) :=
  (Measure.uniformOfFinset dieSet).prod (Measure.uniformOfFinset dieSet)

theorem twoDiceMeasure_def : twoDiceMeasure =
    (Measure.uniformOfFinset (Finset.Icc (1 : ℤ) 6)).prod
      (Measure.uniformOfFinset (Finset.Icc (1 : ℤ) 6)) := by rfl

private lemma isProbabilityMeasure_unifDie :
    IsProbabilityMeasure (Measure.uniformOfFinset dieSet) := by
  rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  exact isProbabilityMeasure_uniformOn (Finset.finite_toSet _) ⟨1, by simp [dieSet]⟩

private lemma isProbabilityMeasure_twoDice : IsProbabilityMeasure twoDiceMeasure := by
  have := isProbabilityMeasure_unifDie; rw [twoDiceMeasure]; infer_instance

private lemma twoDiceMeasure_eq_uniformOfFinset :
    twoDiceMeasure = Measure.uniformOfFinset twoDiceBox := by
  have := isProbabilityMeasure_unifDie
  refine Measure.ext_of_singleton fun ⟨i, j⟩ ↦ ?_
  conv_lhs => rw [twoDiceMeasure, ← Set.singleton_prod_singleton, Measure.prod_prod]
  rw [Measure.uniformOfFinset_apply_singleton, Measure.uniformOfFinset_apply_singleton,
    Measure.uniformOfFinset_apply_singleton, Finset.card_product, show dieSet.card = 6 by decide]
  by_cases h : i ∈ dieSet ∧ j ∈ dieSet
  · simp only [h, twoDiceBox, Finset.mem_product, and_self, ite_true]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]; norm_num
  · rcases not_and_or.mp h with h' | h' <;> simp [twoDiceBox, Finset.mem_product, h']

private lemma twoDice_real_filter (P : ℤ × ℤ → Prop) [DecidablePred P] :
    twoDiceMeasure.real {ω | P ω} = ((twoDiceBox.filter P).card : ℝ) / 36 := by
  rw [twoDiceMeasure_eq_uniformOfFinset, measureReal_def, Measure.uniformOfFinset_apply,
    Finset.card_product, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    show dieSet.card * dieSet.card = 36 by decide]
  congr 2; exact congrArg Finset.card (by ext ω; simp)

private lemma twoDice_map_real {γ : Type*} [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (f : ℤ × ℤ → γ) (y : γ) [DecidablePred (fun ω ↦ f ω = y)] :
    (twoDiceMeasure.map f).real {y} = ((twoDiceBox.filter (fun ω ↦ f ω = y)).card : ℝ) / 36 := by
  rw [measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton y),
    ← measureReal_def, show f ⁻¹' {y} = {ω | f ω = y} from rfl, twoDice_real_filter]

/-- Two-dice joint PMF (`tab:jpmfdice-01`) and probability `P(Y - X ≥ 2) = 5 / 18`. -/
theorem twoDice_jointPMF_and_diff :
    (∀ i j : ℤ, jointPMF twoDiceMeasure Prod.fst Prod.snd i j =
      if i ∈ Finset.Icc (1 : ℤ) 6 ∧ j ∈ Finset.Icc (1 : ℤ) 6 then 1 / 36 else 0) ∧
      twoDiceMeasure.real {ω | 2 ≤ ω.2 - ω.1} = 5 / 18 := by
  classical
  refine ⟨fun i j ↦ ?_, ?_⟩
  · rw [jointPMF_apply, show twoDiceMeasure.map (fun ω ↦ (ω.1, ω.2)) = twoDiceMeasure from
      Measure.map_id, show ({(i, j)} : Set (ℤ × ℤ)) = {ω | ω = (i, j)} from rfl,
      twoDice_real_filter]
    by_cases hm : i ∈ dieSet ∧ j ∈ dieSet
    · simp only [hm, and_self, ite_true, Finset.filter_eq', twoDiceBox, Finset.mem_product,
        Finset.card_singleton, Nat.cast_one]
    · have hfilt : twoDiceBox.filter (fun ω ↦ ω = (i, j)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro p hp h
        exact hm (Finset.mem_product.mp (h ▸ hp))
      simp only [hm, ite_false, hfilt, Finset.card_empty, Nat.cast_zero, zero_div]
  · rw [twoDice_real_filter,
      show (twoDiceBox.filter (fun ω : ℤ × ℤ ↦ 2 ≤ ω.2 - ω.1)).card = 10 by decide]; norm_num

/-- Two-dice `(X, T)` with `T = X + Y` joint PMF (`tab:jpmfdice-02`) and marginals
(`tab:jpmfdice-03`). -/
theorem twoDice_sum_jointPMF_and_marginals :
    let T : ℤ × ℤ → ℤ := fun ω ↦ ω.1 + ω.2
    (∀ i t : ℤ, jointPMF twoDiceMeasure Prod.fst T i t =
        jointPMF twoDiceMeasure Prod.fst Prod.snd i (t - i)) ∧
      (∀ i : ℤ, (twoDiceMeasure.map Prod.fst).real {i} =
        if i ∈ Finset.Icc (1 : ℤ) 6 then 1 / 6 else 0) ∧
      (∀ t : ℤ, (twoDiceMeasure.map T).real {t} =
        if t ∈ Finset.Icc (2 : ℤ) 12 then (6 - |(t : ℝ) - 7|) / 36 else 0) ∧
      (twoDiceMeasure.map Prod.fst).real {3} = 1 / 6 ∧
      (twoDiceMeasure.map T).real {5} = 4 / 36 := by
  classical
  intro T
  have h1 : ∀ i t : ℤ, jointPMF twoDiceMeasure Prod.fst T i t =
      jointPMF twoDiceMeasure Prod.fst Prod.snd i (t - i) := fun i t ↦ by
    rw [jointPMF_eq_inter measurable_fst.aemeasurable Measurable.of_discrete.aemeasurable,
      jointPMF_eq_inter measurable_fst.aemeasurable measurable_snd.aemeasurable]
    congr 1; ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, T]
    omega
  have h2 : ∀ i : ℤ, (twoDiceMeasure.map Prod.fst).real {i} =
      if i ∈ Finset.Icc (1 : ℤ) 6 then 1 / 6 else 0 := fun i ↦ by
    rw [twoDice_map_real]
    by_cases hi : i ∈ dieSet
    · simp only [hi, ite_true]
      rw [show (twoDiceBox.filter (fun ω ↦ ω.1 = i)).card = 6 by fin_cases hi <;> decide]; norm_num
    · rw [Finset.filter_eq_empty_iff.mpr fun p hp (h : p.1 = i) ↦
        hi (h ▸ (Finset.mem_product.mp hp).1)]; simp [hi]
  have hcnt : ∀ t ∈ Finset.Icc (2 : ℤ) 12,
      (twoDiceBox.filter (fun ω ↦ T ω = t)).card = 6 - (t - 7).natAbs := by decide
  have hcast : ∀ t ∈ Finset.Icc (2 : ℤ) 12,
      ((6 - (t - 7).natAbs : ℕ) : ℝ) = 6 - |(t : ℝ) - 7| := fun t ht ↦ by fin_cases ht <;> norm_num
  have h3 : ∀ t : ℤ, (twoDiceMeasure.map T).real {t} =
      if t ∈ Finset.Icc (2 : ℤ) 12 then (6 - |(t : ℝ) - 7|) / 36 else 0 := fun t ↦ by
    rw [twoDice_map_real]
    by_cases ht : t ∈ Finset.Icc (2 : ℤ) 12
    · simp only [ht, ite_true, hcnt t ht, hcast t ht]
    · rw [Finset.filter_eq_empty_iff.mpr fun p hp (h : T p = t) ↦ by
        simp only [twoDiceBox, dieSet, Finset.mem_product, Finset.mem_Icc, T] at hp ht h; omega]
      simp [ht]
  exact ⟨h1, h2, h3, by rw [h2 3]; simp, by rw [h3 5]; norm_num⟩

/-- Conditional PMF of `X` given event `A`: `p_{X|A}(x|A) = P[|A].map X {x}`. -/
noncomputable def condEventPMF (P : Measure Ω) (X : Ω → α) (A : Set Ω) (x : α) : ℝ :=
  (P[|A].map X).real {x}

omit [MeasurableSpace β] in
theorem condEventPMF_def (P : Measure Ω) (X : Ω → α) (A : Set Ω) :
    condEventPMF P X A = fun x ↦ (P[|A].map X).real {x} := by rfl

omit [MeasurableSpace β] in
@[simp]
theorem condEventPMF_apply (P : Measure Ω) (X : Ω → α) (A : Set Ω) (x : α) :
    condEventPMF P X A x = (P[|A].map X).real {x} := by rfl

/-- Ratio formula `p_{X|A}(x|A) = P(X = x, A) / P(A)` (`CPMF-01.png`). -/
theorem condEventPMF_eq_div {P : Measure Ω} [MeasurableSingletonClass α]
    {X : Ω → α} (hX : Measurable X) {A : Set Ω} (hA : MeasurableSet A) (x : α) :
    condEventPMF P X A x = P.real (X ⁻¹' {x} ∩ A) / P.real A := by
  rw [condEventPMF_apply, measureReal_def, Measure.map_apply hX (measurableSet_singleton x),
    cond_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
    Set.inter_comm A, inv_mul_eq_div]

/-- Bounds and normalization of `condEventPMF`. -/
theorem condEventPMF_properties {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSingletonClass α] {X : Ω → α} (hX : Measurable X) {A : Set Ω} (_hA : MeasurableSet A)
    (hPA : P A ≠ 0) {S : Set α} (hS : S.Countable) (hsupp : ∀ᵐ ω ∂P, X ω ∈ S) :
    (∀ x, 0 ≤ condEventPMF P X A x ∧ condEventPMF P X A x ≤ 1) ∧
      HasSum (fun x : S ↦ condEventPMF P X A x.1) 1 := by
  have hcondP : IsProbabilityMeasure P[|A] := cond_isProbabilityMeasure hPA
  exact ⟨fun x ↦ discretePMF_nonneg_le_one hX.aemeasurable x,
    (discretePMF_hasSum_one hX.aemeasurable hS (cond_absolutelyContinuous hsupp)).1⟩

/-- Conditional PMF given value-set event `X ⁻¹' B` and the even-die example (`dist.tex:659`). -/
theorem condEventPMF_preimage_and_evenDie {P : Measure Ω}
    [MeasurableSingletonClass α] {X : Ω → α} (hX : Measurable X) {B : Set α} (hB : MeasurableSet B)
    [DecidablePred (· ∈ B)] (x : α) :
    (condEventPMF P X (X ⁻¹' B) x =
        if x ∈ B then (P.map X).real {x} / (P.map X).real B else 0) ∧
      (∀ k : ℕ, condEventPMF (Measure.uniformOfFinset (Finset.Icc (1 : ℕ) 6)) id
        {m | Even m} k = if k ∈ ({2, 4, 6} : Finset ℕ) then 1 / 3 else 0) := by
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [condEventPMF_eq_div hX (hX hB)]
    by_cases hx : x ∈ B
    · simp only [hx, ite_true]
      rw [show X ⁻¹' {x} ∩ X ⁻¹' B = X ⁻¹' {x} from by
        ext ω; simp (config := { contextual := true }) [hx]]
      simp_rw [measureReal_def, Measure.map_apply hX (measurableSet_singleton x),
        Measure.map_apply hX hB]
    · simp only [hx, ite_false]
      rw [show X ⁻¹' {x} ∩ X ⁻¹' B = ∅ from by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]; rintro rfl; exact hx]; simp
  · classical
    let Q := Measure.uniformOfFinset (Finset.Icc (1 : ℕ) 6)
    have hQ : IsProbabilityMeasure Q := by
      rw [show Q = uniformOn (Finset.Icc (1 : ℕ) 6 : Set ℕ) from
        (Finset.uniformOn_coe_finset_eq_uniformOfFinset _).symm]
      exact isProbabilityMeasure_uniformOn (Finset.finite_toSet _) ⟨1, by simp⟩
    have hQr : ∀ (S : Set ℕ) (f : Finset ℕ),
        (∀ m, (m ∈ Finset.Icc 1 6 ∧ m ∈ S) ↔ m ∈ f) →
        Q.real S = (f.card : ℝ) / 6 := fun S f hf ↦ by
      rw [measureReal_def, Measure.uniformOfFinset_apply,
        show (Finset.Icc (1 : ℕ) 6).card = 6 by decide, ENNReal.toReal_div, ENNReal.toReal_natCast,
        ENNReal.toReal_natCast]
      congr 3
      ext m
      simpa using hf m
    have hQA : Q.real {m | Even m} = 1 / 2 := by
      rw [hQr {m | Even m} {2, 4, 6} fun m ↦ by simp [Nat.even_iff]; omega]
      norm_num
    rw [condEventPMF_eq_div (P := Q) measurable_id MeasurableSet.of_discrete, hQA, Set.preimage_id]
    by_cases hk : k ∈ ({2, 4, 6} : Finset ℕ)
    · simp only [hk, ite_true]
      rw [hQr ({k} ∩ {m | Even m}) {k} fun m ↦ by
        fin_cases hk <;> simp [Nat.even_iff] <;> omega]
      norm_num
    · simp only [hk, ite_false]
      rw [hQr ({k} ∩ {m | Even m}) ∅ fun m ↦ by
        simp only [Finset.mem_Icc, Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
          Finset.notMem_empty, iff_false, not_and]
        rintro ⟨hm1, hm6⟩ rfl hev
        exact hk (by interval_cases m <;> simp_all [Nat.even_iff])]
      simp

end JointAndMarginalPMF

/-! ### 2. Conditional PMF, Chain Rule, Bayes' Rule, and Independence -/

section ConditionalPMFAndBayes

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

/-- Conditional PMF of `X` given `Y = y`: `p_{X|Y}(x|y) = P[|Y ⁻¹' {y}].map X {x}`. -/
noncomputable def condPMF (P : Measure Ω) (X : Ω → α) (Y : Ω → β) (x : α) (y : β) : ℝ :=
  condEventPMF P X (Y ⁻¹' {y}) x

omit [MeasurableSpace β] in
theorem condPMF_def (P : Measure Ω) (X : Ω → α) (Y : Ω → β) :
    condPMF P X Y = fun x y ↦ condEventPMF P X (Y ⁻¹' {y}) x := by rfl

omit [MeasurableSpace β] in
@[simp]
theorem condPMF_apply (P : Measure Ω) (X : Ω → α) (Y : Ω → β) (x : α) (y : β) :
    condPMF P X Y x y = condEventPMF P X (Y ⁻¹' {y}) x := by rfl

/-- Ratio formula `p_{X|Y}(x|y) = p_{X,Y}(x, y) / p_Y(y)` (`CPMF-03.png`). -/
theorem condPMF_eq_div {P : Measure Ω} [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y)
    (x : α) (y : β) : condPMF P X Y x y = jointPMF P X Y x y / (P.map Y).real {y} := by
  rw [condPMF_apply, condEventPMF_eq_div hX (hY (measurableSet_singleton y)),
    jointPMF_eq_inter hX.aemeasurable hY.aemeasurable]
  simp_rw [measureReal_def, Measure.map_apply hY (measurableSet_singleton y)]

/-- Conditional PMF expressed with marginal sum denominator (`CPMF-03.png`). -/
theorem condPMF_eq_div_sum {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y)
    {SX : Set α} {SY : Set β} (hSX : SX.Countable) (hSY : SY.Countable)
    (hsuppX : ∀ᵐ ω ∂P, X ω ∈ SX) (hsuppY : ∀ᵐ ω ∂P, Y ω ∈ SY) (x : α) (y : β) :
    condPMF P X Y x y = jointPMF P X Y x y / ∑' x' : SX, jointPMF P X Y x'.1 y := by
  rw [condPMF_eq_div hX hY,
    ((marginalPMF_eq_tsum hX.aemeasurable hY.aemeasurable hSX hSY hsuppX hsuppY).2 y).2]

private lemma jointPMF_chainRule_left {P : Measure Ω} [IsFiniteMeasure P]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (x : α) (y : β) :
    jointPMF P X Y x y = (P.map Y).real {y} * condPMF P X Y x y := by
  rw [condPMF_eq_div hX hY]
  by_cases hy : (P.map Y).real {y} = 0
  · rw [hy, zero_mul, jointPMF_eq_inter hX.aemeasurable hY.aemeasurable, measureReal_eq_zero_iff]
    rw [measureReal_def, Measure.map_apply hY (measurableSet_singleton y), ← measureReal_def,
      measureReal_eq_zero_iff] at hy
    exact measure_mono_null Set.inter_subset_right hy
  · exact (mul_div_cancel₀ _ hy).symm

/-- Multiplication/chain rule `p_{X,Y}(x, y) = p_Y(y) p_{X|Y}(x|y) = p_X(x) p_{Y|X}(y|x)`. -/
theorem jointPMF_chainRule {P : Measure Ω} [IsFiniteMeasure P] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y)
    (x : α) (y : β) :
    jointPMF P X Y x y = (P.map Y).real {y} * condPMF P X Y x y ∧
      jointPMF P X Y x y = (P.map X).real {x} * condPMF P Y X y x := by
  refine ⟨jointPMF_chainRule_left hX hY x y, ?_⟩
  rw [jointPMF_eq_inter hX.aemeasurable hY.aemeasurable, Set.inter_comm,
    ← jointPMF_eq_inter hY.aemeasurable hX.aemeasurable]
  exact jointPMF_chainRule_left hY hX y x

private lemma twoDice_cond_sum_mean (Q : ℤ × ℤ → Prop) [DecidablePred Q]
    (hPA : twoDiceMeasure.real {ω | Q ω} = 1 / 2)
    (hsum : (∑ ω ∈ twoDiceBox, if Q ω then ω.1 + ω.2 else 0) = 126) :
    (∫ ω, ((ω.1 + ω.2 : ℤ) : ℝ) ∂twoDiceMeasure[|{ω | Q ω}]) = 7 := by
  have := isProbabilityMeasure_twoDice
  have hsm := twoDiceMeasure.toNNReal_smul_integral_cond_eq_setIntegral {ω | Q ω}
    (fun ω ↦ ((ω.1 + ω.2 : ℤ) : ℝ)) (measure_ne_top _ _)
  have hind : (∑ ω ∈ twoDiceBox,
      ({ω | Q ω} : Set (ℤ × ℤ)).indicator (fun ω ↦ ((ω.1 + ω.2 : ℤ) : ℝ)) ω) = 126 := by
    have hr : (∑ ω ∈ twoDiceBox, ((if Q ω then ω.1 + ω.2 else 0 : ℤ) : ℝ)) = 126 := by
      exact_mod_cast hsum
    exact (Finset.sum_congr rfl fun ω _ ↦ by by_cases h : Q ω <;> simp [h]).trans hr
  conv_rhs at hsm =>
    rw [← MeasureTheory.integral_indicator (MeasurableSet.of_discrete),
      twoDiceMeasure_eq_uniformOfFinset, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
      Finset.integral_uniformOn_finset, Finset.card_product,
      show dieSet.card = 6 by decide, hind]
  have hnn : ((twoDiceMeasure {ω | Q ω}).toNNReal : ℝ) = 1 / 2 :=
    (show ((twoDiceMeasure {ω | Q ω}).toNNReal : ℝ) = twoDiceMeasure.real {ω | Q ω} from rfl).trans
      hPA
  rw [NNReal.smul_def, smul_eq_mul, smul_eq_mul, hnn] at hsm
  push_cast at hsm ⊢; norm_num at hsm; linarith

/-- Two-dice conditional PMF of sum `Y` given parity `X` (`1` even, `0` odd) and conditional
means `= 7` (`CPMF-02.png`). -/
theorem twoDice_sum_parity_condPMF :
    let Y : ℤ × ℤ → ℤ := fun ω ↦ ω.1 + ω.2
    let X : ℤ × ℤ → ℤ := fun ω ↦ if Even (Y ω) then 1 else 0
    (twoDiceMeasure.map X).real {1} = 1 / 2 ∧ (twoDiceMeasure.map X).real {0} = 1 / 2 ∧
      (∀ y : ℤ, condPMF twoDiceMeasure Y X y 1 =
        if y = 2 ∨ y = 12 then 1 / 18 else if y = 4 ∨ y = 10 then 3 / 18 else
          if y = 6 ∨ y = 8 then 5 / 18 else 0) ∧
      (∀ y : ℤ, condPMF twoDiceMeasure Y X y 0 =
        if y = 3 ∨ y = 11 then 2 / 18 else if y = 5 ∨ y = 9 then 4 / 18 else
          if y = 7 then 6 / 18 else 0) ∧
      (∫ ω, (Y ω : ℝ) ∂twoDiceMeasure[|X ⁻¹' {1}]) = 7 ∧
      (∫ ω, (Y ω : ℝ) ∂twoDiceMeasure[|X ⁻¹' {0}]) = 7 := by
  intro Y X
  have hmY : Measurable Y := Measurable.of_discrete
  have hmX : Measurable X := Measurable.of_discrete
  have hP := isProbabilityMeasure_twoDice
  have hpre1 : X ⁻¹' {1} = {ω | Even (Y ω)} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, X]; split_ifs <;> simp_all
  have hpre0 : X ⁻¹' {0} = {ω | ¬ Even (Y ω)} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, X]; split_ifs <;> simp_all
  have hA1 : twoDiceMeasure.real {ω | Even (Y ω)} = 1 / 2 := by
    rw [twoDice_real_filter,
      show (twoDiceBox.filter (fun ω ↦ Even (Y ω))).card = 18 by decide]; norm_num
  have hA0 : twoDiceMeasure.real {ω | ¬ Even (Y ω)} = 1 / 2 := by
    rw [twoDice_real_filter,
      show (twoDiceBox.filter (fun ω ↦ ¬ Even (Y ω))).card = 18 by decide]; norm_num
  have hX1 : (twoDiceMeasure.map X).real {1} = 1 / 2 := by
    rwa [measureReal_def, Measure.map_apply hmX (measurableSet_singleton 1),
      ← measureReal_def, hpre1]
  have hX0 : (twoDiceMeasure.map X).real {0} = 1 / 2 := by
    rwa [measureReal_def, Measure.map_apply hmX (measurableSet_singleton 0),
      ← measureReal_def, hpre0]
  refine ⟨hX1, hX0, fun y ↦ ?_, fun y ↦ ?_, ?_, ?_⟩
  · rw [condPMF_eq_div hmY hmX, hX1, jointPMF_eq_inter hmY.aemeasurable hmX.aemeasurable,
      show Y ⁻¹' {y} ∩ X ⁻¹' {1} = {ω | Y ω = y ∧ X ω = 1} from rfl, twoDice_real_filter]
    by_cases h : y ∈ ({2, 4, 6, 8, 10, 12} : Finset ℤ)
    · (fin_cases h <;> first
        | rw [show (twoDiceBox.filter (fun ω ↦ Y ω = _ ∧ X ω = 1)).card = 1 by decide]
        | rw [show (twoDiceBox.filter (fun ω ↦ Y ω = _ ∧ X ω = 1)).card = 3 by decide]
        | rw [show (twoDiceBox.filter (fun ω ↦ Y ω = _ ∧ X ω = 1)).card = 5 by decide]) <;>
        norm_num
    · rw [Finset.filter_eq_empty_iff.mpr fun p hp ⟨rfl, hx⟩ ↦
        h (by fin_cases hp <;> first | exact absurd hx (by decide) | decide)]
      simp only [Finset.card_empty, Nat.cast_zero, zero_div, Finset.mem_insert,
        Finset.mem_singleton, not_or] at h ⊢; simp [h]
  · rw [condPMF_eq_div hmY hmX, hX0, jointPMF_eq_inter hmY.aemeasurable hmX.aemeasurable,
      show Y ⁻¹' {y} ∩ X ⁻¹' {0} = {ω | Y ω = y ∧ X ω = 0} from rfl, twoDice_real_filter]
    by_cases h : y ∈ ({3, 5, 7, 9, 11} : Finset ℤ)
    · (fin_cases h <;> first
        | rw [show (twoDiceBox.filter (fun ω ↦ Y ω = _ ∧ X ω = 0)).card = 2 by decide]
        | rw [show (twoDiceBox.filter (fun ω ↦ Y ω = _ ∧ X ω = 0)).card = 4 by decide]
        | rw [show (twoDiceBox.filter (fun ω ↦ Y ω = _ ∧ X ω = 0)).card = 6 by decide]) <;>
        norm_num
    · rw [Finset.filter_eq_empty_iff.mpr fun p hp ⟨rfl, hx⟩ ↦
        h (by fin_cases hp <;> first | exact absurd hx (by decide) | decide)]
      simp only [Finset.card_empty, Nat.cast_zero, zero_div, Finset.mem_insert,
        Finset.mem_singleton, not_or] at h ⊢; simp [h]
  · rw [hpre1]; exact twoDice_cond_sum_mean (fun ω ↦ Even (Y ω)) hA1 (by decide)
  · rw [hpre0]; exact twoDice_cond_sum_mean (fun ω ↦ ¬ Even (Y ω)) hA0 (by decide)

/-- Bayes' theorem for conditional PMFs (`BTPMF-01.png`). -/
theorem bayesRule_pmf {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y)
    {SX : Set α} {SY : Set β} (hSX : SX.Countable) (hSY : SY.Countable)
    (hsuppX : ∀ᵐ ω ∂P, X ω ∈ SX) (hsuppY : ∀ᵐ ω ∂P, Y ω ∈ SY) :
    (∀ x y, condPMF P X Y x y =
      ((P.map X).real {x} * condPMF P Y X y x) /
        ∑' x' : SX, (P.map X).real {x'.1} * condPMF P Y X y x'.1) ∧
      (∀ x y, condPMF P Y X y x =
        ((P.map Y).real {y} * condPMF P X Y x y) /
          ∑' y' : SY, (P.map Y).real {y'.1} * condPMF P X Y x y'.1) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [condPMF_eq_div_sum hX hY hSX hSY hsuppX hsuppY, (jointPMF_chainRule hX hY x y).2]
    congr 1; exact tsum_congr fun x' ↦ (jointPMF_chainRule hX hY x'.1 y).2
  · rw [condPMF_eq_div_sum hY hX hSY hSX hsuppY hsuppX, (jointPMF_chainRule hY hX y x).2]
    congr 1; exact tsum_congr fun y' ↦ (jointPMF_chainRule hY hX y'.1 x).2

private lemma discreteMixture_props (μX : Measure ℕ) [IsProbabilityMeasure μX] (ν : ℕ → Measure ℕ)
    [∀ k, IsProbabilityMeasure (ν k)] :
    IsProbabilityMeasure (Measure.sum fun k ↦ μX {k} • (Measure.dirac k).prod (ν k)) ∧
      (∀ x, ((Measure.sum fun k ↦ μX {k} • (Measure.dirac k).prod (ν k)).map Prod.fst).real {x} =
        μX.real {x}) ∧
      (∀ x y, jointPMF (Measure.sum fun k ↦ μX {k} • (Measure.dirac k).prod (ν k))
        Prod.fst Prod.snd x y = μX.real {x} * (ν x).real {y}) ∧
      (∀ x y, μX.real {x} ≠ 0 → condPMF (Measure.sum fun k ↦ μX {k} • (Measure.dirac k).prod (ν k))
        Prod.snd Prod.fst y x = (ν x).real {y}) := by
  have huniv : (Measure.sum fun k ↦ μX {k} • (Measure.dirac k).prod (ν k)) Set.univ = 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ, mul_one,
      smul_eq_mul, ← tsum_univ (fun k : ℕ ↦ μX {k})]
    simpa using tsum_measure_preimage_singleton (μ := μX) (f := id) Set.countable_univ
      (fun k _ ↦ measurableSet_singleton k)
  have hP : IsProbabilityMeasure (Measure.sum fun k ↦ μX {k} • (Measure.dirac k).prod (ν k)) :=
    ⟨huniv⟩
  have hmarg : ∀ x,
      ((Measure.sum fun k ↦ μX {k} • (Measure.dirac k).prod (ν k)).map Prod.fst).real {x} =
        μX.real {x} := fun x ↦ by
    rw [measureReal_def, Measure.map_apply measurable_fst (measurableSet_singleton x),
      Measure.sum_apply _ (measurable_fst (measurableSet_singleton x))]
    have hpre : (Prod.fst : ℕ × ℕ → ℕ) ⁻¹' {x} = ({x} : Set ℕ) ×ˢ Set.univ := by ext p; simp
    have ht : ∀ k : ℕ, (μX {k} • (Measure.dirac k).prod (ν k)) (Prod.fst ⁻¹' {x}) =
        if k = x then μX {x} else 0 := fun k ↦ by
      rw [smul_apply, hpre, Measure.prod_prod, measure_univ, mul_one,
        Measure.dirac_apply' _ (measurableSet_singleton x)]
      by_cases hkx : k = x <;> simp [hkx]
    simp_rw [ht, tsum_ite_eq, ← measureReal_def]
  have hjoint : ∀ x y, jointPMF (Measure.sum fun k ↦ μX {k} • (Measure.dirac k).prod (ν k))
      Prod.fst Prod.snd x y = μX.real {x} * (ν x).real {y} := fun x y ↦ by
    rw [jointPMF_apply, show (Measure.sum fun k ↦ μX {k} • (Measure.dirac k).prod (ν k)).map
      (fun ω : ℕ × ℕ ↦ (ω.1, ω.2)) = _ from Measure.map_id, measureReal_def,
      Measure.sum_apply _ (measurableSet_singleton (x, y))]
    have ht : ∀ k : ℕ, (μX {k} • (Measure.dirac k).prod (ν k)) {(x, y)} =
        if k = x then μX {x} * (ν x) {y} else 0 := fun k ↦ by
      rw [smul_apply, ← Set.singleton_prod_singleton, Measure.prod_prod,
        Measure.dirac_apply' _ (measurableSet_singleton x)]
      by_cases hkx : k = x <;> simp [hkx]
    simp_rw [ht, tsum_ite_eq, ENNReal.toReal_mul, ← measureReal_def]
  refine ⟨hP, hmarg, hjoint, fun x y hx ↦ ?_⟩
  rw [condPMF_eq_div measurable_snd measurable_fst, jointPMF_eq_inter
    measurable_snd.aemeasurable measurable_fst.aemeasurable, Set.inter_comm,
    ← jointPMF_eq_inter measurable_fst.aemeasurable measurable_snd.aemeasurable,
    hjoint x y, hmarg x, mul_div_cancel_left₀ _ hx]

/-- Professor May example (`ex:may-01`, `JPMF-04.png`): joint PMF table and marginals. -/
theorem profMay_jointPMF :
    let q : I := ⟨1 / 4, by norm_num, by norm_num⟩
    let μX : Measure ℕ := Measure.uniformOfFinset (Finset.Icc 0 2)
    let μ : Measure (ℕ × ℕ) := Measure.sum fun x ↦ μX {x} • (Measure.dirac x).prod Bin(x, q)
    IsProbabilityMeasure μ ∧
      (∀ x : ℕ, (μ.map Prod.fst).real {x} = if x ∈ Finset.Icc 0 2 then 1 / 3 else 0) ∧
      (∀ x ∈ Finset.Icc 0 2, ∀ y : ℕ, condPMF μ Prod.snd Prod.fst y x = Bin(x, q).real {y}) ∧
      jointPMF μ Prod.fst Prod.snd 0 0 = 16 / 48 ∧ jointPMF μ Prod.fst Prod.snd 0 1 = 0 ∧
      jointPMF μ Prod.fst Prod.snd 0 2 = 0 ∧ jointPMF μ Prod.fst Prod.snd 1 0 = 12 / 48 ∧
      jointPMF μ Prod.fst Prod.snd 1 1 = 4 / 48 ∧ jointPMF μ Prod.fst Prod.snd 1 2 = 0 ∧
      jointPMF μ Prod.fst Prod.snd 2 0 = 9 / 48 ∧ jointPMF μ Prod.fst Prod.snd 2 1 = 6 / 48 ∧
      jointPMF μ Prod.fst Prod.snd 2 2 = 1 / 48 := by
  intro q μX μ
  have hμX : IsProbabilityMeasure μX := by
    rw [show μX = uniformOn (Finset.Icc 0 2 : Set ℕ) from
      (Finset.uniformOn_coe_finset_eq_uniformOfFinset _).symm]
    exact isProbabilityMeasure_uniformOn (Finset.finite_toSet _) ⟨0, by simp⟩
  have hmix := discreteMixture_props μX (fun x ↦ Bin(x, q))
  have hmx : ∀ x : ℕ, μX.real {x} = if x ∈ Finset.Icc 0 2 then 1 / 3 else 0 := fun x ↦ by
    rw [measureReal_def, Measure.uniformOfFinset_apply_singleton,
      show (Finset.Icc 0 2).card = 3 by decide]
    by_cases hx : x ∈ Finset.Icc 0 2 <;> simp [hx]
  refine ⟨hmix.1, fun x ↦ (hmix.2.1 x).trans (hmx x), fun x hx y ↦
    hmix.2.2.2 x y (by rw [hmx x]; simp [hx]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [μ]; rw [hmix.2.2.1, hmx, (binomial_pmf_eq _ _ q).1]; norm_num [q])

/-- Binary string posterior (`dist.tex:796-829`): `L ~ Unif{1..10}`, `X|L=ℓ ~ Bin(ℓ, 1/2)`. -/
theorem binaryString_posterior :
    let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
    let μL : Measure ℕ := Measure.uniformOfFinset (Finset.Icc 1 10)
    let μ : Measure (ℕ × ℕ) := Measure.sum fun ℓ ↦ μL {ℓ} • (Measure.dirac ℓ).prod Bin(ℓ, half)
    IsProbabilityMeasure μ ∧
      (∀ ℓ : ℕ, (μ.map Prod.fst).real {ℓ} = if ℓ ∈ Finset.Icc 1 10 then 1 / 10 else 0) ∧
      (∀ ℓ ∈ Finset.Icc 1 10, ∀ x : ℕ, condPMF μ Prod.snd Prod.fst x ℓ =
        if x ≤ ℓ then (ℓ.choose x : ℝ) * (1 / 2 : ℝ) ^ ℓ else 0) ∧
      (μ.map Prod.snd).real {4} =
        ∑ ℓ ∈ Finset.Icc 1 10, (1 / 10 : ℝ) * ((ℓ.choose 4 : ℝ) * (1 / 2 : ℝ) ^ ℓ) ∧
      0 < (μ.map Prod.snd).real {4} ∧
      (∀ ℓ : ℕ, condPMF μ Prod.fst Prod.snd ℓ 4 =
        if ℓ ∈ Finset.Icc 1 10 then
          ((1 / 10 : ℝ) * ((ℓ.choose 4 : ℝ) * (1 / 2 : ℝ) ^ ℓ)) / (μ.map Prod.snd).real {4}
        else 0) := by
  intro half μL μ
  have hμL : IsProbabilityMeasure μL := by
    rw [show μL = uniformOn (Finset.Icc 1 10 : Set ℕ) from
      (Finset.uniformOn_coe_finset_eq_uniformOfFinset _).symm]
    exact isProbabilityMeasure_uniformOn (Finset.finite_toSet _) ⟨1, by simp⟩
  have hmix := discreteMixture_props μL (fun ℓ ↦ Bin(ℓ, half))
  have hmL : ∀ ℓ : ℕ, μL.real {ℓ} = if ℓ ∈ Finset.Icc 1 10 then 1 / 10 else 0 := fun ℓ ↦ by
    rw [measureReal_def, Measure.uniformOfFinset_apply_singleton,
      show (Finset.Icc 1 10).card = 10 by decide]
    by_cases hℓ : ℓ ∈ Finset.Icc 1 10 <;> simp [hℓ]
  have hbin : ∀ ℓ x : ℕ, Bin(ℓ, half).real {x} =
      if x ≤ ℓ then (ℓ.choose x : ℝ) * (1 / 2 : ℝ) ^ ℓ else 0 := fun ℓ x ↦ by
    by_cases hxℓ : x ≤ ℓ
    · simp only [hxℓ, ite_true]; rw [(binomial_pmf_eq ℓ x half).1]
      simp only [half, one_div]; rw [show (1 - (2⁻¹ : ℝ)) = 2⁻¹ by norm_num, mul_assoc,
        ← pow_add, Nat.add_sub_cancel' hxℓ]
    · simp only [hxℓ, ite_false]; exact (binomial_pmf_eq ℓ x half).2 (by omega)
  have hjoint4 : ∀ ℓ : ℕ, jointPMF μ Prod.fst Prod.snd ℓ 4 =
      if ℓ ∈ Finset.Icc 1 10 then (1 / 10 : ℝ) * ((ℓ.choose 4 : ℝ) * (1 / 2 : ℝ) ^ ℓ) else 0 :=
    fun ℓ ↦ by
      dsimp only [μ]; rw [hmix.2.2.1 ℓ 4, hmL ℓ, hbin ℓ 4]
      by_cases hℓ : ℓ ∈ Finset.Icc 1 10
      · simp only [hℓ, ite_true]
        by_cases h4 : 4 ≤ ℓ
        · simp [h4]
        · have hch : ℓ.choose 4 = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp only [h4, ite_false, hch, Nat.cast_zero, zero_mul, mul_zero]
      · simp [hℓ]
  have hX4 : (μ.map Prod.snd).real {4} =
      ∑ ℓ ∈ Finset.Icc 1 10, (1 / 10 : ℝ) * ((ℓ.choose 4 : ℝ) * (1 / 2 : ℝ) ^ ℓ) := by
    have h := hmix.1
    rw [((marginalPMF_eq_tsum measurable_fst.aemeasurable measurable_snd.aemeasurable
      Set.countable_univ Set.countable_univ (Eventually.of_forall fun _ ↦ Set.mem_univ _)
      (Eventually.of_forall fun _ ↦ Set.mem_univ _)).2 4).2,
      show (∑' x : (Set.univ : Set ℕ), jointPMF μ Prod.fst Prod.snd x.1 4) =
          ∑' ℓ : ℕ, jointPMF μ Prod.fst Prod.snd ℓ 4 from
        (Equiv.Set.univ ℕ).tsum_eq fun ℓ ↦ jointPMF μ Prod.fst Prod.snd ℓ 4]
    simp_rw [hjoint4]
    rw [tsum_eq_sum (s := Finset.Icc 1 10) fun ℓ hℓ ↦ ite_eq_right hℓ]
    exact Finset.sum_congr rfl fun ℓ hℓ ↦ ite_eq_left hℓ
  have hpos : 0 < (μ.map Prod.snd).real {4} := by
    rw [hX4]; exact Finset.sum_pos' (fun ℓ _ ↦ by positivity) ⟨4, by simp, by norm_num⟩
  refine ⟨hmix.1, fun ℓ ↦ (hmix.2.1 ℓ).trans (hmL ℓ), fun ℓ hℓ x ↦ ?_, hX4, hpos, fun ℓ ↦ ?_⟩
  · dsimp only [μ]; rw [hmix.2.2.2 ℓ x (by rw [hmL ℓ]; simp [hℓ]), hbin ℓ x]
  · have h := hmix.1; dsimp only [μ] at h ⊢
    rw [condPMF_eq_div measurable_fst measurable_snd, hjoint4 ℓ]
    by_cases hℓ : ℓ ∈ Finset.Icc 1 10 <;> simp [hℓ]

/-- Independence of discrete RVs via joint PMF factorization and conditional PMFs
(`dist.tex:831-837`). -/
theorem discrete_indepFun_iff {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y)
    {SX : Set α} {SY : Set β} (hSX : SX.Countable) (hSY : SY.Countable)
    (hsuppX : ∀ᵐ ω ∂P, X ω ∈ SX) (hsuppY : ∀ᵐ ω ∂P, Y ω ∈ SY) :
    (X ⟂ᵢ[P] Y ↔ ∀ x y, jointPMF P X Y x y = (P.map X).real {x} * (P.map Y).real {y}) ∧
      (X ⟂ᵢ[P] Y ↔ ∀ x y, P (Y ⁻¹' {y}) ≠ 0 → condPMF P X Y x y = (P.map X).real {x}) := by
  have hprod : X ⟂ᵢ[P] Y ↔
      ∀ x y, jointPMF P X Y x y = (P.map X).real {x} * (P.map Y).real {y} := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
    refine ⟨fun heq x y ↦ by
      rw [jointPMF_apply, heq, ← Set.singleton_prod_singleton, measureReal_prod_prod],
      fun hfac ↦ ?_⟩
    let μ₁ := P.map (fun ω ↦ (X ω, Y ω))
    let μ₂ := (P.map X).prod (P.map Y)
    have hP1 : IsProbabilityMeasure μ₁ :=
      (Measure.isProbabilityMeasure_map_iff (hX.prodMk hY).aemeasurable).mpr inferInstance
    have hP2 : IsProbabilityMeasure μ₂ := inferInstance
    have hs1 : ∀ᵐ z ∂μ₁, z ∈ SX ×ˢ SY :=
      (ae_map_iff (hX.prodMk hY).aemeasurable (hSX.prod hSY).measurableSet).mpr
        (by filter_upwards [hsuppX, hsuppY] with ω hx hy; exact ⟨hx, hy⟩)
    have hs2 : ∀ᵐ z ∂μ₂, z ∈ SX ×ˢ SY := by
      rw [ae_iff, show {a | a ∉ SX ×ˢ SY} = (SX ×ˢ SY)ᶜ from rfl, Set.compl_prod_eq_union]
      refine measure_union_null ?_ ?_ <;> rw [Measure.prod_prod]
      · have hzero : (Measure.map X P) SXᶜ = 0 :=
          ae_iff.mp ((ae_map_iff hX.aemeasurable hSX.measurableSet).mpr hsuppX)
        rw [hzero, zero_mul]
      · have hzero : (Measure.map Y P) SYᶜ = 0 :=
          ae_iff.mp ((ae_map_iff hY.aemeasurable hSY.measurableSet).mpr hsuppY)
        rw [hzero, mul_zero]
    refine Measure.ext fun B _ ↦ (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (measure_ne_top _ _)).mp ?_
    change μ₁.real B = μ₂.real B
    rw [← Measure.map_id (μ := μ₁), ← Measure.map_id (μ := μ₂),
      (discretePMF_measureReal_eq_tsum aemeasurable_id (hSX.prod hSY) hs1 B).2,
      (discretePMF_measureReal_eq_tsum aemeasurable_id (hSX.prod hSY) hs2 B).2]
    refine tsum_congr fun z ↦ ?_
    rw [Measure.map_id, Measure.map_id]
    exact (jointPMF_apply P X Y z.1.1 z.1.2).symm.trans ((hfac z.1.1 z.1.2).trans (by
      rw [← Set.singleton_prod_singleton, measureReal_prod_prod]))
  refine ⟨hprod, hprod.trans ⟨fun hfac x y hy ↦ ?_, fun hcond x y ↦ ?_⟩⟩
  · rw [condPMF_eq_div hX hY, hfac x y, mul_div_cancel_right₀]
    rw [measureReal_def, Measure.map_apply hY (measurableSet_singleton y), ← measureReal_def]
    exact (measureReal_ne_zero_iff (measure_ne_top _ _)).mpr hy
  · by_cases hy : P (Y ⁻¹' {y}) = 0
    · have hmy : (P.map Y).real {y} = 0 := by
        rw [measureReal_def, Measure.map_apply hY (measurableSet_singleton y),
          hy, ENNReal.toReal_zero]
      rw [hmy, mul_zero, jointPMF_eq_inter hX.aemeasurable hY.aemeasurable, measureReal_eq_zero_iff]
      exact measure_mono_null Set.inter_subset_right hy
    · rw [(jointPMF_chainRule hX hY x y).1, hcond x y hy, mul_comm]

/-- On two dice, `(X, Y)` are independent (`tab:jpmfdice-04`) while `(X, X + Y)` are dependent
(`tab:jpmfdice-05`), plus the erratum for `tab:jpmfdice-04` (`dist.tex:855-867`). -/
theorem twoDice_indep_and_sum_dep :
    (Prod.fst ⟂ᵢ[twoDiceMeasure] Prod.snd) ∧
      ¬ (Prod.fst ⟂ᵢ[twoDiceMeasure] (fun ω : ℤ × ℤ ↦ ω.1 + ω.2)) ∧
      (∀ i ∈ Finset.Icc (1 : ℤ) 6,
        (twoDiceMeasure.map Prod.fst).real {i} = 1 / 6 ∧
          (twoDiceMeasure.map Prod.fst).real {i} ≠ 1 / 36 ∧
          (twoDiceMeasure.map Prod.snd).real {i} = 1 / 6 ∧
          (twoDiceMeasure.map Prod.snd).real {i} ≠ 1 / 36) ∧
      (∑ _i ∈ Finset.Icc (1 : ℤ) 6, (1 / 36 : ℝ)) ≠ 1 := by
  have h1 := isProbabilityMeasure_unifDie
  have h2 := isProbabilityMeasure_twoDice
  have hind : Prod.fst ⟂ᵢ[twoDiceMeasure] Prod.snd := by
    rw [twoDiceMeasure]; exact indepFun_prod₀ measurable_id.aemeasurable measurable_id.aemeasurable
  have hdep : ¬ (Prod.fst ⟂ᵢ[twoDiceMeasure] (fun ω : ℤ × ℤ ↦ ω.1 + ω.2)) := fun h ↦ by
    have hfac := congrArg (fun m : Measure (ℤ × ℤ) ↦ m.real {(1, 8)})
      ((indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        Measurable.of_discrete.aemeasurable).mp h)
    conv_rhs at hfac => rw [← Set.singleton_prod_singleton, measureReal_prod_prod]
    rw [show (twoDiceMeasure.map (fun ω : ℤ × ℤ ↦ (ω.1, ω.1 + ω.2))).real {(1, 8)} =
      jointPMF twoDiceMeasure Prod.fst (fun ω : ℤ × ℤ ↦ ω.1 + ω.2) 1 8 from rfl,
      twoDice_sum_jointPMF_and_marginals.1 1 8, twoDice_jointPMF_and_diff.1,
      twoDice_sum_jointPMF_and_marginals.2.1 1, twoDice_sum_jointPMF_and_marginals.2.2.1 8] at hfac
    norm_num at hfac
  have hsnd : ∀ i : ℤ, (twoDiceMeasure.map Prod.snd).real {i} =
      (twoDiceMeasure.map Prod.fst).real {i} := fun i ↦ by
    rw [twoDiceMeasure, Measure.map_fst_prod, Measure.map_snd_prod]
  refine ⟨hind, hdep, fun i hi ↦ ?_,
    by norm_num [show (Finset.Icc (1 : ℤ) 6).card = 6 by decide]⟩
  have hfst : (twoDiceMeasure.map Prod.fst).real {i} = 1 / 6 := by
    rw [twoDice_sum_jointPMF_and_marginals.2.1 i]; simp [hi]
  exact ⟨hfst, by linarith, (hsnd i).trans hfst, by rw [hsnd i, hfst]; norm_num⟩

/-- Two-step biased coin experiment (`p = 1 / 4`, `dist.tex:925-947`): `X ~ Geo_trial(1/4)` and
`Y | X = x ~ Bin(x, 1/4)`. -/
theorem biasedCoin_twoStep_jointPMF :
    let q : I := ⟨1 / 4, by norm_num, by norm_num⟩
    let μX : Measure ℕ := (geometricMeasure q).map (· + 1)
    let μ : Measure (ℕ × ℕ) := Measure.sum fun x : ℕ ↦ μX {x} • (Measure.dirac x).prod Bin(x, q)
    IsProbabilityMeasure μ ∧
      (∀ x : ℕ, (μ.map Prod.fst).real {x} =
        if 1 ≤ x then (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (x - 1) else 0) ∧
      (∀ x : ℕ, 1 ≤ x → ∀ y : ℕ, condPMF μ Prod.snd Prod.fst y x =
        (x.choose y : ℝ) * (1 / 4 : ℝ) ^ y * (3 / 4 : ℝ) ^ (x - y)) ∧
      (∀ x y : ℕ, 1 ≤ x → jointPMF μ Prod.fst Prod.snd x y =
        (x.choose y : ℝ) * (1 / 4 : ℝ) ^ y * (3 / 4 : ℝ) ^ (x - y) *
          ((3 / 4 : ℝ) ^ (x - 1) * (1 / 4 : ℝ))) := by
  intro q μX μ
  have hq0 : q ≠ 0 := by intro h; have := congrArg Subtype.val h; norm_num [q] at this
  have hgeo := geometric_trial_first_success_pmf hq0
  have hμX : IsProbabilityMeasure μX := hgeo.1
  have hmix := discreteMixture_props μX (fun x ↦ Bin(x, q))
  have hmX : ∀ x : ℕ, μX.real {x} = if 1 ≤ x then (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (x - 1) else 0 :=
    fun x ↦ by
    by_cases hx : 1 ≤ x
    · simp only [hx, ite_true]; rw [hgeo.2.2.1 x hx]; norm_num [q]
    · simp only [hx, ite_false]; rw [show x = 0 by omega, hgeo.2.1]
  refine ⟨hmix.1, fun x ↦ (hmix.2.1 x).trans (hmX x), fun x hx y ↦ ?_, fun x y hx ↦ ?_⟩
  · dsimp only [μ]
    rw [hmix.2.2.2 x y (by rw [hmX x]; simp only [hx, ite_true]; positivity),
      (binomial_pmf_eq x y q).1]; norm_num [q]
  · dsimp only [μ]
    rw [hmix.2.2.1 x y, hmX x]; simp only [hx, ite_true]
    rw [(binomial_pmf_eq x y q).1]; norm_num [q]; ring

end ConditionalPMFAndBayes

end Papers.arxiv_2401_08622
