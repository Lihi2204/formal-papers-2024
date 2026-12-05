module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Leonardo N. Coregliano, Jarosław Swaczyna, and Agnieszka Widz, "How to Get the Random Graph with
Non-Uniform Probabilities?", arXiv:2405.16142, https://arxiv.org/abs/2405.16142, published in
The Electronic Journal of Combinatorics (2025), https://doi.org/10.37236/12960. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.Defs
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Combinatorics.SimpleGraph.ExtensionProperty

import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Canonical Bernoulli Product Measure for Non-Uniform Random Graphs and Hypergraphs

This module builds the canonical probability space on edge- and hyperedge-indicator configurations
`E → Bool` with independent, non-uniform Bernoulli coordinate probabilities `q : E → unitInterval`,
using Mathlib's `MeasureTheory.Measure.infinitePi` and `ProbabilityTheory.bernoulliMeasure`.

It establishes exact probabilities, measurability, mutual independence on pairwise disjoint
coordinate supports, and both first and second Borel–Cantelli lemmas for finite cylinder events
`edgePatternEvent S T`. It then defines the canonical extraction maps from edge-indicator
configurations to `SimpleGraph V` and spanning `t`-uniform `Hypergraph V`, proves the `t = 2`
correspondence, and proves measurability of the extension-property event on countable vertex types.

## Main declarations

- `ProbabilityTheory.bernoulliProductMeasure`: canonical product probability measure on `E → Bool`
  with independent Bernoulli coordinates.
- `ProbabilityTheory.bernoulliProductMeasureOfReal`: convenience constructor from a real-valued
  probability assignment `q : E → ℝ` taking values in `[0, 1]`.
- `ProbabilityTheory.edgePatternEvent`: cylinder event prescribing present coordinates `S` and
  absent coordinates `T`.
- `ProbabilityTheory.measurableSet_edgePatternEvent`,
  `ProbabilityTheory.bernoulliProductMeasure_edgePatternEvent`,
  `ProbabilityTheory.iIndepSet_edgePatternEvent`: measurability, exact probability, and mutual
  independence on pairwise disjoint supports.
- `ProbabilityTheory.bernoulliProductMeasure_infinite_edgePatternEvent_eq_one`,
  `ProbabilityTheory.bernoulliProductMeasure_exists_edgePatternEvent_eq_one`,
  `ProbabilityTheory.bernoulliProductMeasure_infinite_edgePatternEvent_eq_zero`,
  `ProbabilityTheory.ae_finite_edgePatternEvent`: second and first Borel–Cantelli consequences for
  cylinder events.
- `ProbabilityTheory.randomSimpleGraph`: simple graph extracted from an edge-indicator
  configuration on `2`-element subsets of `V`.
- `ProbabilityTheory.randomUniformHypergraph`: spanning `t`-uniform hypergraph extracted from a
  hyperedge-indicator configuration on `t`-element subsets of `V`.
- `ProbabilityTheory.isUniform_randomUniformHypergraph`,
  `ProbabilityTheory.measurableSet_hasExtensionProperty_randomSimpleGraph`,
  `ProbabilityTheory.insert_singleton_mem_randomUniformHypergraph_two_iff`: uniformity,
  measurability of the extension property on countable vertex types, and the `t = 2` graph bridge.

## Source correspondence

- `\label{QM}` (`main.tex`): canonical independent non-uniform
  edge probability model `ProbabilityTheory.bernoulliProductMeasure` and
  `ProbabilityTheory.randomSimpleGraph`.
- `\label{mainthm}`, `\label{tstar}`, `\label{RHP1}`: independent cylinder events, Borel–Cantelli
  criteria, and random `t`-uniform hypergraph carrier `ProbabilityTheory.randomUniformHypergraph`.

-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Hypergraph unitInterval

namespace Papers.arxiv_2405_16142

namespace ProbabilityTheory

/-! ### Independent Bernoulli product measure -/

section BernoulliProduct

/-- The canonical product probability measure on `E → Bool` where each coordinate `e : E`
independently takes value `true` with probability `q e` and `false` with probability
`1 - q e`. -/
noncomputable def bernoulliProductMeasure {E : Type*} (q : E → I) : Measure (E → Bool) :=
  Measure.infinitePi fun e ↦ _root_.ProbabilityTheory.bernoulliMeasure true false (q e)

/-- Definitional unfolding of `bernoulliProductMeasure`. -/
theorem bernoulliProductMeasure_def {E : Type*} (q : E → I) :
    bernoulliProductMeasure q =
      Measure.infinitePi fun e ↦ _root_.ProbabilityTheory.bernoulliMeasure true false (q e) :=
  rfl

/-- `bernoulliProductMeasure q` is a probability measure on `E → Bool`. -/
instance instIsProbabilityMeasureBernoulliProductMeasure {E : Type*} (q : E → I) :
    IsProbabilityMeasure (bernoulliProductMeasure q) := by
  rw [bernoulliProductMeasure_def]
  infer_instance

/-- Convenience constructor building `bernoulliProductMeasure` from a real-valued probability
assignment `q : E → ℝ` taking values in `[0, 1]`. -/
noncomputable def bernoulliProductMeasureOfReal {E : Type*} (q : E → ℝ)
    (hq : ∀ e, q e ∈ Set.Icc (0 : ℝ) 1) : Measure (E → Bool) :=
  bernoulliProductMeasure fun e ↦ ⟨q e, hq e⟩

/-- Definitional unfolding of `bernoulliProductMeasureOfReal`. -/
theorem bernoulliProductMeasureOfReal_def {E : Type*} (q : E → ℝ)
    (hq : ∀ e, q e ∈ Set.Icc (0 : ℝ) 1) :
    bernoulliProductMeasureOfReal q hq = bernoulliProductMeasure fun e ↦ ⟨q e, hq e⟩ :=
  rfl

/-- `bernoulliProductMeasureOfReal q hq` is a probability measure on `E → Bool`. -/
instance instIsProbabilityMeasureBernoulliProductMeasureOfReal {E : Type*} (q : E → ℝ)
    (hq : ∀ e, q e ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliProductMeasureOfReal q hq) := by
  rw [bernoulliProductMeasureOfReal_def]
  infer_instance

end BernoulliProduct

/-! ### Cylinder events, exact probabilities, and independence -/

section EdgePatternEvent

/-- The event in `E → Bool` that every coordinate in `S` is present (`true`) and every coordinate
in `T` is absent (`false`). -/
def edgePatternEvent {E : Type*} (S T : Finset E) : Set (E → Bool) :=
  {ω | (∀ e ∈ S, ω e = true) ∧ (∀ e ∈ T, ω e = false)}

/-- Definitional unfolding of `edgePatternEvent`. -/
theorem edgePatternEvent_def {E : Type*} (S T : Finset E) :
    edgePatternEvent S T = {ω | (∀ e ∈ S, ω e = true) ∧ (∀ e ∈ T, ω e = false)} :=
  rfl

/-- Membership characterization for `edgePatternEvent`. -/
@[simp, grind =]
theorem mem_edgePatternEvent_iff {E : Type*} {S T : Finset E} {ω : E → Bool} :
    ω ∈ edgePatternEvent S T ↔ (∀ e ∈ S, ω e = true) ∧ (∀ e ∈ T, ω e = false) :=
  Iff.rfl

/-- The empty cylinder event `edgePatternEvent ∅ ∅` is the whole space `Set.univ`. -/
@[simp]
theorem edgePatternEvent_empty_empty {E : Type*} :
    edgePatternEvent (∅ : Finset E) ∅ = Set.univ := by
  ext ω
  simp

/-- The single-coordinate presence event `edgePatternEvent {e} ∅` is `{ω | ω e = true}`. -/
@[simp]
theorem edgePatternEvent_singleton_empty {E : Type*} (e : E) :
    edgePatternEvent {e} ∅ = {ω : E → Bool | ω e = true} := by
  ext ω
  simp

/-- The single-coordinate absence event `edgePatternEvent ∅ {e}` is `{ω | ω e = false}`. -/
@[simp]
theorem edgePatternEvent_empty_singleton {E : Type*} (e : E) :
    edgePatternEvent ∅ {e} = {ω : E → Bool | ω e = false} := by
  ext ω
  simp

/-- Any finite intersection of cylinder events `edgePatternEvent (S i) (T i)` equals the cylinder
event on the unions `J.biUnion S` and `J.biUnion T`. -/
theorem biInter_edgePatternEvent {E ι : Type*} [DecidableEq E]
    (J : Finset ι) (S T : ι → Finset E) :
    (⋂ i ∈ J, edgePatternEvent (S i) (T i)) =
      edgePatternEvent (J.biUnion S) (J.biUnion T) := by
  ext ω
  simp only [Set.mem_iInter, mem_edgePatternEvent_iff, Finset.mem_biUnion, forall_exists_index,
    and_imp]
  constructor
  · intro h
    exact ⟨fun e i hi he ↦ (h i hi).1 e he, fun e i hi he ↦ (h i hi).2 e he⟩
  · intro ⟨hS, hT⟩ i hi
    exact ⟨fun e he ↦ hS e i hi he, fun e he ↦ hT e i hi he⟩

private lemma edgePatternEvent_eq_pi {E : Type*} [DecidableEq E]
    {S T : Finset E} (hST : Disjoint S T) :
    edgePatternEvent S T =
      Set.pi (↑(S ∪ T) : Set E) (fun e ↦ if e ∈ S then ({true} : Set Bool) else {false}) := by
  ext ω
  simp only [mem_edgePatternEvent_iff, Set.mem_pi, Finset.coe_union, Set.mem_union,
    Finset.mem_coe]
  constructor
  · rintro ⟨hS, hT⟩ e (heS | heT)
    · simp [heS, hS e heS]
    · have hnotS : e ∉ S := Finset.disjoint_right.mp hST heT
      simp [hnotS, hT e heT]
  · intro h
    refine ⟨fun e heS ↦ ?_, fun e heT ↦ ?_⟩
    · have h1 := h e (Or.inl heS)
      simpa [heS] using h1
    · have hnotS : e ∉ S := Finset.disjoint_right.mp hST heT
      have h2 := h e (Or.inr heT)
      simpa [hnotS] using h2

/-- Every cylinder event `edgePatternEvent S T` is measurable in the product `σ`-algebra on
`E → Bool`. -/
theorem measurableSet_edgePatternEvent {E : Type*} (S T : Finset E) :
    MeasurableSet (edgePatternEvent S T) := by
  have heq : edgePatternEvent S T =
      (⋂ e ∈ S, (fun ω : E → Bool ↦ ω e) ⁻¹' {true}) ∩
      (⋂ e ∈ T, (fun ω : E → Bool ↦ ω e) ⁻¹' {false}) := by
    ext ω
    simp
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · refine Finset.measurableSet_biInter S fun e _ ↦ ?_
    exact (measurable_pi_apply e) (MeasurableSet.singleton true)
  · refine Finset.measurableSet_biInter T fun e _ ↦ ?_
    exact (measurable_pi_apply e) (MeasurableSet.singleton false)

/-- Exact probability of a cylinder event `edgePatternEvent S T` when `S` and `T` are disjoint. -/
theorem bernoulliProductMeasure_edgePatternEvent {E : Type*}
    (q : E → I) {S T : Finset E} (hST : Disjoint S T) :
    bernoulliProductMeasure q (edgePatternEvent S T) =
      (∏ e ∈ S, ENNReal.ofReal (q e : ℝ)) * (∏ e ∈ T, ENNReal.ofReal (1 - (q e : ℝ))) := by
  classical
  rw [edgePatternEvent_eq_pi hST, bernoulliProductMeasure_def,
    Measure.infinitePi_pi _ (fun e _ ↦ MeasurableSet.of_discrete)]
  rw [Finset.prod_union hST]
  congr 1
  · refine Finset.prod_congr rfl fun e heS ↦ ?_
    simp only [ite_eq_left heS]
    rw [_root_.ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem (q e)
      MeasurableSet.of_discrete (Set.mem_singleton true) (by simp)]
    rw [ENNReal.ofReal_eq_coe_nnreal (unitInterval.nonneg (q e))]
    rfl
  · refine Finset.prod_congr rfl fun e heT ↦ ?_
    have hnotS : e ∉ S := Finset.disjoint_right.mp hST heT
    simp only [ite_eq_right hnotS]
    rw [_root_.ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem (q e)
      MeasurableSet.of_discrete (by simp) (Set.mem_singleton false)]
    have hsub : 0 ≤ 1 - (q e : ℝ) := sub_nonneg.mpr (unitInterval.le_one (q e))
    rw [ENNReal.ofReal_eq_coe_nnreal hsub]
    rfl

/-- Exact probability of `edgePatternEvent S T` written as `ENNReal.ofReal` of the real product. -/
theorem bernoulliProductMeasure_edgePatternEvent_ofReal {E : Type*}
    (q : E → I) {S T : Finset E} (hST : Disjoint S T) :
    bernoulliProductMeasure q (edgePatternEvent S T) =
      ENNReal.ofReal ((∏ e ∈ S, (q e : ℝ)) * (∏ e ∈ T, (1 - (q e : ℝ)))) := by
  rw [bernoulliProductMeasure_edgePatternEvent q hST]
  have hS : ∀ e ∈ S, 0 ≤ (q e : ℝ) := fun e _ ↦ unitInterval.nonneg (q e)
  have hT : ∀ e ∈ T, 0 ≤ 1 - (q e : ℝ) := fun e _ ↦ sub_nonneg.mpr (unitInterval.le_one (q e))
  rw [← ENNReal.ofReal_prod_of_nonneg hS, ← ENNReal.ofReal_prod_of_nonneg hT,
    ← ENNReal.ofReal_mul (Finset.prod_nonneg hS)]

/-- Exact probability that a single coordinate `e` is `true` under `bernoulliProductMeasure q`. -/
@[simp]
theorem bernoulliProductMeasure_eval_true {E : Type*} (q : E → I) (e : E) :
    bernoulliProductMeasure q {ω | ω e = true} = ENNReal.ofReal (q e : ℝ) := by
  have h := bernoulliProductMeasure_edgePatternEvent q (S := {e}) (T := ∅)
    (Finset.disjoint_empty_right {e})
  simpa using h

/-- Exact probability that a single coordinate `e` is `false` under `bernoulliProductMeasure q`. -/
@[simp]
theorem bernoulliProductMeasure_eval_false {E : Type*} (q : E → I) (e : E) :
    bernoulliProductMeasure q {ω | ω e = false} = ENNReal.ofReal (1 - (q e : ℝ)) := by
  have h := bernoulliProductMeasure_edgePatternEvent q (S := ∅) (T := {e})
    (Finset.disjoint_empty_left {e})
  simpa using h

/-- Cylinder events `edgePatternEvent (S i) (T i)` on pairwise disjoint finite coordinate supports
`S i ∪ T i` are mutually independent under `bernoulliProductMeasure q`. -/
theorem iIndepSet_edgePatternEvent {E ι : Type*} [DecidableEq E]
    (q : E → I) (S T : ι → Finset E)
    (hdisj : Pairwise fun i j ↦ Disjoint (S i ∪ T i) (S j ∪ T j))
    (hST : ∀ i, Disjoint (S i) (T i)) :
    _root_.ProbabilityTheory.iIndepSet (fun i ↦ edgePatternEvent (S i) (T i))
      (bernoulliProductMeasure q) := by
  rw [_root_.ProbabilityTheory.iIndepSet_iff_meas_biInter
    (fun i ↦ measurableSet_edgePatternEvent (S i) (T i))]
  intro J
  rw [biInter_edgePatternEvent]
  have hdisjST : Disjoint (J.biUnion S) (J.biUnion T) := by
    rw [Finset.disjoint_biUnion_left]
    intro i _
    rw [Finset.disjoint_biUnion_right]
    intro j _
    by_cases hij : i = j
    · subst hij
      exact hST i
    · exact ((hdisj hij).mono_left Finset.subset_union_left).mono_right Finset.subset_union_right
  have hS_disj : Set.PairwiseDisjoint (J : Set ι) S := by
    intro i _ j _ hij
    exact ((hdisj hij).mono_left Finset.subset_union_left).mono_right Finset.subset_union_left
  have hT_disj : Set.PairwiseDisjoint (J : Set ι) T := by
    intro i _ j _ hij
    exact ((hdisj hij).mono_left Finset.subset_union_right).mono_right Finset.subset_union_right
  rw [bernoulliProductMeasure_edgePatternEvent q hdisjST,
    Finset.prod_biUnion hS_disj, Finset.prod_biUnion hT_disj, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [bernoulliProductMeasure_edgePatternEvent q (hST i)]

end EdgePatternEvent

/-! ### Borel–Cantelli lemmas for cylinder events -/

section BorelCantelli

private lemma setOf_infinite_eq_limsup {α : Type*} (s : ℕ → Set α) :
    {ω : α | {j : ℕ | ω ∈ s j}.Infinite} = limsup s atTop := by
  ext ω
  simp only [Set.mem_ofPred_eq, Filter.mem_limsup_iff_frequently_mem,
    Nat.frequently_atTop_iff_infinite]

private lemma tsum_ofReal_eq_top_of_not_summable {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hns : ¬ Summable f) : (∑' n, ENNReal.ofReal (f n)) = ∞ := by
  by_contra hne
  exact hns ((ENNReal.summable_toReal hne).congr fun n ↦ ENNReal.toReal_ofReal (hf n))

/-- **Second Borel–Cantelli lemma for cylinder events.** If `S j ∪ T j` are pairwise disjoint,
`Disjoint (S j) (T j)` for all `j`, and the series of cylinder probabilities diverges, then almost
surely infinitely many events `edgePatternEvent (S j) (T j)` occur. -/
theorem bernoulliProductMeasure_infinite_edgePatternEvent_eq_one {E : Type*} [DecidableEq E]
    (q : E → I) (S T : ℕ → Finset E)
    (hdisj : Pairwise fun i j ↦ Disjoint (S i ∪ T i) (S j ∪ T j))
    (hST : ∀ j, Disjoint (S j) (T j))
    (hdiv : ¬ Summable fun j ↦
      (∏ e ∈ S j, (q e : ℝ)) * (∏ e ∈ T j, (1 - (q e : ℝ)))) :
    bernoulliProductMeasure q {ω | {j : ℕ | ω ∈ edgePatternEvent (S j) (T j)}.Infinite} = 1 := by
  rw [setOf_infinite_eq_limsup]
  refine _root_.ProbabilityTheory.measure_limsup_eq_one
    (fun j ↦ measurableSet_edgePatternEvent (S j) (T j))
    (iIndepSet_edgePatternEvent q S T hdisj hST) ?_
  have hterm : ∀ j, bernoulliProductMeasure q (edgePatternEvent (S j) (T j)) =
      ENNReal.ofReal ((∏ e ∈ S j, (q e : ℝ)) * (∏ e ∈ T j, (1 - (q e : ℝ)))) :=
    fun j ↦ bernoulliProductMeasure_edgePatternEvent_ofReal q (hST j)
  simp_rw [hterm]
  refine tsum_ofReal_eq_top_of_not_summable (fun j ↦ ?_) hdiv
  exact mul_nonneg
    (Finset.prod_nonneg fun e _ ↦ unitInterval.nonneg (q e))
    (Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (unitInterval.le_one (q e)))

/-- Corollary of the second Borel–Cantelli lemma: under the same hypotheses, almost surely at least
one event `edgePatternEvent (S j) (T j)` occurs. -/
theorem bernoulliProductMeasure_exists_edgePatternEvent_eq_one {E : Type*} [DecidableEq E]
    (q : E → I) (S T : ℕ → Finset E)
    (hdisj : Pairwise fun i j ↦ Disjoint (S i ∪ T i) (S j ∪ T j))
    (hST : ∀ j, Disjoint (S j) (T j))
    (hdiv : ¬ Summable fun j ↦
      (∏ e ∈ S j, (q e : ℝ)) * (∏ e ∈ T j, (1 - (q e : ℝ)))) :
    bernoulliProductMeasure q {ω | ∃ j : ℕ, ω ∈ edgePatternEvent (S j) (T j)} = 1 := by
  refine le_antisymm (prob_le_one) ?_
  rw [← bernoulliProductMeasure_infinite_edgePatternEvent_eq_one q S T hdisj hST hdiv]
  refine measure_mono fun ω hω ↦ ?_
  obtain ⟨j, hj⟩ := hω.nonempty
  exact ⟨j, hj⟩

/-- **First Borel–Cantelli lemma for cylinder events (a.e. form).** If `Disjoint (S j) (T j)` for
every `j` and the series of cylinder probabilities converges, then almost surely only finitely many
events `edgePatternEvent (S j) (T j)` occur. -/
theorem ae_finite_edgePatternEvent {E : Type*}
    (q : E → I) (S T : ℕ → Finset E)
    (hST : ∀ j, Disjoint (S j) (T j))
    (hsum : Summable fun j ↦
      (∏ e ∈ S j, (q e : ℝ)) * (∏ e ∈ T j, (1 - (q e : ℝ)))) :
    ∀ᵐ ω ∂(bernoulliProductMeasure q), {j : ℕ | ω ∈ edgePatternEvent (S j) (T j)}.Finite := by
  refine MeasureTheory.ae_finite_setOfPred_mem ?_
  have hterm : ∀ j, bernoulliProductMeasure q (edgePatternEvent (S j) (T j)) =
      ENNReal.ofReal ((∏ e ∈ S j, (q e : ℝ)) * (∏ e ∈ T j, (1 - (q e : ℝ)))) :=
    fun j ↦ bernoulliProductMeasure_edgePatternEvent_ofReal q (hST j)
  simp_rw [hterm]
  exact hsum.tsum_ofReal_ne_top

/-- **First Borel–Cantelli lemma for cylinder events (measure-zero form).** Under the same
summability hypothesis, the event that infinitely many `edgePatternEvent (S j) (T j)` occur has
measure `0`. -/
theorem bernoulliProductMeasure_infinite_edgePatternEvent_eq_zero {E : Type*}
    (q : E → I) (S T : ℕ → Finset E)
    (hST : ∀ j, Disjoint (S j) (T j))
    (hsum : Summable fun j ↦
      (∏ e ∈ S j, (q e : ℝ)) * (∏ e ∈ T j, (1 - (q e : ℝ)))) :
    bernoulliProductMeasure q {ω | {j : ℕ | ω ∈ edgePatternEvent (S j) (T j)}.Infinite} = 0 := by
  have hae := ae_finite_edgePatternEvent q S T hST hsum
  rwa [ae_iff] at hae

end BorelCantelli

/-! ### Canonical random simple graphs and random `t`-uniform hypergraphs -/

section RandomGraphsAndHypergraphs

/-- The simple graph on `V` determined by an edge-indicator configuration `ω` on `2`-element
subsets of `V`. -/
def randomSimpleGraph {V : Type*} [DecidableEq V]
    (ω : {e : Finset V // e.card = 2} → Bool) : SimpleGraph V where
  Adj u v := ∃ h : u ≠ v, ω ⟨{u, v}, Finset.card_pair h⟩ = true
  symm := ⟨by
    rintro u v ⟨huv, hω⟩
    refine ⟨huv.symm, ?_⟩
    convert hω using 2
    exact Subtype.ext (Finset.pair_comm v u)⟩
  loopless := ⟨fun u ⟨h, _⟩ ↦ h rfl⟩

/-- Characterization of adjacency in `randomSimpleGraph ω`. -/
theorem randomSimpleGraph_adj {V : Type*} [DecidableEq V]
    (ω : {e : Finset V // e.card = 2} → Bool) {u v : V} :
    (randomSimpleGraph ω).Adj u v ↔ ∃ h : u ≠ v, ω ⟨{u, v}, Finset.card_pair h⟩ = true :=
  Iff.rfl

/-- For distinct vertices `u ≠ v`, adjacency in `randomSimpleGraph ω` holds iff the indicator of
`{u, v}` is `true`. -/
@[simp]
theorem randomSimpleGraph_adj_of_ne {V : Type*} [DecidableEq V]
    (ω : {e : Finset V // e.card = 2} → Bool) {u v : V} (h : u ≠ v) :
    (randomSimpleGraph ω).Adj u v ↔ ω ⟨{u, v}, Finset.card_pair h⟩ = true :=
  ⟨fun ⟨_, hω⟩ ↦ hω, fun hω ↦ ⟨h, hω⟩⟩

/-- For distinct vertices `u ≠ v`, non-adjacency in `randomSimpleGraph ω` holds iff the indicator of
`{u, v}` is `false`. -/
theorem not_randomSimpleGraph_adj_of_ne {V : Type*} [DecidableEq V]
    (ω : {e : Finset V // e.card = 2} → Bool) {u v : V} (h : u ≠ v) :
    ¬ (randomSimpleGraph ω).Adj u v ↔ ω ⟨{u, v}, Finset.card_pair h⟩ = false := by
  rw [randomSimpleGraph_adj_of_ne ω h, Bool.eq_false_iff]

/-- The spanning `t`-uniform hypergraph on `V` determined by a hyperedge-indicator configuration `ω`
on `t`-element subsets of `V`. -/
def randomUniformHypergraph {V : Type*} (t : ℕ)
    (ω : {e : Finset V // e.card = t} → Bool) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {s : Set V | ∃ e : {e : Finset V // e.card = t}, ω e = true ∧ (e.1 : Set V) = s}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- The vertex set of `randomUniformHypergraph t ω` is `Set.univ`. -/
@[simp]
theorem randomUniformHypergraph_vertexSet {V : Type*} (t : ℕ)
    (ω : {e : Finset V // e.card = t} → Bool) :
    V(randomUniformHypergraph t ω) = Set.univ :=
  rfl

/-- Definitional unfolding of the hyperedge set of `randomUniformHypergraph t ω`. -/
theorem randomUniformHypergraph_edgeSet {V : Type*} (t : ℕ)
    (ω : {e : Finset V // e.card = t} → Bool) :
    E(randomUniformHypergraph t ω) =
      {s : Set V | ∃ e : {e : Finset V // e.card = t}, ω e = true ∧ (e.1 : Set V) = s} :=
  rfl

/-- A `t`-element finset `e` is a hyperedge of `randomUniformHypergraph t ω` iff `ω e = true`. -/
@[simp, grind =]
theorem coe_mem_edgeSet_randomUniformHypergraph_iff {V : Type*} {t : ℕ}
    (ω : {e : Finset V // e.card = t} → Bool) (e : {e : Finset V // e.card = t}) :
    (e.1 : Set V) ∈ E(randomUniformHypergraph t ω) ↔ ω e = true := by
  constructor
  · rintro ⟨e', hω, heq⟩
    have hsub : e' = e := Subtype.ext (Finset.coe_injective heq)
    rwa [← hsub]
  · intro hω
    exact ⟨e, hω, rfl⟩

/-- A `t`-element finset `e` is not a hyperedge of `randomUniformHypergraph t ω` iff
`ω e = false`. -/
theorem coe_notMem_edgeSet_randomUniformHypergraph_iff {V : Type*} {t : ℕ}
    (ω : {e : Finset V // e.card = t} → Bool) (e : {e : Finset V // e.card = t}) :
    (e.1 : Set V) ∉ E(randomUniformHypergraph t ω) ↔ ω e = false := by
  rw [coe_mem_edgeSet_randomUniformHypergraph_iff, Bool.eq_false_iff]

/-- Adding a vertex `v ∉ a.1` to a `(t - 1)`-element subset `a` yields a hyperedge of
`randomUniformHypergraph t ω` iff `ω` assigns `true` to `insert v a.1`. -/
theorem insert_mem_edgeSet_randomUniformHypergraph_iff {V : Type*} [DecidableEq V]
    {t : ℕ} (ht : 1 ≤ t) (ω : {e : Finset V // e.card = t} → Bool)
    (a : {s : Finset V // s.card = t - 1}) {v : V} (hv : v ∉ a.1) :
    insert v (a.1 : Set V) ∈ E(randomUniformHypergraph t ω) ↔
      ω ⟨insert v a.1, by rw [Finset.card_insert_of_notMem hv, a.2]; omega⟩ = true := by
  have hcoe : (↑(insert v a.1) : Set V) = insert v (a.1 : Set V) := Finset.coe_insert v a.1
  rw [← hcoe]
  exact coe_mem_edgeSet_randomUniformHypergraph_iff ω
    ⟨insert v a.1, by rw [Finset.card_insert_of_notMem hv, a.2]; omega⟩

/-- Every hypergraph `randomUniformHypergraph t ω` is `t`-uniform. -/
theorem isUniform_randomUniformHypergraph {V : Type*} (t : ℕ)
    (ω : {e : Finset V // e.card = t} → Bool) :
    (randomUniformHypergraph t ω).IsUniform t := by
  rintro s ⟨e, -, rfl⟩
  exact ⟨e.1.finite_toSet, by rw [Set.ncard_coe_finset, e.2]⟩

/-- For `t = 2`, a pair `insert v {a}` is a hyperedge of `randomUniformHypergraph 2 ω` iff `v` and
`a` are adjacent in `randomSimpleGraph ω`. -/
theorem insert_singleton_mem_randomUniformHypergraph_two_iff {V : Type*} [DecidableEq V]
    (ω : {e : Finset V // e.card = 2} → Bool) (v a : V) :
    insert v ({a} : Set V) ∈ E(randomUniformHypergraph 2 ω) ↔
      (randomSimpleGraph ω).Adj v a := by
  constructor
  · rintro ⟨e, hω, heq⟩
    have hva : v ≠ a := by
      rintro rfl
      have hcard : (insert v ({v} : Set V)).ncard = 1 := by simp
      have hecard : (e.1 : Set V).ncard = 2 := by rw [Set.ncard_coe_finset, e.2]
      rw [heq] at hecard
      omega
    refine ⟨hva, ?_⟩
    have hsub : e = ⟨{v, a}, Finset.card_pair hva⟩ := by
      apply Subtype.ext
      apply Finset.coe_injective
      simpa [Finset.coe_pair] using heq
    rwa [← hsub]
  · rintro ⟨hva, hω⟩
    exact ⟨⟨{v, a}, Finset.card_pair hva⟩, hω, by simp⟩

private lemma hasExtensionProperty_randomSimpleGraph_iff {V : Type*} [DecidableEq V]
    (ω : {e : Finset V // e.card = 2} → Bool) :
    (randomSimpleGraph ω).HasExtensionProperty ↔
      ∀ A B : Finset V, Disjoint A B →
        ∃ v : V, ∃ hv : v ∉ A ∪ B,
          ω ∈ edgePatternEvent
            (A.attach.image fun u ↦
              ⟨{v, u.1}, Finset.card_pair (fun h ↦ hv (Finset.mem_union_left B (h ▸ u.2)))⟩)
            (B.attach.image fun w ↦
              ⟨{v, w.1}, Finset.card_pair (fun h ↦ hv (Finset.mem_union_right A (h ▸ w.2)))⟩) := by
  rw [SimpleGraph.hasExtensionProperty_def]
  constructor
  · intro h A B hAB
    obtain ⟨v, hvB, hA, hB⟩ := h A B hAB
    have hvA : v ∉ A := fun hv ↦ (hA v hv).ne rfl
    have hv : v ∉ A ∪ B := by
      rw [Finset.mem_union]
      push Not
      exact ⟨hvA, hvB⟩
    refine ⟨v, hv, ?_⟩
    rw [mem_edgePatternEvent_iff]
    constructor
    · rintro e he
      rw [Finset.mem_image] at he
      obtain ⟨⟨u, hu⟩, -, rfl⟩ := he
      have hne : v ≠ u := fun hvu ↦ hv (Finset.mem_union_left B (hvu ▸ hu))
      exact (randomSimpleGraph_adj_of_ne ω hne).mp (hA u hu)
    · rintro e he
      rw [Finset.mem_image] at he
      obtain ⟨⟨w, hw⟩, -, rfl⟩ := he
      have hne : v ≠ w := fun hvw ↦ hv (Finset.mem_union_right A (hvw ▸ hw))
      exact (not_randomSimpleGraph_adj_of_ne ω hne).mp (hB w hw)
  · intro h A B hAB
    obtain ⟨v, hv, hmem⟩ := h A B hAB
    rw [mem_edgePatternEvent_iff] at hmem
    have hvB : v ∉ B := fun hB ↦ hv (Finset.mem_union_right A hB)
    refine ⟨v, hvB, ?_, ?_⟩
    · intro u hu
      have hne : v ≠ u := fun hvu ↦ hv (Finset.mem_union_left B (hvu ▸ hu))
      rw [randomSimpleGraph_adj_of_ne ω hne]
      exact hmem.1 _ (Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩)
    · intro w hw
      have hne : v ≠ w := fun hvw ↦ hv (Finset.mem_union_right A (hvw ▸ hw))
      rw [not_randomSimpleGraph_adj_of_ne ω hne]
      exact hmem.2 _ (Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩)

/-- For a countable vertex type `V`, the event that `randomSimpleGraph ω` satisfies the extension
property is measurable in the product `σ`-algebra on `{e : Finset V // e.card = 2} → Bool`. -/
theorem measurableSet_hasExtensionProperty_randomSimpleGraph {V : Type*}
    [DecidableEq V] [Countable V] :
    MeasurableSet
      {ω : {e : Finset V // e.card = 2} → Bool | (randomSimpleGraph ω).HasExtensionProperty} := by
  have heq :
      {ω : {e : Finset V // e.card = 2} → Bool | (randomSimpleGraph ω).HasExtensionProperty} =
      ⋂ p : {p : Finset V × Finset V // Disjoint p.1 p.2},
        ⋃ v : {v : V // v ∉ p.1.1 ∪ p.1.2},
          edgePatternEvent
            (p.1.1.attach.image fun u ↦
              ⟨{v.1, u.1}, Finset.card_pair (fun h ↦ v.2 (Finset.mem_union_left p.1.2 (h ▸ u.2)))⟩)
            (p.1.2.attach.image fun w ↦
              ⟨{v.1, w.1},
                Finset.card_pair (fun h ↦ v.2 (Finset.mem_union_right p.1.1 (h ▸ w.2)))⟩) := by
    ext ω
    simp only [Set.mem_ofPred_eq, hasExtensionProperty_randomSimpleGraph_iff, Set.mem_iInter,
      Set.mem_iUnion, Subtype.forall, Prod.forall, Subtype.exists]
  rw [heq]
  refine MeasurableSet.iInter fun p ↦ MeasurableSet.iUnion fun v ↦ ?_
  exact measurableSet_edgePatternEvent _ _

end RandomGraphsAndHypergraphs

end ProbabilityTheory

end Papers.arxiv_2405_16142
