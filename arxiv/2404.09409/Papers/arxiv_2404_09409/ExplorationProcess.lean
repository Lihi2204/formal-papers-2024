module

/- Source paper attribution (adapted work):
   Adapted from: Wei-Kuo Chen, Heejune Kim, and Arnab Sen, "Disorder Chaos in Short-Range,
   Diluted, and Lévy Spin Glasses", arXiv:2404.09409v2 (2025-04-09),
   https://arxiv.org/abs/2404.09409v2. Original paper copyright (c) 2025 Wei-Kuo Chen,
   Heejune Kim, and Arnab Sen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2404_09409.HypergraphDefs
public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Diluted Mixed $p$-Spin Hypergraphs, Exploration Process, and Local Hypertree Bounds

This module formalizes the diluted mixed $p$-spin random hypergraph measure, the deterministic
breadth-first exploration process and its partition, distance, and component characterizations,
stepwise conditioning on explored hyperedges, first- and second-moment bounds for infected
generations, expected Berge ball volume growth, and the deterministic cycle classification and
high-probability local hypertree bound up to logarithmic depth from `arXiv:2404.09409`. All
results are proved under standard Lean axioms.

## Source correspondence

In Chen–Kim–Sen (`arXiv:2404.09409`, 2025-04-08):
- Diluted mixed $p$-spin hypergraph distribution and branching parameter $\lambda$.
- Breadth-first exploration process $(R_t, I_t, S_t, E_t)$, its structural properties, infected
  generation moment bounds, expected ball volume growth, and local hypertree probability bound.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_09409

open MeasureTheory ProbabilityTheory Hypergraph
open scoped BigOperators ENNReal Hypergraph

section DilutedHypergraph

/-- Candidate hyperedges on `Fin N` of cardinality between `2` and `Δ`. -/
abbrev DilutedEdge (N Δ : ℕ) := {e : Finset (Fin N) // 2 ≤ e.card ∧ e.card ≤ Δ}
/-- Realized hyperedge set of a Boolean configuration `ω : DilutedEdge N Δ → Bool`. -/
def chosenEdges {N Δ : ℕ} (ω : DilutedEdge N Δ → Bool) : Finset (Finset (Fin N)) :=
  (Finset.univ.filter fun e ↦ ω e = true).image Subtype.val
lemma chosenEdges_def {N Δ : ℕ} (ω : DilutedEdge N Δ → Bool) :
    chosenEdges ω = (Finset.univ.filter fun e ↦ ω e = true).image Subtype.val := rfl
@[simp, grind =] theorem mem_chosenEdges_iff {N Δ : ℕ} {ω : DilutedEdge N Δ → Bool}
    {e : DilutedEdge N Δ} : e.1 ∈ chosenEdges ω ↔ ω e = true := by
  simp only [chosenEdges_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, hf, hfe⟩ ↦ Subtype.ext hfe ▸ hf, fun he ↦ ⟨e, he, rfl⟩⟩
theorem mem_chosenEdges_iff' {N Δ : ℕ} {ω : DilutedEdge N Δ → Bool} {e : Finset (Fin N)} :
    e ∈ chosenEdges ω ↔ ∃ he : 2 ≤ e.card ∧ e.card ≤ Δ, ω ⟨e, he⟩ = true := by
  simp only [chosenEdges_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Subtype.exists]
  exact ⟨fun ⟨_, hf, hft, hfe⟩ ↦ hfe ▸ ⟨hf, hft⟩, fun ⟨he, h⟩ ↦ ⟨e, he, h, rfl⟩⟩
theorem card_bounds_of_mem_chosenEdges {N Δ : ℕ} {ω : DilutedEdge N Δ → Bool}
    {e : Finset (Fin N)} (he : e ∈ chosenEdges ω) : 2 ≤ e.card ∧ e.card ≤ Δ :=
  (mem_chosenEdges_iff'.mp he).1
theorem two_le_card_of_mem_chosenEdges {N Δ : ℕ} {ω : DilutedEdge N Δ → Bool}
    {e : Finset (Fin N)} (he : e ∈ chosenEdges ω) : 2 ≤ e.card :=
  (card_bounds_of_mem_chosenEdges he).1

/-- Inclusion probability of a candidate hyperedge, clamped to `[0, 1]`. -/
noncomputable def dilutedEdgeProb (N Δ : ℕ) (α : ℕ → ℝ) (e : DilutedEdge N Δ) : unitInterval :=
  ⟨max 0 (min 1 (α e.1.card * N / (Nat.choose N e.1.card : ℝ))),
    le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
lemma dilutedEdgeProb_def (N Δ : ℕ) (α : ℕ → ℝ) (e : DilutedEdge N Δ) :
    (dilutedEdgeProb N Δ α e : ℝ) =
      max 0 (min 1 (α e.1.card * N / (Nat.choose N e.1.card : ℝ))) := rfl
theorem dilutedEdgeProb_coe_le {N Δ : ℕ} {α : ℕ → ℝ} (e : DilutedEdge N Δ)
    (hα : 0 ≤ α e.1.card) :
    (dilutedEdgeProb N Δ α e : ℝ) ≤ α e.1.card * N / (Nat.choose N e.1.card : ℝ) := by
  rw [dilutedEdgeProb_def, max_eq_right (le_min zero_le_one (by positivity))]
  exact min_le_right _ _
private lemma descFactorial_two_le {N p Δ : ℕ} (hp2 : 2 ≤ p) (hpΔ : p ≤ Δ) (hN : 2 * Δ ≤ N) :
    N * (N - 1) ≤ N.descFactorial p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp2
  induction k with
  | zero => simp [Nat.descFactorial_succ, mul_comm]
  | succ k ih =>
    rw [show k + 1 + 2 = k + 2 + 1 by omega, Nat.descFactorial_succ]
    exact (ih (by omega) (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega : 0 < N - (k + 2)))

/-- For all sufficiently large `N`, `dilutedEdgeProb N Δ α e` equals `α |e| * N / C(N, |e|)`. -/
theorem eventually_dilutedEdgeProb_eq (Δ : ℕ) {α : ℕ → ℝ}
    (hα : ∀ p ∈ Finset.Icc 2 Δ, 0 ≤ α p) :
    ∀ᶠ N in Filter.atTop, ∀ e : DilutedEdge N Δ,
      (dilutedEdgeProb N Δ α e : ℝ) = α e.1.card * N / (Nat.choose N e.1.card : ℝ) := by
  let M : ℝ := ∑ p ∈ Finset.Icc 2 Δ, α p
  rw [Filter.eventually_atTop]; obtain ⟨K, hK⟩ := exists_nat_gt (M * (Δ.factorial : ℝ))
  refine ⟨max (2 * Δ) (K + 2), fun N hN e ↦ ?_⟩
  have hpN : e.1.card ≤ N := (Finset.card_le_univ e.1).trans_eq (Fintype.card_fin N)
  have hαe : 0 ≤ α e.1.card := hα e.1.card (Finset.mem_Icc.mpr e.2)
  have hαM : α e.1.card ≤ M := Finset.single_le_sum hα (Finset.mem_Icc.mpr e.2)
  have hchoose_ge : (N : ℝ) * ((N : ℝ) - 1) ≤ (Δ.factorial : ℝ) * (N.choose e.1.card : ℝ) := by
    have hnat : N * (N - 1) ≤ Δ.factorial * N.choose e.1.card :=
      (descFactorial_two_le e.2.1 e.2.2 (by omega)).trans
        ((Nat.descFactorial_eq_factorial_mul_choose N e.1.card).le.trans
          (Nat.mul_le_mul_right _ (Nat.factorial_le e.2.2)))
    have hcast : ((N * (N - 1) : ℕ) : ℝ) ≤ ((Δ.factorial * N.choose e.1.card : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_mul] at hcast
  have hchoose_pos : (0 : ℝ) < (N.choose e.1.card : ℝ) := by exact_mod_cast Nat.choose_pos hpN
  have h2N : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hK1 : (K : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : K + 1 ≤ N)
  have hratio_le : α e.1.card * N / (N.choose e.1.card : ℝ) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hchoose_ge hαe
    have h2 := mul_le_mul_of_nonneg_right hαM
      (show (0 : ℝ) ≤ (Δ.factorial : ℝ) * (N.choose e.1.card : ℝ) by positivity)
    have h3 := mul_le_mul_of_nonneg_right
      (show M * (Δ.factorial : ℝ) ≤ (N : ℝ) - 1 by linarith) hchoose_pos.le
    exact (div_le_one hchoose_pos).mpr (by nlinarith)
  rw [dilutedEdgeProb_def, min_eq_right hratio_le, max_eq_right (by positivity)]

/-- Law of the diluted mixed $p$-spin random hypergraph on `N` vertices. -/
noncomputable def dilutedGraphMeasure (N Δ : ℕ) (α : ℕ → ℝ) : Measure (DilutedEdge N Δ → Bool) :=
  bernoulliProdMeasure (dilutedEdgeProb N Δ α)
lemma dilutedGraphMeasure_def (N Δ : ℕ) (α : ℕ → ℝ) :
    dilutedGraphMeasure N Δ α = bernoulliProdMeasure (dilutedEdgeProb N Δ α) := rfl
instance instIsProbabilityMeasureDilutedGraphMeasure (N Δ : ℕ) (α : ℕ → ℝ) :
    IsProbabilityMeasure (dilutedGraphMeasure N Δ α) := by
  rw [dilutedGraphMeasure_def]; infer_instance

/-- First branching parameter $\lambda = \sum_{p=2}^{\Delta} p(p-1)\alpha_p$. -/
def dilutedLambda (Δ : ℕ) (α : ℕ → ℝ) : ℝ :=
  ∑ p ∈ Finset.Icc 2 Δ, (p : ℝ) * ((p : ℝ) - 1) * α p
lemma dilutedLambda_def (Δ : ℕ) (α : ℕ → ℝ) :
    dilutedLambda Δ α = ∑ p ∈ Finset.Icc 2 Δ, (p : ℝ) * ((p : ℝ) - 1) * α p := rfl
/-- Second branching parameter $\lambda' = \sum_{p=2}^{\Delta} p(p-1)(p-2)\alpha_p$. -/
def dilutedLambdaPrime (Δ : ℕ) (α : ℕ → ℝ) : ℝ :=
  ∑ p ∈ Finset.Icc 2 Δ, (p : ℝ) * ((p : ℝ) - 1) * ((p : ℝ) - 2) * α p
lemma dilutedLambdaPrime_def (Δ : ℕ) (α : ℕ → ℝ) :
    dilutedLambdaPrime Δ α =
      ∑ p ∈ Finset.Icc 2 Δ, (p : ℝ) * ((p : ℝ) - 1) * ((p : ℝ) - 2) * α p := rfl
theorem dilutedLambda_nonneg {Δ : ℕ} {α : ℕ → ℝ} (hα : ∀ p ∈ Finset.Icc 2 Δ, 0 ≤ α p) :
    0 ≤ dilutedLambda Δ α := Finset.sum_nonneg fun p hp ↦ by
  have : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp hp).1
  exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (hα p hp)
theorem dilutedLambdaPrime_nonneg {Δ : ℕ} {α : ℕ → ℝ} (hα : ∀ p ∈ Finset.Icc 2 Δ, 0 ≤ α p) :
    0 ≤ dilutedLambdaPrime Δ α := Finset.sum_nonneg fun p hp ↦ by
  have : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp hp).1
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)) (hα p hp)
@[simp] theorem dilutedLambdaPrime_two (α : ℕ → ℝ) : dilutedLambdaPrime 2 α = 0 := by
  simp [dilutedLambdaPrime_def]
end DilutedHypergraph

section DeterministicExploration
/-- Deterministic breadth-first exploration process `(R_t, I_t, S_t, E_t)` on hyperedge family `E`
starting from vertex `i : Fin N`. -/
def explState {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) :
    ℕ → Finset (Fin N) × Finset (Fin N) × Finset (Fin N) × Finset (Finset (Fin N))
  | 0 => (∅, {i}, Finset.univ \ {i}, ∅)
  | t + 1 =>
    let st := explState E i t
    let E' := E.filter (fun e ↦ ¬ Disjoint e st.2.1 ∧ Disjoint e st.1)
    let I' := (E'.biUnion id) ∩ st.2.2.1
    (st.1 ∪ st.2.1, I', st.2.2.1 \ I', E')
/-- Removed vertices `R_t` at exploration step `t`. -/
def explR {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) (t : ℕ) : Finset (Fin N) :=
  (explState E i t).1
/-- Newly infected vertices `I_t` at exploration step `t`. -/
def explI {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) (t : ℕ) : Finset (Fin N) :=
  (explState E i t).2.1
/-- Susceptible vertices `S_t` at exploration step `t`. -/
def explS {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) (t : ℕ) : Finset (Fin N) :=
  (explState E i t).2.2.1
/-- Hyperedges `E_t` revealed at exploration step `t`. -/
def explE {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) (t : ℕ) : Finset (Finset (Fin N)) :=
  (explState E i t).2.2.2
@[simp] theorem explR_zero {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) :
    explR E i 0 = ∅ := rfl
@[simp] theorem explI_zero {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) :
    explI E i 0 = {i} := rfl
@[simp] theorem explS_zero {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) :
    explS E i 0 = Finset.univ \ {i} := rfl
@[simp] theorem explE_zero {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) :
    explE E i 0 = ∅ := rfl
@[simp] theorem explR_succ {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) (t : ℕ) :
    explR E i (t + 1) = explR E i t ∪ explI E i t := rfl
theorem explE_succ {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) (t : ℕ) :
    explE E i (t + 1) = E.filter (fun e ↦ ¬ Disjoint e (explI E i t) ∧ Disjoint e (explR E i t)) :=
  rfl
theorem explI_succ {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) (t : ℕ) :
    explI E i (t + 1) = ((explE E i (t + 1)).biUnion id) ∩ explS E i t := rfl
theorem explS_succ {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) (t : ℕ) :
    explS E i (t + 1) = explS E i t \ explI E i (t + 1) := rfl
@[simp, grind =] theorem mem_explE_succ_iff {N : ℕ} {E : Finset (Finset (Fin N))} {i : Fin N}
    {t : ℕ} {e : Finset (Fin N)} :
    e ∈ explE E i (t + 1) ↔
      e ∈ E ∧ ¬ Disjoint e (explI E i t) ∧ Disjoint e (explR E i t) := by simp [explE_succ]
@[simp, grind =] theorem mem_explI_succ_iff {N : ℕ} {E : Finset (Finset (Fin N))} {i : Fin N}
    {t : ℕ} {v : Fin N} :
    v ∈ explI E i (t + 1) ↔ (∃ e ∈ explE E i (t + 1), v ∈ e) ∧ v ∈ explS E i t := by
  simp [explI_succ]
theorem explE_subset {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) (t : ℕ) :
    explE E i t ⊆ E := by
  cases t with | zero => simp | succ t => exact fun _ he ↦ (mem_explE_succ_iff.mp he).1
/-- Partition and pairwise disjointness invariants of `(R_t, I_t, S_t)`. -/
theorem expl_partition_invariants {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) (t : ℕ) :
    Disjoint (explR E i t) (explI E i t) ∧ Disjoint (explR E i t) (explS E i t) ∧
      Disjoint (explI E i t) (explS E i t) ∧
      explR E i t ∪ explI E i t ∪ explS E i t = Finset.univ := by
  induction t with
  | zero =>
    exact ⟨by simp, by simp, Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 h1,
      by ext v; simp⟩
  | succ t ih =>
    rcases ih with ⟨-, hRS, hIS, hU⟩
    have hI_sub : explI E i (t + 1) ⊆ explS E i t := explI_succ E i t ▸ Finset.inter_subset_right
    have hRS' : Disjoint (explR E i (t + 1)) (explS E i t) :=
      explR_succ E i t ▸ Finset.disjoint_union_left.mpr ⟨hRS, hIS⟩
    refine ⟨hRS'.mono_right hI_sub, hRS'.mono_right (explS_succ E i t ▸ Finset.sdiff_subset),
      explS_succ E i t ▸ Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 h1, ?_⟩
    rw [explR_succ, Finset.union_assoc (explR E i t ∪ explI E i t),
      show explI E i (t + 1) ∪ explS E i (t + 1) = explS E i t from
        explS_succ E i t ▸ Finset.union_sdiff_of_subset hI_sub, hU]
theorem disjoint_explR_explI {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) (t : ℕ) :
    Disjoint (explR E i t) (explI E i t) := (expl_partition_invariants E i t).1
theorem disjoint_explR_explS {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) (t : ℕ) :
    Disjoint (explR E i t) (explS E i t) := (expl_partition_invariants E i t).2.1
theorem disjoint_explI_explS {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) (t : ℕ) :
    Disjoint (explI E i t) (explS E i t) := (expl_partition_invariants E i t).2.2.1
theorem expl_partition {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) (t : ℕ) :
    explR E i t ∪ explI E i t ∪ explS E i t = Finset.univ :=
  (expl_partition_invariants E i t).2.2.2
theorem explS_eq_univ_sdiff {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) (t : ℕ) :
    explS E i t = Finset.univ \ (explR E i t ∪ explI E i t) := by
  have hdisj := Finset.disjoint_union_left.mpr
    ⟨disjoint_explR_explS E i t, disjoint_explI_explS E i t⟩
  ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
  exact ⟨fun hv ↦ Finset.disjoint_right.mp hdisj hv, fun hnot ↦
    (Finset.mem_union.mp (by rw [expl_partition]; exact Finset.mem_univ v)).resolve_left hnot⟩
theorem mem_explR_union_explI_self {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) (t : ℕ) :
    i ∈ explR E i t ∪ explI E i t := by
  induction t with | zero => simp | succ t ih => rw [explR_succ]; exact Finset.mem_union_left _ ih
theorem card_explS_le {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) (t : ℕ) :
    (explS E i t).card ≤ N - 1 := by
  rw [explS_eq_univ_sdiff]
  refine (Finset.card_le_card (t := Finset.univ.erase i) fun v hv ↦ Finset.mem_erase.mpr
    ⟨fun hvi ↦ (Finset.mem_sdiff.mp hv).2 (hvi ▸ mem_explR_union_explI_self E i t),
      Finset.mem_univ v⟩).trans_eq (by simp)
/-- Removed vertices `R_t` equal the union of all earlier infected generations `I_s` (`s < t`). -/
theorem explR_eq_biUnion {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) (t : ℕ) :
    explR E i t = (Finset.range t).biUnion (explI E i) := by
  induction t with
  | zero => simp
  | succ t ih => rw [explR_succ, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm, ih]
theorem explR_mono {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) {s t : ℕ} (hst : s ≤ t) :
    explR E i s ⊆ explR E i t := by
  rw [explR_eq_biUnion, explR_eq_biUnion]
  exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono hst)
/-- Distinct infected generations `I_s` and `I_t` are pairwise disjoint. -/
theorem pairwiseDisjoint_explI {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) :
    (Set.univ : Set ℕ).PairwiseDisjoint (explI E i) := by
  intro s _ t _ hne; wlog hst : s < t
  · exact (this (E := E) (i := i) (Set.mem_univ t) (Set.mem_univ s) hne.symm
      (lt_of_le_of_ne (not_lt.mp hst) hne.symm)).symm
  exact (disjoint_explR_explI E i t).mono_left
    (by rw [explR_eq_biUnion]; exact Finset.subset_biUnion_of_mem _ (Finset.mem_range.mpr hst))
/-- Every hyperedge revealed at step `t + 1` is contained in `I_t ∪ I_{t+1}`. -/
theorem subset_explI_union_of_mem_explE {N : ℕ} {E : Finset (Finset (Fin N))} {i : Fin N} {t : ℕ}
    {e : Finset (Fin N)} (he : e ∈ explE E i (t + 1)) :
    e ⊆ explI E i t ∪ explI E i (t + 1) := fun v hv ↦ by
  have hvR : v ∉ explR E i t := Finset.disjoint_left.mp (mem_explE_succ_iff.mp he).2.2 hv
  rcases Finset.mem_union.mp (by rw [expl_partition]; exact Finset.mem_univ v :
      v ∈ explR E i t ∪ explI E i t ∪ explS E i t) with hvRI | hvS
  · exact Finset.mem_union_left _ ((Finset.mem_union.mp hvRI).resolve_left hvR)
  · exact Finset.mem_union_right _ (mem_explI_succ_iff.mpr ⟨⟨e, he, hv⟩, hvS⟩)
private lemma edist_le_of_mem_explI {N : ℕ} {E : Finset (Finset (Fin N))} {i : Fin N} :
    ∀ t v, v ∈ explI E i t → (toHypergraph E).edist i v ≤ t
  | 0, v, hv => by
    simp only [explI_zero, Finset.mem_singleton] at hv; subst hv
    rw [(toHypergraph E).edist_self_of_mem (Set.mem_univ _)]; exact zero_le
  | t + 1, v, hv => by
    obtain ⟨⟨e, he, hve⟩, -⟩ := mem_explI_succ_iff.mp hv
    obtain ⟨heE, hndisj, -⟩ := mem_explE_succ_iff.mp he
    obtain ⟨u, hue, huI⟩ := Finset.not_disjoint_iff.mp hndisj
    exact ((toHypergraph E).edist_le_add_one_of_adj
      ⟨(e : Set (Fin N)), coe_mem_toHypergraph_edgeSet_iff.mpr heE, hue, hve⟩).trans
      (by exact_mod_cast add_le_add (edist_le_of_mem_explI t u huI) le_rfl)
private lemma mem_explR_succ_of_edist_le {N : ℕ} {E : Finset (Finset (Fin N))} {i : Fin N} :
    ∀ (k : ℕ) (v : Fin N), (toHypergraph E).edist i v ≤ (k : ℕ∞) → v ∈ explR E i (k + 1)
  | 0, v, hv => by
    obtain ⟨rfl, -⟩ := (toHypergraph E).edist_eq_zero_iff.mp (le_antisymm hv zero_le); simp
  | k + 1, v, hv => by
    by_cases hk : (toHypergraph E).edist i v ≤ (k : ℕ∞)
    · rw [explR_succ]; exact Finset.mem_union_left _ (mem_explR_succ_of_edist_le k v hk)
    · have hreach := (toHypergraph E).edist_ne_top_iff_vertReachable.mp
        (ne_top_of_le_ne_top (ENat.natCast_ne_top (k + 1)) hv)
      obtain ⟨p, -, hplen⟩ := (toHypergraph E).exists_isPath_length_eq_dist hreach
      have hcoe := (toHypergraph E).edist_eq_coe_dist hreach
      have hrevlen : p.reverse.length = k + 1 := by
        have : (toHypergraph E).dist i v ≤ k + 1 := by exact_mod_cast (hcoe ▸ hv)
        have : ¬ (toHypergraph E).dist i v ≤ k := fun h ↦ hk (hcoe ▸ Nat.cast_le.mpr h)
        rw [Walk.length_reverse, hplen]; omega
      cases hrev : p.reverse with
      | nil _ => simp [hrev] at hrevlen
      | @cons _ u _ e_set he_set hv_mem hu_mem _ q =>
        have hqlen : q.length = k := by rw [hrev, Walk.length_cons] at hrevlen; omega
        have hdu : (toHypergraph E).edist i u ≤ (k : ℕ∞) := by
          rw [(toHypergraph E).edist_comm]
          exact ((toHypergraph E).edist_le_walk_length q).trans (by rw [hqlen])
        have hed_not : ∀ w ∈ explR E i k, ¬ (toHypergraph E).Adj w v := fun w hwRk hadj ↦ by
          obtain ⟨s, hs, hws⟩ := Finset.mem_biUnion.mp (explR_eq_biUnion E i k ▸ hwRk)
          exact hk (((toHypergraph E).edist_le_add_one_of_adj hadj).trans
            ((add_le_add (edist_le_of_mem_explI s w hws) le_rfl).trans
              (Nat.cast_le.mpr (Finset.mem_range.mp hs))))
        have hu_I : u ∈ explI E i k :=
          (Finset.mem_union.mp (explR_succ E i k ▸ mem_explR_succ_of_edist_le k u hdu)).resolve_left
            fun huRk ↦ hed_not u huRk ⟨e_set, he_set, hu_mem, hv_mem⟩
        obtain ⟨e, heE, rfl⟩ := mem_toHypergraph_edgeSet_iff.mp he_set
        have he_E : e ∈ explE E i (k + 1) := mem_explE_succ_iff.mpr
          ⟨heE, Finset.not_disjoint_iff.mpr ⟨u, hu_mem, hu_I⟩, Finset.disjoint_left.mpr fun w hwe
            hwRk ↦ hed_not w hwRk ⟨(e : Set (Fin N)), coe_mem_toHypergraph_edgeSet_iff.mpr heE,
              hwe, hv_mem⟩⟩
        have hv_S : v ∈ explS E i k := (Finset.mem_union.mp
            (by rw [expl_partition]; exact Finset.mem_univ v :
              v ∈ explR E i k ∪ explI E i k ∪ explS E i k)).resolve_left fun hvRI ↦
          (Finset.mem_union.mp hvRI).elim (fun hvRk ↦ by
            obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.mp (explR_eq_biUnion E i k ▸ hvRk)
            exact hk ((edist_le_of_mem_explI s v hvs).trans
              (Nat.cast_le.mpr (Finset.mem_range.mp hs).le)))
            (fun hvIk ↦ hk (edist_le_of_mem_explI k v hvIk))
        rw [explR_succ]
        exact Finset.mem_union_right _ (mem_explI_succ_iff.mpr ⟨⟨e, he_E, hv_mem⟩, hv_S⟩)
/-- Exact characterization of `I_t` as the sphere of Berge distance `t` from `i`. -/
theorem mem_explI_iff_edist_eq {N : ℕ} {E : Finset (Finset (Fin N))} {i v : Fin N} {t : ℕ} :
    v ∈ explI E i t ↔ (toHypergraph E).edist i v = t := by
  refine ⟨fun hv ↦ le_antisymm (edist_le_of_mem_explI t v hv) ?_, fun hdt ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    cases t with
    | zero => simp at hlt
    | succ k =>
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt)
      have hle : (toHypergraph E).edist i v ≤ (k : ℕ∞) := by
        rw [← hn] at hlt ⊢; exact Nat.cast_le.mpr (by have : n < k + 1 := Nat.cast_lt.mp hlt; omega)
      exact Finset.disjoint_left.mp (disjoint_explR_explI E i (k + 1))
        (mem_explR_succ_of_edist_le k v hle) hv
  · refine (Finset.mem_union.mp (explR_succ E i t ▸
      mem_explR_succ_of_edist_le t v hdt.le)).resolve_left fun hvRt ↦ ?_
    obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.mp (explR_eq_biUnion E i t ▸ hvRt)
    exact (Finset.mem_range.mp hs).not_ge (Nat.cast_le.mp (hdt ▸ edist_le_of_mem_explI s v hvs))
/-- The closed Berge ball of radius `t` centered at `i` equals `R_{t+1}`. -/
theorem ball_eq_explR_succ {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) (t : ℕ) :
    ball (toHypergraph E) i t = explR E i (t + 1) := by
  ext v; rw [mem_ball_iff, mem_ballSet_iff, toHypergraph_vertexSet, and_iff_right (Set.mem_univ v)]
  exact ⟨mem_explR_succ_of_edist_le t v, fun hv ↦ by
    obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.mp (explR_eq_biUnion E i (t + 1) ▸ hv)
    exact (edist_le_of_mem_explI s v hvs).trans
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)))⟩
/-- The union `⋃ t, R_t` equals the connected component of `i`. -/
theorem iUnion_explR_eq_vertReachable {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) :
    (⋃ t : ℕ, (explR E i t : Set (Fin N))) = {v : Fin N | (toHypergraph E).VertReachable i v} := by
  ext v; simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_ofPred_eq]
  refine ⟨fun ⟨t, hv⟩ ↦ ?_, fun hreach ↦ ⟨(toHypergraph E).dist i v + 1, ?_⟩⟩
  · obtain ⟨s, _, hvs⟩ := Finset.mem_biUnion.mp (explR_eq_biUnion E i t ▸ hv)
    exact (toHypergraph E).edist_ne_top_iff_vertReachable.mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top s) (edist_le_of_mem_explI s v hvs))
  · rw [← ball_eq_explR_succ, mem_ball_iff, mem_ballSet_iff]
    exact ⟨Set.mem_univ v, ((toHypergraph E).edist_eq_coe_dist hreach).le⟩
/-- Distinct revealed hyperedge sets `E_s` and `E_t` are pairwise disjoint. -/
theorem pairwiseDisjoint_explE {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) :
    (Set.univ : Set ℕ).PairwiseDisjoint (explE E i) := by
  intro s _ t _ hne; wlog hst : s < t
  · exact (this (E := E) (i := i) (Set.mem_univ t) (Set.mem_univ s) hne.symm
      (lt_of_le_of_ne (not_lt.mp hst) hne.symm)).symm
  cases s with
  | zero => simp [Function.onFun]
  | succ s =>
    cases t with
    | zero => omega
    | succ t =>
      change Disjoint (explE E i (s + 1)) (explE E i (t + 1)); rw [Finset.disjoint_left]
      intro e hes het
      have hsub : explI E i s ⊆ explR E i t := by
        rw [explR_eq_biUnion]
        exact Finset.subset_biUnion_of_mem _ (Finset.mem_range.mpr (by omega))
      exact (mem_explE_succ_iff.mp hes).2.1 ((mem_explE_succ_iff.mp het).2.2.mono_right hsub)
private lemma exists_mem_explE_of_not_disjoint {N : ℕ} {E : Finset (Finset (Fin N))} {i : Fin N}
    {e : Finset (Fin N)} (heE : e ∈ E) (hex : ∃ s : ℕ, ¬ Disjoint e (explI E i s)) :
    ∃ s : ℕ, e ∈ explE E i (s + 1) := by
  classical
  refine ⟨Nat.find hex, mem_explE_succ_iff.mpr ⟨heE, Nat.find_spec hex, ?_⟩⟩
  rw [explR_eq_biUnion, Finset.disjoint_left]; intro v hve hvR
  obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.mp hvR
  have hnot := Nat.find_min hex (Finset.mem_range.mp hu); push Not at hnot
  exact Finset.disjoint_left.mp hnot hve hvu
/-- When edges in `E` are nonempty, `⋃ t, E_t` equals the edges in the connected component
of `i`. -/
theorem iUnion_explE_eq {N : ℕ} {E : Finset (Finset (Fin N))} (hE : ∀ e ∈ E, e.Nonempty)
    (i : Fin N) :
    (⋃ t : ℕ, (explE E i t : Set (Finset (Fin N)))) =
      {e ∈ (E : Set (Finset (Fin N))) |
        (e : Set (Fin N)) ⊆ (toHypergraph E).componentOf i} := by
  ext e; simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_ofPred_eq]
  refine ⟨fun ⟨t, het⟩ ↦ ?_, fun ⟨heE, hsub⟩ ↦ ?_⟩
  · cases t with
    | zero => simp at het
    | succ t =>
      obtain ⟨heE, hndisj, -⟩ := mem_explE_succ_iff.mp het
      obtain ⟨u, hue, huI⟩ := Finset.not_disjoint_iff.mp hndisj
      have hreach_u : (toHypergraph E).VertReachable i u := by
        have hmem : u ∈ (⋃ k : ℕ, (explR E i k : Set (Fin N))) :=
          Set.mem_iUnion.mpr ⟨t + 1, by simp [explR_succ, huI]⟩
        rwa [iUnion_explR_eq_vertReachable] at hmem
      exact ⟨heE, fun v hv ↦ mem_componentOf_iff.mpr (hreach_u.trans
        (VertReachable.of_mem_edgeSet (coe_mem_toHypergraph_edgeSet_iff.mpr heE) hue hv))⟩
  · obtain ⟨v₀, hv₀⟩ := hE e heE
    have hmem : v₀ ∈ ⋃ t : ℕ, (explR E i t : Set (Fin N)) := by
      rw [iUnion_explR_eq_vertReachable]; exact mem_componentOf_iff.mp (hsub hv₀)
    obtain ⟨t, hvt⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨s₀, -, hvs₀⟩ := Finset.mem_biUnion.mp (explR_eq_biUnion E i t ▸ hvt)
    obtain ⟨s, hs⟩ := exists_mem_explE_of_not_disjoint heE
      ⟨s₀, Finset.not_disjoint_iff.mpr ⟨v₀, hv₀, hvs₀⟩⟩
    exact ⟨s + 1, hs⟩
end DeterministicExploration

section ObservabilityAndConditioning
/-- Candidate edges whose evaluation is queried during the first `t` steps when `R_t = R`. -/
def explQuerySet (N Δ : ℕ) (R : Finset (Fin N)) : Set (DilutedEdge N Δ) :=
  {e : DilutedEdge N Δ | ¬ Disjoint e.1 R}
lemma explQuerySet_def (N Δ : ℕ) (R : Finset (Fin N)) :
    explQuerySet N Δ R = {e : DilutedEdge N Δ | ¬ Disjoint e.1 R} := rfl
@[simp, grind =] theorem mem_explQuerySet_iff {N Δ : ℕ} {R : Finset (Fin N)}
    {e : DilutedEdge N Δ} : e ∈ explQuerySet N Δ R ↔ ¬ Disjoint e.1 R := Iff.rfl

/-- Observability: if `explR (chosenEdges ω) i t = R` and `ω'` agrees with `ω` on
`explQuerySet N Δ R`, then the exploration trajectory up to step `t` coincides. -/
theorem explState_eq_of_eqOn_explQuerySet {N Δ : ℕ} {i : Fin N} {t : ℕ} {R : Finset (Fin N)}
    {ω ω' : DilutedEdge N Δ → Bool} (hR : explR (chosenEdges ω) i t = R)
    (heq : ∀ e ∈ explQuerySet N Δ R, ω' e = ω e) :
    ∀ s ≤ t, explState (chosenEdges ω') i s = explState (chosenEdges ω) i s := by
  intro s hst; induction s with
  | zero => rfl
  | succ s ih =>
    have hs := ih (Nat.le_of_succ_le hst)
    have hRs : explR (chosenEdges ω') i s = explR (chosenEdges ω) i s := congrArg Prod.fst hs
    have hIs : explI (chosenEdges ω') i s = explI (chosenEdges ω) i s := congrArg (·.2.1) hs
    have hSs : explS (chosenEdges ω') i s = explS (chosenEdges ω) i s := congrArg (·.2.2.1) hs
    have hI_sub : explI (chosenEdges ω) i s ⊆ R :=
      (explR_succ (chosenEdges ω) i s ▸ Finset.subset_union_right).trans
        (hR ▸ explR_mono (chosenEdges ω) i hst)
    have hE_eq : explE (chosenEdges ω') i (s + 1) = explE (chosenEdges ω) i (s + 1) := by
      ext e; simp only [mem_explE_succ_iff, hRs, hIs, mem_chosenEdges_iff']
      exact and_congr_left fun ⟨hnd, _⟩ ↦ exists_congr fun hc ↦
        by rw [heq ⟨e, hc⟩ fun h ↦ hnd (h.mono_right hI_sub)]
    have hI' : explI (chosenEdges ω') i (s + 1) = explI (chosenEdges ω) i (s + 1) := by
      rw [explI_succ, explI_succ, hE_eq, hSs]
    exact Prod.ext (show explR _ _ _ = explR _ _ _ by rw [explR_succ, explR_succ, hRs, hIs])
      (Prod.ext hI'
        (Prod.ext (show explS _ _ _ = explS _ _ _ by rw [explS_succ, explS_succ, hSs, hI']) hE_eq))
private lemma explRI_eq_iff_domRestrict {N Δ : ℕ} (i : Fin N) (t : ℕ) (R I : Finset (Fin N))
    (ω : DilutedEdge N Δ → Bool) :
    (explR (chosenEdges ω) i t = R ∧ explI (chosenEdges ω) i t = I) ↔
      let ω₀ := (splitSetMeasurableEquiv (explQuerySet N Δ R)).symm
        ((explQuerySet N Δ R).domRestrict ω, fun _ ↦ false)
      explR (chosenEdges ω₀) i t = R ∧ explI (chosenEdges ω₀) i t = I := by
  dsimp only; let Q := explQuerySet N Δ R
  let ω₀ := (splitSetMeasurableEquiv Q).symm (Q.domRestrict ω, fun _ ↦ false)
  have heq : ∀ e ∈ Q, ω₀ e = ω e := fun e he ↦ by
    change (splitSetMeasurableEquiv Q).symm (Q.domRestrict ω, fun _ ↦ false) e = ω e
    rw [splitSetMeasurableEquiv_symm_apply_of_mem Q _ he]; rfl
  refine ⟨fun ⟨hR, hI⟩ ↦ ?_, fun ⟨hR₀, hI₀⟩ ↦ ?_⟩
  · have hst := explState_eq_of_eqOn_explQuerySet hR heq t le_rfl
    exact ⟨(congrArg Prod.fst hst).trans hR, (congrArg (·.2.1) hst).trans hI⟩
  · have hst := explState_eq_of_eqOn_explQuerySet hR₀ (fun e he ↦ (heq e he).symm) t le_rfl
    exact ⟨(congrArg Prod.fst hst).trans hR₀, (congrArg (·.2.1) hst).trans hI₀⟩
/-- Next-step revealed edges `E_{t+1}` evaluated purely from `z₂` on `(explQuerySet N Δ R)ᶜ`. -/
noncomputable def condExplE {N Δ : ℕ} (R I : Finset (Fin N))
    (z₂ : ((explQuerySet N Δ R)ᶜ : Set (DilutedEdge N Δ)) → Bool) : Finset (Finset (Fin N)) := by
  classical
  exact (Finset.univ.filter fun e : ((explQuerySet N Δ R)ᶜ : Set (DilutedEdge N Δ)) ↦
    z₂ e = true ∧ ¬ Disjoint e.1.1 I).image (fun e ↦ e.1.1)
@[simp, grind =] theorem mem_condExplE_iff {N Δ : ℕ} {R I : Finset (Fin N)}
    {z₂ : ((explQuerySet N Δ R)ᶜ : Set (DilutedEdge N Δ)) → Bool} {e : Finset (Fin N)} :
    e ∈ condExplE R I z₂ ↔
      ∃ f : ((explQuerySet N Δ R)ᶜ : Set (DilutedEdge N Δ)),
        z₂ f = true ∧ ¬ Disjoint f.1.1 I ∧ f.1.1 = e := by classical simp [condExplE]
theorem explE_succ_eq_condExplE {N Δ : ℕ} {i : Fin N} {t : ℕ} {R I : Finset (Fin N)}
    {ω : DilutedEdge N Δ → Bool}
    (hR : explR (chosenEdges ω) i t = R) (hI : explI (chosenEdges ω) i t = I) :
    explE (chosenEdges ω) i (t + 1) = condExplE R I ((explQuerySet N Δ R)ᶜ.domRestrict ω) := by
  ext e; rw [mem_explE_succ_iff, mem_condExplE_iff, hR, hI]
  exact ⟨fun ⟨heω, hnd, hd⟩ ↦ let ⟨hc, ht⟩ := mem_chosenEdges_iff'.mp heω
      ⟨⟨⟨e, hc⟩, fun hQ ↦ hQ hd⟩, ht, hnd, rfl⟩,
    fun ⟨⟨_, hfnotQ⟩, ht, hnd, hfe⟩ ↦ hfe ▸ ⟨mem_chosenEdges_iff.mpr ht, hnd, not_not.mp hfnotQ⟩⟩
theorem explI_succ_eq_condExplE {N Δ : ℕ} {i : Fin N} {t : ℕ} {R I : Finset (Fin N)}
    {ω : DilutedEdge N Δ → Bool}
    (hR : explR (chosenEdges ω) i t = R) (hI : explI (chosenEdges ω) i t = I) :
    explI (chosenEdges ω) i (t + 1) =
      ((condExplE R I ((explQuerySet N Δ R)ᶜ.domRestrict ω)).biUnion id) ∩
        (Finset.univ \ (R ∪ I)) := by
  rw [explI_succ, explE_succ_eq_condExplE hR hI, explS_eq_univ_sdiff, hR, hI]
private lemma msc_pi_bool (ι : Type*) [Finite ι] : MeasurableSingletonClass (ι → Bool) :=
  ⟨fun _ ↦ by rw [measurableSpace_pi_bool_eq_top]; trivial⟩
private lemma integral_finset_sum_finite {Ω ι : Type*} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset ι)
    (f : ι → Ω → ℝ) : ∫ ω, (∑ j ∈ s, f j ω) ∂μ = ∑ j ∈ s, ∫ ω, f j ω ∂μ := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω; rw [integral_fintype Integrable.of_finite]
  simp_rw [fun j ↦ (integral_fintype (μ := μ) (f := f j) Integrable.of_finite), Finset.smul_sum]
  exact Finset.sum_comm
private lemma integral_ite_one_eq_measureReal {ι : Type*} [Finite ι]
    (p : ι → unitInterval) (P : (ι → Bool) → Prop) [DecidablePred P] :
    ∫ ω, (if P ω then (1 : ℝ) else 0) ∂(bernoulliProdMeasure p) =
      (bernoulliProdMeasure p).real {ω | P ω} := by
  have hmeas : MeasurableSet {ω : ι → Bool | P ω} := by rw [measurableSpace_pi_bool_eq_top]; trivial
  rw [show (fun ω : ι → Bool ↦ if P ω then (1 : ℝ) else 0) =
      ({ω : ι → Bool | P ω}).indicator (1 : (ι → Bool) → ℝ) from by
    ext ω; by_cases h : P ω <;> simp [h], integral_indicator_one hmeas]
private lemma integral_card_subset_eq_sum_measureReal {ι α : Type*} [Finite ι]
    (p : ι → unitInterval) (S : Finset α) (J : (ι → Bool) → Finset α) (hsub : ∀ ω, J ω ⊆ S) :
    ∫ ω, ((J ω).card : ℝ) ∂(bernoulliProdMeasure p) =
      ∑ a ∈ S, (bernoulliProdMeasure p).real {ω | a ∈ J ω} := by
  classical
  have _ := msc_pi_bool ι
  have hsum : ∀ ω, ((J ω).card : ℝ) = ∑ a ∈ S, if a ∈ J ω then (1 : ℝ) else 0 := fun ω ↦ by
    rw [Finset.sum_boole]
    exact_mod_cast congrArg Finset.card (by
      ext a; simp only [Finset.mem_filter]; exact ⟨fun ha ↦ ⟨hsub ω ha, ha⟩, fun ha ↦ ha.2⟩)
  simp_rw [hsum]; rw [integral_finset_sum_finite (bernoulliProdMeasure p)]
  exact Finset.sum_congr rfl fun a _ ↦ integral_ite_one_eq_measureReal p (fun ω ↦ a ∈ J ω)
private lemma integral_prod_mul_finite {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [Finite Ω₁] [Finite Ω₂] [MeasurableSingletonClass Ω₁] [MeasurableSingletonClass Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (f : Ω₁ → ℝ) (g : Ω₂ → ℝ) :
    ∫ z, f z.1 * g z.2 ∂(μ₁.prod μ₂) = (∫ z₁, f z₁ ∂μ₁) * (∫ z₂, g z₂ ∂μ₂) := by
  classical
  let _ : Fintype Ω₁ := Fintype.ofFinite Ω₁; let _ : Fintype Ω₂ := Fintype.ofFinite Ω₂
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite,
    integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hsing : ({(x, y)} : Set (Ω₁ × Ω₂)) = {x} ×ˢ {y} := by ext ⟨a, b⟩; simp [Prod.ext_iff]
  rw [hsing, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
/-- Stepwise conditioning theorem via `splitSetMeasurableEquiv`. -/
theorem integral_cond_explStep {N Δ : ℕ} (α : ℕ → ℝ) (i : Fin N) (t : ℕ)
    (F : (DilutedEdge N Δ → Bool) → ℝ)
    (G : ∀ R : Finset (Fin N), Finset (Fin N) →
      (((explQuerySet N Δ R)ᶜ : Set (DilutedEdge N Δ)) → Bool) → ℝ)
    (hFG : ∀ (R I : Finset (Fin N)) (ω : DilutedEdge N Δ → Bool),
      explR (chosenEdges ω) i t = R → explI (chosenEdges ω) i t = I →
        F ω = G R I ((explQuerySet N Δ R)ᶜ.domRestrict ω)) :
    ∫ ω, F ω ∂(dilutedGraphMeasure N Δ α) =
      ∑ R : Finset (Fin N), ∑ I : Finset (Fin N),
        (dilutedGraphMeasure N Δ α).real
          {ω | explR (chosenEdges ω) i t = R ∧ explI (chosenEdges ω) i t = I} *
          ∫ z₂, G R I z₂ ∂(bernoulliProdMeasure
            fun e : ((explQuerySet N Δ R)ᶜ : Set (DilutedEdge N Δ)) ↦
              dilutedEdgeProb N Δ α e.1) := by
  classical
  let p := dilutedEdgeProb N Δ α; have _ := msc_pi_bool (DilutedEdge N Δ)
  have hdecomp : F = fun ω ↦ ∑ R : Finset (Fin N), ∑ I : Finset (Fin N),
      if explR (chosenEdges ω) i t = R ∧ explI (chosenEdges ω) i t = I then F ω else 0 := by
    ext ω; simp only [show ∀ R : Finset (Fin N), (∑ I : Finset (Fin N),
        if explR (chosenEdges ω) i t = R ∧ explI (chosenEdges ω) i t = I then F ω else 0) =
      if explR (chosenEdges ω) i t = R then F ω else 0 from fun R ↦ by
      by_cases hR : explR (chosenEdges ω) i t = R <;> simp [hR],
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hdecomp, integral_finset_sum_finite (dilutedGraphMeasure N Δ α)]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  rw [integral_finset_sum_finite (dilutedGraphMeasure N Δ α)]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  let Q := explQuerySet N Δ R; let e := splitSetMeasurableEquiv Q
  let μ₁ := bernoulliProdMeasure fun x : Q ↦ p x.1
  let μ₂ := bernoulliProdMeasure fun x : (Qᶜ : Set (DilutedEdge N Δ)) ↦ p x.1
  let A : Set (DilutedEdge N Δ → Bool) :=
    {ω | explR (chosenEdges ω) i t = R ∧ explI (chosenEdges ω) i t = I}
  let B : Set (Q → Bool) := {z₁ | e.symm (z₁, fun _ ↦ false) ∈ A}
  have _ := msc_pi_bool Q; have _ := msc_pi_bool (Qᶜ : Set (DilutedEdge N Δ))
  have hfactor : ∀ (F' : (DilutedEdge N Δ → Bool) → ℝ)
      (H : ((Qᶜ : Set (DilutedEdge N Δ)) → Bool) → ℝ),
      (∀ ω ∈ A, F' ω = H (Qᶜ.domRestrict ω)) →
      ∫ ω, (if ω ∈ A then F' ω else 0) ∂(bernoulliProdMeasure p) =
        (∫ z₁, (if z₁ ∈ B then (1 : ℝ) else 0) ∂μ₁) * (∫ z₂, H z₂ ∂μ₂) := fun F' H hFH ↦ by
    have hrw : (fun ω : DilutedEdge N Δ → Bool ↦ if ω ∈ A then F' ω else 0) =
        fun ω ↦ ((fun z : (Q → Bool) × ((Qᶜ : Set (DilutedEdge N Δ)) → Bool) ↦
          (if z.1 ∈ B then (1 : ℝ) else 0) * H z.2) (e ω)) := by
      ext ω; simp only [e, splitSetMeasurableEquiv_apply]
      have hiff : ω ∈ A ↔ Q.domRestrict ω ∈ B := explRI_eq_iff_domRestrict i t R I ω
      by_cases hω : ω ∈ A
      · simp [hω, hiff.mp hω, hFH ω hω]
      · simp [hω, show Q.domRestrict ω ∉ B from fun h ↦ hω (hiff.mpr h)]
    rw [hrw, (measurePreserving_splitSetMeasurableEquiv p Q).integral_comp'
      (g := fun z : (Q → Bool) × _ ↦ (if z.1 ∈ B then (1 : ℝ) else 0) * H z.2)]
    exact integral_prod_mul_finite μ₁ μ₂ (fun z₁ ↦ if z₁ ∈ B then (1 : ℝ) else 0) H
  have hF1 := hfactor F (G R I) fun ω hω ↦ hFG R I ω hω.1 hω.2
  have hprob := hfactor (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) fun _ _ ↦ rfl
  rw [show ∫ _z₂, (1 : ℝ) ∂μ₂ = 1 by simp [integral_const], mul_one] at hprob
  rw [dilutedGraphMeasure_def]
  change ∫ ω, (if ω ∈ A then F ω else 0) ∂(bernoulliProdMeasure p) =
    (bernoulliProdMeasure p).real A * ∫ z₂, G R I z₂ ∂μ₂
  rw [hF1, ← hprob, integral_ite_one_eq_measureReal p (fun ω ↦ ω ∈ A)]; rfl
private lemma integral_cond_explStep_le {N Δ : ℕ} (α : ℕ → ℝ) (i : Fin N) (t : ℕ)
    (F : (DilutedEdge N Δ → Bool) → ℝ)
    (G : ∀ R : Finset (Fin N), Finset (Fin N) →
      (((explQuerySet N Δ R)ᶜ : Set (DilutedEdge N Δ)) → Bool) → ℝ)
    (B : Finset (Fin N) → Finset (Fin N) → ℝ)
    (hFG : ∀ (R I : Finset (Fin N)) (ω : DilutedEdge N Δ → Bool),
      explR (chosenEdges ω) i t = R → explI (chosenEdges ω) i t = I →
        F ω = G R I ((explQuerySet N Δ R)ᶜ.domRestrict ω))
    (hGB : ∀ (R I : Finset (Fin N)) (ω₀ : DilutedEdge N Δ → Bool),
      explR (chosenEdges ω₀) i t = R → explI (chosenEdges ω₀) i t = I →
        ∫ z₂, G R I z₂ ∂(bernoulliProdMeasure
          fun e : ((explQuerySet N Δ R)ᶜ : Set (DilutedEdge N Δ)) ↦
            dilutedEdgeProb N Δ α e.1) ≤ B R I) :
    ∫ ω, F ω ∂(dilutedGraphMeasure N Δ α) ≤
      ∫ ω, B (explR (chosenEdges ω) i t) (explI (chosenEdges ω) i t)
        ∂(dilutedGraphMeasure N Δ α) := by
  rw [integral_cond_explStep α i t F G hFG,
    integral_cond_explStep α i t (fun ω ↦ B (explR (chosenEdges ω) i t) (explI (chosenEdges ω) i t))
      (fun R I _ ↦ B R I) fun _ _ _ hR hI ↦ by rw [hR, hI]]
  refine Finset.sum_le_sum fun R _ ↦ Finset.sum_le_sum fun I _ ↦ ?_
  by_cases h0 : (dilutedGraphMeasure N Δ α).real
      {ω | explR (chosenEdges ω) i t = R ∧ explI (chosenEdges ω) i t = I} = 0
  · rw [h0, zero_mul, zero_mul]
  · obtain ⟨ω₀, hR₀, hI₀⟩ :
        ({ω | explR (chosenEdges ω) i t = R ∧ explI (chosenEdges ω) i t = I}).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun hemp ↦ h0 (hemp ▸ measureReal_empty)
    rw [show ∫ _z₂, B R I ∂(bernoulliProdMeasure
        fun e : ((explQuerySet N Δ R)ᶜ : Set (DilutedEdge N Δ)) ↦
          dilutedEdgeProb N Δ α e.1) = B R I by simp [integral_const]]
    exact mul_le_mul_of_nonneg_left (hGB R I ω₀ hR₀ hI₀) measureReal_nonneg
end ObservabilityAndConditioning

section CombinatorialAndProbabilityBounds

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
      rw [← Finset.sum_union_inter]
      linarith [Finset.sum_nonneg (s := t a ∩ s.biUnion t) fun x _ ↦ hf x]
    exact this.trans (add_le_add le_rfl ih)
theorem bernoulliProdMeasure_real_eval_pair_true {ι : Type*} (p : ι → unitInterval)
    {e₁ e₂ : ι} (hne : e₁ ≠ e₂) :
    (bernoulliProdMeasure p).real {ω | ω e₁ = true ∧ ω e₂ = true} = (p e₁ : ℝ) * (p e₂ : ℝ) := by
  have hmeas := ((iIndepFun_eval_bernoulliProdMeasure p).indepFun hne).measure_inter_preimage_eq_mul
    ({true} : Set Bool) ({true} : Set Bool) (measurableSet_singleton true)
    (measurableSet_singleton true)
  rw [measureReal_def, show {ω : ι → Bool | ω e₁ = true ∧ ω e₂ = true} =
      ((fun ω : ι → Bool ↦ ω e₁) ⁻¹' {true}) ∩ ((fun ω : ι → Bool ↦ ω e₂) ⁻¹' {true}) from rfl,
    hmeas, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    show (fun ω : ι → Bool ↦ ω e₁) ⁻¹' ({true} : Set Bool) = {ω | ω e₁ = true} from rfl,
    show (fun ω : ι → Bool ↦ ω e₂) ⁻¹' ({true} : Set Bool) = {ω | ω e₂ = true} from rfl,
    bernoulliProdMeasure_real_eval_true, bernoulliProdMeasure_real_eval_true]
theorem measureReal_exists_mem_le {ι : Type*} (p : ι → unitInterval) (U : Finset ι) :
    (bernoulliProdMeasure p).real {ω | ∃ e ∈ U, ω e = true} ≤ ∑ e ∈ U, (p e : ℝ) := by
  rw [show {ω : ι → Bool | ∃ e ∈ U, ω e = true} = ⋃ e ∈ U, {ω : ι → Bool | ω e = true} from by
    ext ω; simp]
  exact (measureReal_biUnion_finset_le U _).trans_eq
    (Finset.sum_congr rfl fun e _ ↦ bernoulliProdMeasure_real_eval_true p e)
/-- Elementary product bound $1 - \prod_{i \in s} (1 - x_i)^{n_i} \le \sum_{i \in s} n_i x_i$. -/
theorem one_sub_prod_pow_le_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ) (n : ι → ℕ)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∏ i ∈ s, (1 - x i) ^ n i ≤ ∑ i ∈ s, (n i : ℝ) * x i := by
  classical
  suffices h : 0 ≤ ∏ i ∈ s, (1 - x i) ^ n i ∧ ∏ i ∈ s, (1 - x i) ^ n i ≤ 1 ∧
      1 - ∏ i ∈ s, (1 - x i) ^ n i ≤ ∑ i ∈ s, (n i : ℝ) * x i from h.2.2
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hp0, hp1, hsum⟩ := ih (fun i hi ↦ hx0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hx1 i (Finset.mem_insert_of_mem hi))
    have ha0 := hx0 a (Finset.mem_insert_self a s); have ha1 := hx1 a (Finset.mem_insert_self a s)
    have hpow := one_add_mul_le_pow (show (-2 : ℝ) ≤ -x a by linarith) (n a)
    rw [show (1 + -x a) ^ n a = (1 - x a) ^ n a by ring] at hpow
    have hpa0 : 0 ≤ (1 - x a) ^ n a := pow_nonneg (by linarith) _
    have hpa1 : (1 - x a) ^ n a ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ⟨mul_nonneg hpa0 hp0, by nlinarith, by nlinarith⟩
theorem choose_sub_two_ratio {N p : ℕ} (hp2 : 2 ≤ p) (hpN : p ≤ N) :
    (N : ℝ) * ((N - 2).choose (p - 2) : ℝ) / (N.choose p : ℝ) =
      (p : ℝ) * ((p : ℝ) - 1) / ((N : ℝ) - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ N)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp2
  have hpos1 : (0 : ℝ) < ((m + 2).choose (q + 2) : ℝ) := by exact_mod_cast Nat.choose_pos hpN
  have hpos2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
  have hnat : (m + 2) * (m + 1) * m.choose q = (q + 2) * (q + 1) * (m + 2).choose (q + 2) := by
    have := Nat.add_one_mul_choose_eq m q; have := Nat.add_one_mul_choose_eq (m + 1) (q + 1)
    nlinarith
  have hr := congrArg (Nat.cast (R := ℝ)) hnat; push_cast at hr
  rw [show m + 2 - 2 = m by omega, show q + 2 - 2 = q by omega, div_eq_div_iff hpos1.ne' hpos2.ne']
  push_cast; linarith
theorem choose_sub_three_ratio {N p : ℕ} (hp3 : 3 ≤ p) (hpN : p ≤ N) :
    (N : ℝ) * ((N - 3).choose (p - 3) : ℝ) / (N.choose p : ℝ) =
      (p : ℝ) * ((p : ℝ) - 1) * ((p : ℝ) - 2) / (((N : ℝ) - 1) * ((N : ℝ) - 2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ N)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp3
  have hpos1 : (0 : ℝ) < ((m + 3).choose (q + 3) : ℝ) := by exact_mod_cast Nat.choose_pos hpN
  have hpos2 : (0 : ℝ) < (((m + 3 : ℕ) : ℝ) - 1) * (((m + 3 : ℕ) : ℝ) - 2) := by
    push_cast; nlinarith
  have hnat : (m + 3) * (m + 2) * (m + 1) * m.choose q =
      (q + 3) * (q + 2) * (q + 1) * (m + 3).choose (q + 3) := by
    have h1 := Nat.add_one_mul_choose_eq m q; have h2 := Nat.add_one_mul_choose_eq (m + 1) (q + 1)
    have h3 := Nat.add_one_mul_choose_eq (m + 2) (q + 2)
    have h12 : (m + 2) * (m + 1) * m.choose q = (q + 2) * (q + 1) * (m + 2).choose (q + 2) := by
      nlinarith
    calc _ = (m + 3) * ((q + 2) * (q + 1) * (m + 2).choose (q + 2)) := by rw [← h12]; ring
      _ = (q + 2) * (q + 1) * ((m + 3).choose (q + 3) * (q + 3)) := by rw [← h3]; ring
      _ = _ := by ring
  have hr := congrArg (Nat.cast (R := ℝ)) hnat; push_cast at hr
  rw [show m + 3 - 3 = m by omega, show q + 3 - 3 = q by omega, div_eq_div_iff hpos1.ne' hpos2.ne']
  push_cast; linarith
private lemma sum_dilutedEdgeProb_contains_le {N Δ : ℕ} {α : ℕ → ℝ}
    (hα : ∀ p ∈ Finset.Icc 2 Δ, 0 ≤ α p) (K : Finset (Fin N)) (f : ℕ → ℝ)
    (hf_le : ∀ p ∈ Finset.Icc 2 Δ, K.card ≤ p → p ≤ N →
      ((N - K.card).choose (p - K.card) : ℝ) * (α p * N / (N.choose p : ℝ)) ≤ f p)
    (hf_nn : ∀ p ∈ Finset.Icc 2 Δ, 0 ≤ f p) :
    ∑ e ∈ (Finset.univ.filter fun e : DilutedEdge N Δ ↦ K ⊆ e.1),
        (dilutedEdgeProb N Δ α e : ℝ) ≤ ∑ p ∈ Finset.Icc 2 Δ, f p := by
  classical
  have hpart : (Finset.univ.filter fun e : DilutedEdge N Δ ↦ K ⊆ e.1) =
      (Finset.Icc 2 Δ).biUnion fun p ↦
        (Finset.univ.filter fun e : DilutedEdge N Δ ↦ K ⊆ e.1 ∧ e.1.card = p) := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun h ↦ ⟨e.1.card, e.2, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
  rw [hpart, Finset.sum_biUnion fun p _ q _ hpq ↦ Finset.disjoint_left.mpr fun e hp hq ↦
    hpq ((Finset.mem_filter.mp hp).2.2.symm.trans (Finset.mem_filter.mp hq).2.2)]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  let F := Finset.univ.filter fun e : DilutedEdge N Δ ↦ K ⊆ e.1 ∧ e.1.card = p
  by_cases hKN : K.card ≤ p ∧ p ≤ N
  · have hcard : F.card ≤ (N - K.card).choose (p - K.card) := by
      rw [← show ((Finset.univ \ K).powersetCard (p - K.card)).card =
          (N - K.card).choose (p - K.card) by
        rw [Finset.card_powersetCard, Finset.card_sdiff,
          Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]]
      refine Finset.card_le_card_of_injOn (fun e ↦ e.1 \ K) (fun e he ↦ ?_) fun e₁ h₁ e₂ h₂ h ↦ ?_
      · obtain ⟨hKe, hcp⟩ := (Finset.mem_filter.mp he).2
        exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
          ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _), by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hKe, hcp]⟩)
      · dsimp only at h; exact Subtype.ext (by
          rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h₁).2.1,
            ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h₂).2.1, h])
    calc ∑ e ∈ F, (dilutedEdgeProb N Δ α e : ℝ)
        ≤ ∑ _e ∈ F, (α p * N / (N.choose p : ℝ)) := Finset.sum_le_sum fun e he ↦ by
          have hc := (Finset.mem_filter.mp he).2.2; rw [← hc]
          exact dilutedEdgeProb_coe_le e (hc ▸ hα p hp)
      _ ≤ ((N - K.card).choose (p - K.card) : ℝ) * (α p * N / (N.choose p : ℝ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
            (div_nonneg (mul_nonneg (hα p hp) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      _ ≤ f p := hf_le p hp hKN.1 hKN.2
  · have hemp : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      obtain ⟨hKe, hcp⟩ := (Finset.mem_filter.mp he).2
      exact hKN ⟨hcp ▸ Finset.card_le_card hKe,
        hcp ▸ (Finset.card_le_univ e.1).trans_eq (Fintype.card_fin N)⟩
    rw [show (Finset.univ.filter fun e : DilutedEdge N Δ ↦ K ⊆ e.1 ∧ e.1.card = p) = ∅ from hemp,
      Finset.sum_empty]
    exact hf_nn p hp
theorem sum_dilutedEdgeProb_pair_le {N Δ : ℕ} {α : ℕ → ℝ}
    (hα : ∀ p ∈ Finset.Icc 2 Δ, 0 ≤ α p) {u v : Fin N} (huv : u ≠ v) :
    ∑ e ∈ (Finset.univ.filter fun e : DilutedEdge N Δ ↦ u ∈ e.1 ∧ v ∈ e.1),
        (dilutedEdgeProb N Δ α e : ℝ) ≤ dilutedLambda Δ α / ((N : ℝ) - 1) := by
  classical
  let K : Finset (Fin N) := {u, v}; have hK : K.card = 2 := Finset.card_pair huv
  have hN2 : (2 : ℝ) ≤ N := by
    exact_mod_cast (hK ▸ (Finset.card_le_univ K).trans_eq (Fintype.card_fin N) : 2 ≤ N)
  rw [show (Finset.univ.filter fun e : DilutedEdge N Δ ↦ u ∈ e.1 ∧ v ∈ e.1) =
      (Finset.univ.filter fun e : DilutedEdge N Δ ↦ K ⊆ e.1) from by
    ext e; simp [K, Finset.insert_subset_iff], dilutedLambda_def, Finset.sum_div]
  refine sum_dilutedEdgeProb_contains_le hα K _ (fun p hp hp2 hpN ↦ ?_) fun p hp ↦ ?_
  · rw [hK, show ((N - 2).choose (p - 2) : ℝ) * (α p * N / (N.choose p : ℝ)) =
        ((N : ℝ) * ((N - 2).choose (p - 2) : ℝ) / (N.choose p : ℝ)) * α p by ring,
      choose_sub_two_ratio (hK ▸ hp2) hpN]; ring_nf; rfl
  · have : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp hp).1
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (hα p hp)) (by linarith)
theorem sum_dilutedEdgeProb_triple_le {N Δ : ℕ} {α : ℕ → ℝ}
    (hα : ∀ p ∈ Finset.Icc 2 Δ, 0 ≤ α p) {u v v' : Fin N}
    (huv : u ≠ v) (huv' : u ≠ v') (hvv' : v ≠ v') :
    ∑ e ∈ (Finset.univ.filter fun e : DilutedEdge N Δ ↦ u ∈ e.1 ∧ v ∈ e.1 ∧ v' ∈ e.1),
        (dilutedEdgeProb N Δ α e : ℝ) ≤
      dilutedLambdaPrime Δ α / (((N : ℝ) - 1) * ((N : ℝ) - 2)) := by
  classical
  let K : Finset (Fin N) := {u, v, v'}
  have hK : K.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, huv']), Finset.card_pair hvv']
  have hN3 : (3 : ℝ) ≤ N := by
    exact_mod_cast (hK ▸ (Finset.card_le_univ K).trans_eq (Fintype.card_fin N) : 3 ≤ N)
  rw [show (Finset.univ.filter fun e : DilutedEdge N Δ ↦ u ∈ e.1 ∧ v ∈ e.1 ∧ v' ∈ e.1) =
      (Finset.univ.filter fun e : DilutedEdge N Δ ↦ K ⊆ e.1) from by
    ext e; simp [K, Finset.insert_subset_iff], dilutedLambdaPrime_def, Finset.sum_div]
  refine sum_dilutedEdgeProb_contains_le hα K _ (fun p hp hp3 hpN ↦ ?_) fun p hp ↦ ?_
  · rw [hK, show ((N - 3).choose (p - 3) : ℝ) * (α p * N / (N.choose p : ℝ)) =
        ((N : ℝ) * ((N - 3).choose (p - 3) : ℝ) / (N.choose p : ℝ)) * α p by ring,
      choose_sub_three_ratio (hK ▸ hp3) hpN]; ring_nf; rfl
  · have : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp hp).1
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith))
      (by linarith)) (hα p hp)) (by nlinarith)
end CombinatorialAndProbabilityBounds

section MomentAndVolumeBounds
private lemma card_sq_eq_card_add_offDiag {α : Type*} (s : Finset α) :
    (s.card : ℝ) ^ 2 = (s.card : ℝ) + (s.offDiag.card : ℝ) := by
  have h : s.card * s.card = s.card + s.offDiag.card := by
    rw [Finset.offDiag_card]; have := Nat.le_mul_self s.card; omega
  have hr := congrArg (Nat.cast (R := ℝ)) h; push_cast at hr; linarith
private lemma card_sdiff_real_le {N : ℕ} {S : Finset (Fin N)} (hN : 1 ≤ N) (hS : S.card ≤ N - 1) :
    (S.card : ℝ) ≤ (N : ℝ) - 1 := by
  have hr : (S.card : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hS
  rwa [Nat.cast_sub hN, Nat.cast_one] at hr
private lemma sum_measureReal_pair_le_mul {ι : Type*} (p : ι → unitInterval)
    (W : Finset (ι × ι)) (U₁ U₂ : Finset ι) (hW : ∀ x ∈ W, x.1 ∈ U₁ ∧ x.2 ∈ U₂ ∧ x.1 ≠ x.2) :
    ∑ x ∈ W, (bernoulliProdMeasure p).real {ω | ω x.1 = true ∧ ω x.2 = true} ≤
      (∑ e₁ ∈ U₁, (p e₁ : ℝ)) * (∑ e₂ ∈ U₂, (p e₂ : ℝ)) := by
  classical
  rw [Finset.sum_congr rfl fun x hx ↦ bernoulliProdMeasure_real_eval_pair_true p (hW x hx).2.2]
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (fun x hx ↦ Finset.mem_product.mpr ⟨(hW x hx).1, (hW x hx).2.1⟩)
    fun x _ _ ↦ mul_nonneg (p x.1).2.1 (p x.2).2.1).trans_eq ?_
  rw [Finset.sum_product, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only; rw [Finset.mul_sum]
private lemma sum_prob_sub_filter_le {N Δ : ℕ} {α : ℕ → ℝ} (R : Finset (Fin N))
    (U : Finset ((explQuerySet N Δ R)ᶜ : Set (DilutedEdge N Δ))) (I : Finset (Fin N))
    (F : Fin N → Finset (DilutedEdge N Δ)) (hsub : U.image Subtype.val ⊆ I.biUnion F)
    (B : ℝ) (hB : ∀ u ∈ I, ∑ e ∈ F u, (dilutedEdgeProb N Δ α e : ℝ) ≤ B) :
    ∑ e ∈ U, (dilutedEdgeProb N Δ α e.1 : ℝ) ≤ B * (I.card : ℝ) := by
  classical
  calc ∑ e ∈ U, (dilutedEdgeProb N Δ α e.1 : ℝ)
      = ∑ e ∈ U.image Subtype.val, (dilutedEdgeProb N Δ α e : ℝ) :=
        (Finset.sum_image (f := fun e : DilutedEdge N Δ ↦ (dilutedEdgeProb N Δ α e : ℝ))
          fun _ _ _ _ h ↦ Subtype.ext h).symm
    _ ≤ ∑ u ∈ I, ∑ e ∈ F u, (dilutedEdgeProb N Δ α e : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ (dilutedEdgeProb N Δ α e).2.1).trans
          (sum_biUnion_le_of_nonneg fun e ↦ (dilutedEdgeProb N Δ α e).2.1)
    _ ≤ B * (I.card : ℝ) := (Finset.sum_le_sum hB).trans_eq (by simp [mul_comm])
private lemma sum_prob_incident_le {N Δ : ℕ} {α : ℕ → ℝ} (hα : ∀ p ∈ Finset.Icc 2 Δ, 0 ≤ α p)
    (R I : Finset (Fin N)) {v : Fin N} (hv : v ∉ I)
    (U : Finset ((explQuerySet N Δ R)ᶜ : Set (DilutedEdge N Δ)))
    (hU : ∀ e ∈ U, v ∈ e.1.1 ∧ ¬ Disjoint e.1.1 I) :
    ∑ e ∈ U, (dilutedEdgeProb N Δ α e.1 : ℝ) ≤
      dilutedLambda Δ α * (I.card : ℝ) / ((N : ℝ) - 1) := by
  classical
  have hsub : U.image Subtype.val ⊆ I.biUnion (fun u ↦
      Finset.univ.filter fun e : DilutedEdge N Δ ↦ u ∈ e.1 ∧ v ∈ e.1) := fun e he ↦ by
    obtain ⟨f, hfU, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hvf, hnd⟩ := hU f hfU; obtain ⟨u, huf, huI⟩ := Finset.not_disjoint_iff.mp hnd
    exact Finset.mem_biUnion.mpr ⟨u, huI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huf, hvf⟩⟩
  simpa [mul_div_right_comm] using sum_prob_sub_filter_le (α := α) R U I _ hsub
    (dilutedLambda Δ α / ((N : ℝ) - 1)) fun u hu ↦
      sum_dilutedEdgeProb_pair_le hα fun heq ↦ hv (heq ▸ hu)
private lemma cond_prob_mem_explI_le {N Δ : ℕ} {α : ℕ → ℝ} (hα : ∀ p ∈ Finset.Icc 2 Δ, 0 ≤ α p)
    (R I : Finset (Fin N)) {v : Fin N} (hvS : v ∈ Finset.univ \ (R ∪ I)) :
    (bernoulliProdMeasure fun e : ((explQuerySet N Δ R)ᶜ : Set (DilutedEdge N Δ)) ↦
        dilutedEdgeProb N Δ α e.1).real
      {z₂ | v ∈ ((condExplE R I z₂).biUnion id) ∩ (Finset.univ \ (R ∪ I))} ≤
      dilutedLambda Δ α * (I.card : ℝ) / ((N : ℝ) - 1) := by
  classical
  let U : Finset ((explQuerySet N Δ R)ᶜ : Set (DilutedEdge N Δ)) :=
    Finset.univ.filter fun e ↦ v ∈ e.1.1 ∧ ¬ Disjoint e.1.1 I
  have hsub : {z₂ : ((explQuerySet N Δ R)ᶜ : Set (DilutedEdge N Δ)) → Bool |
      v ∈ ((condExplE R I z₂).biUnion id) ∩ (Finset.univ \ (R ∪ I))} ⊆
      {z₂ | ∃ e ∈ U, z₂ e = true} := fun z₂ hz₂ ↦ by
    obtain ⟨⟨_, he, hve⟩, -⟩ := (Finset.mem_inter.mp hz₂).imp_left Finset.mem_biUnion.mp
    obtain ⟨f, hft, hnd, rfl⟩ := mem_condExplE_iff.mp he
    exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hve, hnd⟩, hft⟩
  exact ((measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_exists_mem_le _ U)).trans
    (sum_prob_incident_le hα R I (fun h ↦ (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_right _ h))
      U fun _ hf ↦ (Finset.mem_filter.mp hf).2)
private lemma cond_prob_pair_explI_le {N Δ : ℕ} {α : ℕ → ℝ} (hα : ∀ p ∈ Finset.Icc 2 Δ, 0 ≤ α p)
    (R I : Finset (Fin N)) {v v' : Fin N} (hvS : v ∈ Finset.univ \ (R ∪ I))
    (hv'S : v' ∈ Finset.univ \ (R ∪ I)) (hvv' : v ≠ v') :
    (bernoulliProdMeasure fun e : ((explQuerySet N Δ R)ᶜ : Set (DilutedEdge N Δ)) ↦
        dilutedEdgeProb N Δ α e.1).real
      {z₂ | v ∈ ((condExplE R I z₂).biUnion id) ∩ (Finset.univ \ (R ∪ I)) ∧
        v' ∈ ((condExplE R I z₂).biUnion id) ∩ (Finset.univ \ (R ∪ I))} ≤
      dilutedLambdaPrime Δ α * (I.card : ℝ) / (((N : ℝ) - 1) * ((N : ℝ) - 2)) +
        (dilutedLambda Δ α * (I.card : ℝ) / ((N : ℝ) - 1)) ^ 2 := by
  classical
  let Qc : Set (DilutedEdge N Δ) := (explQuerySet N Δ R)ᶜ
  let p₂ : Qc → unitInterval := fun e ↦ dilutedEdgeProb N Δ α e.1
  let U_both : Finset Qc := Finset.univ.filter fun e ↦ v ∈ e.1.1 ∧ v' ∈ e.1.1 ∧ ¬ Disjoint e.1.1 I
  let U₁ : Finset Qc := Finset.univ.filter fun e ↦ v ∈ e.1.1 ∧ v' ∉ e.1.1 ∧ ¬ Disjoint e.1.1 I
  let U₂ : Finset Qc := Finset.univ.filter fun e ↦ v' ∈ e.1.1 ∧ v ∉ e.1.1 ∧ ¬ Disjoint e.1.1 I
  have hcov : {z₂ : Qc → Bool | v ∈ ((condExplE R I z₂).biUnion id) ∩ (Finset.univ \ (R ∪ I)) ∧
        v' ∈ ((condExplE R I z₂).biUnion id) ∩ (Finset.univ \ (R ∪ I))} ⊆
      {z₂ | ∃ e ∈ U_both, z₂ e = true} ∪
        ⋃ x ∈ U₁ ×ˢ U₂, {z₂ | z₂ x.1 = true ∧ z₂ x.2 = true} := fun z₂ ⟨hv_in, hv'_in⟩ ↦ by
    obtain ⟨⟨_, he₁, hve₁⟩, -⟩ := (Finset.mem_inter.mp hv_in).imp_left Finset.mem_biUnion.mp
    obtain ⟨⟨_, he₂, hv'e₂⟩, -⟩ := (Finset.mem_inter.mp hv'_in).imp_left Finset.mem_biUnion.mp
    obtain ⟨f₁, hf₁t, hnd₁, rfl⟩ := mem_condExplE_iff.mp he₁
    obtain ⟨f₂, hf₂t, hnd₂, rfl⟩ := mem_condExplE_iff.mp he₂
    by_cases hv'f₁ : v' ∈ f₁.1.1
    · exact Or.inl ⟨f₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve₁, hv'f₁, hnd₁⟩, hf₁t⟩
    · by_cases hvf₂ : v ∈ f₂.1.1
      · exact Or.inl ⟨f₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvf₂, hv'e₂, hnd₂⟩, hf₂t⟩
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨(f₁, f₂), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve₁, hv'f₁, hnd₁⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'e₂, hvf₂, hnd₂⟩⟩, hf₁t, hf₂t⟩)
  have hprob_cov := ((measureReal_mono (μ := bernoulliProdMeasure p₂) hcov
    (measure_ne_top _ _)).trans (measureReal_union_le _ _)).trans
      (add_le_add le_rfl (measureReal_biUnion_finset_le _ _))
  have hvI : v ∉ I := fun h ↦ (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_right _ h)
  have hv'I : v' ∉ I := fun h ↦ (Finset.mem_sdiff.mp hv'S).2 (Finset.mem_union_right _ h)
  have h1 : (bernoulliProdMeasure p₂).real {z₂ | ∃ e ∈ U_both, z₂ e = true} ≤
      dilutedLambdaPrime Δ α * (I.card : ℝ) / (((N : ℝ) - 1) * ((N : ℝ) - 2)) := by
    have hU_sub : U_both.image Subtype.val ⊆ I.biUnion (fun u ↦
        Finset.univ.filter fun e : DilutedEdge N Δ ↦ u ∈ e.1 ∧ v ∈ e.1 ∧ v' ∈ e.1) := fun e he ↦ by
      obtain ⟨f, hfU, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨-, hvf, hv'f, hnd⟩ := Finset.mem_filter.mp hfU
      obtain ⟨u, huf, huI⟩ := Finset.not_disjoint_iff.mp hnd
      exact Finset.mem_biUnion.mpr
        ⟨u, huI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huf, hvf, hv'f⟩⟩
    refine (measureReal_exists_mem_le p₂ U_both).trans ?_
    simpa [mul_div_right_comm] using sum_prob_sub_filter_le (α := α) R U_both I _ hU_sub
      (dilutedLambdaPrime Δ α / (((N : ℝ) - 1) * ((N : ℝ) - 2)))
      fun u hu ↦ sum_dilutedEdgeProb_triple_le hα
        (fun h ↦ hvI (h ▸ hu)) (fun h ↦ hv'I (h ▸ hu)) hvv'
  have hU₁ := sum_prob_incident_le hα R I hvI U₁
    fun _ hf ↦ ⟨(Finset.mem_filter.mp hf).2.1, (Finset.mem_filter.mp hf).2.2.2⟩
  have hU₂ := sum_prob_incident_le hα R I hv'I U₂
    fun _ hf ↦ ⟨(Finset.mem_filter.mp hf).2.1, (Finset.mem_filter.mp hf).2.2.2⟩
  have h2 := (sum_measureReal_pair_le_mul p₂ (U₁ ×ˢ U₂) U₁ U₂ fun x hx ↦
    let ⟨h1, h2⟩ := Finset.mem_product.mp hx
    ⟨h1, h2, fun heq ↦ (Finset.mem_filter.mp h2).2.2.1 (heq ▸ (Finset.mem_filter.mp h1).2.1)⟩).trans
    ((mul_le_mul hU₁ hU₂ (Finset.sum_nonneg fun e _ ↦ (p₂ e).2.1)
      ((Finset.sum_nonneg fun e _ ↦ (p₂ e).2.1).trans hU₁)).trans_eq (sq _).symm)
  linarith
private lemma integral_card_explI_succ_le {N Δ : ℕ} {α : ℕ → ℝ}
    (hα : ∀ p ∈ Finset.Icc 2 Δ, 0 ≤ α p) (i : Fin N) (t : ℕ) :
    ∫ ω, ((explI (chosenEdges ω) i (t + 1)).card : ℝ) ∂(dilutedGraphMeasure N Δ α) ≤
      dilutedLambda Δ α *
        ∫ ω, ((explI (chosenEdges ω) i t).card : ℝ) ∂(dilutedGraphMeasure N Δ α) := by
  classical
  rw [← integral_const_mul]
  refine integral_cond_explStep_le α i t _
    (fun R I z₂ ↦ ((((condExplE R I z₂).biUnion id) ∩ (Finset.univ \ (R ∪ I))).card : ℝ))
    (fun _ I ↦ dilutedLambda Δ α * (I.card : ℝ))
    (fun R I ω hR hI ↦ by rw [explI_succ_eq_condExplE hR hI]) fun R I ω₀ hR₀ hI₀ ↦ ?_
  let S := Finset.univ \ (R ∪ I)
  let p₂ : ((explQuerySet N Δ R)ᶜ : Set (DilutedEdge N Δ)) → unitInterval :=
    fun e ↦ dilutedEdgeProb N Δ α e.1
  rw [integral_card_subset_eq_sum_measureReal p₂ S
    (fun z₂ ↦ ((condExplE R I z₂).biUnion id) ∩ S) fun _ ↦ Finset.inter_subset_right]
  have hS_nat : S.card ≤ N - 1 :=
    (by rw [explS_eq_univ_sdiff, hR₀, hI₀] : S = explS (chosenEdges ω₀) i t) ▸
      card_explS_le (chosenEdges ω₀) i t
  by_cases hN2 : 2 ≤ N
  · have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      linarith
    have hsum_le := Finset.sum_le_sum fun v (hv : v ∈ S) ↦ cond_prob_mem_explI_le hα R I hv
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    exact (hsum_le.trans (mul_le_mul_of_nonneg_right (card_sdiff_real_le (by omega) hS_nat)
      (div_nonneg (mul_nonneg (dilutedLambda_nonneg hα) (Nat.cast_nonneg _)) hNm1.le))).trans_eq
      (mul_div_cancel₀ _ hNm1.ne')
  · rw [show S = ∅ from Finset.card_eq_zero.mp (by omega), Finset.sum_empty]
    exact mul_nonneg (dilutedLambda_nonneg hα) (Nat.cast_nonneg _)
/-- First-moment bound on infected generations: $\mathbb{E}|I_t| \le \lambda^t$. -/
theorem integral_card_explI_le {N Δ : ℕ} {α : ℕ → ℝ}
    (hα : ∀ p ∈ Finset.Icc 2 Δ, 0 ≤ α p) (i : Fin N) (t : ℕ) :
    ∫ ω, ((explI (chosenEdges ω) i t).card : ℝ) ∂(dilutedGraphMeasure N Δ α) ≤
      dilutedLambda Δ α ^ t := by
  induction t with
  | zero => simp [integral_const]
  | succ t ih =>
    exact (integral_card_explI_succ_le hα i t).trans
      ((mul_le_mul_of_nonneg_left ih (dilutedLambda_nonneg hα)).trans_eq (pow_succ' _ t).symm)
private lemma integral_card_explI_sq_succ_le {N Δ : ℕ} {α : ℕ → ℝ}
    (hα : ∀ p ∈ Finset.Icc 2 Δ, 0 ≤ α p) (i : Fin N) (t : ℕ) :
    ∫ ω, ((explI (chosenEdges ω) i (t + 1)).card : ℝ) ^ 2 ∂(dilutedGraphMeasure N Δ α) ≤
      (dilutedLambda Δ α + dilutedLambdaPrime Δ α) *
          ∫ ω, ((explI (chosenEdges ω) i t).card : ℝ) ∂(dilutedGraphMeasure N Δ α) +
        dilutedLambda Δ α ^ 2 *
          ∫ ω, ((explI (chosenEdges ω) i t).card : ℝ) ^ 2 ∂(dilutedGraphMeasure N Δ α) := by
  classical
  let μ := dilutedGraphMeasure N Δ α
  let lam := dilutedLambda Δ α; let lamp := dilutedLambdaPrime Δ α
  simp_rw [fun ω : DilutedEdge N Δ → Bool ↦
    card_sq_eq_card_add_offDiag (explI (chosenEdges ω) i (t + 1))]
  rw [integral_add Integrable.of_finite Integrable.of_finite]
  have hfirst := integral_card_explI_succ_le hα i t
  have hoff_le : ∫ ω, ((explI (chosenEdges ω) i (t + 1)).offDiag.card : ℝ) ∂μ ≤
      lamp * ∫ ω, ((explI (chosenEdges ω) i t).card : ℝ) ∂μ +
        lam ^ 2 * ∫ ω, ((explI (chosenEdges ω) i t).card : ℝ) ^ 2 ∂μ := by
    rw [show lamp * ∫ ω, ((explI (chosenEdges ω) i t).card : ℝ) ∂μ +
        lam ^ 2 * ∫ ω, ((explI (chosenEdges ω) i t).card : ℝ) ^ 2 ∂μ =
        ∫ ω, (lamp * ((explI (chosenEdges ω) i t).card : ℝ) +
          lam ^ 2 * ((explI (chosenEdges ω) i t).card : ℝ) ^ 2) ∂μ from by
      rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
        integral_const_mul]]
    refine integral_cond_explStep_le α i t _
      (fun R I z₂ ↦ (((((condExplE R I z₂).biUnion id) ∩
        (Finset.univ \ (R ∪ I))).offDiag).card : ℝ))
      (fun _ I ↦ lamp * (I.card : ℝ) + lam ^ 2 * (I.card : ℝ) ^ 2)
      (fun R I ω hR hI ↦ by rw [explI_succ_eq_condExplE hR hI]) fun R I ω₀ hR₀ hI₀ ↦ ?_
    let S := Finset.univ \ (R ∪ I)
    let p₂ : ((explQuerySet N Δ R)ᶜ : Set (DilutedEdge N Δ)) → unitInterval :=
      fun e ↦ dilutedEdgeProb N Δ α e.1
    rw [integral_card_subset_eq_sum_measureReal p₂ S.offDiag
      (fun z₂ ↦ (((condExplE R I z₂).biUnion id) ∩ S).offDiag) fun _ p hp ↦
        let ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hp
        Finset.mem_offDiag.mpr ⟨Finset.inter_subset_right h1, Finset.inter_subset_right h2, hne⟩]
    have hS_nat : S.card ≤ N - 1 :=
      (by rw [explS_eq_univ_sdiff, hR₀, hI₀] : S = explS (chosenEdges ω₀) i t) ▸
        card_explS_le (chosenEdges ω₀) i t
    have hlamp_nn : 0 ≤ lamp := dilutedLambdaPrime_nonneg hα
    by_cases h2N_S : 3 ≤ N ∧ 2 ≤ S.card
    · obtain ⟨hN3, h2S⟩ := h2N_S
      have h3N : (3 : ℝ) ≤ N := by exact_mod_cast hN3
      have hS_real : (S.card : ℝ) ≤ (N : ℝ) - 1 := card_sdiff_real_le (by omega) hS_nat
      have hS_ge2 : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h2S
      have hoff_le_12 : (S.offDiag.card : ℝ) ≤ ((N : ℝ) - 1) * ((N : ℝ) - 2) := by
        rw [show S.offDiag.card = S.card * (S.card - 1) by
          rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one], Nat.cast_mul,
          Nat.cast_sub (by omega), Nat.cast_one]
        exact mul_le_mul hS_real (by linarith) (by linarith) (by linarith)
      have hoff_le_11 : (S.offDiag.card : ℝ) ≤ ((N : ℝ) - 1) ^ 2 := hoff_le_12.trans (by nlinarith)
      have hsum_step : ∑ p ∈ S.offDiag, (bernoulliProdMeasure p₂).real
            {z₂ | p ∈ (((condExplE R I z₂).biUnion id) ∩ S).offDiag} ≤
          ∑ _p ∈ S.offDiag, (lamp * (I.card : ℝ) / (((N : ℝ) - 1) * ((N : ℝ) - 2)) +
            (lam * (I.card : ℝ) / ((N : ℝ) - 1)) ^ 2) := Finset.sum_le_sum fun p hp ↦ by
        obtain ⟨hp1, hp2, hpne⟩ := Finset.mem_offDiag.mp hp
        refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
          (cond_prob_pair_explI_le hα R I hp1 hp2 hpne)
        exact fun _ h ↦ ⟨(Finset.mem_offDiag.mp h).1, (Finset.mem_offDiag.mp h).2.1⟩
      rw [Finset.sum_const, nsmul_eq_mul, mul_add] at hsum_step
      have hterm1 : 0 ≤ lamp * (I.card : ℝ) / (((N : ℝ) - 1) * ((N : ℝ) - 2)) :=
        div_nonneg (mul_nonneg hlamp_nn (Nat.cast_nonneg _)) (by nlinarith)
      have hne1 : (N : ℝ) - 1 ≠ 0 := by linarith
      have hne2 : (N : ℝ) - 2 ≠ 0 := by linarith
      exact (hsum_step.trans (add_le_add (mul_le_mul_of_nonneg_right hoff_le_12 hterm1)
        (mul_le_mul_of_nonneg_right hoff_le_11 (sq_nonneg _)))).trans_eq (by field_simp)
    · have hoff0 : S.offDiag = ∅ := Finset.card_eq_zero.mp (by
        rw [Finset.offDiag_card]
        rcases (show S.card = 0 ∨ S.card = 1 by omega) with h | h <;> simp [h])
      rw [hoff0, Finset.sum_empty]
      exact add_nonneg (mul_nonneg hlamp_nn (Nat.cast_nonneg _)) (by positivity)
  linarith
/-- Second-moment bound on infected generations:
$\mathbb{E}|I_t|^2 \le \sum_{k=t}^{2t} \lambda^k + \lambda' \sum_{k=t-1}^{2(t-1)} \lambda^k$
(with the second sum empty at $t = 0$). -/
theorem integral_card_explI_sq_le {N Δ : ℕ} {α : ℕ → ℝ}
    (hα : ∀ p ∈ Finset.Icc 2 Δ, 0 ≤ α p) (i : Fin N) (t : ℕ) :
    ∫ ω, ((explI (chosenEdges ω) i t).card : ℝ) ^ 2 ∂(dilutedGraphMeasure N Δ α) ≤
      (∑ k ∈ Finset.Icc t (2 * t), dilutedLambda Δ α ^ k) +
        if t = 0 then 0
        else dilutedLambdaPrime Δ α *
          ∑ k ∈ Finset.Icc (t - 1) (2 * (t - 1)), dilutedLambda Δ α ^ k := by
  let lam := dilutedLambda Δ α; let lamp := dilutedLambdaPrime Δ α
  have hlam_nn : 0 ≤ lam := dilutedLambda_nonneg hα
  have hlamp_nn : 0 ≤ lamp := dilutedLambdaPrime_nonneg hα
  suffices hrec : ∫ ω, ((explI (chosenEdges ω) i t).card : ℝ) ^ 2 ∂(dilutedGraphMeasure N Δ α) ≤
      (lam + lamp) * (∑ k ∈ Finset.range t, lam ^ (t - 1 + k)) + lam ^ (2 * t) by
    refine hrec.trans_eq ?_; cases t with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hsum1 : ∑ k ∈ Finset.range (m + 1), lam ^ (m + k) =
          ∑ k ∈ Finset.Icc m (2 * m), lam ^ k :=
        Finset.sum_bij (fun k _ ↦ m + k)
          (fun _ hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun j hj ↦ ⟨j - m, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
            by have := Finset.mem_Icc.mp hj; omega⟩) fun _ _ ↦ rfl
      have hshift : lam * (∑ k ∈ Finset.Icc m (2 * m), lam ^ k) =
          ∑ k ∈ Finset.Icc (m + 1) (2 * m + 1), lam ^ k := by
        rw [Finset.mul_sum]
        exact Finset.sum_bij (fun k _ ↦ k + 1)
          (fun _ hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega) (fun _ _ _ _ h ↦ by omega)
          (fun j hj ↦ ⟨j - 1, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega),
            by rw [Finset.mem_Icc] at hj; omega⟩) fun _ _ ↦ by rw [pow_succ']
      rw [hsum1, add_mul, add_right_comm, hshift, show Finset.Icc (m + 1) (2 * (m + 1)) =
        insert (2 * (m + 1)) (Finset.Icc (m + 1) (2 * m + 1)) from by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp; omega), add_comm (lam ^ (2 * (m + 1)))]
  induction t with
  | zero => simp [integral_const]
  | succ t ih =>
    have hstep := integral_card_explI_sq_succ_le hα i t
    have h1 := mul_le_mul_of_nonneg_left (integral_card_explI_le hα i t)
      (add_nonneg hlam_nn hlamp_nn)
    have h2 := mul_le_mul_of_nonneg_left ih (sq_nonneg lam)
    have halg : (lam + lamp) * lam ^ t +
        lam ^ 2 * ((lam + lamp) * (∑ k ∈ Finset.range t, lam ^ (t - 1 + k)) + lam ^ (2 * t)) =
        (lam + lamp) * (∑ k ∈ Finset.range (t + 1), lam ^ (t + k)) + lam ^ (2 * (t + 1)) := by
      cases t with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]; rw [Finset.sum_range_succ' _ (m + 1), add_zero]
        have hpow_shift : lam ^ 2 * ∑ k ∈ Finset.range (m + 1), lam ^ (m + k) =
            ∑ k ∈ Finset.range (m + 1), lam ^ (m + 1 + (k + 1)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [← pow_add]; congr 1; omega
        rw [show (lam + lamp) * lam ^ (m + 1) + lam ^ 2 *
              ((lam + lamp) * (∑ k ∈ Finset.range (m + 1), lam ^ (m + k)) + lam ^ (2 * (m + 1))) =
            (lam + lamp) * (lam ^ 2 * ∑ k ∈ Finset.range (m + 1), lam ^ (m + k) +
              lam ^ (m + 1)) + lam ^ 2 * lam ^ (2 * (m + 1)) by ring,
          hpow_shift, ← pow_add, show 2 + 2 * (m + 1) = 2 * (m + 2) by omega]
    simp only [Nat.add_sub_cancel]; linarith
/-- Expected volume growth of the closed Berge ball $B_t(i)$ when $\lambda > 1$:
$\mathbb{E}|B_t(i)| \le C \lambda^t$ with $C = \lambda / (\lambda - 1) > 0$. -/
theorem integral_card_ball_le {Δ : ℕ} {α : ℕ → ℝ}
    (hα : ∀ p ∈ Finset.Icc 2 Δ, 0 ≤ α p) (hlam : 1 < dilutedLambda Δ α) :
    ∃ C > 0, ∀ (N : ℕ) (i : Fin N) (t : ℕ),
      ∫ ω, ((ball (toHypergraph (chosenEdges ω)) i t).card : ℝ) ∂(dilutedGraphMeasure N Δ α) ≤
        C * dilutedLambda Δ α ^ t := by
  let lam := dilutedLambda Δ α; have hsub_pos : 0 < lam - 1 := sub_pos.mpr hlam
  refine ⟨lam / (lam - 1), div_pos (by linarith) hsub_pos, fun N i t ↦ ?_⟩
  have _ := msc_pi_bool (DilutedEdge N Δ)
  have hcard_ball : ∀ ω : DilutedEdge N Δ → Bool,
      ((ball (toHypergraph (chosenEdges ω)) i t).card : ℝ) =
        ∑ s ∈ Finset.range (t + 1), ((explI (chosenEdges ω) i s).card : ℝ) := fun ω ↦ by
    rw [ball_eq_explR_succ, explR_eq_biUnion, Finset.card_biUnion]
    · push_cast; rfl
    · exact fun u _ v _ huv ↦
        pairwiseDisjoint_explI (chosenEdges ω) i (Set.mem_univ u) (Set.mem_univ v) huv
  simp_rw [hcard_ball]; rw [integral_finset_sum_finite (dilutedGraphMeasure N Δ α)]
  refine (Finset.sum_le_sum fun s _ ↦ integral_card_explI_le hα i s).trans ?_
  rw [geom_sum_eq hlam.ne' (t + 1)]
  exact (div_le_div_of_nonneg_right (show lam ^ (t + 1) - 1 ≤ lam ^ (t + 1) by linarith)
    hsub_pos.le).trans_eq (by rw [pow_succ', mul_div_right_comm])
end MomentAndVolumeBounds

section LocalHypertreeBounds
/-- First cycle-creation event at step `t`: a hyperedge revealed at step `t` contains two distinct
vertices of `I_{t-1}`. -/
def HasCycleCase1 {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) (t : ℕ) : Prop :=
  ∃ e ∈ explE E i t, ∃ v ∈ explI E i (t - 1), ∃ v' ∈ explI E i (t - 1), v ≠ v' ∧ v ∈ e ∧ v' ∈ e
/-- Second cycle-creation event at step `t`: two distinct hyperedges revealed at step `t` share a
newly infected vertex in `I_t`. -/
def HasCycleCase2 {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) (t : ℕ) : Prop :=
  ∃ e₁ ∈ explE E i t, ∃ e₂ ∈ explE E i t, e₁ ≠ e₂ ∧ ∃ v ∈ explI E i t, v ∈ e₁ ∧ v ∈ e₂
private lemma walk_exists_incoming {V : Type*} {H : Hypergraph V} :
    ∀ {u v : V} (w : H.Walk u v), 1 ≤ w.length →
      ∃ e ∈ w.edges, ∃ x ∈ w.vertices, x ≠ v ∧ x ∈ e ∧ v ∈ e
  | _, _, .nil _, h => by simp at h
  | u, _, .cons e _ hu hv hne (.nil _), _ => ⟨e, by simp, u, by simp, hne, hu, hv⟩
  | _, _, .cons _ _ _ _ _ (.cons e' he' hu' hv' hne' q), _ =>
    let ⟨e, he, x, hx, hne, hxe, hve⟩ :=
      walk_exists_incoming (.cons e' he' hu' hv' hne' q) (by simp)
    ⟨e, List.mem_cons_of_mem _ he, x, List.mem_cons_of_mem _ hx, hne, hxe, hve⟩
private lemma walk_exists_two_edges_of_interior {V : Type*} {H : Hypergraph V} :
    ∀ {u v x : V} (w : H.Walk u v), w.edges.Nodup → x ∈ w.vertices → x ≠ u → x ≠ v →
      ∃ e₁ ∈ w.edges, ∃ e₂ ∈ w.edges, e₁ ≠ e₂ ∧
        (∃ y₁ ∈ w.vertices, y₁ ≠ x ∧ y₁ ∈ e₁ ∧ x ∈ e₁) ∧
        (∃ y₂ ∈ w.vertices, y₂ ≠ x ∧ y₂ ∈ e₂ ∧ x ∈ e₂)
  | _, _, _, .nil _, _, hx, hxu, _ => (hxu (List.mem_singleton.mp hx)).elim
  | u, _, x, .cons (v := v') e _ hu hv hne p, hnd, hx, hxu, hxv => by
    have hxp : x ∈ p.vertices := (List.mem_cons.mp hx).resolve_left hxu
    obtain ⟨he_not, hp_nd⟩ := List.nodup_cons.mp hnd
    by_cases hxeq : x = v'
    · subst hxeq; cases p with
      | nil _ => exact (hxv rfl).elim
      | cons e₂ _ hx₂ hy₂ hne₂ q =>
        exact ⟨e, List.mem_cons_self, e₂, List.mem_cons_of_mem _ List.mem_cons_self,
          fun h ↦ he_not (h ▸ List.mem_cons_self), ⟨u, List.mem_cons_self, hne, hu, hv⟩,
          ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q.start_mem_vertices),
            hne₂.symm, hy₂, hx₂⟩⟩
    · obtain ⟨e₁, he₁, e₂, he₂, hne12, ⟨y₁, hy₁, h1, h2, h3⟩, ⟨y₂, hy₂, h4, h5, h6⟩⟩ :=
        walk_exists_two_edges_of_interior p hp_nd hxp hxeq hxv
      exact ⟨e₁, List.mem_cons_of_mem _ he₁, e₂, List.mem_cons_of_mem _ he₂, hne12,
        ⟨y₁, List.mem_cons_of_mem _ hy₁, h1, h2, h3⟩,
        ⟨y₂, List.mem_cons_of_mem _ hy₂, h4, h5, h6⟩⟩
private lemma cycle_exists_two_edges {V : Type*} {H : Hypergraph V} {u x : V}
    (w : H.Walk u u) (hw : w.IsCycle) (hx : x ∈ w.vertices) :
    ∃ e₁ ∈ w.edges, ∃ e₂ ∈ w.edges, e₁ ≠ e₂ ∧
      (∃ y₁ ∈ w.vertices, y₁ ≠ x ∧ y₁ ∈ e₁ ∧ x ∈ e₁) ∧
      (∃ y₂ ∈ w.vertices, y₂ ≠ x ∧ y₂ ∈ e₂ ∧ x ∈ e₂) := by
  by_cases hxu : x = u
  · subst hxu; cases w with
    | nil _ => have := hw.1; simp at this
    | cons e₁ _ hx₁ hy₁ hne₁ p =>
      obtain ⟨he₁_not, -⟩ := List.nodup_cons.mp hw.2.2
      obtain ⟨e₂, he₂, y₂, hy₂, hne₂, hy₂e₂, hxe₂⟩ :=
        walk_exists_incoming p (by have := hw.1; simp at this; omega)
      exact ⟨e₁, List.mem_cons_self, e₂, List.mem_cons_of_mem _ he₂, fun h ↦ he₁_not (h ▸ he₂),
        ⟨_, List.mem_cons_of_mem _ p.start_mem_vertices, hne₁.symm, hy₁, hx₁⟩,
        ⟨y₂, List.mem_cons_of_mem _ hy₂, hne₂, hy₂e₂, hxe₂⟩⟩
  · exact walk_exists_two_edges_of_interior w hw.2.2 hx hxu hxu

/-- Deterministic cycle classification: if the closed Berge ball subhypergraph of radius `T`
around `i` is not Berge acyclic, then `HasCycleCase1` or `HasCycleCase2` occurs at some
exploration step `t ∈ Finset.Icc 1 (T + 1)`. -/
theorem exists_cycle_step_of_not_isAcyclic_ballSubhypergraph {N : ℕ}
    {E : Finset (Finset (Fin N))} {i : Fin N} {T : ℕ}
    (hcyc : ¬ (ballSubhypergraph (toHypergraph E) i T).IsAcyclic) :
    ∃ t ∈ Finset.Icc 1 (T + 1), HasCycleCase1 E i t ∨ HasCycleCase2 E i t := by
  classical
  rw [isAcyclic_def] at hcyc; push Not at hcyc; obtain ⟨u, w, hw⟩ := hcyc; let H := toHypergraph E
  have hv_dist : ∀ x ∈ w.vertices, x ∈ explI E i (H.dist i x) ∧ H.dist i x ≤ T := fun x hx ↦ by
    have hxb : x ∈ ballSet H i T := by
      simpa only [ballSubhypergraph_vertexSet] using w.mem_vertexSet_of_mem_vertices hx
    have hcoe := H.edist_eq_coe_dist (H.edist_ne_top_iff_vertReachable.mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top T) hxb.2))
    exact ⟨mem_explI_iff_edist_eq.mpr hcoe, by exact_mod_cast (hcoe ▸ hxb.2)⟩
  obtain ⟨v, hvVw, hv_max⟩ := w.vertices.toFinset.exists_max_image (fun x ↦ H.dist i x)
    ⟨u, List.mem_toFinset.mpr w.start_mem_vertices⟩
  have hv_mem : v ∈ w.vertices := List.mem_toFinset.mp hvVw
  let M := H.dist i v; have hvI : v ∈ explI E i M := (hv_dist v hv_mem).1
  have hMT : M ≤ T := (hv_dist v hv_mem).2
  obtain ⟨e₁s, he₁w, e₂s, he₂w, hne_es,
    ⟨y₁, hy₁w, hy₁v, hy₁e₁, hve₁⟩, ⟨y₂, hy₂w, hy₂v, hy₂e₂, hve₂⟩⟩ :=
    cycle_exists_two_edges w hw hv_mem
  have hedge_info : ∀ (es : Set (Fin N)), es ∈ w.edges → v ∈ es →
      ∃ (e : Finset (Fin N)) (t : ℕ), (e : Set (Fin N)) = es ∧
        e ∈ explE E i t ∧ 1 ≤ t ∧ t ≤ T + 1 ∧ (t = M ∨ t = M + 1) := fun es hes hv_es ↦ by
    obtain ⟨heH, -⟩ := mem_ballSubhypergraph_edgeSet_iff.mp (w.mem_edgeSet_of_mem_edges hes)
    obtain ⟨e, heE, rfl⟩ := mem_toHypergraph_edgeSet_iff.mp heH
    obtain ⟨s, he_expl⟩ := exists_mem_explE_of_not_disjoint heE
      ⟨M, Finset.not_disjoint_iff.mpr ⟨v, hv_es, hvI⟩⟩
    have hv_eq : ∀ k, v ∈ explI E i k → M = k := fun k hvk ↦ Nat.cast_injective
      ((mem_explI_iff_edist_eq.mp hvI).symm.trans (mem_explI_iff_edist_eq.mp hvk))
    have hM_cases : s + 1 = M ∨ s + 1 = M + 1 := by
      rcases Finset.mem_union.mp (subset_explI_union_of_mem_explE he_expl hv_es) with hvs | hvss
      · have := hv_eq s hvs; omega
      · have := hv_eq (s + 1) hvss; omega
    exact ⟨e, s + 1, rfl, he_expl, by omega, by omega, hM_cases⟩
  obtain ⟨e₁, t₁, rfl, he₁_expl, ht₁1, ht₁T, ht₁_cases⟩ := hedge_info e₁s he₁w hve₁
  obtain ⟨e₂, t₂, rfl, he₂_expl, ht₂1, ht₂T, ht₂_cases⟩ := hedge_info e₂s he₂w hve₂
  have hcase1_of : ∀ (e : Finset (Fin N)) (y : Fin N),
      e ∈ explE E i (M + 1) → y ∈ w.vertices → y ≠ v → y ∈ e → v ∈ e →
      ∃ t ∈ Finset.Icc 1 (T + 1), HasCycleCase1 E i t ∨ HasCycleCase2 E i t := fun e y he hyw
      hyv hye hve ↦ by
    have hyM_le : H.dist i y ≤ M := hv_max y (List.mem_toFinset.mpr hyw)
    have hyI : y ∈ explI E i M := (Finset.mem_union.mp
      (subset_explI_union_of_mem_explE he hye)).resolve_right fun hy1 ↦ by
      have : H.dist i y = M + 1 := Nat.cast_injective
        ((mem_explI_iff_edist_eq.mp (hv_dist y hyw).1).symm.trans (mem_explI_iff_edist_eq.mp hy1))
      omega
    exact ⟨M + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Or.inl ⟨e, he, v, hvI, y, hyI, hyv.symm, hve, hye⟩⟩
  rcases ht₁_cases with h1 | h1
  · rcases ht₂_cases with h2 | h2
    · exact ⟨M, Finset.mem_Icc.mpr ⟨h1 ▸ ht₁1, h1 ▸ ht₁T⟩, Or.inr
        ⟨e₁, h1 ▸ he₁_expl, e₂, h2 ▸ he₂_expl, fun h ↦ hne_es (congrArg _ h), v, hvI, hve₁, hve₂⟩⟩
    · exact hcase1_of e₂ y₂ (h2 ▸ he₂_expl) hy₂w hy₂v hy₂e₂ hve₂
  · exact hcase1_of e₁ y₁ (h1 ▸ he₁_expl) hy₁w hy₁v hy₁e₁ hve₁
private lemma cond_prob_cycle_step_le {N Δ : ℕ} {α : ℕ → ℝ} (hα : ∀ p ∈ Finset.Icc 2 Δ, 0 ≤ α p)
    (hN2 : 2 ≤ N) (R I : Finset (Fin N)) (hS_le : (Finset.univ \ (R ∪ I)).card ≤ N - 1) :
    (bernoulliProdMeasure fun e : ((explQuerySet N Δ R)ᶜ : Set (DilutedEdge N Δ)) ↦
        dilutedEdgeProb N Δ α e.1).real
      {z₂ | (∃ e ∈ condExplE R I z₂, ∃ v ∈ I, ∃ v' ∈ I, v ≠ v' ∧ v ∈ e ∧ v' ∈ e) ∨
        (∃ e₁ ∈ condExplE R I z₂, ∃ e₂ ∈ condExplE R I z₂, e₁ ≠ e₂ ∧
          ∃ v ∈ ((condExplE R I z₂).biUnion id) ∩ (Finset.univ \ (R ∪ I)), v ∈ e₁ ∧ v ∈ e₂)} ≤
      (dilutedLambda Δ α + dilutedLambda Δ α ^ 2) / ((N : ℝ) - 1) * (I.card : ℝ) ^ 2 := by
  classical
  let Qc : Set (DilutedEdge N Δ) := (explQuerySet N Δ R)ᶜ; let S := Finset.univ \ (R ∪ I)
  let p₂ : Qc → unitInterval := fun e ↦ dilutedEdgeProb N Δ α e.1
  let μ₂ := bernoulliProdMeasure p₂
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have hlam_nn : 0 ≤ dilutedLambda Δ α := dilutedLambda_nonneg hα
  rw [Set.ofPred_or]; refine (measureReal_union_le _ _).trans ?_
  have hcase1 : μ₂.real {z₂ | ∃ e ∈ condExplE R I z₂, ∃ v ∈ I, ∃ v' ∈ I, v ≠ v' ∧ v ∈ e ∧ v' ∈ e} ≤
      dilutedLambda Δ α / ((N : ℝ) - 1) * (I.card : ℝ) ^ 2 := by
    let U₁ : Fin N × Fin N → Finset Qc := fun q ↦
      Finset.univ.filter fun e ↦ q.1 ∈ e.1.1 ∧ q.2 ∈ e.1.1
    have hcov : {z₂ | ∃ e ∈ condExplE R I z₂, ∃ v ∈ I, ∃ v' ∈ I, v ≠ v' ∧ v ∈ e ∧ v' ∈ e} ⊆
        ⋃ q ∈ I.offDiag, {z₂ | ∃ e ∈ U₁ q, z₂ e = true} := fun z₂ ⟨e, he, v, hv, v', hv', hne, hve,
        hv'e⟩ ↦ by
      obtain ⟨f, hft, -, rfl⟩ := mem_condExplE_iff.mp he
      exact Set.mem_iUnion₂.mpr ⟨(v, v'), Finset.mem_offDiag.mpr ⟨hv, hv', hne⟩,
        f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hve, hv'e⟩, hft⟩
    refine ((measureReal_mono hcov (measure_ne_top _ _)).trans
      (measureReal_biUnion_finset_le _ _)).trans ?_
    have hq_le : ∀ q ∈ I.offDiag, μ₂.real {z₂ | ∃ e ∈ U₁ q, z₂ e = true} ≤
        dilutedLambda Δ α / ((N : ℝ) - 1) := fun q hq ↦ (measureReal_exists_mem_le p₂ (U₁ q)).trans
      (by
        have hsub : (U₁ q).image Subtype.val ⊆
            Finset.univ.filter fun e : DilutedEdge N Δ ↦ q.1 ∈ e.1 ∧ q.2 ∈ e.1 := fun e he ↦ by
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩
        exact ((Finset.sum_image (f := fun e : DilutedEdge N Δ ↦ (dilutedEdgeProb N Δ α e : ℝ))
          fun _ _ _ _ h ↦ Subtype.ext h).symm.le.trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦
            (dilutedEdgeProb N Δ α e).2.1)).trans
          (sum_dilutedEdgeProb_pair_le hα (Finset.mem_offDiag.mp hq).2.2))
    have hoff_le : (I.offDiag.card : ℝ) ≤ (I.card : ℝ) ^ 2 := by
      linarith [card_sq_eq_card_add_offDiag I, Nat.cast_nonneg (α := ℝ) I.card]
    have hsum1 := Finset.sum_le_sum hq_le
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hsum1
    exact hsum1.trans (mul_le_mul_of_nonneg_left hoff_le (div_nonneg hlam_nn hNm1.le))
  have hcase2 : μ₂.real {z₂ | ∃ e₁ ∈ condExplE R I z₂, ∃ e₂ ∈ condExplE R I z₂, e₁ ≠ e₂ ∧
        ∃ v ∈ ((condExplE R I z₂).biUnion id) ∩ S, v ∈ e₁ ∧ v ∈ e₂} ≤
      dilutedLambda Δ α ^ 2 / ((N : ℝ) - 1) * (I.card : ℝ) ^ 2 := by
    let U₂ : Fin N → Finset Qc := fun v ↦ Finset.univ.filter fun e ↦ v ∈ e.1.1 ∧ ¬ Disjoint e.1.1 I
    have hcov : {z₂ | ∃ e₁ ∈ condExplE R I z₂, ∃ e₂ ∈ condExplE R I z₂, e₁ ≠ e₂ ∧
          ∃ v ∈ ((condExplE R I z₂).biUnion id) ∩ S, v ∈ e₁ ∧ v ∈ e₂} ⊆
        ⋃ v ∈ S, ⋃ x ∈ (U₂ v).offDiag, {z₂ | z₂ x.1 = true ∧ z₂ x.2 = true} := fun z₂ ⟨e₁, he₁,
        e₂, he₂, hne, v, hv, hve₁, hve₂⟩ ↦ by
      obtain ⟨f₁, hf₁t, hnd₁, rfl⟩ := mem_condExplE_iff.mp he₁
      obtain ⟨f₂, hf₂t, hnd₂, rfl⟩ := mem_condExplE_iff.mp he₂
      exact Set.mem_iUnion₂.mpr ⟨v, (Finset.mem_inter.mp hv).2,
        Set.mem_iUnion₂.mpr ⟨(f₁, f₂), Finset.mem_offDiag.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve₁, hnd₁⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve₂, hnd₂⟩,
            fun h ↦ hne (congrArg (fun f ↦ f.1.1) h)⟩, hf₁t, hf₂t⟩⟩
    refine ((measureReal_mono hcov (measure_ne_top _ _)).trans
      (measureReal_biUnion_finset_le _ _)).trans ?_
    have hv_le : ∀ v ∈ S, μ₂.real (⋃ x ∈ (U₂ v).offDiag, {z₂ | z₂ x.1 = true ∧ z₂ x.2 = true}) ≤
        (dilutedLambda Δ α * (I.card : ℝ) / ((N : ℝ) - 1)) ^ 2 := fun v hvS ↦
      (((measureReal_biUnion_finset_le _ _).trans
        ((sum_measureReal_pair_le_mul p₂ (U₂ v).offDiag (U₂ v) (U₂ v) fun _ hx ↦
          Finset.mem_offDiag.mp hx).trans_eq (sq _).symm)).trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun e _ ↦ (p₂ e).2.1)
          (sum_prob_incident_le hα R I
            (fun h ↦ (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_right _ h)) (U₂ v)
            fun _ hf ↦ (Finset.mem_filter.mp hf).2) 2))
    have hsum2 := Finset.sum_le_sum hv_le
    rw [Finset.sum_const, nsmul_eq_mul] at hsum2
    have hne : (N : ℝ) - 1 ≠ 0 := hNm1.ne'
    exact (hsum2.trans (mul_le_mul_of_nonneg_right (card_sdiff_real_le (by omega) hS_le)
      (sq_nonneg _))).trans_eq (by field_simp [hne])
  have hadd : dilutedLambda Δ α / ((N : ℝ) - 1) * (I.card : ℝ) ^ 2 +
      dilutedLambda Δ α ^ 2 / ((N : ℝ) - 1) * (I.card : ℝ) ^ 2 =
      (dilutedLambda Δ α + dilutedLambda Δ α ^ 2) / ((N : ℝ) - 1) * (I.card : ℝ) ^ 2 := by ring
  linarith
/-- Stepwise probability bound for cycle-creation events at step `t + 1`. -/
theorem prob_cycle_case1_or_case2_le {N Δ : ℕ} {α : ℕ → ℝ}
    (hα : ∀ p ∈ Finset.Icc 2 Δ, 0 ≤ α p) (hN2 : 2 ≤ N) (i : Fin N) (t : ℕ) :
    (dilutedGraphMeasure N Δ α).real
      {ω | HasCycleCase1 (chosenEdges ω) i (t + 1) ∨ HasCycleCase2 (chosenEdges ω) i (t + 1)} ≤
      (dilutedLambda Δ α + dilutedLambda Δ α ^ 2) / ((N : ℝ) - 1) *
        ∫ ω, ((explI (chosenEdges ω) i t).card : ℝ) ^ 2 ∂(dilutedGraphMeasure N Δ α) := by
  classical
  rw [dilutedGraphMeasure_def, ← integral_ite_one_eq_measureReal (dilutedEdgeProb N Δ α),
    ← dilutedGraphMeasure_def, ← integral_const_mul]
  let P : ∀ R : Finset (Fin N), Finset (Fin N) →
      (((explQuerySet N Δ R)ᶜ : Set (DilutedEdge N Δ)) → Bool) → Prop :=
    fun R I z₂ ↦ (∃ e ∈ condExplE R I z₂, ∃ v ∈ I, ∃ v' ∈ I, v ≠ v' ∧ v ∈ e ∧ v' ∈ e) ∨
      (∃ e₁ ∈ condExplE R I z₂, ∃ e₂ ∈ condExplE R I z₂, e₁ ≠ e₂ ∧
        ∃ v ∈ ((condExplE R I z₂).biUnion id) ∩ (Finset.univ \ (R ∪ I)), v ∈ e₁ ∧ v ∈ e₂)
  refine integral_cond_explStep_le α i t _ (fun R I z₂ ↦ if P R I z₂ then 1 else 0)
    (fun _ I ↦ (dilutedLambda Δ α + dilutedLambda Δ α ^ 2) / ((N : ℝ) - 1) * (I.card : ℝ) ^ 2)
    (fun R I ω hR hI ↦ ?_) fun R I ω₀ hR₀ hI₀ ↦ ?_
  · simp only [show (HasCycleCase1 (chosenEdges ω) i (t + 1) ∨
        HasCycleCase2 (chosenEdges ω) i (t + 1)) ↔ P R I ((explQuerySet N Δ R)ᶜ.domRestrict ω) by
      simp only [P, HasCycleCase1, HasCycleCase2, Nat.add_sub_cancel,
        explE_succ_eq_condExplE hR hI, explI_succ_eq_condExplE hR hI, hI]]
  · rw [integral_ite_one_eq_measureReal (fun e : ((explQuerySet N Δ R)ᶜ : Set (DilutedEdge N Δ)) ↦
      dilutedEdgeProb N Δ α e.1) (P R I)]
    exact cond_prob_cycle_step_le hα hN2 R I
      ((by rw [explS_eq_univ_sdiff, hR₀, hI₀] : Finset.univ \ (R ∪ I) = explS (chosenEdges ω₀) i t)
        ▸ card_explS_le (chosenEdges ω₀) i t)
private lemma sum_Icc_pow_le {lam : ℝ} (hlam : 1 < lam) (a b : ℕ) :
    ∑ k ∈ Finset.Icc a b, lam ^ k ≤ lam ^ (b + 1) / (lam - 1) := by
  refine ((Finset.sum_le_sum_of_subset_of_nonneg
    (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
    fun k _ _ ↦ pow_nonneg (by linarith) k).trans_eq (geom_sum_eq hlam.ne' (b + 1))).trans ?_
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- Local acyclicity bound up to logarithmic depth: when $\lambda > 1$, there exists a constant
$C > 0$ depending only on $(\Delta, \alpha)$ such that for all $N \ge 1$, $i \in \mathrm{Fin}\,N$,
and $0 < \varepsilon < 1$, the probability that the closed Berge ball
$B_{\lfloor \delta \log N \rfloor}(i)$ with $\delta = (2 \log \lambda)^{-1}(1 - \varepsilon)$
contains a Berge cycle is at most $C N^{-\varepsilon}$. -/
theorem prob_not_isAcyclic_ballSubhypergraph_le {Δ : ℕ} {α : ℕ → ℝ}
    (hα : ∀ p ∈ Finset.Icc 2 Δ, 0 ≤ α p) (hlam : 1 < dilutedLambda Δ α) :
    ∃ C > 0, ∀ (N : ℕ) (i : Fin N) (ε : ℝ), 0 < ε → ε < 1 →
      (dilutedGraphMeasure N Δ α).real
        {ω | ¬ (ballSubhypergraph (toHypergraph (chosenEdges ω)) i
          (Nat.floor ((2 * Real.log (dilutedLambda Δ α))⁻¹ * (1 - ε) * Real.log N))).IsAcyclic} ≤
        C * (N : ℝ) ^ (-ε) := by
  let lam := dilutedLambda Δ α; let lamp := dilutedLambdaPrime Δ α
  have hlam_sub : 0 < lam - 1 := by linarith
  have hlamp_nn : 0 ≤ lamp := dilutedLambdaPrime_nonneg hα
  have hlam2_gt : 1 < lam ^ 2 := by nlinarith
  have hlam2_sub : 0 < lam ^ 2 - 1 := by linarith
  let K : ℝ := (lam + lam ^ 2) * ((lam + lamp) / (lam - 1)) * (lam ^ 2 / (lam ^ 2 - 1))
  have hK_pos : 0 < K := mul_pos (mul_pos (by nlinarith) (div_pos (by linarith) hlam_sub))
    (div_pos (by positivity) hlam2_sub)
  refine ⟨2 * K, by positivity, fun N i ε hε0 hε1 ↦ ?_⟩
  let δ := (2 * Real.log lam)⁻¹ * (1 - ε); let T := Nat.floor (δ * Real.log N)
  by_cases hN2 : 2 ≤ N
  · have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have hN_pos : (0 : ℝ) < N := by linarith
    have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have hcov : {ω : DilutedEdge N Δ → Bool |
          ¬ (ballSubhypergraph (toHypergraph (chosenEdges ω)) i T).IsAcyclic} ⊆
        ⋃ t ∈ Finset.range (T + 1),
          {ω | HasCycleCase1 (chosenEdges ω) i (t + 1) ∨
            HasCycleCase2 (chosenEdges ω) i (t + 1)} := fun ω hω ↦ by
      obtain ⟨t, ht, hcase⟩ := exists_cycle_step_of_not_isAcyclic_ballSubhypergraph hω
      obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
      exact Set.mem_iUnion₂.mpr ⟨t - 1, Finset.mem_range.mpr (by omega),
        by simpa only [Set.mem_ofPred_eq, Nat.sub_add_cancel ht1] using hcase⟩
    have hsq_bound : ∀ t : ℕ,
        ∫ ω, ((explI (chosenEdges ω) i t).card : ℝ) ^ 2 ∂(dilutedGraphMeasure N Δ α) ≤
          ((lam + lamp) / (lam - 1)) * (lam ^ 2) ^ t := fun t ↦ by
      refine (integral_card_explI_sq_le hα i t).trans ?_
      have h1 := sum_Icc_pow_le hlam t (2 * t)
      have h2 : (if t = 0 then (0 : ℝ)
          else lamp * ∑ k ∈ Finset.Icc (t - 1) (2 * (t - 1)), lam ^ k) ≤
          lamp * (lam ^ (2 * t) / (lam - 1)) := by
        split_ifs with ht0
        · exact mul_nonneg hlamp_nn (div_nonneg (pow_nonneg (by linarith) _) hlam_sub.le)
        · exact mul_le_mul_of_nonneg_left ((sum_Icc_pow_le hlam (t - 1) (2 * (t - 1))).trans
            (div_le_div_of_nonneg_right (pow_le_pow_right₀ hlam.le (by omega)) hlam_sub.le))
            hlamp_nn
      have halg : lam ^ (2 * t + 1) / (lam - 1) + lamp * (lam ^ (2 * t) / (lam - 1)) =
          ((lam + lamp) / (lam - 1)) * (lam ^ 2) ^ t := by rw [pow_succ, pow_mul]; ring
      linarith
    have hsum_geom : ∑ t ∈ Finset.range (T + 1), (lam ^ 2) ^ t ≤
        (lam ^ 2 / (lam ^ 2 - 1)) * (lam ^ 2) ^ T := by
      rw [geom_sum_eq hlam2_gt.ne' (T + 1)]
      exact (div_le_div_of_nonneg_right
        (show (lam ^ 2) ^ (T + 1) - 1 ≤ (lam ^ 2) ^ (T + 1) by linarith) hlam2_sub.le).trans_eq
        (by rw [pow_succ', mul_div_right_comm])
    have hlog_lam_pos : 0 < Real.log lam := Real.log_pos hlam
    have hT_le : (T : ℝ) ≤ δ * Real.log N :=
      Nat.floor_le (mul_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith)) (by linarith))
        (Real.log_pos (by linarith)).le)
    have hpow_T : (lam ^ 2) ^ T ≤ (N : ℝ) ^ (1 - ε) := by
      calc (lam ^ 2) ^ T = Real.exp ((2 * Real.log lam) * (T : ℝ)) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), Real.log_pow]
            push_cast; rfl
        _ ≤ Real.exp ((2 * Real.log lam) * (δ * Real.log N)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT_le (by linarith))
        _ = (N : ℝ) ^ (1 - ε) := by
            rw [Real.rpow_def_of_pos hN_pos]; congr 1; dsimp only [δ]
            have hne : 2 * Real.log lam ≠ 0 := by linarith
            rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, mul_comm]
    have hprob_sum : (dilutedGraphMeasure N Δ α).real
        {ω | ¬ (ballSubhypergraph (toHypergraph (chosenEdges ω)) i T).IsAcyclic} ≤
        ((lam + lam ^ 2) / ((N : ℝ) - 1)) * ((lam + lamp) / (lam - 1)) *
          ∑ t ∈ Finset.range (T + 1), (lam ^ 2) ^ t := by
      refine (((measureReal_mono hcov (measure_ne_top _ _)).trans
        (measureReal_biUnion_finset_le _ _)).trans (Finset.sum_le_sum fun t _ ↦
          (prob_cycle_case1_or_case2_le hα hN2 i t).trans
            (mul_le_mul_of_nonneg_left (hsq_bound t)
              (div_nonneg (by positivity) hNm1.le)))).trans_eq ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hinv_le : (1 : ℝ) / ((N : ℝ) - 1) ≤ 2 / (N : ℝ) :=
      (div_le_div_iff₀ hNm1 hN_pos).mpr (by linarith)
    calc (dilutedGraphMeasure N Δ α).real
            {ω | ¬ (ballSubhypergraph (toHypergraph (chosenEdges ω)) i T).IsAcyclic}
        ≤ K * (1 / ((N : ℝ) - 1)) * (lam ^ 2) ^ T :=
          (hprob_sum.trans (mul_le_mul_of_nonneg_left hsum_geom (by positivity))).trans_eq
            (by dsimp only [K]; ring)
      _ ≤ K * (2 / (N : ℝ)) * (N : ℝ) ^ (1 - ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinv_le hK_pos.le) hpow_T
            (pow_nonneg (by positivity) T) (by positivity)
      _ = (2 * K) * (N : ℝ) ^ (-ε) := by
          rw [show K * (2 / (N : ℝ)) * (N : ℝ) ^ (1 - ε) = (2 * K) * ((N : ℝ) ^ (1 - ε) / (N : ℝ))
              by ring,
            show (1 - ε : ℝ) = (-ε) + 1 by ring, Real.rpow_add hN_pos, Real.rpow_one,
            mul_div_cancel_right₀ _ hN_pos.ne']
  · have hN1 : N = 1 := by have := i.isLt; omega
    subst hN1
    rw [show {ω : DilutedEdge 1 Δ → Bool |
        ¬ (ballSubhypergraph (toHypergraph (chosenEdges ω)) i T).IsAcyclic} = ∅ from by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      intro u w hw; cases w with
      | nil _ => have := hw.1; simp at this
      | cons _ _ _ _ hne _ => exact hne (Subsingleton.elim _ _), measureReal_empty]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (by norm_num) _)

/-- Local hypertree bound up to logarithmic depth: when $\lambda > 1$, there exists a constant
$C > 0$ depending only on $(\Delta, \alpha)$ such that for all $N \ge 1$, $i \in \mathrm{Fin}\,N$,
and $0 < \varepsilon < 1$, the probability that the closed Berge ball
$B_{\lfloor \delta \log N \rfloor}(i)$ with $\delta = (2 \log \lambda)^{-1}(1 - \varepsilon)$
fails to be a hypertree is at most $C N^{-\varepsilon}$. -/
theorem prob_not_isHypertree_ballSubhypergraph_le {Δ : ℕ} {α : ℕ → ℝ}
    (hα : ∀ p ∈ Finset.Icc 2 Δ, 0 ≤ α p) (hlam : 1 < dilutedLambda Δ α) :
    ∃ C > 0, ∀ (N : ℕ) (i : Fin N) (ε : ℝ), 0 < ε → ε < 1 →
      (dilutedGraphMeasure N Δ α).real
        {ω | ¬ (ballSubhypergraph (toHypergraph (chosenEdges ω)) i
          (Nat.floor ((2 * Real.log (dilutedLambda Δ α))⁻¹ * (1 - ε) * Real.log N))).IsHypertree} ≤
        C * (N : ℝ) ^ (-ε) := by
  obtain ⟨C, hC, hbound⟩ := prob_not_isAcyclic_ballSubhypergraph_le hα hlam
  refine ⟨C, hC, fun N i ε hε0 hε1 ↦ ?_⟩
  simpa only [isHypertree_toHypergraph_ballSubhypergraph_iff
    (fun _ ↦ two_le_card_of_mem_chosenEdges)] using hbound N i ε hε0 hε1
end LocalHypertreeBounds

end Papers.arxiv_2404_09409
