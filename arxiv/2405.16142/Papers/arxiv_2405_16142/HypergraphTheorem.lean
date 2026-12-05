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

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2405_16142.HypergraphRado
public import Papers.arxiv_2405_16142.Preliminaries
public import Papers.arxiv_2405_16142.RandomModel

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Characterization of Non-Uniform Probability Sequences Generating the Random `t`-Hypergraph

This module formalizes the characterization of probability sequences `(p_n)_{n ∈ ℕ}` in `[0, 1]`
that admit a bijective assignment to the `t`-element subsets of `ℕ` (`t ≥ 2`) generating the
countable Random `t`-Hypergraph (`Hypergraph.radoHypergraph t`) with probability `1` (or with
positive probability), together with the uniform `p = 1 / 2` and bounded-away-from-`{0, 1}`
constructions and concrete `t = 3` witnesses.

## Main declarations

- `ProbabilityTheory.measurableSet_hasUniformExtensionProperty_randomUniformHypergraph`,
  `ProbabilityTheory.measurableSet_nonempty_iso_radoHypergraph_randomUniformHypergraph`:
  measurability of property `(★_t)` and of isomorphism to `Hypergraph.radoHypergraph t` in the
  product `σ`-algebra on `{e : Finset V // e.card = t} → Bool`.
- `ProbabilityTheory.bernoulliProductMeasure_radoHypergraph_eq_one_of_Icc`,
  `ProbabilityTheory.bernoulliProductMeasure_radoHypergraph_half_eq_one`:
  almost sure generation of `Hypergraph.radoHypergraph t` when all hyperedge probabilities lie in
  `[ε, 1 - ε]` (`ε > 0`), and in particular when every `t`-set is included independently with
  probability `1 / 2`.
- `ProbabilityTheory.exists_equiv_bernoulliProductMeasure_radoHypergraph_eq_one`:
  divergence of `∑ n, (p n) ^ k` and `∑ n, (1 - p n) ^ k` for every `k : ℕ` yields a bijection
  `f : {e : Finset ℕ // e.card = t} ≃ ℕ` generating `Hypergraph.radoHypergraph t` almost surely.
- `ProbabilityTheory.bernoulliProductMeasure_radoHypergraph_eq_zero_of_not_forall`:
  if some power series `∑ n, (p n) ^ k` or `∑ n, (1 - p n) ^ k` converges, then every bijection
  `f : {e : Finset ℕ // e.card = t} ≃ ℕ` produces `Hypergraph.radoHypergraph t` with
  probability `0`.
- `ProbabilityTheory.tfae_radoHypergraph_bernoulliProductMeasure`,
  `ProbabilityTheory.exists_bernoulliProductMeasure_radoHypergraph_eq_one_iff`,
  `ProbabilityTheory.exists_bernoulliProductMeasure_radoHypergraph_pos_iff`,
  `ProbabilityTheory.bernoulliProductMeasure_radoHypergraph_dichotomy`:
  full `List.TFAE` equivalence, iff forms, and `0`/`1` dichotomy for random `t`-hypergraphs.
- `ProbabilityTheory.exists_equiv_radoHypergraph_three_invLogShiftSeq`,
  `ProbabilityTheory.bernoulliProductMeasure_radoHypergraph_three_half_pow_eq_zero`:
  concrete `t = 3` positive (`1 / log (n + 3)`) and negative (`(1 / 2) ^ n`) intended-domain
  witnesses.

## Source correspondence

- Uniform `p = 1 / 2` generation of the Random `t`-Hypergraph
  (`main.tex`, lines 228–230):
  `ProbabilityTheory.bernoulliProductMeasure_radoHypergraph_eq_one_of_Icc`,
  `ProbabilityTheory.bernoulliProductMeasure_radoHypergraph_half_eq_one`.
- Theorem on the Random `t`-Hypergraph (`\label{RHP1}`,
  `main.tex`, lines 232–244):
  `ProbabilityTheory.exists_equiv_bernoulliProductMeasure_radoHypergraph_eq_one`,
  `ProbabilityTheory.bernoulliProductMeasure_radoHypergraph_eq_zero_of_not_forall`,
  `ProbabilityTheory.tfae_radoHypergraph_bernoulliProductMeasure`,
  `ProbabilityTheory.exists_bernoulliProductMeasure_radoHypergraph_eq_one_iff`,
  `ProbabilityTheory.exists_bernoulliProductMeasure_radoHypergraph_pos_iff`,
  `ProbabilityTheory.bernoulliProductMeasure_radoHypergraph_dichotomy`.

-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Hypergraph unitInterval

namespace Papers.arxiv_2405_16142

namespace ProbabilityTheory

/-! ### Auxiliary combinatorics and measurability -/

section Helpers

/-- Given `1 ≤ t`, a vertex `v`, and a finite family `A` of `(t - 1)`-element finsets none of which
contains `v`, the finset of `t`-element finsets `insert v a` for `a ∈ A`. -/
private def insertEdges {V : Type*} [DecidableEq V] {t : ℕ} (ht : 1 ≤ t) (v : V)
    (A : Finset {s : Finset V // s.card = t - 1}) (hv : ∀ a ∈ A, v ∉ a.1) :
    Finset {e : Finset V // e.card = t} :=
  A.attach.image fun a ↦
    ⟨insert v a.1.1, by rw [Finset.card_insert_of_notMem (hv a.1 a.2), a.1.2]; omega⟩

private lemma insertEdges_card {V : Type*} [DecidableEq V] {t : ℕ} (ht : 1 ≤ t) (v : V)
    (A : Finset {s : Finset V // s.card = t - 1}) (hv : ∀ a ∈ A, v ∉ a.1) :
    (insertEdges ht v A hv).card = A.card := by
  unfold insertEdges
  rw [Finset.card_image_of_injective]
  · exact Finset.card_attach
  · intro a₁ a₂ h
    have hval : insert v a₁.1.1 = insert v a₂.1.1 := congrArg Subtype.val h
    have herase : a₁.1.1 = a₂.1.1 := by
      have h1 := congrArg (fun s : Finset V ↦ s.erase v) hval
      simpa [Finset.erase_insert (hv a₁.1 a₁.2), Finset.erase_insert (hv a₂.1 a₂.2)] using h1
    exact Subtype.ext (Subtype.ext herase)

private lemma disjoint_insertEdges_of_disjoint {V : Type*} [DecidableEq V] {t : ℕ} (ht : 1 ≤ t)
    (v : V) {A B : Finset {s : Finset V // s.card = t - 1}} (hAB : Disjoint A B)
    (hvA : ∀ a ∈ A, v ∉ a.1) (hvB : ∀ b ∈ B, v ∉ b.1) :
    Disjoint (insertEdges ht v A hvA) (insertEdges ht v B hvB) := by
  rw [Finset.disjoint_left]
  intro e heA heB
  rcases Finset.mem_image.mp heA with ⟨a, -, rfl⟩
  rcases Finset.mem_image.mp heB with ⟨b, -, hba⟩
  have hval : insert v b.1.1 = insert v a.1.1 := congrArg Subtype.val hba
  have herase : b.1.1 = a.1.1 := by
    have h1 := congrArg (fun s : Finset V ↦ s.erase v) hval
    simpa [Finset.erase_insert (hvB b.1 b.2), Finset.erase_insert (hvA a.1 a.2)] using h1
  have hab : a.1 = b.1 := Subtype.ext herase.symm
  exact Finset.disjoint_left.mp hAB a.2 (hab ▸ b.2)

private lemma disjoint_insertEdges_union_of_ne {V : Type*} [DecidableEq V] {t : ℕ} (ht : 1 ≤ t)
    {A B : Finset {s : Finset V // s.card = t - 1}} {U : Finset V}
    (hU : ∀ s ∈ A ∪ B, s.1 ⊆ U) {v₁ v₂ : V} (hv₁ : v₁ ∉ U) (hv₂ : v₂ ∉ U) (hne : v₁ ≠ v₂)
    (hv₁A : ∀ a ∈ A, v₁ ∉ a.1) (hv₁B : ∀ b ∈ B, v₁ ∉ b.1)
    (hv₂A : ∀ a ∈ A, v₂ ∉ a.1) (hv₂B : ∀ b ∈ B, v₂ ∉ b.1) :
    Disjoint (insertEdges ht v₁ A hv₁A ∪ insertEdges ht v₁ B hv₁B)
      (insertEdges ht v₂ A hv₂A ∪ insertEdges ht v₂ B hv₂B) := by
  have hmem_sub : ∀ {v : V} {hvA : ∀ a ∈ A, v ∉ a.1} {hvB : ∀ b ∈ B, v ∉ b.1}
      {e : {e : Finset V // e.card = t}},
      e ∈ insertEdges ht v A hvA ∪ insertEdges ht v B hvB →
        ∃ s ∈ A ∪ B, e.1 = insert v s.1 := by
    intro v hvA hvB e he
    rcases Finset.mem_union.mp he with heA | heB
    · rcases Finset.mem_image.mp heA with ⟨a, -, rfl⟩
      exact ⟨a.1, Finset.mem_union_left B a.2, rfl⟩
    · rcases Finset.mem_image.mp heB with ⟨b, -, rfl⟩
      exact ⟨b.1, Finset.mem_union_right A b.2, rfl⟩
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  obtain ⟨s₁, hs₁, he₁eq⟩ := hmem_sub he₁
  obtain ⟨s₂, hs₂, he₂eq⟩ := hmem_sub he₂
  have hv₁mem : v₁ ∈ insert v₂ s₂.1 := by
    rw [← he₂eq, he₁eq]
    exact Finset.mem_insert_self v₁ s₁.1
  rcases Finset.mem_insert.mp hv₁mem with rfl | hv₁s₂
  · exact hne rfl
  · exact hv₁ (hU s₂ hs₂ hv₁s₂)

private lemma mem_edgePatternEvent_insertEdges_iff {V : Type*} [DecidableEq V] {t : ℕ}
    (ht : 1 ≤ t) (v : V) (A B : Finset {s : Finset V // s.card = t - 1})
    (hvA : ∀ a ∈ A, v ∉ a.1) (hvB : ∀ b ∈ B, v ∉ b.1)
    (ω : {e : Finset V // e.card = t} → Bool) :
    ω ∈ edgePatternEvent (insertEdges ht v A hvA) (insertEdges ht v B hvB) ↔
      (∀ a ∈ A, insert v (a.1 : Set V) ∈ E(randomUniformHypergraph t ω)) ∧
      (∀ b ∈ B, insert v (b.1 : Set V) ∉ E(randomUniformHypergraph t ω)) := by
  rw [mem_edgePatternEvent_iff]
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · rw [insert_mem_edgeSet_randomUniformHypergraph_iff ht ω a (hvA a ha)]
      exact hA _ (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩)
    · rw [insert_mem_edgeSet_randomUniformHypergraph_iff ht ω b (hvB b hb)]
      exact Bool.eq_false_iff.mp
        (hB _ (Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩))
  · rintro ⟨hA, hB⟩
    refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
    · rcases Finset.mem_image.mp he with ⟨a, -, rfl⟩
      exact (insert_mem_edgeSet_randomUniformHypergraph_iff ht ω a.1 (hvA a.1 a.2)).mp (hA a.1 a.2)
    · rcases Finset.mem_image.mp he with ⟨b, -, rfl⟩
      rw [Bool.eq_false_iff]
      intro htrue
      exact hB b.1 b.2
        ((insert_mem_edgeSet_randomUniformHypergraph_iff ht ω b.1 (hvB b.1 b.2)).mpr htrue)

private lemma measure_iInter_eq_one_of_subset_measurable {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] {μ : Measure Ω} [IsProbabilityMeasure μ] {s t : ι → Set Ω}
    (ht_sub : ∀ i, t i ⊆ s i) (ht_meas : ∀ i, MeasurableSet (t i)) (ht_one : ∀ i, μ (t i) = 1) :
    μ (⋂ i, s i) = 1 := by
  have hcompl : μ (⋂ i, t i)ᶜ = 0 := by
    rw [Set.compl_iInter]
    refine measure_iUnion_null fun i ↦ ?_
    exact (prob_compl_eq_zero_iff (ht_meas i)).mpr (ht_one i)
  have ht_inter : μ (⋂ i, t i) = 1 :=
    (prob_compl_eq_zero_iff (MeasurableSet.iInter ht_meas)).mp hcompl
  refine le_antisymm prob_le_one ?_
  rw [← ht_inter]
  exact measure_mono (Set.iInter_mono ht_sub)

private lemma not_summable_of_forall_ge_pos {u : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hge : ∀ n, c ≤ u n) : ¬ Summable u := by
  intro hsum
  have h0 : Tendsto u atTop (nhds 0) := hsum.tendsto_atTop_zero
  have hlt : ∀ᶠ n in atTop, u n < c := h0.eventually (Iio_mem_nhds hc)
  obtain ⟨n, hn⟩ := hlt.exists
  linarith [hge n]

private lemma prod_le_sum_pow {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {x : α → ℝ} (hx : ∀ e ∈ s, 0 ≤ x e) :
    ∏ e ∈ s, x e ≤ ∑ e ∈ s, (x e) ^ s.card := by
  obtain ⟨e₀, he₀, hmax⟩ := s.exists_max_image x hs
  calc
    ∏ e ∈ s, x e ≤ ∏ _e ∈ s, x e₀ := Finset.prod_le_prod₀ hx fun e he ↦ hmax e he
    _ = (x e₀) ^ s.card := Finset.prod_const (x e₀)
    _ ≤ ∑ e ∈ s, (x e) ^ s.card :=
      Finset.single_le_sum (fun e he ↦ pow_nonneg (hx e he) s.card) he₀

private lemma nonempty_equiv_nat_of_countable_infinite (α : Type*) [Countable α] [Infinite α] :
    Nonempty (ℕ ≃ α) := by
  classical
  obtain ⟨ι, hι⟩ := exists_injective_nat α
  have hinf : (Set.range ι).Infinite := Set.infinite_range_of_injective hι
  let e₁ : ℕ ≃ Set.range ι :=
    Equiv.ofBijective
      (fun n ↦ ⟨Nat.nth (· ∈ Set.range ι) n, Nat.nth_mem_of_infinite hinf n⟩)
      ⟨fun m n h ↦ Nat.nth_injective hinf (congrArg Subtype.val h),
        fun ⟨y, hy⟩ ↦ by
          have hrange : Set.range (Nat.nth (· ∈ Set.range ι)) = Set.range ι :=
            Nat.range_nth_of_infinite hinf
          rw [← hrange] at hy
          obtain ⟨n, hn⟩ := hy
          exact ⟨n, Subtype.ext hn⟩⟩
  exact ⟨e₁.trans (Equiv.ofInjective ι hι).symm⟩

private lemma exists_equiv_of_inj_coinfinite {α β γ : Type*} [Countable α] [Countable β]
    (φ : γ → α) (ψ : γ → β)
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (hφc : (Set.range φ)ᶜ.Infinite) (hψc : (Set.range ψ)ᶜ.Infinite) :
    ∃ f : α ≃ β, ∀ x : γ, f (φ x) = ψ x := by
  classical
  have : Infinite ((Set.range φ)ᶜ : Set α) := Set.infinite_coe_iff.mpr hφc
  have : Infinite ((Set.range ψ)ᶜ : Set β) := Set.infinite_coe_iff.mpr hψc
  obtain ⟨eα⟩ := nonempty_equiv_nat_of_countable_infinite ((Set.range φ)ᶜ : Set α)
  obtain ⟨eβ⟩ := nonempty_equiv_nat_of_countable_infinite ((Set.range ψ)ᶜ : Set β)
  let eRange : Set.range φ ≃ Set.range ψ :=
    (Equiv.ofInjective φ hφ).symm.trans (Equiv.ofInjective ψ hψ)
  let eCompl : ((Set.range φ)ᶜ : Set α) ≃ ((Set.range ψ)ᶜ : Set β) := eα.symm.trans eβ
  let f : α ≃ β :=
    (Equiv.Set.sumCompl (Set.range φ)).symm.trans
      ((Equiv.sumCongr eRange eCompl).trans (Equiv.Set.sumCompl (Set.range ψ)))
  refine ⟨f, fun x ↦ ?_⟩
  have hsymm : (Equiv.Set.sumCompl (Set.range φ)).symm (φ x) =
      Sum.inl ⟨φ x, ⟨x, rfl⟩⟩ := by
    apply (Equiv.Set.sumCompl (Set.range φ)).injective
    simp
  have heRange : eRange ⟨φ x, ⟨x, rfl⟩⟩ = ⟨ψ x, ⟨x, rfl⟩⟩ := by
    change (Equiv.ofInjective ψ hψ) ((Equiv.ofInjective φ hφ).symm (Equiv.ofInjective φ hφ x)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  change Equiv.Set.sumCompl (Set.range ψ)
    (Equiv.sumCongr eRange eCompl ((Equiv.Set.sumCompl (Set.range φ)).symm (φ x))) = ψ x
  rw [hsymm]
  simp [heRange]

private lemma measurableSet_insert_mem_randomUniformHypergraph {V : Type*} (t : ℕ) (v : V)
    (s : {s : Finset V // s.card = t - 1}) :
    MeasurableSet
      {ω : {e : Finset V // e.card = t} → Bool |
        insert v (s.1 : Set V) ∈ E(randomUniformHypergraph t ω)} := by
  classical
  by_cases h : 1 ≤ t ∧ v ∉ s.1
  · have heq :
        {ω : {e : Finset V // e.card = t} → Bool |
          insert v (s.1 : Set V) ∈ E(randomUniformHypergraph t ω)} =
        (fun ω : {e : Finset V // e.card = t} → Bool ↦
          ω ⟨insert v s.1, by rw [Finset.card_insert_of_notMem h.2, s.2]; omega⟩) ⁻¹' {true} := by
      ext ω
      simp [insert_mem_edgeSet_randomUniformHypergraph_iff h.1 ω s h.2]
    rw [heq]
    exact (measurable_pi_apply _) (MeasurableSet.singleton true)
  · have hempty :
        {ω : {e : Finset V // e.card = t} → Bool |
          insert v (s.1 : Set V) ∈ E(randomUniformHypergraph t ω)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hmem
      have hcard := (isUniform_randomUniformHypergraph t ω).ncard_eq hmem
      by_cases ht1 : 1 ≤ t
      · have hvs : v ∈ s.1 := by
          by_contra hnot
          exact h ⟨ht1, hnot⟩
        rw [Set.insert_eq_of_mem (Finset.mem_coe.mpr hvs), Set.ncard_coe_finset, s.2] at hcard
        omega
      · have ht0 : t = 0 := by omega
        subst ht0
        have hpos : 0 < (insert v (s.1 : Set V)).ncard :=
          (Set.ncard_pos (s.1.finite_toSet.insert v)).mpr (Set.insert_nonempty v _)
        omega
    rw [hempty]
    exact MeasurableSet.empty

end Helpers

/-! ### Measurability of property `(★_t)` and isomorphism to `radoHypergraph t` -/

section Measurability

/-- For any countable vertex type `V` and any `t : ℕ`, the event that `randomUniformHypergraph t ω`
satisfies property `(★_t)` is measurable in the product `σ`-algebra on
`{e : Finset V // e.card = t} → Bool`. -/
theorem measurableSet_hasUniformExtensionProperty_randomUniformHypergraph {V : Type*}
    [Countable V] (t : ℕ) :
    MeasurableSet
      {ω : {e : Finset V // e.card = t} → Bool |
        Hypergraph.HasUniformExtensionProperty (randomUniformHypergraph t ω) t} := by
  have heq :
      {ω : {e : Finset V // e.card = t} → Bool |
        Hypergraph.HasUniformExtensionProperty (randomUniformHypergraph t ω) t} =
      ⋂ p : {p : Finset {s : Finset V // s.card = t - 1} ×
          Finset {s : Finset V // s.card = t - 1} // Disjoint p.1 p.2},
        ⋃ v : V,
          (⋂ a ∈ p.1.1,
            {ω | insert v (a.1 : Set V) ∈ E(randomUniformHypergraph t ω)}) ∩
          (⋂ b ∈ p.1.2,
            {ω | insert v (b.1 : Set V) ∈ E(randomUniformHypergraph t ω)}ᶜ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Hypergraph.hasUniformExtensionProperty_def,
      randomUniformHypergraph_vertexSet, Set.mem_univ, true_and, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_compl_iff, Subtype.forall, Prod.forall]
  rw [heq]
  refine MeasurableSet.iInter fun p ↦ MeasurableSet.iUnion fun v ↦ MeasurableSet.inter ?_ ?_
  · exact Finset.measurableSet_biInter p.1.1 fun a _ ↦
      measurableSet_insert_mem_randomUniformHypergraph t v a
  · exact Finset.measurableSet_biInter p.1.2 fun b _ ↦
      (measurableSet_insert_mem_randomUniformHypergraph t v b).compl

/-- For a countably infinite vertex type `V` and `2 ≤ t`, the event that
`randomUniformHypergraph t ω` is isomorphic to `Hypergraph.radoHypergraph t` is measurable. -/
theorem measurableSet_nonempty_iso_radoHypergraph_randomUniformHypergraph {V : Type*}
    [Countable V] [Infinite V] {t : ℕ} (ht : 2 ≤ t) :
    MeasurableSet
      {ω : {e : Finset V // e.card = t} → Bool |
        Nonempty ((randomUniformHypergraph t ω).Iso (Hypergraph.radoHypergraph t))} := by
  have heq :
      {ω : {e : Finset V // e.card = t} → Bool |
        Nonempty ((randomUniformHypergraph t ω).Iso (Hypergraph.radoHypergraph t))} =
      {ω : {e : Finset V // e.card = t} → Bool |
        Hypergraph.HasUniformExtensionProperty (randomUniformHypergraph t ω) t} := by
    ext ω
    exact Hypergraph.nonempty_iso_radoHypergraph_iff ht
      (randomUniformHypergraph_vertexSet t ω) (isUniform_randomUniformHypergraph t ω)
  rw [heq]
  exact measurableSet_hasUniformExtensionProperty_randomUniformHypergraph t

end Measurability

/-! ### Almost sure generation for probabilities bounded away from `0` and `1` -/

section UniformGeneration

/-- If `V` is countably infinite, `2 ≤ t`, and every `t`-element subset of `V` has inclusion
probability in `[ε, 1 - ε]` for some `ε > 0`, then `randomUniformHypergraph t ω` is almost surely
isomorphic to `Hypergraph.radoHypergraph t`. -/
theorem bernoulliProductMeasure_radoHypergraph_eq_one_of_Icc {V : Type*}
    [Countable V] [Infinite V] {t : ℕ} (ht : 2 ≤ t)
    (q : {e : Finset V // e.card = t} → I) {ε : ℝ} (hε : 0 < ε)
    (hq : ∀ e, (q e : ℝ) ∈ Set.Icc ε (1 - ε)) :
    bernoulliProductMeasure q
      {ω | Nonempty ((randomUniformHypergraph t ω).Iso (Hypergraph.radoHypergraph t))} = 1 := by
  classical
  have hEvent :
      {ω : {e : Finset V // e.card = t} → Bool |
        Nonempty ((randomUniformHypergraph t ω).Iso (Hypergraph.radoHypergraph t))} =
      ⋂ p : {p : Finset {s : Finset V // s.card = t - 1} ×
          Finset {s : Finset V // s.card = t - 1} // Disjoint p.1 p.2},
        {ω | ∃ v : V,
          (∀ a ∈ p.1.1, insert v (a.1 : Set V) ∈ E(randomUniformHypergraph t ω)) ∧
          (∀ b ∈ p.1.2, insert v (b.1 : Set V) ∉ E(randomUniformHypergraph t ω))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall, Prod.forall]
    rw [Hypergraph.nonempty_iso_radoHypergraph_iff ht
      (randomUniformHypergraph_vertexSet t ω) (isUniform_randomUniformHypergraph t ω),
      Hypergraph.hasUniformExtensionProperty_def]
    simp [randomUniformHypergraph_vertexSet]
  rw [hEvent]
  let Pair := {p : Finset {s : Finset V // s.card = t - 1} ×
    Finset {s : Finset V // s.card = t - 1} // Disjoint p.1 p.2}
  let U : Pair → Finset V := fun p ↦ (p.1.1 ∪ p.1.2).biUnion Subtype.val
  have hU_sub : ∀ (p : Pair) (s : {s : Finset V // s.card = t - 1}),
      s ∈ p.1.1 ∪ p.1.2 → s.1 ⊆ U p := fun p s hs x hx ↦
    Finset.mem_biUnion.mpr ⟨s, hs, hx⟩
  have hV_ex : ∀ p : Pair, ∃ v : ℕ → V, Function.Injective v ∧ ∀ j, v j ∉ U p := by
    intro p
    have hinf : ((U p : Finset V) : Set V)ᶜ.Infinite := (U p).finite_toSet.infinite_compl
    have : Infinite {x : V // x ∉ U p} := Set.infinite_coe_iff.mpr hinf
    let emb := Infinite.natEmbedding {x : V // x ∉ U p}
    exact ⟨fun j ↦ (emb j).1, Subtype.val_injective.comp emb.injective, fun j ↦ (emb j).2⟩
  let v : Pair → ℕ → V := fun p ↦ (hV_ex p).choose
  have hv_inj : ∀ p, Function.Injective (v p) := fun p ↦ (hV_ex p).choose_spec.1
  have hv_notU : ∀ p j, v p j ∉ U p := fun p j ↦ (hV_ex p).choose_spec.2 j
  have hvA : ∀ (p : Pair) (j : ℕ), ∀ a ∈ p.1.1, v p j ∉ a.1 :=
    fun p j a ha hm ↦ hv_notU p j (hU_sub p a (Finset.mem_union_left p.1.2 ha) hm)
  have hvB : ∀ (p : Pair) (j : ℕ), ∀ b ∈ p.1.2, v p j ∉ b.1 :=
    fun p j b hb hm ↦ hv_notU p j (hU_sub p b (Finset.mem_union_right p.1.1 hb) hm)
  let S : Pair → ℕ → Finset {e : Finset V // e.card = t} :=
    fun p j ↦ insertEdges (by omega) (v p j) p.1.1 (hvA p j)
  let T : Pair → ℕ → Finset {e : Finset V // e.card = t} :=
    fun p j ↦ insertEdges (by omega) (v p j) p.1.2 (hvB p j)
  refine measure_iInter_eq_one_of_subset_measurable
    (t := fun p ↦ ⋃ j : ℕ, edgePatternEvent (S p j) (T p j)) ?_ ?_ ?_
  · intro p ω hω
    rcases Set.mem_iUnion.mp hω with ⟨j, hj⟩
    exact ⟨v p j, (mem_edgePatternEvent_insertEdges_iff (by omega) (v p j) p.1.1 p.1.2
      (hvA p j) (hvB p j) ω).mp hj⟩
  · intro p
    exact MeasurableSet.iUnion fun j ↦ measurableSet_edgePatternEvent (S p j) (T p j)
  · intro p
    have hunion : (⋃ j : ℕ, edgePatternEvent (S p j) (T p j)) =
        {ω | ∃ j : ℕ, ω ∈ edgePatternEvent (S p j) (T p j)} := by
      ext ω
      simp
    rw [hunion]
    refine bernoulliProductMeasure_exists_edgePatternEvent_eq_one q (S p) (T p) ?_ ?_ ?_
    · intro i j hij
      exact disjoint_insertEdges_union_of_ne (by omega) (hU_sub p)
        (hv_notU p i) (hv_notU p j) (fun h ↦ hij (hv_inj p h))
        (hvA p i) (hvB p i) (hvA p j) (hvB p j)
    · intro j
      exact disjoint_insertEdges_of_disjoint (by omega) (v p j) p.2 (hvA p j) (hvB p j)
    · refine not_summable_of_forall_ge_pos
        (mul_pos (pow_pos hε p.1.1.card) (pow_pos hε p.1.2.card)) fun j ↦ ?_
      refine mul_le_mul ?_ ?_ (pow_nonneg hε.le _)
        (Finset.prod_nonneg fun e _ ↦ unitInterval.nonneg (q e))
      · calc
          ε ^ p.1.1.card = ε ^ (S p j).card := by
            rw [insertEdges_card]
          _ = ∏ _e ∈ S p j, ε := (Finset.prod_const ε).symm
          _ ≤ ∏ e ∈ S p j, (q e : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ hε.le) fun e _ ↦ (hq e).1
      · calc
          ε ^ p.1.2.card = ε ^ (T p j).card := by
            rw [insertEdges_card]
          _ = ∏ _e ∈ T p j, ε := (Finset.prod_const ε).symm
          _ ≤ ∏ e ∈ T p j, (1 - (q e : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ hε.le) fun e _ ↦ by linarith [(hq e).2]

/-- Declaring each `t`-element subset (`2 ≤ t`) of a countably infinite vertex set `V` to be a
hyperedge independently with probability `1 / 2` generates `Hypergraph.radoHypergraph t` with
probability `1`. -/
theorem bernoulliProductMeasure_radoHypergraph_half_eq_one {V : Type*}
    [Countable V] [Infinite V] {t : ℕ} (ht : 2 ≤ t) :
    bernoulliProductMeasure
      (fun _ : {e : Finset V // e.card = t} ↦ (⟨1 / 2, by norm_num⟩ : I))
      {ω | Nonempty ((randomUniformHypergraph t ω).Iso (Hypergraph.radoHypergraph t))} = 1 :=
  bernoulliProductMeasure_radoHypergraph_eq_one_of_Icc ht _ (ε := 1 / 2) (by norm_num)
    fun _ ↦ by norm_num

end UniformGeneration

/-! ### Characterization theorem for the Random `t`-Hypergraph (`\label{RHP1}`) -/

section MainHypergraphTheorem

/-- Split an infinite subset `D ⊆ ℕ` minus a finite set `U` into an injective sequence of candidate
vertices (`splitLeft`) and a disjoint infinite reservoir (`splitRight`). -/
private noncomputable def splitLeft (D : {S : Set ℕ // S.Infinite}) (U : Finset ℕ) (j : ℕ) : ℕ :=
  Nat.nth (· ∈ D.1 \ (U : Set ℕ)) (2 * j)

private noncomputable def splitRight (D : {S : Set ℕ // S.Infinite}) (U : Finset ℕ) :
    {S : Set ℕ // S.Infinite} :=
  ⟨Set.range (fun j ↦ Nat.nth (· ∈ D.1 \ (U : Set ℕ)) (2 * j + 1)), by
    have hinf : (D.1 \ (U : Set ℕ)).Infinite := D.2.sdiff U.finite_toSet
    refine Set.infinite_range_of_injective fun j₁ j₂ h ↦ ?_
    have h1 := Nat.nth_injective hinf h
    omega⟩

private lemma splitLeft_mem (D : {S : Set ℕ // S.Infinite}) (U : Finset ℕ) (j : ℕ) :
    splitLeft D U j ∈ D.1 \ (U : Set ℕ) :=
  Nat.nth_mem_of_infinite (D.2.sdiff U.finite_toSet) (2 * j)

private lemma splitLeft_injective (D : {S : Set ℕ // S.Infinite}) (U : Finset ℕ) :
    Function.Injective (splitLeft D U) := by
  intro j₁ j₂ h
  have h1 := Nat.nth_injective (D.2.sdiff U.finite_toSet) h
  omega

private lemma splitRight_subset (D : {S : Set ℕ // S.Infinite}) (U : Finset ℕ) :
    (splitRight D U).1 ⊆ D.1 \ (U : Set ℕ) := by
  rintro _ ⟨j, rfl⟩
  exact Nat.nth_mem_of_infinite (D.2.sdiff U.finite_toSet) (2 * j + 1)

private lemma splitLeft_notMem_splitRight (D : {S : Set ℕ // S.Infinite}) (U : Finset ℕ) (j : ℕ) :
    splitLeft D U j ∉ (splitRight D U).1 := by
  rintro ⟨j', hj'⟩
  have h1 := Nat.nth_injective (D.2.sdiff U.finite_toSet) hj'
  omega

/-- If `2 ≤ t`, `p : ℕ → ℝ` takes values in `[0, 1]`, and both `∑ n, (p n) ^ k` and
`∑ n, (1 - p n) ^ k` diverge for every `k : ℕ`, then there exists a bijection
`f : {e : Finset ℕ // e.card = t} ≃ ℕ` such that the resulting random `t`-uniform hypergraph is
isomorphic to `Hypergraph.radoHypergraph t` with probability `1`. -/
theorem exists_equiv_bernoulliProductMeasure_radoHypergraph_eq_one {t : ℕ} (ht : 2 ≤ t)
    {p : ℕ → ℝ} (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1)
    (hp_sum : ∀ k : ℕ, ¬ Summable (fun n ↦ (p n) ^ k))
    (h1p_sum : ∀ k : ℕ, ¬ Summable (fun n ↦ (1 - p n) ^ k)) :
    ∃ f : {e : Finset ℕ // e.card = t} ≃ ℕ,
      bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
        {ω | Nonempty ((randomUniformHypergraph t ω).Iso (Hypergraph.radoHypergraph t))} = 1 := by
  classical
  -- Step 1: Obtain the coinfinite injection `g : RadoIndexSet → ℕ` with divergent product series.
  obtain ⟨g, hg_inj, hg_coinf, hg_div⟩ :=
    exists_inj_radoIndexSet_not_summable hp hp_sum h1p_sum
  -- Step 2: Surjectively enumerate all equal-cardinality disjoint pairs `(A_n, B_n)`.
  let SubT := {s : Finset ℕ // s.card = t - 1}
  let EqPair := {ab : Finset SubT × Finset SubT // Disjoint ab.1 ab.2 ∧ ab.1.card = ab.2.card}
  have : Nonempty EqPair := ⟨⟨(∅, ∅), Finset.disjoint_empty_left ∅, rfl⟩⟩
  obtain ⟨pairEnum, hpairSurj⟩ := exists_surjective_nat EqPair
  let A : ℕ → Finset SubT := fun n ↦ (pairEnum n).1.1
  let B : ℕ → Finset SubT := fun n ↦ (pairEnum n).1.2
  let k : ℕ → ℕ := fun n ↦ (A n).card
  have hAB_disj : ∀ n, Disjoint (A n) (B n) := fun n ↦ (pairEnum n).2.1
  have hB_card : ∀ n, (B n).card = k n := fun n ↦ (pairEnum n).2.2.symm
  let eA : ∀ n, Fin (k n) ≃ A n := fun n ↦
    (Fintype.equivFinOfCardEq (Fintype.card_coe (A n))).symm
  let eB : ∀ n, Fin (k n) ≃ B n := fun n ↦
    (Fintype.equivFinOfCardEq ((Fintype.card_coe (B n)).trans (hB_card n))).symm
  -- Step 3: Inductively reserve disjoint infinite candidate sets `C_n` inside the even integers.
  let U : ℕ → Finset ℕ := fun n ↦ (A n ∪ B n).biUnion Subtype.val
  have hU_sub : ∀ n, ∀ s ∈ A n ∪ B n, s.1 ⊆ U n := fun n s hs x hx ↦
    Finset.mem_biUnion.mpr ⟨s, hs, hx⟩
  let D0 : {S : Set ℕ // S.Infinite} :=
    ⟨Set.range (fun r : ℕ ↦ 2 * r), Set.infinite_range_of_injective fun r₁ r₂ h ↦ by omega⟩
  let D : ℕ → {S : Set ℕ // S.Infinite} := Nat.rec D0 fun n cur ↦ splitRight cur (U n)
  let c : ℕ → ℕ → ℕ := fun n ↦ splitLeft (D n) (U n)
  have hD_step : ∀ n, (D (n + 1)).1 ⊆ (D n).1 \ (U n : Set ℕ) := fun n ↦
    splitRight_subset (D n) (U n)
  have hD_anti : ∀ {m n}, m ≤ n → (D n).1 ⊆ (D m).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact ((hD_step _).trans Set.sdiff_subset).trans ih
  have hc_memD : ∀ n j, c n j ∈ (D n).1 := fun n j ↦ (splitLeft_mem (D n) (U n) j).1
  have hc_notU : ∀ n j, c n j ∉ U n := fun n j ↦ (splitLeft_mem (D n) (U n) j).2
  have hc_inj : ∀ n, Function.Injective (c n) := fun n ↦ splitLeft_injective (D n) (U n)
  have hc_notNext : ∀ n j, c n j ∉ (D (n + 1)).1 := fun n j ↦
    splitLeft_notMem_splitRight (D n) (U n) j
  have hc_even : ∀ n j, ∃ r : ℕ, 2 * r = c n j := fun n j ↦
    hD_anti (Nat.zero_le n) (hc_memD n j)
  -- Step 4: Build the partial matching `(φ, ψ)` on `Idx = {(n, j, i) | i < 2 * k n}`.
  let Idx := {x : ℕ × ℕ × ℕ // x.2.2 < 2 * k x.1}
  let sOf : Idx → SubT := fun x ↦
    if hi : x.1.2.2 < k x.1.1 then
      (eA x.1.1 ⟨x.1.2.2, hi⟩).1
    else
      (eB x.1.1 ⟨x.1.2.2 - k x.1.1, by have := x.2; omega⟩).1
  have hsOf_mem : ∀ x : Idx, sOf x ∈ A x.1.1 ∪ B x.1.1 := fun x ↦ by
    dsimp only [sOf]
    split_ifs with hi
    · exact Finset.mem_union_left _ (eA x.1.1 ⟨x.1.2.2, hi⟩).2
    · exact Finset.mem_union_right _ (eB x.1.1 ⟨x.1.2.2 - k x.1.1, by have := x.2; omega⟩).2
  have hc_notS : ∀ x : Idx, c x.1.1 x.1.2.1 ∉ (sOf x).1 := fun x hm ↦
    hc_notU x.1.1 x.1.2.1 (hU_sub x.1.1 (sOf x) (hsOf_mem x) hm)
  let φ : Idx → {e : Finset ℕ // e.card = t} := fun x ↦
    ⟨insert (c x.1.1 x.1.2.1) (sOf x).1, by
      rw [Finset.card_insert_of_notMem (hc_notS x), (sOf x).2]
      omega⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨⟨n₁, j₁, i₁⟩, hi₁⟩ ⟨⟨n₂, j₂, i₂⟩, hi₂⟩ hEq
    have hval : insert (c n₁ j₁) (sOf ⟨(n₁, j₁, i₁), hi₁⟩).1 =
        insert (c n₂ j₂) (sOf ⟨(n₂, j₂, i₂), hi₂⟩).1 := congrArg Subtype.val hEq
    have hn_not_lt : ∀ {a b : ℕ} {ja jb : ℕ} {sa sb : SubT},
        a < b → sa ∈ A a ∪ B a → insert (c a ja) sa.1 ≠ insert (c b jb) sb.1 := by
      intro a b ja jb sa sb hab hsa heq
      have hmemD : c b jb ∈ (D (a + 1)).1 := hD_anti (Nat.succ_le_of_lt hab) (hc_memD b jb)
      have hmem : c b jb ∈ insert (c a ja) sa.1 := heq ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hmem with hcb | hcsa
      · exact hc_notNext a ja (hcb ▸ hmemD)
      · exact (hD_step a hmemD).2 (hU_sub a sa hsa hcsa)
    have hn : n₁ = n₂ := by
      rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
      · exact (hn_not_lt hlt (hsOf_mem ⟨(n₁, j₁, i₁), hi₁⟩) hval).elim
      · rfl
      · exact (hn_not_lt hgt (hsOf_mem ⟨(n₂, j₂, i₂), hi₂⟩) hval.symm).elim
    subst hn
    have hj_mem : c n₁ j₁ ∈ insert (c n₁ j₂) (sOf ⟨(n₁, j₂, i₂), hi₂⟩).1 :=
      hval ▸ Finset.mem_insert_self _ _
    have hcj : c n₁ j₁ = c n₁ j₂ := by
      rcases Finset.mem_insert.mp hj_mem with h | h
      · exact h
      · exact (hc_notU n₁ j₁ (hU_sub n₁ _ (hsOf_mem ⟨(n₁, j₂, i₂), hi₂⟩) h)).elim
    have hj : j₁ = j₂ := hc_inj n₁ hcj
    subst hj
    have hs_eq : sOf ⟨(n₁, j₁, i₁), hi₁⟩ = sOf ⟨(n₁, j₁, i₂), hi₂⟩ := by
      apply Subtype.ext
      have h1 := congrArg (fun s : Finset ℕ ↦ s.erase (c n₁ j₁)) hval
      simpa [Finset.erase_insert (hc_notS ⟨(n₁, j₁, i₁), hi₁⟩),
        Finset.erase_insert (hc_notS ⟨(n₁, j₁, i₂), hi₂⟩)] using h1
    have hi : i₁ = i₂ := by
      have hi₁' : i₁ < 2 * k n₁ := hi₁
      have hi₂' : i₂ < 2 * k n₁ := hi₂
      by_cases h1 : i₁ < k n₁ <;> by_cases h2 : i₂ < k n₁
      · simp only [sOf, h1, h2, ↓reduceDIte] at hs_eq
        have hfin : (⟨i₁, h1⟩ : Fin (k n₁)) = ⟨i₂, h2⟩ := (eA n₁).injective (Subtype.ext hs_eq)
        exact congrArg Fin.val hfin
      · simp only [sOf, h1, h2, ↓reduceDIte] at hs_eq
        have ha : (eA n₁ ⟨i₁, h1⟩).1 ∈ A n₁ := (eA n₁ ⟨i₁, h1⟩).2
        have hb : (eA n₁ ⟨i₁, h1⟩).1 ∈ B n₁ := hs_eq ▸ (eB n₁ ⟨i₂ - k n₁, by omega⟩).2
        exact (Finset.disjoint_left.mp (hAB_disj n₁) ha hb).elim
      · simp only [sOf, h1, h2, ↓reduceDIte] at hs_eq
        have ha : (eA n₁ ⟨i₂, h2⟩).1 ∈ A n₁ := (eA n₁ ⟨i₂, h2⟩).2
        have hb : (eA n₁ ⟨i₂, h2⟩).1 ∈ B n₁ := hs_eq.symm ▸ (eB n₁ ⟨i₁ - k n₁, by omega⟩).2
        exact (Finset.disjoint_left.mp (hAB_disj n₁) ha hb).elim
      · simp only [sOf, h1, h2, ↓reduceDIte] at hs_eq
        have hfin : (⟨i₁ - k n₁, by omega⟩ : Fin (k n₁)) = ⟨i₂ - k n₁, by omega⟩ :=
          (eB n₁).injective (Subtype.ext hs_eq)
        have hsub : i₁ - k n₁ = i₂ - k n₁ := congrArg Fin.val hfin
        omega
    subst hi
    rfl
  have hφ_coinf : (Set.range φ)ᶜ.Infinite := by
    let oddEdge : ℕ → {e : Finset ℕ // e.card = t} := fun r ↦
      ⟨(Finset.range t).image (fun m ↦ 2 * (r + m) + 1), by
        rw [Finset.card_image_of_injective _ (fun m₁ m₂ h ↦ by omega), Finset.card_range]⟩
    have hodd_inj : Function.Injective oddEdge := by
      intro r₁ r₂ h
      have hval : (oddEdge r₁).1 = (oddEdge r₂).1 := congrArg Subtype.val h
      have hle : ∀ {a b : ℕ}, (oddEdge a).1 = (oddEdge b).1 → b ≤ a := by
        intro a b hab
        have hmem : 2 * (a + 0) + 1 ∈ (oddEdge b).1 :=
          hab ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
        rcases Finset.mem_image.mp hmem with ⟨m, -, hm⟩
        omega
      exact le_antisymm (hle hval.symm) (hle hval)
    refine (Set.infinite_range_of_injective hodd_inj).mono ?_
    rintro _ ⟨r, rfl⟩ ⟨x, hx⟩
    have hcmem : c x.1.1 x.1.2.1 ∈ (oddEdge r).1 := by
      rw [← congrArg Subtype.val hx]
      exact Finset.mem_insert_self _ _
    rcases Finset.mem_image.mp hcmem with ⟨m, -, hm⟩
    obtain ⟨q, hq⟩ := hc_even x.1.1 x.1.2.1
    omega
  let ψ : Idx → ℕ := fun x ↦
    g ⟨(k x.1.1, x.1.1, x.1.2.1, x.1.2.2), by rw [mem_radoIndexSet_iff]; exact x.2⟩
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨⟨n₁, j₁, i₁⟩, hi₁⟩ ⟨⟨n₂, j₂, i₂⟩, hi₂⟩ hEq
    have hg := hg_inj hEq
    have hprod := congrArg Subtype.val hg
    simp only [Prod.mk.injEq] at hprod
    rcases hprod with ⟨-, rfl, rfl, rfl⟩
    rfl
  have hψ_coinf : (Set.range ψ)ᶜ.Infinite := by
    refine hg_coinf.mono ?_
    rintro n hn ⟨x, hx⟩
    exact hn ⟨⟨(k x.1.1, x.1.1, x.1.2.1, x.1.2.2), by rw [mem_radoIndexSet_iff]; exact x.2⟩, hx⟩
  -- Step 5: Extend `(φ, ψ)` to a global bijection `f : {e : Finset ℕ // e.card = t} ≃ ℕ`.
  obtain ⟨f, hf_eq⟩ := exists_equiv_of_inj_coinfinite φ ψ hφ_inj hψ_inj hφ_coinf hψ_coinf
  refine ⟨f, ?_⟩
  -- Step 6: Verify property `(★_t)` almost surely via equal-cardinality reduction and 2nd BC.
  have hEvent :
      {ω : {e : Finset ℕ // e.card = t} → Bool |
        Nonempty ((randomUniformHypergraph t ω).Iso (Hypergraph.radoHypergraph t))} =
      ⋂ n : ℕ,
        {ω | ∃ v : ℕ,
          (∀ a ∈ A n, insert v (a.1 : Set ℕ) ∈ E(randomUniformHypergraph t ω)) ∧
          (∀ b ∈ B n, insert v (b.1 : Set ℕ) ∉ E(randomUniformHypergraph t ω))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [Hypergraph.nonempty_iso_radoHypergraph_iff ht
      (randomUniformHypergraph_vertexSet t ω) (isUniform_randomUniformHypergraph t ω),
      Hypergraph.hasUniformExtensionProperty_iff_card_eq ht (randomUniformHypergraph_vertexSet t ω)]
    constructor
    · intro h n
      exact h (A n) (B n) (hAB_disj n) (hB_card n).symm
    · intro h A' B' hAB' hcard
      obtain ⟨n, hn⟩ := hpairSurj ⟨(A', B'), hAB', hcard⟩
      have hAeq : A n = A' := congrArg (fun p : EqPair ↦ p.1.1) hn
      have hBeq : B n = B' := congrArg (fun p : EqPair ↦ p.1.2) hn
      have hn' := h n
      rwa [hAeq, hBeq] at hn'
  rw [hEvent]
  have hvA : ∀ n j, ∀ a ∈ A n, c n j ∉ a.1 :=
    fun n j a ha hm ↦ hc_notU n j (hU_sub n a (Finset.mem_union_left (B n) ha) hm)
  have hvB : ∀ n j, ∀ b ∈ B n, c n j ∉ b.1 :=
    fun n j b hb hm ↦ hc_notU n j (hU_sub n b (Finset.mem_union_right (A n) hb) hm)
  let S : ℕ → ℕ → Finset {e : Finset ℕ // e.card = t} :=
    fun n j ↦ insertEdges (by omega) (c n j) (A n) (hvA n j)
  let T : ℕ → ℕ → Finset {e : Finset ℕ // e.card = t} :=
    fun n j ↦ insertEdges (by omega) (c n j) (B n) (hvB n j)
  refine measure_iInter_eq_one_of_subset_measurable
    (t := fun n ↦ ⋃ j : ℕ, edgePatternEvent (S n j) (T n j)) ?_ ?_ ?_
  · intro n ω hω
    rcases Set.mem_iUnion.mp hω with ⟨j, hj⟩
    exact ⟨c n j, (mem_edgePatternEvent_insertEdges_iff (by omega) (c n j) (A n) (B n)
      (hvA n j) (hvB n j) ω).mp hj⟩
  · intro n
    exact MeasurableSet.iUnion fun j ↦ measurableSet_edgePatternEvent (S n j) (T n j)
  · intro n
    have hunion : (⋃ j : ℕ, edgePatternEvent (S n j) (T n j)) =
        {ω | ∃ j : ℕ, ω ∈ edgePatternEvent (S n j) (T n j)} := by
      ext ω
      simp
    rw [hunion]
    refine bernoulliProductMeasure_exists_edgePatternEvent_eq_one
      (fun e ↦ ⟨p (f e), hp (f e)⟩) (S n) (T n) ?_ ?_ ?_
    · intro j₁ j₂ hj
      exact disjoint_insertEdges_union_of_ne (by omega) (hU_sub n)
        (hc_notU n j₁) (hc_notU n j₂) (fun h ↦ hj (hc_inj n h))
        (hvA n j₁) (hvB n j₁) (hvA n j₂) (hvB n j₂)
    · intro j
      exact disjoint_insertEdges_of_disjoint (by omega) (c n j) (hAB_disj n) (hvA n j) (hvB n j)
    · have hprod_eq : ∀ j : ℕ,
          (∏ e ∈ S n j, p (f e)) * (∏ e ∈ T n j, (1 - p (f e))) = radoTerm p g (k n) n j := by
        intro j
        rw [radoTerm_def]
        congr 1
        · symm
          refine Finset.prod_bij
            (fun (i : Fin (k n)) _ ↦ φ ⟨(n, j, i.1), by dsimp only; omega⟩)
            (fun i _ ↦ ?_) (fun i₁ _ i₂ _ hEq ↦ ?_) (fun e he ↦ ?_) (fun i _ ↦ ?_)
          · refine Finset.mem_image.mpr ⟨eA n i, Finset.mem_attach _ _, ?_⟩
            apply Subtype.ext
            simp [φ, sOf, i.2]
          · have hx := hφ_inj hEq
            have hval := congrArg (fun x : Idx ↦ x.1.2.2) hx
            exact Fin.ext hval
          · rcases Finset.mem_image.mp he with ⟨a, -, rfl⟩
            let i : Fin (k n) := (eA n).symm a
            refine ⟨i, Finset.mem_univ i, ?_⟩
            apply Subtype.ext
            have hi_eq : (eA n i).1 = a.1 := by simp [i]
            simp [φ, sOf, i.2, hi_eq]
          · rw [hf_eq ⟨(n, j, i.1), by dsimp only; omega⟩]
        · symm
          refine Finset.prod_bij
            (fun (i : Fin (k n)) _ ↦ φ ⟨(n, j, k n + i.1), by dsimp only; omega⟩)
            (fun i _ ↦ ?_) (fun i₁ _ i₂ _ hEq ↦ ?_) (fun e he ↦ ?_) (fun i _ ↦ ?_)
          · have hnotlt : ¬ (k n + i.1 < k n) := by omega
            have hsub : k n + i.1 - k n = i.1 := by omega
            refine Finset.mem_image.mpr ⟨eB n i, Finset.mem_attach _ _, ?_⟩
            apply Subtype.ext
            simp [φ, sOf, hnotlt, hsub]
          · have hx := hφ_inj hEq
            have hval := congrArg (fun x : Idx ↦ x.1.2.2) hx
            exact Fin.ext (by dsimp only at hval; omega)
          · rcases Finset.mem_image.mp he with ⟨b, -, rfl⟩
            let i : Fin (k n) := (eB n).symm b
            have hnotlt : ¬ (k n + i.1 < k n) := by omega
            have hsub : k n + i.1 - k n = i.1 := by omega
            refine ⟨i, Finset.mem_univ i, ?_⟩
            apply Subtype.ext
            have hi_eq : (eB n i).1 = b.1 := by simp [i]
            simp [φ, sOf, hnotlt, hsub, hi_eq]
          · rw [hf_eq ⟨(n, j, k n + i.1), by dsimp only; omega⟩]
      simpa [hprod_eq] using hg_div (k n) n

private lemma summable_prod_of_pairwise_disjoint_summable_pow {E : Type*}
    {a : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (ha0 : ∀ n, 0 ≤ a n)
    (hsum : Summable fun n ↦ (a n) ^ k) (f : E ≃ ℕ)
    (F : ℕ → Finset E) (hF_card : ∀ m, (F m).card = k)
    (hF_disj : Pairwise fun m₁ m₂ ↦ Disjoint (F m₁) (F m₂)) :
    Summable fun m ↦ ∏ e ∈ F m, a (f e) := by
  classical
  have hsum_inner : Summable fun m ↦ ∑ e ∈ F m, (a (f e)) ^ k := by
    refine summable_of_sum_range_le
      (fun m ↦ Finset.sum_nonneg fun e _ ↦ pow_nonneg (ha0 _) k) (c := ∑' n, (a n) ^ k) ?_
    intro M
    have hdisjM : ((Finset.range M : Finset ℕ) : Set ℕ).PairwiseDisjoint F :=
      fun m₁ _ m₂ _ hne ↦ hF_disj hne
    calc
      ∑ m ∈ Finset.range M, ∑ e ∈ F m, (a (f e)) ^ k
          = ∑ e ∈ (Finset.range M).biUnion F, (a (f e)) ^ k :=
            (Finset.sum_biUnion hdisjM).symm
      _ = ∑ n ∈ ((Finset.range M).biUnion F).image f, (a n) ^ k :=
            (Finset.sum_image (f := fun n ↦ (a n) ^ k)
              fun e₁ _ e₂ _ h ↦ f.injective h).symm
      _ ≤ ∑' n, (a n) ^ k :=
            hsum.sum_le_tsum _ fun n _ ↦ pow_nonneg (ha0 n) k
  refine hsum_inner.of_nonneg_of_le
    (fun m ↦ Finset.prod_nonneg fun e _ ↦ ha0 _) fun m ↦ ?_
  have hne : (F m).Nonempty := Finset.card_pos.mp (by rw [hF_card m]; omega)
  simpa [hF_card m] using prod_le_sum_pow hne (fun e _ ↦ ha0 (f e))

/-- If `2 ≤ t`, `p : ℕ → ℝ` takes values in `[0, 1]`, and there exists `k : ℕ` for which either
`∑ n, (p n) ^ k` or `∑ n, (1 - p n) ^ k` converges, then for every bijection
`f : {e : Finset ℕ // e.card = t} ≃ ℕ` the resulting random `t`-uniform hypergraph is isomorphic to
`Hypergraph.radoHypergraph t` with probability `0`. -/
theorem bernoulliProductMeasure_radoHypergraph_eq_zero_of_not_forall {t : ℕ} (ht : 2 ≤ t)
    {p : ℕ → ℝ} (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1)
    (hnot : ¬ ∀ k : ℕ,
      ¬ Summable (fun n ↦ (p n) ^ k) ∧ ¬ Summable (fun n ↦ (1 - p n) ^ k))
    (f : {e : Finset ℕ // e.card = t} ≃ ℕ) :
    bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
      {ω | Nonempty ((randomUniformHypergraph t ω).Iso (Hypergraph.radoHypergraph t))} = 0 := by
  classical
  push Not at hnot
  obtain ⟨k, hk_or⟩ := hnot
  have hk_or : Summable (fun n ↦ (p n) ^ k) ∨ Summable (fun n ↦ (1 - p n) ^ k) := by
    by_cases h1 : Summable (fun n ↦ (p n) ^ k)
    · exact Or.inl h1
    · exact Or.inr (hk_or h1)
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have h1 : ¬ Summable (fun _ : ℕ ↦ (1 : ℝ)) :=
      not_summable_of_forall_ge_pos zero_lt_one fun _ ↦ le_rfl
    rcases hk_or with h | h <;> exact h1 (by simpa using h)
  -- Build a family `A` of `k` distinct `(t - 1)`-element subsets of `ℕ`.
  let mkSub : ℕ → {s : Finset ℕ // s.card = t - 1} := fun j ↦
    ⟨insert (j + (t - 2)) (Finset.range (t - 2)), by
      have hnotMem : j + (t - 2) ∉ Finset.range (t - 2) := by
        rw [Finset.mem_range]
        omega
      rw [Finset.card_insert_of_notMem hnotMem, Finset.card_range]
      omega⟩
  have hmkSub_inj : Function.Injective mkSub := by
    intro j₁ j₂ h
    have hval : insert (j₁ + (t - 2)) (Finset.range (t - 2)) =
        insert (j₂ + (t - 2)) (Finset.range (t - 2)) := congrArg Subtype.val h
    have hmem : j₁ + (t - 2) ∈ insert (j₂ + (t - 2)) (Finset.range (t - 2)) :=
      hval ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem with hEq | hrange
    · omega
    · rw [Finset.mem_range] at hrange
      omega
  let A : Finset {s : Finset ℕ // s.card = t - 1} := (Finset.range k).image mkSub
  have hA_card : A.card = k := by
    rw [Finset.card_image_of_injective _ hmkSub_inj, Finset.card_range]
  let U : Finset ℕ := A.biUnion Subtype.val
  have hU_sub : ∀ a ∈ A, a.1 ⊆ U := fun a ha x hx ↦ Finset.mem_biUnion.mpr ⟨a, ha, hx⟩
  have hU_inf : (U : Set ℕ)ᶜ.Infinite := U.finite_toSet.infinite_compl
  let v : ℕ → ℕ := Nat.nth (· ∈ (U : Set ℕ)ᶜ)
  have hv_inj : Function.Injective v := Nat.nth_injective hU_inf
  have hv_notU : ∀ m, v m ∉ U := fun m ↦ Nat.nth_mem_of_infinite hU_inf m
  have hv_range : Set.range v = (U : Set ℕ)ᶜ := Nat.range_nth_of_infinite hU_inf
  have hvA : ∀ m, ∀ a ∈ A, v m ∉ a.1 := fun m a ha hm ↦ hv_notU m (hU_sub a ha hm)
  let F : ℕ → Finset {e : Finset ℕ // e.card = t} :=
    fun m ↦ insertEdges (by omega) (v m) A (hvA m)
  have hF_card : ∀ m, (F m).card = k := fun m ↦ by
    rw [insertEdges_card, hA_card]
  have hF_disj : Pairwise fun m₁ m₂ ↦ Disjoint (F m₁) (F m₂) := by
    intro m₁ m₂ hm
    have h := disjoint_insertEdges_union_of_ne (by omega) (A := A) (B := ∅) (U := U)
      (fun s hs ↦ hU_sub s (by simpa using hs))
      (hv_notU m₁) (hv_notU m₂) (fun hEq ↦ hm (hv_inj hEq))
      (hvA m₁) (fun _ hb ↦ (Finset.notMem_empty _ hb).elim)
      (hvA m₂) (fun _ hb ↦ (Finset.notMem_empty _ hb).elim)
    simpa [F, insertEdges] using h
  -- Handle the two symmetric cases `∑ p^k < ∞` and `∑ (1 - p)^k < ∞`.
  rcases hk_or with hsum | hsum
  · have hprod_sum : Summable fun m ↦
        (∏ e ∈ F m, p (f e)) *
          (∏ e ∈ (∅ : Finset {e : Finset ℕ // e.card = t}), (1 - p (f e))) := by
      simpa using summable_prod_of_pairwise_disjoint_summable_pow hk_pos
        (fun n ↦ (hp n).1) hsum f F hF_card hF_disj
    have hzero := bernoulliProductMeasure_infinite_edgePatternEvent_eq_zero
      (fun e ↦ ⟨p (f e), hp (f e)⟩) F (fun _ ↦ ∅)
      (fun m ↦ Finset.disjoint_empty_right (F m)) hprod_sum
    refine measure_mono_null (fun ω hω ↦ ?_) hzero
    have hExt : Hypergraph.HasUniformExtensionProperty (randomUniformHypergraph t ω) t :=
      (Hypergraph.nonempty_iso_radoHypergraph_iff ht
        (randomUniformHypergraph_vertexSet t ω) (isUniform_randomUniformHypergraph t ω)).mp hω
    have hW_inf := (hExt.infinite_setOf_wellConnected ht
      (isUniform_randomUniformHypergraph t ω) (Finset.disjoint_empty_right A)).sdiff U.finite_toSet
    have hW_sub :
        ({w : ℕ | (∀ a ∈ A, insert w (a.1 : Set ℕ) ∈ E(randomUniformHypergraph t ω)) ∧
            ∀ b ∈ (∅ : Finset {s : Finset ℕ // s.card = t - 1}),
              insert w (b.1 : Set ℕ) ∉ E(randomUniformHypergraph t ω)} \ (U : Set ℕ)) ⊆
        v '' {m : ℕ | ω ∈ edgePatternEvent (F m) ∅} := by
      rintro w ⟨⟨hwA, -⟩, hwU⟩
      have hw_range : w ∈ Set.range v := by rwa [hv_range]
      obtain ⟨m, rfl⟩ := hw_range
      refine ⟨m, ?_, rfl⟩
      have hmem := (mem_edgePatternEvent_insertEdges_iff (by omega) (v m) A ∅
        (hvA m) (fun _ hb ↦ (Finset.notMem_empty _ hb).elim) ω).mpr
        ⟨hwA, fun _ hb ↦ (Finset.notMem_empty _ hb).elim⟩
      simpa [F, insertEdges] using hmem
    by_contra hfin
    have hfin' : {m : ℕ | ω ∈ edgePatternEvent (F m) ∅}.Finite :=
      Set.not_infinite.mp hfin
    exact hW_inf ((hfin'.image v).subset hW_sub)
  · have hprod_sum : Summable fun m ↦
        (∏ e ∈ (∅ : Finset {e : Finset ℕ // e.card = t}), p (f e)) *
          (∏ e ∈ F m, (1 - p (f e))) := by
      simpa using summable_prod_of_pairwise_disjoint_summable_pow hk_pos
        (fun n ↦ sub_nonneg.mpr (hp n).2) hsum f F hF_card hF_disj
    have hzero := bernoulliProductMeasure_infinite_edgePatternEvent_eq_zero
      (fun e ↦ ⟨p (f e), hp (f e)⟩) (fun _ ↦ ∅) F
      (fun m ↦ Finset.disjoint_empty_left (F m)) hprod_sum
    refine measure_mono_null (fun ω hω ↦ ?_) hzero
    have hExt : Hypergraph.HasUniformExtensionProperty (randomUniformHypergraph t ω) t :=
      (Hypergraph.nonempty_iso_radoHypergraph_iff ht
        (randomUniformHypergraph_vertexSet t ω) (isUniform_randomUniformHypergraph t ω)).mp hω
    have hW_inf := (hExt.infinite_setOf_wellConnected ht
      (isUniform_randomUniformHypergraph t ω) (Finset.disjoint_empty_left A)).sdiff U.finite_toSet
    have hW_sub :
        ({w : ℕ | (∀ a ∈ (∅ : Finset {s : Finset ℕ // s.card = t - 1}),
              insert w (a.1 : Set ℕ) ∈ E(randomUniformHypergraph t ω)) ∧
            ∀ b ∈ A, insert w (b.1 : Set ℕ) ∉ E(randomUniformHypergraph t ω)} \ (U : Set ℕ)) ⊆
        v '' {m : ℕ | ω ∈ edgePatternEvent ∅ (F m)} := by
      rintro w ⟨⟨-, hwB⟩, hwU⟩
      have hw_range : w ∈ Set.range v := by rwa [hv_range]
      obtain ⟨m, rfl⟩ := hw_range
      refine ⟨m, ?_, rfl⟩
      have hmem := (mem_edgePatternEvent_insertEdges_iff (by omega) (v m) ∅ A
        (fun _ ha ↦ (Finset.notMem_empty _ ha).elim) (hvA m) ω).mpr
        ⟨fun _ ha ↦ (Finset.notMem_empty _ ha).elim, hwB⟩
      simpa [F, insertEdges] using hmem
    by_contra hfin
    have hfin' : {m : ℕ | ω ∈ edgePatternEvent ∅ (F m)}.Finite :=
      Set.not_infinite.mp hfin
    exact hW_inf ((hfin'.image v).subset hW_sub)

/-- **Characterization of probability sequences generating the Random `t`-Hypergraph (`2 ≤ t`).**
For any `t ≥ 2` and any sequence `p : ℕ → ℝ` with values in `[0, 1]`, the following are equivalent:
1. There exists a bijection `f : {e : Finset ℕ // e.card = t} ≃ ℕ` such that the independent
   non-uniform random `t`-uniform hypergraph with hyperedge probabilities `p (f e)` is isomorphic
   to `Hypergraph.radoHypergraph t` with probability `1`.
2. There exists a bijection `f : {e : Finset ℕ // e.card = t} ≃ ℕ` for which this isomorphism holds
   with positive probability.
3. For every `k : ℕ`, both `∑ n, (p n) ^ k` and `∑ n, (1 - p n) ^ k` diverge. -/
theorem tfae_radoHypergraph_bernoulliProductMeasure {t : ℕ} (ht : 2 ≤ t)
    {p : ℕ → ℝ} (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1) :
    List.TFAE [
      ∃ f : {e : Finset ℕ // e.card = t} ≃ ℕ,
        bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
          {ω | Nonempty ((randomUniformHypergraph t ω).Iso (Hypergraph.radoHypergraph t))} = 1,
      ∃ f : {e : Finset ℕ // e.card = t} ≃ ℕ,
        0 < bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
          {ω | Nonempty ((randomUniformHypergraph t ω).Iso (Hypergraph.radoHypergraph t))},
      ∀ k : ℕ, ¬ Summable (fun n ↦ (p n) ^ k) ∧ ¬ Summable (fun n ↦ (1 - p n) ^ k)
    ] := by
  tfae_have 1 → 2 := by
    rintro ⟨f, hf⟩
    exact ⟨f, by rw [hf]; exact zero_lt_one⟩
  tfae_have 2 → 3 := by
    rintro ⟨f, hf⟩
    by_contra hnot
    have hzero := bernoulliProductMeasure_radoHypergraph_eq_zero_of_not_forall ht hp hnot f
    exact (ne_of_gt hf) hzero
  tfae_have 3 → 1 := by
    intro h
    exact exists_equiv_bernoulliProductMeasure_radoHypergraph_eq_one ht hp
      (fun k ↦ (h k).1) (fun k ↦ (h k).2)
  tfae_finish

/-- Equivalence between almost sure generation of `Hypergraph.radoHypergraph t` (`2 ≤ t`) for some
bijective assignment `f : {e : Finset ℕ // e.card = t} ≃ ℕ` and divergence of all power series
`∑ n, (p n) ^ k` and `∑ n, (1 - p n) ^ k`. -/
theorem exists_bernoulliProductMeasure_radoHypergraph_eq_one_iff {t : ℕ} (ht : 2 ≤ t)
    {p : ℕ → ℝ} (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1) :
    (∃ f : {e : Finset ℕ // e.card = t} ≃ ℕ,
      bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
        {ω | Nonempty ((randomUniformHypergraph t ω).Iso (Hypergraph.radoHypergraph t))} = 1) ↔
      ∀ k : ℕ, ¬ Summable (fun n ↦ (p n) ^ k) ∧ ¬ Summable (fun n ↦ (1 - p n) ^ k) :=
  (tfae_radoHypergraph_bernoulliProductMeasure ht hp).out 1 3

/-- Equivalence between positive-probability generation of `Hypergraph.radoHypergraph t` (`2 ≤ t`)
for some bijective assignment `f : {e : Finset ℕ // e.card = t} ≃ ℕ` and divergence of all power
series `∑ n, (p n) ^ k` and `∑ n, (1 - p n) ^ k`. -/
theorem exists_bernoulliProductMeasure_radoHypergraph_pos_iff {t : ℕ} (ht : 2 ≤ t)
    {p : ℕ → ℝ} (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1) :
    (∃ f : {e : Finset ℕ // e.card = t} ≃ ℕ,
      0 < bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
        {ω | Nonempty ((randomUniformHypergraph t ω).Iso (Hypergraph.radoHypergraph t))}) ↔
      ∀ k : ℕ, ¬ Summable (fun n ↦ (p n) ^ k) ∧ ¬ Summable (fun n ↦ (1 - p n) ^ k) :=
  (tfae_radoHypergraph_bernoulliProductMeasure ht hp).out 2 3

/-- **`0`/`1` dichotomy for random `t`-uniform hypergraphs (`2 ≤ t`).** For any sequence `p` in
`[0, 1]`, either some bijection `f : {e : Finset ℕ // e.card = t} ≃ ℕ` generates
`Hypergraph.radoHypergraph t` with probability `1`, or every bijection generates it with
probability `0`. -/
theorem bernoulliProductMeasure_radoHypergraph_dichotomy {t : ℕ} (ht : 2 ≤ t)
    {p : ℕ → ℝ} (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1) :
    (∃ f : {e : Finset ℕ // e.card = t} ≃ ℕ,
      bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
        {ω | Nonempty ((randomUniformHypergraph t ω).Iso (Hypergraph.radoHypergraph t))} = 1) ∨
    ∀ f : {e : Finset ℕ // e.card = t} ≃ ℕ,
      bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
        {ω | Nonempty ((randomUniformHypergraph t ω).Iso (Hypergraph.radoHypergraph t))} = 0 := by
  by_cases h : ∀ k : ℕ, ¬ Summable (fun n ↦ (p n) ^ k) ∧ ¬ Summable (fun n ↦ (1 - p n) ^ k)
  · exact Or.inl (exists_equiv_bernoulliProductMeasure_radoHypergraph_eq_one ht hp
      (fun k ↦ (h k).1) (fun k ↦ (h k).2))
  · exact Or.inr (bernoulliProductMeasure_radoHypergraph_eq_zero_of_not_forall ht hp h)

end MainHypergraphTheorem

/-! ### Concrete `t = 3` intended-domain witnesses -/

section ConcreteWitnesses

/-- Concrete intended-domain positive witness for `3`-uniform hypergraphs: the vanishing sequence
`p_n = 1 / log (n + 3)` admits a bijective assignment to `{e : Finset ℕ // e.card = 3}` generating
`Hypergraph.radoHypergraph 3` with probability `1`. -/
theorem exists_equiv_radoHypergraph_three_invLogShiftSeq :
    ∃ f : {e : Finset ℕ // e.card = 3} ≃ ℕ,
      bernoulliProductMeasure (fun e ↦ ⟨invLogShiftSeq (f e), invLogShiftSeq_mem_Icc (f e)⟩)
        {ω | Nonempty ((randomUniformHypergraph 3 ω).Iso (Hypergraph.radoHypergraph 3))} = 1 :=
  exists_equiv_bernoulliProductMeasure_radoHypergraph_eq_one (by decide)
    invLogShiftSeq_mem_Icc not_summable_invLogShiftSeq_pow not_summable_one_sub_invLogShiftSeq_pow

/-- Concrete intended-domain negative witness for `3`-uniform hypergraphs: the summable geometric
sequence `p_n = (1 / 2) ^ n` generates `Hypergraph.radoHypergraph 3` with probability `0` under
every bijective assignment `f : {e : Finset ℕ // e.card = 3} ≃ ℕ`. -/
theorem bernoulliProductMeasure_radoHypergraph_three_half_pow_eq_zero
    (f : {e : Finset ℕ // e.card = 3} ≃ ℕ) :
    bernoulliProductMeasure
      (fun e ↦ ⟨(1 / 2 : ℝ) ^ (f e),
        ⟨pow_nonneg (by norm_num) _, pow_le_one₀ (by norm_num) (by norm_num)⟩⟩)
      {ω | Nonempty ((randomUniformHypergraph 3 ω).Iso (Hypergraph.radoHypergraph 3))} = 0 := by
  have hp : ∀ n : ℕ, (1 / 2 : ℝ) ^ n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨pow_nonneg (by norm_num) n, pow_le_one₀ (by norm_num) (by norm_num)⟩
  refine bernoulliProductMeasure_radoHypergraph_eq_zero_of_not_forall (by decide) hp ?_ f
  intro hall
  exact (hall 1).1 (by simpa [pow_one] using summable_geometric_two)

end ConcreteWitnesses

end ProbabilityTheory

end Papers.arxiv_2405_16142
