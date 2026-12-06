module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Peng, "Stable Tables",
   arXiv:2411.09716 (v1), https://arxiv.org/abs/2411.09716 (2024). Original paper copyright (c)
   2024 Kenny Peng, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Stable Tables: Sequential Randomized Greedy Matching Process

This module constructs the discrete stochastic process of sequential randomized greedy matching on
any finite simple graph `G` and proves its structural properties used in Section 7
of Kenny Peng, *"Stable Tables"* (`arXiv:2411.09716v1`).

At each step on a remaining vertex set `S : Finset V`, if the set `availEdges G S` of edges with
both endpoints in `S` is nonempty, one available edge `e` is drawn uniformly at random, added to
the matching, and its two endpoints are removed (`S \ e.toFinset`); otherwise the process stops.

## Main declarations

- `Papers.arxiv_2411_09716.greedyMatchingPMF`: the resulting `PMF (Finset (Sym2 V))` on `S`.
- `Papers.arxiv_2411_09716.isMaximalMatchingOn_of_mem_support`: every edge set in the support of
  `greedyMatchingPMF G S` is a maximal vertex-disjoint matching on `S`.
- `Papers.arxiv_2411_09716.greedyMatchingPMF_union`: independent product factorization across
  disjoint vertex sets with no cross-edges.
- `Papers.arxiv_2411_09716.greedyMatchingPMF_image`: pushforward invariance under injective maps
  preserving induced adjacency on `S`.
- `Papers.arxiv_2411_09716.greedyExpectedUnmatched`,
  `Papers.arxiv_2411_09716.greedyAllMatchedProb`,
  `Papers.arxiv_2411_09716.greedyVertexUnmatchedProb`: expected number of unmatched vertices,
  all-matched probability, and single-vertex unmatched probability, together with their one-step,
  disjoint-union, and graph-embedding lemmas.
-/

public section

namespace Papers.arxiv_2411_09716

open scoped ENNReal

section GreedyProcess

/-- Finite expectation of a real-valued function under a `PMF` on a finite type. -/
@[expose] noncomputable def pmfExpect {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ :=
  ∑ a : α, (p a).toReal * f a

@[simp]
theorem pmfExpect_pure {α : Type*} [Fintype α] (a : α) (f : α → ℝ) :
    pmfExpect (PMF.pure a) f = f a := by
  classical
  rw [pmfExpect, Finset.sum_eq_single a]
  · simp
  · intro x _ hxa
    simp [PMF.pure_apply, hxa]
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem pmfExpect_add {α : Type*} [Fintype α] (p : PMF α) (f g : α → ℝ) :
    pmfExpect p (fun a ↦ f a + g a) = pmfExpect p f + pmfExpect p g := by
  simp only [pmfExpect, mul_add, Finset.sum_add_distrib]

theorem pmfExpect_const {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) :
    pmfExpect p (fun _ ↦ c) = c := by
  unfold pmfExpect
  rw [← Finset.sum_mul]
  have hp : (∑ a : α, p a) = 1 := by
    have h1 := p.tsum_coe
    rwa [tsum_eq_sum (s := Finset.univ) (fun _ h ↦ absurd (Finset.mem_univ _) h)] at h1
  have hsum : (∑ a : α, (p a).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a), hp, ENNReal.toReal_one]
  rw [hsum, one_mul]

theorem pmfExpect_map {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (g : α → β) (f : β → ℝ) :
    pmfExpect (p.map g) f = pmfExpect p (fun a ↦ f (g a)) := by
  classical
  unfold pmfExpect
  have hmap : ∀ b : β, ((p.map g) b).toReal = ∑ a : α, if g a = b then (p a).toReal else 0 := by
    intro b
    rw [PMF.map_apply,
      tsum_eq_sum (s := Finset.univ) (fun _ h ↦ absurd (Finset.mem_univ _) h),
      ENNReal.toReal_sum (fun a _ ↦ by split_ifs <;> simp [p.apply_ne_top])]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hab : g a = b
    · simp [hab]
    · simp [hab, Ne.symm hab]
  simp_rw [hmap, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (g a)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ (g a)) h

theorem pmfExpect_bind {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (q : α → PMF β) (f : β → ℝ) :
    pmfExpect (p.bind q) f = ∑ a : α, (p a).toReal * pmfExpect (q a) f := by
  unfold pmfExpect
  have hbind : ∀ b : β, ((p.bind q) b).toReal = ∑ a : α, (p a).toReal * (q a b).toReal := by
    intro b
    rw [PMF.bind_apply,
      tsum_eq_sum (s := Finset.univ) (fun _ h ↦ absurd (Finset.mem_univ _) h),
      ENNReal.toReal_sum (fun a _ ↦
        ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b))]
    simp [ENNReal.toReal_mul]
  simp_rw [hbind, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

theorem pmfExpect_congr_support {α : Type*} [Fintype α] (p : PMF α) {f g : α → ℝ}
    (hfg : ∀ a ∈ p.support, f a = g a) :
    pmfExpect p f = pmfExpect p g := by
  unfold pmfExpect
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ p.support
  · rw [hfg a ha]
  · have hp0 : p a = 0 := (PMF.apply_eq_zero_iff p a).mpr ha
    simp [hp0]

/-- Uniform probability mass function on a nonempty finite set `s`. -/
@[expose] noncomputable def uniformPMF {α : Type*} [DecidableEq α] (s : Finset α)
    (hs : s.Nonempty) : PMF α :=
  PMF.ofFinset (fun a ↦ if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) s
    (by
      rw [Finset.sum_congr rfl fun a ha ↦
          show (if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) = (s.card : ℝ≥0∞)⁻¹ by simp [ha],
        Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hs.card_pos.ne')
        (ENNReal.natCast_ne_top _))
    (fun _ ha ↦ ite_eq_right ha)

@[simp]
theorem uniformPMF_apply {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty) (a : α) :
    uniformPMF s hs a = if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 :=
  rfl

theorem uniformPMF_apply_of_mem {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.Nonempty)
    {a : α} (ha : a ∈ s) : uniformPMF s hs a = (s.card : ℝ≥0∞)⁻¹ := by
  simp [ha]

theorem uniformPMF_apply_of_notMem {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.Nonempty)
    {a : α} (ha : a ∉ s) : uniformPMF s hs a = 0 := by
  simp [ha]

theorem pmfExpect_uniformPMF {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    pmfExpect (uniformPMF s hs) f = (1 / (s.card : ℝ)) * ∑ a ∈ s, f a := by
  unfold pmfExpect
  simp_rw [uniformPMF_apply]
  have hterm :
      ∑ a : α, (if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0).toReal * f a =
        ∑ a ∈ s, (s.card : ℝ)⁻¹ * f a := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s)]
    have hzero :
        ∑ a ∈ Finset.univ.filter (· ∉ s),
          (if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0).toReal * f a = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hna : a ∉ s := (Finset.mem_filter.mp ha).2
      simp [hna]
    rw [hzero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    simp [ha, ENNReal.toReal_inv]
  rw [hterm, ← Finset.mul_sum, one_div]

private lemma map_uniformPMF {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (hs : s.Nonempty) (g : α → β) (hg : Set.InjOn g ↑s) :
    (uniformPMF s hs).map g = uniformPMF (s.image g) (hs.image g) := by
  ext b
  rw [PMF.map_apply, uniformPMF_apply]
  have hcard : (s.image g).card = s.card := Finset.card_image_of_injOn hg
  by_cases hb : b ∈ s.image g
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    rw [show (if g a ∈ s.image g then ((s.image g).card : ℝ≥0∞)⁻¹ else 0) =
      ((s.image g).card : ℝ≥0∞)⁻¹ by simp [hb], hcard, tsum_eq_single a]
    · simp [uniformPMF_apply, ha]
    · intro a' ha'
      by_cases ha's : a' ∈ s
      · have hne : g a ≠ g a' := fun h ↦ ha' (hg ha's ha h.symm)
        simp [hne]
      · simp [uniformPMF_apply_of_notMem hs ha's]
  · rw [ite_eq_right hb, tsum_eq_zero_iff.mpr]
    intro a
    by_cases has : a ∈ s
    · have hne : b ≠ g a := fun h ↦ hb (h ▸ Finset.mem_image_of_mem g has)
      simp [hne]
    · simp [uniformPMF_apply_of_notMem hs has]

/-- Feasible edges of `G` with both endpoints inside the remaining vertex set `S`. -/
@[expose] def availEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e ↦ e.toFinset ⊆ S)

@[simp]
theorem mem_availEdges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {e : Sym2 V} :
    e ∈ availEdges G S ↔ e ∈ G.edgeFinset ∧ e.toFinset ⊆ S :=
  Finset.mem_filter

private lemma card_sdiff_toFinset_lt {V : Type*} [DecidableEq V]
    {S : Finset V} {e : Sym2 V} (he : e.toFinset ⊆ S) :
    (S \ e.toFinset).card < S.card := by
  refine Finset.card_lt_card ⟨Finset.sdiff_subset, fun h ↦ ?_⟩
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr (Sym2.toFinset_ne_empty e)
  exact (Finset.mem_sdiff.mp (h (he hv))).2 hv

/-- Sequential randomized greedy matching on the vertex set `S` of a finite simple graph `G`:
at each step, if `availEdges G S` is nonempty, an edge `e` is chosen uniformly at random, added
to the matching, and the process continues on `S \ e.toFinset`; otherwise it terminates. -/
noncomputable def greedyMatchingPMF {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : PMF (Finset (Sym2 V)) :=
  if hE : (availEdges G S).Nonempty then
    (uniformPMF (availEdges G S) hE).bind fun e ↦
      if _he : e ∈ availEdges G S then
        (greedyMatchingPMF G (S \ e.toFinset)).map (insert e)
      else
        PMF.pure ∅
  else
    PMF.pure ∅
termination_by S.card
decreasing_by
  exact card_sdiff_toFinset_lt (mem_availEdges.mp (‹e ∈ availEdges G S›)).2

theorem greedyMatchingPMF_of_empty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hE : availEdges G S = ∅) :
    greedyMatchingPMF G S = PMF.pure ∅ := by
  rw [greedyMatchingPMF, dite_eq_right (Finset.not_nonempty_iff_eq_empty.mpr hE)]

theorem greedyMatchingPMF_of_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (hE : (availEdges G S).Nonempty) :
    greedyMatchingPMF G S =
      (uniformPMF (availEdges G S) hE).bind fun e ↦
        (greedyMatchingPMF G (S \ e.toFinset)).map (insert e) := by
  conv_lhs => rw [greedyMatchingPMF, dite_eq_left hE]
  ext M
  simp only [PMF.bind_apply]
  refine tsum_congr fun e ↦ ?_
  by_cases he : e ∈ availEdges G S
  · simp [he]
  · simp [uniformPMF_apply_of_notMem hE he]

/-- Predicate asserting that `M` is a valid maximal matching on the vertex subset `S` of `G`. -/
@[expose] def IsMaximalMatchingOn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ availEdges G S) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset) ∧
  availEdges G (S \ M.biUnion Sym2.toFinset) = ∅

/-- Every matching in the support of `greedyMatchingPMF G S` is a valid maximal matching on `S`. -/
theorem isMaximalMatchingOn_of_mem_support {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ k : ℕ, ∀ S : Finset V, S.card ≤ k →
      ∀ M ∈ (greedyMatchingPMF G S).support, IsMaximalMatchingOn G S M := by
  intro k
  induction k with
  | zero =>
      intro S hk M hM
      have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
      have hE : availEdges G S = ∅ := by
        ext e
        simp only [mem_availEdges, hS, Finset.subset_empty, Finset.notMem_empty, iff_false,
          not_and]
        intro _ hsub
        obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr (Sym2.toFinset_ne_empty e)
        exact Finset.notMem_empty v (hsub ▸ hv)
      rw [greedyMatchingPMF_of_empty G hE, PMF.support_pure, Set.mem_singleton_iff] at hM
      subst hM
      refine ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
        fun _ h ↦ absurd h (Finset.notMem_empty _), ?_⟩
      simpa using hE
  | succ k ih =>
      intro S hk M hM
      by_cases hE : (availEdges G S).Nonempty
      · rw [greedyMatchingPMF_of_nonempty G hE, PMF.mem_support_bind_iff] at hM
        rcases hM with ⟨e, he_supp, hM_map⟩
        have he : e ∈ availEdges G S := by
          by_contra hne
          exact he_supp (uniformPMF_apply_of_notMem hE hne)
        rw [PMF.mem_support_map_iff] at hM_map
        rcases hM_map with ⟨M', hM'_supp, rfl⟩
        have hlt : (S \ e.toFinset).card ≤ k :=
          Nat.le_of_lt_succ (lt_of_lt_of_le
            (card_sdiff_toFinset_lt (mem_availEdges.mp he).2) hk)
        rcases ih (S \ e.toFinset) hlt M' hM'_supp with ⟨hsub', hdisj', hmax'⟩
        have he_disj : ∀ e' ∈ M', Disjoint e.toFinset e'.toFinset := by
          intro e' he'
          have hsub_sdiff : e'.toFinset ⊆ S \ e.toFinset := (mem_availEdges.mp (hsub' e' he')).2
          exact Finset.disjoint_right.mpr fun v hv' hv ↦
            (Finset.mem_sdiff.mp (hsub_sdiff hv')).2 hv
        refine ⟨?_, ?_, ?_⟩
        · intro e' he'
          rcases Finset.mem_insert.mp he' with rfl | he''
          · exact he
          · have h' := mem_availEdges.mp (hsub' e' he'')
            exact mem_availEdges.mpr ⟨h'.1, h'.2.trans Finset.sdiff_subset⟩
        · intro e₁ he₁ e₂ he₂ hne
          rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
            rcases Finset.mem_insert.mp he₂ with rfl | he₂'
          · exact absurd rfl hne
          · exact he_disj e₂ he₂'
          · exact (he_disj e₁ he₁').symm
          · exact hdisj' e₁ he₁' e₂ he₂' hne
        · have hbi : (insert e M').biUnion Sym2.toFinset =
              e.toFinset ∪ M'.biUnion Sym2.toFinset := Finset.biUnion_insert
          rw [hbi, ← sdiff_sdiff_left]
          exact hmax'
      · have hE0 : availEdges G S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
        rw [greedyMatchingPMF_of_empty G hE0, PMF.support_pure, Set.mem_singleton_iff] at hM
        subst hM
        refine ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
          fun _ h ↦ absurd h (Finset.notMem_empty _), ?_⟩
        simpa using hE0

private lemma biUnion_subset_of_mem_support {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {M : Finset (Sym2 V)}
    (hM : M ∈ (greedyMatchingPMF G S).support) :
    M.biUnion Sym2.toFinset ⊆ S := by
  have hmax := isMaximalMatchingOn_of_mem_support G S.card S le_rfl M hM
  intro v hv
  rcases Finset.mem_biUnion.mp hv with ⟨e, heM, hve⟩
  exact (mem_availEdges.mp (hmax.1 e heM)).2 hve

private lemma availEdges_union_of_no_cross {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S₁ S₂ : Finset V)
    (hno : ∀ e ∈ availEdges G (S₁ ∪ S₂), e ∈ availEdges G S₁ ∨ e ∈ availEdges G S₂) :
    availEdges G (S₁ ∪ S₂) = availEdges G S₁ ∪ availEdges G S₂ := by
  ext e
  refine ⟨fun h ↦ Finset.mem_union.mpr (hno e h), fun h ↦ ?_⟩
  rcases Finset.mem_union.mp h with h₁ | h₂
  · exact mem_availEdges.mpr ⟨(mem_availEdges.mp h₁).1,
      (mem_availEdges.mp h₁).2.trans Finset.subset_union_left⟩
  · exact mem_availEdges.mpr ⟨(mem_availEdges.mp h₂).1,
      (mem_availEdges.mp h₂).2.trans Finset.subset_union_right⟩

private lemma disjoint_availEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S₁ S₂ : Finset V} (hdisj : Disjoint S₁ S₂) :
    Disjoint (availEdges G S₁) (availEdges G S₂) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr (Sym2.toFinset_ne_empty e)
  exact Finset.disjoint_left.mp hdisj
    ((mem_availEdges.mp he₁).2 hv) ((mem_availEdges.mp he₂).2 hv)

/-- Disjoint-component factorization: if `S₁` and `S₂` are disjoint vertex sets with no edges of `G`
between them, then `greedyMatchingPMF G (S₁ ∪ S₂)` is the independent product of
`greedyMatchingPMF G S₁` and `greedyMatchingPMF G S₂`. -/
theorem greedyMatchingPMF_union {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ k : ℕ, ∀ S₁ S₂ : Finset V, S₁.card + S₂.card ≤ k →
      Disjoint S₁ S₂ →
      (∀ e ∈ availEdges G (S₁ ∪ S₂), e ∈ availEdges G S₁ ∨ e ∈ availEdges G S₂) →
      greedyMatchingPMF G (S₁ ∪ S₂) =
        (greedyMatchingPMF G S₁).bind fun M₁ ↦
          (greedyMatchingPMF G S₂).map fun M₂ ↦ M₁ ∪ M₂ := by
  intro k
  induction k with
  | zero =>
      intro S₁ S₂ hk _ _
      have h1 : S₁ = ∅ := Finset.card_eq_zero.mp (by omega)
      have h2 : S₂ = ∅ := Finset.card_eq_zero.mp (by omega)
      subst h1 h2
      have hE : availEdges G (∅ : Finset V) = ∅ := by
        ext e
        simp only [mem_availEdges, Finset.subset_empty, Finset.notMem_empty, iff_false,
          not_and]
        intro _ hsub
        obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr (Sym2.toFinset_ne_empty e)
        exact Finset.notMem_empty v (hsub ▸ hv)
      rw [Finset.empty_union, greedyMatchingPMF_of_empty G hE]
      simp [PMF.pure_map]
  | succ k ih =>
      intro S₁ S₂ hk hdisj hno
      have hE_eq := availEdges_union_of_no_cross G S₁ S₂ hno
      have hEd : Disjoint (availEdges G S₁) (availEdges G S₂) := disjoint_availEdges G hdisj
      by_cases hE₁ : (availEdges G S₁).Nonempty <;> by_cases hE₂ : (availEdges G S₂).Nonempty
      · have hE : (availEdges G (S₁ ∪ S₂)).Nonempty := by
          rw [hE_eq]; exact hE₁.mono Finset.subset_union_left
        let P : Finset V → Finset V → PMF (Finset (Sym2 V)) := fun A B ↦
          (greedyMatchingPMF G A).bind fun M₁ ↦
            (greedyMatchingPMF G B).map fun M₂ ↦ M₁ ∪ M₂
        have hP_left : ∀ e : Sym2 V,
            ((greedyMatchingPMF G (S₁ \ e.toFinset)).map (insert e)).bind
                (fun M₁ ↦ (greedyMatchingPMF G S₂).map fun M₂ ↦ M₁ ∪ M₂) =
              (P (S₁ \ e.toFinset) S₂).map (insert e) := by
          intro e
          simp only [P, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
            Finset.insert_union]
        have hP_right : ∀ e : Sym2 V,
            ((greedyMatchingPMF G (S₂ \ e.toFinset)).map (insert e)).bind
                (fun M₂ ↦ (greedyMatchingPMF G S₁).map fun M₁ ↦ M₁ ∪ M₂) =
              (P S₁ (S₂ \ e.toFinset)).map (insert e) := by
          intro e
          simp only [P, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
          rw [PMF.bind_comm]
          refine congrArg (PMF.bind (greedyMatchingPMF G S₁)) (funext fun M₁ ↦ ?_)
          refine congrArg (PMF.bind (greedyMatchingPMF G (S₂ \ e.toFinset)))
            (funext fun M₂ ↦ ?_)
          rw [Finset.union_insert]
        have hP_unfold₁ : P S₁ S₂ =
            (uniformPMF (availEdges G S₁) hE₁).bind fun e ↦
              (P (S₁ \ e.toFinset) S₂).map (insert e) := by
          dsimp [P]
          conv_lhs => rw [greedyMatchingPMF_of_nonempty G hE₁, PMF.bind_bind]
          exact congrArg (PMF.bind (uniformPMF (availEdges G S₁) hE₁)) (funext hP_left)
        have hP_unfold₂ : P S₁ S₂ =
            (uniformPMF (availEdges G S₂) hE₂).bind fun e ↦
              (P S₁ (S₂ \ e.toFinset)).map (insert e) := by
          have hP_comm : P S₁ S₂ =
              (greedyMatchingPMF G S₂).bind fun M₂ ↦
                (greedyMatchingPMF G S₁).map fun M₁ ↦ M₁ ∪ M₂ := by
            dsimp [P]
            simp only [PMF.map]
            rw [PMF.bind_comm]
            rfl
          rw [hP_comm]
          conv_lhs => rw [greedyMatchingPMF_of_nonempty G hE₂, PMF.bind_bind]
          exact congrArg (PMF.bind (uniformPMF (availEdges G S₂) hE₂)) (funext hP_right)
        ext M
        rw [greedyMatchingPMF_of_nonempty G hE, PMF.bind_apply]
        have hsumE :
            ∑' e, uniformPMF (availEdges G (S₁ ∪ S₂)) hE e *
                ((greedyMatchingPMF G ((S₁ ∪ S₂) \ e.toFinset)).map (insert e)) M =
              ∑ e ∈ availEdges G (S₁ ∪ S₂),
                ((availEdges G (S₁ ∪ S₂)).card : ℝ≥0∞)⁻¹ *
                  ((greedyMatchingPMF G ((S₁ ∪ S₂) \ e.toFinset)).map (insert e)) M := by
          rw [tsum_eq_sum (s := availEdges G (S₁ ∪ S₂))]
          · refine Finset.sum_congr rfl fun e he ↦ ?_
            rw [uniformPMF_apply_of_mem hE he]
          · intro e he
            rw [uniformPMF_apply_of_notMem hE he, zero_mul]
        rw [hsumE, ← Finset.mul_sum, hE_eq, Finset.sum_union hEd]
        have hsum₁ :
            ∑ e ∈ availEdges G S₁,
                ((greedyMatchingPMF G ((S₁ ∪ S₂) \ e.toFinset)).map (insert e)) M =
              ((availEdges G S₁).card : ℝ≥0∞) * P S₁ S₂ M := by
          have h1 : ∀ e ∈ availEdges G S₁,
              ((greedyMatchingPMF G ((S₁ ∪ S₂) \ e.toFinset)).map (insert e)) M =
                ((P (S₁ \ e.toFinset) S₂).map (insert e)) M := by
            intro e he
            have heS₁ : e.toFinset ⊆ S₁ := (mem_availEdges.mp he).2
            have hsdiff : (S₁ ∪ S₂) \ e.toFinset = (S₁ \ e.toFinset) ∪ S₂ := by
              rw [Finset.union_sdiff_distrib,
                Finset.sdiff_eq_self_of_disjoint (hdisj.symm.mono_right heS₁)]
            have hdisj' : Disjoint (S₁ \ e.toFinset) S₂ := hdisj.mono_left Finset.sdiff_subset
            have hno' : ∀ e' ∈ availEdges G ((S₁ \ e.toFinset) ∪ S₂),
                e' ∈ availEdges G (S₁ \ e.toFinset) ∨ e' ∈ availEdges G S₂ := by
              intro e' he'
              have hsub' := (mem_availEdges.mp he').2
              have he'_orig : e' ∈ availEdges G (S₁ ∪ S₂) := mem_availEdges.mpr
                ⟨(mem_availEdges.mp he').1,
                  hsub'.trans (Finset.union_subset_union_left Finset.sdiff_subset)⟩
              rcases hno e' he'_orig with h' | h'
              · left
                refine mem_availEdges.mpr ⟨(mem_availEdges.mp h').1, fun v hv ↦ ?_⟩
                have hv1 := (mem_availEdges.mp h').2 hv
                rcases Finset.mem_union.mp (hsub' hv) with hv' | hv2
                · exact hv'
                · exact absurd hv1 (Finset.disjoint_right.mp hdisj hv2)
              · right; exact h'
            have hlt : (S₁ \ e.toFinset).card + S₂.card ≤ k :=
              Nat.le_of_lt_succ (lt_of_lt_of_le
                (Nat.add_lt_add_right (card_sdiff_toFinset_lt heS₁) S₂.card) hk)
            rw [hsdiff, ih (S₁ \ e.toFinset) S₂ hlt hdisj' hno']
          rw [Finset.sum_congr rfl h1]
          have hP1 := congrArg (fun p : PMF (Finset (Sym2 V)) ↦ p M) hP_unfold₁
          conv at hP1 =>
            rhs
            rw [PMF.bind_apply, tsum_eq_sum (s := availEdges G S₁)
              (fun e he ↦ by rw [uniformPMF_apply_of_notMem hE₁ he, zero_mul])]
          have hP1' : P S₁ S₂ M = ((availEdges G S₁).card : ℝ≥0∞)⁻¹ *
              ∑ e ∈ availEdges G S₁, ((P (S₁ \ e.toFinset) S₂).map (insert e)) M := by
            rw [hP1, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e he ↦ ?_
            rw [uniformPMF_apply_of_mem hE₁ he]
          rw [hP1', ← mul_assoc, ENNReal.mul_inv_cancel
            (Nat.cast_ne_zero.mpr hE₁.card_pos.ne') (ENNReal.natCast_ne_top _), one_mul]
        have hsum₂ :
            ∑ e ∈ availEdges G S₂,
                ((greedyMatchingPMF G ((S₁ ∪ S₂) \ e.toFinset)).map (insert e)) M =
              ((availEdges G S₂).card : ℝ≥0∞) * P S₁ S₂ M := by
          have h2 : ∀ e ∈ availEdges G S₂,
              ((greedyMatchingPMF G ((S₁ ∪ S₂) \ e.toFinset)).map (insert e)) M =
                ((P S₁ (S₂ \ e.toFinset)).map (insert e)) M := by
            intro e he
            have heS₂ : e.toFinset ⊆ S₂ := (mem_availEdges.mp he).2
            have hsdiff : (S₁ ∪ S₂) \ e.toFinset = S₁ ∪ (S₂ \ e.toFinset) := by
              rw [Finset.union_sdiff_distrib,
                Finset.sdiff_eq_self_of_disjoint (hdisj.mono_right heS₂)]
            have hdisj' : Disjoint S₁ (S₂ \ e.toFinset) := hdisj.mono_right Finset.sdiff_subset
            have hno' : ∀ e' ∈ availEdges G (S₁ ∪ (S₂ \ e.toFinset)),
                e' ∈ availEdges G S₁ ∨ e' ∈ availEdges G (S₂ \ e.toFinset) := by
              intro e' he'
              have hsub' := (mem_availEdges.mp he').2
              have he'_orig : e' ∈ availEdges G (S₁ ∪ S₂) := mem_availEdges.mpr
                ⟨(mem_availEdges.mp he').1,
                  hsub'.trans (Finset.union_subset_union_right Finset.sdiff_subset)⟩
              rcases hno e' he'_orig with h' | h'
              · left; exact h'
              · right
                refine mem_availEdges.mpr ⟨(mem_availEdges.mp h').1, fun v hv ↦ ?_⟩
                have hv2 := (mem_availEdges.mp h').2 hv
                rcases Finset.mem_union.mp (hsub' hv) with hv1 | hv'
                · exact absurd hv2 (Finset.disjoint_left.mp hdisj hv1)
                · exact hv'
            have hlt : S₁.card + (S₂ \ e.toFinset).card ≤ k :=
              Nat.le_of_lt_succ (lt_of_lt_of_le
                (Nat.add_lt_add_left (card_sdiff_toFinset_lt heS₂) S₁.card) hk)
            rw [hsdiff, ih S₁ (S₂ \ e.toFinset) hlt hdisj' hno']
          rw [Finset.sum_congr rfl h2]
          have hP2 := congrArg (fun p : PMF (Finset (Sym2 V)) ↦ p M) hP_unfold₂
          conv at hP2 =>
            rhs
            rw [PMF.bind_apply, tsum_eq_sum (s := availEdges G S₂)
              (fun e he ↦ by rw [uniformPMF_apply_of_notMem hE₂ he, zero_mul])]
          have hP2' : P S₁ S₂ M = ((availEdges G S₂).card : ℝ≥0∞)⁻¹ *
              ∑ e ∈ availEdges G S₂, ((P S₁ (S₂ \ e.toFinset)).map (insert e)) M := by
            rw [hP2, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e he ↦ ?_
            rw [uniformPMF_apply_of_mem hE₂ he]
          rw [hP2', ← mul_assoc, ENNReal.mul_inv_cancel
            (Nat.cast_ne_zero.mpr hE₂.card_pos.ne') (ENNReal.natCast_ne_top _), one_mul]
        rw [hsum₁, hsum₂, ← hE_eq]
        have hcard : (availEdges G (S₁ ∪ S₂)).card =
            (availEdges G S₁).card + (availEdges G S₂).card := by
          rw [hE_eq, Finset.card_union_of_disjoint hEd]
        rw [← add_mul, ← Nat.cast_add, ← hcard, ← mul_assoc,
          ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hE.card_pos.ne')
            (ENNReal.natCast_ne_top _), one_mul]
      · have hE₂0 : availEdges G S₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE₂
        have hE : (availEdges G (S₁ ∪ S₂)).Nonempty := by
          rw [hE_eq]; exact hE₁.mono Finset.subset_union_left
        have hE_eq₁ : availEdges G (S₁ ∪ S₂) = availEdges G S₁ := by
          rw [hE_eq, hE₂0, Finset.union_empty]
        rw [greedyMatchingPMF_of_nonempty G hE, greedyMatchingPMF_of_nonempty G hE₁,
          greedyMatchingPMF_of_empty G hE₂0, PMF.bind_bind]
        simp_rw [PMF.pure_map, Finset.union_empty, PMF.bind_pure]
        ext M
        simp only [PMF.bind_apply]
        refine tsum_congr fun e ↦ ?_
        by_cases he : e ∈ availEdges G S₁
        · have he' : e ∈ availEdges G (S₁ ∪ S₂) := hE_eq₁ ▸ he
          rw [uniformPMF_apply_of_mem hE he', uniformPMF_apply_of_mem hE₁ he, hE_eq₁]
          have heS₁ : e.toFinset ⊆ S₁ := (mem_availEdges.mp he).2
          have hsdiff : (S₁ ∪ S₂) \ e.toFinset = (S₁ \ e.toFinset) ∪ S₂ := by
            rw [Finset.union_sdiff_distrib,
              Finset.sdiff_eq_self_of_disjoint (hdisj.symm.mono_right heS₁)]
          have hdisj' : Disjoint (S₁ \ e.toFinset) S₂ := hdisj.mono_left Finset.sdiff_subset
          have hno' : ∀ e' ∈ availEdges G ((S₁ \ e.toFinset) ∪ S₂),
              e' ∈ availEdges G (S₁ \ e.toFinset) ∨ e' ∈ availEdges G S₂ := by
            intro e' he'
            have hsub' := (mem_availEdges.mp he').2
            have he'_orig : e' ∈ availEdges G (S₁ ∪ S₂) := mem_availEdges.mpr
              ⟨(mem_availEdges.mp he').1,
                hsub'.trans (Finset.union_subset_union_left Finset.sdiff_subset)⟩
            rcases hno e' he'_orig with h' | h'
            · left
              refine mem_availEdges.mpr ⟨(mem_availEdges.mp h').1, fun v hv ↦ ?_⟩
              have hv1 := (mem_availEdges.mp h').2 hv
              rcases Finset.mem_union.mp (hsub' hv) with hv' | hv2
              · exact hv'
              · exact absurd hv1 (Finset.disjoint_right.mp hdisj hv2)
            · right; exact h'
          have hlt : (S₁ \ e.toFinset).card + S₂.card ≤ k :=
            Nat.le_of_lt_succ (lt_of_lt_of_le
              (Nat.add_lt_add_right (card_sdiff_toFinset_lt heS₁) S₂.card) hk)
          have hih := ih (S₁ \ e.toFinset) S₂ hlt hdisj' hno'
          rw [greedyMatchingPMF_of_empty G hE₂0] at hih
          simp only [PMF.pure_map, Finset.union_empty, PMF.bind_pure] at hih
          rw [hsdiff, hih]
        · have he' : e ∉ availEdges G (S₁ ∪ S₂) := hE_eq₁ ▸ he
          rw [uniformPMF_apply_of_notMem hE he', uniformPMF_apply_of_notMem hE₁ he,
            zero_mul, zero_mul]
      · have hE₁0 : availEdges G S₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE₁
        have hE : (availEdges G (S₁ ∪ S₂)).Nonempty := by
          rw [hE_eq]; exact hE₂.mono Finset.subset_union_right
        have hE_eq₂ : availEdges G (S₁ ∪ S₂) = availEdges G S₂ := by
          rw [hE_eq, hE₁0, Finset.empty_union]
        rw [greedyMatchingPMF_of_nonempty G hE, greedyMatchingPMF_of_empty G hE₁0,
          PMF.pure_bind, greedyMatchingPMF_of_nonempty G hE₂]
        simp_rw [PMF.map_bind, PMF.map_comp, Function.comp_def, Finset.empty_union]
        ext M
        simp only [PMF.bind_apply]
        refine tsum_congr fun e ↦ ?_
        by_cases he : e ∈ availEdges G S₂
        · have he' : e ∈ availEdges G (S₁ ∪ S₂) := hE_eq₂ ▸ he
          rw [uniformPMF_apply_of_mem hE he', uniformPMF_apply_of_mem hE₂ he, hE_eq₂]
          have heS₂ : e.toFinset ⊆ S₂ := (mem_availEdges.mp he).2
          have hsdiff : (S₁ ∪ S₂) \ e.toFinset = S₁ ∪ (S₂ \ e.toFinset) := by
            rw [Finset.union_sdiff_distrib,
              Finset.sdiff_eq_self_of_disjoint (hdisj.mono_right heS₂)]
          have hdisj' : Disjoint S₁ (S₂ \ e.toFinset) := hdisj.mono_right Finset.sdiff_subset
          have hno' : ∀ e' ∈ availEdges G (S₁ ∪ (S₂ \ e.toFinset)),
              e' ∈ availEdges G S₁ ∨ e' ∈ availEdges G (S₂ \ e.toFinset) := by
            intro e' he'
            have hsub' := (mem_availEdges.mp he').2
            have he'_orig : e' ∈ availEdges G (S₁ ∪ S₂) := mem_availEdges.mpr
              ⟨(mem_availEdges.mp he').1,
                hsub'.trans (Finset.union_subset_union_right Finset.sdiff_subset)⟩
            rcases hno e' he'_orig with h' | h'
            · left; exact h'
            · right
              refine mem_availEdges.mpr ⟨(mem_availEdges.mp h').1, fun v hv ↦ ?_⟩
              have hv2 := (mem_availEdges.mp h').2 hv
              rcases Finset.mem_union.mp (hsub' hv) with hv1 | hv'
              · exact absurd hv2 (Finset.disjoint_left.mp hdisj hv1)
              · exact hv'
          have hlt : S₁.card + (S₂ \ e.toFinset).card ≤ k :=
            Nat.le_of_lt_succ (lt_of_lt_of_le
              (Nat.add_lt_add_left (card_sdiff_toFinset_lt heS₂) S₁.card) hk)
          have hih := ih S₁ (S₂ \ e.toFinset) hlt hdisj' hno'
          rw [greedyMatchingPMF_of_empty G hE₁0, PMF.pure_bind] at hih
          have hid : (fun M₂ : Finset (Sym2 V) ↦ ∅ ∪ M₂) = id := by
            funext M₂; exact Finset.empty_union M₂
          rw [hid, PMF.map_id] at hih
          rw [hsdiff, hih]
        · have he' : e ∉ availEdges G (S₁ ∪ S₂) := hE_eq₂ ▸ he
          rw [uniformPMF_apply_of_notMem hE he', uniformPMF_apply_of_notMem hE₂ he,
            zero_mul, zero_mul]
      · have hE₁0 : availEdges G S₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE₁
        have hE₂0 : availEdges G S₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE₂
        have hE0 : availEdges G (S₁ ∪ S₂) = ∅ := by rw [hE_eq, hE₁0, hE₂0, Finset.union_empty]
        rw [greedyMatchingPMF_of_empty G hE0, greedyMatchingPMF_of_empty G hE₁0,
          greedyMatchingPMF_of_empty G hE₂0]
        simp [PMF.pure_map]

private lemma availEdges_image {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj] (S : Finset V) (φ : V → W)
    (_hφ_inj : Set.InjOn φ ↑S)
    (hφ_adj : ∀ u ∈ S, ∀ v ∈ S, H.Adj (φ u) (φ v) ↔ G.Adj u v) :
    availEdges H (S.image φ) = (availEdges G S).image (Sym2.map φ) := by
  ext e
  induction e using Sym2.ind with
  | _ w₁ w₂ =>
    simp only [mem_availEdges, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_image]
    constructor
    · rintro ⟨hadj, ⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, rfl⟩⟩
      exact ⟨s(u₁, u₂), ⟨(hφ_adj u₁ hu₁ u₂ hu₂).mp hadj, by
        simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hu₁, hu₂⟩⟩, rfl⟩
    · rintro ⟨e', ⟨hadj', hsub'⟩, he'⟩
      induction e' using Sym2.ind with
      | _ u₁ u₂ =>
        simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff,
          Finset.singleton_subset_iff] at hsub'
        rw [Sym2.map_mk] at he'
        rcases Sym2.eq_iff.mp he'.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(hφ_adj u₁ hsub'.1 u₂ hsub'.2).mpr hadj',
            ⟨u₁, hsub'.1, rfl⟩, ⟨u₂, hsub'.2, rfl⟩⟩
        · exact ⟨(hφ_adj u₂ hsub'.2 u₁ hsub'.1).mpr hadj'.symm,
            ⟨u₂, hsub'.2, rfl⟩, ⟨u₁, hsub'.1, rfl⟩⟩

private lemma sym2_map_injOn_availEdges {V W : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (φ : V → W)
    (hφ_inj : Set.InjOn φ ↑S) :
    Set.InjOn (Sym2.map φ) ↑(availEdges G S) := by
  intro e₁ he₁ e₂ he₂ h
  induction e₁ using Sym2.ind with
  | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with
    | _ a₂ b₂ =>
      have h1 := (mem_availEdges.mp he₁).2
      have h2 := (mem_availEdges.mp he₂).2
      simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff,
        Finset.singleton_subset_iff] at h1 h2
      simp only [Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [hφ_inj h1.1 h2.1 ha, hφ_inj h1.2 h2.2 hb]
      · rw [hφ_inj h1.1 h2.2 ha, hφ_inj h1.2 h2.1 hb, Sym2.eq_swap]

private lemma image_sdiff_toFinset {V W : Type*} [DecidableEq V] [DecidableEq W]
    (S : Finset V) (φ : V → W) (hφ_inj : Set.InjOn φ ↑S) {e : Sym2 V} (he : e.toFinset ⊆ S) :
    S.image φ \ (Sym2.map φ e).toFinset = (S \ e.toFinset).image φ := by
  ext w
  simp only [Finset.mem_sdiff, Finset.mem_image, Sym2.mem_toFinset, Sym2.mem_map]
  constructor
  · rintro ⟨⟨v, hvS, rfl⟩, hne⟩
    exact ⟨v, ⟨hvS, fun hv ↦ hne ⟨v, hv, rfl⟩⟩, rfl⟩
  · rintro ⟨v, ⟨hvS, hnv⟩, rfl⟩
    refine ⟨⟨v, hvS, rfl⟩, fun ⟨u, hue, huφ⟩ ↦ hnv ?_⟩
    exact hφ_inj (he (Sym2.mem_toFinset.mpr hue)) hvS huφ ▸ hue

/-- Pushforward invariance of `greedyMatchingPMF` under an injective map preserving induced
adjacency on `S`. -/
theorem greedyMatchingPMF_image {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj] (φ : V → W) :
    ∀ k : ℕ, ∀ S : Finset V, S.card ≤ k →
      Set.InjOn φ ↑S →
      (∀ u ∈ S, ∀ v ∈ S, H.Adj (φ u) (φ v) ↔ G.Adj u v) →
      (greedyMatchingPMF G S).map (Finset.image (Sym2.map φ)) =
        greedyMatchingPMF H (S.image φ) := by
  intro k
  induction k with
  | zero =>
      intro S hk _ _
      have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
      subst hS
      have hE : availEdges G (∅ : Finset V) = ∅ := by
        ext e
        simp only [mem_availEdges, Finset.subset_empty, Finset.notMem_empty, iff_false,
          not_and]
        intro _ hsub
        obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr (Sym2.toFinset_ne_empty e)
        exact Finset.notMem_empty v (hsub ▸ hv)
      have hE' : availEdges H (∅ : Finset W) = ∅ := by
        ext e
        simp only [mem_availEdges, Finset.subset_empty, Finset.notMem_empty, iff_false,
          not_and]
        intro _ hsub
        obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr (Sym2.toFinset_ne_empty e)
        exact Finset.notMem_empty v (hsub ▸ hv)
      rw [Finset.image_empty, greedyMatchingPMF_of_empty G hE,
        greedyMatchingPMF_of_empty H hE', PMF.pure_map, Finset.image_empty]
  | succ k ih =>
      intro S hk hφ_inj hφ_adj
      have hE_eq := availEdges_image G H S φ hφ_inj hφ_adj
      by_cases hE : (availEdges G S).Nonempty
      · have hE' : (availEdges H (S.image φ)).Nonempty := by
          rw [hE_eq]; exact hE.image (Sym2.map φ)
        rw [greedyMatchingPMF_of_nonempty G hE, greedyMatchingPMF_of_nonempty H hE',
          PMF.map_bind]
        have hmap_unif := map_uniformPMF (availEdges G S) hE (Sym2.map φ)
          (sym2_map_injOn_availEdges G S φ hφ_inj)
        have hmap_unif' :
            (uniformPMF (availEdges G S) hE).map (Sym2.map φ) =
              uniformPMF (availEdges H (S.image φ)) hE' := by
          ext e'
          rw [hmap_unif, uniformPMF_apply, uniformPMF_apply, hE_eq]
        rw [← hmap_unif', PMF.bind_map]
        ext M
        simp only [PMF.bind_apply]
        refine tsum_congr fun e ↦ ?_
        by_cases he : e ∈ availEdges G S
        · have heS : e.toFinset ⊆ S := (mem_availEdges.mp he).2
          have hlt : (S \ e.toFinset).card ≤ k :=
            Nat.le_of_lt_succ (lt_of_lt_of_le (card_sdiff_toFinset_lt heS) hk)
          have hih := ih (S \ e.toFinset) hlt (hφ_inj.mono Finset.sdiff_subset)
            (fun u hu v hv ↦ hφ_adj u (Finset.sdiff_subset hu) v (Finset.sdiff_subset hv))
          rw [← image_sdiff_toFinset S φ hφ_inj heS] at hih
          have hcomp :
              ((greedyMatchingPMF G (S \ e.toFinset)).map (insert e)).map
                  (Finset.image (Sym2.map φ)) =
                (greedyMatchingPMF H (S.image φ \ (Sym2.map φ e).toFinset)).map
                  (insert (Sym2.map φ e)) := by
            rw [← hih, PMF.map_comp, PMF.map_comp]
            refine congrArg (fun f ↦ (greedyMatchingPMF G (S \ e.toFinset)).map f) ?_
            funext M'
            simp [Finset.image_insert]
          exact congrArg (fun x ↦ uniformPMF (availEdges G S) hE e * x)
            (congrArg (fun p : PMF (Finset (Sym2 W)) ↦ p M) hcomp)
        · rw [uniformPMF_apply_of_notMem hE he, zero_mul, zero_mul]
      · have hE0 : availEdges G S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
        have hE'0 : availEdges H (S.image φ) = ∅ := by
          rw [hE_eq, hE0, Finset.image_empty]
        rw [greedyMatchingPMF_of_empty G hE0, greedyMatchingPMF_of_empty H hE'0,
          PMF.pure_map, Finset.image_empty]

/-- Expected number of unmatched vertices in `S` under `greedyMatchingPMF G S`. -/
@[expose] noncomputable def greedyExpectedUnmatched {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℝ :=
  pmfExpect (greedyMatchingPMF G S) (fun M ↦ ((S \ M.biUnion Sym2.toFinset).card : ℝ))

/-- Probability that every vertex in `S` is matched under `greedyMatchingPMF G S`. -/
@[expose] noncomputable def greedyAllMatchedProb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℝ :=
  pmfExpect (greedyMatchingPMF G S) (fun M ↦ if S ⊆ M.biUnion Sym2.toFinset then 1 else 0)

/-- Probability that vertex `v` is unmatched under `greedyMatchingPMF G S`. -/
@[expose] noncomputable def greedyVertexUnmatchedProb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) : ℝ :=
  pmfExpect (greedyMatchingPMF G S) (fun M ↦ if v ∉ M.biUnion Sym2.toFinset then 1 else 0)

theorem greedyExpectedUnmatched_of_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hE : (availEdges G S).Nonempty) :
    greedyExpectedUnmatched G S =
      pmfExpect (uniformPMF (availEdges G S) hE)
        (fun e ↦ greedyExpectedUnmatched G (S \ e.toFinset)) := by
  unfold greedyExpectedUnmatched
  rw [greedyMatchingPMF_of_nonempty G hE, pmfExpect_bind]
  have hterm :
      ∑ e : Sym2 V, (uniformPMF (availEdges G S) hE e).toReal *
          pmfExpect ((greedyMatchingPMF G (S \ e.toFinset)).map (insert e))
            (fun M ↦ ((S \ M.biUnion Sym2.toFinset).card : ℝ)) =
        ∑ e : Sym2 V, (uniformPMF (availEdges G S) hE e).toReal *
          pmfExpect (greedyMatchingPMF G (S \ e.toFinset))
            (fun M ↦ (((S \ e.toFinset) \ M.biUnion Sym2.toFinset).card : ℝ)) := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases he : e ∈ availEdges G S
    · rw [pmfExpect_map]
      congr 1
      unfold pmfExpect
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      dsimp only
      rw [Finset.biUnion_insert, ← sdiff_sdiff_left]
    · simp [uniformPMF_apply_of_notMem hE he]
  exact hterm

theorem greedyAllMatchedProb_of_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hE : (availEdges G S).Nonempty) :
    greedyAllMatchedProb G S =
      pmfExpect (uniformPMF (availEdges G S) hE)
        (fun e ↦ greedyAllMatchedProb G (S \ e.toFinset)) := by
  unfold greedyAllMatchedProb
  rw [greedyMatchingPMF_of_nonempty G hE, pmfExpect_bind]
  have hterm :
      ∑ e : Sym2 V, (uniformPMF (availEdges G S) hE e).toReal *
          pmfExpect ((greedyMatchingPMF G (S \ e.toFinset)).map (insert e))
            (fun M ↦ if S ⊆ M.biUnion Sym2.toFinset then 1 else 0) =
        ∑ e : Sym2 V, (uniformPMF (availEdges G S) hE e).toReal *
          pmfExpect (greedyMatchingPMF G (S \ e.toFinset))
            (fun M ↦ if S \ e.toFinset ⊆ M.biUnion Sym2.toFinset then 1 else 0) := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases he : e ∈ availEdges G S
    · rw [pmfExpect_map]
      congr 1
      unfold pmfExpect
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      have hiff : S ⊆ (insert e M).biUnion Sym2.toFinset ↔
          S \ e.toFinset ⊆ M.biUnion Sym2.toFinset := by
        rw [Finset.biUnion_insert]
        constructor
        · intro h v hv
          rcases Finset.mem_sdiff.mp hv with ⟨hvS, hne⟩
          rcases Finset.mem_union.mp (h hvS) with hv' | hv'
          · exact absurd hv' hne
          · exact hv'
        · intro h v hvS
          by_cases hve : v ∈ e.toFinset
          · exact Finset.mem_union_left _ hve
          · exact Finset.mem_union_right _ (h (Finset.mem_sdiff.mpr ⟨hvS, hve⟩))
      dsimp only
      simp only [hiff]
    · simp [uniformPMF_apply_of_notMem hE he]
  exact hterm

theorem greedyExpectedUnmatched_of_empty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hE : availEdges G S = ∅) :
    greedyExpectedUnmatched G S = (S.card : ℝ) := by
  unfold greedyExpectedUnmatched
  rw [greedyMatchingPMF_of_empty G hE, pmfExpect_pure]
  simp

theorem greedyAllMatchedProb_of_empty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hE : availEdges G S = ∅) :
    greedyAllMatchedProb G S = if S = ∅ then 1 else 0 := by
  unfold greedyAllMatchedProb
  rw [greedyMatchingPMF_of_empty G hE, pmfExpect_pure]
  simp

theorem greedyVertexUnmatchedProb_of_empty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hE : availEdges G S = ∅) (v : V) :
    greedyVertexUnmatchedProb G S v = 1 := by
  unfold greedyVertexUnmatchedProb
  rw [greedyMatchingPMF_of_empty G hE, pmfExpect_pure]
  simp

theorem greedyVertexUnmatchedProb_of_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hE : (availEdges G S).Nonempty)
    (v : V) :
    greedyVertexUnmatchedProb G S v =
      pmfExpect (uniformPMF (availEdges G S) hE)
        (fun e ↦ if v ∈ e.toFinset then 0 else greedyVertexUnmatchedProb G (S \ e.toFinset) v) := by
  unfold greedyVertexUnmatchedProb
  rw [greedyMatchingPMF_of_nonempty G hE, pmfExpect_bind]
  have hterm :
      ∑ e : Sym2 V, (uniformPMF (availEdges G S) hE e).toReal *
          pmfExpect ((greedyMatchingPMF G (S \ e.toFinset)).map (insert e))
            (fun M ↦ if v ∉ M.biUnion Sym2.toFinset then (1 : ℝ) else 0) =
        ∑ e : Sym2 V, (uniformPMF (availEdges G S) hE e).toReal *
          (if v ∈ e.toFinset then 0 else
            pmfExpect (greedyMatchingPMF G (S \ e.toFinset))
              (fun M ↦ if v ∉ M.biUnion Sym2.toFinset then (1 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases he : e ∈ availEdges G S
    · rw [pmfExpect_map]
      congr 1
      by_cases hve : v ∈ e.toFinset
      · simp only [hve, ↓reduceIte]
        have hzero :
            (fun M : Finset (Sym2 V) ↦
                if v ∉ (insert e M).biUnion Sym2.toFinset then (1 : ℝ) else 0) =
              fun _ ↦ 0 := by
          funext M
          have hve' : v ∈ e := Sym2.mem_toFinset.mp hve
          simp [hve']
        rw [hzero, pmfExpect_const]
      · simp only [hve, ↓reduceIte]
        unfold pmfExpect
        refine Finset.sum_congr rfl fun M _ ↦ ?_
        have hiff : v ∉ (insert e M).biUnion Sym2.toFinset ↔ v ∉ M.biUnion Sym2.toFinset := by
          rw [Finset.biUnion_insert, Finset.mem_union, not_or]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨hve, h⟩⟩
        dsimp only
        simp only [hiff]
    · simp [uniformPMF_apply_of_notMem hE he]
  exact hterm

theorem greedyVertexUnmatchedProb_eq_pmfExpect_map {V β : Type*} [Fintype V] [DecidableEq V]
    [Fintype β] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V)
    (f : Finset (Sym2 V) → β) (P : β → Prop) [DecidablePred P]
    (hP : ∀ M ∈ (greedyMatchingPMF G S).support, P (f M) ↔ v ∉ M.biUnion Sym2.toFinset) :
    greedyVertexUnmatchedProb G S v =
      pmfExpect ((greedyMatchingPMF G S).map f) (fun b ↦ if P b then 1 else 0) := by
  rw [pmfExpect_map]
  unfold greedyVertexUnmatchedProb
  refine pmfExpect_congr_support (greedyMatchingPMF G S) fun M hM ↦ ?_
  simp only [hP M hM]

theorem greedyAllMatchedProb_eq_pmfExpect_map {V β : Type*} [Fintype V] [DecidableEq V]
    [Fintype β] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (f : Finset (Sym2 V) → β) (P : β → Prop) [DecidablePred P]
    (hP : ∀ M ∈ (greedyMatchingPMF G S).support, P (f M) ↔ S ⊆ M.biUnion Sym2.toFinset) :
    greedyAllMatchedProb G S =
      pmfExpect ((greedyMatchingPMF G S).map f) (fun b ↦ if P b then 1 else 0) := by
  rw [pmfExpect_map]
  unfold greedyAllMatchedProb
  refine pmfExpect_congr_support (greedyMatchingPMF G S) fun M hM ↦ ?_
  simp only [hP M hM]

private lemma biUnion_sym2_map {V W : Type*} [DecidableEq V] [DecidableEq W]
    (M : Finset (Sym2 V)) (φ : V → W) :
    (M.image (Sym2.map φ)).biUnion Sym2.toFinset = (M.biUnion Sym2.toFinset).image φ := by
  ext w
  simp only [Finset.mem_biUnion, Finset.mem_image, Sym2.mem_toFinset]
  constructor
  · rintro ⟨e', ⟨e, heM, rfl⟩, hwe⟩
    rcases Sym2.mem_map.mp hwe with ⟨v, hve, rfl⟩
    exact ⟨v, ⟨e, heM, hve⟩, rfl⟩
  · rintro ⟨v, ⟨e, heM, hve⟩, rfl⟩
    exact ⟨Sym2.map φ e, ⟨e, heM, rfl⟩, Sym2.mem_map.mpr ⟨v, hve, rfl⟩⟩

theorem greedyExpectedUnmatched_image {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj] (φ : V → W) (S : Finset V)
    (hφ_inj : Set.InjOn φ ↑S)
    (hφ_adj : ∀ u ∈ S, ∀ v ∈ S, H.Adj (φ u) (φ v) ↔ G.Adj u v) :
    greedyExpectedUnmatched H (S.image φ) = greedyExpectedUnmatched G S := by
  unfold greedyExpectedUnmatched
  rw [← greedyMatchingPMF_image G H φ S.card S le_rfl hφ_inj hφ_adj, pmfExpect_map]
  unfold pmfExpect
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  by_cases hM : M ∈ (greedyMatchingPMF G S).support
  · have hsub := biUnion_subset_of_mem_support hM
    have hsdiff :
        S.image φ \ (M.image (Sym2.map φ)).biUnion Sym2.toFinset =
          (S \ M.biUnion Sym2.toFinset).image φ := by
      rw [biUnion_sym2_map]
      ext w
      simp only [Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨⟨v, hvS, rfl⟩, hnv⟩
        exact ⟨v, ⟨hvS, fun hv ↦ hnv ⟨v, hv, rfl⟩⟩, rfl⟩
      · rintro ⟨v, ⟨hvS, hnv⟩, rfl⟩
        refine ⟨⟨v, hvS, rfl⟩, fun ⟨u, huM, huφ⟩ ↦ hnv ?_⟩
        exact hφ_inj (hsub huM) hvS huφ ▸ huM
    dsimp only
    rw [hsdiff, Finset.card_image_of_injOn (hφ_inj.mono Finset.sdiff_subset)]
  · have hp0 : greedyMatchingPMF G S M = 0 :=
      (PMF.apply_eq_zero_iff (greedyMatchingPMF G S) M).mpr hM
    simp [hp0]

theorem greedyAllMatchedProb_image {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj] (φ : V → W) (S : Finset V)
    (hφ_inj : Set.InjOn φ ↑S)
    (hφ_adj : ∀ u ∈ S, ∀ v ∈ S, H.Adj (φ u) (φ v) ↔ G.Adj u v) :
    greedyAllMatchedProb H (S.image φ) = greedyAllMatchedProb G S := by
  unfold greedyAllMatchedProb
  rw [← greedyMatchingPMF_image G H φ S.card S le_rfl hφ_inj hφ_adj, pmfExpect_map]
  unfold pmfExpect
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  by_cases hM : M ∈ (greedyMatchingPMF G S).support
  · have hsub := biUnion_subset_of_mem_support hM
    have hiff : S.image φ ⊆ (M.image (Sym2.map φ)).biUnion Sym2.toFinset ↔
        S ⊆ M.biUnion Sym2.toFinset := by
      rw [biUnion_sym2_map]
      constructor
      · intro h v hvS
        obtain ⟨u, huM, huφ⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem φ hvS))
        exact hφ_inj (hsub huM) hvS huφ ▸ huM
      · exact Finset.image_subset_image
    dsimp only
    simp only [hiff]
  · have hp0 : greedyMatchingPMF G S M = 0 :=
      (PMF.apply_eq_zero_iff (greedyMatchingPMF G S) M).mpr hM
    simp [hp0]

theorem greedyVertexUnmatchedProb_image {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj] (φ : V → W) (S : Finset V)
    (hφ_inj : Set.InjOn φ ↑S)
    (hφ_adj : ∀ u ∈ S, ∀ v ∈ S, H.Adj (φ u) (φ v) ↔ G.Adj u v)
    {v : V} (hv : v ∈ S) :
    greedyVertexUnmatchedProb H (S.image φ) (φ v) = greedyVertexUnmatchedProb G S v := by
  unfold greedyVertexUnmatchedProb
  rw [← greedyMatchingPMF_image G H φ S.card S le_rfl hφ_inj hφ_adj, pmfExpect_map]
  unfold pmfExpect
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  by_cases hM : M ∈ (greedyMatchingPMF G S).support
  · have hsub := biUnion_subset_of_mem_support hM
    have hiff : φ v ∈ (M.image (Sym2.map φ)).biUnion Sym2.toFinset ↔
        v ∈ M.biUnion Sym2.toFinset := by
      rw [biUnion_sym2_map]
      exact ⟨fun h ↦ let ⟨u, huM, huφ⟩ := Finset.mem_image.mp h
        hφ_inj (hsub huM) hv huφ ▸ huM, Finset.mem_image_of_mem φ⟩
    dsimp only
    simp only [hiff]
  · have hp0 : greedyMatchingPMF G S M = 0 :=
      (PMF.apply_eq_zero_iff (greedyMatchingPMF G S) M).mpr hM
    simp [hp0]

theorem greedyExpectedUnmatched_union {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S₁ S₂ : Finset V)
    (hdisj : Disjoint S₁ S₂)
    (hno : ∀ e ∈ availEdges G (S₁ ∪ S₂), e ∈ availEdges G S₁ ∨ e ∈ availEdges G S₂) :
    greedyExpectedUnmatched G (S₁ ∪ S₂) =
      greedyExpectedUnmatched G S₁ + greedyExpectedUnmatched G S₂ := by
  unfold greedyExpectedUnmatched
  rw [greedyMatchingPMF_union G (S₁.card + S₂.card) S₁ S₂ le_rfl hdisj hno, pmfExpect_bind]
  have h1 :
      ∑ M₁ : Finset (Sym2 V),
          (greedyMatchingPMF G S₁ M₁).toReal *
            pmfExpect ((greedyMatchingPMF G S₂).map fun M₂ ↦ M₁ ∪ M₂)
              (fun M ↦ (((S₁ ∪ S₂) \ M.biUnion Sym2.toFinset).card : ℝ)) =
        ∑ M₁ : Finset (Sym2 V),
          (greedyMatchingPMF G S₁ M₁).toReal *
            (((S₁ \ M₁.biUnion Sym2.toFinset).card : ℝ) + greedyExpectedUnmatched G S₂) := by
    refine Finset.sum_congr rfl fun M₁ _ ↦ ?_
    by_cases hM₁ : M₁ ∈ (greedyMatchingPMF G S₁).support
    · have hsub₁ := biUnion_subset_of_mem_support hM₁
      rw [pmfExpect_map]
      have h2 :
          pmfExpect (greedyMatchingPMF G S₂)
              (fun M₂ ↦ (((S₁ ∪ S₂) \ (M₁ ∪ M₂).biUnion Sym2.toFinset).card : ℝ)) =
            pmfExpect (greedyMatchingPMF G S₂)
              (fun M₂ ↦ ((S₁ \ M₁.biUnion Sym2.toFinset).card : ℝ) +
                ((S₂ \ M₂.biUnion Sym2.toFinset).card : ℝ)) := by
        unfold pmfExpect
        refine Finset.sum_congr rfl fun M₂ _ ↦ ?_
        by_cases hM₂ : M₂ ∈ (greedyMatchingPMF G S₂).support
        · have hsub₂ := biUnion_subset_of_mem_support hM₂
          have hbi : (M₁ ∪ M₂).biUnion Sym2.toFinset =
              M₁.biUnion Sym2.toFinset ∪ M₂.biUnion Sym2.toFinset :=
            Finset.union_biUnion
          have hcard :
              ((S₁ ∪ S₂) \ (M₁ ∪ M₂).biUnion Sym2.toFinset).card =
                (S₁ \ M₁.biUnion Sym2.toFinset).card + (S₂ \ M₂.biUnion Sym2.toFinset).card := by
            rw [hbi, ← Finset.card_union_of_disjoint
              ((hdisj.mono_left Finset.sdiff_subset).mono_right Finset.sdiff_subset)]
            congr 1
            ext v
            simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨hv₁ | hv₂, hnv⟩
              · exact Or.inl ⟨hv₁, fun h ↦ hnv (Or.inl h)⟩
              · exact Or.inr ⟨hv₂, fun h ↦ hnv (Or.inr h)⟩
            · rintro (⟨hv₁, hnv₁⟩ | ⟨hv₂, hnv₂⟩)
              · refine ⟨Or.inl hv₁, fun h ↦ ?_⟩
                rcases h with h | h
                · exact hnv₁ h
                · exact Finset.disjoint_left.mp hdisj hv₁ (hsub₂ h)
              · refine ⟨Or.inr hv₂, fun h ↦ ?_⟩
                rcases h with h | h
                · exact Finset.disjoint_right.mp hdisj hv₂ (hsub₁ h)
                · exact hnv₂ h
          dsimp only
          rw [hcard, Nat.cast_add]
        · have hp0 : greedyMatchingPMF G S₂ M₂ = 0 :=
            (PMF.apply_eq_zero_iff (greedyMatchingPMF G S₂) M₂).mpr hM₂
          simp [hp0]
      rw [h2, pmfExpect_add, pmfExpect_const]
      rfl
    · have hp0 : greedyMatchingPMF G S₁ M₁ = 0 :=
        (PMF.apply_eq_zero_iff (greedyMatchingPMF G S₁) M₁).mpr hM₁
      simp [hp0]
  rw [h1]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hconst :
      ∑ M₁ : Finset (Sym2 V), (greedyMatchingPMF G S₁ M₁).toReal * greedyExpectedUnmatched G S₂ =
        greedyExpectedUnmatched G S₂ :=
    pmfExpect_const (greedyMatchingPMF G S₁) (greedyExpectedUnmatched G S₂)
  rw [hconst]
  rfl

theorem greedyAllMatchedProb_union {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S₁ S₂ : Finset V)
    (hdisj : Disjoint S₁ S₂)
    (hno : ∀ e ∈ availEdges G (S₁ ∪ S₂), e ∈ availEdges G S₁ ∨ e ∈ availEdges G S₂) :
    greedyAllMatchedProb G (S₁ ∪ S₂) =
      greedyAllMatchedProb G S₁ * greedyAllMatchedProb G S₂ := by
  unfold greedyAllMatchedProb
  rw [greedyMatchingPMF_union G (S₁.card + S₂.card) S₁ S₂ le_rfl hdisj hno, pmfExpect_bind]
  have h1 :
      ∑ M₁ : Finset (Sym2 V),
          (greedyMatchingPMF G S₁ M₁).toReal *
            pmfExpect ((greedyMatchingPMF G S₂).map fun M₂ ↦ M₁ ∪ M₂)
              (fun M ↦ if S₁ ∪ S₂ ⊆ M.biUnion Sym2.toFinset then 1 else 0) =
        ∑ M₁ : Finset (Sym2 V),
          (greedyMatchingPMF G S₁ M₁).toReal *
            ((if S₁ ⊆ M₁.biUnion Sym2.toFinset then (1 : ℝ) else 0) *
              greedyAllMatchedProb G S₂) := by
    refine Finset.sum_congr rfl fun M₁ _ ↦ ?_
    by_cases hM₁ : M₁ ∈ (greedyMatchingPMF G S₁).support
    · have hsub₁ := biUnion_subset_of_mem_support hM₁
      rw [pmfExpect_map]
      have h2 :
          pmfExpect (greedyMatchingPMF G S₂)
              (fun M₂ ↦ if S₁ ∪ S₂ ⊆ (M₁ ∪ M₂).biUnion Sym2.toFinset then (1 : ℝ) else 0) =
            (if S₁ ⊆ M₁.biUnion Sym2.toFinset then (1 : ℝ) else 0) *
              greedyAllMatchedProb G S₂ := by
        unfold greedyAllMatchedProb pmfExpect
        conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun M₂ _ ↦ ?_
        by_cases hM₂ : M₂ ∈ (greedyMatchingPMF G S₂).support
        · have hsub₂ := biUnion_subset_of_mem_support hM₂
          have hbi : (M₁ ∪ M₂).biUnion Sym2.toFinset =
              M₁.biUnion Sym2.toFinset ∪ M₂.biUnion Sym2.toFinset :=
            Finset.union_biUnion
          have hiff : S₁ ∪ S₂ ⊆ (M₁ ∪ M₂).biUnion Sym2.toFinset ↔
              (S₁ ⊆ M₁.biUnion Sym2.toFinset ∧ S₂ ⊆ M₂.biUnion Sym2.toFinset) := by
            rw [hbi, Finset.union_subset_iff]
            constructor
            · rintro ⟨hs₁, hs₂⟩
              refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
              · rcases Finset.mem_union.mp (hs₁ hv) with h | h
                · exact h
                · exact absurd (hsub₂ h) (Finset.disjoint_left.mp hdisj hv)
              · rcases Finset.mem_union.mp (hs₂ hv) with h | h
                · exact absurd (hsub₁ h) (Finset.disjoint_right.mp hdisj hv)
                · exact h
            · rintro ⟨hs₁, hs₂⟩
              exact ⟨hs₁.trans Finset.subset_union_left, hs₂.trans Finset.subset_union_right⟩
          dsimp only
          by_cases hs₁ : S₁ ⊆ M₁.biUnion Sym2.toFinset <;>
            by_cases hs₂ : S₂ ⊆ M₂.biUnion Sym2.toFinset <;>
            simp [hiff, hs₁, hs₂]
        · have hp0 : greedyMatchingPMF G S₂ M₂ = 0 :=
            (PMF.apply_eq_zero_iff (greedyMatchingPMF G S₂) M₂).mpr hM₂
          simp [hp0]
      rw [h2]
    · have hp0 : greedyMatchingPMF G S₁ M₁ = 0 :=
        (PMF.apply_eq_zero_iff (greedyMatchingPMF G S₁) M₁).mpr hM₁
      simp [hp0]
  rw [h1]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  rfl

theorem greedyExpectedUnmatched_eq_sum_vertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    greedyExpectedUnmatched G S = ∑ v ∈ S, greedyVertexUnmatchedProb G S v := by
  unfold greedyExpectedUnmatched greedyVertexUnmatchedProb pmfExpect
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  have hfilt : S.filter (fun v ↦ v ∉ M.biUnion Sym2.toFinset) = S \ M.biUnion Sym2.toFinset := by
    ext v
    simp [Finset.mem_sdiff]
  have hsum :
      ∑ v ∈ S, (if v ∉ M.biUnion Sym2.toFinset then (1 : ℝ) else 0) =
        ((S \ M.biUnion Sym2.toFinset).card : ℝ) := by
    rw [Finset.sum_boole, hfilt]
  exact hsum.symm

end GreedyProcess

end Papers.arxiv_2411_09716
