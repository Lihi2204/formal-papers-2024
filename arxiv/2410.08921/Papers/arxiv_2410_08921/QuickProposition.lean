module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, Bjarne Schülke, Shuaichao Wang,
   Haotian Yang, Yixiao Zhang, "Separating hypergraph Turán densities", arXiv:2410.08921,
   https://arxiv.org/abs/2410.08921, DOI: https://doi.org/10.1112/blms.70195. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08921.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Quick Refutation of Erdős's Question and Crossing-Edge Partition Lemma

This module formalizes the quick matching argument separating `ex(n, K_4^{(3)})` from
`ex(n, K_5^{(3)-})` and the random disjoint equal-part partition lemma bounding crossing
hyperedges in `F`-free `k`-uniform hypergraphs, under standard Lean axioms:

1. **Five-uniform matching bound and Erdős's question**: every `5`-subset of a `K_4^{(3)}`-free
   `3`-graph misses at least `3` triples (`three_le_card_missing_of_not_embeds_complete_four`),
   yielding `ex(n, K_4^{(3)}) + ⌊n / 5⌋ ≤ ex(n, K_5^{(3)-})`
   (`singleTuranNumber_complete_four_add_div_five_le`) and refuting Erdős's equality question
   (`singleTuranNumber_complete_four_lt_completeMinusEdge_five`,
   `not_forall_singleTuranNumber_completeMinusEdge_eq`).
2. **Crossing-edge averaging and partition lemma**: `crossingEdges`, exact complete crossing count
   `card_crossingEdges_complete`, finite permutation-averaging bound
   `exists_crossing_partition_card_mul_choose_le`, asymptotic partition bounds
   `exists_crossing_partition_of_two_le` (`2 ≤ k`) and `regularity_partition` (`3 ≤ k`), and the
   prime-`n` divisibility obstruction `not_exists_exact_div_partition_for_all_large_n`.

## Main declarations

- `Papers.arxiv_2410_08921.three_le_card_missing_of_not_embeds_complete_four`
- `Papers.arxiv_2410_08921.singleTuranNumber_complete_four_add_div_five_le`
- `Papers.arxiv_2410_08921.singleTuranNumber_complete_four_lt_completeMinusEdge_five`
- `Papers.arxiv_2410_08921.not_forall_singleTuranNumber_completeMinusEdge_eq`
- `Papers.arxiv_2410_08921.crossingEdges`, `card_crossingEdges_complete`
- `Papers.arxiv_2410_08921.exists_crossing_partition_card_mul_choose_le`
- `Papers.arxiv_2410_08921.exists_crossing_partition_of_two_le`, `regularity_partition`
- `Papers.arxiv_2410_08921.not_exists_exact_div_partition_for_all_large_n`,
  `counterexample_regularity_partition`, `not_regularity_partition_as_stated`

## Source correspondence

- `main.tex` (`arXiv:2410.08921`):
  - Question 1.2:
    `singleTuranNumber_complete_four_lt_completeMinusEdge_five`,
    `not_forall_singleTuranNumber_completeMinusEdge_eq`.
  - Proposition 2.1:
    `three_le_card_missing_of_not_embeds_complete_four`,
    `singleTuranNumber_complete_four_add_div_five_le`.
  - Lemma 2.2: `crossingEdges`,
    `exists_crossing_partition_card_mul_choose_le`, `exists_crossing_partition_of_two_le`,
    `regularity_partition`.

## Formalization Notes

- In Lemma 2.2 (`main.tex`, lines 639–646), writing literal exact real division `|U_i| = n / t_0`
  cannot hold for all `n ≥ N_0` with bounded `t_0 ≤ T_0` when `n` is a prime exceeding
  `max N_0 T_0`, as verified in `not_exists_exact_div_partition_for_all_large_n`. Interpreting part
  sizes via integer floor division `#(U i) = n / t₀` (`⌊n / t₀⌋`) with `1 ≤ t₀ ≤ T₀` and
  `1 ≤ n / t₀` makes both `(singleTuranDensity F + ε) * ((n / t₀ : ℕ) : ℝ) ^ k` and
  `(singleTuranDensity F + ε) * ((n : ℝ) / (t₀ : ℝ)) ^ k` hold unconditionally.
-/

public section

open Finset Filter Topology TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2410_08921

/-! ### Five-uniform matching bound and Erdős's question -/

section QuickMatching

private lemma one_le_card_missing_of_not_embeds_complete_four {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : ¬ (complete 3 (Fin 4)).Embeds H)
    {t : Finset V} (ht : t.card = 4) :
    1 ≤ #(t.powersetCard 3 \ H.edges) := by
  by_contra hlt
  have hzero : #(t.powersetCard 3 \ H.edges) = 0 := by omega
  have hsub : t.powersetCard 3 ⊆ H.edges := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hzero)
  let φ : Fin 4 ≃ ↥t := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, ht])).symm
  let g : Fin 4 → V := fun i ↦ (φ i).1
  have hginj : Function.Injective g := Subtype.val_injective.comp φ.injective
  refine hfree (embeds_iff.mpr ⟨g, isEmbed_iff.mpr ⟨hginj, isHom_iff.mpr fun e he ↦ ?_⟩⟩)
  refine hsub (mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩)
  · rcases mem_image.mp hx with ⟨i, _, rfl⟩
    exact (φ i).2
  · rw [card_image_of_injective _ hginj]
    exact mem_edges_complete.mp he

private lemma card_four_supersets_in_five {V : Type*} [DecidableEq V]
    {f e : Finset V} (hf : f.card = 5) (hef : e ⊆ f) (he : e.card = 3) :
    #((f.powersetCard 4).filter (e ⊆ ·)) = 2 := by
  have hdiff : (f \ e).card = 2 := by rw [card_sdiff_of_subset hef, hf, he]
  rw [← hdiff]
  refine (card_bij (fun x hx ↦ insert x e) ?_ ?_ ?_).symm
  · intro x hx
    rcases mem_sdiff.mp hx with ⟨hxf, hxne⟩
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hxf, hef⟩, ?_⟩,
      subset_insert x e⟩
    rw [card_insert_of_notMem hxne, he]
  · intro x₁ hx₁ x₂ hx₂ hEq
    have hx₁ne : x₁ ∉ e := (mem_sdiff.mp hx₁).2
    have hx₂ne : x₂ ∉ e := (mem_sdiff.mp hx₂).2
    have hmem : x₁ ∈ insert x₂ e := hEq ▸ mem_insert_self x₁ e
    rcases mem_insert.mp hmem with rfl | hmem'
    · rfl
    · exact absurd hmem' hx₁ne
  · intro t ht
    rcases mem_filter.mp ht with ⟨ht4, het⟩
    rcases mem_powersetCard.mp ht4 with ⟨htf, htcard⟩
    have htdiff : (t \ e).card = 1 := by rw [card_sdiff_of_subset het, htcard, he]
    rcases card_eq_one.mp htdiff with ⟨x, hx⟩
    have hxt : x ∈ t \ e := by rw [hx]; exact mem_singleton_self x
    rcases mem_sdiff.mp hxt with ⟨hxt', hxne⟩
    refine ⟨x, mem_sdiff.mpr ⟨htf hxt', hxne⟩, ?_⟩
    have hunion : t \ e ∪ e = t := sdiff_union_of_subset het
    rw [hx, singleton_union] at hunion
    exact hunion

/-- In any `K_4^{(3)}`-free `3`-uniform hypergraph `H`, every `5`-element vertex set misses at
least `3` triples. -/
theorem three_le_card_missing_of_not_embeds_complete_four {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : ¬ (complete 3 (Fin 4)).Embeds H)
    {f : Finset V} (hf : f.card = 5) :
    3 ≤ #(f.powersetCard 3 \ H.edges) := by
  let M : Finset (Finset V) := f.powersetCard 3 \ H.edges
  let Q : Finset (Finset V) := f.powersetCard 4
  have hQcard : Q.card = 5 := by rw [card_powersetCard, hf]; decide
  have hlow : 5 ≤ ∑ t ∈ Q, #(M.filter (· ⊆ t)) := by
    calc 5 = ∑ _t ∈ Q, 1 := by rw [sum_const, hQcard, smul_eq_mul, mul_one]
      _ ≤ ∑ t ∈ Q, #(M.filter (· ⊆ t)) := by
          refine sum_le_sum fun t ht ↦ ?_
          rcases mem_powersetCard.mp ht with ⟨htf, ht4⟩
          have hEq : M.filter (· ⊆ t) = t.powersetCard 3 \ H.edges := by
            have hM : M = f.powersetCard 3 \ H.edges := rfl
            rw [hM]
            ext e
            simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_powersetCard]
            exact ⟨fun ⟨⟨⟨_, he3⟩, heH⟩, het⟩ ↦ ⟨⟨het, he3⟩, heH⟩,
              fun ⟨⟨het, he3⟩, heH⟩ ↦ ⟨⟨⟨het.trans htf, he3⟩, heH⟩, het⟩⟩
          rw [hEq]
          exact one_le_card_missing_of_not_embeds_complete_four hfree ht4
  have hswap : ∑ t ∈ Q, #(M.filter (· ⊆ t)) = ∑ e ∈ M, #(Q.filter (e ⊆ ·)) := by
    simp only [card_filter]
    exact sum_comm
  have hhigh : ∑ e ∈ M, #(Q.filter (e ⊆ ·)) = 2 * #M := by
    have hterm : ∀ e ∈ M, #(Q.filter (e ⊆ ·)) = 2 := by
      intro e he
      rcases mem_powersetCard.mp (mem_sdiff.mp he).1 with ⟨hef, he3⟩
      exact card_four_supersets_in_five hf hef he3
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul, mul_comm]
  change 3 ≤ #M
  omega

private lemma not_embeds_complete_four_empty (n : ℕ) :
    ¬ (complete 3 (Fin 4)).Embeds (empty 3 (Fin n)) := by
  intro hemb
  rcases embeds_iff.mp hemb with ⟨g, hg⟩
  rcases isEmbed_iff.mp hg with ⟨_, hghom⟩
  have he : ({0, 1, 2} : Finset (Fin 4)) ∈ (complete 3 (Fin 4)).edges := by
    rw [mem_edges_complete]; decide
  have hmem := (isHom_iff.mp hghom) _ he
  rw [edges_empty] at hmem
  exact notMem_empty _ hmem

/-- Proposition 2.1: for every `n : ℕ`, adding one missing triple inside
each block of a maximum `5`-uniform matching on `Fin n` yields
`ex(n, K_4^{(3)}) + n / 5 ≤ ex(n, K_5^{(3)-})`. -/
theorem singleTuranNumber_complete_four_add_div_five_le (n : ℕ) :
    singleTuranNumber (complete 3 (Fin 4)) n + n / 5 ≤
      singleTuranNumber (completeMinusEdge 3 5) n := by
  classical
  rcases exists_not_embeds_card_edges_eq_singleTuranNumber (not_embeds_complete_four_empty n) with
    ⟨H, hHfree, hHcard⟩
  let B : Fin (n / 5) → Finset (Fin n) := fun r ↦
    (univ : Finset (Fin 5)).image fun j ↦ ⟨5 * r.val + j.val, by omega⟩
  have hBcard : ∀ r : Fin (n / 5), #(B r) = 5 := fun r ↦ by
    have hinj : Function.Injective (fun j : Fin 5 ↦ (⟨5 * r.val + j.val, by omega⟩ : Fin n)) :=
      fun j₁ j₂ hEq ↦ Fin.ext (by have := Fin.mk.inj hEq; omega)
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hBdisj : ∀ {r₁ r₂ : Fin (n / 5)}, r₁ ≠ r₂ → Disjoint (B r₁) (B r₂) := by
    intro r₁ r₂ hne
    rw [disjoint_left]
    intro v hv₁ hv₂
    rcases mem_image.mp hv₁ with ⟨j₁, _, hj₁⟩
    rcases mem_image.mp hv₂ with ⟨j₂, _, hj₂⟩
    apply hne; ext
    have hvEq : 5 * r₁.val + j₁.val = 5 * r₂.val + j₂.val := by
      have := congrArg Fin.val (hj₁.trans hj₂.symm)
      simpa using this
    omega
  have hBmiss : ∀ r : Fin (n / 5), ((B r).powersetCard 3 \ H.edges).Nonempty := fun r ↦ by
    have h3 := three_le_card_missing_of_not_embeds_complete_four hHfree (hBcard r)
    exact card_pos.mp (by omega)
  let eAdd : Fin (n / 5) → Finset (Fin n) := fun r ↦ (hBmiss r).choose
  have heAdd_mem : ∀ r : Fin (n / 5), eAdd r ∈ (B r).powersetCard 3 \ H.edges :=
    fun r ↦ (hBmiss r).choose_spec
  have heAdd_sub : ∀ r : Fin (n / 5), eAdd r ⊆ B r :=
    fun r ↦ (mem_powersetCard.mp (mem_sdiff.mp (heAdd_mem r)).1).1
  have heAdd_card : ∀ r : Fin (n / 5), #(eAdd r) = 3 :=
    fun r ↦ (mem_powersetCard.mp (mem_sdiff.mp (heAdd_mem r)).1).2
  have heAdd_notMem : ∀ r : Fin (n / 5), eAdd r ∉ H.edges :=
    fun r ↦ (mem_sdiff.mp (heAdd_mem r)).2
  have heAdd_disj : ∀ {r₁ r₂ : Fin (n / 5)}, r₁ ≠ r₂ → Disjoint (eAdd r₁) (eAdd r₂) :=
    fun hne ↦ Disjoint.mono (heAdd_sub _) (heAdd_sub _) (hBdisj hne)
  have heAdd_inj : Function.Injective eAdd := by
    intro r₁ r₂ hEq
    by_contra hne
    have hdisj := heAdd_disj hne
    rw [hEq, disjoint_self] at hdisj
    have hc := heAdd_card r₂
    rw [hdisj, bot_eq_empty, card_empty] at hc
    omega
  let A : Finset (Finset (Fin n)) := univ.image eAdd
  have hAcard : #A = n / 5 := by
    rw [card_image_of_injective _ heAdd_inj, card_univ, Fintype.card_fin]
  have hdisjHA : Disjoint H.edges A := by
    rw [disjoint_right]
    intro e heA heH
    rcases mem_image.mp heA with ⟨r, _, rfl⟩
    exact heAdd_notMem r heH
  let Hplus : UniformHypergraph 3 (Fin n) :=
    { edges := H.edges ∪ A
      edge_card := fun e he ↦ by
        rcases mem_union.mp he with heH | heA
        · exact H.edge_card e heH
        · rcases mem_image.mp heA with ⟨r, _, rfl⟩
          exact heAdd_card r }
  have hHplus_card : #Hplus.edges = singleTuranNumber (complete 3 (Fin 4)) n + n / 5 := by
    change #(H.edges ∪ A) = _
    rw [card_union_of_disjoint hdisjHA, hHcard, hAcard]
  have hHplus_free : ¬ (completeMinusEdge 3 5).Embeds Hplus := by
    refine not_embeds_completeMinusEdge_of_miss_two fun S hS ↦ ?_
    by_contra hlt
    have hle1 : #(S.powersetCard 3 \ Hplus.edges) ≤ 1 := by omega
    have hmissH : 3 ≤ #(S.powersetCard 3 \ H.edges) :=
      three_le_card_missing_of_not_embeds_complete_four hHfree hS
    have hsub : S.powersetCard 3 \ H.edges ⊆
        (S.powersetCard 3 \ Hplus.edges) ∪ (S.powersetCard 3 ∩ A) := by
      intro e he
      rcases mem_sdiff.mp he with ⟨heS, heH⟩
      by_cases heA : e ∈ A
      · exact mem_union_right _ (mem_inter.mpr ⟨heS, heA⟩)
      · refine mem_union_left _ (mem_sdiff.mpr ⟨heS, ?_⟩)
        intro heHp
        rcases mem_union.mp heHp with heH' | heA'
        · exact heH heH'
        · exact heA heA'
    have hcard_union : 3 ≤ #(S.powersetCard 3 \ Hplus.edges) + #(S.powersetCard 3 ∩ A) :=
      hmissH.trans ((card_le_card hsub).trans (card_union_le _ _))
    have hge2 : 1 < #(S.powersetCard 3 ∩ A) := by omega
    rcases one_lt_card.mp hge2 with ⟨e₁, he₁, e₂, he₂, hne⟩
    rcases mem_image.mp (mem_inter.mp he₁).2 with ⟨r₁, _, rfl⟩
    rcases mem_image.mp (mem_inter.mp he₂).2 with ⟨r₂, _, rfl⟩
    have hrne : r₁ ≠ r₂ := fun hEq ↦ hne (congrArg eAdd hEq)
    have he₁S : eAdd r₁ ⊆ S := (mem_powersetCard.mp (mem_inter.mp he₁).1).1
    have he₂S : eAdd r₂ ⊆ S := (mem_powersetCard.mp (mem_inter.mp he₂).1).1
    have hunion_le : #(eAdd r₁ ∪ eAdd r₂) ≤ #S := card_le_card (union_subset he₁S he₂S)
    rw [card_union_of_disjoint (heAdd_disj hrne), heAdd_card r₁, heAdd_card r₂, hS] at hunion_le
    omega
  rw [← hHplus_card]
  exact card_edges_le_singleTuranNumber hHplus_free

/-- For every `n ≥ 5`, `ex(n, K_4^{(3)}) < ex(n, K_5^{(3)-})`, refuting Erdős's equality question at
`ℓ = 4`. -/
theorem singleTuranNumber_complete_four_lt_completeMinusEdge_five {n : ℕ} (hn : 5 ≤ n) :
    singleTuranNumber (complete 3 (Fin 4)) n <
      singleTuranNumber (completeMinusEdge 3 5) n := by
  have hle := singleTuranNumber_complete_four_add_div_five_le n
  omega

/-- Negative answer to Erdős's question: it is false that `ex(n, K_{ℓ+1}^{(3)-}) = ex(n, K_ℓ^{(3)})`
for all `ℓ ≥ 4` and all `n`. -/
theorem not_forall_singleTuranNumber_completeMinusEdge_eq :
    ¬ ∀ ℓ ≥ 4, ∀ n : ℕ,
      singleTuranNumber (completeMinusEdge 3 (ℓ + 1)) n =
        singleTuranNumber (complete 3 (Fin ℓ)) n := by
  intro hall
  have hEq : singleTuranNumber (completeMinusEdge 3 5) 5 =
      singleTuranNumber (complete 3 (Fin 4)) 5 := hall 4 (le_refl 4) 5
  exact absurd hEq.symm
    (ne_of_lt (singleTuranNumber_complete_four_lt_completeMinusEdge_five (le_refl 5)))

end QuickMatching

/-! ### Crossing edges and random equal-part partition lemma -/

section CrossingPartition

/-- The set of hyperedges of `H` intersecting each vertex set `U i` (`i : Fin k`) in exactly one
vertex. -/
def crossingEdges {k : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph k V) (U : Fin k → Finset V) : Finset (Finset V) :=
  H.edges.filter fun e ↦ ∀ i : Fin k, #(e ∩ U i) = 1

/-- Definitional unfolding of `crossingEdges H U`. -/
lemma crossingEdges_def {k : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph k V) (U : Fin k → Finset V) :
    crossingEdges H U = H.edges.filter fun e ↦ ∀ i : Fin k, #(e ∩ U i) = 1 := by rfl

/-- Membership characterization for `crossingEdges H U`. -/
@[simp, grind =] lemma mem_crossingEdges_iff {k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} {U : Fin k → Finset V} {e : Finset V} :
    e ∈ crossingEdges H U ↔ e ∈ H.edges ∧ ∀ i : Fin k, #(e ∩ U i) = 1 := by
  rw [crossingEdges_def, mem_filter]

/-- When `U : Fin k → Finset V` are pairwise disjoint, the number of `k`-subsets of `V` crossing
every `U i` in exactly one vertex equals `∏ i : Fin k, #(U i)`. -/
theorem card_crossingEdges_complete {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {U : Fin k → Finset V} (hdisj : (Set.univ : Set (Fin k)).PairwiseDisjoint U) :
    #(crossingEdges (complete k V) U) = ∏ i : Fin k, #(U i) := by
  classical
  have hprod : Fintype.card ((i : Fin k) → ↥(U i)) = ∏ i : Fin k, #(U i) := by
    rw [Fintype.card_pi]
    exact prod_congr rfl fun i _ ↦ Fintype.card_coe (U i)
  rw [← hprod, ← card_univ]
  refine (card_bij (fun (g : (i : Fin k) → ↥(U i)) _ ↦ univ.image fun i ↦ (g i).1) ?_ ?_ ?_).symm
  · intro g _
    have hginj : Function.Injective (fun i : Fin k ↦ (g i).1) := by
      intro i₁ i₂ hEq
      dsimp only at hEq
      by_contra hne
      have hmem : (g i₁).1 ∈ U i₂ := by rw [hEq]; exact (g i₂).2
      exact Finset.disjoint_left.mp (hdisj (Set.mem_univ i₁) (Set.mem_univ i₂) hne)
        (g i₁).2 hmem
    refine mem_crossingEdges_iff.mpr ⟨mem_edges_complete.mpr ?_, fun i ↦ ?_⟩
    · rw [card_image_of_injective _ hginj, card_univ, Fintype.card_fin]
    · have hinter : (univ.image fun j : Fin k ↦ (g j).1) ∩ U i = {(g i).1} := by
        ext x
        simp only [mem_inter, mem_image, mem_univ, true_and, mem_singleton]
        refine ⟨?_, fun hx ↦ ⟨⟨i, hx.symm⟩, hx ▸ (g i).2⟩⟩
        rintro ⟨⟨j, rfl⟩, hxi⟩
        by_cases hji : j = i
        · subst hji; rfl
        · exact False.elim (Finset.disjoint_left.mp
            (hdisj (Set.mem_univ j) (Set.mem_univ i) hji) (g j).2 hxi)
      rw [hinter, card_singleton]
  · intro g₁ _ g₂ _ hEq
    funext i
    apply Subtype.ext
    have hmem : (g₁ i).1 ∈ (univ.image fun j : Fin k ↦ (g₂ j).1) :=
      hEq ▸ mem_image_of_mem _ (mem_univ i)
    rcases mem_image.mp hmem with ⟨j, _, hjEq⟩
    by_cases hji : j = i
    · subst hji; exact hjEq.symm
    · exact False.elim (Finset.disjoint_left.mp
        (hdisj (Set.mem_univ j) (Set.mem_univ i) hji) (g₂ j).2 (hjEq ▸ (g₁ i).2))
  · intro e he
    rcases mem_crossingEdges_iff.mp he with ⟨hek, hcross⟩
    have hecard : e.card = k := mem_edges_complete.mp hek
    have hex : ∀ i : Fin k, ∃ x, x ∈ e ∩ U i := fun i ↦ card_pos.mp (by rw [hcross i]; omega)
    let g : (i : Fin k) → ↥(U i) := fun i ↦ ⟨(hex i).choose, (mem_inter.mp (hex i).choose_spec).2⟩
    have hginj : Function.Injective (fun i : Fin k ↦ (g i).1) := by
      intro i₁ i₂ hEq
      dsimp only at hEq
      by_contra hne
      have hmem : (g i₁).1 ∈ U i₂ := by rw [hEq]; exact (g i₂).2
      exact Finset.disjoint_left.mp (hdisj (Set.mem_univ i₁) (Set.mem_univ i₂) hne)
        (g i₁).2 hmem
    refine ⟨g, mem_univ g, ?_⟩
    refine eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · rcases mem_image.mp hx with ⟨i, _, rfl⟩
      exact (mem_inter.mp (hex i).choose_spec).1
    · rw [hecard, card_image_of_injective _ hginj, card_univ, Fintype.card_fin]

private lemma exists_perm_image_eq {k n : ℕ} {e₁ e₂ : Finset (Fin n)}
    (he₁ : e₁.card = k) (he₂ : e₂.card = k) :
    ∃ τ : Equiv.Perm (Fin n), e₁.image τ = e₂ := by
  classical
  have hc₁ : (univ \ e₁ : Finset (Fin n)).card = n - k := by
    rw [card_sdiff_of_subset (subset_univ e₁), card_univ, Fintype.card_fin, he₁]
  have hc₂ : (univ \ e₂ : Finset (Fin n)).card = n - k := by
    rw [card_sdiff_of_subset (subset_univ e₂), card_univ, Fintype.card_fin, he₂]
  let f₁ : ↥e₁ ≃ ↥e₂ :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, he₁])).trans
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, he₂])).symm
  let f₂ : ↥(univ \ e₁ : Finset (Fin n)) ≃ ↥(univ \ e₂ : Finset (Fin n)) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hc₁])).trans
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hc₂])).symm
  let s₁ : ↥e₁ ⊕ ↥(univ \ e₁ : Finset (Fin n)) ≃ Fin n :=
    (Equiv.sumCongr (Equiv.refl _)
      (Equiv.subtypeEquiv (Equiv.refl _) fun i ↦ by simp)).trans
      (Equiv.Set.sumCompl (e₁ : Set (Fin n)))
  let s₂ : ↥e₂ ⊕ ↥(univ \ e₂ : Finset (Fin n)) ≃ Fin n :=
    (Equiv.sumCongr (Equiv.refl _)
      (Equiv.subtypeEquiv (Equiv.refl _) fun i ↦ by simp)).trans
      (Equiv.Set.sumCompl (e₂ : Set (Fin n)))
  let τ : Equiv.Perm (Fin n) := s₁.symm.trans ((Equiv.sumCongr f₁ f₂).trans s₂)
  refine ⟨τ, ?_⟩
  ext y
  simp only [mem_image]
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    have h1 : s₁.symm x = Sum.inl ⟨x, hx⟩ := s₁.symm_apply_eq.mpr rfl
    change s₂ ((Equiv.sumCongr f₁ f₂) (s₁.symm x)) ∈ e₂
    rw [h1]
    exact (f₁ ⟨x, hx⟩).2
  · refine ⟨(f₁.symm ⟨y, hy⟩).1, (f₁.symm ⟨y, hy⟩).2, ?_⟩
    have h1 : s₁.symm (f₁.symm ⟨y, hy⟩).1 = Sum.inl (f₁.symm ⟨y, hy⟩) :=
      s₁.symm_apply_eq.mpr rfl
    change s₂ ((Equiv.sumCongr f₁ f₂) (s₁.symm (f₁.symm ⟨y, hy⟩).1)) = y
    rw [h1]
    exact congrArg Subtype.val (f₁.apply_symm_apply ⟨y, hy⟩)

/-- Finite averaging bound for crossing hyperedges: for `1 ≤ s` and `k * s ≤ n`, any `k`-uniform
hypergraph `H` on `Fin n` admits `k` pairwise disjoint vertex subsets `U i` of size `s` satisfying
`#(crossingEdges H U) * n.choose k ≤ #H.edges * s ^ k`. -/
theorem exists_crossing_partition_card_mul_choose_le {k s n : ℕ}
    (hs : 1 ≤ s) (hks : k * s ≤ n) (H : UniformHypergraph k (Fin n)) :
    ∃ U : Fin k → Finset (Fin n),
      (Set.univ : Set (Fin k)).PairwiseDisjoint U ∧
      (∀ i : Fin k, #(U i) = s) ∧
      #(crossingEdges H U) * n.choose k ≤ #H.edges * s ^ k := by
  classical
  have idx_lt : ∀ (i : Fin k) (j : Fin s), i.val * s + j.val < n := fun i j ↦ by
    have h1 : i.val * s + j.val < (i.val + 1) * s := by
      rw [Nat.add_one_mul]
      exact Nat.add_lt_add_left j.isLt (i.val * s)
    exact lt_of_lt_of_le h1 ((Nat.mul_le_mul_right s i.isLt).trans hks)
  let B₀ : Fin k → Finset (Fin n) := fun i ↦
    (univ : Finset (Fin s)).image fun j ↦ ⟨i.val * s + j.val, idx_lt i j⟩
  have hB₀card : ∀ i : Fin k, #(B₀ i) = s := fun i ↦ by
    have hinj : Function.Injective (fun j : Fin s ↦ (⟨i.val * s + j.val, idx_lt i j⟩ : Fin n)) :=
      fun j₁ j₂ hEq ↦ Fin.ext (by have := Fin.mk.inj hEq; omega)
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hB₀disj : (Set.univ : Set (Fin k)).PairwiseDisjoint B₀ := by
    intro i₁ _ i₂ _ hne
    change Disjoint (B₀ i₁) (B₀ i₂)
    rw [disjoint_left]
    intro v hv₁ hv₂
    rcases mem_image.mp hv₁ with ⟨j₁, _, hj₁⟩
    rcases mem_image.mp hv₂ with ⟨j₂, _, hj₂⟩
    apply hne; ext
    have hvEq : i₁.val * s + j₁.val = i₂.val * s + j₂.val := by
      have := congrArg Fin.val (hj₁.trans hj₂.symm)
      simpa using this
    have hdiv₁ : (i₁.val * s + j₁.val) / s = i₁.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt j₁.isLt, add_zero]
    have hdiv₂ : (i₂.val * s + j₂.val) / s = i₂.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt j₂.isLt, add_zero]
    rw [← hdiv₁, hvEq, hdiv₂]
  let U_perm : Equiv.Perm (Fin n) → Fin k → Finset (Fin n) :=
    fun σ i ↦ (B₀ i).image σ
  have hUcard : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin k), #(U_perm σ i) = s := fun σ i ↦ by
    rw [card_image_of_injective _ σ.injective, hB₀card i]
  have hUdisj : ∀ σ : Equiv.Perm (Fin n), (Set.univ : Set (Fin k)).PairwiseDisjoint (U_perm σ) := by
    intro σ i₁ hi₁ i₂ hi₂ hne
    change Disjoint ((B₀ i₁).image σ) ((B₀ i₂).image σ)
    rw [disjoint_left]
    intro v hv₁ hv₂
    rcases mem_image.mp hv₁ with ⟨x₁, hx₁, rfl⟩
    rcases mem_image.mp hv₂ with ⟨x₂, hx₂, hEq⟩
    have hxEq : x₁ = x₂ := σ.injective hEq.symm
    exact disjoint_left.mp (hB₀disj hi₁ hi₂ hne) hx₁ (hxEq ▸ hx₂)
  let C₀ : Finset (Finset (Fin n)) := crossingEdges (complete k (Fin n)) B₀
  have hC₀card : #C₀ = s ^ k := by
    rw [card_crossingEdges_complete hB₀disj]
    simp [hB₀card]
  have himg_inter : ∀ (σ : Equiv.Perm (Fin n)) (e : Finset (Fin n)) (i : Fin k),
      (e ∩ (B₀ i).image σ).image σ.symm = e.image σ.symm ∩ B₀ i := by
    intro σ e i
    ext x
    simp only [mem_image, mem_inter]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, ⟨hye, z, hz, rfl⟩, rfl⟩
      exact ⟨⟨σ z, hye, rfl⟩, by simpa using hz⟩
    · rintro ⟨⟨y, hye, rfl⟩, hxB⟩
      exact ⟨y, ⟨hye, σ.symm y, hxB, σ.apply_symm_apply y⟩, rfl⟩
  have hcross_iff : ∀ (σ : Equiv.Perm (Fin n)) {e : Finset (Fin n)} (he : e.card = k),
      (∀ i : Fin k, #(e ∩ U_perm σ i) = 1) ↔ e.image σ.symm ∈ C₀ := by
    intro σ e he
    rw [mem_crossingEdges_iff, mem_edges_complete, card_image_of_injective _ σ.symm.injective]
    refine ⟨fun h ↦ ⟨he, fun i ↦ ?_⟩, fun ⟨_, h⟩ i ↦ ?_⟩
    · rw [← himg_inter σ e i, card_image_of_injective _ σ.symm.injective]
      exact h i
    · have hc := h i
      rwa [← himg_inter σ e i, card_image_of_injective _ σ.symm.injective] at hc
  let N : Finset (Fin n) → ℕ := fun e ↦
    #(univ.filter fun σ : Equiv.Perm (Fin n) ↦ e.image σ.symm ∈ C₀)
  have hN_congr : ∀ {e₁ e₂ : Finset (Fin n)}, e₁.card = k → e₂.card = k → N e₁ = N e₂ := by
    intro e₁ e₂ he₁ he₂
    rcases exists_perm_image_eq he₂ he₁ with ⟨τ, hτ⟩
    refine card_bij (fun σ _ ↦ τ⁻¹ * σ) ?_ ?_ ?_
    · intro σ hσ
      have hmem := (mem_filter.mp hσ).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hEq : e₂.image (τ⁻¹ * σ).symm = e₁.image σ.symm := by
        rw [← hτ, Finset.image_image]
        ext x; simp [Equiv.Perm.mul_def, Equiv.Perm.inv_def]
      rwa [hEq]
    · intro σ₁ _ σ₂ _ hEq
      exact mul_left_cancel hEq
    · intro σ hσ
      have hmem := (mem_filter.mp hσ).2
      refine ⟨τ * σ, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
      have hEq : e₁.image (τ * σ).symm = e₂.image σ.symm := by
        rw [← hτ, Finset.image_image]
        ext x; simp [Equiv.Perm.mul_def]
      rwa [hEq]
  have hsum_all : ∑ e ∈ (univ : Finset (Fin n)).powersetCard k, N e =
      Fintype.card (Equiv.Perm (Fin n)) * s ^ k := by
    simp only [N, card_filter]
    rw [sum_comm]
    have hper_σ : ∀ σ : Equiv.Perm (Fin n),
        (∑ e ∈ (univ : Finset (Fin n)).powersetCard k, if e.image σ.symm ∈ C₀ then 1 else 0) =
          s ^ k := fun σ ↦ by
      rw [← card_filter, ← hC₀card]
      refine card_bij (fun (e : Finset (Fin n)) _ ↦ e.image σ.symm) ?_ ?_ ?_
      · intro e he
        exact (mem_filter.mp he).2
      · intro e₁ _ e₂ _ hEq
        exact Finset.image_injective σ.symm.injective hEq
      · intro f hf
        have hfk : f.card = k := mem_edges_complete.mp (mem_crossingEdges_iff.mp hf).1
        refine ⟨f.image σ, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
          by rwa [card_image_of_injective _ σ.injective]⟩, ?_⟩, ?_⟩
        · have hEq : (f.image σ).image σ.symm = f := by
            rw [Finset.image_image]; simp
          rwa [hEq]
        · rw [Finset.image_image]; simp
    rw [sum_congr rfl fun σ _ ↦ hper_σ σ, sum_const, card_univ, smul_eq_mul]
  have hN_mul : ∀ e ∈ H.edges,
      n.choose k * N e = Fintype.card (Equiv.Perm (Fin n)) * s ^ k := by
    intro e he
    have hek : e.card = k := H.edge_card e he
    rw [← hsum_all]
    have hconst : ∀ e' ∈ (univ : Finset (Fin n)).powersetCard k, N e' = N e :=
      fun e' he' ↦ hN_congr (mem_powersetCard.mp he').2 hek
    rw [sum_congr rfl hconst, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hsum_H : ∑ σ : Equiv.Perm (Fin n), (#(crossingEdges H (U_perm σ)) * n.choose k) =
      ∑ _σ : Equiv.Perm (Fin n), (#H.edges * s ^ k) := by
    rw [← sum_mul]
    have hswap : ∑ σ : Equiv.Perm (Fin n), #(crossingEdges H (U_perm σ)) =
        ∑ e ∈ H.edges, N e := by
      have h1 : ∀ σ : Equiv.Perm (Fin n),
          #(crossingEdges H (U_perm σ)) =
            #(H.edges.filter fun e ↦ e.image σ.symm ∈ C₀) := fun σ ↦ by
        congr 1; ext e
        simp only [mem_crossingEdges_iff, mem_filter]
        exact ⟨fun ⟨he, hc⟩ ↦ ⟨he, (hcross_iff σ (H.edge_card e he)).mp hc⟩,
          fun ⟨he, hc⟩ ↦ ⟨he, (hcross_iff σ (H.edge_card e he)).mpr hc⟩⟩
      simp_rw [h1, card_filter]
      rw [sum_comm]
      simp only [N, card_filter]
    rw [hswap, mul_comm, mul_sum, sum_congr rfl hN_mul, sum_const, smul_eq_mul, sum_const,
      card_univ, smul_eq_mul]
    ring
  rcases exists_le_of_sum_le (s := (univ : Finset (Equiv.Perm (Fin n)))) univ_nonempty
    (le_of_eq hsum_H) with ⟨σ, _, hσle⟩
  exact ⟨U_perm σ, hUdisj σ, hUcard σ, hσle⟩

/-- Asymptotic crossing-edge partition lemma (`2 ≤ k`): for every `ε > 0` and `k`-uniform
hypergraph `F`, all sufficiently large `F`-free `k`-uniform hypergraphs `H` on `Fin n` admit
`1 ≤ t₀ ≤ T₀` with `1 ≤ n / t₀` and `k` pairwise disjoint vertex sets `U i` of size `n / t₀`
bounding `#(crossingEdges H U)` in terms of `singleTuranDensity F + ε`. -/
theorem exists_crossing_partition_of_two_le {k : ℕ} {V_F : Type*} [Fintype V_F]
    {ε : ℝ} (hε : 0 < ε) (hk : 2 ≤ k) (F : UniformHypergraph k V_F) :
    ∃ T₀ N₀ : ℕ, ∀ n ≥ N₀, ∀ H : UniformHypergraph k (Fin n), ¬ F.Embeds H →
      ∃ (t₀ : ℕ) (U : Fin k → Finset (Fin n)),
        (1 ≤ t₀ ∧ t₀ ≤ T₀) ∧
        1 ≤ n / t₀ ∧
        (Set.univ : Set (Fin k)).PairwiseDisjoint U ∧
        (∀ i : Fin k, #(U i) = n / t₀) ∧
        (#(crossingEdges H U) : ℝ) ≤
          (singleTuranDensity F + ε) * ((n / t₀ : ℕ) : ℝ) ^ k ∧
        (#(crossingEdges H U) : ℝ) ≤
          (singleTuranDensity F + ε) * ((n : ℝ) / (t₀ : ℝ)) ^ k := by
  have htend := tendsto_singleTuranNumber_div_choose F
  have hev : ∀ᶠ n : ℕ in atTop,
      (singleTuranNumber F n : ℝ) / (n.choose k : ℝ) < singleTuranDensity F + ε :=
    htend.eventually (Iio_mem_nhds (by linarith))
  rcases eventually_atTop.mp hev with ⟨N₁, hN₁⟩
  refine ⟨k, max k N₁, fun n hn H hHfree ↦ ?_⟩
  have hkn : k ≤ n := le_trans (le_max_left k N₁) hn
  have hN₁n : N₁ ≤ n := le_trans (le_max_right k N₁) hn
  have hk1 : 1 ≤ k := by omega
  have hs1 : 1 ≤ n / k := Nat.div_pos hkn hk1
  have hks : k * (n / k) ≤ n := Nat.mul_div_le n k
  rcases exists_crossing_partition_card_mul_choose_le hs1 hks H with
    ⟨U, hUdisj, hUcard, hcross_nat⟩
  have hstep1 : (#(crossingEdges H U) : ℝ) ≤
      (singleTuranDensity F + ε) * ((n / k : ℕ) : ℝ) ^ k := by
    have hchoose_pos : (0 : ℝ) < (n.choose k : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hkn)
    have hcast : (#(crossingEdges H U) : ℝ) * (n.choose k : ℝ) ≤
        (#H.edges : ℝ) * ((n / k : ℕ) : ℝ) ^ k := by
      exact_mod_cast hcross_nat
    have hdiv : (#(crossingEdges H U) : ℝ) ≤
        ((#H.edges : ℝ) / (n.choose k : ℝ)) * ((n / k : ℕ) : ℝ) ^ k := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hchoose_pos]
      exact hcast
    have hHle : (#H.edges : ℝ) ≤ (singleTuranNumber F n : ℝ) :=
      Nat.cast_le.mpr (card_edges_le_singleTuranNumber hHfree)
    have hrat : (#H.edges : ℝ) / (n.choose k : ℝ) ≤ singleTuranDensity F + ε :=
      (div_le_div_of_nonneg_right hHle hchoose_pos.le).trans (hN₁ n hN₁n).le
    exact hdiv.trans (mul_le_mul_of_nonneg_right hrat (by positivity))
  refine ⟨k, U, ⟨hk1, le_refl k⟩, hs1, hUdisj, hUcard, hstep1, ?_⟩
  have hfloor_le : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / (k : ℝ) := Nat.cast_div_le
  have hpow_le : ((n / k : ℕ) : ℝ) ^ k ≤ ((n : ℝ) / (k : ℝ)) ^ k :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor_le k
  have hnonneg : 0 ≤ singleTuranDensity F + ε :=
    add_nonneg (singleTuranDensity_nonneg F) hε.le
  exact hstep1.trans (mul_le_mul_of_nonneg_left hpow_le hnonneg)

/-- Crossing-edge partition lemma for `3 ≤ k`: for every
`ε > 0`, `k ≥ 3`, and `k`-uniform hypergraph `F`, all sufficiently large `F`-free `k`-uniform
hypergraphs `H` on `Fin n` admit `1 ≤ t₀ ≤ T₀` with `1 ≤ n / t₀` and `k` pairwise disjoint vertex
sets `U i` of size `n / t₀` bounding `#(crossingEdges H U)` by
`(singleTuranDensity F + ε) * (n / t₀) ^ k`. -/
theorem regularity_partition {k : ℕ} {V_F : Type*} [Fintype V_F]
    {ε : ℝ} (hε : 0 < ε) (hk : 3 ≤ k) (F : UniformHypergraph k V_F) :
    ∃ T₀ N₀ : ℕ, ∀ n ≥ N₀, ∀ H : UniformHypergraph k (Fin n), ¬ F.Embeds H →
      ∃ (t₀ : ℕ) (U : Fin k → Finset (Fin n)),
        (1 ≤ t₀ ∧ t₀ ≤ T₀) ∧
        1 ≤ n / t₀ ∧
        (Set.univ : Set (Fin k)).PairwiseDisjoint U ∧
        (∀ i : Fin k, #(U i) = n / t₀) ∧
        (#(crossingEdges H U) : ℝ) ≤
          (singleTuranDensity F + ε) * ((n / t₀ : ℕ) : ℝ) ^ k ∧
        (#(crossingEdges H U) : ℝ) ≤
          (singleTuranDensity F + ε) * ((n : ℝ) / (t₀ : ℝ)) ^ k :=
  exists_crossing_partition_of_two_le hε (by omega) F

/-- Prime-`n` counterexample to literal exact real division `(#(U i) : ℝ) = (n : ℝ) / (t₀ : ℝ)`
for bounded `t₀ ≤ T₀`: for every `k ≥ 3` and `T₀, N₀ : ℕ`, choosing a prime `n > max N₀ (T₀ + 1)`
and the `K_{k+1}^{(k)}`-free empty `k`-graph on `Fin n` admits no `k` pairwise disjoint vertex
subsets of exact real cardinality `n / t₀` with `0 < t₀ ≤ T₀`. -/
theorem not_exists_exact_div_partition_for_all_large_n {k : ℕ} (hk : 3 ≤ k)
    (T₀ N₀ : ℕ) :
    ∃ (n : ℕ) (H : UniformHypergraph k (Fin n)),
      N₀ ≤ n ∧
      ¬ (complete k (Fin (k + 1))).Embeds H ∧
      ¬ ∃ (t₀ : ℕ) (U : Fin k → Finset (Fin n)),
        t₀ ≤ T₀ ∧ t₀ ≠ 0 ∧
        (Set.univ : Set (Fin k)).PairwiseDisjoint U ∧
        ∀ i : Fin k, (#(U i) : ℝ) = (n : ℝ) / (t₀ : ℝ) := by
  rcases Nat.exists_infinite_primes (max N₀ (T₀ + 2)) with ⟨p, hp_ge, hp_prime⟩
  have hN₀p : N₀ ≤ p := le_trans (le_max_left _ _) hp_ge
  have hT₀p : T₀ + 2 ≤ p := le_trans (le_max_right _ _) hp_ge
  refine ⟨p, empty k (Fin p), hN₀p, ?_, ?_⟩
  · intro hemb
    rcases embeds_iff.mp hemb with ⟨g, hg⟩
    rcases isEmbed_iff.mp hg with ⟨_, hghom⟩
    let e₀ : Finset (Fin (k + 1)) := univ.erase 0
    have he₀ : e₀ ∈ (complete k (Fin (k + 1))).edges := by
      rw [mem_edges_complete, card_erase_of_mem (mem_univ 0), card_univ, Fintype.card_fin]
      omega
    have hmem := (isHom_iff.mp hghom) e₀ he₀
    rw [edges_empty] at hmem
    exact notMem_empty _ hmem
  · rintro ⟨t₀, U, ht₀_le, ht₀_ne, hUdisj, hUeq⟩
    have i₀ : Fin k := ⟨0, by omega⟩
    have ht₀_real_ne : (t₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht₀_ne
    have hmul_real : (t₀ : ℝ) * (#(U i₀) : ℝ) = (p : ℝ) := by
      rw [hUeq i₀, mul_div_cancel₀ _ ht₀_real_ne]
    have hmul_nat : t₀ * #(U i₀) = p := by exact_mod_cast hmul_real
    have hdvd : t₀ ∣ p := ⟨#(U i₀), hmul_nat.symm⟩
    rcases hp_prime.eq_one_or_self_of_dvd t₀ hdvd with rfl | rfl
    · have hcard_all : ∀ i : Fin k, #(U i) = p := fun i ↦ by
        have hi := hUeq i
        rw [Nat.cast_one, div_one] at hi
        exact_mod_cast hi
      have hsum_le : ∑ i : Fin k, #(U i) ≤ p := by
        have hbi : #(univ.biUnion U) = ∑ i : Fin k, #(U i) :=
          card_biUnion fun i _ j _ hne ↦ hUdisj (Set.mem_univ i) (Set.mem_univ j) hne
        rw [← hbi]
        exact (card_le_card (subset_univ _)).trans (by simp)
      rw [sum_congr rfl fun i _ ↦ hcard_all i, sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul] at hsum_le
      have h3p : 3 * p ≤ k * p := Nat.mul_le_mul_right p hk
      omega
    · omega

/-- Concrete shared-carrier counterexample (`k = 3`, `F = K_4^{(3)}`, `ε = 1`) to literal exact
real division `(#(U i) : ℝ) = (n : ℝ) / (t₀ : ℝ)` in : for every
`T₀, N₀ : ℕ`, there exist `n ≥ N₀` and a `K_4^{(3)}`-free `3`-graph `H` on `Fin n` admitting no
integer `1 ≤ t₀ ≤ T₀` and pairwise disjoint vertex sets `U : Fin 3 → Finset (Fin n)` with exact
real part sizes `(#(U i) : ℝ) = (n : ℝ) / (t₀ : ℝ)`. -/
theorem counterexample_regularity_partition (T₀ N₀ : ℕ) :
    ∃ (n : ℕ) (H : UniformHypergraph 3 (Fin n)),
      N₀ ≤ n ∧
      ¬ (complete 3 (Fin 4)).Embeds H ∧
      ¬ ∃ (t₀ : ℕ) (U : Fin 3 → Finset (Fin n)),
        (1 ≤ t₀ ∧ t₀ ≤ T₀) ∧
        (Set.univ : Set (Fin 3)).PairwiseDisjoint U ∧
        (∀ i : Fin 3, (#(U i) : ℝ) = (n : ℝ) / (t₀ : ℝ)) ∧
        (#(crossingEdges H U) : ℝ) ≤
          (singleTuranDensity (complete 3 (Fin 4)) + 1) * ((n : ℝ) / (t₀ : ℝ)) ^ 3 := by
  rcases not_exists_exact_div_partition_for_all_large_n (k := 3) (by omega) T₀ N₀ with
    ⟨n, H, hn, hfree, hno⟩
  refine ⟨n, H, hn, hfree, ?_⟩
  rintro ⟨t₀, U, ⟨ht₀1, ht₀T⟩, hdisj, hcard, _⟩
  exact hno ⟨t₀, U, ht₀T, by omega, hdisj, hcard⟩

/-- Universal negation of the literal unrounded statement of
(`main.tex:639–646`): replacing floor division `#(U i) = n / t₀` in `regularity_partition` by
literal real division `(#(U i) : ℝ) = (n : ℝ) / (t₀ : ℝ)` is false as stated. -/
theorem not_regularity_partition_as_stated :
    ¬ (∀ (ε : ℝ), 0 < ε → ∀ (k : ℕ), 3 ≤ k →
      ∀ (V_F : Type) [Fintype V_F] (F : UniformHypergraph k V_F),
        ∃ T₀ N₀ : ℕ, ∀ n ≥ N₀, ∀ H : UniformHypergraph k (Fin n), ¬ F.Embeds H →
          ∃ (t₀ : ℕ) (U : Fin k → Finset (Fin n)),
            (1 ≤ t₀ ∧ t₀ ≤ T₀) ∧
            (Set.univ : Set (Fin k)).PairwiseDisjoint U ∧
            (∀ i : Fin k, (#(U i) : ℝ) = (n : ℝ) / (t₀ : ℝ)) ∧
            (#(crossingEdges H U) : ℝ) ≤
              (singleTuranDensity F + ε) * ((n : ℝ) / (t₀ : ℝ)) ^ k) := by
  intro hall
  rcases hall 1 zero_lt_one 3 (le_refl 3) (Fin 4) (complete 3 (Fin 4)) with ⟨T₀, N₀, hT₀N₀⟩
  rcases counterexample_regularity_partition T₀ N₀ with ⟨n, H, hn, hfree, hno⟩
  exact hno (hT₀N₀ n hn H hfree)

end CrossingPartition

end Papers.arxiv_2410_08921
