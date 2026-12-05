module
/- Source paper attribution (adapted work):
   Authors: Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, and Shumin Sun.
   Title: "Induced even cycles in locally sparse graphs", arXiv:2411.12659 (v1),
   https://arxiv.org/abs/2411.12659v1 (2024).
   Copyright © 2024 Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, and Shumin Sun.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Provided without warranties per Section 5 of CC BY 4.0 (Disclaimer of Warranties).
   Modification notice: This Lean 4 file is an AI-generated formalization adapted from the
   source preprint; adaptation implies no endorsement by the original authors. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.LocallySparse.MaxMinRegular
public import Papers.arxiv_2411_12659.AdmissiblePaths

/-!
# Greedy Path Pruning and Internally Disjoint Path Subfamilies

This module formalizes the opening path-pruning and maximal internally disjoint path-packing
arguments in Section 5 of Ding, Gao, Liu, Luan, and Sun, *"Induced even cycles in locally sparse
graphs"* (`arXiv:2411.12659v1`), using only standard Lean axioms:

1. **Internal vertex disjointness of ordered induced paths**:
   `Papers.arxiv_2411_12659.AreInternallyDisjointPaths`, together with symmetry, irreflexivity
   for `2 ≤ s`, and equivalence with disjointness of
   `Papers.arxiv_2411_12659.inducedPathInternal` on unordered vertex sets for `1 ≤ s`.
2. **Greedy prefix-and-endpoint path pruning**:
   `Papers.arxiv_2411_12659.exists_pruned_badAdmissible_family`, showing that if a nonempty
   `K`-almost-regular graph `G` with positive average degree `d` has at least `g * |V| * d ^ s`
   bad admissible `s`-paths (`2 ≤ s`), then some starting vertex `x` admits a nonempty family `F'`
   of ordered bad admissible `s`-paths starting at `x` in which every `(s - 1)`-prefix fiber has
   size strictly exceeding `g * d / (4 * K ^ (s - 1))` and every endpoint fiber has size strictly
   exceeding `(L * t) ^ (s - 1) / 2`.
3. **Large internally vertex-disjoint `(x, y)`-path subfamilies**:
   `Papers.arxiv_2411_12659.card_maximal_internallyDisjoint_gt`,
   `Papers.arxiv_2411_12659.card_maximal_internallyDisjoint_ge`, and
   `Papers.arxiv_2411_12659.exists_internallyDisjoint_subfamily_card_eq`, proving that for
   `3 ≤ s`, `0 < L`, and `0 < t`, every maximal pairwise internally vertex-disjoint subfamily `Py`
   of an admissible `(x, y)`-path family of size strictly exceeding `(L * t) ^ (s - 1) / 2` has
   cardinality strictly greater than `L * t / (2 * (s - 1) ^ 2)` (hence at least `γ * t` whenever
   `2 * (s - 1) ^ 2 * γ ≤ L`), and therefore contains a subfamily of any prescribed integer size
   `k ≤ L * t / (2 * (s - 1) ^ 2)`.

## Main declarations

* `Papers.arxiv_2411_12659.AreInternallyDisjointPaths`,
  `Papers.arxiv_2411_12659.areInternallyDisjointPaths_def`,
  `Papers.arxiv_2411_12659.areInternallyDisjointPaths_iff`,
  `Papers.arxiv_2411_12659.AreInternallyDisjointPaths.symm`,
  `Papers.arxiv_2411_12659.areInternallyDisjointPaths_comm`,
  `Papers.arxiv_2411_12659.not_areInternallyDisjointPaths_self`,
  `Papers.arxiv_2411_12659.areInternallyDisjointPaths_iff_disjoint_inducedPathInternal`.
* `Papers.arxiv_2411_12659.exists_pruned_badAdmissible_family`.
* `Papers.arxiv_2411_12659.card_maximal_internallyDisjoint_gt`,
  `Papers.arxiv_2411_12659.card_maximal_internallyDisjoint_ge`,
  `Papers.arxiv_2411_12659.exists_internallyDisjoint_subfamily_card_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.12659v1`, Section 5,
lines 338–401):
*  (lines 343–369):
  `Papers.arxiv_2411_12659.exists_pruned_badAdmissible_family`
*  (lines 372–398):
  `Papers.arxiv_2411_12659.AreInternallyDisjointPaths`,
  `Papers.arxiv_2411_12659.areInternallyDisjointPaths_iff_disjoint_inducedPathInternal`,
  `Papers.arxiv_2411_12659.card_maximal_internallyDisjoint_gt`,
  `Papers.arxiv_2411_12659.card_maximal_internallyDisjoint_ge`
* Section 5 exact-size internally vertex-disjoint subfamily reduction (line 400):
  `Papers.arxiv_2411_12659.exists_internallyDisjoint_subfamily_card_eq`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_12659

open Finset SimpleGraph

/-! ### 1. Internal Vertex Disjointness of Ordered Induced Paths -/

section InternalDisjointness

/-- Two ordered `(s + 1)`-vertex induced paths `f₁, f₂ : pathGraph (s + 1) ↪g G` are internally
vertex-disjoint if they share no internal vertex (`0 < i < s`, `0 < j < s`). -/
def AreInternallyDisjointPaths {V : Type*} {G : SimpleGraph V} {s : ℕ}
    (f₁ f₂ : pathGraph (s + 1) ↪g G) : Prop :=
  ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s → f₁ i ≠ f₂ j

/-- Definitional expansion of `Papers.arxiv_2411_12659.AreInternallyDisjointPaths`. -/
theorem areInternallyDisjointPaths_def {V : Type*} {G : SimpleGraph V} {s : ℕ}
    (f₁ f₂ : pathGraph (s + 1) ↪g G) :
    AreInternallyDisjointPaths f₁ f₂ =
      (∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s → f₁ i ≠ f₂ j) := by rfl

/-- Characterization of `Papers.arxiv_2411_12659.AreInternallyDisjointPaths`. -/
@[simp, grind =]
theorem areInternallyDisjointPaths_iff {V : Type*} {G : SimpleGraph V} {s : ℕ}
    {f₁ f₂ : pathGraph (s + 1) ↪g G} :
    AreInternallyDisjointPaths f₁ f₂ ↔
      ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s → f₁ i ≠ f₂ j := by rfl

/-- Symmetry of `Papers.arxiv_2411_12659.AreInternallyDisjointPaths`. -/
theorem AreInternallyDisjointPaths.symm {V : Type*} {G : SimpleGraph V} {s : ℕ}
    {f₁ f₂ : pathGraph (s + 1) ↪g G} (h : AreInternallyDisjointPaths f₁ f₂) :
    AreInternallyDisjointPaths f₂ f₁ := by
  exact fun i j hi0 his hj0 hjs heq ↦ h j i hj0 hjs hi0 his heq.symm

/-- `Papers.arxiv_2411_12659.AreInternallyDisjointPaths` is symmetric in its two path
arguments. -/
theorem areInternallyDisjointPaths_comm {V : Type*} {G : SimpleGraph V} {s : ℕ}
    {f₁ f₂ : pathGraph (s + 1) ↪g G} :
    AreInternallyDisjointPaths f₁ f₂ ↔ AreInternallyDisjointPaths f₂ f₁ := by
  exact ⟨AreInternallyDisjointPaths.symm, AreInternallyDisjointPaths.symm⟩

/-- For `2 ≤ s`, no ordered induced `s`-path is internally vertex-disjoint from itself, since it
has at least one internal vertex (`i = 1`). -/
theorem not_areInternallyDisjointPaths_self {V : Type*} {G : SimpleGraph V} {s : ℕ}
    (hs : 2 ≤ s) (f : pathGraph (s + 1) ↪g G) :
    ¬ AreInternallyDisjointPaths f f := by
  exact fun h ↦
    h ⟨1, by omega⟩ ⟨1, by omega⟩ (by simp) (by dsimp; omega) (by simp) (by dsimp; omega) rfl

/-- For `1 ≤ s`, two ordered induced `s`-paths `f₁, f₂ : pathGraph (s + 1) ↪g G` satisfy
`AreInternallyDisjointPaths f₁ f₂` if and only if the internal vertex finsets of their unordered
vertex images are disjoint. -/
theorem areInternallyDisjointPaths_iff_disjoint_inducedPathInternal
    {V : Type*} {G : SimpleGraph V} {s : ℕ} (hs : 1 ≤ s)
    (f₁ f₂ : pathGraph (s + 1) ↪g G) :
    AreInternallyDisjointPaths f₁ f₂ ↔
      Disjoint (inducedPathInternal G (Finset.univ.map f₁.toEmbedding))
        (inducedPathInternal G (Finset.univ.map f₂.toEmbedding)) := by
  classical
  rw [areInternallyDisjointPaths_iff, inducedPathInternal_pathEmbeddingSet hs f₁,
    inducedPathInternal_pathEmbeddingSet hs f₂, Finset.disjoint_left]
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro h _ ⟨i, ⟨hi0, his⟩, rfl⟩ ⟨j, ⟨hj0, hjs⟩, heq⟩
    exact h i j hi0 his hj0 hjs heq.symm
  · intro h i j hi0 his hj0 hjs heq
    exact @h (f₁ i) ⟨i, ⟨hi0, his⟩, rfl⟩ ⟨j, ⟨hj0, hjs⟩, heq.symm⟩

end InternalDisjointness

/-! ### 2. Greedy Pruning of Bad Admissible Paths -/

section PathPruning

/-- Single fiber-deletion accounting step for `exists_pruned_finset_two_fibers`. -/
private lemma prune_fiber_step {α β : Type*} [DecidableEq α] [DecidableEq β]
    (π : α → β) {F_cur F' : Finset α} {D' : Finset β} {a₀ : α} (ha₀ : a₀ ∈ F_cur)
    (hF'_sub : F' ⊆ F_cur \ F_cur.filter (fun a' ↦ π a' = π a₀))
    (hD'_sub : D' ⊆ (F_cur \ F_cur.filter (fun a' ↦ π a' = π a₀)).image π) :
    #(F_cur \ F_cur.filter (fun a' ↦ π a' = π a₀)) < #F_cur ∧
      F' ⊆ F_cur ∧
      insert (π a₀) D' ⊆ F_cur.image π ∧
      π a₀ ∉ D' ∧
      (#(F_cur \ F') : ℝ) ≤
        (#(F_cur.filter fun a' ↦ π a' = π a₀) : ℝ) +
          (#((F_cur \ F_cur.filter fun a' ↦ π a' = π a₀) \ F') : ℝ) := by
  let R := F_cur.filter fun a' ↦ π a' = π a₀
  have ha₀R : a₀ ∈ R := mem_filter.mpr ⟨ha₀, rfl⟩
  have hlt : #(F_cur \ R) < #F_cur :=
    card_lt_card ⟨sdiff_subset, fun hsub ↦ (mem_sdiff.mp (hsub ha₀)).2 ha₀R⟩
  have hnotMem : π a₀ ∉ D' := fun hp ↦ by
    obtain ⟨a', ha', heq⟩ := mem_image.mp (hD'_sub hp)
    exact (mem_sdiff.mp ha').2 (mem_filter.mpr ⟨(mem_sdiff.mp ha').1, heq⟩)
  have hsdiff : F_cur \ F' ⊆ R ∪ ((F_cur \ R) \ F') := fun x hx ↦ by
    obtain ⟨hx_cur, hx_notF'⟩ := mem_sdiff.mp hx
    by_cases hxR : x ∈ R
    · exact mem_union.mpr (Or.inl hxR)
    · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx_cur, hxR⟩, hx_notF'⟩))
  refine ⟨hlt, hF'_sub.trans sdiff_subset,
    insert_subset (mem_image_of_mem π ha₀) (hD'_sub.trans (image_subset_image sdiff_subset)),
    hnotMem, ?_⟩
  exact_mod_cast (card_le_card hsdiff).trans (card_union_le _ _)

/-- Abstract two-fiber greedy pruning lemma: iteratively deleting any nonempty `π₁`-fiber of size
at most `θ₁` or `π₂`-fiber of size at most `θ₂` from `F_cur` terminates at a subset `F' ⊆ F_cur`
where all remaining fibers strictly exceed `θ₁` and `θ₂`, while deleting each key in
`D₁ ⊆ F_cur.image π₁` and `D₂ ⊆ F_cur.image π₂` at most once. -/
private lemma exists_pruned_finset_two_fibers
    {α β₁ β₂ : Type*} [DecidableEq α] [DecidableEq β₁] [DecidableEq β₂]
    (π₁ : α → β₁) (π₂ : α → β₂) (θ₁ θ₂ : ℝ) (F_cur : Finset α) :
    ∃ (F' : Finset α) (D₁ : Finset β₁) (D₂ : Finset β₂),
      F' ⊆ F_cur ∧
      D₁ ⊆ F_cur.image π₁ ∧
      D₂ ⊆ F_cur.image π₂ ∧
      (∀ a ∈ F', θ₁ < (#(F'.filter fun a' ↦ π₁ a' = π₁ a) : ℝ)) ∧
      (∀ a ∈ F', θ₂ < (#(F'.filter fun a' ↦ π₂ a' = π₂ a) : ℝ)) ∧
      (#(F_cur \ F') : ℝ) ≤ (#D₁ : ℝ) * θ₁ + (#D₂ : ℝ) * θ₂ := by
  induction hn : #F_cur using Nat.strongRecOn generalizing F_cur with
  | ind m ih =>
    by_cases h₁ : ∃ a ∈ F_cur, (#(F_cur.filter fun a' ↦ π₁ a' = π₁ a) : ℝ) ≤ θ₁
    · obtain ⟨a₀, ha₀, hfib₁⟩ := h₁
      let F_next := F_cur \ F_cur.filter fun a' ↦ π₁ a' = π₁ a₀
      have hcard_lt : #F_next < m := hn ▸ card_lt_card
        ⟨sdiff_subset, fun hsub ↦ (mem_sdiff.mp (hsub ha₀)).2 (mem_filter.mpr ⟨ha₀, rfl⟩)⟩
      obtain ⟨F', D₁', D₂', hF'_sub, hD₁'_sub, hD₂'_sub, hF'₁, hF'₂, hdel⟩ :=
        ih (#F_next) hcard_lt F_next rfl
      obtain ⟨_, hF'_cur, hD₁_cur, hnotMem, hsdiff⟩ :=
        prune_fiber_step π₁ ha₀ hF'_sub hD₁'_sub
      refine ⟨F', insert (π₁ a₀) D₁', D₂', hF'_cur, hD₁_cur,
        hD₂'_sub.trans (image_subset_image sdiff_subset), hF'₁, hF'₂, ?_⟩
      rw [card_insert_of_notMem hnotMem, Nat.cast_add, Nat.cast_one]
      linarith
    · by_cases h₂ : ∃ a ∈ F_cur, (#(F_cur.filter fun a' ↦ π₂ a' = π₂ a) : ℝ) ≤ θ₂
      · obtain ⟨a₀, ha₀, hfib₂⟩ := h₂
        let F_next := F_cur \ F_cur.filter fun a' ↦ π₂ a' = π₂ a₀
        have hcard_lt : #F_next < m := hn ▸ card_lt_card
          ⟨sdiff_subset, fun hsub ↦ (mem_sdiff.mp (hsub ha₀)).2 (mem_filter.mpr ⟨ha₀, rfl⟩)⟩
        obtain ⟨F', D₁', D₂', hF'_sub, hD₁'_sub, hD₂'_sub, hF'₁, hF'₂, hdel⟩ :=
          ih (#F_next) hcard_lt F_next rfl
        obtain ⟨_, hF'_cur, hD₂_cur, hnotMem, hsdiff⟩ :=
          prune_fiber_step π₂ ha₀ hF'_sub hD₂'_sub
        refine ⟨F', D₁', insert (π₂ a₀) D₂', hF'_cur,
          hD₁'_sub.trans (image_subset_image sdiff_subset), hD₂_cur, hF'₁, hF'₂, ?_⟩
        rw [card_insert_of_notMem hnotMem, Nat.cast_add, Nat.cast_one]
        linarith
      · push Not at h₁ h₂
        exact ⟨F_cur, ∅, ∅, Subset.rfl, empty_subset _, empty_subset _, h₁, h₂, by simp⟩

/-- The number of `(m + 1)`-vertex walk tuples in `G` starting at `x` is at most
`G.maxDegree ^ m`. -/
private lemma card_filter_walk_tuples_le
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (m : ℕ) :
    #(Finset.univ.filter fun p : Fin (m + 1) → V ↦
      p ⟨0, by omega⟩ = x ∧ ∀ k : Fin m, G.Adj (p (Fin.castSucc k)) (p (Fin.succ k))) ≤
      G.maxDegree ^ m := by
  let Walk (r : ℕ) : Finset (Fin (r + 1) → V) :=
    Finset.univ.filter fun p : Fin (r + 1) → V ↦
      p ⟨0, by omega⟩ = x ∧ ∀ k : Fin r, G.Adj (p (Fin.castSucc k)) (p (Fin.succ k))
  change #(Walk m) ≤ G.maxDegree ^ m
  induction m with
  | zero =>
    rw [pow_zero]
    have hsub : Walk 0 ⊆ {fun _ ↦ x} := fun p hp ↦ by
      rw [mem_singleton]; ext i
      exact (Fin.ext (by omega) : i = ⟨0, by omega⟩) ▸ (mem_filter.mp hp).2.1
    exact (card_le_card hsub).trans_eq (card_singleton _)
  | succ m ih =>
    let Target := (Walk m).sigma fun q ↦ G.neighborFinset (q (Fin.last m))
    have hinj : #(Walk (m + 1)) ≤ #Target := by
      refine card_le_card_of_injOn
        (fun p ↦ ⟨fun i ↦ p (Fin.castSucc i), p (Fin.last (m + 1))⟩)
        (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_)
      · obtain ⟨_, hp0, hpadj⟩ := mem_filter.mp hp
        rw [mem_coe, mem_sigma]
        refine ⟨mem_filter.mpr ⟨mem_univ _, hp0, fun k ↦ ?_⟩, ?_⟩
        · have h := hpadj (Fin.castSucc k)
          rwa [(Fin.ext (by simp) : Fin.succ (Fin.castSucc k) = Fin.castSucc (Fin.succ k))] at h
        · rw [mem_neighborFinset]
          have h := hpadj (Fin.last m)
          rwa [(Fin.ext (by simp) : Fin.succ (Fin.last m) = Fin.last (m + 1))] at h
      · have hfst := congrArg Sigma.fst heq
        have hsnd : p₁ (Fin.last (m + 1)) = p₂ (Fin.last (m + 1)) :=
          eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        ext i
        by_cases hi : i.1 < m + 1
        · exact (Fin.ext rfl : i = Fin.castSucc ⟨i.1, hi⟩) ▸ congrFun hfst ⟨i.1, hi⟩
        · exact (Fin.ext (by simp; omega) : i = Fin.last (m + 1)) ▸ hsnd
    calc #(Walk (m + 1))
        ≤ #Target := hinj
      _ = ∑ q ∈ Walk m, #(G.neighborFinset (q (Fin.last m))) := card_sigma _ _
      _ ≤ ∑ _q ∈ Walk m, G.maxDegree :=
          Finset.sum_le_sum fun q _ ↦
            (card_neighborFinset_eq_degree G _).le.trans (G.degree_le_maxDegree _)
      _ = #(Walk m) * G.maxDegree := by rw [sum_const, smul_eq_mul]
      _ ≤ G.maxDegree ^ m * G.maxDegree := Nat.mul_le_mul_right _ ih
      _ = G.maxDegree ^ (m + 1) := (pow_succ G.maxDegree m).symm

/-- Starting-vertex selection materialized as a `Finset (pathGraph (s + 1) ↪g G)`. -/
private lemma exists_initial_badAdmissible_family
    {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {L t B : ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hbad_lb : B * (Fintype.card V : ℝ) ≤
      (#(badAdmissibleInducedPathFinsets G L t s) : ℝ)) :
    ∃ (x : V) (F : Finset (pathGraph (s + 1) ↪g G)),
      (∀ f : pathGraph (s + 1) ↪g G, f ∈ F ↔
        f ⟨0, by omega⟩ = x ∧
          Finset.univ.map f.toEmbedding ∈ badAdmissibleInducedPathFinsets G L t s) ∧
      B ≤ (#F : ℝ) := by
  classical
  obtain ⟨x, hx_card⟩ := exists_start_card_badAdmissible_ge hs hbad_lb
  let BA := badAdmissibleInducedPathFinsets G L t s
  have hBA_ind : BA ⊆ inducedPathFinsets G s := fun S hS ↦
    admissibleInducedPathFinsets_subset G L t s (mem_badAdmissibleInducedPathFinsets.mp hS).1
  let BAx := BA.filter fun S ↦ x ∈ inducedPathEndpoints G S
  let eqv := pathEmbeddingFixedStartEquiv G hs x
  let embFun : {S : Finset V // S ∈ BAx} → (pathGraph (s + 1) ↪g G) := fun S ↦
    (eqv.symm ⟨S.1, hBA_ind (mem_filter.mp S.2).1, (mem_filter.mp S.2).2⟩).1
  have hemb_inj : Function.Injective embFun := fun S₁ S₂ heq ↦
    Subtype.ext (Subtype.mk.inj (eqv.symm.injective (Subtype.ext heq)))
  let F : Finset (pathGraph (s + 1) ↪g G) := BAx.attach.map ⟨embFun, hemb_inj⟩
  have hmemF : ∀ f : pathGraph (s + 1) ↪g G, f ∈ F ↔
      f ⟨0, by omega⟩ = x ∧ Finset.univ.map f.toEmbedding ∈ BA := by
    intro f
    simp only [F, mem_map, mem_attach, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨S, rfl⟩
      let u := eqv.symm ⟨S.1, hBA_ind (mem_filter.mp S.2).1, (mem_filter.mp S.2).2⟩
      have hmap : Finset.univ.map u.1.toEmbedding = S.1 := by
        rw [← coe_pathEmbeddingFixedStartEquiv_apply G hs x u]
        exact congrArg Subtype.val (eqv.apply_symm_apply _)
      exact ⟨u.2, hmap ▸ (mem_filter.mp S.2).1⟩
    · rintro ⟨hf0, hfBA⟩
      let S := Finset.univ.map f.toEmbedding
      have hx_end : x ∈ inducedPathEndpoints G S := by
        have h := (eqv ⟨f, hf0⟩).2.2
        rwa [coe_pathEmbeddingFixedStartEquiv_apply G hs x ⟨f, hf0⟩] at h
      refine ⟨⟨S, mem_filter.mpr ⟨hfBA, hx_end⟩⟩, ?_⟩
      dsimp only [embFun]
      have heq_sub : (⟨S, hBA_ind hfBA, hx_end⟩ :
          {S : Finset V // S ∈ inducedPathFinsets G s ∧ x ∈ inducedPathEndpoints G S}) =
          eqv ⟨f, hf0⟩ :=
        Subtype.ext (coe_pathEmbeddingFixedStartEquiv_apply G hs x ⟨f, hf0⟩).symm
      rw [heq_sub, eqv.symm_apply_apply]
  have hcard_eq : Nat.card {f : pathGraph (s + 1) ↪g G //
      f ⟨0, by omega⟩ = x ∧ Finset.univ.map f.toEmbedding ∈ BA} = #F := by
    have eSub : {f : pathGraph (s + 1) ↪g G //
        f ⟨0, by omega⟩ = x ∧ Finset.univ.map f.toEmbedding ∈ BA} ≃ {f // f ∈ F} :=
      { toFun := fun f ↦ ⟨f.1, (hmemF f.1).mpr f.2⟩
        invFun := fun f ↦ ⟨f.1, (hmemF f.1).mp f.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eSub, Nat.card_eq_fintype_card, Fintype.card_coe]
  refine ⟨x, F, hmemF, ?_⟩
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rwa [mul_div_cancel_right₀ B hn_ne, hcard_eq] at hx_card

/-- Greedy path-pruning claim: if a nonempty `K`-almost-regular finite simple
graph `G` with positive average degree `d` contains at least `g * |V| * d ^ s` bad admissible
induced `s`-paths (`2 ≤ s`, `0 < K`, `0 < g`), then there exist a vertex `x : V` and a nonempty
finset `F'` of ordered bad admissible `s`-paths starting at `x` such that every path in `F'` shares
its first `s` vertices with strictly more than `g * d / (4 * K ^ (s - 1))` paths in `F'` and shares
its end vertex with strictly more than `(L * t) ^ (s - 1) / 2` paths in `F'`. -/
theorem exists_pruned_badAdmissible_family
    {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {K L t g : ℝ} {s : ℕ} (hs : 2 ≤ s) (hK : 0 < K) (hg : 0 < g)
    (hd_pos : 0 < G.averageDegree) (hreg : G.IsMaxMinRegular K)
    (hbad_lb : g * (Fintype.card V : ℝ) * G.averageDegree ^ s ≤
      (#(badAdmissibleInducedPathFinsets G L t s) : ℝ)) :
    ∃ (x : V) (F' : Finset (pathGraph (s + 1) ↪g G)),
      F'.Nonempty ∧
      (∀ f ∈ F', f ⟨0, by omega⟩ = x ∧
        Finset.univ.map f.toEmbedding ∈ badAdmissibleInducedPathFinsets G L t s) ∧
      (∀ f ∈ F', g * G.averageDegree / (4 * K ^ (s - 1)) <
        (#(F'.filter fun f' ↦ ∀ i : Fin s, f' (Fin.castSucc i) = f (Fin.castSucc i)) : ℝ)) ∧
      (∀ f ∈ F', (L * t) ^ (s - 1) / 2 <
        (#(F'.filter fun f' ↦ f' ⟨s, by omega⟩ = f ⟨s, by omega⟩) : ℝ)) := by
  have decEmb : DecidableEq (pathGraph (s + 1) ↪g G) :=
    fun f₁ f₂ ↦ decidable_of_iff (∀ i, f₁ i = f₂ i) DFunLike.ext_iff.symm
  let d := G.averageDegree
  have hbad_lb' : (g * d ^ s) * (Fintype.card V : ℝ) ≤
      (#(badAdmissibleInducedPathFinsets G L t s) : ℝ) := by
    dsimp only [d]; linarith [mul_right_comm g (Fintype.card V : ℝ) (G.averageDegree ^ s)]
  obtain ⟨x, F, hmemF, hF_lb⟩ :=
    exists_initial_badAdmissible_family G (by omega : 1 ≤ s) hbad_lb'
  let π₁ : (pathGraph (s + 1) ↪g G) → (Fin s → V) := fun f i ↦ f (Fin.castSucc i)
  let π₂ : (pathGraph (s + 1) ↪g G) → V := fun f ↦ f ⟨s, by omega⟩
  let θ₁ : ℝ := g * d / (4 * K ^ (s - 1))
  let θ₂ : ℝ := (L * t) ^ (s - 1) / 2
  have hθ₁_pos : 0 < θ₁ := by dsimp [θ₁, d]; positivity
  have hpref_le : (#(F.image π₁) : ℝ) ≤ (K * d) ^ (s - 1) := by
    obtain ⟨m, hm⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    let Walk := Finset.univ.filter fun p : Fin (m + 1) → V ↦
      p ⟨0, by omega⟩ = x ∧ ∀ k : Fin m, G.Adj (p (Fin.castSucc k)) (p (Fin.succ k))
    have hinj_walk : #(F.image π₁) ≤ #Walk := by
      refine card_le_card_of_injOn (fun q (i : Fin (m + 1)) ↦ q ⟨i.1, by omega⟩)
        (fun q hq ↦ ?_) (fun _ _ _ _ heq ↦ funext fun i ↦ congrFun heq ⟨i.1, by omega⟩)
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hq
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ((hmemF f).mp hf).1,
        fun _ ↦ f.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl))⟩)
    have hnat : #(F.image π₁) ≤ G.maxDegree ^ (s - 1) :=
      (show s - 1 = m by omega) ▸ hinj_walk.trans (card_filter_walk_tuples_le G x m)
    obtain ⟨vmax, hvmax⟩ := G.exists_maximal_degree_vertex
    have hmax_le : (G.maxDegree : ℝ) ≤ K * d :=
      hvmax ▸ hreg.degree_le_mul_averageDegree vmax
    exact (Nat.cast_le.mpr hnat).trans
      ((Nat.cast_pow G.maxDegree (s - 1)).le.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hmax_le _))
  have hend_gt : ∀ y ∈ F.image π₂,
      (L * t) ^ (s - 1) < (#(F.filter fun f ↦ π₂ f = y) : ℝ) := by
    intro y hy
    obtain ⟨f₀, hf₀, rfl⟩ := mem_image.mp hy
    obtain ⟨hf₀0, hf₀BA⟩ := (hmemF f₀).mp hf₀
    have hxy : x ≠ π₂ f₀ := fun h ↦ by
      have := congrArg Fin.val (f₀.injective (hf₀0.trans h)); dsimp at this; omega
    have hend_f₀ : inducedPathEndpoints G (Finset.univ.map f₀.toEmbedding) = {x, π₂ f₀} := by
      rw [inducedPathEndpoints_pathEmbeddingSet (by omega : 1 ≤ s) f₀, hf₀0]
    have hlt_BA := hend_f₀ ▸ lt_card_badAdmissible_same_endpoints hs hf₀BA
    let eqvEnd := pathEmbeddingFixedEndpointsEquiv G (by omega : 1 ≤ s) hxy
    have hcard_le : #((badAdmissibleInducedPathFinsets G L t s).filter
        fun S' ↦ inducedPathEndpoints G S' = {x, π₂ f₀}) ≤
        #(F.filter fun f ↦ π₂ f = π₂ f₀) := by
      classical
      refine card_le_card_of_injOn
        (fun S ↦ if h : S ∈ inducedPathFinsets G s ∧ inducedPathEndpoints G S = {x, π₂ f₀}
          then (eqvEnd.symm ⟨S, h⟩).1 else f₀)
        (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_)
      · obtain ⟨hS_BA, hS_end⟩ := mem_filter.mp hS
        have hcond : S ∈ inducedPathFinsets G s ∧ inducedPathEndpoints G S = {x, π₂ f₀} :=
          ⟨admissibleInducedPathFinsets_subset G L t s
            (mem_badAdmissibleInducedPathFinsets.mp hS_BA).1, hS_end⟩
        simp only [hcond]
        let u := eqvEnd.symm ⟨S, hcond⟩
        have hmap : Finset.univ.map u.1.toEmbedding = S := by
          rw [← coe_pathEmbeddingFixedEndpointsEquiv_apply G (by omega : 1 ≤ s) hxy u]
          exact congrArg Subtype.val (eqvEnd.apply_symm_apply _)
        exact mem_coe.mpr (mem_filter.mpr ⟨(hmemF u.1).mpr ⟨u.2.1, hmap ▸ hS_BA⟩, u.2.2⟩)
      · rw [mem_coe, mem_filter] at hS₁ hS₂
        have hc₁ : S₁ ∈ inducedPathFinsets G s ∧ inducedPathEndpoints G S₁ = {x, π₂ f₀} :=
          ⟨admissibleInducedPathFinsets_subset G L t s
            (mem_badAdmissibleInducedPathFinsets.mp hS₁.1).1, hS₁.2⟩
        have hc₂ : S₂ ∈ inducedPathFinsets G s ∧ inducedPathEndpoints G S₂ = {x, π₂ f₀} :=
          ⟨admissibleInducedPathFinsets_subset G L t s
            (mem_badAdmissibleInducedPathFinsets.mp hS₂.1).1, hS₂.2⟩
        simp only [hc₁, hc₂] at heq
        exact Subtype.mk.inj (eqvEnd.symm.injective (Subtype.ext heq))
    exact hlt_BA.trans_le (Nat.cast_le.mpr hcard_le)
  obtain ⟨F', D₁, D₂, hF'_sub, hD₁_sub, hD₂_sub, hF'₁, hF'₂, hdel⟩ :=
    exists_pruned_finset_two_fibers π₁ π₂ θ₁ θ₂ F
  have hdel₁ : (#D₁ : ℝ) * θ₁ ≤ (#F : ℝ) / 4 := by
    have hD₁_card : (#D₁ : ℝ) ≤ (K * d) ^ (s - 1) :=
      (Nat.cast_le.mpr (card_le_card hD₁_sub)).trans hpref_le
    have halg : (K * d) ^ (s - 1) * θ₁ = g * d ^ s / 4 := by
      dsimp only [θ₁]
      have hKpow_ne : K ^ (s - 1) ≠ 0 := pow_ne_zero _ hK.ne'
      have hd_pow : d ^ (s - 1) * d = d ^ s := by
        rw [← pow_succ, show s - 1 + 1 = s by omega]
      rw [mul_pow]; field_simp [hKpow_ne]
      exact hd_pow
    calc (#D₁ : ℝ) * θ₁
        ≤ (K * d) ^ (s - 1) * θ₁ := mul_le_mul_of_nonneg_right hD₁_card hθ₁_pos.le
      _ = g * d ^ s / 4 := halg
      _ ≤ (#F : ℝ) / 4 := by linarith
  have hdel₂ : (#D₂ : ℝ) * θ₂ ≤ (#F : ℝ) / 2 := by
    have hsum_F : (∑ y ∈ F.image π₂, (#(F.filter fun f ↦ π₂ f = y) : ℝ)) = (#F : ℝ) := by
      exact_mod_cast (card_eq_sum_card_image π₂ F).symm
    calc (#D₂ : ℝ) * θ₂
        = ∑ _y ∈ D₂, θ₂ := by simp
      _ ≤ ∑ y ∈ D₂, (#(F.filter fun f ↦ π₂ f = y) : ℝ) / 2 :=
          Finset.sum_le_sum fun y hy ↦ by have := hend_gt y (hD₂_sub hy); dsimp only [θ₂]; linarith
      _ ≤ ∑ y ∈ F.image π₂, (#(F.filter fun f ↦ π₂ f = y) : ℝ) / 2 :=
          sum_le_sum_of_subset_of_nonneg hD₂_sub fun _ _ _ ↦ by positivity
      _ = (#F : ℝ) / 2 := by rw [← sum_div, hsum_F]
  have hgd_pos : (0 : ℝ) < g * d ^ s := by dsimp [d]; positivity
  have hF_pos : (0 : ℝ) < (#F : ℝ) := hgd_pos.trans_le hF_lb
  have hpart_FR : (#(F \ F') : ℝ) + (#F' : ℝ) = (#F : ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card hF'_sub
  have hF'_pos : (0 : ℝ) < (#F' : ℝ) := by linarith
  refine ⟨x, F', card_pos.mp (Nat.cast_pos.mp hF'_pos),
    fun f hf ↦ (hmemF f).mp (hF'_sub hf), fun f hf ↦ ?_, hF'₂⟩
  have hfilt : (F'.filter fun f' ↦ π₁ f' = π₁ f) =
      (F'.filter fun f' ↦ ∀ i : Fin s, f' (Fin.castSucc i) = f (Fin.castSucc i)) :=
    filter_congr fun _ _ ↦ funext_iff
  simpa only [θ₁, d, hfilt] using hF'₁ f hf

end PathPruning

/-! ### 3. Maximal Internally Vertex-Disjoint `(x, y)`-Path Subfamilies -/

section MaximalInternallyDisjoint

/-- Contiguous proper subinterval of an admissible path is a good path with the expected endpoints,
and two paths sharing those endpoints with the same unordered subinterval image agree on the
subinterval. -/
private lemma subinterval_mem_good_and_eq
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {L t : ℝ} {a k s : ℕ} (hak : a + k ≤ s) (hk : 1 ≤ k) (hks : k < s)
    {u w : V} (huw : u ≠ w) :
    (∀ f : pathGraph (s + 1) ↪g G,
      Finset.univ.map f.toEmbedding ∈ admissibleInducedPathFinsets G L t s →
      f ⟨a, by omega⟩ = u → f ⟨a + k, by omega⟩ = w →
      Finset.univ.map (f.comp (pathSubintervalEmbedding hak)).toEmbedding ∈
        (goodInducedPathFinsets G L t k).filter
          (fun S ↦ inducedPathEndpoints G S = {u, w})) ∧
    (∀ f₁ f₂ : pathGraph (s + 1) ↪g G,
      f₁ ⟨a, by omega⟩ = u → f₁ ⟨a + k, by omega⟩ = w →
      f₂ ⟨a, by omega⟩ = u → f₂ ⟨a + k, by omega⟩ = w →
      Finset.univ.map (f₁.comp (pathSubintervalEmbedding hak)).toEmbedding =
        Finset.univ.map (f₂.comp (pathSubintervalEmbedding hak)).toEmbedding →
      f₁.comp (pathSubintervalEmbedding hak) = f₂.comp (pathSubintervalEmbedding hak)) := by
  let emb := pathSubintervalEmbedding hak
  let eqv := pathEmbeddingFixedEndpointsEquiv G hk huw
  refine ⟨fun f hf_adm hfa hfak ↦ ?_, fun f₁ f₂ h1a h1ak h2a h2ak heq ↦ ?_⟩
  · have hmap : Finset.univ.map (f.comp emb).toEmbedding =
        Finset.univ.image fun j : Fin (k + 1) ↦ f ⟨a + j.1, by omega⟩ := by
      ext z; simp [emb]
    have hsub := isInducedPathSet_subinterval hak f
    have hgood : Finset.univ.map (f.comp emb).toEmbedding ∈ goodInducedPathFinsets G L t k :=
      hmap ▸ mem_goodInducedPathFinsets_of_subpath hk hks hf_adm
        (mem_inducedPathFinsets.mpr hsub.1) hsub.2.1
    have hend : inducedPathEndpoints G (Finset.univ.map (f.comp emb).toEmbedding) = {u, w} := by
      rw [hmap, hsub.2.2 hk, hfa, hfak]
    exact mem_filter.mpr ⟨hgood, hend⟩
  · have hends : ∀ (f : pathGraph (s + 1) ↪g G),
        f ⟨a, by omega⟩ = u → f ⟨a + k, by omega⟩ = w →
        (f.comp emb) 0 = u ∧ (f.comp emb) ⟨k, by omega⟩ = w := fun f ha hwk ↦ by
      refine ⟨?_, ?_⟩
      · change f (emb ⟨0, by omega⟩) = u
        rw [pathSubintervalEmbedding_apply,
          (Fin.ext (Nat.add_zero a) : (⟨a + 0, by omega⟩ : Fin (s + 1)) = ⟨a, by omega⟩)]
        exact ha
      · change f (emb ⟨k, by omega⟩) = w
        rwa [pathSubintervalEmbedding_apply]
    have hsub_eq : eqv ⟨f₁.comp emb, hends f₁ h1a h1ak⟩ =
        eqv ⟨f₂.comp emb, hends f₂ h2a h2ak⟩ := by
      apply Subtype.ext
      rw [coe_pathEmbeddingFixedEndpointsEquiv_apply, coe_pathEmbeddingFixedEndpointsEquiv_apply]
      exact heq
    exact Subtype.mk.inj (eqv.injective hsub_eq)

/-- Fiber upper bound at a fixed internal index `i` (`0 < i < s`) and internal vertex `v`: in a
family `F'` of ordered `(L, t)`-admissible `s`-paths (`3 ≤ s`, `0 < L`, `0 < t`) starting at `x`,
at most `(L * t) ^ (s - 2)` paths in `F'` end at `y` and pass through `v` at index `i`. -/
private lemma card_admissible_internal_fiber_le
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {L t : ℝ} {s : ℕ} {x y v : V}
    {F' : Finset (pathGraph (s + 1) ↪g G)}
    (hs : 3 ≤ s) (hL : 0 < L) (ht : 0 < t)
    (hF' : ∀ f ∈ F', f ⟨0, by omega⟩ = x ∧
      Finset.univ.map f.toEmbedding ∈ admissibleInducedPathFinsets G L t s)
    (hxv : x ≠ v) (hvy : v ≠ y) {i : Fin (s + 1)} (hi0 : 0 < i.1) (his : i.1 < s) :
    (#((F'.filter fun f ↦ f ⟨s, by omega⟩ = y).filter fun f ↦ f i = v) : ℝ) ≤
      (L * t) ^ (s - 2) := by
  let Fib := (F'.filter fun f ↦ f ⟨s, by omega⟩ = y).filter fun f ↦ f i = v
  have hLt_pos : 0 < L * t := mul_pos hL ht
  let s₁ := i.1
  let s₂ := s - s₁
  have hak₁ : 0 + s₁ ≤ s := by omega
  have hak₂ : s₁ + s₂ ≤ s := by omega
  obtain ⟨hmem₁, hinj₁⟩ :=
    subinterval_mem_good_and_eq (G := G) (L := L) (t := t) hak₁ hi0 his hxv
  obtain ⟨hmem₂, hinj₂⟩ :=
    subinterval_mem_good_and_eq (G := G) (L := L) (t := t) hak₂ (by omega) (by omega) hvy
  let Good₁ := (goodInducedPathFinsets G L t s₁).filter
    fun S ↦ inducedPathEndpoints G S = {x, v}
  let Good₂ := (goodInducedPathFinsets G L t s₂).filter
    fun S ↦ inducedPathEndpoints G S = {v, y}
  have hi_0s₁ : (⟨0 + s₁, by omega⟩ : Fin (s + 1)) = i := Fin.ext (Nat.zero_add s₁)
  have hs_12 : (⟨s₁ + s₂, by omega⟩ : Fin (s + 1)) = ⟨s, by omega⟩ :=
    Fin.ext (by dsimp [s₁, s₂]; omega)
  have hcard_prod : #Fib ≤ #(Good₁ ×ˢ Good₂) := by
    refine card_le_card_of_injOn
      (fun f ↦ (Finset.univ.map (f.comp (pathSubintervalEmbedding hak₁)).toEmbedding,
        Finset.univ.map (f.comp (pathSubintervalEmbedding hak₂)).toEmbedding))
      (fun f hf ↦ ?_) (fun f₁ hf₁ f₂ hf₂ heq ↦ ?_)
    · obtain ⟨hf_Fy, hfi⟩ := mem_filter.mp hf
      obtain ⟨hf_F', hfs⟩ := mem_filter.mp hf_Fy
      obtain ⟨hf0, hf_adm⟩ := hF' f hf_F'
      exact mem_coe.mpr (mem_product.mpr
        ⟨hmem₁ f hf_adm hf0 (hi_0s₁.symm ▸ hfi), hmem₂ f hf_adm hfi (hs_12.symm ▸ hfs)⟩)
    · rw [mem_coe] at hf₁ hf₂
      obtain ⟨hf₁_Fy, hf₁i⟩ := mem_filter.mp hf₁
      obtain ⟨hf₁_F', hf₁s⟩ := mem_filter.mp hf₁_Fy
      obtain ⟨hf₂_Fy, hf₂i⟩ := mem_filter.mp hf₂
      obtain ⟨hf₂_F', hf₂s⟩ := mem_filter.mp hf₂_Fy
      obtain ⟨heq₁, heq₂⟩ := Prod.mk.inj heq
      have hcomp₁ := hinj₁ f₁ f₂ (hF' f₁ hf₁_F').1 (hi_0s₁.symm ▸ hf₁i)
        (hF' f₂ hf₂_F').1 (hi_0s₁.symm ▸ hf₂i) heq₁
      have hcomp₂ := hinj₂ f₁ f₂ hf₁i (hs_12.symm ▸ hf₁s) hf₂i (hs_12.symm ▸ hf₂s) heq₂
      ext r
      by_cases hr : r.1 ≤ s₁
      · have hr_eq : r = pathSubintervalEmbedding hak₁ ⟨r.1, by omega⟩ := by
          rw [pathSubintervalEmbedding_apply]; exact Fin.ext (Nat.zero_add r.1).symm
        exact hr_eq ▸ DFunLike.congr_fun hcomp₁ ⟨r.1, by omega⟩
      · have hr_eq : r = pathSubintervalEmbedding hak₂ ⟨r.1 - s₁, by omega⟩ := by
          rw [pathSubintervalEmbedding_apply]; exact Fin.ext (by dsimp [s₁]; omega)
        exact hr_eq ▸ DFunLike.congr_fun hcomp₂ ⟨r.1 - s₁, by omega⟩
  have hs₂_pos : 1 ≤ s₂ := by omega
  have hGood₁_le := card_good_same_endpoints_le (G := G) (L := L) (t := t) hi0 x v hLt_pos.le
  have hGood₂_le := card_good_same_endpoints_le (G := G) (L := L) (t := t) hs₂_pos v y hLt_pos.le
  calc (#Fib : ℝ)
      ≤ (#(Good₁ ×ˢ Good₂) : ℝ) := Nat.cast_le.mpr hcard_prod
    _ = (#Good₁ : ℝ) * (#Good₂ : ℝ) := by rw [card_product, Nat.cast_mul]
    _ ≤ (L * t) ^ (s₁ - 1) * (L * t) ^ (s₂ - 1) :=
        mul_le_mul hGood₁_le hGood₂_le (Nat.cast_nonneg _) (pow_nonneg hLt_pos.le _)
    _ = (L * t) ^ ((s₁ - 1) + (s₂ - 1)) := (pow_add (L * t) _ _).symm
    _ = (L * t) ^ (s - 2) := by congr 1; omega

/-- Maximal internally vertex-disjoint `(x, y)`-path packing bound:
for `3 ≤ s`, `0 < L`, `0 < t`, if `F'` consists of ordered `(L, t)`-admissible `s`-paths starting
at `x` with strictly more than `(L * t) ^ (s - 1) / 2` paths ending at `y`, then any maximal
pairwise internally vertex-disjoint subfamily `Py` of `(x, y)`-paths in `F'` has size strictly
greater than `L * t / (2 * (s - 1) ^ 2)`. -/
theorem card_maximal_internallyDisjoint_gt
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {L t : ℝ} {s : ℕ} {x y : V}
    {F' Py : Finset (pathGraph (s + 1) ↪g G)}
    (hs : 3 ≤ s) (hL : 0 < L) (ht : 0 < t)
    (hF' : ∀ f ∈ F', f ⟨0, by omega⟩ = x ∧
      Finset.univ.map f.toEmbedding ∈ admissibleInducedPathFinsets G L t s)
    (hFy : (L * t) ^ (s - 1) / 2 < (#(F'.filter fun f ↦ f ⟨s, by omega⟩ = y) : ℝ))
    (hPy_sub : Py ⊆ F'.filter fun f ↦ f ⟨s, by omega⟩ = y)
    (hPy_disj : ∀ f₁ ∈ Py, ∀ f₂ ∈ Py, f₁ ≠ f₂ → AreInternallyDisjointPaths f₁ f₂)
    (hPy_max : ∀ f ∈ F'.filter fun f ↦ f ⟨s, by omega⟩ = y,
      ∃ f' ∈ Py, ¬ AreInternallyDisjointPaths f f') :
    L * t / (2 * ((s - 1 : ℕ) : ℝ) ^ 2) < (#Py : ℝ) := by
  let Fy := F'.filter fun f ↦ f ⟨s, by omega⟩ = y
  let I_int : Finset (Fin (s + 1)) :=
    Finset.univ.filter fun i : Fin (s + 1) ↦ 0 < i.1 ∧ i.1 < s
  have hI_card : #I_int = s - 1 := by
    have hI_eq : I_int = Finset.univ.image
        (fun k : Fin (s - 1) ↦ (⟨k.1 + 1, by omega⟩ : Fin (s + 1))) := by
      ext i
      simp only [I_int, mem_filter, mem_univ, true_and, mem_image]
      refine ⟨fun ⟨hi0, his⟩ ↦ ⟨⟨i.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩, ?_⟩
      rintro ⟨k, rfl⟩
      exact ⟨by simp, by simp; omega⟩
    rw [hI_eq, card_image_of_injective _ (fun k₁ k₂ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)),
      card_univ, Fintype.card_fin]
  let IntVerts : Finset V := Py.biUnion fun f' ↦ I_int.image f'
  have hIntVerts_card : #IntVerts = #Py * (s - 1) := by
    have hdisj : (Py : Set (pathGraph (s + 1) ↪g G)).PairwiseDisjoint
        (fun f' ↦ I_int.image f') := by
      intro f₁ hf₁ f₂ hf₂ hne
      change Disjoint (I_int.image f₁) (I_int.image f₂)
      rw [Finset.disjoint_left]
      rintro v hv₁ hv₂
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hv₁
      obtain ⟨j, hj, heq⟩ := mem_image.mp hv₂
      obtain ⟨_, hi0, his⟩ := mem_filter.mp hi
      obtain ⟨_, hj0, hjs⟩ := mem_filter.mp hj
      exact hPy_disj f₁ hf₁ f₂ hf₂ hne i j hi0 his hj0 hjs heq.symm
    rw [card_biUnion hdisj]
    have hterm : ∀ f' ∈ Py, #(I_int.image f') = s - 1 := fun f' _ ↦
      (card_image_of_injective I_int f'.injective).trans hI_card
    rw [Finset.sum_congr rfl hterm, sum_const, smul_eq_mul]
  have hIntVerts_ne : ∀ v ∈ IntVerts, x ≠ v ∧ v ≠ y := by
    intro v hv
    obtain ⟨f', hf'Py, hv_img⟩ := mem_biUnion.mp hv
    obtain ⟨j, hj_mem, rfl⟩ := mem_image.mp hv_img
    obtain ⟨_, hj0, hjs⟩ := mem_filter.mp hj_mem
    obtain ⟨hf'F', hf's⟩ := mem_filter.mp (hPy_sub hf'Py)
    obtain ⟨hf'0, _⟩ := hF' f' hf'F'
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := congrArg Fin.val (f'.injective (hf'0.trans h)); dsimp at this; omega
    · have := congrArg Fin.val (f'.injective (h.trans hf's.symm)); dsimp at this; omega
  let Pairs := IntVerts ×ˢ I_int
  have hPairs_card : (#Pairs : ℝ) = ((s - 1 : ℕ) : ℝ) ^ 2 * (#Py : ℝ) := by
    have hnat : #Pairs = (s - 1) ^ 2 * #Py := by
      rw [card_product, hIntVerts_card, hI_card]; ring
    exact_mod_cast hnat
  have hFy_cover : Fy ⊆ Pairs.biUnion fun p ↦ Fy.filter fun f ↦ f p.2 = p.1 := by
    intro f hf
    obtain ⟨f', hf'Py, hnot_disj⟩ := hPy_max f hf
    rw [areInternallyDisjointPaths_iff] at hnot_disj
    push Not at hnot_disj
    obtain ⟨i, j, hi0, his, hj0, hjs, heq⟩ := hnot_disj
    have hi_mem : i ∈ I_int := mem_filter.mpr ⟨mem_univ _, hi0, his⟩
    have hj_mem : j ∈ I_int := mem_filter.mpr ⟨mem_univ _, hj0, hjs⟩
    have hv_mem : f i ∈ IntVerts :=
      mem_biUnion.mpr ⟨f', hf'Py, mem_image.mpr ⟨j, hj_mem, heq.symm⟩⟩
    exact mem_biUnion.mpr ⟨(f i, i), mem_product.mpr ⟨hv_mem, hi_mem⟩,
      mem_filter.mpr ⟨hf, rfl⟩⟩
  have hLt_pos : 0 < L * t := mul_pos hL ht
  have hFy_ub : (#Fy : ℝ) ≤ ((s - 1 : ℕ) : ℝ) ^ 2 * (#Py : ℝ) * (L * t) ^ (s - 2) := by
    have h1 : (#Fy : ℝ) ≤ ∑ p ∈ Pairs, (#(Fy.filter fun f ↦ f p.2 = p.1) : ℝ) := by
      classical exact_mod_cast (card_le_card hFy_cover).trans card_biUnion_le
    have h2 : (∑ p ∈ Pairs, (#(Fy.filter fun f ↦ f p.2 = p.1) : ℝ)) ≤
        (#Pairs : ℝ) * (L * t) ^ (s - 2) := by
      refine (Finset.sum_le_sum fun p hp ↦ ?_).trans_eq (by rw [sum_const, nsmul_eq_mul])
      obtain ⟨hv_mem, hi_mem⟩ := mem_product.mp hp
      obtain ⟨hxv, hvy⟩ := hIntVerts_ne p.1 hv_mem
      obtain ⟨_, hi0, his⟩ := mem_filter.mp hi_mem
      exact card_admissible_internal_fiber_le hs hL ht hF' hxv hvy hi0 his
    rw [hPairs_card] at h2
    exact h1.trans h2
  have hpow_split : (L * t) ^ (s - 1) = (L * t) * (L * t) ^ (s - 2) := by
    rw [← pow_succ', show s - 2 + 1 = s - 1 by omega]
  have hstrict : (L * t) * (L * t) ^ (s - 2) / 2 <
      ((s - 1 : ℕ) : ℝ) ^ 2 * (#Py : ℝ) * (L * t) ^ (s - 2) := by
    rw [← hpow_split]
    exact hFy.trans_le hFy_ub
  have hpow_pos : 0 < (L * t) ^ (s - 2) := pow_pos hLt_pos _
  have hmul2 : (L * t) * (L * t) ^ (s - 2) <
      (2 * ((s - 1 : ℕ) : ℝ) ^ 2 * (#Py : ℝ)) * (L * t) ^ (s - 2) := by
    linarith
  have hLt_lt : L * t < 2 * ((s - 1 : ℕ) : ℝ) ^ 2 * (#Py : ℝ) :=
    lt_of_mul_lt_mul_right hmul2 hpow_pos.le
  have hden_pos : (0 : ℝ) < 2 * ((s - 1 : ℕ) : ℝ) ^ 2 := by
    have hs1_pos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  rw [div_lt_iff₀ hden_pos]
  linarith

/-- Parameterized `γ * t` form of the maximal internally vertex-disjoint `(x, y)`-path bound:
whenever `2 * (s - 1) ^ 2 * γ ≤ L`, any maximal pairwise internally
vertex-disjoint subfamily `Py` of `(x, y)`-paths in `F'` has size at least `γ * t`. -/
theorem card_maximal_internallyDisjoint_ge
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {L t γ : ℝ} {s : ℕ} {x y : V}
    {F' Py : Finset (pathGraph (s + 1) ↪g G)}
    (hs : 3 ≤ s) (hL : 0 < L) (ht : 0 < t)
    (hγ : 2 * ((s - 1 : ℕ) : ℝ) ^ 2 * γ ≤ L)
    (hF' : ∀ f ∈ F', f ⟨0, by omega⟩ = x ∧
      Finset.univ.map f.toEmbedding ∈ admissibleInducedPathFinsets G L t s)
    (hFy : (L * t) ^ (s - 1) / 2 < (#(F'.filter fun f ↦ f ⟨s, by omega⟩ = y) : ℝ))
    (hPy_sub : Py ⊆ F'.filter fun f ↦ f ⟨s, by omega⟩ = y)
    (hPy_disj : ∀ f₁ ∈ Py, ∀ f₂ ∈ Py, f₁ ≠ f₂ → AreInternallyDisjointPaths f₁ f₂)
    (hPy_max : ∀ f ∈ F'.filter fun f ↦ f ⟨s, by omega⟩ = y,
      ∃ f' ∈ Py, ¬ AreInternallyDisjointPaths f f') :
    γ * t ≤ (#Py : ℝ) := by
  have hgt := card_maximal_internallyDisjoint_gt hs hL ht hF' hFy hPy_sub hPy_disj hPy_max
  have hden_pos : (0 : ℝ) < 2 * ((s - 1 : ℕ) : ℝ) ^ 2 := by
    have hs1_pos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hγ_le : γ * t ≤ L * t / (2 * ((s - 1 : ℕ) : ℝ) ^ 2) := by
    rw [le_div_iff₀ hden_pos]
    calc γ * t * (2 * ((s - 1 : ℕ) : ℝ) ^ 2)
        = (2 * ((s - 1 : ℕ) : ℝ) ^ 2 * γ) * t := by ring
      _ ≤ L * t := mul_le_mul_of_nonneg_right hγ ht.le
  exact hγ_le.trans hgt.le

/-- Exact-size internally vertex-disjoint `(x, y)`-path subfamily extraction: for `3 ≤ s`,
`0 < L`, `0 < t`, and `k : ℕ` with `(k : ℝ) ≤ L * t / (2 * (s - 1) ^ 2)`, any family `F'` of
ordered `(L, t)`-admissible `s`-paths starting at `x` with strictly more than
`(L * t) ^ (s - 1) / 2` paths ending at `y` contains a subfamily `Py ⊆ F'` of cardinality `k`
consisting of pairwise internally vertex-disjoint `(x, y)`-paths. -/
theorem exists_internallyDisjoint_subfamily_card_eq
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {L t : ℝ} {s k : ℕ} {x y : V}
    {F' : Finset (pathGraph (s + 1) ↪g G)}
    (hs : 3 ≤ s) (hL : 0 < L) (ht : 0 < t)
    (hF' : ∀ f ∈ F', f ⟨0, by omega⟩ = x ∧
      Finset.univ.map f.toEmbedding ∈ admissibleInducedPathFinsets G L t s)
    (hFy : (L * t) ^ (s - 1) / 2 < (#(F'.filter fun f ↦ f ⟨s, by omega⟩ = y) : ℝ))
    (hk : (k : ℝ) ≤ L * t / (2 * ((s - 1 : ℕ) : ℝ) ^ 2)) :
    ∃ Py : Finset (pathGraph (s + 1) ↪g G),
      Py ⊆ F' ∧
      #Py = k ∧
      (∀ f ∈ Py, f ⟨0, by omega⟩ = x ∧ f ⟨s, by omega⟩ = y) ∧
      (∀ f₁ ∈ Py, ∀ f₂ ∈ Py, f₁ ≠ f₂ → AreInternallyDisjointPaths f₁ f₂) := by
  classical
  let Fy := F'.filter fun f ↦ f ⟨s, by omega⟩ = y
  let DisjSubs := Fy.powerset.filter fun P ↦
    ∀ f₁ ∈ P, ∀ f₂ ∈ P, f₁ ≠ f₂ → AreInternallyDisjointPaths f₁ f₂
  have hempty_mem : ∅ ∈ DisjSubs := by simp [DisjSubs]
  obtain ⟨Py_max, hPy_mem, hPy_opt⟩ :=
    exists_max_image DisjSubs Finset.card ⟨∅, hempty_mem⟩
  obtain ⟨hPy_pow, hPy_disj⟩ := mem_filter.mp hPy_mem
  have hPy_sub : Py_max ⊆ Fy := mem_powerset.mp hPy_pow
  have hPy_max : ∀ f ∈ Fy, ∃ f' ∈ Py_max, ¬ AreInternallyDisjointPaths f f' := by
    intro f hf
    by_contra h_all
    push Not at h_all
    have hf_notMem : f ∉ Py_max := fun hfPy ↦
      not_areInternallyDisjointPaths_self (by omega : 2 ≤ s) f (h_all f hfPy)
    have hins_mem : insert f Py_max ∈ DisjSubs := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hf hPy_sub), ?_⟩
      intro f₁ hf₁ f₂ hf₂ hne
      rcases mem_insert.mp hf₁ with rfl | hf₁' <;> rcases mem_insert.mp hf₂ with rfl | hf₂'
      · exact False.elim (hne rfl)
      · exact h_all f₂ hf₂'
      · exact (h_all f₁ hf₁').symm
      · exact hPy_disj f₁ hf₁' f₂ hf₂' hne
    have hle := hPy_opt (insert f Py_max) hins_mem
    rw [card_insert_of_notMem hf_notMem] at hle
    omega
  have hgt := card_maximal_internallyDisjoint_gt hs hL ht hF' hFy hPy_sub hPy_disj hPy_max
  have hk_le : k ≤ #Py_max := Nat.le_of_lt (Nat.cast_lt.mp (hk.trans_lt hgt))
  have hpow_pos : 0 < #(Py_max.powersetCard k) := by
    rw [card_powersetCard]; exact Nat.choose_pos hk_le
  obtain ⟨Py, hPy_k⟩ := card_pos.mp hpow_pos
  obtain ⟨hPy_sub_max, hPy_card⟩ := mem_powersetCard.mp hPy_k
  have hPy_Fy : Py ⊆ Fy := hPy_sub_max.trans hPy_sub
  refine ⟨Py, hPy_Fy.trans (filter_subset _ _), hPy_card, fun f hf ↦ ?_,
    fun f₁ hf₁ f₂ hf₂ hne ↦ hPy_disj f₁ (hPy_sub_max hf₁) f₂ (hPy_sub_max hf₂) hne⟩
  obtain ⟨hfF', hfs⟩ := mem_filter.mp (hPy_Fy hf)
  exact ⟨(hF' f hfF').1, hfs⟩

end MaximalInternallyDisjoint

end Papers.arxiv_2411_12659
