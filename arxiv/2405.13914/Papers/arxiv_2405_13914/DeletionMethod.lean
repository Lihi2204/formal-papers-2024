module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhifei Yan, "The chromatic number of very
   dense random graphs", arXiv:2405.13914 (v1), https://arxiv.org/abs/2405.13914v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13914.TriangleUpperTail

/-!
# The Janson–Ruciński Deletion Method

This module formalizes the Janson–Ruciński deletion method for `k`-edge subgraph families on
`SimpleGraph V` under standard Lean axioms, and re-exports `TriangleUpperTail`:

1. **Subgraph-family observables (`X`, `Y^*`, and `\cE(r, t)`)**:
   family subgraph counts `subgraphFamilyCount` (`X`), maximum edge co-degree
   `subgraphFamilyMaxEdgeDeg` (`Y^*`), the deletion-robust event `deletionRobustEvent`
   (`\cE(r, t)`), exact expectations under `G(V, q)`, and `3`-clique bridges via
   `cliqueGraphFamily`.
2. **Exact-edge discrepancy counterexample**:
   `deletion_literal_exact_edge_counterexample` demonstrates on `SimpleGraph (Fin 3)` that the
   literal wording `"for every graph F with r edges"` is vacuous (`= Set.univ`) when `r > 0` is
   not a natural number.
3. **Repaired deletion-method inequalities**:
   deterministic event inclusion `setOf_subgraphFamilyCount_ge_subset` (over graphs `F` with at
   most `r` edges) and exponential upper-tail bound `measureReal_deletionRobustEvent_le_exp`.

## Main declarations

- `Papers.«arxiv-2405.13914».cliqueGraphFamily`,
  `Papers.«arxiv-2405.13914».subgraphFamilyCount`,
  `Papers.«arxiv-2405.13914».subgraphFamilyCount_cliqueGraphFamily_three`,
  `Papers.«arxiv-2405.13914».integral_subgraphFamilyCount_binomialRandom`,
  `Papers.«arxiv-2405.13914».integral_subgraphFamilyCount_eq_card_mul_pow`
- `Papers.«arxiv-2405.13914».subgraphFamilyMaxEdgeDeg`,
  `Papers.«arxiv-2405.13914».subgraphFamilyMaxEdgeDeg_le_of_forall_adj`,
  `Papers.«arxiv-2405.13914».subgraphFamilyMaxEdgeDeg_cliqueGraphFamily_three_le`
- `Papers.«arxiv-2405.13914».deletionRobustEvent`,
  `Papers.«arxiv-2405.13914».deletion_literal_exact_edge_counterexample`,
  `Papers.«arxiv-2405.13914».setOf_subgraphFamilyCount_ge_subset`,
  `Papers.«arxiv-2405.13914».measureReal_deletionRobustEvent_le_exp`

## Source correspondence

Corresponds to Section 3 of `arXiv:2405.13914v2`:
- Section 3 (`\label{def:X}`, `\label{def:Y}`, `\label{deletion}`, `\label{eq:Ert:deletion}`):
  `subgraphFamilyCount`, `subgraphFamilyMaxEdgeDeg`, `deletionRobustEvent`,
  `setOf_subgraphFamilyCount_ge_subset`, `measureReal_deletionRobustEvent_le_exp`.

## Formalization notes

In `arXiv:2405.13914v2` (`\label{deletion}`), `\cE(r, t)` is stated for every graph `F` with
exactly `r` edges (`r > 0`), and subsequently instantiated at `r = 4 ω₀ |T| log n` (which need
not be an integer). When `r` is not a natural number (or exceeds `n.choose 2`), no graph `F` has
exactly `r` edges, making the literal event equal to `Set.univ` of probability `1`
(`deletion_literal_exact_edge_counterexample`). Defining `deletionRobustEvent` over all graphs `F`
with `(F.edgeSet.ncard : ℝ) ≤ r` restores both assertions for all real `r, t > 0`.
-/

public section

namespace Papers.arxiv_2405_13914

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Subgraph-family counts, edge co-degrees, and deletion-robust events -/

/-- Finite family of spanning clique graphs `{cliqueGraph t | t ∈ T₀}` requiring no decidability
instances on `V` or `SimpleGraph V`. -/
noncomputable def cliqueGraphFamily {V : Type*} (T₀ : Finset (Finset V)) :
    Finset (SimpleGraph V) := by
  classical exact T₀.image cliqueGraph

@[simp, grind =]
theorem mem_cliqueGraphFamily {V : Type*} {T₀ : Finset (Finset V)} {W : SimpleGraph V} :
    W ∈ cliqueGraphFamily T₀ ↔ ∃ t ∈ T₀, cliqueGraph t = W := by
  classical
  unfold cliqueGraphFamily
  exact Finset.mem_image

/-- Cardinality of `cliqueGraphFamily T₀` when every member of `T₀` has size at least `2`. -/
theorem card_cliqueGraphFamily {V : Type*} {T₀ : Finset (Finset V)}
    (h2 : ∀ t ∈ T₀, 2 ≤ #t) :
    #(cliqueGraphFamily T₀) = #T₀ := by
  classical
  unfold cliqueGraphFamily
  refine Finset.card_image_of_injOn fun s hs t ht hst ↦ ?_
  exact (cliqueGraph_eq_iff (h2 s hs) (h2 t ht)).mp hst

/-- Every graph in `cliqueGraphFamily T₀` has `3` edges when every `t ∈ T₀` has size `3`. -/
theorem forall_ncard_edgeSet_cliqueGraphFamily_three {V : Type*} {T₀ : Finset (Finset V)}
    (h3 : ∀ t ∈ T₀, #t = 3) :
    ∀ W ∈ cliqueGraphFamily T₀, W.edgeSet.ncard = 3 := by
  intro W hW
  obtain ⟨t, ht, rfl⟩ := mem_cliqueGraphFamily.mp hW
  rw [ncard_edgeSet_cliqueGraph, h3 t ht]
  decide

/-- Number `X` of graphs in a finite family `S` contained as spanning subgraphs in `G`. -/
noncomputable def subgraphFamilyCount {V : Type*} (S : Finset (SimpleGraph V))
    (G : SimpleGraph V) : ℕ := by
  classical exact #(S.filter (· ≤ G))

/-- Unfolding lemma for `subgraphFamilyCount`. -/
theorem subgraphFamilyCount_def {V : Type*} (S : Finset (SimpleGraph V))
    (G : SimpleGraph V) [DecidablePred (· ≤ G)] :
    subgraphFamilyCount S G = #(S.filter (· ≤ G)) := by
  classical
  unfold subgraphFamilyCount
  convert rfl

@[simp, grind =]
theorem subgraphFamilyCount_empty {V : Type*} (G : SimpleGraph V) :
    subgraphFamilyCount ∅ G = 0 := by
  classical simp [subgraphFamilyCount_def]

/-- For a family `T₀` of `3`-element vertex sets, `subgraphFamilyCount` on `cliqueGraphFamily T₀`
counts the members of `T₀` that form `3`-cliques in `G`. -/
theorem subgraphFamilyCount_cliqueGraphFamily_three {V : Type*} [DecidableEq V]
    {T₀ : Finset (Finset V)} (h3 : ∀ t ∈ T₀, #t = 3) (G : SimpleGraph V) [DecidableRel G.Adj] :
    subgraphFamilyCount (cliqueGraphFamily T₀) G = #(T₀.filter (G.IsNClique 3 ·)) := by
  classical
  rw [subgraphFamilyCount_def]
  have hfeq : cliqueGraphFamily T₀ = T₀.image cliqueGraph := by
    unfold cliqueGraphFamily; convert rfl
  rw [hfeq, Finset.filter_image]
  rw [Finset.card_image_of_injOn fun s hs t ht hst ↦ by
    have hs3 := h3 s (Finset.mem_filter.mp hs).1
    have ht3 := h3 t (Finset.mem_filter.mp ht).1
    exact (cliqueGraph_eq_iff (by omega) (by omega)).mp hst]
  congr 1
  ext t
  simp only [Finset.mem_filter, cliqueGraph_le_iff, isNClique_iff]
  exact ⟨fun ⟨ht, hcl⟩ ↦ ⟨ht, hcl, h3 t ht⟩, fun ⟨ht, hcl, _⟩ ↦ ⟨ht, hcl⟩⟩

private lemma integral_sum_ind_binomialRandom_del {V ι : Type*} [Finite V]
    (q : unitInterval) (U : Finset ι) (P : ι → Set (SimpleGraph V)) :
    ∫ G : SimpleGraph V,
        (∑ i ∈ U, (P i).indicator (1 : SimpleGraph V → ℝ) G) ∂G(V, q) =
      ∑ i ∈ U, (G(V, q)).real (P i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun G : SimpleGraph V ↦
        ∑ i ∈ insert a s, (P i).indicator (1 : SimpleGraph V → ℝ) G) =
      (fun G ↦ (P a).indicator (1 : SimpleGraph V → ℝ) G +
        ∑ i ∈ s, (P i).indicator (1 : SimpleGraph V → ℝ) G) :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hsum, integral_add (integrable_binomialRandom_of_finite _ q)
      (integrable_binomialRandom_of_finite _ q),
      integral_indicator_one (Set.toFinite _).measurableSet, ih, Finset.sum_insert ha]

/-- Exact expected value of `subgraphFamilyCount S G` under `G(V, q)`. -/
theorem integral_subgraphFamilyCount_binomialRandom {V : Type*} [Finite V]
    (S : Finset (SimpleGraph V)) (q : unitInterval) :
    ∫ G : SimpleGraph V, (subgraphFamilyCount S G : ℝ) ∂G(V, q) =
      ∑ W ∈ S, (q : ℝ) ^ W.edgeSet.ncard := by
  classical
  have hfun : (fun G : SimpleGraph V ↦ (subgraphFamilyCount S G : ℝ)) =
      fun G ↦ ∑ W ∈ S, ({G' : SimpleGraph V | W ≤ G'} : Set _).indicator
        (1 : SimpleGraph V → ℝ) G := by
    ext G
    rw [subgraphFamilyCount_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    by_cases hW : W ≤ G <;> simp [hW]
  rw [hfun, integral_sum_ind_binomialRandom_del]
  exact Finset.sum_congr rfl fun W _ ↦ binomialRandom_real_le q (Set.toFinite _)

/-- Expected value of `subgraphFamilyCount S G` when every member of `S` has `k` edges. -/
theorem integral_subgraphFamilyCount_eq_card_mul_pow {V : Type*} [Finite V]
    {S : Finset (SimpleGraph V)} {k : ℕ} (hS : ∀ W ∈ S, W.edgeSet.ncard = k)
    (q : unitInterval) :
    ∫ G : SimpleGraph V, (subgraphFamilyCount S G : ℝ) ∂G(V, q) =
      (#S : ℝ) * (q : ℝ) ^ k := by
  rw [integral_subgraphFamilyCount_binomialRandom,
    Finset.sum_congr rfl fun W hW ↦ by rw [hS W hW], Finset.sum_const, nsmul_eq_mul]

/-- Maximum edge co-degree `Y^*` of a subgraph family `S` inside `G`: the maximum over all
non-diagonal pairs `e : Sym2 V` of the number of graphs `W ∈ S` with `e ∈ W.edgeSet` and `W ≤ G`
(equal to `0` when `Fintype.card V < 2`). -/
noncomputable def subgraphFamilyMaxEdgeDeg {V : Type*} [Fintype V]
    (S : Finset (SimpleGraph V)) (G : SimpleGraph V) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Sym2 V)).filter (¬ ·.IsDiag)).sup
    fun e ↦ #(S.filter fun W ↦ e ∈ W.edgeSet ∧ W ≤ G)

/-- Unfolding lemma for `subgraphFamilyMaxEdgeDeg`. -/
theorem subgraphFamilyMaxEdgeDeg_def {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (SimpleGraph V)) (G : SimpleGraph V)
    [∀ e : Sym2 V, DecidablePred (fun W : SimpleGraph V ↦ e ∈ W.edgeSet ∧ W ≤ G)] :
    subgraphFamilyMaxEdgeDeg S G =
      ((Finset.univ : Finset (Sym2 V)).filter (¬ ·.IsDiag)).sup
        fun e ↦ #(S.filter fun W ↦ e ∈ W.edgeSet ∧ W ≤ G) := by
  classical
  unfold subgraphFamilyMaxEdgeDeg
  convert rfl

/-- Pointwise upper-bound criterion for `subgraphFamilyMaxEdgeDeg` over distinct vertex pairs. -/
theorem subgraphFamilyMaxEdgeDeg_le_of_forall_adj {V : Type*} [Fintype V]
    {S : Finset (SimpleGraph V)} {G : SimpleGraph V} {m : ℕ}
    (h : ∀ u v : V, u ≠ v →
      {W : SimpleGraph V | W ∈ S ∧ W.Adj u v ∧ W ≤ G}.ncard ≤ m) :
    subgraphFamilyMaxEdgeDeg S G ≤ m := by
  classical
  rw [subgraphFamilyMaxEdgeDeg_def]
  refine Finset.sup_le fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v
  have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using (Finset.mem_filter.mp he).2
  have heq : ((S.filter fun W ↦ s(u, v) ∈ W.edgeSet ∧ W ≤ G) : Set (SimpleGraph V)) =
      {W : SimpleGraph V | W ∈ S ∧ W.Adj u v ∧ W ≤ G} := by
    ext W; simp [mem_edgeSet]
  rw [← Set.ncard_coe_finset, heq]
  exact h u v huv

/-- For any family `T₀` of `3`-element vertex sets, if every pair of distinct vertices has at most
`ω₀` common neighbors in `G` (`0 ≤ ω₀`), then
`subgraphFamilyMaxEdgeDeg (cliqueGraphFamily T₀) G` is at most `ω₀`. -/
theorem subgraphFamilyMaxEdgeDeg_cliqueGraphFamily_three_le {V : Type*} [Fintype V]
    {T₀ : Finset (Finset V)} (h3 : ∀ t ∈ T₀, #t = 3)
    {G : SimpleGraph V} {ω₀ : ℝ} (hω₀ : 0 ≤ ω₀)
    (hcomm : ∀ x y : V, x ≠ y → ((G.neighborSet x ∩ G.neighborSet y).ncard : ℝ) ≤ ω₀) :
    (subgraphFamilyMaxEdgeDeg (cliqueGraphFamily T₀) G : ℝ) ≤ ω₀ := by
  classical
  refine (Nat.cast_le.mpr (subgraphFamilyMaxEdgeDeg_le_of_forall_adj (m := ⌊ω₀⌋₊) ?_)).trans
    (Nat.floor_le hω₀)
  intro u v huv
  have hsub : {W : SimpleGraph V | W ∈ cliqueGraphFamily T₀ ∧ W.Adj u v ∧ W ≤ G} ⊆
      (fun z : V ↦ cliqueGraph {u, v, z}) '' (G.neighborSet u ∩ G.neighborSet v) := by
    rintro W ⟨hW, hadj, hWG⟩
    obtain ⟨t, htT₀, rfl⟩ := mem_cliqueGraphFamily.mp hW
    obtain ⟨_, hut, hvt⟩ := cliqueGraph_adj.mp hadj
    have hcard_sdiff : #(t \ {u, v}) = 1 := by
      have hsub_uv : ({u, v} : Finset V) ⊆ t := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hut
        · exact (Finset.mem_singleton.mp hx') ▸ hvt
      rw [Finset.card_sdiff_of_subset hsub_uv, h3 t htT₀, Finset.card_pair huv]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard_sdiff
    have hzt : z ∈ t \ {u, v} := hz ▸ Finset.mem_singleton_self z
    obtain ⟨hzt_mem, hz_not⟩ := Finset.mem_sdiff.mp hzt
    have hzu : z ≠ u := fun h ↦ hz_not (by simp [h])
    have hzv : z ≠ v := fun h ↦ hz_not (by simp [h])
    have ht_eq : t = {u, v, z} := by
      ext w
      by_cases hwu : w = u
      · subst hwu; simp [hut]
      · by_cases hwv : w = v
        · subst hwv; simp [hvt]
        · have hw_iff : w ∈ t ↔ w ∈ t \ {u, v} := by simp [hwu, hwv]
          rw [hw_iff, hz]
          simp [hwu, hwv]
    have hcl := cliqueGraph_le_iff.mp hWG
    refine ⟨z, ⟨hcl hut hzt_mem hzu.symm, hcl hvt hzt_mem hzv.symm⟩, ?_⟩
    rw [ht_eq]
  calc
    {W : SimpleGraph V | W ∈ cliqueGraphFamily T₀ ∧ W.Adj u v ∧ W ≤ G}.ncard
      ≤ ((fun z : V ↦ cliqueGraph {u, v, z}) '' (G.neighborSet u ∩ G.neighborSet v)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (G.neighborSet u ∩ G.neighborSet v).ncard := Set.ncard_image_le (Set.toFinite _)
    _ ≤ ⌊ω₀⌋₊ := Nat.le_floor (hcomm u v huv)

/-- Deletion-robust event `\cE(r, t)`: for every graph `F` with at most `r` edges, `G \ F` still
contains at least `𝔼[X] + t / 2` members of `S`. -/
noncomputable def deletionRobustEvent {V : Type*}
    (S : Finset (SimpleGraph V)) (q : unitInterval) (r t : ℝ) : Set (SimpleGraph V) :=
  {G : SimpleGraph V | ∀ F : SimpleGraph V, (F.edgeSet.ncard : ℝ) ≤ r →
    (∫ G', (subgraphFamilyCount S G' : ℝ) ∂G(V, q)) + t / 2 ≤
      (subgraphFamilyCount S (G \ F) : ℝ)}

/-- Unfolding lemma for `deletionRobustEvent`. -/
theorem deletionRobustEvent_def {V : Type*}
    (S : Finset (SimpleGraph V)) (q : unitInterval) (r t : ℝ) :
    deletionRobustEvent S q r t =
      {G : SimpleGraph V | ∀ F : SimpleGraph V, (F.edgeSet.ncard : ℝ) ≤ r →
        (∫ G', (subgraphFamilyCount S G' : ℝ) ∂G(V, q)) + t / 2 ≤
          (subgraphFamilyCount S (G \ F) : ℝ)} := by
  unfold deletionRobustEvent
  rfl

@[simp, grind =]
theorem mem_deletionRobustEvent {V : Type*}
    {S : Finset (SimpleGraph V)} {q : unitInterval} {r t : ℝ} {G : SimpleGraph V} :
    G ∈ deletionRobustEvent S q r t ↔
      ∀ F : SimpleGraph V, (F.edgeSet.ncard : ℝ) ≤ r →
        (∫ G', (subgraphFamilyCount S G' : ℝ) ∂G(V, q)) + t / 2 ≤
          (subgraphFamilyCount S (G \ F) : ℝ) := by
  rw [deletionRobustEvent_def]
  rfl

/-! ### 2. Exact-edge counterexample and the Janson–Ruciński deletion method -/

/-- Counterexample to the literal exact-edge wording `"for every graph F with r edges"` at a
non-integer `r > 0`: on `Fin 3` with `k = 3`, `S = {⊤}`, `q = 1 / 2`, `t = 1`, and `r = 3 / 2`,
no graph `F` has `(F.edgeSet.ncard : ℝ) = r`, so the literal event equals `Set.univ` of
probability `1`, strictly exceeding `exp (- r t / (k (2 𝔼[X] + t)))`. -/
theorem deletion_literal_exact_edge_counterexample :
    let S : Finset (SimpleGraph (Fin 3)) := {⊤}
    let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let r : ℝ := 3 / 2
    let t : ℝ := 1
    let literalEvent : Set (SimpleGraph (Fin 3)) :=
      {G : SimpleGraph (Fin 3) | ∀ F : SimpleGraph (Fin 3), (F.edgeSet.ncard : ℝ) = r →
        (∫ G', (subgraphFamilyCount S G' : ℝ) ∂G(Fin 3, q)) + t / 2 ≤
          (subgraphFamilyCount S (G \ F) : ℝ)}
    (∀ W ∈ S, W.edgeSet.ncard = 3) ∧ 0 < r ∧ 0 < t ∧
      literalEvent = Set.univ ∧
      Real.exp (-(r * t) / ((3 : ℝ) *
        (2 * (∫ G', (subgraphFamilyCount S G' : ℝ) ∂G(Fin 3, q)) + t))) <
        (G(Fin 3, q)).real literalEvent := by
  intro S q r t literalEvent
  have hS : ∀ W ∈ S, W.edgeSet.ncard = 3 := by
    intro W hW
    rw [Finset.mem_singleton.mp hW]
    have htop : (⊤ : SimpleGraph (Fin 3)) = cliqueGraph Finset.univ := by ext u v; simp
    rw [htop, ncard_edgeSet_cliqueGraph, Finset.card_fin]
    decide
  have huniv : literalEvent = Set.univ := by
    ext G
    simp only [literalEvent, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro F hF
    have hr_val : r = 3 / 2 := rfl
    rw [hr_val] at hF
    have hnat : 2 * F.edgeSet.ncard = 3 := by
      have hmul : (2 : ℝ) * (F.edgeSet.ncard : ℝ) = 3 := by linarith
      exact_mod_cast hmul
    omega
  refine ⟨hS, by norm_num [r], by norm_num [t], huniv, ?_⟩
  rw [huniv, probReal_univ]
  have hμ : 0 ≤ ∫ G', (subgraphFamilyCount S G' : ℝ) ∂G(Fin 3, q) :=
    integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hneg : -(r * t) / ((3 : ℝ) *
      (2 * (∫ G', (subgraphFamilyCount S G' : ℝ) ∂G(Fin 3, q)) + t)) < 0 := by
    refine div_neg_of_neg_of_pos (by norm_num [r, t]) ?_
    have ht_pos : (0 : ℝ) < t := by norm_num [t]
    positivity
  exact Real.exp_lt_one_iff.mpr hneg

/-- Deterministic deletion-method event inclusion: for any subgraph family `S` and `0 < r`,
`{G | 𝔼[X] + t ≤ X(G)} ⊆ deletionRobustEvent S q r t ∪ {G | t / (2 r) < Y^*(G)}`. -/
theorem setOf_subgraphFamilyCount_ge_subset {V : Type*} [Fintype V]
    (S : Finset (SimpleGraph V)) (q : unitInterval) {r t : ℝ} (hr : 0 < r) :
    {G : SimpleGraph V |
      (∫ G', (subgraphFamilyCount S G' : ℝ) ∂G(V, q)) + t ≤ (subgraphFamilyCount S G : ℝ)} ⊆
    deletionRobustEvent S q r t ∪
      {G : SimpleGraph V | t / (2 * r) < (subgraphFamilyMaxEdgeDeg S G : ℝ)} := by
  classical
  intro G hG
  by_cases hY : t / (2 * r) < (subgraphFamilyMaxEdgeDeg S G : ℝ)
  · exact Or.inr hY
  · refine Or.inl ?_
    rw [mem_deletionRobustEvent]
    intro F hFr
    push Not at hY
    have hsub : S.filter (· ≤ G) ⊆
        S.filter (· ≤ G \ F) ∪
          F.edgeFinset.biUnion (fun e ↦ S.filter fun W ↦ e ∈ W.edgeSet ∧ W ≤ G) := by
      intro W hW
      obtain ⟨hWS, hWG⟩ := Finset.mem_filter.mp hW
      rw [Finset.mem_union]
      by_cases hWGF : W ≤ G \ F
      · exact Or.inl (Finset.mem_filter.mpr ⟨hWS, hWGF⟩)
      · refine Or.inr ?_
        have hnot : ¬ ∀ ⦃u v : V⦄, W.Adj u v → (G \ F).Adj u v := hWGF
        push Not at hnot
        obtain ⟨u, v, hadjW, hnotGF⟩ := hnot
        have hadjF : F.Adj u v := by
          by_contra hFuv
          apply hnotGF
          rw [sdiff_adj]
          exact ⟨hWG hadjW, hFuv⟩
        exact Finset.mem_biUnion.mpr ⟨s(u, v), mem_edgeFinset.mpr hadjF,
          Finset.mem_filter.mpr ⟨hWS, hadjW, hWG⟩⟩
    have hdeg_le : ∀ e ∈ F.edgeFinset,
        #(S.filter fun W ↦ e ∈ W.edgeSet ∧ W ≤ G) ≤ subgraphFamilyMaxEdgeDeg S G := by
      intro e he
      rw [subgraphFamilyMaxEdgeDeg_def]
      refine Finset.le_sup (f := fun e' ↦ #(S.filter fun W ↦ e' ∈ W.edgeSet ∧ W ≤ G)) ?_
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ e,
        F.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he)⟩
    have hcard_nat : subgraphFamilyCount S G ≤
        subgraphFamilyCount S (G \ F) + F.edgeSet.ncard * subgraphFamilyMaxEdgeDeg S G := by
      rw [subgraphFamilyCount_def, subgraphFamilyCount_def]
      calc
        #(S.filter (· ≤ G))
          ≤ #(S.filter (· ≤ G \ F) ∪
              F.edgeFinset.biUnion (fun e ↦ S.filter fun W ↦ e ∈ W.edgeSet ∧ W ≤ G)) :=
            Finset.card_le_card hsub
        _ ≤ #(S.filter (· ≤ G \ F)) +
              #(F.edgeFinset.biUnion (fun e ↦ S.filter fun W ↦ e ∈ W.edgeSet ∧ W ≤ G)) :=
            Finset.card_union_le _ _
        _ ≤ #(S.filter (· ≤ G \ F)) +
              ∑ e ∈ F.edgeFinset, #(S.filter fun W ↦ e ∈ W.edgeSet ∧ W ≤ G) :=
            Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ #(S.filter (· ≤ G \ F)) + ∑ _ ∈ F.edgeFinset, subgraphFamilyMaxEdgeDeg S G :=
            Nat.add_le_add_left (Finset.sum_le_sum hdeg_le) _
        _ = #(S.filter (· ≤ G \ F)) + F.edgeSet.ncard * subgraphFamilyMaxEdgeDeg S G := by
            rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset F.edgeFinset, coe_edgeFinset]
    have hcard_real : (subgraphFamilyCount S G : ℝ) ≤
        (subgraphFamilyCount S (G \ F) : ℝ) +
          (F.edgeSet.ncard : ℝ) * (subgraphFamilyMaxEdgeDeg S G : ℝ) := by
      exact_mod_cast hcard_nat
    have hprod : (F.edgeSet.ncard : ℝ) * (subgraphFamilyMaxEdgeDeg S G : ℝ) ≤ t / 2 := by
      calc
        (F.edgeSet.ncard : ℝ) * (subgraphFamilyMaxEdgeDeg S G : ℝ)
          ≤ r * (t / (2 * r)) :=
            mul_le_mul hFr hY (Nat.cast_nonneg _) hr.le
        _ = t / 2 := by field_simp [hr.ne']
    have hG' : (∫ G', (subgraphFamilyCount S G' : ℝ) ∂G(V, q)) + t ≤
        (subgraphFamilyCount S G : ℝ) := hG
    linarith

private lemma edgeSet_finsetSup_del {V ι : Type*} (J : Finset ι) (f : ι → SimpleGraph V) :
    (J.sup f).edgeSet = ⋃ i ∈ J, (f i).edgeSet := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, edgeSet_sup, ih]
    ext e; simp

private lemma ncard_edgeSet_finsetSup_le_del {V ι : Type*} (J : Finset ι)
    (f : ι → SimpleGraph V) :
    (J.sup f).edgeSet.ncard ≤ ∑ i ∈ J, (f i).edgeSet.ncard := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, edgeSet_sup, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private lemma ncard_edgeSet_finsetSup_eq_del {V ι : Type*} [Finite V] (J : Finset ι)
    (f : ι → SimpleGraph V)
    (hdisj : (J : Set ι).Pairwise fun i j ↦ Disjoint (f i).edgeSet (f j).edgeSet) :
    (J.sup f).edgeSet.ncard = ∑ i ∈ J, (f i).edgeSet.ncard := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs_disj : (s : Set ι).Pairwise fun i j ↦ Disjoint (f i).edgeSet (f j).edgeSet :=
      hdisj.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have ha_disj : Disjoint (f a).edgeSet (s.sup f).edgeSet := by
      rw [edgeSet_finsetSup_del, Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (fun h ↦ ha (h ▸ hi))
    rw [Finset.sup_insert, edgeSet_sup, Set.ncard_union_eq ha_disj (Set.toFinite _)
      (Set.toFinite _), ih hs_disj, Finset.sum_insert ha]

private lemma le_sdiff_iff_le_and_disjoint_edgeSet {V : Type*}
    {W G F : SimpleGraph V} :
    W ≤ G \ F ↔ W ≤ G ∧ Disjoint W.edgeSet F.edgeSet := by
  constructor
  · intro h
    refine ⟨h.trans sdiff_le, Set.disjoint_left.mpr fun e heW heF ↦ ?_⟩
    induction e using Sym2.ind with | _ u v
    have hadj := h heW
    rw [sdiff_adj] at hadj
    exact hadj.2 heF
  · rintro ⟨hWG, hdisj⟩ u v hadjW
    rw [sdiff_adj]
    refine ⟨hWG hadjW, fun hadjF ↦ ?_⟩
    exact Set.disjoint_left.mp hdisj
      (show s(u, v) ∈ W.edgeSet by rwa [mem_edgeSet])
      (show s(u, v) ∈ F.edgeSet by rwa [mem_edgeSet])

/-- Exponential upper bound for the Janson–Ruciński deletion-robust event: if every graph in `S`
has `k ≥ 1` edges and `0 < r`, `0 < t`, then
`ℙ(\cE(r, t)) ≤ exp (- r t / (k (2 𝔼[X] + t)))`. -/
theorem measureReal_deletionRobustEvent_le_exp {V : Type*} [Finite V]
    {S : Finset (SimpleGraph V)} {k : ℕ} (hk : 1 ≤ k)
    (hS : ∀ W ∈ S, W.edgeSet.ncard = k) (q : unitInterval)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    (G(V, q)).real (deletionRobustEvent S q r t) ≤
      Real.exp (-(r * t) / ((k : ℝ) *
        (2 * (∫ G', (subgraphFamilyCount S G' : ℝ) ∂G(V, q)) + t))) := by
  cases nonempty_fintype V
  classical
  set μ : ℝ := ∫ G', (subgraphFamilyCount S G' : ℝ) ∂G(V, q)
  have hμ_eq : μ = (#S : ℝ) * (q : ℝ) ^ k := integral_subgraphFamilyCount_eq_card_mul_pow hS q
  have hμ_nn : 0 ≤ μ := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  set m : ℝ := μ + t / 2
  have hm_pos : 0 < m := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set s : ℕ := ⌊r / (k : ℝ)⌋₊
  have hs_le : (s : ℝ) * (k : ℝ) ≤ r :=
    (le_div_iff₀ hk_pos).mp (Nat.floor_le (div_nonneg hr.le hk_pos.le))
  have hr_le_succ : r / (k : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one (r / (k : ℝ))).le
  let supTuple : ∀ {p : ℕ}, (Fin p → S) → SimpleGraph V :=
    fun w ↦ Finset.univ.sup fun i ↦ (w i).1
  let disjPred : ∀ {p : ℕ}, (Fin p → S) → Prop :=
    fun w ↦ Pairwise fun i j ↦ Disjoint (w i).1.edgeSet (w j).1.edgeSet
  let disjointTuples : ∀ (p : ℕ), SimpleGraph V → Finset (Fin p → S) :=
    fun p G ↦ Finset.univ.filter fun w : Fin p → S ↦ supTuple w ≤ G ∧ disjPred w
  have hcons_iff : ∀ {p : ℕ} (G : SimpleGraph V) (x : S) (w : Fin p → S),
      Fin.cons x w ∈ disjointTuples (p + 1) G ↔
        w ∈ disjointTuples p G ∧ x.1 ≤ G \ supTuple w := by
    intro p G x w
    simp only [disjointTuples, Finset.mem_filter, Finset.mem_univ, true_and, supTuple,
      Finset.sup_le_iff, le_sdiff_iff_le_and_disjoint_edgeSet, disjPred]
    constructor
    · rintro ⟨hle, hpw⟩
      refine ⟨⟨fun i _ ↦ ?_, fun i j hij ↦ ?_⟩, ?_, ?_⟩
      · simpa using hle i.succ trivial
      · have hne : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_inj.mp h)
        simpa using hpw hne
      · simpa using hle 0 trivial
      · rw [edgeSet_finsetSup_del, Set.disjoint_iUnion₂_right]
        intro i _
        have hne : (0 : Fin (p + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
        simpa using hpw hne
    · rintro ⟨⟨hw_le, hw_pw⟩, hxG, hx_disj⟩
      rw [edgeSet_finsetSup_del, Set.disjoint_iUnion₂_right] at hx_disj
      refine ⟨fun i _ ↦ ?_, fun i j ↦ ?_⟩
      · refine Fin.cases ?_ (fun i' ↦ ?_) i
        · simpa using hxG
        · simpa using hw_le i' trivial
      · refine Fin.cases ?_ (fun i' ↦ ?_) i
        · refine Fin.cases (fun h0 ↦ False.elim (h0 rfl)) (fun j' _ ↦ ?_) j
          simpa using hx_disj j' (Finset.mem_univ _)
        · refine Fin.cases (fun _ ↦ ?_) (fun j' hne ↦ ?_) j
          · simpa using (hx_disj i' (Finset.mem_univ _)).symm
          · have hij' : i' ≠ j' := fun h ↦ hne (congrArg Fin.succ h)
            simpa using hw_pw hij'
  have hfiber_card : ∀ {H : SimpleGraph V},
      #(Finset.univ.filter fun x : S ↦ x.1 ≤ H) = subgraphFamilyCount S H := by
    intro H
    rw [subgraphFamilyCount_def]
    refine Finset.card_bij (fun x _ ↦ x.1)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun W hW ↦ ⟨⟨W, (Finset.mem_filter.mp hW).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hW).2⟩, rfl⟩)
  have htuple_lower : ∀ {G : SimpleGraph V}, G ∈ deletionRobustEvent S q r t →
      ∀ p : ℕ, p ≤ s + 1 → m ^ p ≤ (#(disjointTuples p G) : ℝ) := by
    intro G hGE p hp
    rw [mem_deletionRobustEvent] at hGE
    induction p with
    | zero =>
      have hcard0 : #(disjointTuples 0 G) = 1 := by
        have heq0 : disjointTuples 0 G = Finset.univ := by
          ext w
          simp [disjointTuples, supTuple, disjPred, Pairwise]
        rw [heq0, Finset.card_univ, Fintype.card_unique]
      simp [hcard0]
    | succ p ih =>
      have hp_s : p ≤ s := by omega
      let sig := (disjointTuples p G).sigma
        fun w ↦ Finset.univ.filter fun x : S ↦ x.1 ≤ G \ supTuple w
      have hbij : #(disjointTuples (p + 1) G) = #sig := by
        symm
        refine Finset.card_bij (fun y _ ↦ Fin.cons y.2 y.1)
          (fun y hy ↦ ?_)
          (fun y₁ _ y₂ _ heq ↦ ?_)
          (fun w hw ↦ ?_)
        · obtain ⟨hw, hx⟩ := Finset.mem_sigma.mp hy
          exact (hcons_iff G y.2 y.1).mpr ⟨hw, (Finset.mem_filter.mp hx).2⟩
        · have h0 : y₁.2 = y₂.2 := by simpa using congrFun heq 0
          have htail : y₁.1 = y₂.1 := funext fun i ↦ by simpa using congrFun heq i.succ
          cases y₁; cases y₂; simp_all
        · let x : S := w 0
          let w' : Fin p → S := fun i ↦ w i.succ
          have hcons_eq : Fin.cons x w' = w := Fin.cons_self_tail w
          rw [← hcons_eq] at hw
          obtain ⟨hw', hx⟩ := (hcons_iff G x w').mp hw
          exact ⟨⟨w', x⟩,
            Finset.mem_sigma.mpr ⟨hw', Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩, hcons_eq⟩
      rw [hbij, Finset.card_sigma, Nat.cast_sum]
      have hterm_ge : ∀ w ∈ disjointTuples p G,
          m ≤ (#(Finset.univ.filter fun x : S ↦ x.1 ≤ G \ supTuple w) : ℝ) := by
        intro w _
        rw [hfiber_card]
        have hnc : (supTuple w).edgeSet.ncard ≤ p * k := by
          calc
            (supTuple w).edgeSet.ncard ≤ ∑ i : Fin p, (w i).1.edgeSet.ncard :=
              ncard_edgeSet_finsetSup_le_del Finset.univ _
            _ = ∑ _ : Fin p, k := Finset.sum_congr rfl fun i _ ↦ hS (w i).1 (w i).2
            _ = p * k := by simp
        have hnc_r : ((supTuple w).edgeSet.ncard : ℝ) ≤ r := by
          have hpk : ((p * k : ℕ) : ℝ) ≤ (s : ℝ) * (k : ℝ) := by
            rw [Nat.cast_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp_s) (Nat.cast_nonneg k)
          exact (by exact_mod_cast hnc :
            ((supTuple w).edgeSet.ncard : ℝ) ≤ ((p * k : ℕ) : ℝ)).trans (hpk.trans hs_le)
        exact hGE (supTuple w) hnc_r
      calc
        m ^ (p + 1) = m ^ p * m := pow_succ m p
        _ ≤ (#(disjointTuples p G) : ℝ) * m :=
            mul_le_mul_of_nonneg_right (ih (by omega)) hm_pos.le
        _ = ∑ _ ∈ disjointTuples p G, m := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ disjointTuples p G,
              (#(Finset.univ.filter fun x : S ↦ x.1 ≤ G \ supTuple w) : ℝ) :=
            Finset.sum_le_sum hterm_ge
  let P_disj : Finset (Fin (s + 1) → S) := Finset.univ.filter disjPred
  have hexp_le : ∫ G : SimpleGraph V, (#(disjointTuples (s + 1) G) : ℝ) ∂G(V, q) ≤
      μ ^ (s + 1) := by
    have hfun : (fun G : SimpleGraph V ↦ (#(disjointTuples (s + 1) G) : ℝ)) =
        fun G ↦ ∑ w ∈ P_disj, ({G' : SimpleGraph V | supTuple w ≤ G'} : Set _).indicator
          (1 : SimpleGraph V → ℝ) G := by
      ext G
      have hfilt : P_disj.filter (fun w ↦ supTuple w ≤ G) = disjointTuples (s + 1) G := by
        ext w; simp [P_disj, disjointTuples, and_comm]
      rw [← hfilt, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : supTuple w ≤ G <;> simp [hw]
    rw [hfun, integral_sum_ind_binomialRandom_del]
    have hprob : ∀ w ∈ P_disj,
        (G(V, q)).real {G : SimpleGraph V | supTuple w ≤ G} = (q : ℝ) ^ ((s + 1) * k) := by
      intro w hw
      have hpw : (((Finset.univ : Finset (Fin (s + 1))) : Set (Fin (s + 1)))).Pairwise
          fun i j ↦ Disjoint (w i).1.edgeSet (w j).1.edgeSet :=
        fun i _ j _ hij ↦ (Finset.mem_filter.mp hw).2 hij
      have hnc : (supTuple w).edgeSet.ncard = (s + 1) * k := by
        rw [ncard_edgeSet_finsetSup_eq_del Finset.univ _ hpw]
        have hconst : ∑ i : Fin (s + 1), (w i).1.edgeSet.ncard = ∑ _ : Fin (s + 1), k :=
          Finset.sum_congr rfl fun i _ ↦ hS (w i).1 (w i).2
        rw [hconst, Finset.sum_const, Finset.card_fin, smul_eq_mul]
      rw [binomialRandom_real_le q (Set.toFinite _), hnc]
    rw [Finset.sum_congr rfl hprob, Finset.sum_const, nsmul_eq_mul]
    have hcard_P : #P_disj ≤ (#S) ^ (s + 1) := by
      calc
        #P_disj ≤ #(Finset.univ : Finset (Fin (s + 1) → S)) := Finset.card_le_univ _
        _ = (#S) ^ (s + 1) := by simp
    have hcard_real : (#P_disj : ℝ) ≤ (#S : ℝ) ^ (s + 1) := by exact_mod_cast hcard_P
    calc
      (#P_disj : ℝ) * (q : ℝ) ^ ((s + 1) * k)
        ≤ (#S : ℝ) ^ (s + 1) * (q : ℝ) ^ ((s + 1) * k) :=
          mul_le_mul_of_nonneg_right hcard_real (pow_nonneg q.2.1 _)
      _ = ((#S : ℝ) * (q : ℝ) ^ k) ^ (s + 1) := by rw [mul_pow, ← pow_mul, mul_comm k (s + 1)]
      _ = μ ^ (s + 1) := by rw [hμ_eq]
  have hmarkov : m ^ (s + 1) * (G(V, q)).real (deletionRobustEvent S q r t) ≤ μ ^ (s + 1) := by
    have hind_le : ∀ G : SimpleGraph V,
        (deletionRobustEvent S q r t).indicator (fun _ ↦ m ^ (s + 1)) G ≤
          (#(disjointTuples (s + 1) G) : ℝ) := by
      intro G
      by_cases hG : G ∈ deletionRobustEvent S q r t
      · rw [Set.indicator_of_mem hG]
        exact htuple_lower hG (s + 1) le_rfl
      · rw [Set.indicator_of_notMem hG]
        exact Nat.cast_nonneg _
    have hint := integral_mono (integrable_binomialRandom_of_finite _ q)
      (integrable_binomialRandom_of_finite _ q) hind_le
    rw [integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul, mul_comm] at hint
    exact hint.trans hexp_le
  have hprob_le : (G(V, q)).real (deletionRobustEvent S q r t) ≤ (μ / m) ^ (s + 1) := by
    rw [div_pow]
    exact (le_div_iff₀ (pow_pos hm_pos (s + 1))).mpr (by rw [mul_comm]; exact hmarkov)
  have h2m_pos : 0 < 2 * μ + t := by positivity
  have hratio_exp : μ / m ≤ Real.exp (-t / (2 * μ + t)) := by
    have hident : μ / m = 1 - t / (2 * μ + t) := by
      have hm_ne : m ≠ 0 := hm_pos.ne'
      have h2m_ne : 2 * μ + t ≠ 0 := h2m_pos.ne'
      have hm_def : m = μ + t / 2 := rfl
      rw [hm_def]
      field_simp [hm_ne, h2m_ne]
      ring
    have hexp_bound := Real.add_one_le_exp (-t / (2 * μ + t))
    have hneg_eq : -t / (2 * μ + t) = -(t / (2 * μ + t)) := neg_div _ _
    linarith
  calc
    (G(V, q)).real (deletionRobustEvent S q r t)
      ≤ (μ / m) ^ (s + 1) := hprob_le
    _ ≤ (Real.exp (-t / (2 * μ + t))) ^ (s + 1) :=
        pow_le_pow_left₀ (div_nonneg hμ_nn hm_pos.le) hratio_exp (s + 1)
    _ = Real.exp (-(((s + 1 : ℕ) : ℝ) * (t / (2 * μ + t)))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-(r * t) / ((k : ℝ) * (2 * μ + t))) := by
        refine Real.exp_le_exp.mpr ?_
        have hpos_frac : 0 ≤ t / (2 * μ + t) := div_nonneg ht.le h2m_pos.le
        have hmul_le : (r / (k : ℝ)) * (t / (2 * μ + t)) ≤
            ((s + 1 : ℕ) : ℝ) * (t / (2 * μ + t)) :=
          mul_le_mul_of_nonneg_right hr_le_succ hpos_frac
        have halg : -((r / (k : ℝ)) * (t / (2 * μ + t))) =
            -(r * t) / ((k : ℝ) * (2 * μ + t)) := by
          rw [div_mul_div_comm, neg_div]
        linarith

end Papers.arxiv_2405_13914
