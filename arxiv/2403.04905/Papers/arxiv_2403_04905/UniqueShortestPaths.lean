module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Mark de Berg, Leonidas
   Theocharous, "A Clique-Based Separator for Intersection Graphs of Geodesic Disks in
   $\mathbb{R}^2$", arXiv:2403.04905, https://arxiv.org/abs/2403.04905. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04905.Defs

/-!
# Exact Binary Tie-Breaking for Unique Shortest Paths in `W.graph`

Implements Step 1 of Lemma 2.7 (Section 2.3 of arXiv:2403.04905) via exact binary power-of-two edge
tie weights `walkTieWeight` on `W.graph`, producing for every pair of vertices connected by an exact
metric shortest walk a *unique* optimal simple shortest path `optPath W u v` satisfying exact metric
length, reversal symmetry, subpath optimality, and single-connected-component pairwise intersection.

## Main definitions and results

- `walkTieWeight`: binary power-of-two tie-breaking weight on walks in `W.graph`.
- `IsOptimalShortestPath`, `optPath`: unique tie-broken shortest simple paths in `W.graph`.
- `IsOptimalShortestPath.unique`, `IsOptimalShortestPath.reverse`,
  `isOptimalShortestPath_subpath`, `isOptimalShortestPath_between_mem_support`: uniqueness,
  reversal symmetry, subpath optimality, and single-subpath intersection.

## References

- B. Aronov, M. de Berg, L. Theocharous, *A Clique-Based Separator for Intersection Graphs of
  Geodesic Disks in $\mathbb{R}^2$*, SoCG 2024, arXiv:2403.04905.
-/

public section

namespace Papers.arxiv_2403_04905

open SimpleGraph Finset
open scoped BigOperators

section UniqueShortestPaths

/-- Membership in the support of a concatenated walk. -/
theorem mem_support_append_iff {α : Type*} {G : SimpleGraph α} {u v w z : α}
    (p : G.Walk u v) (q : G.Walk v w) :
    z ∈ (p.append q).support ↔ z ∈ p.support ∨ z ∈ q.support := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.nil_append, SimpleGraph.Walk.support_nil, List.mem_singleton]
    exact ⟨Or.inr, fun h ↦ h.elim (fun h ↦ h ▸ q.start_mem_support) id⟩
  | @cons a b c h p ih =>
    simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.support_cons, List.mem_cons, ih,
      or_assoc]

/-- Sum of powers of two strictly below `N` is less than `2 ^ N`. -/
private lemma sum_two_pow_lt {N : ℕ} (A : Finset (Fin N)) :
    (∑ i ∈ A, 2 ^ i.1) < 2 ^ N := by
  induction N with
  | zero =>
    have hA : A = ∅ := Finset.eq_empty_of_isEmpty A
    subst hA; simp
  | succ N ih =>
    let last : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
    let A' : Finset (Fin N) := Finset.univ.filter fun j ↦ j.castSucc ∈ A
    have hsplit : ∑ i ∈ A, 2 ^ i.1 =
        (∑ j ∈ A', 2 ^ j.1) + if last ∈ A then 2 ^ N else 0 := by
      have hpart : A = (A'.image Fin.castSucc) ∪ (if last ∈ A then {last} else ∅) := by
        ext i
        simp only [Finset.mem_union, Finset.mem_image, A', Finset.mem_filter, Finset.mem_univ,
          true_and]
        by_cases hi : i = last
        · subst hi
          constructor
          · intro h; right; simp [h]
          · rintro (⟨j, _, hj⟩ | h)
            · exact absurd (congrArg Fin.val hj) (Nat.ne_of_lt j.2)
            · split_ifs at h with hmem
              · exact hmem
              · simp at h
        · have hlt : i.1 < N := by
            have h1 := i.2
            have h2 : i.1 ≠ N := fun h ↦ hi (Fin.ext h)
            omega
          constructor
          · intro h; left; exact ⟨⟨i.1, hlt⟩, by simpa using h, Fin.ext rfl⟩
          · rintro (⟨j, hj, rfl⟩ | h)
            · exact hj
            · split_ifs at h
              · exact (hi (Finset.mem_singleton.mp h)).elim
              · simp at h
      have hdisj : Disjoint (A'.image Fin.castSucc) (if last ∈ A then {last} else ∅) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi1
        split_ifs at hi2
        · exact Nat.ne_of_lt j.2 (congrArg Fin.val (Finset.mem_singleton.mp hi2))
        · simp at hi2
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)]
      congr 1
      split_ifs <;> simp [last]
    have h1 := ih A'
    rw [hsplit, pow_succ]
    split_ifs <;> omega

/-- Binary uniqueness: distinct subsets of `Fin N` have distinct sums of `2 ^ i`. -/
private lemma finset_sum_two_pow_inj {N : ℕ} {A B : Finset (Fin N)}
    (h : ∑ i ∈ A, 2 ^ i.1 = ∑ i ∈ B, 2 ^ i.1) : A = B := by
  induction N with
  | zero =>
    rw [Finset.eq_empty_of_isEmpty A, Finset.eq_empty_of_isEmpty B]
  | succ N ih =>
    let last : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
    let A' : Finset (Fin N) := Finset.univ.filter fun j ↦ j.castSucc ∈ A
    let B' : Finset (Fin N) := Finset.univ.filter fun j ↦ j.castSucc ∈ B
    have hsplit : ∀ (S : Finset (Fin (N + 1))),
        ∑ i ∈ S, 2 ^ i.1 =
          (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.castSucc ∈ S), 2 ^ j.1) +
            if last ∈ S then 2 ^ N else 0 := by
      intro S
      let S' : Finset (Fin N) := Finset.univ.filter fun j ↦ j.castSucc ∈ S
      have hpart : S = (S'.image Fin.castSucc) ∪ (if last ∈ S then {last} else ∅) := by
        ext i
        simp only [Finset.mem_union, Finset.mem_image, S', Finset.mem_filter, Finset.mem_univ,
          true_and]
        by_cases hi : i = last
        · subst hi
          constructor
          · intro hm; right; simp [hm]
          · rintro (⟨j, _, hj⟩ | hm)
            · exact absurd (congrArg Fin.val hj) (Nat.ne_of_lt j.2)
            · split_ifs at hm with hmem
              · exact hmem
              · simp at hm
        · have hlt : i.1 < N := by
            have h1 := i.2
            have h2 : i.1 ≠ N := fun h ↦ hi (Fin.ext h)
            omega
          constructor
          · intro hm; left; exact ⟨⟨i.1, hlt⟩, by simpa using hm, Fin.ext rfl⟩
          · rintro (⟨j, hj, rfl⟩ | hm)
            · exact hj
            · split_ifs at hm
              · exact (hi (Finset.mem_singleton.mp hm)).elim
              · simp at hm
      have hdisj : Disjoint (S'.image Fin.castSucc) (if last ∈ S then {last} else ∅) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi1
        split_ifs at hi2
        · exact Nat.ne_of_lt j.2 (congrArg Fin.val (Finset.mem_singleton.mp hi2))
        · simp at hi2
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun _ _ _ _ heq ↦ Fin.castSucc_injective _ heq)]
      congr 1
      split_ifs <;> simp [last]
    have hA := hsplit A
    have hB := hsplit B
    have hltA := sum_two_pow_lt A'
    have hltB := sum_two_pow_lt B'
    have hlast_iff : last ∈ A ↔ last ∈ B := by
      constructor
      · intro h1; by_contra h2
        simp only [h1, h2, ↓reduceIte, add_zero] at hA hB
        change ∑ i ∈ A, 2 ^ i.1 = ∑ j ∈ A', 2 ^ j.1 + 2 ^ N at hA
        change ∑ i ∈ B, 2 ^ i.1 = ∑ j ∈ B', 2 ^ j.1 at hB
        omega
      · intro h2; by_contra h1
        simp only [h1, h2, ↓reduceIte, add_zero] at hA hB
        change ∑ i ∈ A, 2 ^ i.1 = ∑ j ∈ A', 2 ^ j.1 at hA
        change ∑ i ∈ B, 2 ^ i.1 = ∑ j ∈ B', 2 ^ j.1 + 2 ^ N at hB
        omega
    have heq' : ∑ j ∈ A', 2 ^ j.1 = ∑ j ∈ B', 2 ^ j.1 := by
      by_cases h1 : last ∈ A
      · have h2 : last ∈ B := hlast_iff.mp h1
        simp only [h1, h2, ↓reduceIte] at hA hB
        change ∑ i ∈ A, 2 ^ i.1 = ∑ j ∈ A', 2 ^ j.1 + 2 ^ N at hA
        change ∑ i ∈ B, 2 ^ i.1 = ∑ j ∈ B', 2 ^ j.1 + 2 ^ N at hB
        omega
      · have h2 : last ∉ B := fun hb ↦ h1 (hlast_iff.mpr hb)
        simp only [h1, h2, ↓reduceIte, add_zero] at hA hB
        change ∑ i ∈ A, 2 ^ i.1 = ∑ j ∈ A', 2 ^ j.1 at hA
        change ∑ i ∈ B, 2 ^ i.1 = ∑ j ∈ B', 2 ^ j.1 at hB
        omega
    have hAB' : A' = B' := ih heq'
    ext i
    by_cases hi : i = last
    · subst hi; exact hlast_iff
    · have hlt : i.1 < N := by
        have h1 := i.2; have h2 : i.1 ≠ N := fun h ↦ hi (Fin.ext h); omega
      let j : Fin N := ⟨i.1, hlt⟩
      have hij : j.castSucc = i := Fin.ext rfl
      rw [← hij]
      have hmem := Finset.ext_iff.mp hAB' j
      simpa [A', B'] using hmem

/-- Two simple paths with the same endpoints and the same edge finset are equal. -/
private lemma walk_eq_of_isPath_edges_toFinset_eq {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {u v : α} {p₁ p₂ : G.Walk u v}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (h : p₁.edges.toFinset = p₂.edges.toFinset) : p₁ = p₂ := by
  induction p₁ with
  | @nil a =>
    cases p₂ with
    | nil => rfl
    | @cons _ x _ h₂ q₂ =>
      have hmem : s(a, x) ∈ (SimpleGraph.Walk.cons h₂ q₂).edges.toFinset := by simp
      rw [← h] at hmem; simp at hmem
  | @cons a x b h₁ q₁ ih =>
    have hq₁ : q₁.IsPath := hp₁.of_cons
    have ha_not_q₁ : a ∉ q₁.support := by
      have hnd := hp₁.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    cases p₂ with
    | nil =>
      have hmem : s(a, x) ∈ (SimpleGraph.Walk.cons h₁ q₁).edges.toFinset := by simp
      rw [h] at hmem; simp at hmem
    | @cons _ y _ h₂ q₂ =>
      have hq₂ : q₂.IsPath := hp₂.of_cons
      have ha_not_q₂ : a ∉ q₂.support := by
        have hnd := hp₂.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      have hxy : x = y := by
        have hmem : s(a, y) ∈ (SimpleGraph.Walk.cons h₁ q₁).edges.toFinset := by
          rw [h]; simp
        rw [SimpleGraph.Walk.edges_cons, List.toFinset_cons, Finset.mem_insert] at hmem
        rcases hmem with heq | hmem'
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2.symm
          · exact (h₁.ne h1).elim
        · exact (ha_not_q₁ (SimpleGraph.Walk.fst_mem_support_of_mem_edges q₁
            (List.mem_toFinset.mp hmem'))).elim
      subst hxy
      have hnot₁ : s(a, x) ∉ q₁.edges.toFinset := fun hm ↦
        ha_not_q₁ (SimpleGraph.Walk.fst_mem_support_of_mem_edges q₁ (List.mem_toFinset.mp hm))
      have hnot₂ : s(a, x) ∉ q₂.edges.toFinset := fun hm ↦
        ha_not_q₂ (SimpleGraph.Walk.fst_mem_support_of_mem_edges q₂ (List.mem_toFinset.mp hm))
      have heq_q : q₁.edges.toFinset = q₂.edges.toFinset := by
        have h1 : (SimpleGraph.Walk.cons h₁ q₁).edges.toFinset.erase s(a, x) =
            q₁.edges.toFinset := by
          rw [SimpleGraph.Walk.edges_cons, List.toFinset_cons, Finset.erase_insert hnot₁]
        have h2 : (SimpleGraph.Walk.cons h₂ q₂).edges.toFinset.erase s(a, x) =
            q₂.edges.toFinset := by
          rw [SimpleGraph.Walk.edges_cons, List.toFinset_cons, Finset.erase_insert hnot₂]
        rw [← h1, h, h2]
      rw [ih hq₁ hq₂ heq_q]

/-- Every walk in a graph on `F` contains a simple path with no larger metric length and a subset
of edges. -/
private lemma exists_path_le_of_walk {F : Set Plane} (M : ShortestPathMetric F)
    {V : Finset F} {G : SimpleGraph V} [DecidableEq V] {u v : V} (w : G.Walk u v) :
    ∃ p : G.Path u v, M.walkMetricLength p.1 ≤ M.walkMetricLength w ∧
      p.1.edges.toFinset ⊆ w.edges.toFinset := by
  induction w with
  | nil =>
    exact ⟨SimpleGraph.Path.nil, le_rfl, Finset.Subset.rfl⟩
  | @cons a b c hadj q ih =>
    obtain ⟨p, hp_len, hp_edges⟩ := ih
    by_cases ha : a ∈ p.1.support
    · let p' : G.Walk a c := p.1.dropUntil a ha
      have hp'_path : p'.IsPath := p.2.dropUntil ha
      have hsplit : (p.1.takeUntil a ha).append p' = p.1 := SimpleGraph.Walk.take_spec p.1 ha
      have hlen_p' : M.walkMetricLength p' ≤ M.walkMetricLength p.1 := by
        have hadd := M.walkMetricLength_append (p.1.takeUntil a ha) p'
        rw [hsplit] at hadd
        linarith [M.walkMetricLength_nonneg (p.1.takeUntil a ha)]
      have hedges_p' : p'.edges.toFinset ⊆ p.1.edges.toFinset := by
        intro e he
        rw [List.mem_toFinset] at he ⊢
        rw [← hsplit, SimpleGraph.Walk.edges_append]
        exact List.mem_append_right _ he
      refine ⟨⟨p', hp'_path⟩, ?_, ?_⟩
      · rw [M.walkMetricLength_cons]
        linarith [M.dist_nonneg a.1 b.1]
      · refine hedges_p'.trans (hp_edges.trans ?_)
        intro e he
        rw [SimpleGraph.Walk.edges_cons, List.toFinset_cons]
        exact Finset.mem_insert_of_mem he
    · refine ⟨⟨SimpleGraph.Walk.cons hadj p.1, p.2.cons ha⟩, ?_, ?_⟩
      · simp only [M.walkMetricLength_cons]; linarith
      · intro e he
        rw [SimpleGraph.Walk.edges_cons, List.toFinset_cons] at he ⊢
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hp_edges he')

/-- Binary tie-breaking weight of a walk in `W.graph`: the sum of `2 ^ (idx e)` over all
undirected edges `e` traversed by the walk. -/
noncomputable def walkTieWeight {F : Set Plane} {M : ShortestPathMetric F} {P : Finset F}
    (W : WellBehavedShortestPathSystem M P) {u v : W.V} (w : W.graph.Walk u v) : ℕ := by
  classical
  exact ∑ e ∈ w.edges.toFinset, 2 ^ ((Fintype.equivFin (Sym2 W.V)) e).1

/-- Monotonicity of `walkTieWeight` under edge-set inclusion. -/
theorem walkTieWeight_le_of_edges_subset {F : Set Plane} {M : ShortestPathMetric F} {P : Finset F}
    (W : WellBehavedShortestPathSystem M P) {u₁ v₁ u₂ v₂ : W.V}
    {w₁ : W.graph.Walk u₁ v₁} {w₂ : W.graph.Walk u₂ v₂}
    (hsub : ∀ e ∈ w₁.edges, e ∈ w₂.edges) :
    walkTieWeight W w₁ ≤ walkTieWeight W w₂ := by
  classical
  unfold walkTieWeight
  refine Finset.sum_le_sum_of_subset fun e he ↦ ?_
  rw [List.mem_toFinset] at he ⊢
  exact hsub e he

/-- `walkTieWeight` is invariant under walk reversal. -/
theorem walkTieWeight_reverse {F : Set Plane} {M : ShortestPathMetric F} {P : Finset F}
    (W : WellBehavedShortestPathSystem M P) {u v : W.V} (w : W.graph.Walk u v) :
    walkTieWeight W w.reverse = walkTieWeight W w := by
  classical
  unfold walkTieWeight
  congr 1
  ext e
  simp only [List.mem_toFinset, SimpleGraph.Walk.edges_reverse, List.mem_reverse]

/-- `walkTieWeight` is subadditive under walk concatenation. -/
theorem walkTieWeight_append_le {F : Set Plane} {M : ShortestPathMetric F} {P : Finset F}
    (W : WellBehavedShortestPathSystem M P) {u v w : W.V}
    (p : W.graph.Walk u v) (q : W.graph.Walk v w) :
    walkTieWeight W (p.append q) ≤ walkTieWeight W p + walkTieWeight W q := by
  classical
  unfold walkTieWeight
  have hunion : (p.append q).edges.toFinset = p.edges.toFinset ∪ q.edges.toFinset := by
    ext e; simp [SimpleGraph.Walk.edges_append]
  rw [hunion]
  have h := Finset.sum_union_inter (s₁ := p.edges.toFinset) (s₂ := q.edges.toFinset)
    (f := fun e ↦ 2 ^ ((Fintype.equivFin (Sym2 W.V)) e).1)
  omega

/-- `walkTieWeight` is strictly additive on edge-disjoint walk concatenations (in particular,
subpath decompositions of simple paths). -/
theorem walkTieWeight_append_of_isPath {F : Set Plane} {M : ShortestPathMetric F} {P : Finset F}
    (W : WellBehavedShortestPathSystem M P) {u v w : W.V}
    {p : W.graph.Walk u v} {q : W.graph.Walk v w} (hpath : (p.append q).IsPath) :
    walkTieWeight W (p.append q) = walkTieWeight W p + walkTieWeight W q := by
  classical
  unfold walkTieWeight
  have hunion : (p.append q).edges.toFinset = p.edges.toFinset ∪ q.edges.toFinset := by
    ext e; simp [SimpleGraph.Walk.edges_append]
  have hdisj : Disjoint p.edges.toFinset q.edges.toFinset := by
    have hnd : (p.edges ++ q.edges).Nodup := by
      rw [← SimpleGraph.Walk.edges_append]
      exact hpath.edges_nodup
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [List.mem_toFinset] at he1 he2
    exact (List.nodup_append.mp hnd).2.2 e he1 e he2 rfl
  rw [hunion, Finset.sum_union hdisj]

/-- Two simple paths with the same endpoints and equal `walkTieWeight` are identical. -/
theorem path_eq_of_walkTieWeight_eq {F : Set Plane} {M : ShortestPathMetric F} {P : Finset F}
    (W : WellBehavedShortestPathSystem M P) {u v : W.V} {p₁ p₂ : W.graph.Path u v}
    (h : walkTieWeight W p₁.1 = walkTieWeight W p₂.1) : p₁ = p₂ := by
  classical
  unfold walkTieWeight at h
  let eqv := Fintype.equivFin (Sym2 W.V)
  have h1 : ∑ i ∈ p₁.1.edges.toFinset.image eqv, 2 ^ i.1 =
      ∑ i ∈ p₂.1.edges.toFinset.image eqv, 2 ^ i.1 := by
    rw [Finset.sum_image (fun _ _ _ _ heq ↦ eqv.injective heq),
      Finset.sum_image (fun _ _ _ _ heq ↦ eqv.injective heq)]
    exact h
  have himg : p₁.1.edges.toFinset.image eqv = p₂.1.edges.toFinset.image eqv :=
    finset_sum_two_pow_inj h1
  have hedges : p₁.1.edges.toFinset = p₂.1.edges.toFinset := by
    ext e
    have hmem := Finset.ext_iff.mp himg (eqv e)
    simpa only [Finset.mem_image, eqv.injective.eq_iff, exists_eq_right] using hmem
  exact Subtype.ext (walk_eq_of_isPath_edges_toFinset_eq p₁.2 p₂.2 hedges)

/-- A simple path `p` in `W.graph` is an **optimal shortest path** if it achieves exact metric
length `M.dist u v` and minimizes `walkTieWeight` among all exact metric shortest simple paths
with the same endpoints. -/
@[expose] def IsOptimalShortestPath {F : Set Plane} {M : ShortestPathMetric F} {P : Finset F}
    (W : WellBehavedShortestPathSystem M P) {u v : W.V} (p : W.graph.Path u v) : Prop :=
  M.walkMetricLength p.1 = M.dist u.1 v.1 ∧
    ∀ q : W.graph.Path u v, M.walkMetricLength q.1 = M.dist u.1 v.1 →
      walkTieWeight W p.1 ≤ walkTieWeight W q.1

/-- Uniqueness of optimal shortest paths between the same endpoints. -/
theorem IsOptimalShortestPath.unique {F : Set Plane} {M : ShortestPathMetric F} {P : Finset F}
    {W : WellBehavedShortestPathSystem M P} {u v : W.V} {p₁ p₂ : W.graph.Path u v}
    (h₁ : IsOptimalShortestPath W p₁) (h₂ : IsOptimalShortestPath W p₂) : p₁ = p₂ :=
  path_eq_of_walkTieWeight_eq W (le_antisymm (h₁.2 p₂ h₂.1) (h₂.2 p₁ h₁.1))

/-- Reversal preserves optimal shortest paths. -/
theorem IsOptimalShortestPath.reverse {F : Set Plane} {M : ShortestPathMetric F} {P : Finset F}
    {W : WellBehavedShortestPathSystem M P} {u v : W.V} {p : W.graph.Path u v}
    (hp : IsOptimalShortestPath W p) : IsOptimalShortestPath W p.reverse := by
  refine ⟨?_, fun q hq ↦ ?_⟩
  · change M.walkMetricLength p.1.reverse = M.dist v.1 u.1
    rw [M.walkMetricLength_reverse, hp.1, M.dist_comm]
  · change walkTieWeight W p.1.reverse ≤ walkTieWeight W q.1
    rw [walkTieWeight_reverse, ← walkTieWeight_reverse W q.1]
    exact hp.2 q.reverse (by
      change M.walkMetricLength q.1.reverse = M.dist u.1 v.1
      rw [M.walkMetricLength_reverse, hq, M.dist_comm])

/-- Existence of an optimal shortest path whenever a walk of exact metric length exists. -/
theorem exists_isOptimalShortestPath_of_walk {F : Set Plane} {M : ShortestPathMetric F}
    {P : Finset F} (W : WellBehavedShortestPathSystem M P) {u v : W.V}
    (w : W.graph.Walk u v) (hw : M.walkMetricLength w = M.dist u.1 v.1) :
    ∃ p : W.graph.Path u v, IsOptimalShortestPath W p := by
  classical
  have hex : ∃ k : ℕ, ∃ p : W.graph.Path u v,
      M.walkMetricLength p.1 = M.dist u.1 v.1 ∧ walkTieWeight W p.1 = k := by
    obtain ⟨p, hp_le, _⟩ := exists_path_le_of_walk M w
    have hp_eq : M.walkMetricLength p.1 = M.dist u.1 v.1 :=
      le_antisymm (hp_le.trans_eq hw) (M.dist_le_walkMetricLength p.1)
    exact ⟨walkTieWeight W p.1, p, hp_eq, rfl⟩
  obtain ⟨p, hp_len, hp_wt⟩ := Nat.find_spec hex
  refine ⟨p, hp_len, fun q hq ↦ ?_⟩
  rw [hp_wt]
  exact Nat.find_min' hex ⟨q, hq, rfl⟩

/-- Subpath optimality: any middle subpath of an optimal shortest path is optimal. -/
theorem isOptimalShortestPath_subpath {F : Set Plane} {M : ShortestPathMetric F} {P : Finset F}
    {W : WellBehavedShortestPathSystem M P} {u x y v : W.V}
    {p₁ : W.graph.Walk u x} {p₂ : W.graph.Walk x y} {p₃ : W.graph.Walk y v}
    (hp_path : (p₁.append (p₂.append p₃)).IsPath)
    (hopt : IsOptimalShortestPath W ⟨p₁.append (p₂.append p₃), hp_path⟩) :
    IsOptimalShortestPath W ⟨p₂, (hp_path.of_append_right).of_append_left⟩ := by
  classical
  have hlen123 : M.walkMetricLength p₁ = M.dist u.1 x.1 ∧
      M.walkMetricLength p₂ = M.dist x.1 y.1 ∧ M.walkMetricLength p₃ = M.dist y.1 v.1 := by
    have h1 := M.walkMetricLength_eq_of_append_eq p₁ (p₂.append p₃) hopt.1
    have h2 := M.walkMetricLength_eq_of_append_eq p₂ p₃ h1.2
    exact ⟨h1.1, h2.1, h2.2⟩
  refine ⟨hlen123.2.1, fun q hq ↦ ?_⟩
  let w' : W.graph.Walk u v := p₁.append (q.1.append p₃)
  have hw'_len : M.walkMetricLength w' = M.dist u.1 v.1 := by
    have h1 : M.walkMetricLength w' = M.walkMetricLength (p₁.append (p₂.append p₃)) := by
      simp only [w', M.walkMetricLength_append, hlen123.2.1, hq]
    exact h1.trans hopt.1
  obtain ⟨r, hr_le, hr_edges⟩ := exists_path_le_of_walk M w'
  have hr_len : M.walkMetricLength r.1 = M.dist u.1 v.1 :=
    le_antisymm (hr_le.trans_eq hw'_len) (M.dist_le_walkMetricLength r.1)
  have hopt_le : walkTieWeight W (p₁.append (p₂.append p₃)) ≤ walkTieWeight W r.1 :=
    hopt.2 r hr_len
  have hr_wt : walkTieWeight W r.1 ≤ walkTieWeight W w' :=
    walkTieWeight_le_of_edges_subset W
      (fun e he ↦ List.mem_toFinset.mp (hr_edges (List.mem_toFinset.mpr he)))
  have hw'_wt : walkTieWeight W w' ≤
      walkTieWeight W p₁ + walkTieWeight W q.1 + walkTieWeight W p₃ := by
    have h1 : walkTieWeight W w' ≤ walkTieWeight W p₁ + walkTieWeight W (q.1.append p₃) :=
      walkTieWeight_append_le W p₁ (q.1.append p₃)
    have h2 := walkTieWeight_append_le W q.1 p₃
    omega
  have hp_wt : walkTieWeight W (p₁.append (p₂.append p₃)) =
      walkTieWeight W p₁ + walkTieWeight W p₂ + walkTieWeight W p₃ := by
    rw [walkTieWeight_append_of_isPath W hp_path,
      walkTieWeight_append_of_isPath W hp_path.of_append_right]
    omega
  change walkTieWeight W p₂ ≤ walkTieWeight W q.1
  omega

/-- Prefix of an optimal shortest path is optimal. -/
theorem isOptimalShortestPath_takeUntil {F : Set Plane} {M : ShortestPathMetric F} {P : Finset F}
    {W : WellBehavedShortestPathSystem M P} {u v x : W.V} {p : W.graph.Path u v}
    (hp : IsOptimalShortestPath W p) (hx : x ∈ p.1.support) :
    IsOptimalShortestPath W ⟨p.1.takeUntil x hx, p.2.takeUntil hx⟩ := by
  have hspec : (SimpleGraph.Walk.nil.append
      ((p.1.takeUntil x hx).append (p.1.dropUntil x hx))) = p.1 := by
    simp
  have hpath : (SimpleGraph.Walk.nil.append
      ((p.1.takeUntil x hx).append (p.1.dropUntil x hx))).IsPath := hspec.symm ▸ p.2
  have hopt' : IsOptimalShortestPath W ⟨_, hpath⟩ := by
    convert hp using 1; exact Subtype.ext hspec
  exact isOptimalShortestPath_subpath hpath hopt'

/-- Suffix of an optimal shortest path is optimal. -/
theorem isOptimalShortestPath_dropUntil {F : Set Plane} {M : ShortestPathMetric F} {P : Finset F}
    {W : WellBehavedShortestPathSystem M P} {u v x : W.V} {p : W.graph.Path u v}
    (hp : IsOptimalShortestPath W p) (hx : x ∈ p.1.support) :
    IsOptimalShortestPath W ⟨p.1.dropUntil x hx, p.2.dropUntil hx⟩ := by
  have hspec : ((p.1.takeUntil x hx).append
      ((p.1.dropUntil x hx).append SimpleGraph.Walk.nil)) = p.1 := by
    simp
  have hpath : ((p.1.takeUntil x hx).append
      ((p.1.dropUntil x hx).append SimpleGraph.Walk.nil)).IsPath := hspec.symm ▸ p.2
  have hopt' : IsOptimalShortestPath W ⟨_, hpath⟩ := by
    convert hp using 1; exact Subtype.ext hspec
  exact isOptimalShortestPath_subpath hpath hopt'

/-- The unique optimal shortest path in `W.graph` between two points `u, v ∈ P`. -/
noncomputable def optPath {F : Set Plane} {M : ShortestPathMetric F} {P : Finset F}
    (W : WellBehavedShortestPathSystem M P) (u v : P) :
    W.graph.Path ⟨u.1, W.subset_V u.2⟩ ⟨v.1, W.subset_V v.2⟩ :=
  (exists_isOptimalShortestPath_of_walk W (W.shortestWalk u v) (W.shortestWalk_length u v)).choose

/-- `optPath W u v` is an optimal shortest path. -/
theorem optPath_isOptimal {F : Set Plane} {M : ShortestPathMetric F} {P : Finset F}
    (W : WellBehavedShortestPathSystem M P) (u v : P) :
    IsOptimalShortestPath W (optPath W u v) :=
  (exists_isOptimalShortestPath_of_walk W (W.shortestWalk u v)
    (W.shortestWalk_length u v)).choose_spec

/-- `optPath W u v` achieves exact metric distance `M.dist u v`. -/
theorem optPath_length {F : Set Plane} {M : ShortestPathMetric F} {P : Finset F}
    (W : WellBehavedShortestPathSystem M P) (u v : P) :
    M.walkMetricLength (optPath W u v).1 = M.dist u.1 v.1 :=
  (optPath_isOptimal W u v).1

/-- `optPath` is reversal-symmetric. -/
theorem optPath_reverse {F : Set Plane} {M : ShortestPathMetric F} {P : Finset F}
    (W : WellBehavedShortestPathSystem M P) (u v : P) :
    (optPath W u v).reverse = optPath W v u :=
  ((optPath_isOptimal W u v).reverse).unique (optPath_isOptimal W v u)

/-- **Single-subpath intersection property**: if two optimal shortest paths `p` and `q` share
vertices `x` and `y`, then every vertex appearing between `x` and `y` along `p` also lies on `q`. -/
theorem isOptimalShortestPath_between_mem_support {F : Set Plane} {M : ShortestPathMetric F}
    {P : Finset F} {W : WellBehavedShortestPathSystem M P} {u₁ v₁ u₂ v₂ x y z : W.V}
    {p : W.graph.Path u₁ v₁} {q : W.graph.Path u₂ v₂}
    (hp : IsOptimalShortestPath W p) (hq : IsOptimalShortestPath W q)
    (hx_p : x ∈ p.1.support) (hy_p : y ∈ (p.1.dropUntil x hx_p).support)
    (hz_p : z ∈ ((p.1.dropUntil x hx_p).takeUntil y hy_p).support)
    (hx_q : x ∈ q.1.support) (hy_q : y ∈ q.1.support) :
    z ∈ q.1.support := by
  let pxy : W.graph.Path x y :=
    ⟨(p.1.dropUntil x hx_p).takeUntil y hy_p, (p.2.dropUntil hx_p).takeUntil hy_p⟩
  have hpxy_opt : IsOptimalShortestPath W pxy :=
    isOptimalShortestPath_takeUntil (isOptimalShortestPath_dropUntil hp hx_p) hy_p
  by_cases hy_after : y ∈ (q.1.dropUntil x hx_q).support
  · let qxy : W.graph.Path x y :=
      ⟨(q.1.dropUntil x hx_q).takeUntil y hy_after, (q.2.dropUntil hx_q).takeUntil hy_after⟩
    have hqxy_opt : IsOptimalShortestPath W qxy :=
      isOptimalShortestPath_takeUntil (isOptimalShortestPath_dropUntil hq hx_q) hy_after
    have heq : pxy = qxy := hpxy_opt.unique hqxy_opt
    have hz_qxy : z ∈ qxy.1.support := by rw [← heq]; exact hz_p
    exact q.1.support_dropUntil_subset_support hx_q
      ((q.1.dropUntil x hx_q).support_takeUntil_subset_support hy_after hz_qxy)
  · have hspec_q := SimpleGraph.Walk.take_spec q.1 hx_q
    have hy_before : y ∈ (q.1.takeUntil x hx_q).support := by
      rw [← hspec_q, mem_support_append_iff] at hy_q
      exact hy_q.resolve_right hy_after
    have hx_in_drop_y : x ∈ (q.1.dropUntil y hy_q).support := by
      by_cases hxy : x = y
      · subst hxy; exact SimpleGraph.Walk.start_mem_support _
      · have hnot_take_y : x ∉ (q.1.takeUntil y hy_q).support := by
          intro hx_ty
          have h1 : (q.1.takeUntil y hy_q).length < (q.1.takeUntil x hx_q).length := by
            have hsub_y : (q.1.takeUntil x hx_q).takeUntil y hy_before = q.1.takeUntil y hy_q := by
              have hopt_l : IsOptimalShortestPath W
                  ⟨(q.1.takeUntil x hx_q).takeUntil y hy_before,
                    (q.2.takeUntil hx_q).takeUntil hy_before⟩ :=
                isOptimalShortestPath_takeUntil (isOptimalShortestPath_takeUntil hq hx_q) hy_before
              have hopt_r := isOptimalShortestPath_takeUntil hq hy_q
              exact congrArg Subtype.val (hopt_l.unique hopt_r)
            have hdrop_ne : ((q.1.takeUntil x hx_q).dropUntil y hy_before).length ≠ 0 := fun h0 ↦
              hxy (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm
            have hlen := congrArg SimpleGraph.Walk.length
              (SimpleGraph.Walk.take_spec (q.1.takeUntil x hx_q) hy_before)
            rw [SimpleGraph.Walk.length_append, hsub_y] at hlen
            omega
          have h2 : (q.1.takeUntil x hx_q).length < (q.1.takeUntil y hy_q).length := by
            have hsub_x : (q.1.takeUntil y hy_q).takeUntil x hx_ty = q.1.takeUntil x hx_q := by
              have hopt_l : IsOptimalShortestPath W
                  ⟨(q.1.takeUntil y hy_q).takeUntil x hx_ty,
                    (q.2.takeUntil hy_q).takeUntil hx_ty⟩ :=
                isOptimalShortestPath_takeUntil (isOptimalShortestPath_takeUntil hq hy_q) hx_ty
              have hopt_r := isOptimalShortestPath_takeUntil hq hx_q
              exact congrArg Subtype.val (hopt_l.unique hopt_r)
            have hdrop_ne : ((q.1.takeUntil y hy_q).dropUntil x hx_ty).length ≠ 0 := fun h0 ↦
              hxy (SimpleGraph.Walk.eq_of_length_eq_zero h0)
            have hlen := congrArg SimpleGraph.Walk.length
              (SimpleGraph.Walk.take_spec (q.1.takeUntil y hy_q) hx_ty)
            rw [SimpleGraph.Walk.length_append, hsub_x] at hlen
            omega
          omega
        have hspec_y := SimpleGraph.Walk.take_spec q.1 hy_q
        rw [← hspec_y, mem_support_append_iff] at hx_q
        exact hx_q.resolve_left hnot_take_y
    let qyx : W.graph.Path y x :=
      ⟨(q.1.dropUntil y hy_q).takeUntil x hx_in_drop_y,
        (q.2.dropUntil hy_q).takeUntil hx_in_drop_y⟩
    have hqyx_opt : IsOptimalShortestPath W qyx :=
      isOptimalShortestPath_takeUntil (isOptimalShortestPath_dropUntil hq hy_q) hx_in_drop_y
    have heq : pxy = qyx.reverse := hpxy_opt.unique hqyx_opt.reverse
    have hz_rev : z ∈ qyx.1.reverse.support := by
      change z ∈ qyx.reverse.1.support
      rw [← heq]; exact hz_p
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz_rev
    exact q.1.support_dropUntil_subset_support hy_q
      ((q.1.dropUntil y hy_q).support_takeUntil_subset_support hx_in_drop_y hz_rev)

end UniqueShortestPaths

end Papers.arxiv_2403_04905

end
