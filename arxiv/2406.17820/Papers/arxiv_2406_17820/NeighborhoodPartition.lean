module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Spectral conditions
   implying the existence of doubly chorded cycles without or with constraints",
   arXiv:2406.17820, https://arxiv.org/abs/2406.17820. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17820.MinDegreeBounds

/-!
# Neighborhood Subgraph (`G[X]`) Forbidden Patterns and Component Partition

This module establishes the forbidden-subgraph structure (`P₄`-free for `DCC₁`-free graphs and
triangle-free `P₄`-free for `DCC`-free graphs) of open neighborhoods `X = G.neighborFinset u`,
together with the degree-based component partition (`partX0`, `partX1`, `partX2`, `partX2Center`,
`partX2PendantTwo`, `partX3`) and degree/edge-sum identities.

## Main declarations

* **Forbidden neighborhood patterns**: `IsP4FreeOn`, `isP4FreeOn_iff`, `IsTriangleFreeOn`,
  `isTriangleFreeOn_iff`, `isP4FreeOn_neighborFinset_of_not_hasDCC1`,
  `isTriangleFreeOn_neighborFinset_of_not_hasDoublyChordedCycle`,
  `isP4FreeOn_neighborFinset_of_not_hasDoublyChordedCycle`.
* **Neighborhood component partition**: `partX0`, `partX1`, `partX3`, `partX2`, `partX2Center`,
  `partX2PendantTwo`, `disjoint_partX`, `partX_union_eq`, `card_eq_sum_card_partX`,
  `partX3_eq_empty_of_isTriangleFreeOn`.
* **Component structure and degree/edge sums**: `mem_partX1_of_mem_partX1_adj`,
  `existsUnique_adj_of_mem_partX1`, `two_dvd_card_partX1`, `mem_partX3_of_triangle`,
  `exists_triangle_of_mem_partX3`, `three_dvd_card_partX3`, `mem_partX2_of_mem_partX2_adj`,
  `not_adj_of_mem_partX2Center`, `mem_sdiff_partX2Center_of_mem_partX2Center_adj`,
  `degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff`,
  `exists_other_pendant_of_mem_partX2PendantTwo`,
  `three_le_degIn_center_of_mem_partX2_sdiff_pendantTwo`, `sum_degIn_partX2Center`,
  `three_mul_card_partX2Center_le_card_partX2`, `sum_degIn_sub_one_partX2Center`,
  `sum_degIn_eq_partX`, `card_edgeFinset_induce_eq_partX`.

## Source correspondence

* Section 3 (line 279): triangle-free `P₄`-free neighborhood partition `partX0`, `partX1`,
  `partX2`, `partX2Center`.
* Section 4 (lines 647–660 and 786): `P₄`-free neighborhood partition including `partX3` and
  `partX2PendantTwo`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_17820

open SimpleGraph

/-! ### 1. Forbidden Neighborhood Patterns (`P₄`-free and Triangle-free) -/

/-- Subset `X` is `P₄`-free in `G` if no `4` distinct vertices of `X` form a path in `G`. -/
def IsP4FreeOn {V : Type*} (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
    List.Pairwise (· ≠ ·) [a, b, c, d] → ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d)

@[simp, grind =]
lemma isP4FreeOn_iff {V : Type*} {G : SimpleGraph V} {X : Finset V} :
    IsP4FreeOn G X ↔ ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
      List.Pairwise (· ≠ ·) [a, b, c, d] → ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d) := by rfl

/-- A vertex subset `X` is triangle-free in `G` if no `3` vertices of `X` form a triangle in `G`. -/
def IsTriangleFreeOn {V : Type*} (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)

@[simp, grind =]
lemma isTriangleFreeOn_iff {V : Type*} {G : SimpleGraph V} {X : Finset V} :
    IsTriangleFreeOn G X ↔ ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) := by
  rfl

/-- If `G` contains no `DCC₁`, then every open neighborhood `G.neighborFinset u` is `P₄`-free. -/
theorem isP4FreeOn_neighborFinset_of_not_hasDCC1 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : ¬ HasDCC1 G) (u : V) : IsP4FreeOn G (G.neighborFinset u) := by
  classical
  rw [isP4FreeOn_iff]; rintro a ha b hb c hc d hd hpw ⟨hab, hbc, hcd⟩
  rw [mem_neighborFinset] at ha hb hc hd
  let q : G.Walk u d := Walk.cons ha (Walk.cons hab (Walk.cons hbc (Walk.cons hcd Walk.nil)))
  have hq : q.IsPath := by
    rw [Walk.isPath_def]; change (u :: [a, b, c, d]).Nodup
    refine List.nodup_cons.mpr ⟨?_, hpw⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨ha.ne, hb.ne, hc.ne, hd.ne⟩
  have hcyc := isCycle_cons_of_isPath hq (by simp [q]) hd.symm
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hpw
  have hs4 : ({a, b, c, d} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hpw.1]),
      Finset.card_insert_of_notMem (by simp [hpw.2.1]), Finset.card_pair hpw.2.2.1]
  exact hG (hasDCC1_of_cycle_four_neighbors hcyc (by change u ∈ [d, u, a, b, c, d]; simp)
    {a, b, c, d} hs4.ge fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      change w ∈ [d, u, a, b, c, d] ∧ G.Adj u w
      rcases hw with rfl | rfl | rfl | rfl <;> exact ⟨by simp, by assumption⟩)

/-- If `G` contains no doubly chorded cycle, then every open neighborhood `G.neighborFinset u` is
triangle-free. -/
theorem isTriangleFreeOn_neighborFinset_of_not_hasDoublyChordedCycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ¬ HasDoublyChordedCycle G) (u : V) :
    IsTriangleFreeOn G (G.neighborFinset u) := by
  rw [isTriangleFreeOn_iff]; rintro a ha b hb c hc ⟨hab, hbc, hca⟩
  rw [mem_neighborFinset] at ha hb hc
  let q : G.Walk u c := Walk.cons ha (Walk.cons hab (Walk.cons hbc Walk.nil))
  have hq : q.IsPath := by
    rw [Walk.isPath_def]; change [u, a, b, c].Nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true, not_false_eq_true]
    exact ⟨⟨ha.ne, hb.ne, hc.ne⟩, ⟨hab.ne, hca.ne.symm⟩, hbc.ne⟩
  exact hG (hasDoublyChordedCycle_of_cons_isPath hq (by simp [q]) hc.symm
    (i₁ := 0) (j₁ := 2) (i₂ := 1) (j₂ := 3) (by decide)
    (by decide) (by simp [q]) (by simp [q]) (by simpa [q] using hb)
    (by decide) (by simp [q]) (by simp [q]) (by simpa [q] using hca.symm))

/-- If `G` contains no doubly chorded cycle, then every open neighborhood `G.neighborFinset u` is
`P₄`-free. -/
theorem isP4FreeOn_neighborFinset_of_not_hasDoublyChordedCycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ¬ HasDoublyChordedCycle G) (u : V) :
    IsP4FreeOn G (G.neighborFinset u) :=
  isP4FreeOn_neighborFinset_of_not_hasDCC1 (fun h ↦ hG h.hasDoublyChordedCycle) u

/-! ### 2. Neighborhood Partition `partX0`, `partX1`, `partX2`, `partX3` -/

/-- Isolated vertices ($K_1$ components) of the induced subgraph on `X`. -/
def partX0 {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : Finset V :=
  X.filter (fun v ↦ degIn G X v = 0)

/-- Isolated-edge vertices ($K_2$ components) of the induced subgraph on `X`. -/
def partX1 {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : Finset V :=
  X.filter (fun v ↦ degIn G X v = 1 ∧ ∀ w ∈ X, G.Adj v w → degIn G X w = 1)

/-- Triangle vertices ($K_3$ components) of a `P₄`-free induced subgraph on `X`. -/
def partX3 {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : Finset V :=
  X.filter (fun v ↦ degIn G X v = 2 ∧ ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj a b)

/-- Star vertices ($K_{1, r}$ components with $r \ge 2$) of a `P₄`-free induced subgraph on `X`. -/
def partX2 {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : Finset V :=
  X \ (partX0 G X ∪ partX1 G X ∪ partX3 G X)

/-- Star centers ($X_2'$, vertices of degree at least `2` in `X`) inside `partX2 G X`. -/
def partX2Center {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : Finset V :=
  (partX2 G X).filter (fun v ↦ 2 ≤ degIn G X v)

/-- Pendant vertices of $K_{1, 2}$ star components ($X_2^*$) inside `partX2 G X`. -/
def partX2PendantTwo {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : Finset V :=
  (partX2 G X \ partX2Center G X).filter
    (fun w ↦ ∃ c ∈ partX2Center G X, G.Adj w c ∧ degIn G X c = 2)

@[simp, grind =]
lemma mem_partX0_iff {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} {v : V} :
    v ∈ partX0 G X ↔ v ∈ X ∧ degIn G X v = 0 := Finset.mem_filter

@[simp, grind =]
lemma mem_partX1_iff {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} {v : V} :
    v ∈ partX1 G X ↔ v ∈ X ∧ degIn G X v = 1 ∧ ∀ w ∈ X, G.Adj v w → degIn G X w = 1 :=
  Finset.mem_filter

@[simp, grind =]
lemma mem_partX3_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : Finset V} {v : V} :
    v ∈ partX3 G X ↔ v ∈ X ∧ degIn G X v = 2 ∧
      ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj a b := Finset.mem_filter

@[simp, grind =]
lemma mem_partX2_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : Finset V} {v : V} :
    v ∈ partX2 G X ↔ v ∈ X ∧ v ∉ partX0 G X ∧ v ∉ partX1 G X ∧ v ∉ partX3 G X := by
  simp only [partX2, Finset.mem_sdiff, Finset.mem_union, not_or]; tauto

@[simp, grind =]
lemma mem_partX2Center_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : Finset V} {v : V} :
    v ∈ partX2Center G X ↔ v ∈ partX2 G X ∧ 2 ≤ degIn G X v := Finset.mem_filter

@[simp, grind =]
lemma mem_partX2PendantTwo_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : Finset V} {w : V} :
    w ∈ partX2PendantTwo G X ↔ w ∈ partX2 G X ∧ w ∉ partX2Center G X ∧
      ∃ c ∈ partX2Center G X, G.Adj w c ∧ degIn G X c = 2 := by
  simp only [partX2PendantTwo, Finset.mem_filter, Finset.mem_sdiff]; tauto

private lemma filter_eq_singleton_of_degIn_one {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : Finset V} {v w : V} (hd : degIn G X v = 1) (hw : w ∈ X) (hadj : G.Adj v w) :
    X.filter (G.Adj v) = {w} := by
  obtain ⟨u', hu'⟩ := Finset.card_eq_one.mp (degIn_apply G X v ▸ hd)
  have hwu : w ∈ ({u'} : Finset V) := hu' ▸ Finset.mem_filter.mpr ⟨hw, hadj⟩
  exact hu'.trans (congrArg singleton (Finset.mem_singleton.mp hwu).symm)

/-- Pairwise disjointness of the four neighborhood parts `partX0`, `partX1`, `partX2`, `partX3`. -/
theorem disjoint_partX {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) :
    Disjoint (partX0 G X) (partX1 G X) ∧ Disjoint (partX0 G X) (partX3 G X) ∧
      Disjoint (partX1 G X) (partX3 G X) ∧
      Disjoint (partX0 G X ∪ partX1 G X ∪ partX3 G X) (partX2 G X) :=
  ⟨Finset.disjoint_left.mpr fun _ h0 h1 ↦ by simp_all,
    Finset.disjoint_left.mpr fun _ h0 h3 ↦ by simp_all,
    Finset.disjoint_left.mpr fun _ h1 h3 ↦ by simp_all, Finset.disjoint_sdiff⟩

/-- `X` decomposes as the union of `partX0`, `partX1`, `partX2`, and `partX3`. -/
theorem partX_union_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : partX0 G X ∪ partX1 G X ∪ partX2 G X ∪ partX3 G X = X := by
  ext v; simp only [Finset.mem_union, mem_partX2_iff]
  refine ⟨fun h ↦ ?_, fun hv ↦ by tauto⟩
  rcases h with ((h | h) | h) | h
  · exact (mem_partX0_iff.mp h).1
  · exact (mem_partX1_iff.mp h).1
  · exact h.1
  · exact (mem_partX3_iff.mp h).1

/-- Cardinality decomposition of `X` across `partX0`, `partX1`, `partX2`, and `partX3`. -/
theorem card_eq_sum_card_partX {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) :
    X.card = (partX0 G X).card + (partX1 G X).card + (partX2 G X).card + (partX3 G X).card := by
  obtain ⟨d01, d03, d13, d2⟩ := disjoint_partX G X
  have hu : (partX0 G X ∪ partX1 G X ∪ partX3 G X) ∪ partX2 G X = X := by
    conv_rhs => rw [← partX_union_eq G X]
    ext v; simp only [Finset.mem_union]; tauto
  conv_lhs => rw [← hu]
  rw [Finset.card_union_of_disjoint d2,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d03, d13⟩),
    Finset.card_union_of_disjoint d01]; omega

/-- On any triangle-free subset `X`, the triangle part `partX3 G X` is empty. -/
theorem partX3_eq_empty_of_isTriangleFreeOn {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Finset V} (htri : IsTriangleFreeOn G X) : partX3 G X = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; rintro v hv
  obtain ⟨hvX, _, a, ha, b, hb, _, hva, hvb, hab⟩ := mem_partX3_iff.mp hv
  exact isTriangleFreeOn_iff.mp htri v hvX a ha b hb ⟨hva, hab, hvb.symm⟩

/-- Every `X`-neighbor `w` of `v ∈ partX1 G X` also lies in `partX1 G X`, and `{v, w}` is an
isolated edge of `G[X]`. -/
theorem mem_partX1_of_mem_partX1_adj {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : Finset V} {v w : V} (hv : v ∈ partX1 G X) (hw : w ∈ X) (hadj : G.Adj v w) :
    w ∈ partX1 G X ∧ X.filter (G.Adj v) = {w} ∧ X.filter (G.Adj w) = {v} := by
  obtain ⟨hvX, hdv, hall⟩ := mem_partX1_iff.mp hv
  have hdw : degIn G X w = 1 := hall w hw hadj
  have hfv := filter_eq_singleton_of_degIn_one hdv hw hadj
  have hfw := filter_eq_singleton_of_degIn_one hdw hvX hadj.symm
  refine ⟨mem_partX1_iff.mpr ⟨hw, hdw, fun z hz hzw ↦ ?_⟩, hfv, hfw⟩
  exact Finset.mem_singleton.mp (hfw ▸ Finset.mem_filter.mpr ⟨hz, hzw⟩) ▸ hdv

/-- Every `v ∈ partX1 G X` has a unique neighbor in `X`. -/
theorem existsUnique_adj_of_mem_partX1 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : Finset V} {v : V} (hv : v ∈ partX1 G X) : ∃! w, w ∈ X ∧ G.Adj v w := by
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (degIn_apply G X v ▸ (mem_partX1_iff.mp hv).2.1)
  exact ⟨w, Finset.mem_filter.mp (hw ▸ Finset.mem_singleton_self w),
    fun z hz ↦ Finset.mem_singleton.mp (hw ▸ Finset.mem_filter.mpr hz)⟩

/-- The isolated-edge part `partX1 G X` has even cardinality. -/
theorem two_dvd_card_partX1 {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    2 ∣ (partX1 G X).card := by
  refine ⟨(G.induce (partX1 G X : Set V)).edgeFinset.card, ?_⟩
  rw [← sum_degIn_self_eq_twice_card_edgeFinset_induce]
  trans ∑ _ ∈ partX1 G X, 1
  · simp
  · refine Finset.sum_congr rfl fun v hv ↦ ?_
    obtain ⟨w, ⟨hwX, hadj⟩, _⟩ := existsUnique_adj_of_mem_partX1 hv
    obtain ⟨hw1, hfv, _⟩ := mem_partX1_of_mem_partX1_adj hv hwX hadj
    have heq : (partX1 G X).filter (G.Adj v) = {w} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hz1, hzv⟩ ↦ Finset.mem_singleton.mp
        (hfv ▸ Finset.mem_filter.mpr ⟨(mem_partX1_iff.mp hz1).1, hzv⟩),
        fun h ↦ h ▸ ⟨hw1, hadj⟩⟩
    rw [degIn_apply, heq, Finset.card_singleton]

/-! ### 3. Star and Triangle Component Structure and Degree / Edge Sums -/

section StarAndTriangleParts

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V}

/-- Any vertex `v ∈ X` in a triangle `{v, a, b} ⊆ X` of a `P₄`-free `X` lies in `partX3 G X`. -/
theorem mem_partX3_of_triangle (hP4 : IsP4FreeOn G X) {v a b : V} (hv : v ∈ X) (ha : a ∈ X)
    (hb : b ∈ X) (hva : G.Adj v a) (hvb : G.Adj v b) (hab : G.Adj a b) :
    X.filter (G.Adj v) = {a, b} ∧ v ∈ partX3 G X := by
  have hfilt : X.filter (G.Adj v) = {a, b} := by
    ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hzX, hzv⟩ ↦ ?_, ?_⟩
    · by_contra! hne
      have hpw : List.Pairwise (· ≠ ·) [z, v, a, b] := by
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
        exact ⟨⟨hzv.ne.symm, hne.1, hne.2⟩, ⟨hva.ne, hvb.ne⟩, hab.ne, fun _ ↦ False.elim⟩
      exact isP4FreeOn_iff.mp hP4 z hzX v hv a ha b hb hpw ⟨hzv.symm, hva, hab⟩
    · rintro (rfl | rfl); exacts [⟨ha, hva⟩, ⟨hb, hvb⟩]
  exact ⟨hfilt, mem_partX3_iff.mpr ⟨hv, by rw [degIn_apply, hfilt, Finset.card_pair hab.ne],
    a, ha, b, hb, hab.ne, hva, hvb, hab⟩⟩

/-- Every `v ∈ partX3 G X` in a `P₄`-free `X` forms an isolated triangle component of `G[X]`. -/
theorem exists_triangle_of_mem_partX3 (hP4 : IsP4FreeOn G X) {v : V} (hv : v ∈ partX3 G X) :
    ∃ a ∈ partX3 G X, ∃ b ∈ partX3 G X, a ≠ b ∧ G.Adj a b ∧
      X.filter (G.Adj v) = {a, b} ∧ X.filter (G.Adj a) = {v, b} ∧ X.filter (G.Adj b) = {v, a} := by
  obtain ⟨hvX, _, a, haX, b, hbX, hab_ne, hva, hvb, hab⟩ := mem_partX3_iff.mp hv
  obtain ⟨hfv, _⟩ := mem_partX3_of_triangle hP4 hvX haX hbX hva hvb hab
  obtain ⟨hfa, ha3⟩ := mem_partX3_of_triangle hP4 haX hvX hbX hva.symm hab hvb
  obtain ⟨hfb, hb3⟩ := mem_partX3_of_triangle hP4 hbX hvX haX hvb.symm hab.symm hva
  exact ⟨a, ha3, b, hb3, hab_ne, hab, hfv, hfa, hfb⟩

/-- On any `P₄`-free subset `X`, the triangle part `partX3 G X` has cardinality divisible by `3`. -/
theorem three_dvd_card_partX3 (hP4 : IsP4FreeOn G X) : 3 ∣ (partX3 G X).card := by
  let tri : V → Finset V := fun v ↦ insert v (X.filter (G.Adj v))
  have htri_eq : ∀ v ∈ partX3 G X, ∀ w ∈ tri v, tri w = tri v ∧ w ∈ partX3 G X := by
    intro v hv w hw
    obtain ⟨a, ha3, b, hb3, _, _, hfv, hfa, hfb⟩ := exists_triangle_of_mem_partX3 hP4 hv
    simp only [tri, hfv, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨rfl, hv⟩
    · refine ⟨by ext z; simp [tri, hfv, hfa]; tauto, ha3⟩
    · refine ⟨by ext z; simp [tri, hfv, hfb]; tauto, hb3⟩
  let Ts := (partX3 G X).image tri
  have hbiU : Ts.biUnion id = partX3 G X := by
    ext w; simp only [Ts, Finset.mem_biUnion, Finset.mem_image, id_eq]
    exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, hw⟩ ↦ (htri_eq v hv w hw).2,
      fun hw ↦ ⟨tri w, ⟨w, hw, rfl⟩, Finset.mem_insert_self _ _⟩⟩
  have hdisj : Set.PairwiseDisjoint (Ts : Set (Finset V)) id := fun T₁ h₁ T₂ h₂ hne ↦ by
    refine Finset.disjoint_left.mpr fun w hw1 hw2 ↦ hne ?_
    obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp h₂
    exact (htri_eq v₁ hv₁ w hw1).1.symm.trans (htri_eq v₂ hv₂ w hw2).1
  have hcard3 : ∀ T ∈ Ts, T.card = 3 := fun T hT ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hT
    rw [Finset.card_insert_of_notMem (by simp), ← degIn_apply, (mem_partX3_iff.mp hv).2.1]
  rw [← hbiU, Finset.card_biUnion hdisj]; dsimp only [id_eq]
  rw [Finset.sum_congr rfl fun T hT ↦ hcard3 T hT]; simp [mul_comm]

/-- On a `P₄`-free subset `X`, `partX2 G X` is closed under `X`-adjacency. -/
theorem mem_partX2_of_mem_partX2_adj (hP4 : IsP4FreeOn G X) {v w : V} (hv : v ∈ partX2 G X)
    (hw : w ∈ X) (hadj : G.Adj v w) : w ∈ partX2 G X := by
  obtain ⟨hvX, _, hv1, hv3⟩ := mem_partX2_iff.mp hv
  refine mem_partX2_iff.mpr ⟨hw, fun hw0 ↦ degIn_eq_zero_iff.mp (mem_partX0_iff.mp hw0).2 v hvX
    hadj.symm, fun hw1 ↦ hv1 (mem_partX1_of_mem_partX1_adj hw1 hvX hadj.symm).1, fun hw3 ↦ hv3 ?_⟩
  obtain ⟨a, ha3, b, hb3, _, _, hfw, _, _⟩ := exists_triangle_of_mem_partX3 hP4 hw3
  rcases Finset.mem_insert.mp (hfw ▸ Finset.mem_filter.mpr ⟨hvX, hadj.symm⟩) with rfl | hv'
  · exact ha3
  · exact Finset.mem_singleton.mp hv' ▸ hb3

/-- On a `P₄`-free subset `X`, star centers `partX2Center G X` form an independent set in `G`. -/
theorem not_adj_of_mem_partX2Center (hP4 : IsP4FreeOn G X) {c₁ c₂ : V}
    (hc₁ : c₁ ∈ partX2Center G X) (hc₂ : c₂ ∈ partX2Center G X) : ¬ G.Adj c₁ c₂ := by
  intro hadj
  obtain ⟨hc1_2, _⟩ := mem_partX2Center_iff.mp hc₁
  obtain ⟨hc2_2, _⟩ := mem_partX2Center_iff.mp hc₂
  obtain ⟨hc1X, _, _, hc1_not3⟩ := mem_partX2_iff.mp hc1_2
  have hc2X : c₂ ∈ X := (mem_partX2_iff.mp hc2_2).1
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < ((X.filter (G.Adj c₁)).erase c₂).card by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hc2X, hadj⟩), ← degIn_apply]; omega)
  obtain ⟨d, hd⟩ := Finset.card_pos.mp (show 0 < ((X.filter (G.Adj c₂)).erase c₁).card by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hc1X, hadj.symm⟩), ← degIn_apply]; omega)
  rw [Finset.mem_erase, Finset.mem_filter] at ha hd
  have had : a ≠ d := fun h ↦ hc1_not3
    (mem_partX3_of_triangle hP4 hc1X ha.2.1 hc2X ha.2.2 hadj (h ▸ hd.2.2.symm)).2
  have hpw : List.Pairwise (· ≠ ·) [a, c₁, c₂, d] := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    exact ⟨⟨ha.2.2.ne.symm, ha.1, had⟩, ⟨hadj.ne, hd.1.symm⟩, hd.2.2.ne, fun _ ↦ False.elim⟩
  exact isP4FreeOn_iff.mp hP4 a ha.2.1 c₁ hc1X c₂ hc2X d hd.2.1 hpw ⟨ha.2.2.symm, hadj, hd.2.2⟩

/-- Every neighbor in `X` of `c ∈ partX2Center G X` lies in `partX2 G X \ partX2Center G X`. -/
theorem mem_sdiff_partX2Center_of_mem_partX2Center_adj (hP4 : IsP4FreeOn G X) {c w : V}
    (hc : c ∈ partX2Center G X) (hw : w ∈ X) (hadj : G.Adj c w) :
    w ∈ partX2 G X \ partX2Center G X :=
  Finset.mem_sdiff.mpr ⟨mem_partX2_of_mem_partX2_adj hP4 (mem_partX2Center_iff.mp hc).1 hw hadj,
    fun hwC ↦ not_adj_of_mem_partX2Center hP4 hc hwC hadj⟩

/-- Every leaf `w ∈ partX2 G X \ partX2Center G X` has `degIn G X w = 1` and a unique center. -/
theorem degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff (hP4 : IsP4FreeOn G X) {w : V}
    (hw : w ∈ partX2 G X \ partX2Center G X) :
    degIn G X w = 1 ∧ ∃! c, c ∈ partX2Center G X ∧ G.Adj w c := by
  obtain ⟨hw2, hw_notC⟩ := Finset.mem_sdiff.mp hw
  obtain ⟨hwX, hw0, hw1, _⟩ := mem_partX2_iff.mp hw2
  have hpos : 0 < degIn G X w := Nat.pos_of_ne_zero fun h0 ↦ hw0 (mem_partX0_iff.mpr ⟨hwX, h0⟩)
  have hlt2 : ¬ 2 ≤ degIn G X w := fun h2 ↦ hw_notC (mem_partX2Center_iff.mpr ⟨hw2, h2⟩)
  have hd1 : degIn G X w = 1 := by omega
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp (degIn_apply G X w ▸ hd1)
  obtain ⟨hcX, hwc⟩ := Finset.mem_filter.mp (hc_eq ▸ Finset.mem_singleton_self c)
  have hcC : c ∈ partX2Center G X := mem_partX2Center_iff.mpr
    ⟨mem_partX2_of_mem_partX2_adj hP4 hw2 hcX hwc, le_of_not_gt fun hlt ↦ by
      have hdc_pos : 0 < degIn G X c := degIn_pos_iff.mpr ⟨w, hwX, hwc.symm⟩
      exact hw1 (mem_partX1_iff.mpr ⟨hwX, hd1, fun z hz hzw ↦
        Finset.mem_singleton.mp (hc_eq ▸ Finset.mem_filter.mpr ⟨hz, hzw⟩) ▸ by omega⟩)⟩
  refine ⟨hd1, c, ⟨hcC, hwc⟩, fun z ⟨hzC, hwz⟩ ↦ Finset.mem_singleton.mp
    (hc_eq ▸ Finset.mem_filter.mpr ⟨(mem_partX2_iff.mp (mem_partX2Center_iff.mp hzC).1).1, hwz⟩)⟩

/-- Every `v ∈ partX2PendantTwo G X` has a unique degree-`2` center and sibling leaf in `X`. -/
theorem exists_other_pendant_of_mem_partX2PendantTwo (hP4 : IsP4FreeOn G X) {v : V}
    (hv : v ∈ partX2PendantTwo G X) :
    ∃ c ∈ partX2Center G X, ∃ v' ∈ partX2PendantTwo G X, v' ≠ v ∧ degIn G X c = 2 ∧
      X.filter (G.Adj c) = {v, v'} ∧ X.filter (G.Adj v) = {c} ∧ X.filter (G.Adj v') = {c} := by
  obtain ⟨hv2, hv_notC, c, hcC, hvc, hdc2⟩ := mem_partX2PendantTwo_iff.mp hv
  have hvX : v ∈ X := (mem_partX2_iff.mp hv2).1
  have hcX : c ∈ X := (mem_partX2_iff.mp (mem_partX2Center_iff.mp hcC).1).1
  have hdv1 := (degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff hP4
    (Finset.mem_sdiff.mpr ⟨hv2, hv_notC⟩)).1
  obtain ⟨v', hv'_eq⟩ := Finset.card_eq_one.mp (show ((X.filter (G.Adj c)).erase v).card = 1 by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hvX, hvc.symm⟩), ← degIn_apply, hdc2])
  obtain ⟨hv'_ne, hv'f⟩ := Finset.mem_erase.mp (hv'_eq ▸ Finset.mem_singleton_self v')
  obtain ⟨hv'X, hcv'⟩ := Finset.mem_filter.mp hv'f
  have hv'_sd := mem_sdiff_partX2Center_of_mem_partX2Center_adj hP4 hcC hv'X hcv'
  refine ⟨c, hcC, v', mem_partX2PendantTwo_iff.mpr
    ⟨(Finset.mem_sdiff.mp hv'_sd).1, (Finset.mem_sdiff.mp hv'_sd).2, c, hcC, hcv'.symm, hdc2⟩,
    hv'_ne, hdc2, by rw [← Finset.insert_erase (Finset.mem_filter.mpr ⟨hvX, hvc.symm⟩), hv'_eq],
    filter_eq_singleton_of_degIn_one hdv1 hcX hvc,
    filter_eq_singleton_of_degIn_one
      (degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff hP4 hv'_sd).1 hcX hcv'.symm⟩

/-- Every `v ∈ partX2 G X \ (partX2Center G X ∪ partX2PendantTwo G X)` has center degree `≥ 3`. -/
theorem three_le_degIn_center_of_mem_partX2_sdiff_pendantTwo (hP4 : IsP4FreeOn G X) {v : V}
    (hv : v ∈ partX2 G X \ (partX2Center G X ∪ partX2PendantTwo G X)) :
    ∃ c ∈ partX2Center G X, 3 ≤ degIn G X c ∧ X.filter (G.Adj v) = {c} := by
  rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hv
  obtain ⟨hv2, hv_notC, hv_notP2⟩ := hv
  obtain ⟨hdv1, c, ⟨hcC, hvc⟩, _⟩ := degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff hP4
    (Finset.mem_sdiff.mpr ⟨hv2, hv_notC⟩)
  have hc2 : 2 ≤ degIn G X c := (mem_partX2Center_iff.mp hcC).2
  have hc_ne2 : degIn G X c ≠ 2 := fun h2 ↦ hv_notP2
    (mem_partX2PendantTwo_iff.mpr ⟨hv2, hv_notC, c, hcC, hvc, h2⟩)
  exact ⟨c, hcC, by omega, filter_eq_singleton_of_degIn_one hdv1
    (mem_partX2_iff.mp (mem_partX2Center_iff.mp hcC).1).1 hvc⟩

/-- On a `P₄`-free `X`, summing `degIn G X c` over `partX2Center G X` counts star leaves. -/
theorem sum_degIn_partX2Center (hP4 : IsP4FreeOn G X) :
    ∑ c ∈ partX2Center G X, degIn G X c = (partX2 G X).card - (partX2Center G X).card := by
  have hbiU : (partX2Center G X).biUnion (fun c ↦ X.filter (G.Adj c)) =
      partX2 G X \ partX2Center G X := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_filter]
    refine ⟨fun ⟨c, hcC, hwX, hcw⟩ ↦ mem_sdiff_partX2Center_of_mem_partX2Center_adj hP4 hcC hwX hcw,
      fun hw ↦ ?_⟩
    obtain ⟨_, c, ⟨hcC, hwc⟩, _⟩ := degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff hP4 hw
    exact ⟨c, hcC, (mem_partX2_iff.mp (Finset.mem_sdiff.mp hw).1).1, hwc.symm⟩
  have hdisj : Set.PairwiseDisjoint (partX2Center G X : Set V) (fun c ↦ X.filter (G.Adj c)) :=
    fun c₁ hc₁ c₂ hc₂ hne ↦ Finset.disjoint_left.mpr fun w hw1 hw2 ↦ hne <| by
      obtain ⟨hwX, hcw1⟩ := Finset.mem_filter.mp hw1
      obtain ⟨_, _, _, huniq⟩ := degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff hP4
        (mem_sdiff_partX2Center_of_mem_partX2Center_adj hP4 hc₁ hwX hcw1)
      exact (huniq c₁ ⟨hc₁, hcw1.symm⟩).trans
        (huniq c₂ ⟨hc₂, (Finset.mem_filter.mp hw2).2.symm⟩).symm
  simp_rw [degIn_apply]
  rw [← Finset.card_biUnion hdisj, hbiU, Finset.card_sdiff,
    Finset.inter_eq_left.mpr fun _ hx ↦ (mem_partX2Center_iff.mp hx).1]

/-- On a `P₄`-free `X`, each star has at least `3` vertices: `3 * |X₂'| ≤ |X₂|`. -/
theorem three_mul_card_partX2Center_le_card_partX2 (hP4 : IsP4FreeOn G X) :
    3 * (partX2Center G X).card ≤ (partX2 G X).card := by
  have hle : 2 * (partX2Center G X).card ≤ ∑ c ∈ partX2Center G X, degIn G X c := by
    simpa [mul_comm] using Finset.sum_le_sum fun c (hc : c ∈ partX2Center G X) ↦
      (mem_partX2Center_iff.mp hc).2
  have := sum_degIn_partX2Center hP4
  have := Finset.card_le_card (s := partX2Center G X) (t := partX2 G X)
    fun _ hx ↦ (mem_partX2Center_iff.mp hx).1
  omega

/-- Excess-degree sum over star centers `partX2Center G X` on a `P₄`-free subset `X`. -/
theorem sum_degIn_sub_one_partX2Center (hP4 : IsP4FreeOn G X) :
    ∑ c ∈ partX2Center G X, (degIn G X c - 1) =
      (partX2 G X).card - 2 * (partX2Center G X).card := by
  have hadd : (∑ c ∈ partX2Center G X, (degIn G X c - 1)) + (partX2Center G X).card =
      ∑ c ∈ partX2Center G X, degIn G X c := by
    have hc1 : (partX2Center G X).card = ∑ _ ∈ partX2Center G X, 1 := by simp
    rw [hc1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c hc ↦ by have := (mem_partX2Center_iff.mp hc).2; omega
  have := sum_degIn_partX2Center hP4; have := three_mul_card_partX2Center_le_card_partX2 hP4; omega

/-- Degree sum `∑ v ∈ X, degIn G X v` across the `P₄`-free partition of `X`. -/
theorem sum_degIn_eq_partX (hP4 : IsP4FreeOn G X) :
    ∑ v ∈ X, degIn G X v = (partX1 G X).card + 2 * ((partX2 G X).card - (partX2Center G X).card) +
      2 * (partX3 G X).card := by
  obtain ⟨d01, d03, d13, d2⟩ := disjoint_partX G X
  have hu : (partX0 G X ∪ partX1 G X ∪ partX3 G X) ∪ partX2 G X = X := by
    conv_rhs => rw [← partX_union_eq G X]
    ext v; simp only [Finset.mem_union]; tauto
  have hdom : ∑ v ∈ X, degIn G X v =
      ∑ v ∈ (partX0 G X ∪ partX1 G X ∪ partX3 G X) ∪ partX2 G X, degIn G X v := by rw [hu]
  rw [hdom, Finset.sum_union d2, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨d03, d13⟩),
    Finset.sum_union d01]
  have s0 : ∑ v ∈ partX0 G X, degIn G X v = 0 :=
    Finset.sum_eq_zero fun v hv ↦ (mem_partX0_iff.mp hv).2
  have s1 : ∑ v ∈ partX1 G X, degIn G X v = (partX1 G X).card :=
    (Finset.sum_congr rfl fun v hv ↦ (mem_partX1_iff.mp hv).2.1).trans (by simp)
  have s3 : ∑ v ∈ partX3 G X, degIn G X v = 2 * (partX3 G X).card :=
    (Finset.sum_congr rfl fun v hv ↦ (mem_partX3_iff.mp hv).2.1).trans (by simp [mul_comm])
  have hsub : partX2Center G X ⊆ partX2 G X := fun _ hx ↦ (mem_partX2Center_iff.mp hx).1
  have s2 : ∑ v ∈ partX2 G X, degIn G X v =
      2 * ((partX2 G X).card - (partX2Center G X).card) := by
    conv_lhs => rw [← Finset.union_sdiff_of_subset hsub]
    rw [Finset.sum_union Finset.disjoint_sdiff, sum_degIn_partX2Center hP4]
    have sleaf : ∑ w ∈ partX2 G X \ partX2Center G X, degIn G X w =
        (partX2 G X).card - (partX2Center G X).card :=
      (Finset.sum_congr rfl fun w hw ↦
        (degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff hP4 hw).1).trans
        (by rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_sdiff,
          Finset.inter_eq_left.mpr hsub])
    rw [sleaf]; omega
  rw [s0, s1, s2, s3]; omega

/-- Internal edge count `(G.induce X).edgeFinset.card` across the `P₄`-free partition of `X`. -/
theorem card_edgeFinset_induce_eq_partX (hP4 : IsP4FreeOn G X) :
    (G.induce (X : Set V)).edgeFinset.card =
      (partX1 G X).card / 2 + ((partX2 G X).card - (partX2Center G X).card) +
        (partX3 G X).card := by
  apply Nat.mul_left_cancel (by omega : 0 < 2)
  rw [← sum_degIn_self_eq_twice_card_edgeFinset_induce, sum_degIn_eq_partX hP4]
  obtain ⟨m, hm⟩ := two_dvd_card_partX1 G X; rw [hm]; omega

end StarAndTriangleParts

end Papers.arxiv_2406_17820

end
