module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Artem Pyatkin, "A note on
   semi-transitivity of Mycielski graphs", arXiv:2408.05066, https://arxiv.org/abs/2408.05066.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05066.Defs

/-!
# Down-Set Cut Reversal and the Kitaev–Sun Source/Sink Theorem

Develops down-set and up-set cut reversal (`cutReverse`) on semi-transitive digraphs and proves
the Kitaev–Sun source/sink theorem on arbitrary (possibly empty or infinite) vertex types:

1. **Down-sets, up-sets, and cut reversal (`IsDownSet`, `IsUpSet`, `cutReverse`)**: downward
   and upward arc-closure predicates, symmetric reversal across a cut `(I, Iᶜ)`, preservation
   of `Digraph.IsLoopless`, `Digraph.IsOriented`, and `Digraph.IsOrientationOf`, and the strict
   reachability down-set `reachDownSet D v = {u | TransGen D.Adj u v}`.
2. **Cut-reversal invariance (`IsSemiTransitiveDigraph.cutReverse_of_isDownSet`,
   `IsSemiTransitiveDigraph.cutReverse_of_isUpSet`)**: reversing all arcs crossing between a
   down-set (or up-set) `I` and `Iᶜ` preserves acyclicity and path-transitivity via cyclic shift
   of any shortcutted path crossing the cut.
3. **Kitaev–Sun source and sink theorem (`IsSemiTransitive.exists_isSource`,
   `IsSemiTransitive.exists_isSink`)**: every semi-transitive simple graph `G` on an arbitrary
   vertex type `V` admits a semi-transitive orientation in which a prescribed vertex `v : V` is a
   source, and one in which `v` is a sink.

## Main declarations

- `IsDownSet`, `IsUpSet`, `cutReverse`, `reachDownSet`
- `IsSemiTransitiveDigraph.cutReverse_of_isDownSet`,
  `IsSemiTransitiveDigraph.cutReverse_of_isUpSet`,
  `IsSemiTransitiveDigraph.isSource_cutReverse_reachDownSet`
- `IsSemiTransitive.exists_isSource`, `IsSemiTransitive.exists_isSink`

## Source correspondence

- `main.tex` (`arXiv:2408.05066`, Section 1.1, lines 173–177):
  - `\label{source-thm}` (`[KS]`, Kitaev–Sun source/sink theorem): `IsDownSet`, `IsUpSet`,
    `cutReverse`, `IsSemiTransitiveDigraph.cutReverse_of_isDownSet`,
    `IsSemiTransitiveDigraph.cutReverse_of_isUpSet`, `reachDownSet`,
    `IsSemiTransitiveDigraph.isSource_cutReverse_reachDownSet`,
    `IsSemiTransitive.exists_isSource`, `IsSemiTransitive.exists_isSink`.
-/

public section

namespace Papers.arxiv_2408_05066

open Function Relation

section CutReversal

variable {V : Type*}

/-- A subset `I : Set V` is a down-set of `D` if it is closed downward along arcs: whenever
`D.Adj u w` and `w ∈ I`, we have `u ∈ I`. -/
def IsDownSet (D : Digraph V) (I : Set V) : Prop :=
  ∀ ⦃u w : V⦄, D.Adj u w → w ∈ I → u ∈ I

/-- Definitional unfolding of `IsDownSet`. -/
lemma isDownSet_def (D : Digraph V) (I : Set V) :
    IsDownSet D I = ∀ ⦃u w : V⦄, D.Adj u w → w ∈ I → u ∈ I := by rfl

/-- Characterization of `IsDownSet`. -/
@[grind =] theorem isDownSet_iff {D : Digraph V} {I : Set V} :
    IsDownSet D I ↔ ∀ ⦃u w : V⦄, D.Adj u w → w ∈ I → u ∈ I := .rfl

/-- Downward propagation along an arc into a down-set. -/
theorem IsDownSet.mem_of_adj {D : Digraph V} {I : Set V} (h : IsDownSet D I)
    {u w : V} (huw : D.Adj u w) (hw : w ∈ I) : u ∈ I :=
  h huw hw

/-- A subset `I : Set V` is an up-set of `D` if it is closed upward along arcs: whenever
`D.Adj u w` and `u ∈ I`, we have `w ∈ I`. -/
def IsUpSet (D : Digraph V) (I : Set V) : Prop :=
  ∀ ⦃u w : V⦄, D.Adj u w → u ∈ I → w ∈ I

/-- Definitional unfolding of `IsUpSet`. -/
lemma isUpSet_def (D : Digraph V) (I : Set V) :
    IsUpSet D I = ∀ ⦃u w : V⦄, D.Adj u w → u ∈ I → w ∈ I := by rfl

/-- Characterization of `IsUpSet`. -/
@[grind =] theorem isUpSet_iff {D : Digraph V} {I : Set V} :
    IsUpSet D I ↔ ∀ ⦃u w : V⦄, D.Adj u w → u ∈ I → w ∈ I := .rfl

/-- Upward propagation along an arc out of an up-set. -/
theorem IsUpSet.mem_of_adj {D : Digraph V} {I : Set V} (h : IsUpSet D I)
    {u w : V} (huw : D.Adj u w) (hu : u ∈ I) : w ∈ I :=
  h huw hu

/-- `I` is an up-set of `D` if and only if `Iᶜ` is a down-set of `D`. -/
theorem isUpSet_iff_isDownSet_compl {D : Digraph V} {I : Set V} :
    IsUpSet D I ↔ IsDownSet D Iᶜ :=
  ⟨fun h _ _ huw hw hu ↦ hw (h huw hu),
    fun h _ _ huw hu ↦ by_contra fun hw ↦ h huw hw hu⟩

/-- The complement of a down-set is an up-set. -/
theorem IsDownSet.compl_isUpSet {D : Digraph V} {I : Set V} (h : IsDownSet D I) :
    IsUpSet D Iᶜ :=
  isUpSet_iff_isDownSet_compl.mpr (by simpa only [compl_compl] using h)

/-- The complement of an up-set is a down-set. -/
theorem IsUpSet.compl_isDownSet {D : Digraph V} {I : Set V} (h : IsUpSet D I) :
    IsDownSet D Iᶜ :=
  isUpSet_iff_isDownSet_compl.mp h

/-- The empty set is a down-set of any digraph. -/
@[simp] theorem isDownSet_empty (D : Digraph V) : IsDownSet D ∅ :=
  fun _ _ _ h ↦ h.elim

/-- `Set.univ` is a down-set of any digraph. -/
@[simp] theorem isDownSet_univ (D : Digraph V) : IsDownSet D Set.univ :=
  fun _ _ _ _ ↦ trivial

/-- Every set is a down-set of the empty digraph `⊥`. -/
@[simp] theorem isDownSet_bot (I : Set V) : IsDownSet (⊥ : Digraph V) I :=
  fun _ _ h ↦ h.elim

/-- The empty set is an up-set of any digraph. -/
@[simp] theorem isUpSet_empty (D : Digraph V) : IsUpSet D ∅ :=
  fun _ _ _ h ↦ h.elim

/-- `Set.univ` is an up-set of any digraph. -/
@[simp] theorem isUpSet_univ (D : Digraph V) : IsUpSet D Set.univ :=
  fun _ _ _ _ ↦ trivial

/-- Every set is an up-set of the empty digraph `⊥`. -/
@[simp] theorem isUpSet_bot (I : Set V) : IsUpSet (⊥ : Digraph V) I :=
  fun _ _ h ↦ h.elim

/-- A subset is a down-set of `D.reverse` if and only if it is an up-set of `D`. -/
@[simp] theorem isDownSet_reverse_iff {D : Digraph V} {I : Set V} :
    IsDownSet D.reverse I ↔ IsUpSet D I :=
  ⟨fun h _ _ huw hu ↦ h huw hu, fun h _ _ huw hw ↦ h huw hw⟩

/-- A subset is an up-set of `D.reverse` if and only if it is a down-set of `D`. -/
@[simp] theorem isUpSet_reverse_iff {D : Digraph V} {I : Set V} :
    IsUpSet D.reverse I ↔ IsDownSet D I :=
  ⟨fun h _ _ huw hw ↦ h huw hw, fun h _ _ huw hu ↦ h huw hu⟩

/-- The cut reversal `cutReverse D I` reverses every arc between `I` and `Iᶜ` while preserving
all arcs with both endpoints in `I` or both in `Iᶜ`. -/
def cutReverse (D : Digraph V) (I : Set V) : Digraph V where
  Adj x y := ((x ∈ I ↔ y ∈ I) ∧ D.Adj x y) ∨ (¬ (x ∈ I ↔ y ∈ I) ∧ D.Adj y x)

/-- Definitional unfolding of `cutReverse`. -/
lemma cutReverse_def (D : Digraph V) (I : Set V) :
    cutReverse D I =
      ⟨fun x y ↦ ((x ∈ I ↔ y ∈ I) ∧ D.Adj x y) ∨ (¬ (x ∈ I ↔ y ∈ I) ∧ D.Adj y x)⟩ := by rfl

/-- Adjacency characterization for `cutReverse`. -/
@[simp, grind =] theorem cutReverse_adj (D : Digraph V) (I : Set V) (x y : V) :
    (cutReverse D I).Adj x y ↔
      ((x ∈ I ↔ y ∈ I) ∧ D.Adj x y) ∨ (¬ (x ∈ I ↔ y ∈ I) ∧ D.Adj y x) := .rfl

/-- Inside `I`, `cutReverse D I` agrees with `D`. -/
theorem cutReverse_adj_of_mem_of_mem {D : Digraph V} {I : Set V} {x y : V}
    (hx : x ∈ I) (hy : y ∈ I) : (cutReverse D I).Adj x y ↔ D.Adj x y := by
  simp [hx, hy]

/-- Outside `I`, `cutReverse D I` agrees with `D`. -/
theorem cutReverse_adj_of_notMem_of_notMem {D : Digraph V} {I : Set V} {x y : V}
    (hx : x ∉ I) (hy : y ∉ I) : (cutReverse D I).Adj x y ↔ D.Adj x y := by
  simp [hx, hy]

/-- From `I` to `Iᶜ`, `cutReverse D I` reverses arcs of `D`. -/
theorem cutReverse_adj_of_mem_of_notMem {D : Digraph V} {I : Set V} {x y : V}
    (hx : x ∈ I) (hy : y ∉ I) : (cutReverse D I).Adj x y ↔ D.Adj y x := by
  simp [hx, hy]

/-- From `Iᶜ` to `I`, `cutReverse D I` reverses arcs of `D`. -/
theorem cutReverse_adj_of_notMem_of_mem {D : Digraph V} {I : Set V} {x y : V}
    (hx : x ∉ I) (hy : y ∈ I) : (cutReverse D I).Adj x y ↔ D.Adj y x := by
  simp [hx, hy]

/-- Cut reversal along `Iᶜ` coincides with cut reversal along `I`. -/
@[simp] theorem cutReverse_compl (D : Digraph V) (I : Set V) :
    cutReverse D Iᶜ = cutReverse D I := by
  ext x y
  simp only [cutReverse_adj, Set.mem_compl_iff, not_iff_not]

/-- Cut reversal along `∅` leaves `D` unchanged. -/
@[simp] theorem cutReverse_empty (D : Digraph V) : cutReverse D ∅ = D := by
  ext x y
  simp only [cutReverse_adj, Set.mem_empty_iff_false, iff_self, true_and, not_true_eq_false,
    false_and, or_false]

/-- Cut reversal along `Set.univ` leaves `D` unchanged. -/
@[simp] theorem cutReverse_univ (D : Digraph V) : cutReverse D Set.univ = D := by
  ext x y
  simp only [cutReverse_adj, Set.mem_univ, iff_self, true_and, not_true_eq_false, false_and,
    or_false]

/-- Cut reversal along `I` is an involution. -/
@[simp] theorem cutReverse_cutReverse (D : Digraph V) (I : Set V) :
    cutReverse (cutReverse D I) I = D := by
  ext x y
  by_cases hx : x ∈ I <;> by_cases hy : y ∈ I <;> simp [hx, hy]

/-- Cut reversal of the empty digraph `⊥` is `⊥`. -/
@[simp] theorem cutReverse_bot (I : Set V) : cutReverse (⊥ : Digraph V) I = ⊥ := by
  ext x y
  simp only [cutReverse_adj, Digraph.bot_adj, and_false, or_self]

/-- Cut reversal commutes with global arc reversal `Digraph.reverse`. -/
@[simp] theorem reverse_cutReverse (D : Digraph V) (I : Set V) :
    (cutReverse D I).reverse = cutReverse D.reverse I := by
  ext x y
  by_cases hx : x ∈ I <;> by_cases hy : y ∈ I <;> simp [hx, hy]

/-- Cut reversal preserves the inclusive underlying simple graph. -/
@[simp] theorem toSimpleGraphInclusive_cutReverse (D : Digraph V) (I : Set V) :
    (cutReverse D I).toSimpleGraphInclusive = D.toSimpleGraphInclusive := by
  ext x y
  by_cases hx : x ∈ I <;> by_cases hy : y ∈ I <;>
    simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, hx, hy, or_comm]

/-- Cut reversal preserves and reflects looplessness. -/
@[simp] theorem isLoopless_cutReverse_iff {D : Digraph V} {I : Set V} :
    (cutReverse D I).IsLoopless ↔ D.IsLoopless := by
  simp [Digraph.isLoopless_iff]

/-- Cut reversal preserves and reflects asymmetry (`Digraph.IsOriented`). -/
@[simp] theorem isOriented_cutReverse_iff {D : Digraph V} {I : Set V} :
    (cutReverse D I).IsOriented ↔ D.IsOriented := by
  have fwd : ∀ E : Digraph V, E.IsOriented → (cutReverse E I).IsOriented := by
    intro E hE x y hxy hyx
    by_cases hx : x ∈ I <;> by_cases hy : y ∈ I
    · exact hE ((cutReverse_adj_of_mem_of_mem hx hy).mp hxy)
        ((cutReverse_adj_of_mem_of_mem hy hx).mp hyx)
    · exact hE ((cutReverse_adj_of_notMem_of_mem hy hx).mp hyx)
        ((cutReverse_adj_of_mem_of_notMem hx hy).mp hxy)
    · exact hE ((cutReverse_adj_of_mem_of_notMem hy hx).mp hyx)
        ((cutReverse_adj_of_notMem_of_mem hx hy).mp hxy)
    · exact hE ((cutReverse_adj_of_notMem_of_notMem hx hy).mp hxy)
        ((cutReverse_adj_of_notMem_of_notMem hy hx).mp hyx)
  exact ⟨fun h ↦ by simpa using fwd (cutReverse D I) h, fwd D⟩

/-- Cut reversal preserves and reflects being an orientation of a simple graph `G`. -/
@[simp] theorem isOrientationOf_cutReverse_iff {D : Digraph V} {G : SimpleGraph V} {I : Set V} :
    (cutReverse D I).IsOrientationOf G ↔ D.IsOrientationOf G := by
  simp [Digraph.isOrientationOf_iff]

private lemma mem_of_cutReverse_adj_of_isDownSet {D : Digraph V} {I : Set V}
    (hI : IsDownSet D I) {x y : V} (hxy : (cutReverse D I).Adj x y) (hx : x ∈ I) : y ∈ I := by
  by_contra hy
  exact hy (hI.mem_of_adj ((cutReverse_adj_of_mem_of_notMem hx hy).mp hxy) hx)

private lemma mem_of_cutReverse_transGen_of_isDownSet {D : Digraph V} {I : Set V}
    (hI : IsDownSet D I) {x y : V} (hxy : TransGen (cutReverse D I).Adj x y) (hx : x ∈ I) :
    y ∈ I := by
  induction hxy with
  | single hadj => exact mem_of_cutReverse_adj_of_isDownSet hI hadj hx
  | tail _ hadj ih => exact mem_of_cutReverse_adj_of_isDownSet hI hadj ih

private lemma transGen_of_walk {D : Digraph V} {k : ℕ} {v : Fin (k + 1) → V}
    (hstep : ∀ i : Fin k, D.Adj (v i.castSucc) (v i.succ)) {i j : Fin (k + 1)} (hij : i < j) :
    TransGen D.Adj (v i) (v j) := by
  have aux : ∀ d : ℕ, ∀ a b : Fin (k + 1),
      a.val + d + 1 = b.val → TransGen D.Adj (v a) (v b) := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have hlt : a.val < k := by omega
      have ha : (⟨a.val, hlt⟩ : Fin k).castSucc = a := Fin.ext rfl
      have hb : (⟨a.val, hlt⟩ : Fin k).succ = b := Fin.ext hab
      exact .single (by simpa only [ha, hb] using hstep ⟨a.val, hlt⟩)
    | succ d ih =>
      intro a b hab
      have hlt : a.val + d + 1 < k + 1 := by omega
      let c : Fin (k + 1) := ⟨a.val + d + 1, hlt⟩
      have hltc : c.val < k := by dsimp [c]; omega
      have hbc : D.Adj (v c) (v b) := by
        have hc1 : (⟨c.val, hltc⟩ : Fin k).castSucc = c := Fin.ext rfl
        have hb1 : (⟨c.val, hltc⟩ : Fin k).succ = b := Fin.ext (by dsimp [c]; omega)
        simpa only [hc1, hb1] using hstep ⟨c.val, hltc⟩
      exact (ih a c rfl).tail hbc
  exact aux (j.val - i.val - 1) i j (by omega)

private lemma isAcyclic_cutReverse_of_isDownSet {D : Digraph V} {I : Set V}
    (hacyc : D.IsAcyclic) (hI : IsDownSet D I) : (cutReverse D I).IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  intro v hv
  by_cases hvI : v ∈ I
  · have hall : ∀ {x y : V}, TransGen (cutReverse D I).Adj x y → x ∈ I →
        TransGen D.Adj x y := by
      intro x y hxy hx
      induction hxy with
      | single hadj =>
        have hy := mem_of_cutReverse_adj_of_isDownSet hI hadj hx
        exact .single ((cutReverse_adj_of_mem_of_mem hx hy).mp hadj)
      | @tail z w hxz hzw ih =>
        have hz := mem_of_cutReverse_transGen_of_isDownSet hI hxz hx
        have hw := mem_of_cutReverse_adj_of_isDownSet hI hzw hz
        exact ih.tail ((cutReverse_adj_of_mem_of_mem hz hw).mp hzw)
    exact hacyc.not_transGen_self v (hall hv hvI)
  · have hnot : ∀ {x y : V}, TransGen (cutReverse D I).Adj x y → y ∉ I →
        x ∉ I ∧ TransGen D.Adj x y := by
      intro x y hxy hy
      induction hxy with
      | single hadj =>
        have hx : x ∉ I := fun hx ↦ hy (mem_of_cutReverse_adj_of_isDownSet hI hadj hx)
        exact ⟨hx, .single ((cutReverse_adj_of_notMem_of_notMem hx hy).mp hadj)⟩
      | @tail z w hxz hzw ih =>
        have hz : z ∉ I := fun hz ↦ hy (mem_of_cutReverse_adj_of_isDownSet hI hzw hz)
        obtain ⟨hx, hxzD⟩ := ih hz
        exact ⟨hx, hxzD.tail ((cutReverse_adj_of_notMem_of_notMem hz hy).mp hzw)⟩
    exact hacyc.not_transGen_self v (hnot hv hvI).2

/-- Reversing all arcs across a down-set `I` preserves semi-transitivity of `D`. -/
theorem IsSemiTransitiveDigraph.cutReverse_of_isDownSet {D : Digraph V}
    (hD : IsSemiTransitiveDigraph D) {I : Set V} (hI : IsDownSet D I) :
    IsSemiTransitiveDigraph (cutReverse D I) := by
  have hacyc' : (cutReverse D I).IsAcyclic :=
    isAcyclic_cutReverse_of_isDownSet hD.isAcyclic hI
  refine IsSemiTransitiveDigraph.mk hacyc' (isPathTransitive_iff.mpr ?_)
  intro k hk v hinj hstep hshort i j hij
  by_cases hv0 : v 0 ∈ I
  · have hmem : ∀ r : Fin (k + 1), v r ∈ I := by
      intro r
      rcases Nat.eq_zero_or_pos r.val with hr | hrpos
      · have hr0 : r = 0 := Fin.ext hr
        exact hr0 ▸ hv0
      · have hr0 : (0 : Fin (k + 1)) < r := Fin.lt_def.mpr hrpos
        exact mem_of_cutReverse_transGen_of_isDownSet hI (transGen_of_walk hstep hr0) hv0
    have hstepD : ∀ r : Fin k, D.Adj (v r.castSucc) (v r.succ) := fun r ↦
      (cutReverse_adj_of_mem_of_mem (hmem r.castSucc) (hmem r.succ)).mp (hstep r)
    have hshortD : D.Adj (v 0) (v (Fin.last k)) :=
      (cutReverse_adj_of_mem_of_mem (hmem 0) (hmem (Fin.last k))).mp hshort
    exact (cutReverse_adj_of_mem_of_mem (hmem i) (hmem j)).mpr
      (hD.adj_of_path hk hinj hstepD hshortD hij)
  · by_cases hvk : v (Fin.last k) ∉ I
    · have hnot : ∀ d : ℕ, ∀ r : Fin (k + 1), r.val + d = k → v r ∉ I := by
        intro d
        induction d with
        | zero =>
          intro r hr
          have hrk : r = Fin.last k := Fin.ext (by simpa using hr)
          exact hrk ▸ hvk
        | succ d ih =>
          intro r hr
          have hlt : r.val < k := by omega
          have hnext := ih ⟨r.val + 1, by omega⟩ (by simp; omega)
          intro hrI
          apply hnext
          have hr_eq : (⟨r.val, hlt⟩ : Fin k).castSucc = r := Fin.ext rfl
          have hr1_eq : (⟨r.val, hlt⟩ : Fin k).succ = ⟨r.val + 1, by omega⟩ := Fin.ext rfl
          have hadj := hstep ⟨r.val, hlt⟩
          rw [hr_eq, hr1_eq] at hadj
          exact mem_of_cutReverse_adj_of_isDownSet hI hadj hrI
      have hmem : ∀ r : Fin (k + 1), v r ∉ I := fun r ↦ hnot (k - r.val) r (by omega)
      have hstepD : ∀ r : Fin k, D.Adj (v r.castSucc) (v r.succ) := fun r ↦
        (cutReverse_adj_of_notMem_of_notMem (hmem r.castSucc) (hmem r.succ)).mp (hstep r)
      have hshortD : D.Adj (v 0) (v (Fin.last k)) :=
        (cutReverse_adj_of_notMem_of_notMem (hmem 0) (hmem (Fin.last k))).mp hshort
      exact (cutReverse_adj_of_notMem_of_notMem (hmem i) (hmem j)).mpr
        (hD.adj_of_path hk hinj hstepD hshortD hij)
    · have hvkI : v (Fin.last k) ∈ I := not_not.mp hvk
      classical
      have hex : ∃ m : ℕ, ∃ hm : m < k + 1, v ⟨m, hm⟩ ∈ I := ⟨k, Nat.lt_succ_self k, hvkI⟩
      let m : ℕ := Nat.find hex
      have hm_spec : ∃ hm : m < k + 1, v ⟨m, hm⟩ ∈ I := Nat.find_spec hex
      have hm_lt : m < k + 1 := hm_spec.1
      have hm_mem : v ⟨m, hm_lt⟩ ∈ I := hm_spec.2
      have hm_pos : 1 ≤ m := by
        by_contra hm0
        have hmz : m = 0 := by omega
        apply hv0
        simpa [hmz] using hm_mem
      have hm_le : m ≤ k := Nat.lt_succ_iff.mp hm_lt
      have hbelow : ∀ r : Fin (k + 1), r.val < m → v r ∉ I := fun r hr hmem ↦ by
        have hmin := Nat.find_min hex hr
        exact hmin ⟨r.isLt, hmem⟩
      have habove : ∀ r : Fin (k + 1), m ≤ r.val → v r ∈ I := by
        intro r hr
        have hdiff : ∀ d : ℕ, ∀ s : Fin (k + 1), m + d = s.val → v s ∈ I := by
          intro d
          induction d with
          | zero =>
            intro s hs
            have hseq : s = ⟨m, hm_lt⟩ := Fin.ext (by simpa using hs.symm)
            exact hseq ▸ hm_mem
          | succ d ih =>
            intro s hs
            have hlt : s.val - 1 < k := by omega
            have hprev := ih ⟨s.val - 1, by omega⟩ (by simp; omega)
            have h1 : (⟨s.val - 1, hlt⟩ : Fin k).castSucc = ⟨s.val - 1, by omega⟩ := Fin.ext rfl
            have h2 : (⟨s.val - 1, hlt⟩ : Fin k).succ = s := Fin.ext (by simp; omega)
            have hadj := hstep ⟨s.val - 1, hlt⟩
            rw [h1, h2] at hadj
            exact mem_of_cutReverse_adj_of_isDownSet hI hadj hprev
        exact hdiff (r.val - m) r (by omega)
      let shift : Fin (k + 1) → Fin (k + 1) := fun r ↦
        if h : m + r.val < k + 1 then ⟨m + r.val, h⟩ else ⟨m + r.val - (k + 1), by omega⟩
      have hshift_inj : Injective shift := by
        intro a b hab
        dsimp only [shift] at hab
        split_ifs at hab with ha hb hb <;> simp only [Fin.ext_iff] at hab ⊢ <;> omega
      let w : Fin (k + 1) → V := fun r ↦ v (shift r)
      have hwinj : Injective w := hinj.comp hshift_inj
      have hwstep : ∀ r : Fin k, D.Adj (w r.castSucc) (w r.succ) := by
        intro r
        dsimp only [w, shift]
        by_cases h1 : m + r.val < k
        · have hr1 : m + r.castSucc.val < k + 1 := by simp; omega
          have hr2 : m + r.succ.val < k + 1 := by simp; omega
          simp only [hr1, hr2, ↓reduceDIte]
          have hmem1 := habove ⟨m + r.castSucc.val, hr1⟩ (by simp)
          have hmem2 := habove ⟨m + r.succ.val, hr2⟩ (by simp)
          have idx1 : (⟨m + r.val, h1⟩ : Fin k).castSucc = ⟨m + r.castSucc.val, hr1⟩ :=
            Fin.ext rfl
          have idx2 : (⟨m + r.val, h1⟩ : Fin k).succ = ⟨m + r.succ.val, hr2⟩ :=
            Fin.ext (by simp; omega)
          have hadj' := hstep ⟨m + r.val, h1⟩
          rw [idx1, idx2] at hadj'
          exact (cutReverse_adj_of_mem_of_mem hmem1 hmem2).mp hadj'
        · by_cases h2 : m + r.val = k
          · have hr1 : m + r.castSucc.val < k + 1 := by simp; omega
            have hr2 : ¬ (m + r.succ.val < k + 1) := by simp; omega
            simp only [hr1, hr2, ↓reduceDIte]
            have hlast_eq : (⟨m + r.castSucc.val, hr1⟩ : Fin (k + 1)) = Fin.last k :=
              Fin.ext (by simp [h2])
            have hzero_eq : (⟨m + r.succ.val - (k + 1), by omega⟩ : Fin (k + 1)) = 0 :=
              Fin.ext (by simp; omega)
            rw [hlast_eq, hzero_eq]
            exact (cutReverse_adj_of_notMem_of_mem hv0 hvkI).mp hshort
          · have hr1 : ¬ (m + r.castSucc.val < k + 1) := by simp; omega
            have hr2 : ¬ (m + r.succ.val < k + 1) := by simp; omega
            simp only [hr1, hr2, ↓reduceDIte]
            have hidx_lt : m + r.val - (k + 1) < k := by omega
            have hlt_m1 :
                (⟨m + r.castSucc.val - (k + 1), by omega⟩ : Fin (k + 1)).val < m := by
              simp; omega
            have hlt_m2 :
                (⟨m + r.succ.val - (k + 1), by omega⟩ : Fin (k + 1)).val < m := by
              simp; omega
            have idx1 : (⟨m + r.val - (k + 1), hidx_lt⟩ : Fin k).castSucc =
                ⟨m + r.castSucc.val - (k + 1), by omega⟩ := Fin.ext rfl
            have idx2 : (⟨m + r.val - (k + 1), hidx_lt⟩ : Fin k).succ =
                ⟨m + r.succ.val - (k + 1), by omega⟩ := Fin.ext (by simp; omega)
            have hadj' := hstep ⟨m + r.val - (k + 1), hidx_lt⟩
            rw [idx1, idx2] at hadj'
            exact (cutReverse_adj_of_notMem_of_notMem
              (hbelow _ hlt_m1) (hbelow _ hlt_m2)).mp hadj'
      have hwshort : D.Adj (w 0) (w (Fin.last k)) := by
        dsimp only [w, shift]
        have h0_lt : m + (0 : Fin (k + 1)).val < k + 1 := by simp; omega
        have hk_nlt : ¬ (m + (Fin.last k).val < k + 1) := by simp; omega
        simp only [h0_lt, hk_nlt, ↓reduceDIte]
        have hpos_m : (⟨m + (0 : Fin (k + 1)).val, h0_lt⟩ : Fin (k + 1)) = ⟨m, hm_lt⟩ :=
          Fin.ext (by simp)
        have hpos_m1 : (⟨m + (Fin.last k).val - (k + 1), by omega⟩ : Fin (k + 1)) =
            ⟨m - 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hpos_m, hpos_m1]
        have hlt_m1 : m - 1 < k := by omega
        have h1 : (⟨m - 1, hlt_m1⟩ : Fin k).castSucc = ⟨m - 1, by omega⟩ := Fin.ext rfl
        have h2 : (⟨m - 1, hlt_m1⟩ : Fin k).succ = ⟨m, hm_lt⟩ := Fin.ext (by simp; omega)
        have hadj' := hstep ⟨m - 1, hlt_m1⟩
        rw [h1, h2] at hadj'
        exact (cutReverse_adj_of_notMem_of_mem
          (hbelow ⟨m - 1, by omega⟩ (by simp; omega)) hm_mem).mp hadj'
      have hfull : ∀ {a b : Fin (k + 1)}, a < b → D.Adj (w a) (w b) :=
        fun hab ↦ hD.adj_of_path hk hwinj hwstep hwshort hab
      have hinv : ∀ r : Fin (k + 1),
          ∃ s : Fin (k + 1), shift s = r ∧
            s.val = if r.val < m then k + 1 - m + r.val else r.val - m := by
        intro r
        by_cases hrm : r.val < m
        · refine ⟨⟨k + 1 - m + r.val, by omega⟩, ?_, by simp [hrm]⟩
          dsimp only [shift]
          split_ifs with hlt <;> simp only [Fin.ext_iff] at hlt ⊢ <;> omega
        · refine ⟨⟨r.val - m, by omega⟩, ?_, by simp [hrm]⟩
          dsimp only [shift]
          split_ifs with hlt <;> simp only [Fin.ext_iff] at hlt ⊢ <;> omega
      obtain ⟨si, hsi_eq, hsi_val⟩ := hinv i
      obtain ⟨sj, hsj_eq, hsj_val⟩ := hinv j
      have hij_val : i.val < j.val := hij
      by_cases hj_lt : j.val < m
      · have hi_lt : i.val < m := hij_val.trans hj_lt
        have hsisj : si < sj := Fin.lt_def.mpr
          (by simp only [hi_lt, hj_lt, ↓reduceIte] at hsi_val hsj_val; omega)
        have hadjD : D.Adj (v i) (v j) := by simpa [w, hsi_eq, hsj_eq] using hfull hsisj
        exact (cutReverse_adj_of_notMem_of_notMem (hbelow i hi_lt) (hbelow j hj_lt)).mpr hadjD
      · by_cases hi_ge : m ≤ i.val
        · have hj_ge : m ≤ j.val := hi_ge.trans hij_val.le
          have hi_nlt : ¬ i.val < m := not_lt.mpr hi_ge
          have hj_nlt : ¬ j.val < m := not_lt.mpr hj_ge
          have hsisj : si < sj := Fin.lt_def.mpr
            (by simp only [hi_nlt, hj_nlt, ↓reduceIte] at hsi_val hsj_val; omega)
          have hadjD : D.Adj (v i) (v j) := by simpa [w, hsi_eq, hsj_eq] using hfull hsisj
          exact (cutReverse_adj_of_mem_of_mem (habove i hi_ge) (habove j hj_ge)).mpr hadjD
        · have hi_lt : i.val < m := not_le.mp hi_ge
          have hj_ge : m ≤ j.val := not_lt.mp hj_lt
          have hsjsi : sj < si := Fin.lt_def.mpr
            (by simp only [hi_lt, hj_lt, ↓reduceIte] at hsi_val hsj_val; omega)
          have hadjD : D.Adj (v j) (v i) := by simpa [w, hsi_eq, hsj_eq] using hfull hsjsi
          exact (cutReverse_adj_of_notMem_of_mem (hbelow i hi_lt) (habove j hj_ge)).mpr hadjD

/-- Reversing all arcs across an up-set `I` preserves semi-transitivity of `D`. -/
theorem IsSemiTransitiveDigraph.cutReverse_of_isUpSet {D : Digraph V}
    (hD : IsSemiTransitiveDigraph D) {I : Set V} (hI : IsUpSet D I) :
    IsSemiTransitiveDigraph (cutReverse D I) := by
  rw [← cutReverse_compl]
  exact hD.cutReverse_of_isDownSet hI.compl_isDownSet

/-- The strict reachability down-set `{u | TransGen D.Adj u v}` of a vertex `v` in `D`. -/
def reachDownSet (D : Digraph V) (v : V) : Set V :=
  {u : V | TransGen D.Adj u v}

/-- Definitional unfolding of `reachDownSet`. -/
lemma reachDownSet_def (D : Digraph V) (v : V) :
    reachDownSet D v = {u : V | TransGen D.Adj u v} := by rfl

/-- Membership characterization for `reachDownSet`. -/
@[simp, grind =] theorem mem_reachDownSet_iff {D : Digraph V} {u v : V} :
    u ∈ reachDownSet D v ↔ TransGen D.Adj u v := .rfl

/-- `reachDownSet D v` is always a down-set of `D`. -/
theorem isDownSet_reachDownSet (D : Digraph V) (v : V) : IsDownSet D (reachDownSet D v) :=
  fun _ _ huw hw ↦ TransGen.head huw hw

/-- In an acyclic digraph, `v` does not belong to `reachDownSet D v`. -/
theorem notMem_reachDownSet_of_isAcyclic {D : Digraph V} (h : D.IsAcyclic) (v : V) :
    v ∉ reachDownSet D v :=
  h.not_transGen_self v

/-- Cut reversal along `reachDownSet D v` makes `v` a source in any semi-transitive digraph
`D`. -/
theorem IsSemiTransitiveDigraph.isSource_cutReverse_reachDownSet {D : Digraph V}
    (hD : IsSemiTransitiveDigraph D) (v : V) :
    (cutReverse D (reachDownSet D v)).IsSource v := by
  rw [Digraph.isSource_iff]
  intro u huv
  have hv : v ∉ reachDownSet D v := notMem_reachDownSet_of_isAcyclic hD.isAcyclic v
  by_cases hu : u ∈ reachDownSet D v
  · exact hD.isAcyclic.not_transGen_self v
      (TransGen.head ((cutReverse_adj_of_mem_of_notMem hu hv).mp huv) hu)
  · exact hu (TransGen.single ((cutReverse_adj_of_notMem_of_notMem hu hv).mp huv))

end CutReversal

section KitaevSun

variable {V : Type*}

/-- **Kitaev–Sun source theorem**: every semi-transitive simple graph `G` on an arbitrary vertex
type `V` admits a semi-transitive orientation in which a prescribed vertex `v : V` is a source. -/
theorem IsSemiTransitive.exists_isSource {G : SimpleGraph V} (hG : IsSemiTransitive G) (v : V) :
    ∃ D : Digraph V, D.IsOrientationOf G ∧ IsSemiTransitiveDigraph D ∧ D.IsSource v := by
  obtain ⟨D, hDG, hDst⟩ := isSemiTransitive_iff.mp hG
  refine ⟨cutReverse D (reachDownSet D v), isOrientationOf_cutReverse_iff.mpr hDG,
    hDst.cutReverse_of_isDownSet (isDownSet_reachDownSet D v),
    hDst.isSource_cutReverse_reachDownSet v⟩

/-- **Kitaev–Sun sink theorem**: every semi-transitive simple graph `G` on an arbitrary vertex
type `V` admits a semi-transitive orientation in which a prescribed vertex `v : V` is a sink. -/
theorem IsSemiTransitive.exists_isSink {G : SimpleGraph V} (hG : IsSemiTransitive G) (v : V) :
    ∃ D : Digraph V, D.IsOrientationOf G ∧ IsSemiTransitiveDigraph D ∧ D.IsSink v := by
  obtain ⟨D, hDG, hDst, hsrc⟩ := hG.exists_isSource v
  exact ⟨D.reverse, Digraph.isOrientationOf_reverse_iff.mpr hDG, hDst.reverse,
    Digraph.isSink_reverse_iff.mpr hsrc⟩

end KitaevSun

end Papers.arxiv_2408_05066
