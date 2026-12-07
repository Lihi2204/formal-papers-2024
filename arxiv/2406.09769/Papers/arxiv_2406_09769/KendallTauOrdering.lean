module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Linjian Ma, Matthew Fishman, Miles Stoudenmire, Edgar Solomonik,
   "Approximate Contraction of Arbitrary Tensor Networks with a Flexible and Efficient Density
   Matrix Algorithm", arXiv:2406.09769 (v3), https://arxiv.org/abs/2406.09769, DOI
   10.22331/q-2024-12-27-1580, Quantum 8, 1580 (2024). Original paper copyright (c) 2024 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/


public import Papers.arxiv_2406_09769.KendallTauDistance
/-!
# Constraint Trees and Optimal Edge-Set Ordering

Formalization under standard Lean axioms of constraint-tree construction and optimal Kendall-Tau
edge-set ordering from `arXiv:2406.09769v3`:

1. **`binary_tree_appendix.tex:1-40` (`subsec:adjacency`, `fig:adjacency_tree_example`)**:
   `OrderLabel`, `ConstraintTree`, `ConstraintTree.Valid`, `ConstraintTree.AdmissibleOrdering`,
   `hatEdgeSets`, `buildConstraintTreeStep`, and `adjacency_tree_example_witness`.
2. **`binary_tree.tex:37-64` (`alg:min_kdt`) & `appendix_ordering.tex:31-70`
   (`thm:ordering_under_constraint`)**: Case-1 counterexample `literal_alg_min_kdt_suboptimal`,
   repaired `algMinKdt`, `algMinKdt_admissible`, and `ordering_under_constraint_optimal` for
   arbitrary depth and arity `k ≥ 2`.

## Formalization notes

* `binary_tree.tex:53` (`alg:min_kdt`, Case-1 local repair): Line 53 literally forms
  `S = {σ₁, reverse(σ₁)}` instead of block reversal (`blocks.reverse.flatten`). On
  `node ordered [node unordered [leaf 0, leaf 1], leaf 2]` with `τ = [2, 0, 1]`,
  `literal_alg_min_kdt_suboptimal` proves `literalAlgMinKdt` returns `[2, 1, 0]` (`ktDist = 1`)
  rather than `[2, 0, 1]` (`ktDist = 0`). The repaired `algMinKdt` is optimal.
-/

public section

namespace Papers.arxiv_2406_09769

/-! ### 3. Constraint Trees and Construction (`subsec:adjacency`, `binary_tree_appendix.tex`) -/

section ConstraintTrees

/-- Ordering label on internal nodes of a constraint tree (`binary_tree.tex:15`). -/
inductive OrderLabel : Type
  | ordered : OrderLabel | unordered : OrderLabel
  deriving DecidableEq, Repr

/-- Constraint tree `T^(E_s)` over leaf edge sets of type `α` (`binary_tree.tex:13-16`). -/
inductive ConstraintTree (α : Type*) : Type _
  | leaf : α → ConstraintTree α
  | node : OrderLabel → List (ConstraintTree α) → ConstraintTree α
  deriving Repr

/-- List of leaves appearing in left-to-right traversal of `T`. -/
def ConstraintTree.leaves {α : Type*} : ConstraintTree α → List α
  | .leaf x => [x] | .node _ cs => (cs.map ConstraintTree.leaves).flatten

@[simp] theorem ConstraintTree.leaves_leaf {α : Type*} (x : α) :
    (ConstraintTree.leaf x).leaves = [x] := by rw [ConstraintTree.leaves]

@[simp] theorem ConstraintTree.leaves_node {α : Type*} (lbl : OrderLabel)
    (cs : List (ConstraintTree α)) : (ConstraintTree.node lbl cs).leaves =
    (cs.map ConstraintTree.leaves).flatten := by rw [ConstraintTree.leaves]

/-- Minimum-arity predicate: every non-leaf vertex has at least 2 children
(`binary_tree.tex:13`). -/
def ConstraintTree.HasMinArity {α : Type*} : ConstraintTree α → Prop
  | .leaf _ => True | .node _ cs => 2 ≤ cs.length ∧ ∀ c ∈ cs, c.HasMinArity

@[simp] theorem ConstraintTree.hasMinArity_leaf {α : Type*} (x : α) :
    (ConstraintTree.leaf x).HasMinArity ↔ True := by rw [ConstraintTree.HasMinArity]

@[simp] theorem ConstraintTree.hasMinArity_node {α : Type*} (lbl : OrderLabel)
    (cs : List (ConstraintTree α)) : (ConstraintTree.node lbl cs).HasMinArity ↔
    2 ≤ cs.length ∧ ∀ c ∈ cs, c.HasMinArity := by rw [ConstraintTree.HasMinArity]

/-- Validity of a constraint tree: internal arity `≥ 2` and pairwise distinct leaves. -/
def ConstraintTree.Valid {α : Type*} (T : ConstraintTree α) : Prop :=
  T.HasMinArity ∧ T.leaves.Nodup

theorem ConstraintTree.valid_iff {α : Type*} (T : ConstraintTree α) :
    T.Valid ↔ T.HasMinArity ∧ T.leaves.Nodup := by rw [ConstraintTree.Valid]

theorem ConstraintTree.Valid.hasMinArity {α : Type*} {T : ConstraintTree α} (hT : T.Valid) :
    T.HasMinArity := hT.1

theorem ConstraintTree.Valid.leaves_nodup {α : Type*} {T : ConstraintTree α} (hT : T.Valid) :
    T.leaves.Nodup := hT.2

theorem ConstraintTree.Valid.child {α : Type*} {lbl : OrderLabel} {cs : List (ConstraintTree α)}
    (hT : (ConstraintTree.node lbl cs).Valid) {c : ConstraintTree α} (hc : c ∈ cs) : c.Valid :=
  ⟨((ConstraintTree.hasMinArity_node lbl cs).mp hT.hasMinArity).2 c hc,
   (List.nodup_flatten.mp (ConstraintTree.leaves_node lbl cs ▸ hT.leaves_nodup)).1 _
     (List.mem_map_of_mem hc)⟩

theorem ConstraintTree.HasMinArity.leaves_ne_nil {α : Type*} :
    ∀ {T : ConstraintTree α}, T.HasMinArity → T.leaves ≠ []
  | .leaf _, _ => by simp
  | .node lbl cs, hmin => by
    obtain ⟨hlen, hcs⟩ := (ConstraintTree.hasMinArity_node lbl cs).mp hmin
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil cs (by rintro rfl; simp at hlen)
    rw [ConstraintTree.leaves_node, ne_eq, List.flatten_eq_nil_iff]; push Not
    exact ⟨c.leaves, List.mem_map_of_mem hc, HasMinArity.leaves_ne_nil (hcs c hc)⟩

/-- Subtree relation `u` inside `T`. -/
inductive ConstraintTree.IsSubtree {α : Type*} : ConstraintTree α → ConstraintTree α → Prop
  | refl (T : ConstraintTree α) : IsSubtree T T
  | child {lbl : OrderLabel} {cs : List (ConstraintTree α)} {u c : ConstraintTree α}
      (hc : c ∈ cs) (hsub : IsSubtree u c) : IsSubtree u (.node lbl cs)

theorem ConstraintTree.IsSubtree.leaves_subset {α : Type*} {u T : ConstraintTree α}
    (h : u.IsSubtree T) : ∀ {x : α}, x ∈ u.leaves → x ∈ T.leaves := by
  induction h with
  | refl _ => exact fun hx ↦ hx
  | child hc _ ih => exact fun hx ↦ ConstraintTree.leaves_node _ _ ▸
      List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hc, ih hx⟩

/-- Set `𝒫(T)` of linear orderings admissible under `T` (`binary_tree_appendix.tex`,
`appendix_ordering.tex:5-12`). -/
def ConstraintTree.AdmissibleOrdering {α : Type*} (T : ConstraintTree α) :
    Set ({x : α // x ∈ T.leaves} ≃ Fin T.leaves.length) :=
  {σ | (∀ u : ConstraintTree α, u.IsSubtree T → ∃ a b : ℕ, ∀ x : {z : α // z ∈ T.leaves},
      x.1 ∈ u.leaves ↔ a ≤ (σ x).val ∧ (σ x).val < b) ∧
    (∀ cs : List (ConstraintTree α), (ConstraintTree.node .ordered cs).IsSubtree T →
      (∀ ⦃i j : Fin cs.length⦄, i < j → ∀ x y : {z : α // z ∈ T.leaves},
        x.1 ∈ cs[i.val].leaves → y.1 ∈ cs[j.val].leaves → σ x < σ y) ∨
      (∀ ⦃i j : Fin cs.length⦄, i < j → ∀ x y : {z : α // z ∈ T.leaves},
        x.1 ∈ cs[i.val].leaves → y.1 ∈ cs[j.val].leaves → σ y < σ x))}

theorem ConstraintTree.mem_admissibleOrdering_iff {α : Type*} {T : ConstraintTree α}
    {σ : {x : α // x ∈ T.leaves} ≃ Fin T.leaves.length} :
    σ ∈ T.AdmissibleOrdering ↔
      (∀ u : ConstraintTree α, u.IsSubtree T → ∃ a b : ℕ, ∀ x : {z : α // z ∈ T.leaves},
        x.1 ∈ u.leaves ↔ a ≤ (σ x).val ∧ (σ x).val < b) ∧
      (∀ cs : List (ConstraintTree α), (ConstraintTree.node .ordered cs).IsSubtree T →
        (∀ ⦃i j : Fin cs.length⦄, i < j → ∀ x y : {z : α // z ∈ T.leaves},
          x.1 ∈ cs[i.val].leaves → y.1 ∈ cs[j.val].leaves → σ x < σ y) ∨
        (∀ ⦃i j : Fin cs.length⦄, i < j → ∀ x y : {z : α // z ∈ T.leaves},
          x.1 ∈ cs[i.val].leaves → y.1 ∈ cs[j.val].leaves → σ y < σ x)) := by
  simp only [AdmissibleOrdering, Set.mem_ofPred_eq]

/-- Inductive characterization of admissible list orderings for `T` (`binary_tree.tex:50-56`). -/
inductive ConstraintTree.AdmissibleList {α : Type*} : ConstraintTree α → List α → Prop
  | leaf (x : α) : AdmissibleList (.leaf x) [x]
  | ordered_fwd {cs : List (ConstraintTree α)} {bs : List (List α)}
      (h : List.Forall₂ AdmissibleList cs bs) : AdmissibleList (.node .ordered cs) bs.flatten
  | ordered_rev {cs : List (ConstraintTree α)} {bs : List (List α)}
      (h : List.Forall₂ AdmissibleList cs bs) :
      AdmissibleList (.node .ordered cs) bs.reverse.flatten
  | unordered {cs : List (ConstraintTree α)} {bs ps : List (List α)}
      (h : List.Forall₂ AdmissibleList cs bs) (hp : ps.Perm bs) :
      AdmissibleList (.node .unordered cs) ps.flatten

private lemma forall₂_adm_perm {α : Type*} {cs : List (ConstraintTree α)}
    (ih : ∀ c ∈ cs, ∀ {b : List α}, c.AdmissibleList b → b.Perm c.leaves) :
    ∀ {bs : List (List α)}, List.Forall₂ ConstraintTree.AdmissibleList cs bs →
      bs.flatten.Perm (cs.map ConstraintTree.leaves).flatten
  | _, .nil => .refl _
  | _, .cons ha ht =>
    (ih _ (.head _) ha).append (forall₂_adm_perm (fun _ hc ↦ ih _ (.tail _ hc)) ht)

private lemma child_sizeOf_lt {α : Type*} {lbl : OrderLabel} {c : ConstraintTree α}
    {cs : List (ConstraintTree α)} (hc : c ∈ cs) :
    sizeOf c < sizeOf (ConstraintTree.node lbl cs) := by
  have := List.sizeOf_lt_of_mem hc; simp only [ConstraintTree.node.sizeOf_spec]; omega

private lemma forall₂_getElem {α β : Type*} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : List.Forall₂ R as bs) {k : ℕ} (hk : k < as.length) :
    R as[k] (bs[k]'(h.length_eq ▸ hk)) := by
  simpa [List.get_eq_getElem] using (List.forall₂_iff_get.mp h).2 k hk (h.length_eq ▸ hk)

theorem ConstraintTree.AdmissibleList.perm {α : Type*} :
    ∀ {T : ConstraintTree α} {l : List α}, T.AdmissibleList l → l.Perm T.leaves
  | .leaf _, _, .leaf _ => by rw [ConstraintTree.leaves_leaf]
  | .node .ordered _, _, .ordered_fwd h => ConstraintTree.leaves_node _ _ ▸ forall₂_adm_perm
    (fun _ hc _ ha ↦ have := child_sizeOf_lt (lbl := .ordered) hc; ha.perm) h
  | .node .ordered _, _, .ordered_rev h => ConstraintTree.leaves_node _ _ ▸
    (List.reverse_perm _).flatten.trans (forall₂_adm_perm
      (fun _ hc _ ha ↦ have := child_sizeOf_lt (lbl := .ordered) hc; ha.perm) h)
  | .node .unordered _, _, .unordered h hp => ConstraintTree.leaves_node _ _ ▸ hp.flatten.trans
    (forall₂_adm_perm (fun _ hc _ ha ↦ have := child_sizeOf_lt (lbl := .unordered) hc; ha.perm) h)
termination_by T _ _ => sizeOf T

private lemma nodup_split_idxOf {α : Type*} [DecidableEq α] {pre mid post : List α}
    (hnd : (pre ++ (mid ++ post)).Nodup) :
    (∀ x ∈ pre, (pre ++ (mid ++ post)).idxOf x < pre.length) ∧
    (∀ x ∈ mid, (pre ++ (mid ++ post)).idxOf x = pre.length + mid.idxOf x) ∧
    (∀ x ∈ post, pre.length + mid.length ≤ (pre ++ (mid ++ post)).idxOf x) := by
  obtain ⟨_, hmp, hd1⟩ := List.nodup_append.mp hnd; obtain ⟨_, _, hd2⟩ := List.nodup_append.mp hmp
  exact ⟨fun x hx ↦ List.idxOf_append_of_mem hx ▸ List.idxOf_lt_length_of_mem hx,
    fun x hx ↦ by rw [List.idxOf_append_of_notMem (fun h ↦ hd1 x h x (List.mem_append_left _ hx)
      rfl), List.idxOf_append_of_mem hx],
    fun x hx ↦ by rw [List.idxOf_append_of_notMem (fun h ↦ hd1 x h x (List.mem_append_right _ hx)
      rfl), List.idxOf_append_of_notMem (fun h ↦ hd2 x h x hx rfl)]; omega⟩

private lemma flatten_idxOf_block {α : Type*} [DecidableEq α] (bs : List (List α))
    (hnd : bs.flatten.Nodup) {k : ℕ} (hk : k < bs.length) :
    (∀ x ∈ bs.flatten, x ∈ bs[k] ↔ (bs.take k).flatten.length ≤ bs.flatten.idxOf x ∧
      bs.flatten.idxOf x < (bs.take k).flatten.length + bs[k].length) ∧
    (∀ x ∈ bs[k], bs.flatten.idxOf x = (bs.take k).flatten.length + bs[k].idxOf x) := by
  have hsp : bs.flatten = (bs.take k).flatten ++ (bs[k] ++ (bs.drop (k + 1)).flatten) := by
    conv_lhs => rw [← List.take_append_drop k bs, List.drop_eq_getElem_cons hk]
    simp only [List.flatten_append, List.flatten_cons]
  obtain ⟨h1, h2, h3⟩ := nodup_split_idxOf (hsp ▸ hnd)
  refine ⟨fun x hx ↦ ⟨fun hxm ↦ ?_, fun ⟨hle, hlt⟩ ↦ ?_⟩, fun x hx ↦ hsp ▸ h2 x hx⟩
  · have := List.idxOf_lt_length_of_mem hxm; rw [hsp, h2 x hxm]; omega
  · rcases List.mem_append.mp (hsp ▸ hx) with hp | hm
    · have := h1 x hp; rw [hsp] at hle; omega
    · exact (List.mem_append.mp hm).elim (·) fun ho ↦ by have := h3 x ho; rw [hsp] at hlt; omega

private lemma flatten_idxOf_lt_of_lt {α : Type*} [DecidableEq α] (bs : List (List α))
    (hnd : bs.flatten.Nodup) {i j : ℕ} (hij : i < j) (hj : j < bs.length)
    {x y : α} (hx : x ∈ bs[i]) (hy : y ∈ bs[j]) : bs.flatten.idxOf x < bs.flatten.idxOf y := by
  have := (flatten_idxOf_block bs hnd (hij.trans hj)).2 x hx
  have := (flatten_idxOf_block bs hnd hj).2 y hy; have := List.idxOf_lt_length_of_mem hx
  have hsp := congrArg (fun l : List (List α) ↦ l.flatten.length)
    (List.take_append_drop (i + 1) (bs.take j))
  rw [List.take_take, Nat.min_eq_left hij, List.take_add_one,
    List.getElem?_eq_getElem (hij.trans hj)] at hsp
  simp only [Option.toList_some, List.flatten_append, List.flatten_singleton,
    List.length_append] at hsp; omega

private lemma lift_block_subtrees {α : Type*} [DecidableEq α]
    {lbl : OrderLabel} {cs : List (ConstraintTree α)} {bs ps : List (List α)}
    (hT : (ConstraintTree.node lbl cs).Valid)
    (hp : ps.flatten.Perm (ConstraintTree.node lbl cs).leaves)
    (hfa : List.Forall₂ ConstraintTree.AdmissibleList cs bs) (hperm : ps.Perm bs)
    (ih : ∀ {c : ConstraintTree α} (hc : c ∈ cs) {b : List α}, c.AdmissibleList b →
      ∀ hpc : b.Perm c.leaves,
        listToOrder b hpc (hT.child hc).leaves_nodup ∈ c.AdmissibleOrdering) :
    let σ := listToOrder ps.flatten hp hT.leaves_nodup
    (∀ u : ConstraintTree α, u.IsSubtree (.node lbl cs) → ∃ a b : ℕ,
      ∀ x : {z : α // z ∈ (ConstraintTree.node lbl cs).leaves},
        x.1 ∈ u.leaves ↔ a ≤ (σ x).val ∧ (σ x).val < b) ∧
    (∀ {c cs'}, c ∈ cs → (ConstraintTree.node .ordered cs').IsSubtree c →
      (∀ ⦃i j : Fin cs'.length⦄, i < j →
        ∀ x y : {z : α // z ∈ (ConstraintTree.node lbl cs).leaves},
          x.1 ∈ cs'[i.val].leaves → y.1 ∈ cs'[j.val].leaves → σ x < σ y) ∨
      (∀ ⦃i j : Fin cs'.length⦄, i < j →
        ∀ x y : {z : α // z ∈ (ConstraintTree.node lbl cs).leaves},
          x.1 ∈ cs'[i.val].leaves → y.1 ∈ cs'[j.val].leaves → σ y < σ x)) := by
  have hnd : ps.flatten.Nodup := hp.symm.nodup_iff.mp hT.leaves_nodup
  have hchild : ∀ {c : ConstraintTree α} (hc : c ∈ cs),
      ∃ m, ∃ (hm : m < ps.length) (hpc : ps[m].Perm c.leaves),
        listToOrder ps[m] hpc (hT.child hc).leaves_nodup ∈ c.AdmissibleOrdering := fun hc ↦ by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc; have hadm := forall₂_getElem hfa hk
    obtain ⟨m, hm, hpm⟩ := List.mem_iff_getElem.mp (hperm.mem_iff.mpr (List.getElem_mem _))
    exact ⟨m, hm, hpm ▸ hadm.perm, by simpa only [hpm] using ih hc hadm hadm.perm⟩
  refine ⟨fun u hu ↦ ?_, fun {c cs'} hc hsub ↦ ?_⟩
  · cases hu with
    | refl _ => exact ⟨0, ps.flatten.length, fun x ↦ ⟨fun _ ↦ by
        simp only [listToOrder_val]
        exact ⟨Nat.zero_le _, List.idxOf_lt_length_of_mem (hp.mem_iff.mpr x.2)⟩, fun _ ↦ x.2⟩⟩
    | @child _ _ _ c hc hsub =>
      obtain ⟨m, hm, hpc, hord⟩ := hchild hc; obtain ⟨hb1, hb2⟩ := flatten_idxOf_block ps hnd hm
      obtain ⟨a₀, b₀, hab⟩ := (ConstraintTree.mem_admissibleOrdering_iff.mp hord).1 u hsub
      refine ⟨(ps.take m).flatten.length + min a₀ ps[m].length,
        (ps.take m).flatten.length + min b₀ ps[m].length, fun x ↦ ⟨fun hxu ↦ ?_, fun h ↦ ?_⟩⟩
      · have hxb := hpc.mem_iff.mpr (hsub.leaves_subset hxu)
        have := List.idxOf_lt_length_of_mem hxb
        have h1 := (hab ⟨x.1, hsub.leaves_subset hxu⟩).mp hxu
        simp only [listToOrder_val] at h1 ⊢; rw [hb2 x.1 hxb]; omega
      · simp only [listToOrder_val] at h
        have hxb := (hb1 x.1 (hp.mem_iff.mpr x.2)).mpr (by simp at h ⊢; omega)
        have := List.idxOf_lt_length_of_mem hxb
        rw [hb2 x.1 hxb] at h
        exact (hab ⟨x.1,
          hpc.mem_iff.mp hxb⟩).mpr (by simp only [listToOrder_val]; simp at h ⊢; omega)
  · obtain ⟨m, hm, hpc, hord⟩ := hchild hc; obtain ⟨_, hb2⟩ := flatten_idxOf_block ps hnd hm
    have hsm : ∀ (k : ℕ) (hk : k < cs'.length) {z : α}, z ∈ cs'[k].leaves → z ∈ c.leaves :=
      fun _ hk {z} hz ↦ hsub.leaves_subset (ConstraintTree.leaves_node _ _ ▸
        List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (List.getElem_mem hk), hz⟩)
    let σc := listToOrder ps[m] hpc (hT.child hc).leaves_nodup
    have hkey : ∀ {x y : {z : α // z ∈ (ConstraintTree.node lbl cs).leaves}}
        (hx : x.1 ∈ c.leaves) (hy : y.1 ∈ c.leaves), σc ⟨x.1, hx⟩ < σc ⟨y.1, hy⟩ →
        listToOrder ps.flatten hp hT.leaves_nodup x <
          listToOrder ps.flatten hp hT.leaves_nodup y := fun hx hy hlt ↦ by
      simp only [σc, listToOrder_lt_iff] at hlt ⊢
      rw [hb2 _ (hpc.mem_iff.mpr hx), hb2 _ (hpc.mem_iff.mpr hy)]; omega
    rcases (ConstraintTree.mem_admissibleOrdering_iff.mp hord).2 cs' hsub with h | h
    · exact .inl fun i j hij x y hx hy ↦
        hkey (hsm _ i.isLt hx) (hsm _ j.isLt hy) (h hij _ _ hx hy)
    · exact .inr fun i j hij x y hx hy ↦
        hkey (hsm _ j.isLt hy) (hsm _ i.isLt hx) (h hij _ _ hx hy)

private lemma admissibleList_to_admissibleOrdering {α : Type*} [DecidableEq α] :
    ∀ {T : ConstraintTree α} {l : List α} (hT : T.Valid), T.AdmissibleList l →
      ∀ (hp : l.Perm T.leaves), listToOrder l hp hT.leaves_nodup ∈ T.AdmissibleOrdering
  | .leaf _, _, _, .leaf _, _ => by
    rw [ConstraintTree.mem_admissibleOrdering_iff]
    exact ⟨fun u hu ↦ by cases hu with | refl _ => exact ⟨0, 1, fun x ↦ ⟨fun _ ↦ by
      simp only [listToOrder_val]
      exact ⟨Nat.zero_le _, List.idxOf_lt_length_of_mem (by simpa using x.2)⟩, fun _ ↦ x.2⟩⟩,
      fun _ hcs ↦ by cases hcs⟩
  | .node lbl cs, _, hT, hadm, hp => by
    have hnd : ∀ {ps : List (List α)}, ps.flatten.Perm (ConstraintTree.node lbl cs).leaves →
        ps.flatten.Nodup := fun h ↦ h.symm.nodup_iff.mp hT.leaves_nodup
    have ih : ∀ {c : ConstraintTree α} (hc : c ∈ cs) {b : List α}, c.AdmissibleList b →
        ∀ hpc : b.Perm c.leaves,
          listToOrder b hpc (hT.child hc).leaves_nodup ∈ c.AdmissibleOrdering :=
      fun {c} hc {b} hb hpc ↦ admissibleList_to_admissibleOrdering (hT.child hc) hb hpc
    rw [ConstraintTree.mem_admissibleOrdering_iff]
    cases hadm with
    | @ordered_fwd _ bs hfa =>
      obtain ⟨hint, hsub⟩ := lift_block_subtrees hT hp hfa (.refl bs) ih
      refine ⟨hint, fun cs' hcs' ↦ ?_⟩; cases hcs' with
      | child hc hs => exact hsub hc hs
      | refl _ =>
        exact .inl fun i j hij x y hx hy ↦ (listToOrder_lt_iff _ _ _ _ _).mpr
          (flatten_idxOf_lt_of_lt bs (hnd hp) hij (hfa.length_eq ▸ j.isLt)
            ((forall₂_getElem hfa i.isLt).perm.mem_iff.mpr hx)
            ((forall₂_getElem hfa j.isLt).perm.mem_iff.mpr hy))
    | @ordered_rev _ bs hfa =>
      obtain ⟨hint, hsub⟩ := lift_block_subtrees hT hp hfa (List.reverse_perm bs) ih
      refine ⟨hint, fun cs' hcs' ↦ ?_⟩; cases hcs' with
      | child hc hs => exact hsub hc hs
      | refl _ =>
        refine .inr fun i j hij x y hx hy ↦ (listToOrder_lt_iff _ _ _ _ _).mpr ?_
        have hlen := hfa.length_eq
        have hrev : ∀ {k} (hk : k < cs.length),
            bs.reverse[bs.length - 1 - k]'(by rw [List.length_reverse]; omega) =
              bs[k]'(hlen ▸ hk) := fun hk ↦ by rw [List.getElem_reverse]; congr 1; omega
        exact flatten_idxOf_lt_of_lt bs.reverse (hnd hp) (by omega)
          (by rw [List.length_reverse]; omega)
          (hrev j.isLt ▸ (forall₂_getElem hfa j.isLt).perm.mem_iff.mpr hy)
          (hrev i.isLt ▸ (forall₂_getElem hfa i.isLt).perm.mem_iff.mpr hx)
    | @unordered _ bs ps hfa hperm =>
      obtain ⟨hint, hsub⟩ := lift_block_subtrees hT hp hfa hperm ih
      exact ⟨hint, fun _ hcs' ↦ by cases hcs' with | child hc hs => exact hsub hc hs⟩

private lemma filter_interval_eq_drop_take {α : Type*} [DecidableEq α] (l : List α)
    (hl : l.Nodup) (p : α → Bool) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ l.length)
    (hp : ∀ x ∈ l, p x = true ↔ a ≤ l.idxOf x ∧ l.idxOf x < b) :
    l.filter p = (l.drop a).take (b - a) ∧
      ∀ x ∈ (l.drop a).take (b - a), l.idxOf x = a + ((l.drop a).take (b - a)).idxOf x := by
  have hsp : l = l.take a ++ ((l.drop a).take (b - a) ++ l.drop b) := by
    have hdd : (l.drop a).drop (b - a) = l.drop b := by rw [List.drop_drop]; congr 1; omega
    conv_lhs => rw [← List.take_append_drop a l, ← List.take_append_drop (b - a) (l.drop a), hdd]
  set l₁ := l.take a; set l₂ := (l.drop a).take (b - a); set l₃ := l.drop b
  have hl₁ : l₁.length = a := by simp [l₁]; omega
  have hl₂ : l₂.length = b - a := by simp [l₂]; omega
  obtain ⟨h1, h2, h3⟩ := nodup_split_idxOf (hsp ▸ hl)
  have hidx2 : ∀ x ∈ l₂, l.idxOf x = a + l₂.idxOf x := fun x hx ↦ by rw [hsp, h2 x hx, hl₁]
  have hf1 : l₁.filter p = [] := List.filter_eq_nil_iff.mpr fun x hx hpx ↦ by
    have := (hp x (hsp ▸ List.mem_append_left _ hx)).mp hpx; have := h1 x hx; rw [← hsp] at *; omega
  have hf2 : l₂.filter p = l₂ := List.filter_eq_self.mpr fun x hx ↦
    (hp x (hsp ▸ List.mem_append_right _ (List.mem_append_left _ hx))).mpr
      ⟨hidx2 x hx ▸ Nat.le_add_right _ _,
        by rw [hidx2 x hx]; have := List.idxOf_lt_length_of_mem hx; omega⟩
  have hf3 : l₃.filter p = [] := List.filter_eq_nil_iff.mpr fun x hx hpx ↦ by
    have := (hp x (hsp ▸ List.mem_append_right _ (List.mem_append_right _ hx))).mp hpx
    have := h3 x hx; rw [← hsp, hl₁, hl₂] at this; omega
  exact ⟨by conv_lhs => rw [hsp, List.filter_append, List.filter_append, hf1, hf2, hf3]; simp,
    hidx2⟩

private lemma idxOf_filter_sub_interval {α : Type*} [DecidableEq α] (l C : List α) (hl : l.Nodup)
    {a₀ b₀ : ℕ} (hC : ∀ x ∈ l, x ∈ C ↔ a₀ ≤ l.idxOf x ∧ l.idxOf x < b₀) (a b : ℕ) :
    let l' := l.filter (fun x ↦ decide (x ∈ C))
    ∃ a' b' : ℕ, ∀ x ∈ l',
      (a ≤ l.idxOf x ∧ l.idxOf x < b) ↔ a' ≤ l'.idxOf x ∧ l'.idxOf x < b' := by
  intro l'; refine ⟨a - a₀, b - a₀, fun x hx ↦ ?_⟩
  have hxl := (List.mem_filter.mp hx).1
  have := (hC x hxl).mp (decide_eq_true_eq.mp (List.mem_filter.mp hx).2)
  have := List.idxOf_lt_length_of_mem hxl
  obtain ⟨heq, hidx⟩ := filter_interval_eq_drop_take l hl (fun z ↦ decide (z ∈ C))
    (a := a₀) (b := min b₀ l.length) (by omega) (Nat.min_le_right b₀ l.length)
    (fun z hz ↦ by simp [hC z hz, lt_min_iff, List.idxOf_lt_length_of_mem hz])
  have hix := hidx x (heq ▸ hx); rw [← heq] at hix; dsimp only [l']; rw [hix]; omega

private lemma list_interval_partition {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (B : List (List α)) (l : List α), B.length = n → l.Nodup → l.Perm B.flatten →
      (∀ L ∈ B, L ≠ []) → B.Pairwise List.Disjoint →
      (∀ L ∈ B, L = l.filter (fun x ↦ decide (x ∈ L))) →
      (∀ L ∈ B, ∃ a b : ℕ, ∀ x ∈ l, x ∈ L ↔ a ≤ l.idxOf x ∧ l.idxOf x < b) →
      ∃ P : List (List α), P.Perm B ∧ l = P.flatten
  | 0, B, _, hlen, _, hperm, _, _, _, _ => by
    obtain rfl : B = [] := List.eq_nil_of_length_eq_zero hlen
    simp only [List.flatten_nil, List.perm_nil] at hperm; subst hperm; exact ⟨[], .nil, rfl⟩
  | n + 1, B, l, hlen, hl, hperm, hne, hpws, hfilt, hint => by
    obtain ⟨Lex, hLex⟩ := List.exists_mem_of_ne_nil B (by rintro rfl; simp at hlen)
    have hlpos : 0 < l.length := List.length_pos_iff.mpr fun h ↦ by
      subst h; simp only [List.nil_perm, List.flatten_eq_nil_iff] at hperm
      exact hne Lex hLex (hperm Lex hLex)
    obtain ⟨L₀, hL₀, hx₀L₀⟩ := List.mem_flatten.mp (hperm.mem_iff.mp (List.getElem_mem hlpos))
    obtain ⟨a₀, b₀, hab₀⟩ := hint L₀ hL₀
    have ha0 : a₀ = 0 := by
      have := (hab₀ l[0] (List.getElem_mem hlpos)).mp hx₀L₀; rw [hl.idxOf_getElem] at this; omega
    let b := min b₀ l.length
    have hL₀_eq : L₀ = l.take b := by
      rw [hfilt L₀ hL₀]; refine (filter_interval_eq_drop_take l hl (fun x ↦ decide (x ∈ L₀))
        (Nat.zero_le b) (Nat.min_le_right _ _) fun x hx ↦ ?_).1.trans (by simp)
      have h1 := hab₀ x hx; have := List.idxOf_lt_length_of_mem hx
      simp only [b, ha0, Nat.zero_le, true_and, decide_eq_true_eq, lt_min_iff] at h1 ⊢
      exact h1.trans ⟨(⟨·, by omega⟩), (·.1)⟩
    let l₂ := l.drop b; have hl_eq : l = L₀ ++ l₂ := hL₀_eq ▸ (List.take_append_drop b l).symm
    have hB_perm : (L₀ :: B.erase L₀).Perm B := (List.perm_cons_erase hL₀).symm
    have hl₂_perm : l₂.Perm (B.erase L₀).flatten :=
      (List.perm_append_left_iff L₀).mp ((hl_eq ▸ hperm).trans hB_perm.symm.flatten)
    have hdisj := (List.pairwise_cons.mp (hpws.perm hB_perm.symm fun h ↦ h.symm)).1
    have hfilt₂ : ∀ L ∈ B.erase L₀, L = l₂.filter (fun x ↦ decide (x ∈ L)) := fun L hL ↦ by
      have hf1 : L₀.filter (fun x ↦ decide (x ∈ L)) = [] := List.filter_eq_nil_iff.mpr fun x hx ↦
        by simp only [decide_eq_true_eq]; exact fun hxL ↦ hdisj L hL hx hxL
      nth_rw 1 [hfilt L (List.mem_of_mem_erase hL)]; rw [hl_eq, List.filter_append, hf1]; simp
    have hl₂_idx : ∀ x ∈ l₂, l.idxOf x = b + l₂.idxOf x := fun x hx ↦ by
      obtain ⟨_, _, hd⟩ := List.nodup_append.mp (hl_eq ▸ hl)
      rw [hl_eq, List.idxOf_append_of_notMem (fun h ↦ hd x h x hx rfl), hL₀_eq,
        List.length_take]; omega
    obtain ⟨P', hP'_perm, hl₂_eq⟩ := list_interval_partition n (B.erase L₀) l₂
      (by rw [List.length_erase_of_mem hL₀, hlen]; omega) hl.drop hl₂_perm
      (fun L hL ↦ hne L (List.mem_of_mem_erase hL)) (hpws.erase L₀) hfilt₂ fun L hL ↦ by
        obtain ⟨a, b', hab⟩ := hint L (List.mem_of_mem_erase hL)
        exact ⟨a - b, b' - b, fun x hx ↦ by
          rw [hab x (List.mem_of_mem_drop hx), hl₂_idx x hx]; omega⟩
    exact ⟨L₀ :: P', (hP'_perm.cons L₀).trans hB_perm,
      by rw [List.flatten_cons, ← hl₂_eq, ← hl_eq]⟩

private lemma perm_flatten_eq_of_cross {α : Type*} [DecidableEq α] :
    ∀ {B P : List (List α)}, P.Perm B → P.flatten.Nodup → (∀ L ∈ B, L ≠ []) →
      (∀ ⦃i j : ℕ⦄ (hi : i < B.length) (hj : j < B.length), i < j →
        ∀ x ∈ B[i], ∀ y ∈ B[j], P.flatten.idxOf x < P.flatten.idxOf y) → P = B
  | [], _, hP, _, _, _ => List.perm_nil.mp hP
  | _ :: _, [], hP, _, _, _ => absurd hP (by simp)
  | b :: bs, p :: ps, hP, hnd, hne, hcross => by
    obtain ⟨_, hps_nd, hdisj⟩ := List.nodup_append.mp (List.flatten_cons (l := p) ▸ hnd)
    by_cases hpb : p = b
    · subst hpb; have hps : ps.Perm bs := (List.perm_append_left_iff [p]).mp (by simpa using hP)
      refine congrArg (p :: ·) (perm_flatten_eq_of_cross hps hps_nd
        (fun L hL ↦ hne L (.tail p hL)) fun i j hi hj hij x hx y hy ↦ ?_)
      have hlt := hcross (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
        (Nat.succ_lt_succ hij) x hx y hy
      simp only [List.flatten_cons] at hlt
      rw [List.idxOf_append_of_notMem (fun h ↦ hdisj x h x (hps.flatten.mem_iff.mpr
            (List.mem_flatten.mpr ⟨bs[i], List.getElem_mem hi, hx⟩)) rfl),
        List.idxOf_append_of_notMem (fun h ↦ hdisj y h y (hps.flatten.mem_iff.mpr
            (List.mem_flatten.mpr ⟨bs[j], List.getElem_mem hj, hy⟩)) rfl)] at hlt; omega
    · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil b (hne b (.head _))
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp
        ((List.mem_cons.mp (hP.mem_iff.mp (.head _))).resolve_left hpb)
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil bs[j] (hne _ (.tail _ (List.getElem_mem hj)))
      have hb_ps : b ∈ ps :=
        (List.mem_cons.mp (hP.symm.mem_iff.mp (.head _))).resolve_left (Ne.symm hpb)
      have hlt := hcross (i := 0) (j := j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj)
        (Nat.zero_lt_succ j) x hx y hy
      simp only [List.flatten_cons] at hlt
      rw [List.idxOf_append_of_mem hy, List.idxOf_append_of_notMem
        (fun h ↦ hdisj x h x (List.mem_flatten.mpr ⟨b, hb_ps, hx⟩) rfl)] at hlt
      have := List.idxOf_lt_length_of_mem hy; omega

private lemma admissibleOrdering_to_admissibleList {α : Type*} :
    ∀ {T : ConstraintTree α}, T.Valid → ∀ (σ : {x : α // x ∈ T.leaves} ≃ Fin T.leaves.length),
      σ ∈ T.AdmissibleOrdering → T.AdmissibleList (orderToList σ)
  | .leaf a, hT, σ, _ => by
    have hll : orderToList σ = [a] := List.perm_singleton.mp
      (by simpa [ConstraintTree.leaves_leaf] using orderToList_perm σ hT.leaves_nodup)
    rw [hll]; exact .leaf a
  | .node lbl cs, hT, σ, hσ => by
    classical
    have hσ' := ConstraintTree.mem_admissibleOrdering_iff.mp hσ; let l := orderToList σ
    have hl_perm : l.Perm (ConstraintTree.node lbl cs).leaves :=
      orderToList_perm σ hT.leaves_nodup
    have hl_nd : l.Nodup := hl_perm.nodup_iff.mpr hT.leaves_nodup
    have hl_idx : ∀ x : {z : α // z ∈ (ConstraintTree.node lbl cs).leaves},
        (σ x).val = l.idxOf x.1 := fun x ↦ by
      rw [← listToOrder_orderToList σ hT.leaves_nodup, listToOrder_val]
    let blockOf (c : ConstraintTree α) : List α := l.filter (fun x ↦ decide (x ∈ c.leaves))
    have hblock_adm : ∀ c ∈ cs, c.AdmissibleList (blockOf c) := fun c hc ↦ by
      have hvc := hT.child hc
      have hsub : ∀ x ∈ c.leaves, x ∈ (ConstraintTree.node lbl cs).leaves :=
        fun _ hx ↦ (ConstraintTree.IsSubtree.child hc (.refl c)).leaves_subset hx
      have hpc : (blockOf c).Perm c.leaves :=
        (List.perm_ext_iff_of_nodup (hl_nd.filter _) hvc.leaves_nodup).mpr fun x ↦ by
          simp only [List.mem_filter, decide_eq_true_eq, hl_perm.mem_iff]
          exact ⟨(·.2), fun hx ↦ ⟨hsub x hx, hx⟩⟩
      let σc := listToOrder (blockOf c) hpc hvc.leaves_nodup
      have hσc : σc ∈ c.AdmissibleOrdering := by
        obtain ⟨a₀, b₀, hab₀⟩ := hσ'.1 c (.child hc (.refl c))
        rw [ConstraintTree.mem_admissibleOrdering_iff]; refine ⟨fun u hu ↦ ?_, fun cs' hcs' ↦ ?_⟩
        · obtain ⟨a, b, hab⟩ := hσ'.1 u (.child hc hu)
          obtain ⟨a', b', hab'⟩ := idxOf_filter_sub_interval l c.leaves hl_nd
            (fun x hx ↦ by simpa [hl_idx] using hab₀ ⟨x, hl_perm.mem_iff.mp hx⟩) a b
          exact ⟨a', b', fun x ↦ by
            have h1 := hab ⟨x.1, hsub x.1 x.2⟩; rw [hl_idx] at h1
            simp only [σc, listToOrder_val]
            exact h1.trans (hab' x.1 (hpc.mem_iff.mpr x.2))⟩
        · have hlt : ∀ x y : {z // z ∈ c.leaves},
              σc x < σc y ↔ σ ⟨x.1, hsub x.1 x.2⟩ < σ ⟨y.1, hsub y.1 y.2⟩ := fun x y ↦ by
            rw [listToOrder_lt_iff, Fin.lt_def, hl_idx, hl_idx]
            exact idxOf_filter_lt_iff l hl_nd _ (hl_perm.mem_iff.mpr (hsub x.1 x.2))
              (hl_perm.mem_iff.mpr (hsub y.1 y.2)) (decide_eq_true x.2) (decide_eq_true y.2)
          rcases hσ'.2 cs' (.child hc hcs') with h | h
          · exact .inl fun i j hij x y hx hy ↦ (hlt x y).mpr (h hij _ _ hx hy)
          · exact .inr fun i j hij x y hx hy ↦ (hlt y x).mpr (h hij _ _ hx hy)
      exact (orderToList_listToOrder (blockOf c) hpc hvc.leaves_nodup) ▸
        admissibleOrdering_to_admissibleList hvc σc hσc
    have hfa : List.Forall₂ ConstraintTree.AdmissibleList cs (cs.map blockOf) :=
      List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr hblock_adm)
    have hl_flat : l.Perm (cs.map blockOf).flatten := hl_perm.trans
      (ConstraintTree.leaves_node _ _ ▸ (forall₂_adm_perm (fun _ _ _ ha ↦ ha.perm) hfa).symm)
    have hB_ne : ∀ L ∈ cs.map blockOf, L ≠ [] := fun L hL hnil ↦ by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hL
      have hlen := (hblock_adm c hc).perm.length_eq; rw [hnil, List.length_nil] at hlen
      exact (hT.child hc).hasMinArity.leaves_ne_nil (List.eq_nil_of_length_eq_zero hlen.symm)
    obtain ⟨P, hP_perm, hl_eq⟩ := list_interval_partition (cs.map blockOf).length (cs.map blockOf)
      l rfl hl_nd hl_flat hB_ne ((List.nodup_flatten.mp (hl_flat.nodup_iff.mp hl_nd)).2)
      (fun _ hL ↦ by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hL; exact
        (List.filter_congr fun _ hx ↦ by simp [blockOf, hx]).symm)
      (fun _ hL ↦ by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hL
        obtain ⟨a, b, hab⟩ := hσ'.1 c (.child hc (.refl c))
        exact ⟨a, b, fun _ hx ↦ by
          simpa [blockOf, hx, hl_idx] using hab ⟨_, hl_perm.mem_iff.mp hx⟩⟩)
    have hP_nd : P.flatten.Nodup := hl_eq ▸ hl_nd
    cases lbl with
    | unordered =>
      change ConstraintTree.AdmissibleList _ l; rw [hl_eq]; exact .unordered hfa hP_perm
    | ordered =>
      have hto_idx : ∀ {x y : α} {hx : x ∈ (ConstraintTree.node .ordered cs).leaves}
          {hy : y ∈ (ConstraintTree.node .ordered cs).leaves},
          σ ⟨x, hx⟩ < σ ⟨y, hy⟩ → P.flatten.idxOf x < P.flatten.idxOf y := fun hlt ↦ by
        rw [Fin.lt_def, hl_idx, hl_idx] at hlt; change l.idxOf _ < l.idxOf _ at hlt; rwa [← hl_eq]
      have hmem : ∀ {c : ConstraintTree α} {x : α}, x ∈ blockOf c → x ∈ l ∧ x ∈ c.leaves :=
        fun hx ↦ by simpa [blockOf] using List.mem_filter.mp hx
      rcases hσ'.2 cs (.refl _) with hfwd | hrev
      · obtain rfl : P = cs.map blockOf := perm_flatten_eq_of_cross hP_perm hP_nd hB_ne
          fun i j hi hj hij x hx y hy ↦ by
            rw [List.getElem_map] at hx hy
            exact hto_idx (hfwd (i := ⟨i, by simpa using hi⟩) (j := ⟨j, by simpa using hj⟩)
              (Fin.mk_lt_mk.mpr hij) ⟨x, hl_perm.mem_iff.mp (hmem hx).1⟩
              ⟨y, hl_perm.mem_iff.mp (hmem hy).1⟩ (hmem hx).2 (hmem hy).2)
        change ConstraintTree.AdmissibleList _ l; rw [hl_eq]; exact .ordered_fwd hfa
      · obtain rfl : P = (cs.map blockOf).reverse := perm_flatten_eq_of_cross
          (hP_perm.trans (List.reverse_perm _).symm) hP_nd
          (fun L hL ↦ hB_ne L (by simpa using hL)) fun i j hi hj hij x hx y hy ↦ by
            simp only [List.length_reverse, List.length_map] at hi hj
            simp only [List.getElem_reverse, List.length_map, List.getElem_map] at hx hy
            exact hto_idx (hrev (i := ⟨cs.length - 1 - j, by omega⟩)
              (j := ⟨cs.length - 1 - i, by omega⟩) (Fin.mk_lt_mk.mpr (by omega))
              ⟨y, hl_perm.mem_iff.mp (hmem hy).1⟩ ⟨x, hl_perm.mem_iff.mp (hmem hx).1⟩
              (hmem hy).2 (hmem hx).2)
        change ConstraintTree.AdmissibleList _ l; rw [hl_eq]; exact .ordered_rev hfa

/-- A linear ordering `σ` is admissible under `T` (`σ ∈ T.AdmissibleOrdering`) iff `orderToList σ`
is generated by the inductive block structure `T.AdmissibleList`. -/
theorem admissibleOrdering_iff_admissibleList {α : Type*} {T : ConstraintTree α} (hT : T.Valid)
    (σ : {x : α // x ∈ T.leaves} ≃ Fin T.leaves.length) :
    σ ∈ T.AdmissibleOrdering ↔ T.AdmissibleList (orderToList σ) := by
  classical
  refine ⟨admissibleOrdering_to_admissibleList hT σ, fun h ↦ ?_⟩
  have hord := admissibleList_to_admissibleOrdering hT h (orderToList_perm σ hT.leaves_nodup)
  rwa [listToOrder_orderToList] at hord

end ConstraintTrees

/-! ### 3b. Constraint Tree Construction (`subsec:adjacency`, `fig:adjacency_tree_example`) -/

section ConstraintTreeConstruction

private def unionHat {α : Type*} [DecidableEq α] {n : ℕ} (k : ℕ)
    (f : (j : Fin n) → j.val < k → Finset α) : List (Fin n) → Finset α
  | [] => ∅ | j :: js => (if h : j.val < k then f j h else ∅) ∪ unionHat k f js

/-- Recursive target edge-set `\hat{\mathcal{E}}_i` (`binary_tree_appendix.tex:16-19`, eq. (17)):
`\hat{\mathcal{E}}_i = (\mathcal{E}_s ∩ \mathcal{E}(U_i)) ∪ ⋃_{j ∈ S_i} \hat{\mathcal{E}}_j`. -/
def hatEdgeSets {α : Type*} [DecidableEq α] {n : ℕ}
    (direct : Fin n → Finset α) (preds : Fin n → List (Fin n)) (i : Fin n) : Finset α :=
  direct i ∪ unionHat i.val (fun j _ ↦ hatEdgeSets direct preds j) (preds i)
termination_by i.val

private lemma unionHat_eq_biUnion {α : Type*} [DecidableEq α] {n : ℕ} (k : ℕ)
    (f : (j : Fin n) → j.val < k → Finset α) (g : Fin n → Finset α) :
    ∀ l : List (Fin n), (∀ j ∈ l, ∃ h : j.val < k, f j h = g j) →
      unionHat k f l = l.toFinset.biUnion g
  | [], _ => by simp [unionHat]
  | j :: js, hl => by
    obtain ⟨hj, hfj⟩ := hl j List.mem_cons_self
    simp [unionHat, hj, hfj, unionHat_eq_biUnion k f g js fun z hz ↦ hl z (by simp [hz])]

theorem hatEdgeSets_eq {α : Type*} [DecidableEq α] {n : ℕ} (direct : Fin n → Finset α)
    (preds : Fin n → List (Fin n)) (i : Fin n) (hpred : ∀ j ∈ preds i, j < i) :
    hatEdgeSets direct preds i =
      direct i ∪ (preds i).toFinset.biUnion (hatEdgeSets direct preds) := by
  conv_lhs => rw [hatEdgeSets]
  rw [unionHat_eq_biUnion _ _ (hatEdgeSets direct preds) _
    fun j hj ↦ ⟨Fin.lt_def.mp (hpred j hj), rfl⟩]

/-- Finset of leaves of a constraint tree. -/
def ConstraintTree.leafFinset {α : Type*} [DecidableEq α] (T : ConstraintTree α) : Finset α :=
  T.leaves.toFinset

private def groupTree {α : Type*} (lbl : OrderLabel) :
    List (ConstraintTree α) → Option (ConstraintTree α)
  | [] => none | [c] => some c | cs => some (.node lbl cs)

/-- Attempt to split `T` into `(pIn, pOut)` isolating `T.leafFinset ∩ target` at one boundary
without breaking internal constraints of `T` (`binary_tree_appendix.tex:37-39`, Rule 3). -/
def splitBoundary {α : Type*} [DecidableEq α] (target : Finset α) :
    ConstraintTree α → Option (ConstraintTree α × ConstraintTree α)
  | .leaf _ => none
  | .node .unordered cs =>
    let inCs := cs.filter (fun c ↦ decide (c.leafFinset ⊆ target))
    let outCs := cs.filter (fun c ↦ decide (Disjoint c.leafFinset target))
    if inCs.length + outCs.length = cs.length then
      match groupTree .unordered inCs, groupTree .unordered outCs with
      | some tIn, some tOut => some (tIn, tOut) | _, _ => none
    else none
  | .node .ordered [c₀, c₁] =>
    if c₀.leafFinset ⊆ target ∧ Disjoint c₁.leafFinset target then some (c₀, c₁)
    else if c₁.leafFinset ⊆ target ∧ Disjoint c₀.leafFinset target then some (c₁, c₀) else none
  | .node .ordered _ => none

private def replaceHits {α : Type*} [DecidableEq α] (target : Finset α)
    (newNode : ConstraintTree α) : List (ConstraintTree α) → List (ConstraintTree α)
  | [] => [newNode]
  | t :: rest =>
    if Disjoint t.leafFinset target then t :: replaceHits target newNode rest
    else newNode :: rest.filter (fun u ↦ decide (Disjoint u.leafFinset target))

/-- Bottom-up constraint-tree construction step (`binary_tree_appendix.tex:31-40`, Rules 1–3) for
target edge subset `target = \hat{\mathcal{E}}_i`. -/
def buildConstraintTreeStep {α : Type*} [DecidableEq α]
    (forest : List (ConstraintTree α)) (target : Finset α) : List (ConstraintTree α) :=
  let hits := forest.filter (fun t ↦ decide (¬ Disjoint t.leafFinset target))
  if hits.length ≤ 1 then forest
  else if hits.all (fun t ↦ decide (t.leafFinset ⊆ target)) then
    replaceHits target (.node .unordered hits) forest
  else
    let fullHits := hits.filter (fun t ↦ decide (t.leafFinset ⊆ target))
    let merged := match hits.filter (fun t ↦ decide (¬ t.leafFinset ⊆ target)) with
      | [p] => match splitBoundary target p with
        | some (pIn, pOut) =>
          .node .ordered
            ((match groupTree .unordered fullHits with | some t => [t] | none => []) ++
              [pIn, pOut])
        | none => .node .unordered hits
      | _ => .node .unordered hits
    replaceHits target merged forest

/-- Verified 5-step execution witness of `hatEdgeSets` and `buildConstraintTreeStep` matching
`fig:adjacency_tree_example` (`binary_tree_appendix.tex:22-40`) on leaves `{1, 2, 3, 4, 5}`. -/
theorem adjacency_tree_example_witness :
    let direct : Fin 5 → Finset ℕ := fun i ↦ match i with
      | ⟨0, _⟩ => {2, 3} | ⟨1, _⟩ => {4} | ⟨2, _⟩ => {1} | ⟨3, _⟩ => {5} | ⟨4, _⟩ => ∅
    let preds : Fin 5 → List (Fin 5) := fun i ↦ match i with
      | ⟨0, _⟩ => [] | ⟨1, _⟩ => [0] | ⟨2, _⟩ => [0] | ⟨3, _⟩ => [0] | ⟨4, _⟩ => [2, 3]
    let f0 : List (ConstraintTree ℕ) := [.leaf 1, .leaf 2, .leaf 3, .leaf 4, .leaf 5]
    let f1 := buildConstraintTreeStep f0 (hatEdgeSets direct preds 0)
    let f2 := buildConstraintTreeStep f1 (hatEdgeSets direct preds 1)
    let f3 := buildConstraintTreeStep f2 (hatEdgeSets direct preds 2)
    let f4 := buildConstraintTreeStep f3 (hatEdgeSets direct preds 3)
    let f5 := buildConstraintTreeStep f4 (hatEdgeSets direct preds 4)
    let t123 := ConstraintTree.node .ordered
      [.leaf 1, .node .unordered [.leaf 2, .leaf 3], .leaf 4]
    let tFinal := ConstraintTree.node .unordered [t123, .leaf 5]
    hatEdgeSets direct preds 0 = {2, 3} ∧ hatEdgeSets direct preds 1 = {2, 3, 4} ∧
    hatEdgeSets direct preds 2 = {1, 2, 3} ∧ hatEdgeSets direct preds 3 = {2, 3, 5} ∧
    hatEdgeSets direct preds 4 = {1, 2, 3, 5} ∧
    f1 = [.leaf 1, .node .unordered [.leaf 2, .leaf 3], .leaf 4, .leaf 5] ∧
    f2 = [.leaf 1, .node .unordered [.node .unordered [.leaf 2, .leaf 3], .leaf 4], .leaf 5] ∧
    f3 = [t123, .leaf 5] ∧ f4 = [tFinal] ∧ f5 = [tFinal] ∧ tFinal.Valid := by
  intro direct preds f0 f1 f2 f3 f4 f5 t123 tFinal
  have h0 : hatEdgeSets direct preds 0 = {2, 3} := by
    rw [hatEdgeSets_eq _ _ _ (by decide)]; simp [direct, preds]
  have h1 : hatEdgeSets direct preds 1 = {2, 3, 4} := by
    rw [hatEdgeSets_eq _ _ _ (by decide)]
    suffices ({4} : Finset ℕ) ∪ {2, 3} = {2, 3, 4} by simpa [direct, preds, h0]
    decide
  have h2 : hatEdgeSets direct preds 2 = {1, 2, 3} := by
    rw [hatEdgeSets_eq _ _ _ (by decide)]
    suffices ({1} : Finset ℕ) ∪ {2, 3} = {1, 2, 3} by simpa [direct, preds, h0]
    decide
  have h3 : hatEdgeSets direct preds 3 = {2, 3, 5} := by
    rw [hatEdgeSets_eq _ _ _ (by decide)]
    suffices ({5} : Finset ℕ) ∪ {2, 3} = {2, 3, 5} by simpa [direct, preds, h0]
    decide
  have h4 : hatEdgeSets direct preds 4 = {1, 2, 3, 5} := by
    rw [hatEdgeSets_eq _ _ _ (by decide)]; simp [direct, preds, h2, h3]
  have hf1 : f1 = [.leaf 1, .node .unordered [.leaf 2, .leaf 3], .leaf 4, .leaf 5] := by
    simp [f1, f0, h0, buildConstraintTreeStep, replaceHits, ConstraintTree.leafFinset]
  have hf2 : f2 = [.leaf 1, .node .unordered [.node .unordered [.leaf 2, .leaf 3], .leaf 4],
      .leaf 5] := by simp [f2, hf1, h1, buildConstraintTreeStep, replaceHits,
    ConstraintTree.leafFinset, Finset.insert_subset_iff]
  have hf3 : f3 = [t123, .leaf 5] := by simp [f3, hf2, h2, t123, buildConstraintTreeStep,
    replaceHits, splitBoundary, groupTree, ConstraintTree.leafFinset, Finset.insert_subset_iff]
  have hf4 : f4 = [tFinal] := by simp [f4, hf3, h3, tFinal, t123, buildConstraintTreeStep,
    replaceHits, splitBoundary, ConstraintTree.leafFinset, Finset.insert_subset_iff]
  refine ⟨h0, h1, h2, h3, h4, hf1, hf2, hf3, hf4, ?_,
    (ConstraintTree.valid_iff _).mpr (by simp [tFinal, t123])⟩
  simp [f5, hf4, h4, tFinal, t123, buildConstraintTreeStep, ConstraintTree.leafFinset]

end ConstraintTreeConstruction

/-! ### 4. `alg:min_kdt` Counterexample, Repair & Optimality (`thm:ordering_under_constraint`) -/

section MinKtDistAlgorithm

/-- Select a candidate ordering minimizing `listKtDist · τ` over a list of candidates. -/
def argminKtDist {α : Type*} [DecidableEq α] (τ default : List α) : List (List α) → List α
  | [] => default | [c] => c
  | c :: rest =>
    let best := argminKtDist τ default rest
    if listKtDist c τ ≤ listKtDist best τ then c else best

theorem argminKtDist_mem {α : Type*} [DecidableEq α] (τ default : List α) :
    ∀ {cs : List (List α)}, cs ≠ [] → argminKtDist τ default cs ∈ cs
  | [], h => absurd rfl h | [_], _ => by simp [argminKtDist]
  | c :: _ :: _, _ => by
    simp only [argminKtDist]
    split_ifs <;> [exact .head _; exact .tail c (argminKtDist_mem τ default (by simp))]

theorem argminKtDist_le {α : Type*} [DecidableEq α] (τ default : List α) :
    ∀ {cs : List (List α)}, cs ≠ [] →
      ∀ c ∈ cs, listKtDist (argminKtDist τ default cs) τ ≤ listKtDist c τ
  | [], h, _, _ => absurd rfl h
  | [_], _, _, hx => by simp [argminKtDist, List.mem_singleton.mp hx]
  | _ :: d :: rest, _, x, hx => by
    have hih := argminKtDist_le τ default (cs := d :: rest) (by simp)
    simp only [argminKtDist]; split_ifs with hle <;> rcases List.mem_cons.mp hx with rfl | hx' <;>
      first | exact le_rfl | exact hle.trans (hih x hx') | omega | exact hih x hx'

private lemma flatten_map_perm {α : Type*} {f g : ConstraintTree α → List α} :
    ∀ cs : List (ConstraintTree α), (∀ c ∈ cs, (f c).Perm (g c)) →
      (cs.map f).flatten.Perm (cs.map g).flatten
  | [], _ => .nil
  | c :: _, h => (h c (.head _)).append (flatten_map_perm _ fun c' hc' ↦ h c' (.tail c hc'))

private lemma permutations_flatten_ne_nil {α : Type*} (bs : List (List α)) :
    bs.permutations.map List.flatten ≠ [] :=
  List.ne_nil_of_mem (List.mem_map_of_mem (List.mem_permutations.mpr (.refl _)))

private lemma argmin_ordered_perm {α : Type*} [DecidableEq α] (τ d a b : List α) (h : a.Perm b) :
    (argminKtDist τ d [a, a.reverse]).Perm b := by
  rcases List.mem_cons.mp (argminKtDist_mem τ d (cs := [a, a.reverse]) (by simp)) with e | e
  · rw [e]; exact h
  · rw [List.mem_singleton.mp e]; exact (List.reverse_perm a).trans h

private lemma argmin_unordered_perm {α : Type*} [DecidableEq α] (τ : List α)
    {bs : List (List α)} {l : List α} (h : bs.flatten.Perm l) :
    (argminKtDist τ bs.flatten (bs.permutations.map List.flatten)).Perm l := by
  obtain ⟨ps, hps, heq⟩ :=
    List.mem_map.mp (argminKtDist_mem τ bs.flatten (permutations_flatten_ne_nil bs))
  rw [← heq]; exact (List.mem_permutations.mp hps).flatten.trans h

/-- Literal implementation of `alg:min_kdt` (`binary_tree.tex:53`) forming `{σ₁, σ₁.reverse}` at
`.ordered` nodes rather than reversing at block level. -/
def literalAlgMinKdtList {α : Type*} [DecidableEq α] (τ : List α) : ConstraintTree α → List α
  | .leaf x => [x]
  | .node .ordered cs =>
    let σ₁ := (cs.map (literalAlgMinKdtList τ)).flatten; argminKtDist τ σ₁ [σ₁, σ₁.reverse]
  | .node .unordered cs =>
    let bs := cs.map (literalAlgMinKdtList τ)
    argminKtDist τ bs.flatten (bs.permutations.map List.flatten)

theorem literalAlgMinKdtList_perm {α : Type*} [DecidableEq α] (τ : List α) :
    ∀ T : ConstraintTree α, (literalAlgMinKdtList τ T).Perm T.leaves
  | .leaf _ => by simp [literalAlgMinKdtList]
  | .node .ordered cs => by
    rw [literalAlgMinKdtList, ConstraintTree.leaves_node]
    exact argmin_ordered_perm τ _ _ _ (flatten_map_perm cs fun c hc ↦
      have := child_sizeOf_lt (lbl := .ordered) hc; literalAlgMinKdtList_perm τ c)
  | .node .unordered cs => by
    rw [literalAlgMinKdtList, ConstraintTree.leaves_node]
    exact argmin_unordered_perm τ (flatten_map_perm cs fun c hc ↦
      have := child_sizeOf_lt (lbl := .unordered) hc; literalAlgMinKdtList_perm τ c)
termination_by T => sizeOf T

/-- Literal `alg:min_kdt` acting on canonical linear orderings `{x // x ∈ T.leaves} ≃ Fin _`. -/
def literalAlgMinKdt {α : Type*} [DecidableEq α] {T : ConstraintTree α} (hT : T.Valid)
    (τ : {x : α // x ∈ T.leaves} ≃ Fin T.leaves.length) :
    {x : α // x ∈ T.leaves} ≃ Fin T.leaves.length :=
  listToOrder (literalAlgMinKdtList (orderToList τ) T)
    (literalAlgMinKdtList_perm (orderToList τ) T) hT.leaves_nodup

/-- Case-1 counterexample (`binary_tree.tex:53`): on
`T = node ordered [node unordered [leaf 0, leaf 1], leaf 2]` with reference `τ = [2, 0, 1]`,
`literalAlgMinKdt` evaluates `{[0, 1, 2], [2, 1, 0]}` and returns `[2, 1, 0]` (`ktDist = 1`),
whereas `[2, 0, 1]` is in `T.AdmissibleOrdering` with `ktDist = 0`. -/
theorem literal_alg_min_kdt_suboptimal :
    let T : ConstraintTree (Fin 3) :=
      .node .ordered [.node .unordered [.leaf 0, .leaf 1], .leaf 2]
    ∃ (hT : T.Valid) (τ σ : {x : Fin 3 // x ∈ T.leaves} ≃ Fin T.leaves.length),
      orderToList τ = [2, 0, 1] ∧ σ ∈ T.AdmissibleOrdering ∧
      orderToList (literalAlgMinKdt hT τ) = [2, 1, 0] ∧
      ktDist σ τ = 0 ∧ ktDist (literalAlgMinKdt hT τ) τ = 1 ∧
      ktDist σ τ < ktDist (literalAlgMinKdt hT τ) τ := by
  intro T; have hl : T.leaves = [0, 1, 2] := by simp [T]
  have hT : T.Valid := (ConstraintTree.valid_iff T).mpr ⟨by simp [T], by rw [hl]; decide⟩
  let τ := listToOrder [2, 0, 1] (by rw [hl]; decide) hT.leaves_nodup
  have hτ : orderToList τ = [2, 0, 1] := orderToList_listToOrder _ _ _
  have hb01 : argminKtDist ([2, 0, 1] : List (Fin 3)) [0, 1]
      (([[(0 : Fin 3)], [1]]).permutations.map List.flatten) = [0, 1] := by
    have hne := permutations_flatten_ne_nil ([[(0 : Fin 3)], [1]])
    obtain ⟨ps, hps, hpb⟩ := List.mem_map.mp (argminKtDist_mem [2, 0, 1] [0, 1] hne)
    rcases List.perm_pair.mp (List.mem_permutations.mp hps) with rfl | rfl; · exact hpb.symm
    have hle := argminKtDist_le ([2, 0, 1] : List (Fin 3)) [0, 1] hne [0, 1]
      (List.mem_map.mpr ⟨[[0], [1]], List.mem_permutations.mpr (.refl _), rfl⟩)
    rw [← hpb] at hle; simp at hle
  have hlit : orderToList (literalAlgMinKdt hT τ) = [2, 1, 0] := by
    rw [literalAlgMinKdt, orderToList_listToOrder, hτ]
    simp [literalAlgMinKdtList, T, hb01, argminKtDist]
  have hk1 : ktDist (literalAlgMinKdt hT τ) τ = 1 := by
    have heq := listKtDist_eq_ktDist (orderToList (literalAlgMinKdt hT τ)) (orderToList τ)
      (orderToList_perm _ hT.leaves_nodup) (orderToList_perm _ hT.leaves_nodup) hT.leaves_nodup
    rw [listToOrder_orderToList, listToOrder_orderToList, hlit, hτ] at heq; rw [← heq]
    simp
  refine ⟨hT, τ, τ, hτ, (admissibleOrdering_iff_admissibleList hT τ).mpr (hτ ▸ .ordered_rev
    (.cons (.unordered (.cons (.leaf 0) (.cons (.leaf 1) .nil)) (.refl _))
      (.cons (.leaf 2) .nil))), hlit, ktDist_self τ, hk1, by rw [ktDist_self, hk1]; decide⟩

/-- Repaired `alg:min_kdt` (`binary_tree.tex:52-53`): at `.ordered` nodes, compare forward
block concatenation `blocks.flatten` with block reversal `blocks.reverse.flatten`. -/
def algMinKdtList {α : Type*} [DecidableEq α] (τ : List α) : ConstraintTree α → List α
  | .leaf x => [x]
  | .node .ordered cs =>
    let bs := cs.map (algMinKdtList τ)
    argminKtDist τ bs.flatten [bs.flatten, bs.reverse.flatten]
  | .node .unordered cs =>
    let bs := cs.map (algMinKdtList τ)
    argminKtDist τ bs.flatten (bs.permutations.map List.flatten)

theorem algMinKdtList_admissible {α : Type*} [DecidableEq α] (τ : List α) :
    ∀ T : ConstraintTree α, T.AdmissibleList (algMinKdtList τ T)
  | .leaf x => by rw [algMinKdtList]; exact .leaf x
  | .node .ordered cs => by
    rw [algMinKdtList]; let bs := cs.map (algMinKdtList τ)
    have hfa : List.Forall₂ ConstraintTree.AdmissibleList cs bs := List.forall₂_map_right_iff.mpr
      (List.forall₂_same.mpr fun c hc ↦
        have := child_sizeOf_lt (lbl := .ordered) hc; algMinKdtList_admissible τ c)
    rcases List.mem_cons.mp (argminKtDist_mem τ bs.flatten
        (cs := [bs.flatten, bs.reverse.flatten]) (by simp)) with h | h
    · rw [h]; exact .ordered_fwd hfa
    · rw [List.mem_singleton.mp h]; exact .ordered_rev hfa
  | .node .unordered cs => by
    rw [algMinKdtList]; let bs := cs.map (algMinKdtList τ)
    have hfa : List.Forall₂ ConstraintTree.AdmissibleList cs bs := List.forall₂_map_right_iff.mpr
      (List.forall₂_same.mpr fun c hc ↦
        have := child_sizeOf_lt (lbl := .unordered) hc; algMinKdtList_admissible τ c)
    obtain ⟨_, hps, heq⟩ :=
      List.mem_map.mp (argminKtDist_mem τ bs.flatten (permutations_flatten_ne_nil bs))
    rw [← heq]; exact .unordered hfa (List.mem_permutations.mp hps)
termination_by T => sizeOf T

theorem algMinKdtList_perm {α : Type*} [DecidableEq α] (τ : List α) :
    ∀ T : ConstraintTree α, (algMinKdtList τ T).Perm T.leaves :=
  fun T ↦ (algMinKdtList_admissible τ T).perm

/-- Repaired `alg:min_kdt` acting on `{x // x ∈ T.leaves} ≃ Fin T.leaves.length`. -/
def algMinKdt {α : Type*} [DecidableEq α] {T : ConstraintTree α} (hT : T.Valid)
    (τ : {x : α // x ∈ T.leaves} ≃ Fin T.leaves.length) :
    {x : α // x ∈ T.leaves} ≃ Fin T.leaves.length :=
  listToOrder (algMinKdtList (orderToList τ) T)
    (algMinKdtList_perm (orderToList τ) T) hT.leaves_nodup

theorem algMinKdt_admissible {α : Type*} [DecidableEq α] {T : ConstraintTree α} (hT : T.Valid)
    (τ : {x : α // x ∈ T.leaves} ≃ Fin T.leaves.length) :
    algMinKdt hT τ ∈ T.AdmissibleOrdering := by
  rw [admissibleOrdering_iff_admissibleList hT, algMinKdt, orderToList_listToOrder]
  exact algMinKdtList_admissible _ T

private lemma exists_perm_forall₂_of_perm {β γ : Type*} {R : β → γ → Prop} :
    ∀ {ps bs : List γ} {blocks : List β}, ps.Perm bs → List.Forall₂ R blocks bs →
      ∃ qs : List β, qs.Perm blocks ∧ List.Forall₂ R qs ps
  | _, _, _, .nil, .nil => ⟨[], .nil, .nil⟩
  | _, _, _ :: _, .cons _ h, .cons hr hfa =>
    let ⟨_, hqp, hqr⟩ := exists_perm_forall₂_of_perm h hfa; ⟨_ :: _, hqp.cons _, .cons hr hqr⟩
  | _, _, _ :: _ :: _, .swap _ _ _, .cons r1 (.cons r2 hfa) =>
    ⟨_ :: _ :: _, .swap _ _ _, .cons r2 (.cons r1 hfa)⟩
  | _, _, _, .trans h1 h2, hfa =>
    let ⟨_, h2p, h2r⟩ := exists_perm_forall₂_of_perm h2 hfa
    let ⟨_, h1p, h1r⟩ := exists_perm_forall₂_of_perm h1 h2r; ⟨_, h1p.trans h2p, h1r⟩

private lemma forall₂_algMinKdt_rel {α : Type*} [DecidableEq α] (τ : List α)
    {cs : List (ConstraintTree α)} (ih : ∀ c ∈ cs, ∀ {b : List α}, c.AdmissibleList b →
      listKtDist (algMinKdtList τ c) τ ≤ listKtDist b τ) :
    ∀ {bs : List (List α)}, List.Forall₂ ConstraintTree.AdmissibleList cs bs →
      List.Forall₂ (fun b₁ b₂ ↦ b₁.Perm b₂ ∧ listKtDist b₁ τ ≤ listKtDist b₂ τ)
        (cs.map (algMinKdtList τ)) bs
  | _, .nil => .nil
  | _, .cons ha ht => .cons ⟨(algMinKdtList_perm τ _).trans ha.perm.symm, ih _ (.head _) ha⟩
    (forall₂_algMinKdt_rel τ (fun c' hc' _ hb ↦ ih c' (.tail _ hc') hb) ht)

theorem algMinKdtList_optimal {α : Type*} [DecidableEq α] (τ : List α) :
    ∀ {T : ConstraintTree α} {l : List α}, T.AdmissibleList l →
      listKtDist (algMinKdtList τ T) τ ≤ listKtDist l τ
  | .leaf _, _, .leaf _ => by simp [algMinKdtList]
  | .node .ordered cs, _, .ordered_fwd hfa => by
    rw [algMinKdtList]; let bs := cs.map (algMinKdtList τ)
    refine (argminKtDist_le τ bs.flatten (cs := [bs.flatten, bs.reverse.flatten]) (by simp) _
      (by simp [bs])).trans (listKtDist_flatten_le_of_perm τ (forall₂_algMinKdt_rel τ
        (fun c hc _ ↦ have := child_sizeOf_lt (lbl := .ordered) hc; algMinKdtList_optimal τ) hfa))
  | .node .ordered cs, _, .ordered_rev hfa => by
    rw [algMinKdtList]; let bs := cs.map (algMinKdtList τ)
    refine (argminKtDist_le τ bs.flatten (cs := [bs.flatten, bs.reverse.flatten]) (by simp) _
      (by simp [bs])).trans (listKtDist_flatten_le_of_perm τ (List.forall₂_reverse_iff.mpr
        (forall₂_algMinKdt_rel τ (fun c hc _ ↦
          have := child_sizeOf_lt (lbl := .ordered) hc; algMinKdtList_optimal τ) hfa)))
  | .node .unordered cs, _, .unordered hfa hperm => by
    rw [algMinKdtList]; let bs := cs.map (algMinKdtList τ)
    obtain ⟨qs, hqs_p, hqs_r⟩ := exists_perm_forall₂_of_perm hperm (forall₂_algMinKdt_rel τ
      (fun c hc _ ↦ have := child_sizeOf_lt (lbl := .unordered) hc; algMinKdtList_optimal τ) hfa)
    exact (argminKtDist_le τ bs.flatten (permutations_flatten_ne_nil bs) qs.flatten
      (List.mem_map_of_mem (List.mem_permutations.mpr hqs_p))).trans
      (listKtDist_flatten_le_of_perm τ hqs_r)
termination_by T _ _ => sizeOf T

/-- Optimality theorem (`thm:ordering_under_constraint`, `appendix_ordering.tex:31-70`): for any
valid constraint tree `T` of arbitrary depth and arbitrary arity `k ≥ 2` (`ordered` or
`unordered`), `algMinKdt hT τ` minimizes `ktDist · τ` over `T.AdmissibleOrdering`. -/
theorem ordering_under_constraint_optimal {α : Type*} [DecidableEq α]
    {T : ConstraintTree α} [instF : Fintype {x : α // x ∈ T.leaves}] (hT : T.Valid)
    (τ σ : {x : α // x ∈ T.leaves} ≃ Fin T.leaves.length) (hσ : σ ∈ T.AdmissibleOrdering) :
    ktDist (algMinKdt hT τ) τ ≤ ktDist σ τ := by
  obtain rfl := Subsingleton.elim instF (List.Subtype.fintype T.leaves)
  have hb : ∀ (x : List α) (hx : x.Perm T.leaves),
      ktDist (listToOrder x hx hT.leaves_nodup) τ = listKtDist x (orderToList τ) := fun x hx ↦ by
    simpa [listToOrder_orderToList] using (listKtDist_eq_ktDist x (orderToList τ) hx
      (orderToList_perm τ hT.leaves_nodup) hT.leaves_nodup).symm
  rw [algMinKdt, hb, ← listToOrder_orderToList σ hT.leaves_nodup, hb]
  exact algMinKdtList_optimal (orderToList τ) ((admissibleOrdering_iff_admissibleList hT σ).mp hσ)

end MinKtDistAlgorithm

end Papers.arxiv_2406_09769
