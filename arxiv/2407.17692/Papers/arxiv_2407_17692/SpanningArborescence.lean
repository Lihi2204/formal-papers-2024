module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Arithmetic and
   $k$-maximality of the cyclic free magma", arXiv:2407.17692 (v1),
   https://arxiv.org/abs/2407.17692, DOI: https://doi.org/10.1007/s00012-019-0608-2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17692.PrimeSetTrees

/-!
# Immediate-Child Digraph, Spanning Arborescences, and Finite Prime Sets

This module formalizes rooted-tree leaf pruning, the immediate-child digraph
$\mathcal{R}_\rightarrow$ and its out-degrees, spanning arborescences, and the characterization
of nonempty finite additive prime sets via rooted trees in Section 7 of Carles Cardó,
*Arithmetic and $k$-maximality of the cyclic
free magma* (`arXiv:2407.17692v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_17692.SimpleGraph.IsTree.isTree_induce_ne_of_isLeaf`,
  `Papers.arxiv_2407_17692.SimpleGraph.IsTree.exists_ne_root_isLeaf`
- `Papers.arxiv_2407_17692.FreeAddMagma.immChildOutSet`,
  `FreeAddMagma.ncard_immChildOutSet_one`,
  `FreeAddMagma.ncard_immChildOutSet_of_mem_univ_mul_two`,
  `FreeAddMagma.ncard_immChildOutSet_of_ne_one_of_notMem_univ_mul_two`,
  `FreeAddMagma.one_notMem_univ_mul_two_and_ncard_immChildOutSet_ne_two`
- `Papers.arxiv_2407_17692.FreeAddMagma.primeSetTree`,
  `FreeAddMagma.isTree_primeSetTree`,
  `FreeAddMagma.isAddPrimeSet_of_mem_rootedTreeFamily`,
  `FreeAddMagma.isAddPrimeSet_iff_exists_rootedTreeFamily`,
  `FreeAddMagma.isAddPrimeSet_iff_exists_fin_rootedTreeFamily`,
  `FreeAddMagma.isAddPrimeSet_empty_and_not_exists_rootedTreeFamily`

## Source correspondence

- `\label{CaracteritzacioPrime}`: `FreeAddMagma.primeSetTree`,
  `FreeAddMagma.isTree_primeSetTree`, `FreeAddMagma.isAddPrimeSet_of_mem_rootedTreeFamily`,
  `FreeAddMagma.isAddPrimeSet_iff_exists_rootedTreeFamily`,
  `FreeAddMagma.isAddPrimeSet_iff_exists_fin_rootedTreeFamily`,
  `FreeAddMagma.isAddPrimeSet_empty_and_not_exists_rootedTreeFamily`.
- `\label{Papallona}`: `FreeAddMagma.immChildOutSet`,
  `FreeAddMagma.ncard_immChildOutSet_of_mem_univ_mul_two`,
  `FreeAddMagma.ncard_immChildOutSet_of_ne_one_of_notMem_univ_mul_two`,
  `FreeAddMagma.one_notMem_univ_mul_two_and_ncard_immChildOutSet_ne_two`.

## Formalization Notes

- **Empty prime set $\mathfrak{p} = \emptyset$ in `\label{CaracteritzacioPrime}` (line 892,
  `arXiv:2407.17692v1`)**: $\emptyset$ is a finite prime set while every $\mathfrak{p} \in
  \Lambda(T)$ contains $1$ (`isAddPrimeSet_empty_and_not_exists_rootedTreeFamily`); restricting
  to nonempty finite subsets gives the exact biconditional
  (`isAddPrimeSet_iff_exists_rootedTreeFamily`).
- **Out-degree at $x = 1$ in $\mathcal{R}_\rightarrow$ (line 922, `arXiv:2407.17692v1`)**:
  $1 \notin \mathbb{M} \cdot 2$ has out-degree $0 \neq 2$
  (`one_notMem_univ_mul_two_and_ncard_immChildOutSet_ne_two`).
-/

@[expose] public section

open scoped Pointwise Papers.arxiv_2407_17692.FreeAddMagma

namespace Papers.arxiv_2407_17692

/-! ### Part 5: Leaf pruning, the digraph $\mathcal{R}_\rightarrow$, and rooted-tree families -/

namespace SimpleGraph
open _root_.SimpleGraph
section LeafPruning
variable {V : Type*} {G : SimpleGraph V}

private theorem notMem_uniquePath_of_isLeaf (hG : G.IsTree) {o v : V}
    (hleaf : hG.IsLeaf o v) (u : {u : V | u ≠ v}) {w : V}
    (hw : w ∈ (hG.uniquePath o u.1).support) : w ∈ ({u : V | u ≠ v} : Set V) := by
  intro hweq; subst w
  obtain ⟨c, ⟨hvc, -⟩, -⟩ :=
    (hG.mem_sector_ne_iff_existsUnique_child (o := o) (u := v) (v := u.1)).mp ⟨hw, u.2⟩
  exact hG.isLeaf_iff.mp hleaf c hvc
/-- Removing a non-root leaf `v ≠ o` from `(G, o)` yields a tree on `{u : V | u ≠ v}`. -/
theorem IsTree.isTree_induce_ne_of_isLeaf (hG : G.IsTree) {o v : V} (hv : v ≠ o)
    (hleaf : hG.IsLeaf o v) : (G.induce {u : V | u ≠ v}).IsTree :=
  ⟨Connected.mk (V := {u : V | u ≠ v}) (nonempty := ⟨⟨o, hv.symm⟩⟩) fun x y ↦
    (((hG.uniquePath o x.1).induce {u : V | u ≠ v} fun _ hw ↦
      notMem_uniquePath_of_isLeaf hG hleaf x hw).reachable).symm.trans
      (((hG.uniquePath o y.1).induce {u : V | u ≠ v} fun _ hw ↦
        notMem_uniquePath_of_isLeaf hG hleaf y hw).reachable),
    hG.isAcyclic.induce {u : V | u ≠ v}⟩
private theorem support_induce_map_val {s : Set V} {a b : V} (p : G.Walk a b)
    (hp : ∀ w ∈ p.support, w ∈ s) : (p.induce s hp).support.map Subtype.val = p.support := by
  induction p with | nil => rfl | cons _ _ ih => exact congrArg (_ :: ·) (ih _)
private theorem IsTree.uniquePath_induce_ne_of_isLeaf (hG : G.IsTree) {o v : V} (hv : v ≠ o)
    (hleaf : hG.IsLeaf o v) (y : {u : V | u ≠ v}) :
    (IsTree.isTree_induce_ne_of_isLeaf hG hv hleaf).uniquePath ⟨o, hv.symm⟩ y =
      (hG.uniquePath o y.1).induce {u : V | u ≠ v}
        (fun _ hw ↦ notMem_uniquePath_of_isLeaf hG hleaf y hw) := by
  symm; refine (IsTree.isTree_induce_ne_of_isLeaf hG hv hleaf).uniquePath_eq_of_isPath ?_
  rw [Walk.isPath_def]; refine List.Nodup.of_map Subtype.val ?_
  rw [support_induce_map_val]; exact (hG.uniquePath_isPath o y.1).support_nodup

/-- Ancestor relation in `(G.induce {u | u ≠ v}, ⟨o, hv.symm⟩)` coincides with that in `(G, o)`. -/
@[scoped simp] theorem IsTree.isAncestor_induce_ne_of_isLeaf_iff (hG : G.IsTree) {o v : V}
    (hv : v ≠ o) (hleaf : hG.IsLeaf o v) {x y : {u : V | u ≠ v}} :
    (IsTree.isTree_induce_ne_of_isLeaf hG hv hleaf).IsAncestor ⟨o, hv.symm⟩ x y ↔
      hG.IsAncestor o x.1 y.1 := by
  rw [(IsTree.isTree_induce_ne_of_isLeaf hG hv hleaf).isAncestor_def, hG.isAncestor_def,
    IsTree.uniquePath_induce_ne_of_isLeaf hG hv hleaf y]
  exact (List.mem_map_of_injective Subtype.val_injective).symm.trans
    (by rw [support_induce_map_val])
/-- Child relation in `(G.induce {u | u ≠ v}, ⟨o, hv.symm⟩)` coincides with that in `(G, o)`. -/
@[scoped simp] theorem IsTree.isChild_induce_ne_of_isLeaf_iff (hG : G.IsTree) {o v : V} (hv : v ≠ o)
    (hleaf : hG.IsLeaf o v) {x y : {u : V | u ≠ v}} :
    (IsTree.isTree_induce_ne_of_isLeaf hG hv hleaf).IsChild ⟨o, hv.symm⟩ x y ↔
      hG.IsChild o x.1 y.1 := by
  rw [(IsTree.isTree_induce_ne_of_isLeaf hG hv hleaf).isChild_def, hG.isChild_def,
    IsTree.isAncestor_induce_ne_of_isLeaf_iff hG hv hleaf]; rfl
/-- Every finite rooted tree `(G, o)` with at least one non-root vertex has a non-root leaf. -/
theorem IsTree.exists_ne_root_isLeaf [Finite V] (hG : G.IsTree) (o : V) (hnt : ∃ u : V, u ≠ o) :
    ∃ v : V, v ≠ o ∧ hG.IsLeaf o v := by
  obtain ⟨v, hv_len⟩ := hG.exists_vertexLength_eq_height o
  have hne_zero : hG.height o ≠ 0 := fun h0 ↦
    let ⟨u, hu⟩ := hnt; hu (hG.height_eq_zero_iff.mp h0 u)
  have hv_ne : v ≠ o := fun hvo ↦
    hne_zero (by rw [hvo, vertexLength_self] at hv_len; exact hv_len.symm)
  refine ⟨v, hv_ne, hG.isLeaf_iff.mpr fun w hvw ↦ ?_⟩
  have := hG.vertexLength_le_height o w; have := hvw.vertexLength_eq; omega
end LeafPruning
end SimpleGraph

namespace FreeAddMagma
open _root_.FreeAddMagma
section DigraphAndOutDegrees

/-- Anti-reflexivity of the immediate-child relation `ImmChild` ($\mathcal{R}_\rightarrow$). -/
theorem immChild_irrefl (x : FreeAddMagma Unit) : ¬ ImmChild x x :=
  fun h ↦ (length_lt_of_immChild h).ne rfl
/-- Anti-symmetry of the immediate-child relation `ImmChild` ($\mathcal{R}_\rightarrow$). -/
theorem immChild_asymm {x y : FreeAddMagma Unit} (h : ImmChild x y) : ¬ ImmChild y x :=
  fun hyx ↦ (length_lt_of_immChild h).not_gt (length_lt_of_immChild hyx)
private theorem length_lt_of_transGen_immChild {x y : FreeAddMagma Unit}
    (h : Relation.TransGen ImmChild x y) : y.length < x.length := by
  induction h with
  | single hxy => exact length_lt_of_immChild hxy
  | tail _ hbc ih => exact (length_lt_of_immChild hbc).trans ih
/-- Acyclicity of $\mathcal{R}_\rightarrow$: no element reaches itself via `TransGen ImmChild`. -/
theorem not_transGen_immChild_self (x : FreeAddMagma Unit) : ¬ Relation.TransGen ImmChild x x :=
  fun h ↦ (length_lt_of_transGen_immChild h).ne rfl
/-- Out-neighbor set $\{z' \in \mathbb{M} \mid x \to z'\}$ of `x` in $\mathcal{R}_\rightarrow$. -/
def immChildOutSet (x : FreeAddMagma Unit) : Set (FreeAddMagma Unit) := {z' | ImmChild x z'}
theorem immChildOutSet_def (x : FreeAddMagma Unit) : immChildOutSet x = {z' | ImmChild x z'} := rfl
@[simp, grind =] theorem mem_immChildOutSet_iff {x z' : FreeAddMagma Unit} :
    z' ∈ immChildOutSet x ↔ ImmChild x z' := Iff.rfl
/-- The generator `1` has empty out-neighbor set in $\mathcal{R}_\rightarrow$. -/
@[simp] theorem immChildOutSet_one : immChildOutSet 1 = ∅ := by
  ext z'; simp only [mem_immChildOutSet_iff, Set.mem_empty_iff_false, iff_false]
  intro h; have hlt := length_lt_of_immChild h; have hpos := length_pos z'
  rw [length_one] at hlt; omega
/-- Every sum `u + v` has out-neighbor set `{u, v}` in $\mathcal{R}_\rightarrow$. -/
@[simp] theorem immChildOutSet_add (u v : FreeAddMagma Unit) : immChildOutSet (u + v) = {u, v} := by
  ext z'; simp only [mem_immChildOutSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (· ▸ immChild_add_left _ _) (· ▸ immChild_add_right _ _)⟩
  rcases immChild_iff.mp h with ⟨x, y, heq, hmem⟩
  obtain ⟨rfl, rfl⟩ := add_inj.mp heq; exact hmem
/-- Every `x : FreeAddMagma Unit` has a finite out-neighbor set in $\mathcal{R}_\rightarrow$. -/
theorem finite_immChildOutSet (x : FreeAddMagma Unit) : (immChildOutSet x).Finite :=
  (eq_one_or_exists_add x).elim (fun h ↦ by simp [h])
    fun ⟨u, v, h⟩ ↦ by rw [h, immChildOutSet_add]; exact Set.toFinite {u, v}
/-- The generator `1` has out-degree `0` in $\mathcal{R}_\rightarrow$. -/
theorem ncard_immChildOutSet_one : (immChildOutSet 1).ncard = 0 := by simp
private theorem mem_univ_mul_singleton_two_iff {x : FreeAddMagma Unit} :
    x ∈ (Set.univ : Set (FreeAddMagma Unit)) * {two} ↔ ∃ u : FreeAddMagma Unit, x = u + u := by
  refine ⟨fun ⟨u, _, _, htwo, hmul⟩ ↦ ?_, fun ⟨u, h⟩ ↦ ?_⟩
  · subst htwo; dsimp only at hmul; exact ⟨u, by rw [← hmul, two_def, mul_add, mul_one]⟩
  · subst h; refine ⟨u, trivial, two, rfl, ?_⟩; dsimp only; rw [two_def, mul_add, mul_one]
/-- Every `x ∈ Set.univ * {two}` satisfies `x ≠ 1` and `(immChildOutSet x).ncard = 1`. -/
theorem ncard_immChildOutSet_of_mem_univ_mul_two {x : FreeAddMagma Unit}
    (hx : x ∈ (Set.univ : Set (FreeAddMagma Unit)) * {two}) :
    x ≠ 1 ∧ (immChildOutSet x).ncard = 1 := by
  obtain ⟨u, rfl⟩ := mem_univ_mul_singleton_two_iff.mp hx
  exact ⟨add_ne_one u u, by rw [immChildOutSet_add, Set.pair_eq_singleton, Set.ncard_singleton]⟩
/-- Every `x ≠ 1` with `x ∉ Set.univ * {two}` satisfies `(immChildOutSet x).ncard = 2`. -/
theorem ncard_immChildOutSet_of_ne_one_of_notMem_univ_mul_two {x : FreeAddMagma Unit}
    (hx1 : x ≠ 1) (hx2 : x ∉ (Set.univ : Set (FreeAddMagma Unit)) * {two}) :
    (immChildOutSet x).ncard = 2 := by
  rcases eq_one_or_exists_add x with rfl | ⟨u, v, rfl⟩
  · exact (hx1 rfl).elim
  · have huv : u ≠ v := fun heq ↦ hx2 (mem_univ_mul_singleton_two_iff.mpr ⟨u, by rw [heq]⟩)
    rw [immChildOutSet_add, Set.ncard_pair huv]
/-- Boundary witness at `x = 1`: `1 ∉ Set.univ * {two}` and `(immChildOutSet 1).ncard ≠ 2`. -/
theorem one_notMem_univ_mul_two_and_ncard_immChildOutSet_ne_two :
    (1 : FreeAddMagma Unit) ∉ (Set.univ : Set (FreeAddMagma Unit)) * {two} ∧
      (immChildOutSet 1).ncard ≠ 2 := by
  refine ⟨fun h ↦ ?_, by rw [ncard_immChildOutSet_one]; decide⟩
  obtain ⟨u, hu⟩ := mem_univ_mul_singleton_two_iff.mp h; exact one_ne_add u u hu
end DigraphAndOutDegrees

section SpanningArborescenceAndCharacterization

/-- In the induced digraph $\mathcal{R}_\rightarrow(\mathfrak{p})$ of a prime set `p`, every
`x : p` reaches `1`. -/
theorem reflTransGen_immChild_to_one {p : Set (FreeAddMagma Unit)}
    (hp : AddMagma.IsAddPrimeSet p) (x : p) :
    Relation.ReflTransGen (fun u v : p ↦ ImmChild u.1 v.1)
      x ⟨1, one_mem_of_isAddPrimeSet hp ⟨x.1, x.2⟩⟩ := by
  let r₀ : p := ⟨1, one_mem_of_isAddPrimeSet hp ⟨x.1, x.2⟩⟩
  suffices ∀ (n : ℕ) (w : p), w.1.length = n →
      Relation.ReflTransGen (fun u v : p ↦ ImmChild u.1 v.1) w r₀ from this x.1.length x rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hw; rcases eq_one_or_exists_add w.1 with h1 | ⟨u, v, huv⟩
    · have hweq : w = r₀ := Subtype.ext h1; rw [hweq]
    · rcases hp (huv ▸ w.2) with hu | hv
      · have himm : ImmChild w.1 u := huv ▸ immChild_add_left u v
        exact Relation.ReflTransGen.head himm
          (ih u.length (hw ▸ length_lt_of_immChild himm) ⟨u, hu⟩ rfl)
      · have himm : ImmChild w.1 v := huv ▸ immChild_add_right u v
        exact Relation.ReflTransGen.head himm
          (ih v.length (hw ▸ length_lt_of_immChild himm) ⟨v, hv⟩ rfl)

/-- Canonical root `⟨1, ...⟩` of a nonempty additive prime set `p`. -/
def primeSetRoot {p : Set (FreeAddMagma Unit)} (hp : AddMagma.IsAddPrimeSet p)
    (hne : p.Nonempty) : p := ⟨1, one_mem_of_isAddPrimeSet hp hne⟩
theorem primeSetRoot_def {p : Set (FreeAddMagma Unit)} (hp : AddMagma.IsAddPrimeSet p)
    (hne : p.Nonempty) : primeSetRoot hp hne = ⟨1, one_mem_of_isAddPrimeSet hp hne⟩ := rfl
@[simp, grind =] theorem coe_primeSetRoot {p : Set (FreeAddMagma Unit)}
    (hp : AddMagma.IsAddPrimeSet p) (hne : p.Nonempty) :
    (primeSetRoot hp hne : FreeAddMagma Unit) = 1 := rfl
/-- Every non-root element `y` of an additive prime set `p` has an immediate summand inside `p`. -/
theorem exists_immChild_mem_of_ne_root {p : Set (FreeAddMagma Unit)}
    (hp : AddMagma.IsAddPrimeSet p) {hne : p.Nonempty} {y : p} (hy : y ≠ primeSetRoot hp hne) :
    ∃ x : p, ImmChild y.1 x.1 := by
  rcases eq_one_or_exists_add y.1 with h1 | ⟨u, v, huv⟩
  · exact (hy (Subtype.ext h1)).elim
  · exact (hp (huv ▸ y.2)).elim (fun hu ↦ ⟨⟨u, hu⟩, huv ▸ immChild_add_left u v⟩)
      (fun hv ↦ ⟨⟨v, hv⟩, huv ▸ immChild_add_right u v⟩)
/-- Chosen parent map on `p` sending each `y ≠ primeSetRoot` to an immediate summand in `p`. -/
noncomputable def primeSetParent {p : Set (FreeAddMagma Unit)}
    (hp : AddMagma.IsAddPrimeSet p) (hne : p.Nonempty) (y : p) : p := by
  classical exact if hy : y = primeSetRoot hp hne then primeSetRoot hp hne
    else Classical.choose (exists_immChild_mem_of_ne_root hp hy)
private theorem immChild_primeSetParent {p : Set (FreeAddMagma Unit)}
    {hp : AddMagma.IsAddPrimeSet p} {hne : p.Nonempty} {y : p} (hy : y ≠ primeSetRoot hp hne) :
    ImmChild y.1 (primeSetParent hp hne y).1 := by
  classical simp only [primeSetParent, hy, ↓reduceDIte]
  exact Classical.choose_spec (exists_immChild_mem_of_ne_root hp hy)
private theorem length_primeSetParent_lt {p : Set (FreeAddMagma Unit)}
    {hp : AddMagma.IsAddPrimeSet p} {hne : p.Nonempty} {y : p} (hy : y ≠ primeSetRoot hp hne) :
    (primeSetParent hp hne y).1.length < y.1.length :=
  length_lt_of_immChild (immChild_primeSetParent hy)
/-- Spanning tree $T_\mathfrak{p}$ on a nonempty additive prime set `p`. -/
noncomputable def primeSetTree {p : Set (FreeAddMagma Unit)} (hp : AddMagma.IsAddPrimeSet p)
    (hne : p.Nonempty) : SimpleGraph p where
  Adj u v := (u ≠ primeSetRoot hp hne ∧ primeSetParent hp hne u = v) ∨
    (v ≠ primeSetRoot hp hne ∧ primeSetParent hp hne v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨hu, heq⟩ | ⟨hu, heq⟩ <;>
      exact (length_primeSetParent_lt hu).ne (congrArg (fun z : p ↦ z.1.length) heq)⟩
private lemma exists_max_length_mem {W : Type*} (ℓ : W → ℕ) :
    ∀ {L : List W}, L ≠ [] → ∃ u ∈ L, ∀ z ∈ L, ℓ z ≤ ℓ u
  | [], h => (h rfl).elim
  | [a], _ => ⟨a, List.mem_singleton_self a, fun _ hz ↦ (List.mem_singleton.mp hz) ▸ le_rfl⟩
  | a :: b :: rest, _ => by
      obtain ⟨u, hu, hmax⟩ := exists_max_length_mem ℓ (List.cons_ne_nil b rest)
      by_cases hau : ℓ u ≤ ℓ a
      · refine ⟨a, List.mem_cons_self, fun z hz ↦ ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'; exacts [le_rfl, (hmax z hz').trans hau]
      · refine ⟨u, List.mem_cons_of_mem a hu, fun z hz ↦ ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'; exacts [by omega, hmax z hz']
private lemma eq_primeSetParent_of_adj_of_length_le {p : Set (FreeAddMagma Unit)}
    {hp : AddMagma.IsAddPrimeSet p} {hne : p.Nonempty} {u v : p}
    (hadj : (primeSetTree hp hne).Adj u v) (hle : v.1.length ≤ u.1.length) :
    primeSetParent hp hne u = v := by
  rcases hadj with ⟨_, rfl⟩ | ⟨hv, rfl⟩
  exacts [rfl, absurd hle (not_le_of_gt (length_primeSetParent_lt hv))]
private lemma exists_root_path_primeSetTree {p : Set (FreeAddMagma Unit)}
    (hp : AddMagma.IsAddPrimeSet p) (hne : p.Nonempty) :
    ∀ (n : ℕ) (u : p), u.1.length = n → ∃ q : (primeSetTree hp hne).Walk (primeSetRoot hp hne) u,
      q.IsPath ∧ (∀ z ∈ q.support, z.1.length ≤ u.1.length) ∧
        (u ≠ primeSetRoot hp hne → primeSetParent hp hne u ∈ q.support) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu; by_cases hur : u = primeSetRoot hp hne
    · subst hur; exact ⟨.nil, SimpleGraph.Walk.IsPath.nil, by simp, fun h ↦ (h rfl).elim⟩
    · have hlt : (primeSetParent hp hne u).1.length < n := hu ▸ length_primeSetParent_lt hur
      obtain ⟨q₀, hq₀_path, hq₀_len, _⟩ := ih _ hlt (primeSetParent hp hne u) rfl
      have hu_notMem : u ∉ q₀.support := fun hmem ↦ by have := hq₀_len u hmem; omega
      have hadj : (primeSetTree hp hne).Adj (primeSetParent hp hne u) u := Or.inr ⟨hur, rfl⟩
      refine ⟨q₀.concat hadj, hq₀_path.concat hu_notMem hadj, fun z hz ↦ ?_, fun _ ↦ ?_⟩
      · rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz₀ | rfl; exacts [(hq₀_len z hz₀).trans (hu ▸ hlt).le, le_rfl]
      · rw [SimpleGraph.Walk.support_concat, List.mem_append]; exact Or.inl q₀.end_mem_support
/-- `primeSetTree hp hne` is a tree on `p`. -/
theorem isTree_primeSetTree {p : Set (FreeAddMagma Unit)} (hp : AddMagma.IsAddPrimeSet p)
    (hne : p.Nonempty) : (primeSetTree hp hne).IsTree := by
  refine ⟨SimpleGraph.Connected.mk (nonempty := ⟨primeSetRoot hp hne⟩) fun u v ↦ by
    obtain ⟨qu, _, _, _⟩ := exists_root_path_primeSetTree hp hne u.1.length u rfl
    obtain ⟨qv, _, _, _⟩ := exists_root_path_primeSetTree hp hne v.1.length v rfl
    exact qu.reachable.symm.trans qv.reachable, fun w₀ c hc ↦ ?_⟩; classical
  obtain ⟨u, hu, hmax⟩ :=
    exists_max_length_mem (fun z : p ↦ z.1.length) (SimpleGraph.Walk.support_ne_nil c)
  let q : (primeSetTree hp hne).Walk u u := c.rotate u hu
  have hq : q.IsCycle := hc.rotate hu
  have hsnd_mem := (c.mem_support_rotate_iff u hu).mp (q.getVert_mem_support 1)
  have hpen_q : q.penultimate ∈ q.support := by
    rw [← SimpleGraph.Walk.snd_reverse, ← List.mem_reverse, ← SimpleGraph.Walk.support_reverse]
    exact q.reverse.getVert_mem_support 1
  have hsnd := eq_primeSetParent_of_adj_of_length_le (q.adj_snd hq.not_nil) (hmax q.snd hsnd_mem)
  have hpen := eq_primeSetParent_of_adj_of_length_le (q.adj_penultimate hq.not_nil).symm
    (hmax q.penultimate ((c.mem_support_rotate_iff u hu).mp hpen_q))
  exact hq.snd_ne_penultimate (hsnd.symm.trans hpen)
/-- Every child step `x → y` in `primeSetTree hp hne` reverses `ImmChild y.1 x.1`. -/
theorem immChild_of_isChild_primeSetTree {p : Set (FreeAddMagma Unit)}
    {hp : AddMagma.IsAddPrimeSet p} {hne : p.Nonempty} {x y : p}
    (hxy : (isTree_primeSetTree hp hne).IsChild (primeSetRoot hp hne) x y) : ImmChild y.1 x.1 := by
  have hy : y ≠ primeSetRoot hp hne := hxy.ne_root
  obtain ⟨q, hq_path, _, hpar_mem⟩ := exists_root_path_primeSetTree hp hne y.1.length y rfl
  have hq_eq := (isTree_primeSetTree hp hne).uniquePath_eq_of_isPath hq_path
  have hanc : (isTree_primeSetTree hp hne).IsAncestor (primeSetRoot hp hne)
      (primeSetParent hp hne y) y := by
    rw [(isTree_primeSetTree hp hne).isAncestor_def, ← hq_eq]; exact hpar_mem hy
  rw [hxy.unique_parent ⟨Or.inr ⟨hy, rfl⟩, hanc⟩]; exact immChild_primeSetParent hy
/-- Every nonempty additive prime set `p` lies in `rootedTreeFamily (isTree_primeSetTree hp hne)
(primeSetRoot hp hne)`. -/
theorem mem_rootedTreeFamily_primeSetTree {p : Set (FreeAddMagma Unit)}
    (hp : AddMagma.IsAddPrimeSet p) (hne : p.Nonempty) :
    p ∈ rootedTreeFamily (isTree_primeSetTree hp hne) (primeSetRoot hp hne) :=
  ⟨Subtype.val, rfl, fun _ _ h ↦ immChild_iff_exists_pmAdd.mp (immChild_of_isChild_primeSetTree h),
    Subtype.range_coe.symm⟩
/-- Every set `p ∈ rootedTreeFamily hT r` contains `1`. -/
theorem one_mem_of_mem_rootedTreeFamily {V : Type*} {T : SimpleGraph V} {hT : T.IsTree} {r : V}
    {p : Set (FreeAddMagma Unit)} (hp : p ∈ rootedTreeFamily hT r) :
    (1 : FreeAddMagma Unit) ∈ p := let ⟨_, hφr, _, h⟩ := hp; h ▸ ⟨r, hφr⟩
/-- Every set `p ∈ rootedTreeFamily hT r` is nonempty. -/
theorem nonempty_of_mem_rootedTreeFamily {V : Type*} {T : SimpleGraph V} {hT : T.IsTree} {r : V}
    {p : Set (FreeAddMagma Unit)} (hp : p ∈ rootedTreeFamily hT r) : p.Nonempty :=
  ⟨1, one_mem_of_mem_rootedTreeFamily hp⟩
/-- Every `p ∈ rootedTreeFamily hT r` is an additive prime set in `FreeAddMagma Unit`. -/
theorem isAddPrimeSet_of_mem_rootedTreeFamily {V : Type*} {T : SimpleGraph V} {hT : T.IsTree}
    {r : V} {p : Set (FreeAddMagma Unit)} (hp : p ∈ rootedTreeFamily hT r) :
    AddMagma.IsAddPrimeSet p := by
  obtain ⟨φ, hφr, hφc, rfl⟩ := hp; rintro x y ⟨w, hw⟩
  have hw_ne : w ≠ r := fun hwr ↦ add_ne_one x y (hw.symm.trans (hwr ▸ hφr))
  obtain ⟨a, s, hs⟩ := hφc (hT.isChild_treeParent hw_ne); rw [hs] at hw; cases s
  · obtain ⟨rfl, rfl⟩ := add_inj.mp hw.symm; exact Or.inl ⟨hT.treeParent r w, rfl⟩
  · obtain ⟨rfl, rfl⟩ := add_inj.mp hw.symm; exact Or.inr ⟨hT.treeParent r w, rfl⟩
/-- On a finite vertex type `V`, every `p ∈ rootedTreeFamily hT r` is finite. -/
theorem finite_of_mem_rootedTreeFamily {V : Type*} [Finite V] {T : SimpleGraph V}
    {hT : T.IsTree} {r : V} {p : Set (FreeAddMagma Unit)} (hp : p ∈ rootedTreeFamily hT r) :
    p.Finite := let ⟨φ, _, _, h⟩ := hp; h ▸ Set.finite_range φ
/-- On a finite vertex type `V`, every `p ∈ rootedTreeFamily hT r` has `p.ncard ≤ Nat.card V`. -/
theorem ncard_le_card_of_mem_rootedTreeFamily {V : Type*} [Finite V] {T : SimpleGraph V}
    {hT : T.IsTree} {r : V} {p : Set (FreeAddMagma Unit)} (hp : p ∈ rootedTreeFamily hT r) :
    p.ncard ≤ Nat.card V := by
  obtain ⟨φ, _, _, rfl⟩ := hp
  rw [← Set.image_univ, ← Set.ncard_univ V]; exact Set.ncard_image_le Set.finite_univ

/-- Any map `φ : V → FreeAddMagma Unit` sending child edges to `pmAdd` steps is strictly
order-preserving along strict ancestor relations `hT.IsAncestor r u v` (`u ≠ v`). -/
theorem lt_of_isAncestor_ne_of_isChild_pmAdd {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) {φ : V → FreeAddMagma Unit}
    (hφc : ∀ ⦃x y : V⦄, hT.IsChild r x y → ∃ a s, φ y = pmAdd s a (φ x)) :
    ∀ {u v : V}, hT.IsAncestor r u v → u ≠ v → φ u < φ v := by
  suffices ∀ (n : ℕ) {u v : V}, T.vertexLength r v = n → hT.IsAncestor r u v → u ≠ v → φ u < φ v
    from fun {_ v} huv hne ↦ this (T.vertexLength r v) rfl huv hne
  intro n; induction n with
  | zero =>
    intro u v hv huv hne; rw [hT.vertexLength_eq_zero_iff.mp hv] at huv hne
    exact (hne (hT.isAncestor_root_iff.mp huv)).elim
  | succ m ih =>
    intro u v hv huv hne
    have hv_ne : v ≠ r := by rintro rfl; rw [SimpleGraph.vertexLength_self] at hv; omega
    obtain ⟨a, s, hstep⟩ := hφc (hT.isChild_treeParent hv_ne)
    have hlt_par : φ (hT.treeParent r v) < φ v := hstep ▸ lt_pmAdd_right s a _
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hv_ne).mp huv with rfl | hanc
    · exact (hne rfl).elim
    · by_cases hup : u = hT.treeParent r v
      · exact hup ▸ hlt_par
      · have hlen_par : T.vertexLength r (hT.treeParent r v) = m := by
          have := hT.vertexLength_treeParent_add_one hv_ne; omega
        exact (ih hlen_par hanc hup).trans hlt_par
/-- Any map `φ : V → FreeAddMagma Unit` sending child edges to `pmAdd` steps is monotone from
`hT.IsAncestor r` to `(· ≤ ·)`. -/
theorem le_of_isAncestor_of_isChild_pmAdd {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) {φ : V → FreeAddMagma Unit}
    (hφc : ∀ ⦃x y : V⦄, hT.IsChild r x y → ∃ a s, φ y = pmAdd s a (φ x))
    {u v : V} (huv : hT.IsAncestor r u v) : φ u ≤ φ v := by
  by_cases hne : u = v
  exacts [hne ▸ le_rfl, (lt_of_isAncestor_ne_of_isChild_pmAdd hT r hφc huv hne).le]

/-- Restricting a `rootedTreeFamily` witness `φ` away from a non-root leaf `v ≠ r` yields a member
of `rootedTreeFamily` on the pruned tree (equal to `Set.range φ \ {φ v}` when `φ` is injective). -/
theorem range_comp_subtype_mem_rootedTreeFamily_of_isLeaf {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {r v : V} (hv : v ≠ r) (hleaf : hT.IsLeaf r v)
    {φ : V → FreeAddMagma Unit} (hφr : φ r = 1)
    (hφc : ∀ ⦃x y : V⦄, hT.IsChild r x y → ∃ a s, φ y = pmAdd s a (φ x)) :
    let hT' := SimpleGraph.IsTree.isTree_induce_ne_of_isLeaf hT hv hleaf
    Set.range (φ ∘ (Subtype.val : {u : V | u ≠ v} → V)) ∈ rootedTreeFamily hT' ⟨r, hv.symm⟩ ∧
      AddMagma.IsAddPrimeSet (Set.range (φ ∘ (Subtype.val : {u : V | u ≠ v} → V))) ∧
      (Function.Injective φ →
        Set.range (φ ∘ (Subtype.val : {u : V | u ≠ v} → V)) = Set.range φ \ {φ v}) := by
  dsimp only
  have hmem : Set.range (φ ∘ (Subtype.val : {u : V | u ≠ v} → V)) ∈
      rootedTreeFamily (SimpleGraph.IsTree.isTree_induce_ne_of_isLeaf hT hv hleaf) ⟨r, hv.symm⟩ :=
    ⟨φ ∘ Subtype.val, hφr, fun _ _ hxy ↦
      hφc ((SimpleGraph.IsTree.isChild_induce_ne_of_isLeaf_iff hT hv hleaf).mp hxy), rfl⟩
  refine ⟨hmem, isAddPrimeSet_of_mem_rootedTreeFamily hmem, fun hinj ↦ ?_⟩
  ext z; simp only [Set.mem_range, Function.comp_apply, Subtype.exists, Set.mem_ofPred_eq,
    Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨fun ⟨u, huv, huz⟩ ↦ ⟨⟨u, huz⟩, fun heq ↦ huv (hinj (huz.trans heq))⟩,
    fun ⟨⟨u, huz⟩, hne⟩ ↦ ⟨u, fun huv ↦ hne (huz.symm.trans (congrArg φ huv)), huz⟩⟩
/-- On a finite vertex type `V`, any `φ : V → FreeAddMagma Unit` with `(Set.range φ).ncard =
Nat.card V` is injective. -/
theorem injective_of_range_ncard_eq_card {V : Type*} [Finite V] {φ : V → FreeAddMagma Unit}
    (hcard : (Set.range φ).ncard = Nat.card V) : Function.Injective φ := by
  rw [← Set.image_univ, ← Set.ncard_univ V] at hcard
  exact Set.injOn_univ.mp (Set.injOn_of_ncard_image_eq hcard Set.finite_univ)

/-- Nonempty finite `p ⊆ FreeAddMagma Unit` is prime iff `p ∈ rootedTreeFamily hT r` for some
finite rooted tree `(T, r)` with `Nat.card V = p.ncard`. -/
theorem isAddPrimeSet_iff_exists_rootedTreeFamily {p : Set (FreeAddMagma Unit)}
    (hne : p.Nonempty) (hfin : p.Finite) :
    AddMagma.IsAddPrimeSet p ↔ ∃ (V : Type) (T : SimpleGraph V) (hT : T.IsTree) (r : V),
      Finite V ∧ Nat.card V = p.ncard ∧ p ∈ rootedTreeFamily hT r :=
  ⟨fun hp ↦ ⟨p, primeSetTree hp hne, isTree_primeSetTree hp hne, primeSetRoot hp hne,
      hfin.to_subtype, Nat.card_coe_set_eq p, mem_rootedTreeFamily_primeSetTree hp hne⟩,
    fun ⟨_, _, _, _, _, _, hmem⟩ ↦ isAddPrimeSet_of_mem_rootedTreeFamily hmem⟩
/-- Concrete `Fin p.ncard` rooted-tree characterization of nonempty finite additive prime sets. -/
theorem isAddPrimeSet_iff_exists_fin_rootedTreeFamily {p : Set (FreeAddMagma Unit)}
    (hne : p.Nonempty) (hfin : p.Finite) : AddMagma.IsAddPrimeSet p ↔
      ∃ (T : SimpleGraph (Fin p.ncard)) (hT : T.IsTree) (r : Fin p.ncard),
        p ∈ rootedTreeFamily hT r := by
  refine ⟨fun hp ↦ ?_, fun ⟨_, _, _, hmem⟩ ↦ isAddPrimeSet_of_mem_rootedTreeFamily hmem⟩
  have : Finite p := hfin.to_subtype
  let e : p ≃ Fin p.ncard := Finite.equivFinOfCardEq (Nat.card_coe_set_eq p)
  let T₀ := primeSetTree hp hne; let hT₀ := isTree_primeSetTree hp hne
  let r₀ := primeSetRoot hp hne; let T : SimpleGraph (Fin p.ncard) := T₀.comap e.symm
  let iso : T₀ ≃g T := ⟨e, fun {_ _} ↦ by simp [T]⟩
  let riso : SimpleGraph.TreeRootedIso hT₀ r₀ (iso.isTree_iff.mp hT₀) (e r₀) := ⟨iso, rfl⟩
  exact ⟨T, iso.isTree_iff.mp hT₀, e r₀,
    rootedTreeFamily_eq_of_rootedTreeIso riso ▸ mem_rootedTreeFamily_primeSetTree hp hne⟩
/-- Boundary witness at `p = ∅`: `∅` is a finite additive prime set, yet belongs to
`rootedTreeFamily hT r` for no rooted tree `(T, r)`. -/
theorem isAddPrimeSet_empty_and_not_exists_rootedTreeFamily :
    AddMagma.IsAddPrimeSet (∅ : Set (FreeAddMagma Unit)) ∧
      (∅ : Set (FreeAddMagma Unit)).Finite ∧
      ¬ ∃ (V : Type) (T : SimpleGraph V) (hT : T.IsTree) (r : V),
        (∅ : Set (FreeAddMagma Unit)) ∈ rootedTreeFamily hT r :=
  ⟨AddMagma.isAddPrimeSet_empty, Set.finite_empty,
    fun ⟨_, _, _, _, hmem⟩ ↦ Set.not_nonempty_empty (nonempty_of_mem_rootedTreeFamily hmem)⟩

end SpanningArborescenceAndCharacterization
end FreeAddMagma

end Papers.arxiv_2407_17692
