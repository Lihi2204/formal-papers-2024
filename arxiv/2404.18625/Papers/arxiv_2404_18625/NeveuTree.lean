module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théodore Cherrière, "Towards topology
   optimization of a hybrid-excited machine using recursive material interpolation",
   arXiv:2404.18625, https://arxiv.org/abs/2404.18625. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Probability.BranchingProcess.UlamHarrisTree

/-!
# Neveu Rooted Trees and Product Interpolation Domains (`arXiv:2404.18625`)

This module formalizes the tree-indexed domain structure and disassociated projected-gradient
geometry of Théodore Cherrière's preprint on recursive multimaterial topology optimization
(`Cherriere_SCEE24.tex`, Sections 1–2, lines 126–157):

1. **Neveu rooted trees**: finite prefix-closed sets `IsNeveuTree` on `List ℕ+`, child finsets
   `neveuChildren`, leaves `neveuLeaves`, internal nodes `neveuInternalNodes`, leaf/internal
   partition, height-bounded well-founded induction `neveuInduction`, and leaf reachability.
2. **Ulam–Harris subtree bridge**: canonical shift equivalence `ulamHarrisListEquiv` between
   `List ℕ+` and `List ℕ`, offspring count configurations `neveuOffspringConfig`, and embedding
   into `ProbabilityTheory.IsRootedUlamHarrisSubtree` and `ProbabilityTheory.ulamHarrisAliveSet`.
3. **Disassociated product domains & projected gradient criticality**: hierarchical feasible set
   `neveuDomain` on `PiLp 2` over `neveuInternalNodes T`, canonical extension `expandNeveuVars`,
   and nodewise factorization of Hilbert metric projection (`metricProj_neveuDomain`), projected
   negative gradient (`projectedGradient_neveuDomain`), and four-way first-order criticality
   (`neveuDomain_criticality_tfae`) via `Optimization.criticality_tfae`.

## Main declarations

- `Papers.arxiv_2404_18625.IsNeveuTree`, `Papers.arxiv_2404_18625.neveuChildren`,
  `Papers.arxiv_2404_18625.neveuLeaves`, `Papers.arxiv_2404_18625.neveuInternalNodes`,
  `Papers.arxiv_2404_18625.neveuInduction`: finite Neveu trees, leaf/internal partition, and
  well-founded tree induction.
- `Papers.arxiv_2404_18625.toUlamHarrisList`, `Papers.arxiv_2404_18625.fromUlamHarrisList`,
  `Papers.arxiv_2404_18625.ulamHarrisListEquiv`,
  `Papers.arxiv_2404_18625.isRootedUlamHarrisSubtree_image_toUlamHarrisList`,
  `Papers.arxiv_2404_18625.isRootedUlamHarrisSubtree_image_toUlamHarrisList_aliveSet`:
  Ulam–Harris subtree bridge.
- `Papers.arxiv_2404_18625.neveuDomain`, `Papers.arxiv_2404_18625.expandNeveuVars`,
  `Papers.arxiv_2404_18625.metricProj_neveuDomain`,
  `Papers.arxiv_2404_18625.projectedGradient_neveuDomain`,
  `Papers.arxiv_2404_18625.neveuDomain_criticality_tfae`:
  nodewise factorization of projection, projected gradient, and first-order stationarity.

## Source correspondence

- Section 1 (`Cherriere_SCEE24.tex`, lines 126–131): projected
  gradient criticality on hierarchical feasible domains via `neveuDomain_criticality_tfae`.
- Section 2 (`Cherriere_SCEE24.tex`, lines 144–156): rooted tree $\mathcal{T}$ in Neveu's
  notation, child sets
  $\mathcal{C}(l) = \{[l, n] \mid n \in \mathbb{N}^*, [l, n] \in \mathcal{T}\}$, and nodewise
  reduction of projection onto $\mathcal{D} = \prod_l \mathcal{D}_l$ (`neveuDomain`,
  `metricProj_neveuDomain`).

## Formalization Notes

None in this module (see `Papers.arxiv_2404_18625.RecursiveInterp`,
`Papers.arxiv_2404_18625.AlgoSensitivity`, and `README.md#formalization-notes` for the
Algorithm 1 line 181 statement discrepancy).
-/

public section

open scoped Topology InnerProductSpace

namespace Papers.arxiv_2404_18625

open Finset

/-! ### 1. Neveu rooted trees and Ulam–Harris bridge -/

section NeveuTrees

/-- A finite rooted Neveu tree $\mathcal{T} \subset \mathrm{List}\;\mathbb{N}^*$ is a nonempty
finite set of positive-integer words containing the root $[]$ and closed under prefixes. -/
@[expose]
def IsNeveuTree (T : Finset (List ℕ+)) : Prop :=
  [] ∈ T ∧ ∀ ⦃u v : List ℕ+⦄, u <+: v → v ∈ T → u ∈ T

/-- Definitional unfolding of `IsNeveuTree`. -/
theorem isNeveuTree_def (T : Finset (List ℕ+)) :
    IsNeveuTree T ↔ [] ∈ T ∧ ∀ ⦃u v : List ℕ+⦄, u <+: v → v ∈ T → u ∈ T := Iff.rfl

/-- Characterization of `IsNeveuTree`. -/
@[simp, grind =]
theorem isNeveuTree_iff {T : Finset (List ℕ+)} :
    IsNeveuTree T ↔ [] ∈ T ∧ ∀ ⦃u v : List ℕ+⦄, u <+: v → v ∈ T → u ∈ T := Iff.rfl

theorem IsNeveuTree.nil_mem {T : Finset (List ℕ+)} (hT : IsNeveuTree T) : [] ∈ T :=
  hT.1

theorem IsNeveuTree.prefix_mem {T : Finset (List ℕ+)} (hT : IsNeveuTree T) {u v : List ℕ+}
    (huv : u <+: v) (hv : v ∈ T) : u ∈ T :=
  hT.2 huv hv

theorem IsNeveuTree.nonempty {T : Finset (List ℕ+)} (hT : IsNeveuTree T) : T.Nonempty :=
  ⟨[], hT.1⟩

theorem IsNeveuTree.dropLast_mem {T : Finset (List ℕ+)} (hT : IsNeveuTree T) {u : List ℕ+}
    (hu : u ∈ T) : u.dropLast ∈ T :=
  hT.prefix_mem (List.dropLast_prefix u) hu

private lemma exists_eq_append_singleton_pnat_iff {l u : List ℕ+} :
    (∃ n : ℕ+, u = l ++ [n]) ↔ u ≠ [] ∧ u.dropLast = l := by
  refine ⟨fun ⟨n, hu⟩ ↦ hu ▸ ⟨by simp, by simp⟩, ?_⟩
  rintro ⟨hu, rfl⟩
  exact ⟨u.getLast hu, (List.dropLast_append_getLast hu).symm⟩

/-- The finite set of children $\mathcal{C}(l) = \{[l, n] \mid n \in \mathbb{N}^*,
[l, n] \in \mathcal{T}\}$ of a node $l$ in $\mathcal{T}$. -/
@[expose]
def neveuChildren (T : Finset (List ℕ+)) (l : List ℕ+) : Finset (List ℕ+) :=
  T.filter (fun u ↦ u ≠ [] ∧ u.dropLast = l)

/-- Definitional unfolding of `neveuChildren`. -/
theorem neveuChildren_def (T : Finset (List ℕ+)) (l : List ℕ+) :
    neveuChildren T l = T.filter (fun u ↦ u ≠ [] ∧ u.dropLast = l) := rfl

/-- Membership characterization for `neveuChildren`. -/
@[simp, grind =]
theorem mem_neveuChildren_iff {T : Finset (List ℕ+)} {l u : List ℕ+} :
    u ∈ neveuChildren T l ↔ u ∈ T ∧ ∃ n : ℕ+, u = l ++ [n] := by
  rw [neveuChildren_def, mem_filter, exists_eq_append_singleton_pnat_iff]

/-- Equivalence of `neveuChildren` with filtering by `∃ n : ℕ+, u = l ++ [n]`
for any decidable predicate instance. -/
theorem neveuChildren_eq_filter (T : Finset (List ℕ+)) (l : List ℕ+)
    [DecidablePred (fun u ↦ ∃ n : ℕ+, u = l ++ [n])] :
    neveuChildren T l = T.filter (fun u ↦ ∃ n : ℕ+, u = l ++ [n]) := by
  ext u
  rw [mem_neveuChildren_iff, mem_filter]

/-- Every child of $l$ in $\mathcal{T}$ belongs to $\mathcal{T}$. -/
theorem neveuChildren_subset (T : Finset (List ℕ+)) (l : List ℕ+) :
    neveuChildren T l ⊆ T :=
  filter_subset _ T

/-- Every child of $l$ has length $|l| + 1$. -/
theorem length_mem_neveuChildren {T : Finset (List ℕ+)} {l u : List ℕ+}
    (hu : u ∈ neveuChildren T l) : u.length = l.length + 1 := by
  rcases mem_neveuChildren_iff.mp hu with ⟨_, n, rfl⟩
  simp

/-- Any node $l$ is a prefix of each of its children. -/
theorem prefix_of_mem_neveuChildren {T : Finset (List ℕ+)} {l u : List ℕ+}
    (hu : u ∈ neveuChildren T l) : l <+: u := by
  rcases mem_neveuChildren_iff.mp hu with ⟨_, n, rfl⟩
  exact ⟨[n], rfl⟩

/-- No node is a child of itself. -/
theorem ne_of_mem_neveuChildren {T : Finset (List ℕ+)} {l u : List ℕ+}
    (hu : u ∈ neveuChildren T l) : u ≠ l := by
  intro heq
  have hlen := length_mem_neveuChildren hu
  rw [heq] at hlen
  omega

/-- No child of $l$ can be a prefix of $l$. -/
theorem not_prefix_of_mem_neveuChildren {T : Finset (List ℕ+)} {l u : List ℕ+}
    (hu : u ∈ neveuChildren T l) : ¬ u <+: l := by
  intro hpref
  have hle := hpref.length_le
  have hlen := length_mem_neveuChildren hu
  omega

/-- Distinct nodes have disjoint child finsets. -/
theorem neveuChildren_disjoint_of_ne (T : Finset (List ℕ+)) {l₁ l₂ : List ℕ+} (hne : l₁ ≠ l₂) :
    Disjoint (neveuChildren T l₁) (neveuChildren T l₂) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  rcases mem_neveuChildren_iff.mp hu₁ with ⟨_, n₁, rfl⟩
  rcases mem_neveuChildren_iff.mp hu₂ with ⟨_, n₂, h₂⟩
  have hdl := congrArg List.dropLast h₂
  simp only [List.dropLast_concat] at hdl
  exact hne hdl

/-- In a Neveu tree, any node with at least one child belongs to $\mathcal{T}$. -/
theorem mem_of_nonempty_neveuChildren {T : Finset (List ℕ+)} (hT : IsNeveuTree T)
    {l : List ℕ+} (hne : (neveuChildren T l).Nonempty) : l ∈ T := by
  obtain ⟨u, hu⟩ := hne
  exact hT.prefix_mem (prefix_of_mem_neveuChildren hu) (neveuChildren_subset T l hu)

/-- The finite set of leaves of $\mathcal{T}$: nodes in $\mathcal{T}$ with no children. -/
@[expose]
def neveuLeaves (T : Finset (List ℕ+)) : Finset (List ℕ+) :=
  T.filter (fun l ↦ neveuChildren T l = ∅)

/-- Definitional unfolding of `neveuLeaves`. -/
theorem neveuLeaves_def (T : Finset (List ℕ+)) :
    neveuLeaves T = T.filter (fun l ↦ neveuChildren T l = ∅) := rfl

/-- Membership characterization for `neveuLeaves`. -/
@[simp, grind =]
theorem mem_neveuLeaves_iff {T : Finset (List ℕ+)} {l : List ℕ+} :
    l ∈ neveuLeaves T ↔ l ∈ T ∧ neveuChildren T l = ∅ := by
  rw [neveuLeaves_def, mem_filter]

/-- Every leaf of $\mathcal{T}$ belongs to $\mathcal{T}$. -/
theorem neveuLeaves_subset (T : Finset (List ℕ+)) : neveuLeaves T ⊆ T :=
  filter_subset _ T

/-- The finite set of internal nodes of $\mathcal{T}$: nodes in $\mathcal{T}$ with at least one
child. -/
@[expose]
def neveuInternalNodes (T : Finset (List ℕ+)) : Finset (List ℕ+) :=
  T.filter (fun l ↦ (neveuChildren T l).Nonempty)

/-- Definitional unfolding of `neveuInternalNodes`. -/
theorem neveuInternalNodes_def (T : Finset (List ℕ+)) :
    neveuInternalNodes T = T.filter (fun l ↦ (neveuChildren T l).Nonempty) := rfl

/-- Membership characterization for `neveuInternalNodes`. -/
@[simp, grind =]
theorem mem_neveuInternalNodes_iff {T : Finset (List ℕ+)} {l : List ℕ+} :
    l ∈ neveuInternalNodes T ↔ l ∈ T ∧ (neveuChildren T l).Nonempty := by
  rw [neveuInternalNodes_def, mem_filter]

/-- Every internal node of $\mathcal{T}$ belongs to $\mathcal{T}$. -/
theorem neveuInternalNodes_subset (T : Finset (List ℕ+)) : neveuInternalNodes T ⊆ T :=
  filter_subset _ T

/-- In a Neveu tree, any node with at least one child is an internal node. -/
theorem mem_neveuInternalNodes_of_nonempty {T : Finset (List ℕ+)} (hT : IsNeveuTree T)
    {l : List ℕ+} (hne : (neveuChildren T l).Nonempty) : l ∈ neveuInternalNodes T :=
  mem_neveuInternalNodes_iff.mpr ⟨mem_of_nonempty_neveuChildren hT hne, hne⟩

/-- Internal nodes and leaves of $\mathcal{T}$ are disjoint. -/
theorem disjoint_neveuInternalNodes_neveuLeaves (T : Finset (List ℕ+)) :
    Disjoint (neveuInternalNodes T) (neveuLeaves T) := by
  rw [Finset.disjoint_left]
  intro l h₁ h₂
  rcases mem_neveuInternalNodes_iff.mp h₁ with ⟨_, hne⟩
  rcases mem_neveuLeaves_iff.mp h₂ with ⟨_, hempty⟩
  rw [hempty] at hne
  exact Finset.not_nonempty_empty hne

/-- Internal nodes and leaves partition $\mathcal{T}$. -/
@[simp, grind =]
theorem neveuInternalNodes_union_neveuLeaves (T : Finset (List ℕ+)) :
    neveuInternalNodes T ∪ neveuLeaves T = T := by
  ext l
  simp only [mem_union, mem_neveuInternalNodes_iff, mem_neveuLeaves_iff,
    Finset.nonempty_iff_ne_empty]
  tauto

/-- Every element of $\mathcal{T}$ is either an internal node or a leaf. -/
theorem mem_neveuInternalNodes_or_neveuLeaves {T : Finset (List ℕ+)} {l : List ℕ+}
    (hl : l ∈ T) : l ∈ neveuInternalNodes T ∨ l ∈ neveuLeaves T := by
  rw [← neveuInternalNodes_union_neveuLeaves T, mem_union] at hl
  exact hl

/-- Maximum word length among nodes of a finite set $\mathcal{T}$. -/
@[expose]
def maxNodeLength (T : Finset (List ℕ+)) : ℕ :=
  T.sup List.length

/-- Definitional unfolding of `maxNodeLength`. -/
theorem maxNodeLength_def (T : Finset (List ℕ+)) : maxNodeLength T = T.sup List.length := rfl

/-- Every word in $\mathcal{T}$ has length at most `maxNodeLength T`. -/
theorem length_le_maxNodeLength {T : Finset (List ℕ+)} {u : List ℕ+} (hu : u ∈ T) :
    u.length ≤ maxNodeLength T :=
  Finset.le_sup hu

/-- Every node with at least one child in $\mathcal{T}$ has length strictly less than
`maxNodeLength T`. -/
theorem length_lt_maxNodeLength_of_nonempty {T : Finset (List ℕ+)} {l : List ℕ+}
    (hne : (neveuChildren T l).Nonempty) : l.length < maxNodeLength T := by
  obtain ⟨u, hu⟩ := hne
  have hle : u.length ≤ maxNodeLength T := length_le_maxNodeLength (neveuChildren_subset T l hu)
  have hlen : u.length = l.length + 1 := length_mem_neveuChildren hu
  omega

/-- The child relation `i ∈ neveuChildren T l` is well-founded on `List ℕ+`. -/
theorem wellFounded_neveuChildRelation (T : Finset (List ℕ+)) :
    WellFounded (fun i l : List ℕ+ ↦ i ∈ neveuChildren T l) := by
  refine Subrelation.wf (r := InvImage (· < ·) (fun l : List ℕ+ ↦ maxNodeLength T + 1 - l.length))
    ?_ (InvImage.wf _ Nat.lt_wfRel.wf)
  intro i l hi
  have hle : i.length ≤ maxNodeLength T := length_le_maxNodeLength (neveuChildren_subset T l hi)
  have hlen : i.length = l.length + 1 := length_mem_neveuChildren hi
  change maxNodeLength T + 1 - i.length < maxNodeLength T + 1 - l.length
  omega

/-- Bottom-up induction principle over `neveuChildren T`: to prove `P l`, it suffices to prove
`P l` assuming `P i` for every child `i ∈ neveuChildren T l`. -/
theorem neveuInduction {P : List ℕ+ → Prop} (T : Finset (List ℕ+))
    (hstep : ∀ l, (∀ i ∈ neveuChildren T l, P i) → P l) (l : List ℕ+) : P l :=
  (wellFounded_neveuChildRelation T).induction l hstep

/-- Every node in $\mathcal{T}$ is a prefix of at least one leaf of $\mathcal{T}$. -/
theorem exists_leaf_prefix_of_mem {T : Finset (List ℕ+)} {l : List ℕ+}
    (hl : l ∈ T) : ∃ L ∈ neveuLeaves T, l <+: L := by
  induction l using neveuInduction T with
  | hstep l ih =>
    by_cases hne : (neveuChildren T l).Nonempty
    · obtain ⟨i, hi⟩ := hne
      obtain ⟨L, hL, hiL⟩ := ih i hi (neveuChildren_subset T l hi)
      exact ⟨L, hL, (prefix_of_mem_neveuChildren hi).trans hiL⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨l, mem_neveuLeaves_iff.mpr ⟨hl, hne⟩, List.prefix_refl l⟩

/-- Every finite Neveu tree has at least one leaf. -/
theorem nonempty_neveuLeaves_of_isNeveuTree {T : Finset (List ℕ+)} (hT : IsNeveuTree T) :
    (neveuLeaves T).Nonempty := by
  obtain ⟨L, hL, _⟩ := exists_leaf_prefix_of_mem hT.nil_mem
  exact ⟨L, hL⟩

/-- Canonical shift map from positive-integer Neveu words `List ℕ+` to zero-indexed Ulam–Harris
words `List ℕ`, sending $n \mapsto n - 1$. -/
@[expose]
def toUlamHarrisList : List ℕ+ → List ℕ :=
  List.map PNat.natPred

/-- Definitional unfolding of `toUlamHarrisList`. -/
theorem toUlamHarrisList_def : toUlamHarrisList = List.map PNat.natPred := rfl

/-- Canonical inverse map from Ulam–Harris words `List ℕ` to Neveu words `List ℕ+`, sending
$k \mapsto k + 1$. -/
@[expose]
def fromUlamHarrisList : List ℕ → List ℕ+ :=
  List.map Nat.succPNat

/-- Definitional unfolding of `fromUlamHarrisList`. -/
theorem fromUlamHarrisList_def : fromUlamHarrisList = List.map Nat.succPNat := rfl

@[simp, grind =]
theorem toUlamHarrisList_nil : toUlamHarrisList [] = [] := rfl

@[simp, grind =]
theorem toUlamHarrisList_cons (n : ℕ+) (l : List ℕ+) :
    toUlamHarrisList (n :: l) = n.natPred :: toUlamHarrisList l := rfl

@[simp, grind =]
theorem toUlamHarrisList_append (u v : List ℕ+) :
    toUlamHarrisList (u ++ v) = toUlamHarrisList u ++ toUlamHarrisList v :=
  List.map_append

@[simp, grind =]
theorem length_toUlamHarrisList (u : List ℕ+) : (toUlamHarrisList u).length = u.length :=
  List.length_map _

@[simp, grind =]
theorem fromUlamHarrisList_nil : fromUlamHarrisList [] = [] := rfl

@[simp, grind =]
theorem fromUlamHarrisList_append (u v : List ℕ) :
    fromUlamHarrisList (u ++ v) = fromUlamHarrisList u ++ fromUlamHarrisList v :=
  List.map_append

@[simp, grind =]
theorem fromUlamHarrisList_toUlamHarrisList (u : List ℕ+) :
    fromUlamHarrisList (toUlamHarrisList u) = u := by
  rw [fromUlamHarrisList_def, toUlamHarrisList_def, List.map_map]
  simp [Function.comp_def]

@[simp, grind =]
theorem toUlamHarrisList_fromUlamHarrisList (u : List ℕ) :
    toUlamHarrisList (fromUlamHarrisList u) = u := by
  rw [toUlamHarrisList_def, fromUlamHarrisList_def, List.map_map]
  simp [Function.comp_def]

/-- Equivalence between Neveu words `List ℕ+` and Ulam–Harris words `List ℕ`. -/
@[expose]
def ulamHarrisListEquiv : List ℕ+ ≃ List ℕ where
  toFun := toUlamHarrisList
  invFun := fromUlamHarrisList
  left_inv := fromUlamHarrisList_toUlamHarrisList
  right_inv := toUlamHarrisList_fromUlamHarrisList

/-- `toUlamHarrisList` is injective. -/
theorem toUlamHarrisList_injective : Function.Injective toUlamHarrisList :=
  ulamHarrisListEquiv.injective

/-- Prefix ordering is preserved and reflected by `toUlamHarrisList`. -/
@[simp, grind =]
theorem toUlamHarrisList_prefix_iff {u v : List ℕ+} :
    toUlamHarrisList u <+: toUlamHarrisList v ↔ u <+: v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map _⟩
  have hmap := h.map Nat.succPNat
  simpa [← fromUlamHarrisList_def] using hmap

/-- The offspring count configuration $\omega_{\mathcal{T}} : \mathrm{List}\;\mathbb{N} \to
\mathbb{N}$ associated with a finite Neveu tree $\mathcal{T}$. -/
@[expose]
def neveuOffspringConfig (T : Finset (List ℕ+)) : List ℕ → ℕ :=
  fun u ↦ (neveuChildren T (fromUlamHarrisList u)).card

/-- Definitional unfolding of `neveuOffspringConfig`. -/
theorem neveuOffspringConfig_def (T : Finset (List ℕ+)) :
    neveuOffspringConfig T = fun u ↦ (neveuChildren T (fromUlamHarrisList u)).card := rfl

@[simp, grind =]
theorem neveuOffspringConfig_toUlamHarrisList (T : Finset (List ℕ+)) (l : List ℕ+) :
    neveuOffspringConfig T (toUlamHarrisList l) = (neveuChildren T l).card := by
  simp [neveuOffspringConfig_def]

/-- Every finite Neveu tree $\mathcal{T}$ embeds via `toUlamHarrisList` as a
`ProbabilityTheory.IsRootedUlamHarrisSubtree` of `Set.univ`. -/
theorem isRootedUlamHarrisSubtree_image_toUlamHarrisList {T : Finset (List ℕ+)}
    (hT : IsNeveuTree T) :
    ProbabilityTheory.IsRootedUlamHarrisSubtree
      (↑(T.image toUlamHarrisList) : Set (List ℕ)) Set.univ := by
  refine ⟨?_, Set.subset_univ _, ?_⟩
  · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨[], hT.nil_mem, rfl⟩)
  · intro u v huv hv
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨v', hv', rfl⟩
    have huv' : fromUlamHarrisList u <+: v' := by
      rw [← toUlamHarrisList_prefix_iff, toUlamHarrisList_fromUlamHarrisList]
      exact huv
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨fromUlamHarrisList u, hT.prefix_mem huv' hv', toUlamHarrisList_fromUlamHarrisList u⟩)

/-- If a finite Neveu tree $\mathcal{T}$ is canonically sibling-closed and $\omega$ dominates the
child counts of $\mathcal{T}$ at every node, then the Ulam–Harris image of $\mathcal{T}$ is a
`ProbabilityTheory.IsRootedUlamHarrisSubtree` of `ProbabilityTheory.ulamHarrisAliveSet ω`. -/
theorem isRootedUlamHarrisSubtree_image_toUlamHarrisList_aliveSet {T : Finset (List ℕ+)}
    (hT : IsNeveuTree T)
    (hsib : ∀ l ∈ T, ∀ n : ℕ+, l ++ [n] ∈ T → ∀ m ≤ n, l ++ [m] ∈ T)
    {ω : List ℕ → ℕ}
    (hω : ∀ l ∈ T, (neveuChildren T l).card ≤ ω (toUlamHarrisList l)) :
    ProbabilityTheory.IsRootedUlamHarrisSubtree
      (↑(T.image toUlamHarrisList) : Set (List ℕ))
      (ProbabilityTheory.ulamHarrisAliveSet ω) := by
  have huniv := isRootedUlamHarrisSubtree_image_toUlamHarrisList hT
  refine ⟨huniv.1, ?_, huniv.2.2⟩
  intro u hu
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨v, hv, rfl⟩
  clear hu
  induction v using List.reverseRecOn with
  | nil => exact ProbabilityTheory.nil_mem_ulamHarrisAliveSet ω
  | append_singleton l n ih =>
    have hlT : l ∈ T := hT.prefix_mem ⟨[n], rfl⟩ hv
    have hlAlive := ih hlT
    have hcard_le : (n : ℕ) ≤ (neveuChildren T l).card := by
      let f : ℕ → List ℕ+ := fun k ↦ l ++ [k.succPNat]
      have hinj : Function.Injective f := fun k₁ k₂ hk ↦ by
        have hsing := List.append_cancel_left hk
        have hsn : k₁.succPNat = k₂.succPNat := (List.singleton_inj).mp hsing
        exact Nat.succ.inj (congrArg PNat.val hsn)
      have hmap : (Finset.range (n : ℕ)).image f ⊆ neveuChildren T l := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨k, hk, rfl⟩
        have hklt : k + 1 ≤ (n : ℕ) := Finset.mem_range.mp hk
        have hmn : k.succPNat ≤ n := hklt
        exact mem_neveuChildren_iff.mpr ⟨hsib l hlT n hv k.succPNat hmn, ⟨k.succPNat, rfl⟩⟩
      calc
        (n : ℕ) = (Finset.range (n : ℕ)).card := (Finset.card_range _).symm
        _ = ((Finset.range (n : ℕ)).image f).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (neveuChildren T l).card := Finset.card_le_card hmap
    have hn_lt : n.natPred < ω (toUlamHarrisList l) := by
      have hlt : n.natPred < (n : ℕ) := by
        change (n : ℕ) - 1 < (n : ℕ)
        have hpos : 0 < (n : ℕ) := n.pos
        omega
      exact lt_of_lt_of_le (lt_of_lt_of_le hlt hcard_le) (hω l hlT)
    rw [toUlamHarrisList_append]
    exact ProbabilityTheory.mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨hlAlive, hn_lt⟩

/-- Every canonically sibling-closed Neveu tree $\mathcal{T}$ embeds as a rooted Ulam–Harris
subtree of the alive set of its canonical offspring configuration `neveuOffspringConfig T`. -/
theorem isRootedUlamHarrisSubtree_image_toUlamHarrisList_offspringConfig {T : Finset (List ℕ+)}
    (hT : IsNeveuTree T)
    (hsib : ∀ l ∈ T, ∀ n : ℕ+, l ++ [n] ∈ T → ∀ m ≤ n, l ++ [m] ∈ T) :
    ProbabilityTheory.IsRootedUlamHarrisSubtree
      (↑(T.image toUlamHarrisList) : Set (List ℕ))
      (ProbabilityTheory.ulamHarrisAliveSet (neveuOffspringConfig T)) :=
  isRootedUlamHarrisSubtree_image_toUlamHarrisList_aliveSet hT hsib
    (fun l _ ↦ by simp [neveuOffspringConfig_toUlamHarrisList])

end NeveuTrees

/-! ### 2. Product-domain projection and disassociated optimization variables -/

section ProductOptimization

/-- Hierarchical product feasible domain $\mathcal{D}_{\mathcal{T}} = \prod_{l \in
\mathrm{Internal}(\mathcal{T})} \mathcal{D}_l$ inside `PiLp 2` over internal nodes. -/
@[expose]
def neveuDomain (T : Finset (List ℕ+)) {E : List ℕ+ → Type*}
    (D : ∀ l : List ℕ+, Set (E l)) :
    Set (PiLp 2 (fun l : neveuInternalNodes T ↦ E l.1)) :=
  Optimization.productSet (fun l : neveuInternalNodes T ↦ D l.1)

/-- Definitional unfolding of `neveuDomain`. -/
theorem neveuDomain_def (T : Finset (List ℕ+)) {E : List ℕ+ → Type*}
    (D : ∀ l : List ℕ+, Set (E l)) :
    neveuDomain T D = Optimization.productSet (fun l : neveuInternalNodes T ↦ D l.1) := rfl

/-- Membership characterization for `neveuDomain`. -/
@[simp, grind =]
theorem mem_neveuDomain_iff {T : Finset (List ℕ+)} {E : List ℕ+ → Type*}
    {D : ∀ l : List ℕ+, Set (E l)}
    {x : PiLp 2 (fun l : neveuInternalNodes T ↦ E l.1)} :
    x ∈ neveuDomain T D ↔ ∀ l : neveuInternalNodes T, x l ∈ D l.1 :=
  Optimization.mem_productSet_iff

/-- `neveuDomain` is nonempty iff every internal-node domain is nonempty. -/
theorem nonempty_neveuDomain_iff {T : Finset (List ℕ+)} {E : List ℕ+ → Type*}
    {D : ∀ l : List ℕ+, Set (E l)} :
    (neveuDomain T D).Nonempty ↔ ∀ l : neveuInternalNodes T, (D l.1).Nonempty :=
  Optimization.nonempty_productSet_iff

/-- A `neveuDomain` built from closed factor sets is closed. -/
theorem isClosed_neveuDomain {T : Finset (List ℕ+)} {E : List ℕ+ → Type*}
    [∀ l, TopologicalSpace (E l)] {D : ∀ l : List ℕ+, Set (E l)}
    (hclosed : ∀ l : neveuInternalNodes T, IsClosed (D l.1)) :
    IsClosed (neveuDomain T D) :=
  Optimization.isClosed_productSet hclosed

/-- A `neveuDomain` built from convex factor sets is convex. -/
theorem convex_neveuDomain {T : Finset (List ℕ+)} {E : List ℕ+ → Type*}
    [∀ l, AddCommGroup (E l)] [∀ l, Module ℝ (E l)] {D : ∀ l : List ℕ+, Set (E l)}
    (hconv : ∀ l : neveuInternalNodes T, Convex ℝ (D l.1)) :
    Convex ℝ (neveuDomain T D) :=
  Optimization.convex_productSet hconv

/-- Canonical extension of a product optimization vector `x` indexed by `neveuInternalNodes T` to
all nodes `List ℕ+` (taking `0` off internal nodes). -/
@[expose]
def expandNeveuVars (T : Finset (List ℕ+)) {E : List ℕ+ → Type*} [∀ l, Zero (E l)]
    (x : PiLp 2 (fun l : neveuInternalNodes T ↦ E l.1)) (l : List ℕ+) : E l :=
  if hl : l ∈ neveuInternalNodes T then x ⟨l, hl⟩ else 0

/-- Definitional unfolding of `expandNeveuVars`. -/
theorem expandNeveuVars_def (T : Finset (List ℕ+)) {E : List ℕ+ → Type*} [∀ l, Zero (E l)]
    (x : PiLp 2 (fun l : neveuInternalNodes T ↦ E l.1)) (l : List ℕ+) :
    expandNeveuVars T x l = if hl : l ∈ neveuInternalNodes T then x ⟨l, hl⟩ else 0 := rfl

@[simp, grind =]
theorem expandNeveuVars_of_mem {T : Finset (List ℕ+)} {E : List ℕ+ → Type*} [∀ l, Zero (E l)]
    (x : PiLp 2 (fun l : neveuInternalNodes T ↦ E l.1)) {l : List ℕ+}
    (hl : l ∈ neveuInternalNodes T) :
    expandNeveuVars T x l = x ⟨l, hl⟩ := by
  rw [expandNeveuVars_def, dite_eq_left hl]

@[simp, grind =]
theorem expandNeveuVars_of_notMem {T : Finset (List ℕ+)} {E : List ℕ+ → Type*} [∀ l, Zero (E l)]
    (x : PiLp 2 (fun l : neveuInternalNodes T ↦ E l.1)) {l : List ℕ+}
    (hl : l ∉ neveuInternalNodes T) :
    expandNeveuVars T x l = 0 := by
  rw [expandNeveuVars_def, dite_eq_right hl]

variable {T : Finset (List ℕ+)} {E : List ℕ+ → Type*}
  [∀ l, NormedAddCommGroup (E l)] [∀ l, InnerProductSpace ℝ (E l)] [∀ l, CompleteSpace (E l)]

/-- Metric projection onto `neveuDomain T D` factors nodewise across internal nodes. -/
theorem metricProj_neveuDomain {D : ∀ l : List ℕ+, Set (E l)}
    (hne : ∀ l : neveuInternalNodes T, (D l.1).Nonempty)
    (hclosed : ∀ l : neveuInternalNodes T, IsClosed (D l.1))
    (hconv : ∀ l : neveuInternalNodes T, Convex ℝ (D l.1))
    (x : PiLp 2 (fun l : neveuInternalNodes T ↦ E l.1)) (l : neveuInternalNodes T) :
    Optimization.metricProj (neveuDomain T D) x l =
      Optimization.metricProj (D l.1) (x l) :=
  Optimization.metricProj_productSet hne hclosed hconv x l

/-- Projected negative gradient on `neveuDomain T D` factors nodewise across internal nodes. -/
theorem projectedGradient_neveuDomain {D : ∀ l : List ℕ+, Set (E l)}
    (hconv : ∀ l : neveuInternalNodes T, Convex ℝ (D l.1))
    {x : PiLp 2 (fun l : neveuInternalNodes T ↦ E l.1)} (hx : x ∈ neveuDomain T D)
    (g : PiLp 2 (fun l : neveuInternalNodes T ↦ E l.1)) (l : neveuInternalNodes T) :
    Optimization.projectedGradient (neveuDomain T D) g x l =
      Optimization.projectedGradient (D l.1) (g l) (x l) :=
  Optimization.projectedGradient_productSet hconv hx g l

/-- Squared $L^2$ norm of the projected gradient splits as a sum over internal nodes. -/
theorem norm_projectedGradient_neveuDomain_sq {D : ∀ l : List ℕ+, Set (E l)}
    (hconv : ∀ l : neveuInternalNodes T, Convex ℝ (D l.1))
    {x : PiLp 2 (fun l : neveuInternalNodes T ↦ E l.1)} (hx : x ∈ neveuDomain T D)
    (g : PiLp 2 (fun l : neveuInternalNodes T ↦ E l.1)) :
    ‖Optimization.projectedGradient (neveuDomain T D) g x‖ ^ 2 =
      ∑ l : neveuInternalNodes T, ‖Optimization.projectedGradient (D l.1) (g l) (x l)‖ ^ 2 :=
  Optimization.norm_projectedGradient_productSet_sq hconv hx g

/-- Four-way criticality on `neveuDomain T D` and its equivalence with nodewise criticality. -/
theorem neveuDomain_criticality_tfae {D : ∀ l : List ℕ+, Set (E l)}
    (hclosed : ∀ l : neveuInternalNodes T, IsClosed (D l.1))
    (hconv : ∀ l : neveuInternalNodes T, Convex ℝ (D l.1))
    {x : PiLp 2 (fun l : neveuInternalNodes T ↦ E l.1)} (hx : x ∈ neveuDomain T D)
    (g : PiLp 2 (fun l : neveuInternalNodes T ↦ E l.1)) :
    List.TFAE
      [ Optimization.metricProj (neveuDomain T D) (x - g) = x,
        ∀ y ∈ neveuDomain T D, 0 ≤ ⟪g, y - x⟫_ℝ,
        -g ∈ Optimization.normalCone (neveuDomain T D) x,
        Optimization.projectedGradient (neveuDomain T D) g x = 0,
        ∀ l : neveuInternalNodes T,
          Optimization.metricProj (D l.1) (x l - g l) = x l ∧
          (∀ y ∈ D l.1, 0 ≤ ⟪g l, y - x l⟫_ℝ) ∧
          -g l ∈ Optimization.normalCone (D l.1) (x l) ∧
          Optimization.projectedGradient (D l.1) (g l) (x l) = 0 ] := by
  have htfae := Optimization.criticality_tfae (isClosed_neveuDomain hclosed)
    (convex_neveuDomain hconv) hx g
  have h45 : Optimization.projectedGradient (neveuDomain T D) g x = 0 ↔
      ∀ l : neveuInternalNodes T,
        Optimization.metricProj (D l.1) (x l - g l) = x l ∧
        (∀ y ∈ D l.1, 0 ≤ ⟪g l, y - x l⟫_ℝ) ∧
        -g l ∈ Optimization.normalCone (D l.1) (x l) ∧
        Optimization.projectedGradient (D l.1) (g l) (x l) = 0 := by
    rw [PiLp.ext_iff]
    refine forall_congr' fun l ↦ ?_
    rw [projectedGradient_neveuDomain hconv hx g l, PiLp.zero_apply]
    have hl := Optimization.criticality_tfae (hclosed l) (hconv l) (hx l) (g l)
    have h41 := hl.out 4 1
    have h42 := hl.out 4 2
    have h43 := hl.out 4 3
    tauto
  tfae_have 1 ↔ 4 := htfae.out 1 4
  tfae_have 2 ↔ 4 := htfae.out 2 4
  tfae_have 3 ↔ 4 := htfae.out 3 4
  tfae_have 4 ↔ 5 := h45
  tfae_finish

/-- Fixed-point stationarity on `neveuDomain T D` holds iff it holds at every internal node. -/
theorem metricProj_neveuDomain_eq_self_iff_nodewise {D : ∀ l : List ℕ+, Set (E l)}
    (hclosed : ∀ l : neveuInternalNodes T, IsClosed (D l.1))
    (hconv : ∀ l : neveuInternalNodes T, Convex ℝ (D l.1))
    {x : PiLp 2 (fun l : neveuInternalNodes T ↦ E l.1)} (hx : x ∈ neveuDomain T D)
    (g : PiLp 2 (fun l : neveuInternalNodes T ↦ E l.1)) :
    Optimization.metricProj (neveuDomain T D) (x - g) = x ↔
      ∀ l : neveuInternalNodes T, Optimization.metricProj (D l.1) (x l - g l) = x l := by
  rw [PiLp.ext_iff]
  refine forall_congr' fun l ↦ ?_
  rw [metricProj_neveuDomain (fun j ↦ ⟨x j, hx j⟩) hclosed hconv (x - g) l, PiLp.sub_apply]

/-- Vanishing of the projected gradient on `neveuDomain T D` holds iff it vanishes at every
internal node. -/
theorem projectedGradient_neveuDomain_eq_zero_iff_nodewise {D : ∀ l : List ℕ+, Set (E l)}
    (hconv : ∀ l : neveuInternalNodes T, Convex ℝ (D l.1))
    {x : PiLp 2 (fun l : neveuInternalNodes T ↦ E l.1)} (hx : x ∈ neveuDomain T D)
    (g : PiLp 2 (fun l : neveuInternalNodes T ↦ E l.1)) :
    Optimization.projectedGradient (neveuDomain T D) g x = 0 ↔
      ∀ l : neveuInternalNodes T, Optimization.projectedGradient (D l.1) (g l) (x l) = 0 := by
  rw [PiLp.ext_iff]
  refine forall_congr' fun l ↦ ?_
  rw [projectedGradient_neveuDomain hconv hx g l, PiLp.zero_apply]

end ProductOptimization

end Papers.arxiv_2404_18625
