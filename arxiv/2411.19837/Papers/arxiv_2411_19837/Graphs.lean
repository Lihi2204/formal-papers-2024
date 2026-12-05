module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoghan Farrell, Chris Parker, "The
   connectivity of the normalising and permuting graph of a finite soluble group",
   arXiv:2411.19837, https://arxiv.org/abs/2411.19837. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.LatticeNormalReflection.Quasihamiltonian
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Solvable

import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Normalising, Permuting, Commuting, Soluble, and Engel Graphs of a Group

This module defines the five group-theoretic simple graphs on the set of non-trivial elements
$G^{\#} = \{x \in G \mid x \ne 1\}$ introduced in Section 1 of Farrell and Parker (2024):

1. The **commuting graph** $\mathrm{K}(G)$ (`commutingGraph G`), where distinct $x, y \in G^{\#}$
   are adjacent iff $xy = yx$.
2. The **normalising graph** $\Gamma(G)$ (`normalisingGraph G`), where distinct $x, y \in G^{\#}$
   are adjacent iff one of $\langle x \rangle, \langle y \rangle$ normalises the other.
3. The **permuting graph** $\Psi(G)$ (`permutingGraph G`), where distinct $x, y \in G^{\#}$ are
   adjacent iff $\langle x \rangle \langle y \rangle = \langle y \rangle \langle x \rangle$,
   equivalently $\langle x \rangle \langle y \rangle$ is a subgroup of $G$.
4. The **soluble graph** $\Sigma(G)$ (`solubleGraph G`), where distinct $x, y \in G^{\#}$ are
   adjacent iff $\langle x, y \rangle$ is soluble.
5. The **Engel graph** $\mathcal{E}(G)$ (`engelGraph G`), where distinct $x, y \in G^{\#}$ are
   adjacent iff $[\langle y \rangle, \langle x \rangle; n] = 1$ or
   $[\langle x \rangle, \langle y \rangle; n] = 1$ for some $n \in \mathbb{N}$.

We establish the spanning-subgraph hierarchy
$\mathrm{K}(G) \le \Gamma(G) \le \Psi(G) \le \Sigma(G)$ (including Itô's theorem that the product of
two permutable abelian subgroups is metabelian and hence soluble) and
$\Gamma(G) \le \mathcal{E}(G)$, conjugation graph isomorphisms, subset distance $d(x, H)$, and
diameter-$\le 2$ bounds for groups with non-trivial centre or a non-trivial normal cyclic subgroup.

## Main declarations

* `NonTrivialElem`: subtype $G^{\#} = \{x : G // x \ne 1\}$ of non-trivial elements.
* `commutingGraph`, `normalisingGraph`, `permutingGraph`, `solubleGraph`, `engelGraph`: the simple
  graphs on $G^{\#}$, together with `*_def` and `*_adj` lemmas.
* `arePermutable_iff_exists_subgroup`: equivalence between `Subgroup.ArePermutable A B` and
  $(A : \mathrm{Set}\ G) * (B : \mathrm{Set}\ G)$ being the carrier of a subgroup.
* `ito_isSolvable_of_arePermutable`: Itô's theorem for two permutable commutative subgroups.
* `commutingGraph_le_normalisingGraph`, `normalisingGraph_le_permutingGraph`,
  `permutingGraph_le_solubleGraph`, `normalisingGraph_le_engelGraph`: spanning-subgraph hierarchy.
* `normalisingGraphConjIso`, `permutingGraphConjIso`: graph automorphisms induced by conjugation.
* `normalisingGraph_diam_le_two_of_center_ne_bot`,
  `normalisingGraph_diam_le_two_of_isNilpotent`,
  `normalisingGraph_diam_le_two_of_exists_normal_isCyclic`: diameter-$\le 2$ criteria.
* `subgroupVerts`, `setEdist`, `setDist`: subgroup vertex sets and graph distance to a subset.

## Source correspondence

* `Normalising_and_Permuting_Graphs.tex`, Section 1 (Introduction):
  definitions of $\Gamma(G)$, $\Psi(G)$, $\mathrm{K}(G)$, $\Sigma(G)$, $\mathcal{E}(G)$, the
  inclusion chain $E(\mathrm{K}(G)) \subseteq E(\Gamma(G)) \subseteq E(\Psi(G)) \subseteq
  E(\Sigma(G))$, $E(\Gamma(G)) \subseteq E(\mathcal{E}(G))$, Itô's theorem, and distance $d(x, H)$
  to a subset $H \subseteq V(\Gamma)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_19837

open Subgroup
open scoped Pointwise commutatorElement

/-! ### 1. Non-Trivial Elements and Group Graphs -/

/-- Iterated subgroup commutator $[A, B; n]$ defined recursively by $[A, B; 0] = A$ and
$[A, B; n + 1] = [[A, B; n], B]$. -/
def iterCommutator {G : Type*} [Group G] (A B : Subgroup G) : ℕ → Subgroup G
  | 0 => A
  | n + 1 => ⁅iterCommutator A B n, B⁆

@[simp]
theorem iterCommutator_zero {G : Type*} [Group G] (A B : Subgroup G) :
    iterCommutator A B 0 = A := rfl

@[simp]
theorem iterCommutator_succ {G : Type*} [Group G] (A B : Subgroup G) (n : ℕ) :
    iterCommutator A B (n + 1) = ⁅iterCommutator A B n, B⁆ := rfl

section Definitions

variable (G : Type*) [Group G]

/-- The set $G^{\#} = \{x \in G \mid x \ne 1\}$ of non-trivial elements of a group $G$. -/
abbrev NonTrivialElem : Type _ := {x : G // x ≠ 1}

scoped instance instNonemptyNonTrivialElem [Nontrivial G] : Nonempty (NonTrivialElem G) :=
  let ⟨x, hx⟩ := exists_ne (1 : G)
  ⟨⟨x, hx⟩⟩

/-- The commuting graph $\mathrm{K}(G)$ on $G^{\#}$: distinct non-trivial elements are adjacent
iff they commute. -/
def commutingGraph : SimpleGraph (NonTrivialElem G) where
  Adj x y := x ≠ y ∧ Commute x.1 y.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional equation for `commutingGraph`. -/
theorem commutingGraph_def :
    commutingGraph G =
      { Adj := fun x y ↦ x ≠ y ∧ Commute x.1 y.1
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization in `commutingGraph`. -/
@[simp, grind =]
theorem commutingGraph_adj {x y : NonTrivialElem G} :
    (commutingGraph G).Adj x y ↔ x ≠ y ∧ Commute x.1 y.1 := Iff.rfl

/-- The normalising graph $\Gamma(G)$ on $G^{\#}$: distinct non-trivial elements are adjacent iff
one of the cyclic subgroups they generate normalises the other. -/
def normalisingGraph : SimpleGraph (NonTrivialElem G) where
  Adj x y :=
    x ≠ y ∧
      (zpowers y.1 ≤ normalizer (zpowers x.1 : Set G) ∨
        zpowers x.1 ≤ normalizer (zpowers y.1 : Set G))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional equation for `normalisingGraph`. -/
theorem normalisingGraph_def :
    normalisingGraph G =
      { Adj := fun x y ↦
          x ≠ y ∧
            (zpowers y.1 ≤ normalizer (zpowers x.1 : Set G) ∨
              zpowers x.1 ≤ normalizer (zpowers y.1 : Set G))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization in `normalisingGraph`. -/
@[simp, grind =]
theorem normalisingGraph_adj {x y : NonTrivialElem G} :
    (normalisingGraph G).Adj x y ↔
      x ≠ y ∧
        (zpowers y.1 ≤ normalizer (zpowers x.1 : Set G) ∨
          zpowers x.1 ≤ normalizer (zpowers y.1 : Set G)) := Iff.rfl

/-- The permuting graph $\Psi(G)$ on $G^{\#}$: distinct non-trivial elements are adjacent iff the
cyclic subgroups they generate permute. -/
def permutingGraph : SimpleGraph (NonTrivialElem G) where
  Adj x y := x ≠ y ∧ ArePermutable (zpowers x.1) (zpowers y.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional equation for `permutingGraph`. -/
theorem permutingGraph_def :
    permutingGraph G =
      { Adj := fun x y ↦ x ≠ y ∧ ArePermutable (zpowers x.1) (zpowers y.1)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization in `permutingGraph`. -/
@[simp, grind =]
theorem permutingGraph_adj {x y : NonTrivialElem G} :
    (permutingGraph G).Adj x y ↔ x ≠ y ∧ ArePermutable (zpowers x.1) (zpowers y.1) := Iff.rfl

/-- The soluble graph $\Sigma(G)$ on $G^{\#}$: distinct non-trivial elements $x, y$ are adjacent
iff $\langle x, y \rangle$ is soluble. -/
def solubleGraph : SimpleGraph (NonTrivialElem G) where
  Adj x y := x ≠ y ∧ Group.IsSolvable (closure ({x.1, y.1} : Set G))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Set.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional equation for `solubleGraph`. -/
theorem solubleGraph_def :
    solubleGraph G =
      { Adj := fun x y ↦ x ≠ y ∧ Group.IsSolvable (closure ({x.1, y.1} : Set G))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Set.pair_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization in `solubleGraph`. -/
@[simp, grind =]
theorem solubleGraph_adj {x y : NonTrivialElem G} :
    (solubleGraph G).Adj x y ↔ x ≠ y ∧ Group.IsSolvable (closure ({x.1, y.1} : Set G)) :=
  Iff.rfl

/-- The Engel graph $\mathcal{E}(G)$ on $G^{\#}$: distinct non-trivial elements $x, y$ are
adjacent iff $[\langle y \rangle, \langle x \rangle; n] = 1$ or
$[\langle x \rangle, \langle y \rangle; n] = 1$ for some $n \in \mathbb{N}$. -/
def engelGraph : SimpleGraph (NonTrivialElem G) where
  Adj x y :=
    x ≠ y ∧
      ((∃ n : ℕ, iterCommutator (zpowers y.1) (zpowers x.1) n = ⊥) ∨
        (∃ n : ℕ, iterCommutator (zpowers x.1) (zpowers y.1) n = ⊥))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional equation for `engelGraph`. -/
theorem engelGraph_def :
    engelGraph G =
      { Adj := fun x y ↦
          x ≠ y ∧
            ((∃ n : ℕ, iterCommutator (zpowers y.1) (zpowers x.1) n = ⊥) ∨
              (∃ n : ℕ, iterCommutator (zpowers x.1) (zpowers y.1) n = ⊥))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization in `engelGraph`. -/
@[simp, grind =]
theorem engelGraph_adj {x y : NonTrivialElem G} :
    (engelGraph G).Adj x y ↔
      x ≠ y ∧
        ((∃ n : ℕ, iterCommutator (zpowers y.1) (zpowers x.1) n = ⊥) ∨
          (∃ n : ℕ, iterCommutator (zpowers x.1) (zpowers y.1) n = ⊥)) := Iff.rfl

end Definitions

/-! ### 2. Subgroup Product Equivalence, Itô's Theorem, and Edge Hierarchy -/

section Hierarchy

variable {G : Type*} [Group G]

/-- Two subgroups $A, B \le G$ permute if and only if their product $AB$ is a subgroup of $G$. -/
theorem arePermutable_iff_exists_subgroup (A B : Subgroup G) :
    ArePermutable A B ↔ ∃ H : Subgroup G, (H : Set G) = (A : Set G) * (B : Set G) := by
  constructor
  · intro h
    exact ⟨A ⊔ B, ArePermutable.coe_sup_eq_mul h⟩
  · rintro ⟨H, hH⟩
    rw [arePermutable_iff, ← hH]
    ext g
    simp only [SetLike.mem_coe, Set.mem_mul]
    constructor
    · intro hg
      have hinv : g⁻¹ ∈ (A : Set G) * (B : Set G) := by
        rw [← hH]
        exact H.inv_mem hg
      rcases Set.mem_mul.mp hinv with ⟨a, ha, b, hb, hab⟩
      refine ⟨b⁻¹, B.inv_mem hb, a⁻¹, A.inv_mem ha, ?_⟩
      calc b⁻¹ * a⁻¹ = (a * b)⁻¹ := (mul_inv_rev a b).symm
        _ = g⁻¹⁻¹ := congrArg Inv.inv hab
        _ = g := inv_inv g
    · rintro ⟨b, hb, a, ha, rfl⟩
      have h1 : b ∈ H := by
        rw [← SetLike.mem_coe, hH]
        exact ⟨1, A.one_mem, b, hb, one_mul b⟩
      have h2 : a ∈ H := by
        rw [← SetLike.mem_coe, hH]
        exact ⟨a, ha, 1, B.one_mem, mul_one a⟩
      exact H.mul_mem h1 h2

/-- Any two elements generating the same cyclic subgroup (or one lying in the cyclic subgroup of
the other) are adjacent in `normalisingGraph G` when distinct. -/
theorem normalisingGraph_adj_of_mem_zpowers {x y : NonTrivialElem G} (hne : x ≠ y)
    (hy : y.1 ∈ zpowers x.1) : (normalisingGraph G).Adj x y := by
  refine ⟨hne, Or.inl ?_⟩
  rw [zpowers_le]
  exact le_normalizer hy

/-- Private commutator conjugation identity for Itô's theorem: if $a_1^{-1} b_2 = b_2' a_1'$ with
$b_2' \in B$, then $b_2^{-1} \lbrack a_1, b_1\rbrack b_2 = \lbrack a_1'^{-1}, b_1\rbrack$. -/
private lemma conj_commutator_right_of_commute {a₁ a₁' b₁ b₂ b₂' : G}
    (hb : Commute b₁ b₂') (hb₂ : Commute b₁ b₂) (heq : a₁⁻¹ * b₂ = b₂' * a₁') :
    b₂⁻¹ * ⁅a₁, b₁⁆ * b₂ = ⁅a₁'⁻¹, b₁⁆ := by
  have h1 : b₂⁻¹ * a₁ = a₁'⁻¹ * b₂'⁻¹ := by
    calc b₂⁻¹ * a₁ = (a₁⁻¹ * b₂)⁻¹ := by group
      _ = (b₂' * a₁')⁻¹ := congrArg Inv.inv heq
      _ = a₁'⁻¹ * b₂'⁻¹ := mul_inv_rev b₂' a₁'
  have hstep : b₂⁻¹ * ⁅a₁, b₁⁆ * b₂ = (b₂⁻¹ * a₁) * b₁ * (a₁⁻¹ * b₂) * b₁⁻¹ := by
    simp only [commutatorElement_def, mul_assoc]
    rw [← hb₂.inv_left.eq]
  calc b₂⁻¹ * ⁅a₁, b₁⁆ * b₂
      = (b₂⁻¹ * a₁) * b₁ * (a₁⁻¹ * b₂) * b₁⁻¹ := hstep
    _ = (a₁'⁻¹ * b₂'⁻¹) * b₁ * (b₂' * a₁') * b₁⁻¹ := by rw [h1, heq]
    _ = a₁'⁻¹ * (b₂'⁻¹ * b₁) * b₂' * a₁' * b₁⁻¹ := by simp only [mul_assoc]
    _ = a₁'⁻¹ * (b₁ * b₂'⁻¹) * b₂' * a₁' * b₁⁻¹ := by rw [← hb.inv_right.eq]
    _ = ⁅a₁'⁻¹, b₁⁆ := by simp only [commutatorElement_def]; group

/-- Private commutator conjugation identity for Itô's theorem: if $b_1^{-1} a_2 = a_2' b_1'$ with
$a_2' \in A$, then $a_2^{-1} \lbrack a_1, b_1\rbrack a_2 = \lbrack a_1, b_1'^{-1}\rbrack$. -/
private lemma conj_commutator_left_of_commute {a₁ a₂ a₂' b₁ b₁' : G}
    (ha : Commute a₁ a₂') (ha₂ : Commute a₁ a₂) (heq : b₁⁻¹ * a₂ = a₂' * b₁') :
    a₂⁻¹ * ⁅a₁, b₁⁆ * a₂ = ⁅a₁, b₁'⁻¹⁆ := by
  have h1 : a₂⁻¹ * b₁ = b₁'⁻¹ * a₂'⁻¹ := by
    calc a₂⁻¹ * b₁ = (b₁⁻¹ * a₂)⁻¹ := by group
      _ = (a₂' * b₁')⁻¹ := congrArg Inv.inv heq
      _ = b₁'⁻¹ * a₂'⁻¹ := mul_inv_rev a₂' b₁'
  have hstep : a₂⁻¹ * ⁅a₁, b₁⁆ * a₂ = a₁ * (a₂⁻¹ * b₁) * a₁⁻¹ * (b₁⁻¹ * a₂) := by
    simp only [commutatorElement_def, mul_assoc]
    rw [← mul_assoc a₂⁻¹ a₁, ← ha₂.inv_right.eq, mul_assoc]
  calc a₂⁻¹ * ⁅a₁, b₁⁆ * a₂
      = a₁ * (a₂⁻¹ * b₁) * a₁⁻¹ * (b₁⁻¹ * a₂) := hstep
    _ = a₁ * (b₁'⁻¹ * a₂'⁻¹) * a₁⁻¹ * (a₂' * b₁') := by rw [h1, heq]
    _ = (a₁ * b₁'⁻¹) * (a₂'⁻¹ * a₁⁻¹) * a₂' * b₁' := by simp only [mul_assoc]
    _ = (a₁ * b₁'⁻¹) * (a₁⁻¹ * a₂'⁻¹) * a₂' * b₁' := by rw [ha.inv_left.inv_right.eq]
    _ = ⁅a₁, b₁'⁻¹⁆ := by simp only [commutatorElement_def]; group

/-- **Itô's theorem**: if $A$ and $B$ are permutable commutative subgroups of $G$, then $A \sqcup B$
is metabelian and hence soluble. -/
theorem ito_isSolvable_of_arePermutable {A B : Subgroup G} [IsMulCommutative A]
    [IsMulCommutative B] (hAB : ArePermutable A B) : Group.IsSolvable ↥(A ⊔ B) := by
  have hA : ∀ x ∈ A, ∀ y ∈ A, Commute x y := fun x hx y hy ↦
    congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : A) ⟨y, hy⟩)
  have hB : ∀ x ∈ B, ∀ y ∈ B, Commute x y := fun x hx y hy ↦
    congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : B) ⟨y, hy⟩)
  have hgen_comm : ∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B, Commute ⁅a₁, b₁⁆ ⁅a₂, b₂⁆ := by
    intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂
    have h1 : a₁⁻¹ * b₂ ∈ (B : Set G) * (A : Set G) := by
      rw [← hAB]
      exact ⟨a₁⁻¹, A.inv_mem ha₁, b₂, hb₂, rfl⟩
    have h2 : b₁⁻¹ * a₂ ∈ (A : Set G) * (B : Set G) := by
      rw [hAB]
      exact ⟨b₁⁻¹, B.inv_mem hb₁, a₂, ha₂, rfl⟩
    rcases Set.mem_mul.mp h1 with ⟨b₂', hb₂', a₁', ha₁', heq1⟩
    rcases Set.mem_mul.mp h2 with ⟨a₂', ha₂', b₁', hb₁', heq2⟩
    have hleft : (a₂ * b₂)⁻¹ * ⁅a₁, b₁⁆ * (a₂ * b₂) = ⁅a₁'⁻¹, b₁'⁻¹⁆ := by
      calc (a₂ * b₂)⁻¹ * ⁅a₁, b₁⁆ * (a₂ * b₂)
          = b₂⁻¹ * (a₂⁻¹ * ⁅a₁, b₁⁆ * a₂) * b₂ := by group
        _ = b₂⁻¹ * ⁅a₁, b₁'⁻¹⁆ * b₂ := by
          rw [conj_commutator_left_of_commute (hA a₁ ha₁ a₂' ha₂') (hA a₁ ha₁ a₂ ha₂) heq2.symm]
        _ = ⁅a₁'⁻¹, b₁'⁻¹⁆ :=
          conj_commutator_right_of_commute (hB b₁'⁻¹ (B.inv_mem hb₁') b₂' hb₂')
            (hB b₁'⁻¹ (B.inv_mem hb₁') b₂ hb₂) heq1.symm
    have hright : (b₂ * a₂)⁻¹ * ⁅a₁, b₁⁆ * (b₂ * a₂) = ⁅a₁'⁻¹, b₁'⁻¹⁆ := by
      calc (b₂ * a₂)⁻¹ * ⁅a₁, b₁⁆ * (b₂ * a₂)
          = a₂⁻¹ * (b₂⁻¹ * ⁅a₁, b₁⁆ * b₂) * a₂ := by group
        _ = a₂⁻¹ * ⁅a₁'⁻¹, b₁⁆ * a₂ := by
          rw [conj_commutator_right_of_commute (hB b₁ hb₁ b₂' hb₂') (hB b₁ hb₁ b₂ hb₂) heq1.symm]
        _ = ⁅a₁'⁻¹, b₁'⁻¹⁆ :=
          conj_commutator_left_of_commute (hA a₁'⁻¹ (A.inv_mem ha₁') a₂' ha₂')
            (hA a₁'⁻¹ (A.inv_mem ha₁') a₂ ha₂) heq2.symm
    have hconj : ⁅a₂, b₂⁆⁻¹ * ⁅a₁, b₁⁆ * ⁅a₂, b₂⁆ = ⁅a₁, b₁⁆ := by
      calc ⁅a₂, b₂⁆⁻¹ * ⁅a₁, b₁⁆ * ⁅a₂, b₂⁆
          = (b₂ * a₂) * ((a₂ * b₂)⁻¹ * ⁅a₁, b₁⁆ * (a₂ * b₂)) * (b₂ * a₂)⁻¹ := by
            simp only [commutatorElement_def]; group
        _ = (b₂ * a₂) * ((b₂ * a₂)⁻¹ * ⁅a₁, b₁⁆ * (b₂ * a₂)) * (b₂ * a₂)⁻¹ := by
            rw [hleft, ← hright]
        _ = ⁅a₁, b₁⁆ := by group
    rw [Commute, SemiconjBy]
    calc ⁅a₁, b₁⁆ * ⁅a₂, b₂⁆ = ⁅a₂, b₂⁆ * (⁅a₂, b₂⁆⁻¹ * ⁅a₁, b₁⁆ * ⁅a₂, b₂⁆) := by group
      _ = ⁅a₂, b₂⁆ * ⁅a₁, b₁⁆ := by rw [hconj]
  let S : Set G := {g : G | ∃ a ∈ A, ∃ b ∈ B, g = ⁅a, b⁆}
  let M : Subgroup G := closure S
  have hM_comm : ∀ x ∈ M, ∀ y ∈ M, Commute x y := by
    intro x hx
    induction hx using closure_induction with
    | mem u hu =>
      rcases hu with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
      intro y hy
      induction hy using closure_induction with
      | mem v hv =>
        rcases hv with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        exact hgen_comm a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂
      | one => exact Commute.one_right _
      | mul v w _ _ ihv ihw => exact Commute.mul_right ihv ihw
      | inv v _ ihv => exact ihv.inv_right
    | one => intro y _; exact Commute.one_left y
    | mul u w _ _ ihu ihw => intro y hy; exact Commute.mul_left (ihu y hy) (ihw y hy)
    | inv u _ ihu => intro y hy; exact (ihu y hy).inv_left
  have hA_norm : A ≤ normalizer (M : Set G) := by
    intro a₀ ha₀
    rw [mem_normalizer_iff]
    have hconj_a : ∀ (a' : G), a' ∈ A → ∀ x ∈ M, a' * x * a'⁻¹ ∈ M := by
      intro a' ha' x hx
      refine closure_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        have hid : a' * ⁅a, b⁆ * a'⁻¹ = ⁅a' * a, b⁆ * ⁅a', b⁆⁻¹ := by
          simp only [commutatorElement_def]; group
        rw [hid]
        exact M.mul_mem (subset_closure ⟨a' * a, A.mul_mem ha' ha, b, hb, rfl⟩)
          (M.inv_mem (subset_closure ⟨a', ha', b, hb, rfl⟩))
      · simp [M.one_mem]
      · intro u v _ _ hu hv
        have : a' * (u * v) * a'⁻¹ = (a' * u * a'⁻¹) * (a' * v * a'⁻¹) := by group
        rw [this]; exact M.mul_mem hu hv
      · intro u _ hu
        have : a' * u⁻¹ * a'⁻¹ = (a' * u * a'⁻¹)⁻¹ := by group
        rw [this]; exact M.inv_mem hu
    refine fun x ↦ ⟨hconj_a a₀ ha₀ x, fun hx ↦ ?_⟩
    have := hconj_a a₀⁻¹ (A.inv_mem ha₀) (a₀ * x * a₀⁻¹) hx
    have hcancel : a₀⁻¹ * (a₀ * x * a₀⁻¹) * (a₀⁻¹)⁻¹ = x := by group
    rwa [hcancel] at this
  have hB_norm : B ≤ normalizer (M : Set G) := by
    intro b₀ hb₀
    rw [mem_normalizer_iff]
    have hconj_b : ∀ (b' : G), b' ∈ B → ∀ x ∈ M, b' * x * b'⁻¹ ∈ M := by
      intro b' hb' x hx
      refine closure_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        have hid : b' * ⁅a, b⁆ * b'⁻¹ = ⁅a, b'⁆⁻¹ * ⁅a, b' * b⁆ := by
          simp only [commutatorElement_def]; group
        rw [hid]
        exact M.mul_mem (M.inv_mem (subset_closure ⟨a, ha, b', hb', rfl⟩))
          (subset_closure ⟨a, ha, b' * b, B.mul_mem hb' hb, rfl⟩)
      · simp [M.one_mem]
      · intro u v _ _ hu hv
        have : b' * (u * v) * b'⁻¹ = (b' * u * b'⁻¹) * (b' * v * b'⁻¹) := by group
        rw [this]; exact M.mul_mem hu hv
      · intro u _ hu
        have : b' * u⁻¹ * b'⁻¹ = (b' * u * b'⁻¹)⁻¹ := by group
        rw [this]; exact M.inv_mem hu
    refine fun x ↦ ⟨hconj_b b₀ hb₀ x, fun hx ↦ ?_⟩
    have := hconj_b b₀⁻¹ (B.inv_mem hb₀) (b₀ * x * b₀⁻¹) hx
    have hcancel : b₀⁻¹ * (b₀ * x * b₀⁻¹) * (b₀⁻¹)⁻¹ = x := by group
    rwa [hcancel] at this
  have hAB_norm : A ⊔ B ≤ normalizer (M : Set G) := sup_le hA_norm hB_norm
  let N : Subgroup ↥(A ⊔ B) := M.subgroupOf (A ⊔ B)
  have hN_normal : N.Normal := by
    constructor
    intro n hn g
    have hg : (g : G) ∈ normalizer (M : Set G) := hAB_norm g.2
    exact ((mem_normalizer_iff.mp hg) (n : G)).mp hn
  have hquot_comm : ∀ q₁ q₂ : ↥(A ⊔ B) ⧸ N, q₁ * q₂ = q₂ * q₁ := by
    have hmul := ArePermutable.coe_sup_eq_mul hAB
    intro q₁ q₂
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    have hg₁ : (g₁ : G) ∈ (A : Set G) * (B : Set G) := by rw [← hmul]; exact g₁.2
    have hg₂ : (g₂ : G) ∈ (A : Set G) * (B : Set G) := by rw [← hmul]; exact g₂.2
    rcases Set.mem_mul.mp hg₁ with ⟨a₁, ha₁, b₁, hb₁, heq1⟩
    rcases Set.mem_mul.mp hg₂ with ⟨a₂, ha₂, b₂, hb₂, heq2⟩
    let inA (a : G) (ha : a ∈ A) : ↥(A ⊔ B) ⧸ N :=
      QuotientGroup.mk ⟨a, (le_sup_left : A ≤ A ⊔ B) ha⟩
    let inB (b : G) (hb : b ∈ B) : ↥(A ⊔ B) ⧸ N :=
      QuotientGroup.mk ⟨b, (le_sup_right : B ≤ A ⊔ B) hb⟩
    have hcomm_ab_mod : ∀ (a : G) (ha : a ∈ A) (b : G) (hb : b ∈ B),
        inA a ha * inB b hb = inB b hb * inA a ha := by
      intro a ha b hb
      dsimp only [inA, inB]
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      change (a * b)⁻¹ * (b * a) ∈ M
      have hinv_comm : (a * b)⁻¹ * (b * a) = ⁅a⁻¹, b⁻¹⁆⁻¹ := by
        simp only [commutatorElement_def]; group
      rw [hinv_comm]
      exact M.inv_mem (subset_closure ⟨a⁻¹, A.inv_mem ha, b⁻¹, B.inv_mem hb, rfl⟩)
    have ha12 : inA a₁ ha₁ * inA a₂ ha₂ = inA a₂ ha₂ * inA a₁ ha₁ := by
      dsimp only [inA]
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      congr 1; ext; exact (hA a₁ ha₁ a₂ ha₂).eq
    have hb12 : inB b₁ hb₁ * inB b₂ hb₂ = inB b₂ hb₂ * inB b₁ hb₁ := by
      dsimp only [inB]
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      congr 1; ext; exact (hB b₁ hb₁ b₂ hb₂).eq
    have hg1_mk : (QuotientGroup.mk g₁ : ↥(A ⊔ B) ⧸ N) = inA a₁ ha₁ * inB b₁ hb₁ := by
      dsimp only [inA, inB]
      rw [← QuotientGroup.mk_mul]; congr 1; ext; exact heq1.symm
    have hg2_mk : (QuotientGroup.mk g₂ : ↥(A ⊔ B) ⧸ N) = inA a₂ ha₂ * inB b₂ hb₂ := by
      dsimp only [inA, inB]
      rw [← QuotientGroup.mk_mul]; congr 1; ext; exact heq2.symm
    rw [hg1_mk, hg2_mk]
    calc (inA a₁ ha₁ * inB b₁ hb₁) * (inA a₂ ha₂ * inB b₂ hb₂)
        = inA a₁ ha₁ * (inB b₁ hb₁ * inA a₂ ha₂) * inB b₂ hb₂ := by group
      _ = inA a₁ ha₁ * (inA a₂ ha₂ * inB b₁ hb₁) * inB b₂ hb₂ := by
          rw [← hcomm_ab_mod a₂ ha₂ b₁ hb₁]
      _ = (inA a₁ ha₁ * inA a₂ ha₂) * (inB b₁ hb₁ * inB b₂ hb₂) := by group
      _ = (inA a₂ ha₂ * inA a₁ ha₁) * (inB b₂ hb₂ * inB b₁ hb₁) := by rw [ha12, hb12]
      _ = inA a₂ ha₂ * (inA a₁ ha₁ * inB b₂ hb₂) * inB b₁ hb₁ := by group
      _ = inA a₂ ha₂ * (inB b₂ hb₂ * inA a₁ ha₁) * inB b₁ hb₁ := by
          rw [hcomm_ab_mod a₁ ha₁ b₂ hb₂]
      _ = (inA a₂ ha₂ * inB b₂ hb₂) * (inA a₁ ha₁ * inB b₁ hb₁) := by group
  have hcomm_le : _root_.commutator ↥(A ⊔ B) ≤ N := by
    rw [_root_.commutator_def, commutator_le]
    intro x _ y _
    rw [← QuotientGroup.eq_one_iff]
    simp only [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [hquot_comm (QuotientGroup.mk x) (QuotientGroup.mk y),
      mul_assoc (QuotientGroup.mk y), mul_inv_cancel, mul_one, mul_inv_cancel]
  have hcomm_isMulComm : IsMulCommutative (_root_.commutator ↥(A ⊔ B)) :=
    ⟨⟨fun x y ↦ Subtype.ext (Subtype.ext (hM_comm x.1 (hcomm_le x.2) y.1 (hcomm_le y.2)).eq)⟩⟩
  refine ⟨⟨2, ?_⟩⟩
  rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, Subgroup.derivedSeries_zero,
    ← _root_.commutator_def]
  exact Subgroup.commutator_self_eq_bot_iff.mpr hcomm_isMulComm

/-- Every edge of the commuting graph $\mathrm{K}(G)$ is an edge of the normalising graph
$\Gamma(G)$. -/
theorem commutingGraph_le_normalisingGraph : commutingGraph G ≤ normalisingGraph G := by
  intro x y ⟨hne, hcomm⟩
  refine ⟨hne, Or.inl ?_⟩
  rw [zpowers_le]
  apply centralizer_le_normalizer
  rw [mem_centralizer_iff]
  intro z hz
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hz
  exact (hcomm.symm.zpow_right k).symm.eq

/-- Every edge of the normalising graph $\Gamma(G)$ is an edge of the permuting graph
$\Psi(G)$. -/
theorem normalisingGraph_le_permutingGraph : normalisingGraph G ≤ permutingGraph G := by
  intro x y ⟨hne, hnorm⟩
  refine ⟨hne, ?_⟩
  rcases hnorm with h | h
  · exact ArePermutable.of_le_normalizer_right h
  · exact ArePermutable.of_le_normalizer_left h

/-- Every edge of the permuting graph $\Psi(G)$ is an edge of the soluble graph $\Sigma(G)$. -/
theorem permutingGraph_le_solubleGraph : permutingGraph G ≤ solubleGraph G := by
  intro x y ⟨hne, hperm⟩
  refine ⟨hne, ?_⟩
  have hsup : closure ({x.1, y.1} : Set G) = zpowers x.1 ⊔ zpowers y.1 := by
    rw [← Set.singleton_union, closure_union, zpowers_eq_closure, zpowers_eq_closure]
  rw [hsup]
  exact ito_isSolvable_of_arePermutable hperm

/-- Every edge of the normalising graph $\Gamma(G)$ is an edge of the Engel graph
$\mathcal{E}(G)$. -/
theorem normalisingGraph_le_engelGraph : normalisingGraph G ≤ engelGraph G := by
  have hstep : ∀ a b : G, zpowers a ≤ normalizer (zpowers b : Set G) →
      iterCommutator (zpowers a) (zpowers b) 2 = ⊥ := by
    intro a b hnorm
    have h1 : ⁅zpowers a, zpowers b⁆ ≤ zpowers b := by
      rw [commutator_le]
      intro u hu v hv
      have hu' : u ∈ normalizer (zpowers b : Set G) := hnorm hu
      have hconj : u * v * u⁻¹ ∈ zpowers b := ((mem_normalizer_iff.mp hu') v).mp hv
      exact (zpowers b).mul_mem hconj ((zpowers b).inv_mem hv)
    have h2 : ⁅⁅zpowers a, zpowers b⁆, zpowers b⁆ ≤ ⁅zpowers b, zpowers b⁆ :=
      commutator_mono h1 le_rfl
    have h3 : ⁅zpowers b, zpowers b⁆ = ⊥ :=
      commutator_self_eq_bot_iff.mpr inferInstance
    exact le_bot_iff.mp (h2.trans h3.le)
  intro x y ⟨hne, hnorm⟩
  refine ⟨hne, ?_⟩
  rcases hnorm with h | h
  · exact Or.inl ⟨2, hstep y.1 x.1 h⟩
  · exact Or.inr ⟨2, hstep x.1 y.1 h⟩

end Hierarchy

/-! ### 3. Conjugation Automorphisms, Diameter Bounds, and Subset Distance -/

section ConnectivityAndDistance

variable {G : Type*} [Group G]

private lemma zpowers_conj (g u : G) :
    zpowers (g * u * g⁻¹) = (zpowers u).map (MulAut.conj g).toMonoidHom := by
  ext z
  simp only [mem_zpowers_iff, mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨u ^ k, ⟨k, rfl⟩, map_zpow (MulAut.conj g) u k⟩
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, (map_zpow (MulAut.conj g) u k).symm⟩

/-- Conjugation by $g \in G$ defines a graph automorphism of $\Gamma(G)$. -/
def normalisingGraphConjIso (g : G) : normalisingGraph G ≃g normalisingGraph G where
  toEquiv :=
    { toFun := fun x ↦ ⟨g * x.1 * g⁻¹, by simp [x.2]⟩
      invFun := fun x ↦ ⟨g⁻¹ * x.1 * g, by
        intro h
        apply x.2
        calc x.1 = g * (g⁻¹ * x.1 * g) * g⁻¹ := by group
          _ = g * 1 * g⁻¹ := by rw [h]
          _ = 1 := by group⟩
      left_inv := fun x ↦ Subtype.ext (by group)
      right_inv := fun x ↦ Subtype.ext (by group) }
  map_rel_iff' := by
    intro x y
    simp only [normalisingGraph_adj, Equiv.coe_fn_mk, zpowers_conj]
    have hnorm_iff : ∀ a b : G,
        (zpowers a).map (MulAut.conj g).toMonoidHom ≤
          normalizer ((zpowers b).map (MulAut.conj g).toMonoidHom : Set G) ↔
        a ∈ normalizer (zpowers b : Set G) := by
      intro a b
      rw [Subgroup.map_le_iff_le_comap, zpowers_le, Subgroup.mem_comap,
        mem_normalizer_iff, mem_normalizer_iff]
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mem_map]
      constructor
      · intro h u
        have hu := h (g * u * g⁻¹)
        constructor
        · intro hub
          obtain ⟨v, hv, hveq⟩ := hu.mp ⟨u, hub, rfl⟩
          have hv' : v = a * u * a⁻¹ := by
            calc v = g⁻¹ * (g * v * g⁻¹) * g := by group
              _ = g⁻¹ * ((g * a * g⁻¹) * (g * u * g⁻¹) * (g * a * g⁻¹)⁻¹) * g := by rw [hveq]
              _ = a * u * a⁻¹ := by group
          rwa [hv'] at hv
        · intro hub
          have hconj : g * (a * u * a⁻¹) * g⁻¹ =
              (g * a * g⁻¹) * (g * u * g⁻¹) * (g * a * g⁻¹)⁻¹ := by group
          obtain ⟨v, hv, hveq⟩ := hu.mpr ⟨a * u * a⁻¹, hub, hconj⟩
          have hv' : v = u := by
            calc v = g⁻¹ * (g * v * g⁻¹) * g := by group
              _ = g⁻¹ * (g * u * g⁻¹) * g := by rw [hveq]
              _ = u := by group
          rwa [hv'] at hv
      · intro h z
        constructor
        · rintro ⟨u, hu, rfl⟩
          refine ⟨a * u * a⁻¹, (h u).mp hu, by group⟩
        · rintro ⟨v, hv, hveq⟩
          have hveq' : v = a * (g⁻¹ * z * g) * a⁻¹ := by
            calc v = g⁻¹ * (g * v * g⁻¹) * g := by group
              _ = g⁻¹ * ((g * a * g⁻¹) * z * (g * a * g⁻¹)⁻¹) * g := by rw [hveq]
              _ = a * (g⁻¹ * z * g) * a⁻¹ := by group
          refine ⟨g⁻¹ * z * g, (h _).mpr (hveq' ▸ hv), by group⟩
    rw [hnorm_iff y.1 x.1, hnorm_iff x.1 y.1, ← zpowers_le, ← zpowers_le]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro hne hxy
      exact hne (Subtype.ext (by rw [hxy]))
    · intro hne hxy
      apply hne
      ext
      have hval : g * x.1 * g⁻¹ = g * y.1 * g⁻¹ := congrArg Subtype.val hxy
      calc x.1 = g⁻¹ * (g * x.1 * g⁻¹) * g := by group
        _ = g⁻¹ * (g * y.1 * g⁻¹) * g := by rw [hval]
        _ = y.1 := by group

/-- Conjugation by $g \in G$ defines a graph automorphism of $\Psi(G)$. -/
def permutingGraphConjIso (g : G) : permutingGraph G ≃g permutingGraph G where
  toEquiv := (normalisingGraphConjIso g).toEquiv
  map_rel_iff' := by
    intro x y
    simp only [permutingGraph_adj, normalisingGraphConjIso, Equiv.coe_fn_mk, zpowers_conj]
    have hperm :
        ArePermutable ((zpowers x.1).map (MulAut.conj g).toMonoidHom)
          ((zpowers y.1).map (MulAut.conj g).toMonoidHom) ↔
        ArePermutable (zpowers x.1) (zpowers y.1) :=
      arePermutable_map_mulEquiv_iff (MulAut.conj g) (zpowers x.1) (zpowers y.1)
    rw [hperm]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro hne hxy
      exact hne (Subtype.ext (by rw [hxy]))
    · intro hne hxy
      apply hne
      ext
      have hval : g * x.1 * g⁻¹ = g * y.1 * g⁻¹ := congrArg Subtype.val hxy
      calc x.1 = g⁻¹ * (g * x.1 * g⁻¹) * g := by group
        _ = g⁻¹ * (g * y.1 * g⁻¹) * g := by rw [hval]
        _ = y.1 := by group

/-- If $G$ has a non-trivial normal cyclic subgroup $C \trianglelefteq G$, then $\Gamma(G)$ is
connected (when $G$ is non-trivial) and has diameter at most $2$. -/
theorem normalisingGraph_diam_le_two_of_exists_normal_isCyclic [Nontrivial G]
    (hC : ∃ C : Subgroup G, C.Normal ∧ IsCyclic C ∧ C ≠ ⊥) :
    (normalisingGraph G).Connected ∧ (normalisingGraph G).diam ≤ 2 := by
  obtain ⟨C, hCnorm, hCcyc, hCne⟩ := hC
  obtain ⟨⟨c, hcC⟩, hc1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hCne
  have hc_ne : c ≠ 1 := fun h ↦ hc1 (Subtype.ext h)
  let v₀ : NonTrivialElem G := ⟨c, hc_ne⟩
  have hadj : ∀ x : NonTrivialElem G, x ≠ v₀ → (normalisingGraph G).Adj x v₀ := by
    intro x hxv
    refine ⟨hxv, Or.inr ?_⟩
    rw [zpowers_le, mem_normalizer_iff]
    intro u
    have hauto_zpowers : ∀ ψ : MulAut C,
        (zpowers (⟨c, hcC⟩ : C)).map ψ.toMonoidHom ≤ zpowers (⟨c, hcC⟩ : C) := by
      intro ψ
      rw [Subgroup.map_le_iff_le_comap, zpowers_le, Subgroup.mem_comap]
      obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := C)
      obtain ⟨m, hm⟩ := hg₀ ⟨c, hcC⟩
      obtain ⟨k, hk⟩ := hg₀ (ψ g₀)
      dsimp only at hm hk
      have hψc : ψ ⟨c, hcC⟩ = (⟨c, hcC⟩ : C) ^ k := by
        rw [← hm, map_zpow, ← hk, ← zpow_mul, mul_comm, zpow_mul]
      change ψ ⟨c, hcC⟩ ∈ zpowers (⟨c, hcC⟩ : C)
      rw [hψc]
      exact mem_zpowers_iff.mpr ⟨k, rfl⟩
    have hmap_eq : (zpowers c).map (MulAut.conj x.1).toMonoidHom = zpowers c := by
      let φ : MulAut C :=
        { toEquiv :=
            { toFun := fun a ↦ ⟨x.1 * a.1 * x.1⁻¹, hCnorm.conj_mem a.1 a.2 x.1⟩
              invFun := fun a ↦ ⟨x.1⁻¹ * a.1 * x.1, by
                have := hCnorm.conj_mem a.1 a.2 x.1⁻¹
                simpa using this⟩
              left_inv := fun a ↦ Subtype.ext (by group)
              right_inv := fun a ↦ Subtype.ext (by group) }
          map_mul' := fun a b ↦ Subtype.ext (by
            change x.1 * (a.1 * b.1) * x.1⁻¹ = (x.1 * a.1 * x.1⁻¹) * (x.1 * b.1 * x.1⁻¹)
            group) }
      ext z
      simp only [mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hwC : w ∈ C := (zpowers_le.mpr hcC) hw
        have hw' : (⟨w, hwC⟩ : C) ∈ zpowers (⟨c, hcC⟩ : C) := by
          obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hw
          exact ⟨k, Subtype.ext hk⟩
        have himg : φ ⟨w, hwC⟩ ∈ zpowers (⟨c, hcC⟩ : C) :=
          hauto_zpowers φ ⟨⟨w, hwC⟩, hw', rfl⟩
        obtain ⟨k, hk⟩ := mem_zpowers_iff.mp himg
        exact ⟨k, congrArg Subtype.val hk⟩
      · intro hz
        have hzC : z ∈ C := (zpowers_le.mpr hcC) hz
        have hz' : (⟨z, hzC⟩ : C) ∈ zpowers (⟨c, hcC⟩ : C) := by
          obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hz
          exact ⟨k, Subtype.ext hk⟩
        have himg : φ.symm ⟨z, hzC⟩ ∈ zpowers (⟨c, hcC⟩ : C) :=
          hauto_zpowers φ.symm ⟨⟨z, hzC⟩, hz', rfl⟩
        obtain ⟨k, hk⟩ := mem_zpowers_iff.mp himg
        refine ⟨(φ.symm ⟨z, hzC⟩).1, ⟨k, congrArg Subtype.val hk⟩, ?_⟩
        exact congrArg Subtype.val (φ.apply_symm_apply ⟨z, hzC⟩)
    constructor
    · intro hu
      rw [← hmap_eq]
      exact ⟨u, hu, rfl⟩
    · intro hu
      rw [← hmap_eq] at hu
      rcases hu with ⟨w, hw, hweq⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hweq
      have hwu : w = u := by
        calc w = x.1⁻¹ * (x.1 * w * x.1⁻¹) * x.1 := by group
          _ = x.1⁻¹ * (x.1 * u * x.1⁻¹) * x.1 := by rw [hweq]
          _ = u := by group
      rwa [hwu] at hw
  have hed : ∀ x y : NonTrivialElem G, (normalisingGraph G).edist x y ≤ 2 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp
    by_cases hxv : x = v₀
    · subst hxv
      have hadj' : (normalisingGraph G).Adj v₀ y := (hadj y (Ne.symm hxy)).symm
      exact ((normalisingGraph G).edist_le hadj'.toWalk).trans (by simp)
    by_cases hyv : y = v₀
    · subst hyv
      exact ((normalisingGraph G).edist_le (hadj x hxv).toWalk).trans (by simp)
    have h1 : (normalisingGraph G).edist x v₀ ≤ 1 :=
      (normalisingGraph G).edist_le (hadj x hxv).toWalk
    have h2 : (normalisingGraph G).edist v₀ y ≤ 1 :=
      (normalisingGraph G).edist_le (hadj y hyv).symm.toWalk
    calc (normalisingGraph G).edist x y
        ≤ (normalisingGraph G).edist x v₀ + (normalisingGraph G).edist v₀ y :=
          (normalisingGraph G).edist_triangle
      _ ≤ 1 + 1 := add_le_add h1 h2
      _ = 2 := rfl
  have hediam : (normalisingGraph G).ediam ≤ 2 := SimpleGraph.ediam_le_of_edist_le hed
  have hediam_ne : (normalisingGraph G).ediam ≠ ⊤ :=
    ne_top_of_le_ne_top (by decide) hediam
  refine ⟨SimpleGraph.connected_of_ediam_ne_top hediam_ne, ?_⟩
  exact ENat.toNat_le_of_le_natCast hediam

/-- If $Z(G) \ne \bot$, then $\Gamma(G)$ is connected (when $G$ is non-trivial) and has diameter
at most $2$. -/
theorem normalisingGraph_diam_le_two_of_center_ne_bot [Nontrivial G]
    (hZ : center G ≠ ⊥) :
    (normalisingGraph G).Connected ∧ (normalisingGraph G).diam ≤ 2 := by
  obtain ⟨⟨z, hzZ⟩, hz1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hZ
  refine normalisingGraph_diam_le_two_of_exists_normal_isCyclic ⟨zpowers z, ?_, inferInstance, ?_⟩
  · constructor
    intro u hu g
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hu
    have hcomm : Commute g z := mem_center_iff.mp hzZ g
    rw [(hcomm.zpow_right k).eq]
    have : z ^ k * g * g⁻¹ = z ^ k := by group
    rw [this]
    exact mem_zpowers_iff.mpr ⟨k, rfl⟩
  · intro hbot
    apply hz1
    ext
    exact Subgroup.mem_bot.mp (hbot ▸ mem_zpowers z)

/-- Every non-trivial nilpotent group has connected normalising graph of diameter at most $2$. -/
theorem normalisingGraph_diam_le_two_of_isNilpotent [Nontrivial G]
    [Group.IsNilpotent G] :
    (normalisingGraph G).Connected ∧ (normalisingGraph G).diam ≤ 2 :=
  normalisingGraph_diam_le_two_of_center_ne_bot (Group.IsNilpotent.center_ne_bot G)

/-- Extended distance $\mathrm{edist}(x, H) = \inf_{h \in H} \mathrm{edist}(x, h)$ in a simple
graph. -/
noncomputable def setEdist {V : Type*} (Γ : SimpleGraph V) (x : V) (H : Set V) : ℕ∞ :=
  ⨅ h ∈ H, Γ.edist x h

/-- Natural-number distance $d(x, H) = \mathrm{toNat}(\mathrm{edist}(x, H))$ from a vertex $x$ to a
subset $H$. -/
noncomputable def setDist {V : Type*} (Γ : SimpleGraph V) (x : V) (H : Set V) : ℕ :=
  (setEdist Γ x H).toNat

/-- Non-trivial elements of a subgroup $H \le G$, viewed as a subset of $G^{\#}$. -/
def subgroupVerts (H : Subgroup G) : Set (NonTrivialElem G) :=
  {x : NonTrivialElem G | x.1 ∈ H}

@[simp]
theorem mem_subgroupVerts {H : Subgroup G} {x : NonTrivialElem G} :
    x ∈ subgroupVerts H ↔ x.1 ∈ H := Iff.rfl

/-- If $H \ne \bot$, then `subgroupVerts H` is nonempty. -/
theorem subgroupVerts_nonempty {H : Subgroup G} (hH : H ≠ ⊥) : (subgroupVerts H).Nonempty := by
  obtain ⟨⟨h, hh⟩, hne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hH
  exact ⟨⟨h, fun h1 ↦ hne (Subtype.ext h1)⟩, hh⟩

/-- If $x$ and $y$ commute, then their extended distance in $\Gamma(G)$ is at most $1$. -/
theorem normalisingGraph_edist_le_one_of_commute {x y : NonTrivialElem G}
    (hcomm : Commute x.1 y.1) : (normalisingGraph G).edist x y ≤ 1 := by
  by_cases hxy : x = y
  · subst hxy; simp
  · exact (normalisingGraph G).edist_le
      (commutingGraph_le_normalisingGraph (G := G) ⟨hxy, hcomm⟩).toWalk

/-- If $y \in \langle x \rangle$, then their extended distance in $\Gamma(G)$ is at most $1$. -/
theorem normalisingGraph_edist_le_one_of_mem_zpowers {x y : NonTrivialElem G}
    (hy : y.1 ∈ zpowers x.1) : (normalisingGraph G).edist x y ≤ 1 := by
  by_cases hxy : x = y
  · subst hxy; simp
  · exact (normalisingGraph G).edist_le (normalisingGraph_adj_of_mem_zpowers hxy hy).toWalk

/-- If $y \in N_G(\langle x \rangle)$, then their extended distance in $\Gamma(G)$ is at most
$1$. -/
theorem normalisingGraph_edist_le_one_of_mem_normalizer {x y : NonTrivialElem G}
    (hy : y.1 ∈ normalizer (zpowers x.1 : Set G)) : (normalisingGraph G).edist x y ≤ 1 := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hadj : (normalisingGraph G).Adj x y := ⟨hxy, Or.inl (zpowers_le.mpr hy)⟩
    exact (normalisingGraph G).edist_le hadj.toWalk

/-- On a nonempty subset $H$, `setEdist Γ x H` is attained at some $h \in H$. -/
theorem exists_edist_eq_setEdist {V : Type*} (Γ : SimpleGraph V) (x : V) {H : Set V}
    (hH : H.Nonempty) : ∃ h ∈ H, Γ.edist x h = setEdist Γ x H := by
  have hS : ((fun h ↦ Γ.edist x h) '' H).Nonempty := hH.image _
  have hmem : sInf ((fun h ↦ Γ.edist x h) '' H) ∈ (fun h ↦ Γ.edist x h) '' H :=
    csInf_mem hS
  rcases hmem with ⟨h, hh, heq⟩
  dsimp only at heq
  refine ⟨h, hh, ?_⟩
  rw [heq, setEdist, sInf_image]

/-- If $h \in H$ and $\Gamma.\mathrm{edist}\ x\ h \le k$, then
$\mathrm{setEdist}\ \Gamma\ x\ H \le k$. -/
theorem setEdist_le_of_mem {V : Type*} {Γ : SimpleGraph V} {x h : V} {H : Set V}
    (hh : h ∈ H) {k : ℕ∞} (hk : Γ.edist x h ≤ k) : setEdist Γ x H ≤ k :=
  (iInf₂_le h hh).trans hk

/-- If $h \in H$ and $\Gamma.\mathrm{edist}\ x\ h \le (k : \mathbb{N})$, then
$\mathrm{setDist}\ \Gamma\ x\ H \le k$. -/
theorem setDist_le_of_mem {V : Type*} {Γ : SimpleGraph V} {x h : V} {H : Set V}
    (hh : h ∈ H) {k : ℕ} (hk : Γ.edist x h ≤ k) : setDist Γ x H ≤ k :=
  ENat.toNat_le_of_le_natCast (setEdist_le_of_mem hh hk)

/-- If $x \in H$, then $\mathrm{setDist}\ \Gamma\ x\ H = 0$. -/
theorem setDist_eq_zero_of_mem {V : Type*} {Γ : SimpleGraph V} {x : V} {H : Set V}
    (hx : x ∈ H) : setDist Γ x H = 0 :=
  Nat.eq_zero_of_le_zero (setDist_le_of_mem hx (by simp))

/-- If $x$ is adjacent to some $h \in H$, then $\mathrm{setDist}\ \Gamma\ x\ H \le 1$. -/
theorem setDist_le_one_of_adj {V : Type*} {Γ : SimpleGraph V} {x h : V} {H : Set V}
    (hh : h ∈ H) (hadj : Γ.Adj x h) : setDist Γ x H ≤ 1 :=
  setDist_le_of_mem hh (Γ.edist_le hadj.toWalk)

/-- Triangle inequality for `setEdist`: $\mathrm{setEdist}(x, H) \le \mathrm{edist}(x, y) +
\mathrm{setEdist}(y, H)$. -/
theorem setEdist_le_edist_add_setEdist {V : Type*} (Γ : SimpleGraph V) (x y : V) (H : Set V) :
    setEdist Γ x H ≤ Γ.edist x y + setEdist Γ y H := by
  by_cases hH : H.Nonempty
  · obtain ⟨h, hh, heq⟩ := exists_edist_eq_setEdist Γ y hH
    calc setEdist Γ x H ≤ Γ.edist x h := iInf₂_le h hh
      _ ≤ Γ.edist x y + Γ.edist y h := Γ.edist_triangle
      _ = Γ.edist x y + setEdist Γ y H := by rw [heq]
  · rw [Set.not_nonempty_iff_eq_empty.mp hH]
    simp [setEdist]

/-- If $x$ is adjacent to $y$ and $\mathrm{setEdist}(y, H) \le (k : \mathbb{N})$, then
$\mathrm{setDist}(x, H) \le k + 1$. -/
theorem setDist_le_succ_of_adj {V : Type*} {Γ : SimpleGraph V} {x y : V} {H : Set V}
    (hadj : Γ.Adj x y) {k : ℕ} (hk : setEdist Γ y H ≤ k) : setDist Γ x H ≤ k + 1 := by
  refine ENat.toNat_le_of_le_natCast ?_
  calc setEdist Γ x H ≤ Γ.edist x y + setEdist Γ y H := setEdist_le_edist_add_setEdist Γ x y H
    _ ≤ (1 : ℕ∞) + (k : ℕ∞) := add_le_add (Γ.edist_le hadj.toWalk) hk
    _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; ring

end ConnectivityAndDistance

end Papers.arxiv_2411_19837
