module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Bardakov, A. L. Iskra, "Orders of
   products of horizontal class transpositions", arXiv:2409.13341,
   https://arxiv.org/abs/2409.13341. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.ClassTransposition
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.Linarith

/-!
# Component Graph Definitions and Valence Lemma

This module defines the bipartite component graph $\Gamma(\tau_1, \tau_2)$ from Section 4 of
V. G. Bardakov and A. L. Iskra, *Orders of products of horizontal class transpositions*
(`arXiv:2409.13341`), together with its evaluation map $\mu$, edge API, and valence lemma.

## Main declarations

- `permSupport`, `ClassTranspositionSpec` (`ofParams`, `horiz`, `toPerm`, `benchZeroTwoOneTwo`,
  `benchOblique`): permutation support and specification bundle.
- `CTVertex` (`equivSum`, `isLeft`, `swap`), `ctVertexMu`, `ctVertexMu_injOn_left`,
  `ctVertexMu_injOn_right`, `ctVertexMu_image_left`, `ctVertexMu_image_right`,
  `ctVertexMu_range`: bipartite vertex set $V = V_1 \sqcup V_2$ and support map $\mu$.
- `ctType1Adj`, `type2Neighbor`, `ctType2Adj`, `ctGraph`, `ctGraphIsoSwap`: undirected simple
  graph $\Gamma(\tau_1, \tau_2)$ and `(s₁, s₂) ↔ (s₂, s₁)` swap isomorphism.
- `type1Neighbor?`, `ctGraph_degree_one_or_two`, `ctGraph_neighborSet_ncard_eq_one_iff`,
  `ctGraph_neighborSet_ncard_eq_two_iff`, `ctGraph_neighborSet_ncard_eq_one_or_two`: unique
  type-1 neighbor and valence 1 or 2 characterization at every vertex (Lemma 2).

## Source correspondence

- `main.tex`, Section 4: lines 370–411
  (graph $\Gamma(\tau_1, \tau_2)$ and Lemma 2).
-/

@[expose] public section

namespace Papers.arxiv_2409_13341

open Equiv Function

/-- Permutation support $\{z \in \mathbb{Z} \mid \sigma(z) \ne z\}$ of a permutation of
$\mathbb{Z}$. -/
def permSupport (σ : Perm ℤ) : Set ℤ := {z : ℤ | σ z ≠ z}

theorem permSupport_def (σ : Perm ℤ) : permSupport σ = {z : ℤ | σ z ≠ z} := rfl
@[simp] theorem mem_permSupport (σ : Perm ℤ) (z : ℤ) : z ∈ permSupport σ ↔ σ z ≠ z := Iff.rfl

/-! ### 1. Specification bundle for class transpositions -/

/-- Specification of a class transposition $\tau_{r_1(m_1), r_2(m_2)} \in \mathrm{Perm}(\mathbb{Z})$
with positive moduli and disjoint residue classes. -/
@[ext]
structure ClassTranspositionSpec where
  /-- First residue representative. -/
  r₁ : ℤ
  /-- First modulus (positive). -/
  m₁ : ℕ
  /-- Second residue representative. -/
  r₂ : ℤ
  /-- Second modulus (positive). -/
  m₂ : ℕ
  /-- Positivity of the first modulus. -/
  hm₁ : 0 < m₁
  /-- Positivity of the second modulus. -/
  hm₂ : 0 < m₂
  /-- Disjointness of the two residue classes. -/
  hdisj : Disjoint (Int.residueClass r₁ m₁) (Int.residueClass r₂ m₂)

namespace ClassTranspositionSpec

/-- Construct a `ClassTranspositionSpec` from explicit general residue-class parameters. -/
def ofParams (r₁ : ℤ) (m₁ : ℕ) (r₂ : ℤ) (m₂ : ℕ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdisj : Disjoint (Int.residueClass r₁ m₁) (Int.residueClass r₂ m₂)) :
    ClassTranspositionSpec := ⟨r₁, m₁, r₂, m₂, hm₁, hm₂, hdisj⟩

/-- Construct a `ClassTranspositionSpec` from a horizontal class transposition modulo `n` with
distinct residues `r₁ ≠ r₂ : Fin n`. -/
def horiz (n : ℕ) (r₁ r₂ : Fin n) (hne : r₁ ≠ r₂) : ClassTranspositionSpec where
  r₁ := (r₁ : ℤ); m₁ := n; r₂ := (r₂ : ℤ); m₂ := n
  hm₁ := r₁.pos; hm₂ := r₂.pos; hdisj := Int.disjoint_residueClass_of_fin_ne hne

theorem horiz_def (n : ℕ) (r₁ r₂ : Fin n) (hne : r₁ ≠ r₂) :
    horiz n r₁ r₂ hne =
      { r₁ := (r₁ : ℤ), m₁ := n, r₂ := (r₂ : ℤ), m₂ := n,
        hm₁ := r₁.pos, hm₂ := r₂.pos,
        hdisj := Int.disjoint_residueClass_of_fin_ne hne } := rfl

/-- The underlying permutation $\tau_{r_1(m_1), r_2(m_2)} \in \mathrm{Perm}(\mathbb{Z})$. -/
def toPerm (s : ClassTranspositionSpec) : Perm ℤ :=
  Perm.classTransposition s.r₁ s.m₁ s.r₂ s.m₂ s.hm₁ s.hm₂ s.hdisj
theorem toPerm_def (s : ClassTranspositionSpec) :
    s.toPerm = Perm.classTransposition s.r₁ s.m₁ s.r₂ s.m₂ s.hm₁ s.hm₂ s.hdisj := rfl
@[simp] theorem toPerm_symm (s : ClassTranspositionSpec) : s.toPerm.symm = s.toPerm := rfl
@[simp] theorem toPerm_inv (s : ClassTranspositionSpec) : s.toPerm⁻¹ = s.toPerm := rfl
@[simp] theorem toPerm_mul_self (s : ClassTranspositionSpec) : s.toPerm * s.toPerm = 1 :=
  Perm.classTransposition_mul_self _ _ _ _ _ _ _
@[simp] theorem toPerm_apply_apply (s : ClassTranspositionSpec) (z : ℤ) :
    s.toPerm (s.toPerm z) = z := by rw [← Perm.mul_apply, toPerm_mul_self, Perm.one_apply]
@[simp, grind =] theorem toPerm_apply_left (s : ClassTranspositionSpec) (k : ℤ) :
    s.toPerm (s.r₁ + k * (s.m₁ : ℤ)) = s.r₂ + k * (s.m₂ : ℤ) :=
  Perm.classTransposition_apply_left _ _ _ _ _ _ _ k
@[simp, grind =] theorem toPerm_apply_right (s : ClassTranspositionSpec) (k : ℤ) :
    s.toPerm (s.r₂ + k * (s.m₂ : ℤ)) = s.r₁ + k * (s.m₁ : ℤ) :=
  Perm.classTransposition_apply_right _ _ _ _ _ _ _ k

theorem toPerm_apply_of_notMem (s : ClassTranspositionSpec) {z : ℤ}
    (hz₁ : z ∉ Int.residueClass s.r₁ s.m₁) (hz₂ : z ∉ Int.residueClass s.r₂ s.m₂) :
    s.toPerm z = z :=
  Perm.classTransposition_apply_of_notMem _ _ _ _ _ _ _ hz₁ hz₂

theorem toPerm_ne_self_iff (s : ClassTranspositionSpec) (z : ℤ) :
    s.toPerm z ≠ z ↔ z ∈ Int.residueClass s.r₁ s.m₁ ∪ Int.residueClass s.r₂ s.m₂ := by
  constructor
  · intro hne; by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    exact hne (s.toPerm_apply_of_notMem hnot.1 hnot.2)
  · rintro (hz₁ | hz₂)
    · obtain ⟨k, rfl⟩ := Int.mem_residueClass_iff.mp hz₁; rw [s.toPerm_apply_left]
      intro h; exact Set.disjoint_right.mp s.hdisj (Int.add_mul_mem_residueClass s.r₂ k s.m₂)
        (h ▸ Int.add_mul_mem_residueClass s.r₁ k s.m₁)
    · obtain ⟨k, rfl⟩ := Int.mem_residueClass_iff.mp hz₂; rw [s.toPerm_apply_right]
      intro h; exact Set.disjoint_left.mp s.hdisj (Int.add_mul_mem_residueClass s.r₁ k s.m₁)
        (h ▸ Int.add_mul_mem_residueClass s.r₂ k s.m₂)

@[simp] theorem permSupport_toPerm (s : ClassTranspositionSpec) :
    permSupport s.toPerm = Int.residueClass s.r₁ s.m₁ ∪ Int.residueClass s.r₂ s.m₂ := by
  ext z; exact s.toPerm_ne_self_iff z

theorem toPerm_apply_eq_self_of_notMem (s : ClassTranspositionSpec) {z : ℤ}
    (hz : z ∉ permSupport s.toPerm) : s.toPerm z = z := by
  by_contra hne; exact hz ((mem_permSupport s.toPerm z).mpr hne)

theorem horiz_toPerm (n : ℕ) (r₁ r₂ : Fin n) (hne : r₁ ≠ r₂) :
    (horiz n r₁ r₂ hne).toPerm = Perm.horizClassTransposition n r₁ r₂ :=
  (Perm.horizClassTransposition_eq_classTransposition hne).symm

/-- Benchmark instantiation of `ClassTranspositionSpec` on $\tau_{0(2), 1(2)}$. -/
def benchZeroTwoOneTwo : ClassTranspositionSpec := horiz 2 0 1 (by decide)

/-- Benchmark instantiation of `ClassTranspositionSpec` on $\tau_{0(2), 1(4)}$. -/
def benchOblique : ClassTranspositionSpec :=
  ofParams 0 2 1 4 (by omega) (by omega) <| by
    rw [Set.disjoint_left]; rintro z ⟨k, hk⟩ ⟨l, hl⟩; omega

end ClassTranspositionSpec

/-! ### 2. Vertex set `V = V₁ ⊔ V₂` and evaluation map `μ` -/

/-- Vertex set $V = V_1 \sqcup V_2$ of the component graph $\Gamma(\tau_1, \tau_2)$. -/
inductive CTVertex : Type
  | a (k : ℤ) | b (k : ℤ) | c (l : ℤ) | d (l : ℤ)
  deriving DecidableEq

namespace CTVertex

instance : Inhabited CTVertex := ⟨.a 0⟩

/-- Explicit equivalence `CTVertex ≃ (ℤ ⊕ ℤ) ⊕ (ℤ ⊕ ℤ)`. -/
def equivSum : CTVertex ≃ (ℤ ⊕ ℤ) ⊕ (ℤ ⊕ ℤ) where
  toFun
    | .a k => Sum.inl (Sum.inl k) | .b k => Sum.inl (Sum.inr k)
    | .c l => Sum.inr (Sum.inl l) | .d l => Sum.inr (Sum.inr l)
  invFun
    | Sum.inl (Sum.inl k) => .a k | Sum.inl (Sum.inr k) => .b k
    | Sum.inr (Sum.inl l) => .c l | Sum.inr (Sum.inr l) => .d l
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with (x | x) | (x | x) <;> rfl

instance : Countable CTVertex := Countable.of_equiv _ equivSum.symm
/-- Side indicator `true` for $V_1 = \{a_k, b_k\}$ and `false` for $V_2 = \{c_l, d_l\}$. -/
def isLeft : CTVertex → Bool
  | .a _ => true | .b _ => true | .c _ => false | .d _ => false
@[simp] theorem isLeft_a (k : ℤ) : (CTVertex.a k).isLeft = true := rfl
@[simp] theorem isLeft_b (k : ℤ) : (CTVertex.b k).isLeft = true := rfl
@[simp] theorem isLeft_c (l : ℤ) : (CTVertex.c l).isLeft = false := rfl
@[simp] theorem isLeft_d (l : ℤ) : (CTVertex.d l).isLeft = false := rfl
/-- Swap involution $V_1 \leftrightarrow V_2$ exchanging $a_k \leftrightarrow c_k$ and
$b_k \leftrightarrow d_k$. -/
def swap : CTVertex → CTVertex
  | .a k => .c k | .b k => .d k | .c l => .a l | .d l => .b l
@[simp] theorem swap_a (k : ℤ) : (CTVertex.a k).swap = .c k := rfl
@[simp] theorem swap_b (k : ℤ) : (CTVertex.b k).swap = .d k := rfl
@[simp] theorem swap_c (l : ℤ) : (CTVertex.c l).swap = .a l := rfl
@[simp] theorem swap_d (l : ℤ) : (CTVertex.d l).swap = .b l := rfl
@[simp] theorem swap_swap (v : CTVertex) : v.swap.swap = v := by cases v <;> rfl
theorem swap_involutive : Function.Involutive swap := swap_swap
theorem swap_injective : Function.Injective swap := swap_involutive.injective
@[simp] theorem isLeft_swap (v : CTVertex) : v.swap.isLeft = !v.isLeft := by cases v <;> rfl
end CTVertex

/-- Evaluation map $\mu : V \to \mathbb{Z}$ sending $a_k \mapsto r_1 + k m_1$,
$b_k \mapsto r_2 + k m_2$, $c_l \mapsto r_3 + l m_3$, and $d_l \mapsto r_4 + l m_4$. -/
def ctVertexMu (s₁ s₂ : ClassTranspositionSpec) : CTVertex → ℤ
  | .a k => s₁.r₁ + k * (s₁.m₁ : ℤ) | .b k => s₁.r₂ + k * (s₁.m₂ : ℤ)
  | .c l => s₂.r₁ + l * (s₂.m₁ : ℤ) | .d l => s₂.r₂ + l * (s₂.m₂ : ℤ)

@[simp, grind =] theorem ctVertexMu_a (s₁ s₂ : ClassTranspositionSpec) (k : ℤ) :
    ctVertexMu s₁ s₂ (.a k) = s₁.r₁ + k * (s₁.m₁ : ℤ) := rfl
@[simp, grind =] theorem ctVertexMu_b (s₁ s₂ : ClassTranspositionSpec) (k : ℤ) :
    ctVertexMu s₁ s₂ (.b k) = s₁.r₂ + k * (s₁.m₂ : ℤ) := rfl
@[simp, grind =] theorem ctVertexMu_c (s₁ s₂ : ClassTranspositionSpec) (l : ℤ) :
    ctVertexMu s₁ s₂ (.c l) = s₂.r₁ + l * (s₂.m₁ : ℤ) := rfl
@[simp, grind =] theorem ctVertexMu_d (s₁ s₂ : ClassTranspositionSpec) (l : ℤ) :
    ctVertexMu s₁ s₂ (.d l) = s₂.r₂ + l * (s₂.m₂ : ℤ) := rfl
@[simp] theorem ctVertexMu_swap (s₁ s₂ : ClassTranspositionSpec) (v : CTVertex) :
    ctVertexMu s₂ s₁ v.swap = ctVertexMu s₁ s₂ v := by cases v <;> rfl

/-- $\mu$ is injective on $V_1 = \{v \mid v.\mathrm{isLeft}\}$. -/
theorem ctVertexMu_injOn_left (s₁ s₂ : ClassTranspositionSpec) :
    Set.InjOn (ctVertexMu s₁ s₂) {v : CTVertex | v.isLeft} := by
  intro u hu v hv heq
  have hm₁ : (s₁.m₁ : ℤ) ≠ 0 := (Int.natCast_pos.mpr s₁.hm₁).ne'
  have hm₂ : (s₁.m₂ : ℤ) ≠ 0 := (Int.natCast_pos.mpr s₁.hm₂).ne'
  match u, v with
  | .a k₁, .a k₂ => exact congrArg CTVertex.a (mul_right_cancel₀ hm₁ (by simpa using heq))
  | .b k₁, .b k₂ => exact congrArg CTVertex.b (mul_right_cancel₀ hm₂ (by simpa using heq))
  | .a k₁, .b k₂ =>
    simp only [ctVertexMu_a, ctVertexMu_b] at heq
    exact False.elim (Set.disjoint_left.mp s₁.hdisj
      (Int.add_mul_mem_residueClass s₁.r₁ k₁ s₁.m₁)
      (heq ▸ Int.add_mul_mem_residueClass s₁.r₂ k₂ s₁.m₂))
  | .b k₁, .a k₂ =>
    simp only [ctVertexMu_b, ctVertexMu_a] at heq
    exact False.elim (Set.disjoint_left.mp s₁.hdisj
      (heq ▸ Int.add_mul_mem_residueClass s₁.r₁ k₂ s₁.m₁)
      (Int.add_mul_mem_residueClass s₁.r₂ k₁ s₁.m₂))
  | .c _, _ | .d _, _ => simp at hu
  | _, .c _ | _, .d _ => simp at hv

/-- $\mu$ is injective on $V_2 = \{v \mid \neg v.\mathrm{isLeft}\}$. -/
theorem ctVertexMu_injOn_right (s₁ s₂ : ClassTranspositionSpec) :
    Set.InjOn (ctVertexMu s₁ s₂) {v : CTVertex | ¬v.isLeft} := by
  intro u hu v hv heq; apply CTVertex.swap_injective
  exact ctVertexMu_injOn_left s₂ s₁ (by simpa using hu) (by simpa using hv) (by simpa using heq)

/-- Image of $V_1$ under $\mu$ equals the permutation support of `s₁.toPerm`. -/
theorem ctVertexMu_image_left (s₁ s₂ : ClassTranspositionSpec) :
    ctVertexMu s₁ s₂ '' {v : CTVertex | v.isLeft} = permSupport s₁.toPerm := by
  rw [ClassTranspositionSpec.permSupport_toPerm]
  ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union, Int.mem_residueClass_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    cases v <;> simp at hv <;> [exact Or.inl ⟨_, rfl⟩; exact Or.inr ⟨_, rfl⟩]
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨.a k, rfl, rfl⟩
    · exact ⟨.b k, rfl, rfl⟩

/-- Image of $V_2$ under $\mu$ equals the permutation support of `s₂.toPerm`. -/
theorem ctVertexMu_image_right (s₁ s₂ : ClassTranspositionSpec) :
    ctVertexMu s₁ s₂ '' {v : CTVertex | ¬v.isLeft} = permSupport s₂.toPerm := by
  rw [ClassTranspositionSpec.permSupport_toPerm]
  ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union, Int.mem_residueClass_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    cases v <;> simp at hv <;> [exact Or.inl ⟨_, rfl⟩; exact Or.inr ⟨_, rfl⟩]
  · rintro (⟨l, rfl⟩ | ⟨l, rfl⟩)
    · exact ⟨.c l, by simp, rfl⟩
    · exact ⟨.d l, by simp, rfl⟩

/-- Range of $\mu$ is the union of the permutation supports of `s₁.toPerm` and `s₂.toPerm`. -/
theorem ctVertexMu_range (s₁ s₂ : ClassTranspositionSpec) :
    Set.range (ctVertexMu s₁ s₂) = permSupport s₁.toPerm ∪ permSupport s₂.toPerm := by
  rw [← ctVertexMu_image_left s₁ s₂, ← ctVertexMu_image_right s₁ s₂, ← Set.image_union]
  ext z; simp only [Set.mem_range, Set.mem_image, Set.mem_union, Set.mem_ofPred_eq]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, em _, hv⟩, fun ⟨v, _, hv⟩ ↦ ⟨v, hv⟩⟩

/-! ### 3. The component graph `ctGraph` and edge types -/

/-- Edges of the first type: distinct sides $V_1 \leftrightarrow V_2$ with equal $\mu$-value. -/
def ctType1Adj (s₁ s₂ : ClassTranspositionSpec) (u v : CTVertex) : Prop :=
  u.isLeft ≠ v.isLeft ∧ ctVertexMu s₁ s₂ u = ctVertexMu s₁ s₂ v

theorem ctType1Adj_def (s₁ s₂ : ClassTranspositionSpec) (u v : CTVertex) :
    ctType1Adj s₁ s₂ u v ↔
      u.isLeft ≠ v.isLeft ∧ ctVertexMu s₁ s₂ u = ctVertexMu s₁ s₂ v := Iff.rfl
@[symm] theorem ctType1Adj.symm {s₁ s₂ : ClassTranspositionSpec} {u v : CTVertex}
    (h : ctType1Adj s₁ s₂ u v) : ctType1Adj s₁ s₂ v u := ⟨h.1.symm, h.2.symm⟩
theorem ctType1Adj_comm (s₁ s₂ : ClassTranspositionSpec) (u v : CTVertex) :
    ctType1Adj s₁ s₂ u v ↔ ctType1Adj s₁ s₂ v u := ⟨ctType1Adj.symm, ctType1Adj.symm⟩
theorem ctType1Adj_ne {s₁ s₂ : ClassTranspositionSpec} {u v : CTVertex}
    (h : ctType1Adj s₁ s₂ u v) : u ≠ v := fun heq ↦ h.1 (congrArg CTVertex.isLeft heq)
@[simp] theorem ctType1Adj_swap_iff (s₁ s₂ : ClassTranspositionSpec) (u v : CTVertex) :
    ctType1Adj s₂ s₁ u.swap v.swap ↔ ctType1Adj s₁ s₂ u v := by simp [ctType1Adj_def]

theorem ctType1Adj_of_ctVertexMu_eq {s₁ s₂ : ClassTranspositionSpec} {u v : CTVertex}
    (hne : u ≠ v) (hmu : ctVertexMu s₁ s₂ u = ctVertexMu s₁ s₂ v) :
    ctType1Adj s₁ s₂ u v := by
  refine ⟨fun hL ↦ hne ?_, hmu⟩
  by_cases hu : u.isLeft
  · exact ctVertexMu_injOn_left s₁ s₂ (by simp [hu]) (by simp [← hL, hu]) hmu
  · exact ctVertexMu_injOn_right s₁ s₂ (by simp [hu]) (by simp [← hL, hu]) hmu

/-- The unique type-2 partner of a vertex: $a_k \leftrightarrow b_k$ and $c_l \leftrightarrow d_l$.
-/
def type2Neighbor : CTVertex → CTVertex
  | .a k => .b k | .b k => .a k | .c l => .d l | .d l => .c l

@[simp] theorem type2Neighbor_a (k : ℤ) : type2Neighbor (.a k) = .b k := rfl
@[simp] theorem type2Neighbor_b (k : ℤ) : type2Neighbor (.b k) = .a k := rfl
@[simp] theorem type2Neighbor_c (l : ℤ) : type2Neighbor (.c l) = .d l := rfl
@[simp] theorem type2Neighbor_d (l : ℤ) : type2Neighbor (.d l) = .c l := rfl
@[simp] theorem type2Neighbor_type2Neighbor (v : CTVertex) :
    type2Neighbor (type2Neighbor v) = v := by cases v <;> rfl
theorem type2Neighbor_involutive : Function.Involutive type2Neighbor := type2Neighbor_type2Neighbor
theorem type2Neighbor_injective : Function.Injective type2Neighbor :=
  type2Neighbor_involutive.injective
theorem type2Neighbor_ne (v : CTVertex) : type2Neighbor v ≠ v := by cases v <;> simp
@[simp] theorem isLeft_type2Neighbor (v : CTVertex) :
    (type2Neighbor v).isLeft = v.isLeft := by cases v <;> rfl
@[simp] theorem type2Neighbor_swap (v : CTVertex) :
    type2Neighbor v.swap = (type2Neighbor v).swap := by cases v <;> rfl

theorem ctVertexMu_type2Neighbor_of_left (s₁ s₂ : ClassTranspositionSpec) {v : CTVertex}
    (hv : v.isLeft = true) :
    ctVertexMu s₁ s₂ (type2Neighbor v) = s₁.toPerm (ctVertexMu s₁ s₂ v) := by
  cases v <;> simp at hv ⊢
theorem ctVertexMu_type2Neighbor_of_right (s₁ s₂ : ClassTranspositionSpec) {v : CTVertex}
    (hv : v.isLeft = false) :
    ctVertexMu s₁ s₂ (type2Neighbor v) = s₂.toPerm (ctVertexMu s₁ s₂ v) := by
  cases v <;> simp at hv ⊢

theorem ctVertexMu_type2Neighbor_ne (s₁ s₂ : ClassTranspositionSpec) (v : CTVertex) :
    ctVertexMu s₁ s₂ (type2Neighbor v) ≠ ctVertexMu s₁ s₂ v := by
  intro heq; have h1 := type2Neighbor_ne v
  by_cases hv : v.isLeft
  · exact h1 (ctVertexMu_injOn_left s₁ s₂ (by simp [hv]) (by simp [hv]) heq)
  · exact h1 (ctVertexMu_injOn_right s₁ s₂ (by simp [hv]) (by simp [hv]) heq)

/-- Edges of the second type: pairing $a_k \leftrightarrow b_k$ and $c_l \leftrightarrow d_l$. -/
def ctType2Adj (u v : CTVertex) : Prop := v = type2Neighbor u

theorem ctType2Adj_def (u v : CTVertex) : ctType2Adj u v ↔ v = type2Neighbor u := Iff.rfl
@[symm] theorem ctType2Adj.symm {u v : CTVertex} (h : ctType2Adj u v) : ctType2Adj v u := by
  rw [ctType2Adj_def] at h ⊢; rw [h, type2Neighbor_type2Neighbor]
theorem ctType2Adj_comm (u v : CTVertex) : ctType2Adj u v ↔ ctType2Adj v u :=
  ⟨ctType2Adj.symm, ctType2Adj.symm⟩
theorem ctType2Adj_ne {u v : CTVertex} (h : ctType2Adj u v) : u ≠ v := by
  rw [ctType2Adj_def] at h; rw [h]; exact (type2Neighbor_ne u).symm
@[simp] theorem ctType2Adj_swap_iff (u v : CTVertex) :
    ctType2Adj u.swap v.swap ↔ ctType2Adj u v := by
  simp [ctType2Adj_def, type2Neighbor_swap, CTVertex.swap_injective.eq_iff]

/-- Equivalence between the structural definition of type-2 edges and action of $\tau_1, \tau_2$
on $\mu$-images. -/
theorem ctType2Adj_iff_perm (s₁ s₂ : ClassTranspositionSpec) (u v : CTVertex) :
    ctType2Adj u v ↔
      (u.isLeft = true ∧ v.isLeft = true ∧
        s₁.toPerm (ctVertexMu s₁ s₂ u) = ctVertexMu s₁ s₂ v) ∨
      (u.isLeft = false ∧ v.isLeft = false ∧
        s₂.toPerm (ctVertexMu s₁ s₂ u) = ctVertexMu s₁ s₂ v) := by
  constructor
  · intro h; rw [ctType2Adj_def] at h; subst h
    by_cases hu : u.isLeft = true
    · exact Or.inl ⟨hu, by simpa using hu, (ctVertexMu_type2Neighbor_of_left s₁ s₂ hu).symm⟩
    · have huF : u.isLeft = false := Bool.eq_false_iff.mpr hu
      exact Or.inr ⟨huF, by simpa using huF, (ctVertexMu_type2Neighbor_of_right s₁ s₂ huF).symm⟩
  · rintro (⟨hu, hv, hperm⟩ | ⟨hu, hv, hperm⟩)
    · rw [ctType2Adj_def]
      exact ctVertexMu_injOn_left s₁ s₂ (Set.mem_ofPred_eq.mpr hv)
        (Set.mem_ofPred_eq.mpr (by rw [isLeft_type2Neighbor, hu]))
        (by rw [ctVertexMu_type2Neighbor_of_left s₁ s₂ hu, hperm])
    · rw [ctType2Adj_def]
      exact ctVertexMu_injOn_right s₁ s₂
        (Set.mem_ofPred_eq.mpr (show ¬v.isLeft = true by rw [hv]; decide))
        (Set.mem_ofPred_eq.mpr (show ¬(type2Neighbor u).isLeft = true by
          rw [isLeft_type2Neighbor, hu]; decide))
        (by rw [ctVertexMu_type2Neighbor_of_right s₁ s₂ hu, hperm])

/-- The component graph $\Gamma(\tau_1, \tau_2)$ on `CTVertex`. -/
def ctGraph (s₁ s₂ : ClassTranspositionSpec) : SimpleGraph CTVertex where
  Adj u v := ctType1Adj s₁ s₂ u v ∨ ctType2Adj u v
  symm.symm _ _ h := h.elim (fun h₁ ↦ Or.inl h₁.symm) (fun h₂ ↦ Or.inr h₂.symm)
  loopless.irrefl _ h := h.elim (fun h₁ ↦ ctType1Adj_ne h₁ rfl) (fun h₂ ↦ ctType2Adj_ne h₂ rfl)

theorem ctGraph_adj_iff (s₁ s₂ : ClassTranspositionSpec) (u v : CTVertex) :
    (ctGraph s₁ s₂).Adj u v ↔ ctType1Adj s₁ s₂ u v ∨ ctType2Adj u v := Iff.rfl

theorem ctGraph_adj_type2Neighbor (s₁ s₂ : ClassTranspositionSpec) (v : CTVertex) :
    (ctGraph s₁ s₂).Adj v (type2Neighbor v) :=
  (ctGraph_adj_iff s₁ s₂ v (type2Neighbor v)).mpr (Or.inr ((ctType2Adj_def _ _).mpr rfl))

instance (s₁ s₂ : ClassTranspositionSpec) : DecidableRel (ctGraph s₁ s₂).Adj :=
  fun u v ↦ inferInstanceAs <|
    Decidable ((u.isLeft ≠ v.isLeft ∧ ctVertexMu s₁ s₂ u = ctVertexMu s₁ s₂ v) ∨
      v = type2Neighbor u)

/-- Graph isomorphism $\Gamma(\tau_1, \tau_2) \simeq_g \Gamma(\tau_2, \tau_1)$ via
`CTVertex.swap`. -/
def ctGraphIsoSwap (s₁ s₂ : ClassTranspositionSpec) : ctGraph s₁ s₂ ≃g ctGraph s₂ s₁ where
  toFun := CTVertex.swap; invFun := CTVertex.swap
  left_inv := CTVertex.swap_swap; right_inv := CTVertex.swap_swap
  map_rel_iff' := by
    intro u v; change (ctGraph s₂ s₁).Adj u.swap v.swap ↔ (ctGraph s₁ s₂).Adj u v
    simp only [ctGraph_adj_iff, ctType1Adj_swap_iff, ctType2Adj_swap_iff]

@[simp] theorem ctGraphIsoSwap_apply (s₁ s₂ : ClassTranspositionSpec) (v : CTVertex) :
    ctGraphIsoSwap s₁ s₂ v = v.swap := rfl
@[simp] theorem ctGraphIsoSwap_symm (s₁ s₂ : ClassTranspositionSpec) :
    (ctGraphIsoSwap s₁ s₂).symm = ctGraphIsoSwap s₂ s₁ := rfl

/-! ### 4. Unique type-1 neighbor and valence 1 or 2 -/

/-- The unique type-1 neighbor of `v` in `ctGraph s₁ s₂`, or `none` if none exists. -/
def type1Neighbor? (s₁ s₂ : ClassTranspositionSpec) (v : CTVertex) : Option CTVertex :=
  let z := ctVertexMu s₁ s₂ v
  if v.isLeft then
    if (z - s₂.r₁) % (s₂.m₁ : ℤ) = 0 then some (.c ((z - s₂.r₁) / (s₂.m₁ : ℤ)))
    else if (z - s₂.r₂) % (s₂.m₂ : ℤ) = 0 then some (.d ((z - s₂.r₂) / (s₂.m₂ : ℤ)))
    else none
  else
    if (z - s₁.r₁) % (s₁.m₁ : ℤ) = 0 then some (.a ((z - s₁.r₁) / (s₁.m₁ : ℤ)))
    else if (z - s₁.r₂) % (s₁.m₂ : ℤ) = 0 then some (.b ((z - s₁.r₂) / (s₁.m₂ : ℤ)))
    else none

theorem type1Neighbor?_def (s₁ s₂ : ClassTranspositionSpec) (v : CTVertex) :
    type1Neighbor? s₁ s₂ v =
      let z := ctVertexMu s₁ s₂ v
      if v.isLeft then
        if (z - s₂.r₁) % (s₂.m₁ : ℤ) = 0 then some (.c ((z - s₂.r₁) / (s₂.m₁ : ℤ)))
        else if (z - s₂.r₂) % (s₂.m₂ : ℤ) = 0 then some (.d ((z - s₂.r₂) / (s₂.m₂ : ℤ)))
        else none
      else
        if (z - s₁.r₁) % (s₁.m₁ : ℤ) = 0 then some (.a ((z - s₁.r₁) / (s₁.m₁ : ℤ)))
        else if (z - s₁.r₂) % (s₁.m₂ : ℤ) = 0 then some (.b ((z - s₁.r₂) / (s₁.m₂ : ℤ)))
        else none := rfl

private lemma ediv_mul_add_eq_of_mod_zero {z r : ℤ} {m : ℕ}
    (h : (z - r) % (m : ℤ) = 0) : r + ((z - r) / (m : ℤ)) * (m : ℤ) = z := by
  have hmul : ((z - r) / (m : ℤ)) * (m : ℤ) = z - r :=
    Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero h)
  linarith

private lemma sub_mul_ediv_cancel_left {r k : ℤ} {m : ℕ} (hm : 0 < m) :
    ((r + k * (m : ℤ) - r) % (m : ℤ) = 0) ∧ ((r + k * (m : ℤ) - r) / (m : ℤ) = k) := by
  rw [add_sub_cancel_left]
  exact ⟨Int.mul_emod_left k (m : ℤ), Int.mul_ediv_cancel k (Int.natCast_pos.mpr hm).ne'⟩

theorem type1Neighbor?_eq_some_iff (s₁ s₂ : ClassTranspositionSpec) (u v : CTVertex) :
    type1Neighbor? s₁ s₂ u = some v ↔ ctType1Adj s₁ s₂ u v := by
  unfold type1Neighbor?; dsimp only
  constructor
  · intro h
    by_cases hu : u.isLeft
    · simp only [hu, ↓reduceIte] at h
      split_ifs at h with h₁ h₂ <;> obtain rfl := Option.some.inj h
      · exact ⟨by simp [hu], (ediv_mul_add_eq_of_mod_zero h₁).symm⟩
      · exact ⟨by simp [hu], (ediv_mul_add_eq_of_mod_zero h₂).symm⟩
    · have hu' : u.isLeft = false := Bool.eq_false_iff.mpr hu
      simp only [hu', Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h with h₁ h₂ <;> obtain rfl := Option.some.inj h
      · exact ⟨by simp [hu'], (ediv_mul_add_eq_of_mod_zero h₁).symm⟩
      · exact ⟨by simp [hu'], (ediv_mul_add_eq_of_mod_zero h₂).symm⟩
  · rintro ⟨hne, hmu⟩
    by_cases hu : u.isLeft
    · have hv : v.isLeft = false := by revert hne; cases v.isLeft <;> simp [hu]
      simp only [hu, ↓reduceIte]
      cases v with
      | a | b => simp at hv
      | c l =>
        simp only [ctVertexMu_c] at hmu
        obtain ⟨hm, hd⟩ := sub_mul_ediv_cancel_left (r := s₂.r₁) (k := l) s₂.hm₁
        rw [hmu, hm, hd]; rfl
      | d l =>
        simp only [ctVertexMu_d] at hmu
        have hnot : (s₂.r₂ + l * (s₂.m₂ : ℤ) - s₂.r₁) % (s₂.m₁ : ℤ) ≠ 0 := fun h0 ↦
          Set.disjoint_right.mp s₂.hdisj (Int.add_mul_mem_residueClass s₂.r₂ l s₂.m₂)
            (Int.mem_residueClass_iff_emod_sub.mpr h0)
        obtain ⟨hm, hd⟩ := sub_mul_ediv_cancel_left (r := s₂.r₂) (k := l) s₂.hm₂
        rw [hmu]; simp only [hnot, ↓reduceIte, hm, hd]
    · have hu' : u.isLeft = false := Bool.eq_false_iff.mpr hu
      have hv : v.isLeft = true := by revert hne; cases v.isLeft <;> simp [hu']
      simp only [hu', Bool.false_eq_true, ↓reduceIte]
      cases v with
      | c | d => simp at hv
      | a k =>
        simp only [ctVertexMu_a] at hmu
        obtain ⟨hm, hd⟩ := sub_mul_ediv_cancel_left (r := s₁.r₁) (k := k) s₁.hm₁
        rw [hmu, hm, hd]; rfl
      | b k =>
        simp only [ctVertexMu_b] at hmu
        have hnot : (s₁.r₂ + k * (s₁.m₂ : ℤ) - s₁.r₁) % (s₁.m₁ : ℤ) ≠ 0 := fun h0 ↦
          Set.disjoint_right.mp s₁.hdisj (Int.add_mul_mem_residueClass s₁.r₂ k s₁.m₂)
            (Int.mem_residueClass_iff_emod_sub.mpr h0)
        obtain ⟨hm, hd⟩ := sub_mul_ediv_cancel_left (r := s₁.r₂) (k := k) s₁.hm₂
        rw [hmu]; simp only [hnot, ↓reduceIte, hm, hd]

theorem type1Neighbor?_eq_none_iff (s₁ s₂ : ClassTranspositionSpec) (u : CTVertex) :
    type1Neighbor? s₁ s₂ u = none ↔ ∀ v, ¬ctType1Adj s₁ s₂ u v := by
  rw [Option.eq_none_iff_forall_ne_some]; simp only [ne_eq, type1Neighbor?_eq_some_iff]
theorem type1Neighbor?_symm (s₁ s₂ : ClassTranspositionSpec) (u v : CTVertex) :
    type1Neighbor? s₁ s₂ u = some v ↔ type1Neighbor? s₁ s₂ v = some u := by
  rw [type1Neighbor?_eq_some_iff, type1Neighbor?_eq_some_iff, ctType1Adj_comm]
theorem type1Neighbor?_isLeft {s₁ s₂ : ClassTranspositionSpec} {u v : CTVertex}
    (h : type1Neighbor? s₁ s₂ u = some v) : v.isLeft = !u.isLeft := by
  have h1 := ((type1Neighbor?_eq_some_iff s₁ s₂ u v).mp h).1
  cases hu : u.isLeft <;> cases hv : v.isLeft <;> simp_all
theorem type1Neighbor?_ctVertexMu {s₁ s₂ : ClassTranspositionSpec} {u v : CTVertex}
    (h : type1Neighbor? s₁ s₂ u = some v) : ctVertexMu s₁ s₂ u = ctVertexMu s₁ s₂ v :=
  ((type1Neighbor?_eq_some_iff s₁ s₂ u v).mp h).2
theorem type1Neighbor?_ne_type2Neighbor {s₁ s₂ : ClassTranspositionSpec} {u v : CTVertex}
    (h : type1Neighbor? s₁ s₂ u = some v) : v ≠ type2Neighbor u := by
  intro heq; have h1 := type1Neighbor?_isLeft h; rw [heq, isLeft_type2Neighbor] at h1
  cases u.isLeft <;> simp at h1
theorem type1Neighbor?_swap (s₁ s₂ : ClassTranspositionSpec) (u : CTVertex) :
    type1Neighbor? s₂ s₁ u.swap = (type1Neighbor? s₁ s₂ u).map CTVertex.swap := by
  ext v; simp only [Option.map_eq_some_iff]
  constructor
  · intro h; refine ⟨v.swap, ?_, CTVertex.swap_swap v⟩
    rw [type1Neighbor?_eq_some_iff] at h ⊢
    exact (ctType1Adj_swap_iff s₁ s₂ u v.swap).mp (by simpa using h)
  · rintro ⟨w, hw, rfl⟩; rw [type1Neighbor?_eq_some_iff] at hw ⊢
    exact (ctType1Adj_swap_iff s₁ s₂ u w).mpr hw
theorem type1Neighbor?_eq_some_of_ctVertexMu_eq {s₁ s₂ : ClassTranspositionSpec} {u v : CTVertex}
    (hne : u ≠ v) (hmu : ctVertexMu s₁ s₂ u = ctVertexMu s₁ s₂ v) :
    type1Neighbor? s₁ s₂ u = some v :=
  (type1Neighbor?_eq_some_iff s₁ s₂ u v).mpr (ctType1Adj_of_ctVertexMu_eq hne hmu)
theorem ctVertexMu_eq_iff (s₁ s₂ : ClassTranspositionSpec) (u v : CTVertex) :
    ctVertexMu s₁ s₂ u = ctVertexMu s₁ s₂ v ↔ u = v ∨ type1Neighbor? s₁ s₂ u = some v :=
  ⟨fun h ↦ (eq_or_ne u v).imp id fun hne ↦ type1Neighbor?_eq_some_of_ctVertexMu_eq hne h,
   fun h ↦ h.elim (congrArg _) type1Neighbor?_ctVertexMu⟩
theorem ctGraph_adj_of_type1Neighbor? {s₁ s₂ : ClassTranspositionSpec} {u v : CTVertex}
    (h : type1Neighbor? s₁ s₂ u = some v) : (ctGraph s₁ s₂).Adj u v :=
  (ctGraph_adj_iff s₁ s₂ u v).mpr (Or.inl ((type1Neighbor?_eq_some_iff s₁ s₂ u v).mp h))
theorem type1Neighbor?_eq_none_iff_notMem_permSupport (s₁ s₂ : ClassTranspositionSpec)
    (u : CTVertex) :
    type1Neighbor? s₁ s₂ u = none ↔
      (if u.isLeft then ctVertexMu s₁ s₂ u ∉ permSupport s₂.toPerm
       else ctVertexMu s₁ s₂ u ∉ permSupport s₁.toPerm) := by
  rw [type1Neighbor?_eq_none_iff, ClassTranspositionSpec.permSupport_toPerm,
    ClassTranspositionSpec.permSupport_toPerm]
  by_cases hu : u.isLeft
  · simp only [hu, ↓reduceIte, Set.mem_union, Int.mem_residueClass_iff, not_or, not_exists]
    refine ⟨fun h ↦ ⟨fun l hl ↦ h (.c l) ⟨by simp [hu], by simpa using hl⟩,
      fun l hl ↦ h (.d l) ⟨by simp [hu], by simpa using hl⟩⟩, fun ⟨hc, hd⟩ v ⟨hne, hmu⟩ ↦ ?_⟩
    cases v with
    | a | b => simp [hu] at hne
    | c l => exact hc l (by simpa using hmu)
    | d l => exact hd l (by simpa using hmu)
  · have hu' : u.isLeft = false := Bool.eq_false_iff.mpr hu
    simp only [hu', Bool.false_eq_true, ↓reduceIte, Set.mem_union, Int.mem_residueClass_iff,
      not_or, not_exists]
    refine ⟨fun h ↦ ⟨fun k hk ↦ h (.a k) ⟨by simp [hu'], by simpa using hk⟩,
      fun k hk ↦ h (.b k) ⟨by simp [hu'], by simpa using hk⟩⟩, fun ⟨ha, hb⟩ v ⟨hne, hmu⟩ ↦ ?_⟩
    cases v with
    | a k => exact ha k (by simpa using hmu)
    | b k => exact hb k (by simpa using hmu)
    | c | d => simp [hu'] at hne
theorem toPerm_snd_ctVertexMu_of_type1Neighbor?_eq_none {s₁ s₂ : ClassTranspositionSpec}
    {u : CTVertex} (hu : u.isLeft = true) (hnone : type1Neighbor? s₁ s₂ u = none) :
    s₂.toPerm (ctVertexMu s₁ s₂ u) = ctVertexMu s₁ s₂ u := by
  have hnot := (type1Neighbor?_eq_none_iff_notMem_permSupport s₁ s₂ u).mp hnone
  simp only [hu, ↓reduceIte] at hnot; exact s₂.toPerm_apply_eq_self_of_notMem hnot
theorem toPerm_fst_ctVertexMu_of_type1Neighbor?_eq_none {s₁ s₂ : ClassTranspositionSpec}
    {u : CTVertex} (hu : u.isLeft = false) (hnone : type1Neighbor? s₁ s₂ u = none) :
    s₁.toPerm (ctVertexMu s₁ s₂ u) = ctVertexMu s₁ s₂ u := by
  have hnot := (type1Neighbor?_eq_none_iff_notMem_permSupport s₁ s₂ u).mp hnone
  simp only [hu, Bool.false_eq_true, ↓reduceIte] at hnot
  exact s₁.toPerm_apply_eq_self_of_notMem hnot

theorem ctGraph_neighborSet_eq_singleton_of_none (s₁ s₂ : ClassTranspositionSpec) {v : CTVertex}
    (h : type1Neighbor? s₁ s₂ v = none) :
    (ctGraph s₁ s₂).neighborSet v = {type2Neighbor v} := by
  ext w; simp only [SimpleGraph.mem_neighborSet, ctGraph_adj_iff, Set.mem_singleton_iff]
  have hnot : ¬ctType1Adj s₁ s₂ v w := (type1Neighbor?_eq_none_iff s₁ s₂ v).mp h w
  simp only [hnot, false_or, ctType2Adj_def]
theorem ctGraph_neighborSet_eq_pair_of_some (s₁ s₂ : ClassTranspositionSpec) {v w : CTVertex}
    (h : type1Neighbor? s₁ s₂ v = some w) :
    (ctGraph s₁ s₂).neighborSet v = {w, type2Neighbor v} := by
  ext x; simp only [SimpleGraph.mem_neighborSet, ctGraph_adj_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, ctType2Adj_def, ← type1Neighbor?_eq_some_iff, h, Option.some.injEq,
    eq_comm]

/-- Valence lemma: every vertex of `ctGraph s₁ s₂` has degree 1 or 2. -/
theorem ctGraph_degree_one_or_two (s₁ s₂ : ClassTranspositionSpec) (v : CTVertex) :
    (ctGraph s₁ s₂).neighborSet v = {type2Neighbor v} ∨
      ∃ w ≠ type2Neighbor v, (ctGraph s₁ s₂).neighborSet v = {w, type2Neighbor v} := by
  cases h : type1Neighbor? s₁ s₂ v with
  | none => exact Or.inl (ctGraph_neighborSet_eq_singleton_of_none s₁ s₂ h)
  | some w => exact Or.inr ⟨w, type1Neighbor?_ne_type2Neighbor h,
      ctGraph_neighborSet_eq_pair_of_some s₁ s₂ h⟩
theorem ctGraph_neighborSet_finite (s₁ s₂ : ClassTranspositionSpec) (v : CTVertex) :
    ((ctGraph s₁ s₂).neighborSet v).Finite := by
  rcases ctGraph_degree_one_or_two s₁ s₂ v with h | ⟨w, -, h⟩ <;> rw [h]
  · exact Set.finite_singleton _
  · exact Set.Finite.insert _ (Set.finite_singleton _)
theorem ctGraph_neighborSet_ncard_eq_one_iff (s₁ s₂ : ClassTranspositionSpec) (v : CTVertex) :
    ((ctGraph s₁ s₂).neighborSet v).ncard = 1 ↔ type1Neighbor? s₁ s₂ v = none := by
  cases h : type1Neighbor? s₁ s₂ v with
  | none => simp [ctGraph_neighborSet_eq_singleton_of_none s₁ s₂ h]
  | some w => rw [ctGraph_neighborSet_eq_pair_of_some s₁ s₂ h,
      Set.ncard_pair (type1Neighbor?_ne_type2Neighbor h)]; simp
theorem ctGraph_neighborSet_ncard_eq_two_iff (s₁ s₂ : ClassTranspositionSpec) (v : CTVertex) :
    ((ctGraph s₁ s₂).neighborSet v).ncard = 2 ↔ (type1Neighbor? s₁ s₂ v).isSome := by
  cases h : type1Neighbor? s₁ s₂ v with
  | none => simp [ctGraph_neighborSet_eq_singleton_of_none s₁ s₂ h]
  | some w => rw [ctGraph_neighborSet_eq_pair_of_some s₁ s₂ h,
      Set.ncard_pair (type1Neighbor?_ne_type2Neighbor h)]; simp
theorem ctGraph_neighborSet_ncard_eq_one_or_two (s₁ s₂ : ClassTranspositionSpec) (v : CTVertex) :
    ((ctGraph s₁ s₂).neighborSet v).ncard = 1 ∨
      ((ctGraph s₁ s₂).neighborSet v).ncard = 2 := by
  rw [ctGraph_neighborSet_ncard_eq_one_iff, ctGraph_neighborSet_ncard_eq_two_iff]
  cases type1Neighbor? s₁ s₂ v <;> simp

end Papers.arxiv_2409_13341
