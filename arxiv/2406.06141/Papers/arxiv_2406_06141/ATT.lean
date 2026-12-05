module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Maneth, Martin Vu, "Attributed
   Tree Transducers for Partial Functions", arXiv:2406.06141, https://arxiv.org/abs/2406.06141.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.arxiv_2406_06141.TreeAutomata

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Attributed Tree Transducers, Look-Ahead, and Look-Around

This module formalizes Section 3 of Sebastian Maneth and Martin Vu, *Attributed Tree Transducers
for Partial Functions* (`arXiv:2406.06141`), including attributed tree transducers (`att`),
deterministic attributed tree transducers (`datt`), attributed tree transducers with look-ahead
(`att^R`) and with look-around (`att^U`), circularity, the top-down relabeling embedding, and
Example 1 (`\label{att example}`, `main.tex:310-334`).

## Main definitions

* `RhsVar S I k`: attribute variables $\{a'(\pi i) \mid a' \in S, i \in [k]\} \cup
  \{b'(\pi) \mid b' \in I\}$ occurring on right-hand sides of rules for a rank-$k$ symbol.
* `AttrInst S I`: attribute instances $\alpha(v) \in \mathrm{SI}(s^\#)$.
* `ATT Γ Δ S I`: partial nondeterministic attributed tree transducer (`main.tex:238-266`).
* `ATT.IsDeterministic`, `ATT.HasDeterministicRoot`: determinism of all rules / of $R_\#$.
* `ATT.HasRule`, `ATT.Step`, `ATT.DerivesN`: one-step and step-counted leaf-rewriting semantics.
* `ATT.translation`, `ATT.dom`, `ATT.range`, `ATT.IsFunctional`, `ATT.IsCircular`.
* `TopDownRelabeling.toATT`: canonical realization of a top-down relabeling as an $att$ without
  inherited attributes (`main.tex:476-486`).
* `ATTR`, `ATTU`: attributed tree transducers with regular look-ahead (`att^R`) and with regular
  look-around (`att^U`), along with determinism predicates (`datt^R`, `datt^U`).
* `example1ATT`: the attributed tree transducer of Example 1.

## Main results

* `ATT.HasRule.ne_leaf`, `ATT.Step.unique_site`: every rewrite step strictly changes the tree and
  uniquely determines its rewritten leaf position, attribute instance, and applied rule RHS.
* `ATT.reflTransGen_step_iff_exists_derivesN`: equivalence between reflexive-transitive single-leaf
  rewriting $\Rightarrow_{A, s^\#}^*$ and compositional step-counted derivations `DerivesN`.
* `ATT.isFunctionalRel_of_isDeterministic`, `ATTR.isFunctionalRel_of_isDeterministic`,
  `ATTU.isFunctionalRel_of_isDeterministic`.
* `TopDownRelabeling.translation_toATT`: semantic agreement between direct top-down relabeling
  semantics and `ATT` semantics.
* `example1ATT_translation`: Example 1 maps every input tree $s$ to $d^{\mathrm{size}(s)}(e)$
  (in particular $f(e, e) \mapsto d^3(e)$).
-/

public section

namespace Papers.arxiv_2406_06141

universe u

/-! ### Attribute Variables and Instances -/

/-- Right-hand-side attribute variables for a rank-`k` input symbol:
either $a'(\pi i)$ with $a' \in S$, $i \in [k]$, or $b'(\pi)$ with $b' \in I$ (`main.tex:258`). -/
inductive RhsVar (S I : Type u) (k : ℕ) : Type u where
  /-- Synthesized attribute `a` applied to child `i` ($\pi(i+1)$). -/
  | synth (a : S) (i : Fin k) : RhsVar S I k
  /-- Inherited attribute `b` applied to the current node ($\pi$). -/
  | inh (b : I) : RhsVar S I k
  deriving DecidableEq

/-- An attribute instance $\alpha(v) \in \mathrm{SI}(s^\#)$ (`main.tex:273`). -/
inductive AttrInst (S I : Type u) : Type u where
  /-- Synthesized attribute `a` at node `v`. -/
  | synth (a : S) (v : List ℕ) : AttrInst S I
  /-- Inherited attribute `b` at node `v`. -/
  | inh (b : I) (v : List ℕ) : AttrInst S I
  deriving DecidableEq

/-- The node address `v` of an attribute instance $\alpha(v)$. -/
def AttrInst.node {S I : Type u} : AttrInst S I → List ℕ
  | .synth _ v => v
  | .inh _ v => v

@[simp]
theorem AttrInst.node_synth {S I : Type u} (a : S) (v : List ℕ) :
    (AttrInst.synth (I := I) a v).node = v := by rfl

@[simp]
theorem AttrInst.node_inh {S I : Type u} (b : I) (v : List ℕ) :
    (AttrInst.inh (S := S) b v).node = v := by rfl

/-- Instantiate a single right-hand-side variable at node `v`. -/
def RhsVar.inst {S I : Type u} {k : ℕ} (v : List ℕ) : RhsVar S I k → AttrInst S I
  | .synth a i => .synth a (v ++ [i.val + 1])
  | .inh b => .inh b v

@[simp]
theorem RhsVar.inst_synth {S I : Type u} {k : ℕ} (v : List ℕ) (a : S) (i : Fin k) :
    RhsVar.inst (I := I) v (.synth a i) = .synth a (v ++ [i.val + 1]) := by rfl

@[simp]
theorem RhsVar.inst_inh {S I : Type u} {k : ℕ} (v : List ℕ) (b : I) :
    RhsVar.inst (S := S) (k := k) v (.inh b) = .inh b v := by rfl

/-- Instantiate a rule right-hand side $\xi[\pi \leftarrow v]$ at node `v` (`main.tex:285-290`). -/
def instRhs {Δ : RankedAlphabet.{u}} {S I : Type u} {k : ℕ} (v : List ℕ) :
    LeafTree Δ (RhsVar S I k) → LeafTree Δ (AttrInst S I) :=
  LeafTree.mapLeaf (RhsVar.inst v)

theorem instRhs_eq_mapLeaf {Δ : RankedAlphabet.{u}} {S I : Type u} {k : ℕ} (v : List ℕ)
    (ξ : LeafTree Δ (RhsVar S I k)) :
    instRhs v ξ = ξ.mapLeaf (RhsVar.inst v) := by rfl

/-- Instantiate a root-marker rule right-hand side $\xi[\pi \leftarrow \epsilon]$
(`main.tex:259-260`). -/
def instRootRhs {Δ : RankedAlphabet.{u}} {S I : Type u} :
    LeafTree Δ S → LeafTree Δ (AttrInst S I) :=
  LeafTree.mapLeaf fun a ↦ .synth a [1]

theorem instRootRhs_eq_mapLeaf {Δ : RankedAlphabet.{u}} {S I : Type u} (ξ : LeafTree Δ S) :
    instRootRhs (I := I) ξ = ξ.mapLeaf fun a ↦ .synth a [1] := by rfl

theorem mem_leafSet_instRhs {Δ : RankedAlphabet.{u}} {S I : Type u} {k : ℕ} (v : List ℕ)
    (ξ : LeafTree Δ (RhsVar S I k)) (β : AttrInst S I) :
    β ∈ (instRhs v ξ).leafSet ↔ ∃ x ∈ ξ.leafSet, RhsVar.inst v x = β := by
  induction ξ with
  | leaf x =>
    simp only [instRhs, LeafTree.mapLeaf_leaf, LeafTree.leafSet_leaf, Set.mem_singleton_iff]
    constructor
    · intro h; exact ⟨x, rfl, h.symm⟩
    · rintro ⟨x', rfl, rfl⟩; rfl
  | node σ ch ih =>
    simp only [instRhs, LeafTree.mapLeaf_node, LeafTree.leafSet_node, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      rcases (ih i).mp hi with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨i, hx⟩, rfl⟩
    · rintro ⟨x, ⟨i, hx⟩, rfl⟩
      exact ⟨i, (ih i).mpr ⟨x, hx, rfl⟩⟩

theorem mem_leafSet_instRootRhs {Δ : RankedAlphabet.{u}} {S I : Type u}
    (ξ : LeafTree Δ S) (β : AttrInst S I) :
    β ∈ (instRootRhs (I := I) ξ).leafSet ↔
      ∃ a ∈ ξ.leafSet, AttrInst.synth (I := I) a [1] = β := by
  induction ξ with
  | leaf a =>
    simp only [instRootRhs, LeafTree.mapLeaf_leaf, LeafTree.leafSet_leaf, Set.mem_singleton_iff]
    constructor
    · intro h; exact ⟨a, rfl, h.symm⟩
    · rintro ⟨a', rfl, rfl⟩; rfl
  | node σ ch ih =>
    simp only [instRootRhs, LeafTree.mapLeaf_node, LeafTree.leafSet_node, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      rcases (ih i).mp hi with ⟨a, ha, rfl⟩
      exact ⟨a, ⟨i, ha⟩, rfl⟩
    · rintro ⟨a, ⟨i, ha⟩, rfl⟩
      exact ⟨i, (ih i).mpr ⟨a, ha, rfl⟩⟩

@[simp]
theorem instRhs_node {Δ : RankedAlphabet.{u}} {S I : Type u} {k : ℕ} (v : List ℕ)
    (σ : Δ.Sym) (ch : Fin (Δ.rank σ) → LeafTree Δ (RhsVar S I k)) :
    instRhs v (.node σ ch) = .node σ fun i ↦ instRhs v (ch i) := by
  simp [instRhs]

@[simp]
theorem instRhs_leaf_synth {Δ : RankedAlphabet.{u}} {S I : Type u} {k : ℕ} (v : List ℕ)
    (a : S) (i : Fin k) :
    instRhs (Δ := Δ) (I := I) v (.leaf (.synth a i)) =
      .leaf (.synth a (v ++ [i.val + 1])) := by
  simp [instRhs]

@[simp]
theorem instRhs_leaf_inh {Δ : RankedAlphabet.{u}} {S I : Type u} {k : ℕ} (v : List ℕ)
    (b : I) :
    instRhs (Δ := Δ) (S := S) (k := k) v (.leaf (.inh b)) = .leaf (.inh b v) := by
  simp [instRhs]

@[simp]
theorem instRootRhs_node {Δ : RankedAlphabet.{u}} {S I : Type u}
    (σ : Δ.Sym) (ch : Fin (Δ.rank σ) → LeafTree Δ S) :
    instRootRhs (I := I) (.node σ ch) = .node σ fun i ↦ instRootRhs (ch i) := by
  simp [instRootRhs]

@[simp]
theorem instRootRhs_leaf {Δ : RankedAlphabet.{u}} {S I : Type u} (a : S) :
    instRootRhs (Δ := Δ) (I := I) (.leaf a) = .leaf (.synth a [1]) := by
  simp [instRootRhs]

theorem instRhs_injective {Δ : RankedAlphabet.{u}} {S I : Type u} {k : ℕ} (v : List ℕ) :
    Function.Injective (instRhs (Δ := Δ) (S := S) (I := I) (k := k) v) := by
  apply LeafTree.mapLeaf_injective
  intro x₁ x₂ h
  cases x₁ <;> cases x₂ <;>
    simp only [RhsVar.inst_synth, RhsVar.inst_inh, AttrInst.synth.injEq, AttrInst.inh.injEq] at h
  · rcases h with ⟨rfl, hlist⟩
    have hval : _ = _ := List.append_cancel_left hlist
    have hi : _ = _ := (List.cons.inj hval).1
    exact congrArg (RhsVar.synth _) (Fin.ext (by omega))
  · cases h
  · cases h
  · exact congrArg RhsVar.inh h.1

theorem instRootRhs_injective {Δ : RankedAlphabet.{u}} {S I : Type u} :
    Function.Injective (instRootRhs (Δ := Δ) (S := S) (I := I)) := by
  apply LeafTree.mapLeaf_injective
  intro a₁ a₂ h
  exact (AttrInst.synth.inj h).1

theorem instRhs_ne_synth {Δ : RankedAlphabet.{u}} {S I : Type u} {k : ℕ}
    (v : List ℕ) (a : S) (ξ : LeafTree Δ (RhsVar S I k)) :
    instRhs v ξ ≠ .leaf (.synth a v) := by
  cases ξ with
  | node σ ch =>
    rw [instRhs_node]
    intro h; cases h
  | leaf x =>
    cases x with
    | synth a' i =>
      rw [instRhs_leaf_synth]
      intro h
      have hlist := (AttrInst.synth.inj (LeafTree.leaf.inj h)).2
      have hlen := congrArg List.length hlist
      simp at hlen
    | inh b' =>
      rw [instRhs_leaf_inh]
      intro h; cases h

theorem instRhs_ne_inh {Δ : RankedAlphabet.{u}} {S I : Type u} {k : ℕ}
    (v : List ℕ) (b : I) (j : Fin k) (ξ : LeafTree Δ (RhsVar S I k)) :
    instRhs v ξ ≠ .leaf (.inh b (v ++ [j.val + 1])) := by
  cases ξ with
  | node σ ch =>
    rw [instRhs_node]
    intro h; cases h
  | leaf x =>
    cases x with
    | synth a' i =>
      rw [instRhs_leaf_synth]
      intro h; cases h
    | inh b' =>
      rw [instRhs_leaf_inh]
      intro h
      have hlist := (AttrInst.inh.inj (LeafTree.leaf.inj h)).2
      have hlen := congrArg List.length hlist
      simp at hlen

theorem instRootRhs_ne_inh {Δ : RankedAlphabet.{u}} {S I : Type u}
    (b : I) (ξ : LeafTree Δ S) :
    instRootRhs (I := I) ξ ≠ .leaf (.inh b [1]) := by
  cases ξ with
  | node σ ch =>
    rw [instRootRhs_node]
    intro h; cases h
  | leaf a' =>
    rw [instRootRhs_leaf]
    intro h; cases h

/-! ### Attributed Tree Transducers (`main.tex:238-303`) -/

/-- A (partial nondeterministic) attributed tree transducer
$A = (S, I, \Gamma, \Delta, a_0, R)$ (`main.tex:238-266`).
The root marker `#` of rank 1 is built into `rootRules`, which contains only rules of the form
$b(\pi 1) \to \xi$ with $\xi \in T_\Delta[\{a'(\pi 1) \mid a' \in S\}]$. -/
structure ATT (Γ Δ : RankedAlphabet.{u}) (S I : Type u) : Type u where
  /-- Initial synthesized attribute $a_0 \in S$. -/
  init : S
  /-- Right-hand side sets $\mathrm{RHS}_A(\sigma, a(\pi))$ for $\sigma \in \Gamma$, $a \in S$. -/
  synthRules : (σ : Γ.Sym) → S → Finset (LeafTree Δ (RhsVar S I (Γ.rank σ)))
  /-- Right-hand side sets $\mathrm{RHS}_A(\sigma, b(\pi i))$ for $\sigma \in \Gamma$, $b \in I$,
  and $i \in [\mathrm{rank}(\sigma)]$. -/
  inhRules : (σ : Γ.Sym) → I → Fin (Γ.rank σ) → Finset (LeafTree Δ (RhsVar S I (Γ.rank σ)))
  /-- Right-hand side sets $\mathrm{RHS}_A(\#, b(\pi 1))$ for $b \in I$. -/
  rootRules : I → Finset (LeafTree Δ S)

/-- An $att$ is deterministic (`datt`) if every left-hand side has at most one rule
(`main.tex:261-262`). -/
def ATT.IsDeterministic {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    (A : ATT Γ Δ S I) : Prop :=
  (∀ σ a, (A.synthRules σ a).card ≤ 1) ∧
  (∀ σ b i, (A.inhRules σ b i).card ≤ 1) ∧
  (∀ b, (A.rootRules b).card ≤ 1)

theorem ATT.isDeterministic_iff {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} :
    A.IsDeterministic ↔
      (∀ σ a, (A.synthRules σ a).card ≤ 1) ∧
      (∀ σ b i, (A.inhRules σ b i).card ≤ 1) ∧
      (∀ b, (A.rootRules b).card ≤ 1) := by rfl

/-- An $att$ has a deterministic (unambiguous) root-marker rule set $R_\#$ (`main.tex:499-503`). -/
def ATT.HasDeterministicRoot {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    (A : ATT Γ Δ S I) : Prop :=
  ∀ b, (A.rootRules b).card ≤ 1

theorem ATT.hasDeterministicRoot_iff {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} :
    A.HasDeterministicRoot ↔ ∀ b, (A.rootRules b).card ≤ 1 := by rfl

theorem ATT.IsDeterministic.hasDeterministicRoot {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} (h : A.IsDeterministic) : A.HasDeterministicRoot :=
  h.2.2

/-- Valid instantiated rule $\alpha(w) \to \xi[\pi \leftarrow v]$ of `A` on input tree `s^\#`
(`main.tex:281-290`). -/
inductive ATT.HasRule {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    (A : ATT Γ Δ S I) (s : RankedTree Γ) :
    AttrInst S I → LeafTree Δ (AttrInst S I) → Prop where
  /-- Synthesized attribute rule $a(\pi) \to \xi \in R_{s[v]}$ applied at node $1.v$. -/
  | synth {v : List ℕ} {σ : Γ.Sym} {a : S} {ξ : LeafTree Δ (RhsVar S I (Γ.rank σ))}
      (hl : s.labelAt v = some σ) (hξ : ξ ∈ A.synthRules σ a) :
      A.HasRule s (.synth a (1 :: v)) (instRhs (1 :: v) ξ)
  /-- Inherited attribute rule $b(\pi j) \to \xi \in R_{s[v]}$ applied at node $1.v.j$. -/
  | inh {v : List ℕ} {σ : Γ.Sym} {b : I} {j : Fin (Γ.rank σ)}
      {ξ : LeafTree Δ (RhsVar S I (Γ.rank σ))}
      (hl : s.labelAt v = some σ) (hξ : ξ ∈ A.inhRules σ b j) :
      A.HasRule s (.inh b ((1 :: v) ++ [j.val + 1])) (instRhs (1 :: v) ξ)
  /-- Root-marker rule $b(\pi 1) \to \xi \in R_\#$ applied at node $1$. -/
  | root {b : I} {ξ : LeafTree Δ S} (hξ : ξ ∈ A.rootRules b) :
      A.HasRule s (.inh b [1]) (instRootRhs ξ)

theorem ATT.HasRule.ne_leaf {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ} {α : AttrInst S I} {rhs : LeafTree Δ (AttrInst S I)}
    (h : A.HasRule s α rhs) : rhs ≠ .leaf α := by
  cases h with
  | synth _ _ => exact instRhs_ne_synth _ _ _
  | inh _ _ => exact instRhs_ne_inh _ _ _ _
  | root _ => exact instRootRhs_ne_inh _ _

theorem ATT.HasRule.unique_of_isDeterministic {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} (hdet : A.IsDeterministic) {s : RankedTree Γ}
    {α : AttrInst S I} {rhs₁ rhs₂ : LeafTree Δ (AttrInst S I)}
    (h₁ : A.HasRule s α rhs₁) (h₂ : A.HasRule s α rhs₂) : rhs₁ = rhs₂ := by
  cases h₁ with
  | synth hl₁ hξ₁ =>
    generalize hα : AttrInst.synth _ (1 :: _) = α' at h₂
    cases h₂ with
    | synth hl₂ hξ₂ =>
      rcases AttrInst.synth.inj hα with ⟨rfl, hv⟩
      have hvEq : _ = _ := (List.cons.inj hv).2
      subst hvEq
      rw [hl₁] at hl₂
      have hσ := Option.some.inj hl₂
      subst hσ
      have hξ := Finset.card_le_one.mp (hdet.1 _ _) _ hξ₁ _ hξ₂
      rw [hξ]
    | inh _ _ => cases hα
    | root _ => cases hα
  | inh hl₁ hξ₁ =>
    rename_i v₁ σ₁ b₁ j₁ ξ₁
    generalize hα : AttrInst.inh b₁ ((1 :: v₁) ++ [j₁.val + 1]) = α' at h₂
    cases h₂ with
    | synth _ _ => cases hα
    | inh hl₂ hξ₂ =>
      rename_i v₂ σ₂ b₂ j₂ ξ₂
      rcases AttrInst.inh.inj hα with ⟨rfl, hv⟩
      have happ : v₁ ++ [j₁.val + 1] = v₂ ++ [j₂.val + 1] := by
        simpa [List.cons_append] using (List.cons.inj hv).2
      have hpair := List.append_inj_left' happ rfl
      subst hpair
      have hlast : [j₁.val + 1] = [j₂.val + 1] := List.append_cancel_left happ
      have hj : j₁.val = j₂.val := by have := (List.cons.inj hlast).1; omega
      rw [hl₁] at hl₂
      have hσ := Option.some.inj hl₂
      subst hσ
      have hjEq : j₁ = j₂ := Fin.ext hj
      subst hjEq
      have hξ := Finset.card_le_one.mp (hdet.2.1 _ _ _) _ hξ₁ _ hξ₂
      rw [hξ]
    | root _ =>
      have hv := (AttrInst.inh.inj hα).2
      have hlen := congrArg List.length hv
      simp at hlen
  | root hξ₁ =>
    rename_i b₁ ξ₁
    generalize hα : AttrInst.inh b₁ [1] = α' at h₂
    cases h₂ with
    | synth _ _ => cases hα
    | inh _ _ =>
      have hv := (AttrInst.inh.inj hα).2
      have hlen := congrArg List.length hv
      simp at hlen
    | root hξ₂ =>
      rcases AttrInst.inh.inj hα with ⟨rfl, _⟩
      have hξ := Finset.card_le_one.mp (hdet.2.2 _) _ hξ₁ _ hξ₂
      rw [hξ]

/-- One derivation step $t \Rightarrow_{A, s^\#} t'$ substituting a single attribute leaf
(`main.tex:281-290`). -/
inductive ATT.Step {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    (A : ATT Γ Δ S I) (s : RankedTree Γ) :
    LeafTree Δ (AttrInst S I) → LeafTree Δ (AttrInst S I) → Prop where
  /-- Replace leaf `α` at position `u` in `t` with `rhs`. -/
  | mk {t rhs : LeafTree Δ (AttrInst S I)} {u : List ℕ} {α : AttrInst S I}
      (hleaf : t.leafAt u = some α) (hrule : A.HasRule s α rhs) :
      A.Step s t (t.replaceAt u rhs)

theorem ATT.step_iff {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ} {t₁ t₂ : LeafTree Δ (AttrInst S I)} :
    A.Step s t₁ t₂ ↔
      ∃ (u : List ℕ) (α : AttrInst S I) (rhs : LeafTree Δ (AttrInst S I)),
        t₁.leafAt u = some α ∧ A.HasRule s α rhs ∧ t₂ = t₁.replaceAt u rhs := by
  constructor
  · intro h
    cases h with
    | mk hleaf hrule => exact ⟨_, _, _, hleaf, hrule, rfl⟩
  · rintro ⟨u, α, rhs, hleaf, hrule, rfl⟩
    exact ATT.Step.mk hleaf hrule

theorem ATT.Step.unique_site {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ} {t rhs₁ rhs₂ : LeafTree Δ (AttrInst S I)}
    {u₁ u₂ : List ℕ} {α₁ α₂ : AttrInst S I}
    (hleaf₁ : t.leafAt u₁ = some α₁) (hrule₁ : A.HasRule s α₁ rhs₁)
    (hleaf₂ : t.leafAt u₂ = some α₂)
    (heq : t.replaceAt u₁ rhs₁ = t.replaceAt u₂ rhs₂) :
    u₁ = u₂ ∧ α₁ = α₂ ∧ rhs₁ = rhs₂ := by
  have ⟨hu, hrhs⟩ := LeafTree.replaceAt_eq_of_leafAt_eq_some_inj hleaf₁ hleaf₂ hrule₁.ne_leaf heq
  subst hu
  rw [hleaf₁] at hleaf₂
  exact ⟨rfl, Option.some.inj hleaf₂, hrhs⟩

/-- The translation $\tau_A = \{(s, t) \in T_\Gamma \times T_\Delta \mid
a_0(1) \Rightarrow_{A, s^\#}^* t\}$ realized by `A` (`main.tex:296-300`). -/
def ATT.translation {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    (A : ATT Γ Δ S I) : Set (RankedTree Γ × RankedTree Δ) :=
  { x | Relation.ReflTransGen (A.Step x.1) (.leaf (.synth A.init [1])) x.2.toLeafTree }

theorem ATT.mem_translation {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ} {g : RankedTree Δ} :
    (s, g) ∈ A.translation ↔
      Relation.ReflTransGen (A.Step s) (.leaf (.synth A.init [1])) g.toLeafTree := by rfl

/-- The domain $\mathrm{dom}(A) = \mathrm{dom}(\tau_A)$ (`main.tex:302`). -/
def ATT.dom {Γ Δ : RankedAlphabet.{u}} {S I : Type u} (A : ATT Γ Δ S I) :
    Set (RankedTree Γ) :=
  relDom A.translation

theorem ATT.mem_dom {Γ Δ : RankedAlphabet.{u}} {S I : Type u} {A : ATT Γ Δ S I}
    {s : RankedTree Γ} : s ∈ A.dom ↔ ∃ g, (s, g) ∈ A.translation :=
  mem_relDom

/-- The range $\mathrm{range}(A) = \mathrm{range}(\tau_A)$ (`main.tex:302`). -/
def ATT.range {Γ Δ : RankedAlphabet.{u}} {S I : Type u} (A : ATT Γ Δ S I) :
    Set (RankedTree Δ) :=
  relRange A.translation

theorem ATT.mem_range {Γ Δ : RankedAlphabet.{u}} {S I : Type u} {A : ATT Γ Δ S I}
    {g : RankedTree Δ} : g ∈ A.range ↔ ∃ s, (s, g) ∈ A.translation :=
  mem_relRange

/-- An $att$ is functional if $\tau_A$ is a partial function (`main.tex:301`). -/
def ATT.IsFunctional {Γ Δ : RankedAlphabet.{u}} {S I : Type u} (A : ATT Γ Δ S I) : Prop :=
  IsFunctionalRel A.translation

theorem ATT.isFunctional_iff {Γ Δ : RankedAlphabet.{u}} {S I : Type u} {A : ATT Γ Δ S I} :
    A.IsFunctional ↔ IsFunctionalRel A.translation := by rfl

/-- An $att$ is circular if some $\alpha(v) \in \mathrm{SI}(s^\#)$ derives in $\ge 1$ steps a tree
containing $\alpha(v)$ (`main.tex:423-424`). -/
def ATT.IsCircular {Γ Δ : RankedAlphabet.{u}} {S I : Type u} (A : ATT Γ Δ S I) : Prop :=
  ∃ (s : RankedTree Γ) (α : AttrInst S I) (t : LeafTree Δ (AttrInst S I)),
    (α.node = [] ∨ ∃ v ∈ s.nodeSet, α.node = 1 :: v) ∧
    Relation.TransGen (A.Step s) (.leaf α) t ∧
    α ∈ t.leafSet

theorem ATT.isCircular_iff {Γ Δ : RankedAlphabet.{u}} {S I : Type u} {A : ATT Γ Δ S I} :
    A.IsCircular ↔
      ∃ (s : RankedTree Γ) (α : AttrInst S I) (t : LeafTree Δ (AttrInst S I)),
        (α.node = [] ∨ ∃ v ∈ s.nodeSet, α.node = 1 :: v) ∧
        Relation.TransGen (A.Step s) (.leaf α) t ∧
        α ∈ t.leafSet := by rfl

/-! ### Compositional Step-Counted Derivations (`DerivesN`) -/

/-- Exact step-counted compositional derivation tree: `A.DerivesN s n t g` holds iff `t` derives
the ground tree `g` in exactly `n` rule applications under `A` on `s^\#`. -/
inductive ATT.DerivesN {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    (A : ATT Γ Δ S I) (s : RankedTree Γ) :
    ℕ → LeafTree Δ (AttrInst S I) → RankedTree Δ → Prop where
  /-- Output symbol node whose children derive their respective subtrees. -/
  | node {σ : Δ.Sym} {ch : Fin (Δ.rank σ) → LeafTree Δ (AttrInst S I)}
      {ns : Fin (Δ.rank σ) → ℕ} {gs : Fin (Δ.rank σ) → RankedTree Δ}
      (hch : ∀ i, A.DerivesN s (ns i) (ch i) (gs i)) :
      A.DerivesN s (∑ i, ns i) (.node σ ch) (.node σ gs)
  /-- Attribute leaf expanded by a valid rule in 1 step plus `n` remaining steps. -/
  | leaf {n : ℕ} {α : AttrInst S I} {rhs : LeafTree Δ (AttrInst S I)} {g : RankedTree Δ}
      (hrule : A.HasRule s α rhs) (hrest : A.DerivesN s n rhs g) :
      A.DerivesN s (n + 1) (.leaf α) g

theorem ATT.derivesN_toLeafTree {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    (A : ATT Γ Δ S I) (s : RankedTree Γ) (g : RankedTree Δ) :
    A.DerivesN s 0 g.toLeafTree g := by
  induction g with
  | node σ ch ih =>
    rw [RankedTree.toLeafTree_node]
    have hzero : (0 : ℕ) = ∑ _i : Fin (Δ.rank σ), (0 : ℕ) := by simp
    rw [hzero]
    exact ATT.DerivesN.node ih

theorem ATT.derivesN_node_iff {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    (A : ATT Γ Δ S I) (s : RankedTree Γ) (n : ℕ)
    (σ : Δ.Sym) (ch : Fin (Δ.rank σ) → LeafTree Δ (AttrInst S I)) (g : RankedTree Δ) :
    A.DerivesN s n (.node σ ch) g ↔
      ∃ (ns : Fin (Δ.rank σ) → ℕ) (gs : Fin (Δ.rank σ) → RankedTree Δ),
        n = ∑ i, ns i ∧ g = .node σ gs ∧ ∀ i, A.DerivesN s (ns i) (ch i) (gs i) := by
  constructor
  · intro h
    cases h with
    | node hch => exact ⟨_, _, rfl, rfl, hch⟩
  · rintro ⟨ns, gs, rfl, rfl, hch⟩
    exact ATT.DerivesN.node hch

theorem ATT.derivesN_leaf_iff {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    (A : ATT Γ Δ S I) (s : RankedTree Γ) (n : ℕ) (α : AttrInst S I) (g : RankedTree Δ) :
    A.DerivesN s n (.leaf α) g ↔
      ∃ (m : ℕ) (rhs : LeafTree Δ (AttrInst S I)),
        n = m + 1 ∧ A.HasRule s α rhs ∧ A.DerivesN s m rhs g := by
  constructor
  · intro h
    cases h with
    | leaf hrule hrest => exact ⟨_, _, rfl, hrule, hrest⟩
  · rintro ⟨m, rhs, rfl, hrule, hrest⟩
    exact ATT.DerivesN.leaf hrule hrest

theorem ATT.derivesN_of_leaf_mem {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ} {n : ℕ}
    {t : LeafTree Δ (AttrInst S I)} {g : RankedTree Δ} {α : AttrInst S I}
    (hd : A.DerivesN s n t g) (hα : α ∈ t.leafSet) :
    ∃ (m : ℕ) (g' : RankedTree Δ), m ≤ n ∧ A.DerivesN s m (.leaf α) g' := by
  induction hd with
  | node hch ih =>
    rename_i σ ch ns gs
    simp only [LeafTree.leafSet_node, Set.mem_iUnion] at hα
    rcases hα with ⟨i, hi⟩
    rcases ih i hi with ⟨m, g', hm, hdm⟩
    have hle : ns i ≤ ∑ j, ns j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    exact ⟨m, g', le_trans hm hle, hdm⟩
  | @leaf m' α' rhs g' hrule hrest _ =>
    simp only [LeafTree.leafSet_leaf, Set.mem_singleton_iff] at hα
    subst hα
    exact ⟨m' + 1, g', le_rfl, ATT.DerivesN.leaf hrule hrest⟩

private theorem ATT.step_node_child {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ} (σ : Δ.Sym)
    (ch : Fin (Δ.rank σ) → LeafTree Δ (AttrInst S I)) (i : Fin (Δ.rank σ))
    {t' : LeafTree Δ (AttrInst S I)} (hstep : A.Step s (ch i) t') :
    A.Step s (.node σ ch) (.node σ (Function.update ch i t')) := by
  cases hstep with
  | mk hleaf hrule =>
    rename_i rhs u α
    have hleaf' : (LeafTree.node σ ch).leafAt ((i.val + 1) :: u) = some α := by
      rw [LeafTree.leafAt_node_cons]
      have hb : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ Δ.rank σ := ⟨by omega, by omega⟩
      rw [dite_eq_left_of_eq_true (eq_true hb)]
      have hi : (⟨i.val + 1 - 1, by omega⟩ : Fin (Δ.rank σ)) = i := by ext; simp
      simpa [hi] using hleaf
    have hrep : (LeafTree.node σ ch).replaceAt ((i.val + 1) :: u) rhs =
        .node σ (Function.update ch i ((ch i).replaceAt u rhs)) := by
      rw [LeafTree.replaceAt_node_cons]
      congr 1
      funext j
      by_cases hji : j = i
      · subst hji; simp
      · have hval : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
        simp [hval, hji]
    rw [← hrep]
    exact ATT.Step.mk hleaf' hrule

private theorem ATT.reflTransGen_node_child {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ} (σ : Δ.Sym)
    (ch : Fin (Δ.rank σ) → LeafTree Δ (AttrInst S I)) (i : Fin (Δ.rank σ))
    {t' : LeafTree Δ (AttrInst S I)} (h : Relation.ReflTransGen (A.Step s) (ch i) t') :
    Relation.ReflTransGen (A.Step s) (.node σ ch) (.node σ (Function.update ch i t')) := by
  induction h with
  | refl =>
    have hupd : Function.update ch i (ch i) = ch := Function.update_eq_self i ch
    rw [hupd]
  | tail hab hbc ih =>
    rename_i b c
    have hstep := ATT.step_node_child σ (Function.update ch i b) i (by simpa using hbc)
    rw [Function.update_idem] at hstep
    exact Relation.ReflTransGen.tail ih hstep

private theorem ATT.reflTransGen_node_all {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ} (σ : Δ.Sym)
    (ch₁ ch₂ : Fin (Δ.rank σ) → LeafTree Δ (AttrInst S I))
    (h : ∀ i, Relation.ReflTransGen (A.Step s) (ch₁ i) (ch₂ i)) :
    Relation.ReflTransGen (A.Step s) (.node σ ch₁) (.node σ ch₂) := by
  classical
  have aux : ∀ (k : ℕ) (hk : k ≤ Δ.rank σ),
      Relation.ReflTransGen (A.Step s) (.node σ ch₁)
        (.node σ fun i ↦ if i.val < k then ch₂ i else ch₁ i) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.not_lt_zero, ↓reduceIte]
      exact Relation.ReflTransGen.refl
    | succ k ih =>
      have hk' : k ≤ Δ.rank σ := by omega
      have hprev := ih hk'
      let j : Fin (Δ.rank σ) := ⟨k, hk⟩
      let mid : Fin (Δ.rank σ) → LeafTree Δ (AttrInst S I) :=
        fun i ↦ if i.val < k then ch₂ i else ch₁ i
      have hmidj : mid j = ch₁ j := by simp [mid, j]
      have hstep := ATT.reflTransGen_node_child σ mid j (by simpa [hmidj] using h j)
      have hfun : Function.update mid j (ch₂ j) =
          fun i ↦ if i.val < k + 1 then ch₂ i else ch₁ i := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [j]
        · have hne : i.val ≠ k := fun hval ↦ hij (Fin.ext hval)
          simp only [Function.update_of_ne hij, mid]
          have hiff : (i.val < k) ↔ (i.val < k + 1) := by omega
          simp [hiff]
      rw [hfun] at hstep
      exact Relation.ReflTransGen.trans hprev hstep
  have hall := aux (Δ.rank σ) le_rfl
  have heq : (fun i : Fin (Δ.rank σ) ↦ if i.val < Δ.rank σ then ch₂ i else ch₁ i) = ch₂ := by
    funext i; simp [i.isLt]
  rwa [heq] at hall

theorem ATT.DerivesN.toReflTransGen {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ} {n : ℕ}
    {t : LeafTree Δ (AttrInst S I)} {g : RankedTree Δ}
    (hd : A.DerivesN s n t g) : Relation.ReflTransGen (A.Step s) t g.toLeafTree := by
  induction hd with
  | node hch ih =>
    rw [RankedTree.toLeafTree_node]
    exact ATT.reflTransGen_node_all _ _ _ ih
  | @leaf _ α rhs _ hrule _ ih =>
    have hstep : A.Step s (.leaf α) rhs := by
      simpa [LeafTree.replaceAt_nil] using
        ATT.Step.mk (u := []) (LeafTree.leafAt_leaf_nil α) hrule
    exact Relation.ReflTransGen.head hstep ih

theorem ATT.derivesN_of_step {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ} {n : ℕ}
    {t t' : LeafTree Δ (AttrInst S I)} {g : RankedTree Δ}
    (hstep : A.Step s t t') (hd : A.DerivesN s n t' g) :
    A.DerivesN s (n + 1) t g := by
  cases hstep with
  | mk hleaf hrule =>
    rename_i rhs u α
    induction t generalizing u n g with
    | leaf β =>
      cases u with
      | nil =>
        rw [LeafTree.leafAt_leaf_nil] at hleaf
        have hEq := Option.some.inj hleaf
        subst hEq
        rw [LeafTree.replaceAt_nil] at hd
        exact ATT.DerivesN.leaf hrule hd
      | cons _ _ =>
        rw [LeafTree.leafAt_leaf_cons] at hleaf
        cases hleaf
    | node σ ch ih =>
      cases u with
      | nil =>
        rw [LeafTree.leafAt_node_nil] at hleaf
        cases hleaf
      | cons k u =>
        rw [LeafTree.leafAt_node_cons] at hleaf
        split_ifs at hleaf with hk
        let j : Fin (Δ.rank σ) := ⟨k - 1, by omega⟩
        rw [LeafTree.replaceAt_node_cons] at hd
        rcases (A.derivesN_node_iff s n σ _ g).mp hd with ⟨ns, gs, rfl, rfl, hch⟩
        have hchj : A.DerivesN s (ns j) ((ch j).replaceAt u rhs) (gs j) := by
          have hj := hch j
          have hval : j.val + 1 = k := by dsimp [j]; omega
          simpa [hval] using hj
        have hnewj : A.DerivesN s (ns j + 1) (ch j) (gs j) := ih j hleaf hchj
        let ns' : Fin (Δ.rank σ) → ℕ := Function.update ns j (ns j + 1)
        have hsum : (∑ i, ns i) + 1 = ∑ i, ns' i := by
          classical
          have h1 := Finset.add_sum_erase Finset.univ ns (Finset.mem_univ j)
          have h2 := Finset.add_sum_erase Finset.univ ns' (Finset.mem_univ j)
          have herase : ∑ i ∈ Finset.univ.erase j, ns' i = ∑ i ∈ Finset.univ.erase j, ns i := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hij : i ≠ j := (Finset.mem_erase.mp hi).1
            simp [ns', hij]
          have hj' : ns' j = ns j + 1 := by simp [ns']
          omega
        rw [hsum]
        refine ATT.DerivesN.node fun i ↦ ?_
        by_cases hij : i = j
        · subst hij; simpa [ns'] using hnewj
        · have hne : i.val + 1 ≠ k := by
            intro heq; apply hij; ext; dsimp [j]; omega
          have hi := hch i
          simp only [hne, ↓reduceIte] at hi
          simpa [ns', hij] using hi

/-- Reflexive-transitive single-leaf rewriting to a ground output tree is equivalent to
compositional step-counted derivation. -/
theorem ATT.reflTransGen_step_iff_exists_derivesN {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    (A : ATT Γ Δ S I) (s : RankedTree Γ) (t : LeafTree Δ (AttrInst S I)) (g : RankedTree Δ) :
    Relation.ReflTransGen (A.Step s) t g.toLeafTree ↔ ∃ n, A.DerivesN s n t g := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, A.derivesN_toLeafTree s g⟩
    | head hstep _ ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, A.derivesN_of_step hstep hn⟩
  · rintro ⟨n, hn⟩
    exact hn.toReflTransGen

theorem ATT.mem_translation_iff_exists_derivesN {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    (A : ATT Γ Δ S I) (s : RankedTree Γ) (g : RankedTree Δ) :
    (s, g) ∈ A.translation ↔ ∃ n, A.DerivesN s n (.leaf (.synth A.init [1])) g :=
  A.reflTransGen_step_iff_exists_derivesN s (.leaf (.synth A.init [1])) g

theorem ATT.derivesN_unique_of_isDeterministic {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} (hdet : A.IsDeterministic) {s : RankedTree Γ}
    {n₁ n₂ : ℕ} {t : LeafTree Δ (AttrInst S I)} {g₁ g₂ : RankedTree Δ}
    (h₁ : A.DerivesN s n₁ t g₁) (h₂ : A.DerivesN s n₂ t g₂) : n₁ = n₂ ∧ g₁ = g₂ := by
  induction h₁ generalizing n₂ g₂ with
  | node hch₁ ih =>
    rename_i σ ch ns₁ gs₁
    rcases (A.derivesN_node_iff s n₂ σ ch g₂).mp h₂ with ⟨ns₂, gs₂, rfl, rfl, hch₂⟩
    have hall : ∀ i, ns₁ i = ns₂ i ∧ gs₁ i = gs₂ i := fun i ↦ ih i (hch₂ i)
    refine ⟨Finset.sum_congr rfl fun i _ ↦ (hall i).1, ?_⟩
    congr 1
    funext i
    exact (hall i).2
  | leaf hrule₁ hrest₁ ih =>
    rename_i m₁ α rhs₁ g₁
    rcases (A.derivesN_leaf_iff s n₂ α g₂).mp h₂ with ⟨m₂, rhs₂, rfl, hrule₂, hrest₂⟩
    have hrhs : rhs₁ = rhs₂ := ATT.HasRule.unique_of_isDeterministic hdet hrule₁ hrule₂
    subst hrhs
    rcases ih hrest₂ with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

theorem ATT.isFunctionalRel_of_isDeterministic {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} (hdet : A.IsDeterministic) : A.IsFunctional := by
  rw [ATT.IsFunctional, isFunctionalRel_iff]
  intro s g₁ g₂ h₁ h₂
  rcases (A.mem_translation_iff_exists_derivesN s g₁).mp h₁ with ⟨n₁, hn₁⟩
  rcases (A.mem_translation_iff_exists_derivesN s g₂).mp h₂ with ⟨n₂, hn₂⟩
  exact (A.derivesN_unique_of_isDeterministic hdet hn₁ hn₂).2

/-! ### Top-Down Relabelings as ATTs Without Inherited Attributes (`main.tex:476-486`) -/

/-- Realize a (possibly nondeterministic) top-down relabeling `T` as an $att$ without inherited
attributes (`I = PEmpty`), faithfully following `main.tex:476-486`. -/
noncomputable def TopDownRelabeling.toATT {Γ Γ' : RankedAlphabet.{u}} {Q : Type u}
    (T : TopDownRelabeling Γ Γ' Q) : ATT Γ Γ' Q PEmpty.{u + 1} where
  init := T.init
  synthRules σ q := by
    classical
    exact (T.rules σ q).image fun r ↦
      .node r.1.1 fun i ↦ .leaf (.synth (r.2 (Fin.cast r.1.2 i)) (Fin.cast r.1.2 i))
  inhRules _ b := PEmpty.elim b
  rootRules b := PEmpty.elim b

theorem TopDownRelabeling.isDeterministic_toATT_iff {Γ Γ' : RankedAlphabet.{u}} {Q : Type u}
    (T : TopDownRelabeling Γ Γ' Q) :
    T.toATT.IsDeterministic ↔ T.IsDeterministic := by
  classical
  rw [ATT.isDeterministic_iff, TopDownRelabeling.isDeterministic_iff]
  constructor
  · intro hdet σ q
    have hcard := hdet.1 σ q
    dsimp only [TopDownRelabeling.toATT] at hcard
    have hinj : Function.Injective
        (fun r : { σ' : Γ'.Sym // Γ'.rank σ' = Γ.rank σ } × (Fin (Γ.rank σ) → Q) ↦
          (LeafTree.node r.1.1 fun i ↦
            .leaf (.synth (r.2 (Fin.cast r.1.2 i)) (Fin.cast r.1.2 i)) :
            LeafTree Γ' (RhsVar Q PEmpty.{u + 1} (Γ.rank σ)))) := by
      intro ⟨⟨σ₁, h₁⟩, qs₁⟩ ⟨⟨σ₂, h₂⟩, qs₂⟩ h
      rcases LeafTree.node.inj h with ⟨rfl, hch⟩
      have hfun := eq_of_heq hch
      congr 1
      funext i
      have hi := congrFun hfun (Fin.cast h₁.symm i)
      have hcast : Fin.cast h₁ (Fin.cast h₁.symm i) = i := by ext; rfl
      simp only [hcast, LeafTree.leaf.injEq, RhsVar.synth.injEq] at hi
      exact hi.1
    rwa [Finset.card_image_of_injective _ hinj] at hcard
  · intro hdet
    refine ⟨fun σ q ↦ ?_, fun _ b ↦ PEmpty.elim b, fun b ↦ PEmpty.elim b⟩
    dsimp only [TopDownRelabeling.toATT]
    exact le_trans Finset.card_image_le (hdet σ q)

private theorem TopDownRelabeling.derives_iff_toATT_derivesN {Γ Γ' : RankedAlphabet.{u}}
    {Q : Type u} (T : TopDownRelabeling Γ Γ' Q) (s : RankedTree Γ) :
    ∀ (v : List ℕ) (sub : RankedTree Γ), s.subtreeAt v = some sub →
      ∀ (q : Q) (t : RankedTree Γ'),
        T.Derives q sub t ↔ ∃ n, T.toATT.DerivesN s n (.leaf (.synth q (1 :: v))) t := by
  classical
  intro v sub hsub
  induction sub generalizing v with
  | node σ ch ih =>
    intro q t
    have hl : s.labelAt v = some σ := (s.labelAt_eq_some_iff_subtreeAt v σ).mpr ⟨ch, hsub⟩
    have hchSub : ∀ i : Fin (Γ.rank σ), s.subtreeAt (v ++ [i.val + 1]) = some (ch i) :=
      fun i ↦ RankedTree.subtreeAt_append_child hsub i
    rw [T.derives_node_iff]
    constructor
    · rintro ⟨σ', qs, ch', hrule, hchTd, rfl⟩
      have hih : ∀ i, ∃ n, T.toATT.DerivesN s n
          (.leaf (.synth (qs i) (1 :: (v ++ [i.val + 1])))) (ch' i) :=
        fun i ↦ (ih i (v ++ [i.val + 1]) (hchSub i) (qs i) (ch' i)).mp (hchTd i)
      choose ns hns using hih
      let rhs : LeafTree Γ' (RhsVar Q PEmpty.{u + 1} (Γ.rank σ)) :=
        .node σ'.1 fun i ↦ .leaf (.synth (qs (Fin.cast σ'.2 i)) (Fin.cast σ'.2 i))
      have hξ : rhs ∈ T.toATT.synthRules σ q := by
        dsimp only [TopDownRelabeling.toATT]
        exact Finset.mem_image.mpr ⟨(σ', qs), hrule, rfl⟩
      refine ⟨(∑ i : Fin (Γ'.rank σ'.1), ns (Fin.cast σ'.2 i)) + 1, ?_⟩
      refine ATT.DerivesN.leaf (ATT.HasRule.synth hl hξ) ?_
      rw [RankedTree.mkNodeCast_eq]
      simp only [rhs, instRhs_node, instRhs_leaf_synth, List.cons_append]
      exact ATT.DerivesN.node fun i ↦ hns (Fin.cast σ'.2 i)
    · rintro ⟨n, hd⟩
      rcases (T.toATT.derivesN_leaf_iff s n _ t).mp hd with ⟨m, rhs, rfl, hrule, hrest⟩
      cases hrule with
      | synth hl' hξ =>
        rw [hl] at hl'
        have hσEq := Option.some.inj hl'
        subst hσEq
        dsimp only [TopDownRelabeling.toATT] at hξ
        rcases Finset.mem_image.mp hξ with ⟨⟨σ', qs⟩, hTrule, rfl⟩
        simp only [instRhs_node, instRhs_leaf_synth, List.cons_append] at hrest
        rcases (T.toATT.derivesN_node_iff s m σ'.1 _ t).mp hrest with ⟨ns, gs, _, rfl, hch⟩
        refine ⟨σ', qs, fun i ↦ gs (Fin.cast σ'.2.symm i), hTrule, ?_, ?_⟩
        · intro i
          apply (ih i (v ++ [i.val + 1]) (hchSub i) (qs i) _).mpr
          have hi := hch (Fin.cast σ'.2.symm i)
          have hcast : Fin.cast σ'.2 (Fin.cast σ'.2.symm i) = i := by ext; rfl
          rw [hcast] at hi
          exact ⟨ns (Fin.cast σ'.2.symm i), hi⟩
        · rw [RankedTree.mkNodeCast_eq]
          rfl

theorem TopDownRelabeling.translation_toATT {Γ Γ' : RankedAlphabet.{u}} {Q : Type u}
    (T : TopDownRelabeling Γ Γ' Q) : T.toATT.translation = T.translation := by
  ext ⟨s, t⟩
  rw [ATT.mem_translation_iff_exists_derivesN, TopDownRelabeling.mem_translation]
  exact (T.derives_iff_toATT_derivesN s [] s (RankedTree.subtreeAt_nil s) T.init t).symm

/-! ### ATTs with Look-Ahead (`att^R`) and with Look-Around (`att^U`) (`main.tex:457-497`) -/

/-- An attributed tree transducer with regular look-ahead (`att^R`): a pair $(B, A')$ of a
bottom-up relabeling $B$ and an $att$ $A'$ (`main.tex:457-469`). -/
structure ATTR (Γ Δ : RankedAlphabet.{u}) : Type (u + 1) where
  /-- Intermediate ranked alphabet produced by the look-ahead. -/
  Mid : RankedAlphabet.{u}
  /-- State type of the bottom-up look-ahead. -/
  BuState : Type u
  /-- Finiteness of bottom-up states. -/
  [fintypeBuState : Fintype BuState]
  /-- Decidable equality on bottom-up states. -/
  [decidableEqBuState : DecidableEq BuState]
  /-- Synthesized attributes of the $att$. -/
  Synth : Type u
  /-- Finiteness of synthesized attributes. -/
  [fintypeSynth : Fintype Synth]
  /-- Decidable equality on synthesized attributes. -/
  [decidableEqSynth : DecidableEq Synth]
  /-- Inherited attributes of the $att$. -/
  Inh : Type u
  /-- Finiteness of inherited attributes. -/
  [fintypeInh : Fintype Inh]
  /-- Decidable equality on inherited attributes. -/
  [decidableEqInh : DecidableEq Inh]
  /-- Bottom-up look-ahead relabeling. -/
  bu : BottomUpRelabeling Γ Mid BuState
  /-- Underlying attributed tree transducer. -/
  att : ATT Mid Δ Synth Inh

instance ATTR.instFintypeBuState {Γ Δ : RankedAlphabet.{u}} (A : ATTR Γ Δ) :
    Fintype A.BuState := A.fintypeBuState

instance ATTR.instDecidableEqBuState {Γ Δ : RankedAlphabet.{u}} (A : ATTR Γ Δ) :
    DecidableEq A.BuState := A.decidableEqBuState

instance ATTR.instFintypeSynth {Γ Δ : RankedAlphabet.{u}} (A : ATTR Γ Δ) :
    Fintype A.Synth := A.fintypeSynth

instance ATTR.instDecidableEqSynth {Γ Δ : RankedAlphabet.{u}} (A : ATTR Γ Δ) :
    DecidableEq A.Synth := A.decidableEqSynth

instance ATTR.instFintypeInh {Γ Δ : RankedAlphabet.{u}} (A : ATTR Γ Δ) :
    Fintype A.Inh := A.fintypeInh

instance ATTR.instDecidableEqInh {Γ Δ : RankedAlphabet.{u}} (A : ATTR Γ Δ) :
    DecidableEq A.Inh := A.decidableEqInh

/-- The translation $\tau_{\hat{A}} = \tau_B \circ \tau_{A'}$ realized by an $att^R$
(`main.tex:464-466`). -/
def ATTR.translation {Γ Δ : RankedAlphabet.{u}} (A : ATTR Γ Δ) :
    Set (RankedTree Γ × RankedTree Δ) :=
  relComp A.bu.translation A.att.translation

theorem ATTR.mem_translation {Γ Δ : RankedAlphabet.{u}} {A : ATTR Γ Δ}
    {s : RankedTree Γ} {g : RankedTree Δ} :
    (s, g) ∈ A.translation ↔ ∃ m, (s, m) ∈ A.bu.translation ∧ (m, g) ∈ A.att.translation :=
  mem_relComp

/-- An $att^R$ is deterministic (`datt^R`) if its underlying $att$ is deterministic
(`main.tex:468`). -/
def ATTR.IsDeterministic {Γ Δ : RankedAlphabet.{u}} (A : ATTR Γ Δ) : Prop :=
  A.att.IsDeterministic

theorem ATTR.isDeterministic_iff {Γ Δ : RankedAlphabet.{u}} {A : ATTR Γ Δ} :
    A.IsDeterministic ↔ A.att.IsDeterministic := by rfl

theorem ATTR.isFunctionalRel_of_isDeterministic {Γ Δ : RankedAlphabet.{u}}
    {A : ATTR Γ Δ} (hdet : A.IsDeterministic) : IsFunctionalRel A.translation :=
  isFunctionalRel_relComp A.bu.isFunctionalRel_translation
    (A.att.isFunctionalRel_of_isDeterministic hdet)

/-- An attributed tree transducer with regular look-around (`att^U`): a pair $(U, A')$ of a
look-around $U$ and an $att$ $A'$ (`main.tex:487-497`). -/
structure ATTU (Γ Δ : RankedAlphabet.{u}) : Type (u + 1) where
  /-- Intermediate ranked alphabet produced by the look-around. -/
  Mid : RankedAlphabet.{u}
  /-- Synthesized attributes of the $att$. -/
  Synth : Type u
  /-- Finiteness of synthesized attributes. -/
  [fintypeSynth : Fintype Synth]
  /-- Decidable equality on synthesized attributes. -/
  [decidableEqSynth : DecidableEq Synth]
  /-- Inherited attributes of the $att$. -/
  Inh : Type u
  /-- Finiteness of inherited attributes. -/
  [fintypeInh : Fintype Inh]
  /-- Decidable equality on inherited attributes. -/
  [decidableEqInh : DecidableEq Inh]
  /-- Regular look-around preprocessing phase. -/
  lookAround : LookAround Γ Mid
  /-- Underlying attributed tree transducer. -/
  att : ATT Mid Δ Synth Inh

instance ATTU.instFintypeSynth {Γ Δ : RankedAlphabet.{u}} (A : ATTU Γ Δ) :
    Fintype A.Synth := A.fintypeSynth

instance ATTU.instDecidableEqSynth {Γ Δ : RankedAlphabet.{u}} (A : ATTU Γ Δ) :
    DecidableEq A.Synth := A.decidableEqSynth

instance ATTU.instFintypeInh {Γ Δ : RankedAlphabet.{u}} (A : ATTU Γ Δ) :
    Fintype A.Inh := A.fintypeInh

instance ATTU.instDecidableEqInh {Γ Δ : RankedAlphabet.{u}} (A : ATTU Γ Δ) :
    DecidableEq A.Inh := A.decidableEqInh

/-- The translation $\tau_{\breve{A}} = \tau_U \circ \tau_{A'}$ realized by an $att^U$
(`main.tex:490-492`). -/
def ATTU.translation {Γ Δ : RankedAlphabet.{u}} (A : ATTU Γ Δ) :
    Set (RankedTree Γ × RankedTree Δ) :=
  relComp A.lookAround.translation A.att.translation

theorem ATTU.mem_translation {Γ Δ : RankedAlphabet.{u}} {A : ATTU Γ Δ}
    {s : RankedTree Γ} {g : RankedTree Δ} :
    (s, g) ∈ A.translation ↔
      ∃ m, (s, m) ∈ A.lookAround.translation ∧ (m, g) ∈ A.att.translation :=
  mem_relComp

/-- The domain $\mathrm{dom}(\breve{A}) = \mathrm{dom}(\tau_{\breve{A}})$ of an $att^U$. -/
def ATTU.dom {Γ Δ : RankedAlphabet.{u}} (A : ATTU Γ Δ) : Set (RankedTree Γ) :=
  relDom A.translation

theorem ATTU.mem_dom {Γ Δ : RankedAlphabet.{u}} {A : ATTU Γ Δ} {s : RankedTree Γ} :
    s ∈ A.dom ↔ ∃ g, (s, g) ∈ A.translation :=
  mem_relDom

/-- The range $\mathrm{range}(\breve{A}) = \mathrm{range}(\tau_{\breve{A}})$ of an $att^U$. -/
def ATTU.range {Γ Δ : RankedAlphabet.{u}} (A : ATTU Γ Δ) : Set (RankedTree Δ) :=
  relRange A.translation

theorem ATTU.mem_range {Γ Δ : RankedAlphabet.{u}} {A : ATTU Γ Δ} {g : RankedTree Δ} :
    g ∈ A.range ↔ ∃ s, (s, g) ∈ A.translation :=
  mem_relRange

/-- An $att^U$ is deterministic (`datt^U`) if its underlying $att$ is deterministic
(`main.tex:496`). -/
def ATTU.IsDeterministic {Γ Δ : RankedAlphabet.{u}} (A : ATTU Γ Δ) : Prop :=
  A.att.IsDeterministic

theorem ATTU.isDeterministic_iff {Γ Δ : RankedAlphabet.{u}} {A : ATTU Γ Δ} :
    A.IsDeterministic ↔ A.att.IsDeterministic := by rfl

/-- An $att^U$ is functional if its realized translation is a partial function. -/
def ATTU.IsFunctional {Γ Δ : RankedAlphabet.{u}} (A : ATTU Γ Δ) : Prop :=
  IsFunctionalRel A.translation

theorem ATTU.isFunctional_iff {Γ Δ : RankedAlphabet.{u}} {A : ATTU Γ Δ} :
    A.IsFunctional ↔ IsFunctionalRel A.translation := by rfl

theorem ATTU.isFunctionalRel_of_isDeterministic {Γ Δ : RankedAlphabet.{u}}
    {A : ATTU Γ Δ} (hdet : A.IsDeterministic) : A.IsFunctional :=
  isFunctionalRel_relComp A.lookAround.isFunctionalRel_translation
    (A.att.isFunctionalRel_of_isDeterministic hdet)

/-- Embed any plain $att$ as an $att^U$ using the identity look-around. -/
def ATT.toATTU {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
    (A : ATT Γ Δ S I) : ATTU Γ Δ where
  Mid := Γ
  Synth := S
  Inh := I
  lookAround := LookAround.id Γ
  att := A

theorem ATT.translation_toATTU {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
    (A : ATT Γ Δ S I) : A.toATTU.translation = A.translation := by
  ext ⟨s, t⟩
  simp only [ATTU.translation, ATT.toATTU, mem_relComp, LookAround.translation_id,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, rfl, hm⟩; exact hm
  · intro h; exact ⟨s, rfl, h⟩

/-! ### Example 1 (`\label{att example}`, `main.tex:310-334`) -/

/-- Input alphabet $\Sigma = \{f^2, e^0\}$ for Example 1 (`main.tex:312`). -/
inductive Ex1InSym : Type where
  | f : Ex1InSym
  | e : Ex1InSym
  deriving DecidableEq

instance : Fintype Ex1InSym where
  elems := {.f, .e}
  complete := fun x ↦ by cases x <;> simp

/-- Ranked input alphabet $\Sigma = \{f^2, e^0\}$ of Example 1. -/
abbrev ex1InAlphabet : RankedAlphabet.{0} where
  Sym := Ex1InSym
  rank
    | .f => 2
    | .e => 0

/-- Output alphabet $\Delta = \{d^1, e^0\}$ for Example 1 (`main.tex:312`). -/
inductive Ex1OutSym : Type where
  | d : Ex1OutSym
  | e : Ex1OutSym
  deriving DecidableEq

instance : Fintype Ex1OutSym where
  elems := {.d, .e}
  complete := fun x ↦ by cases x <;> simp

/-- Ranked output alphabet $\Delta = \{d^1, e^0\}$ of Example 1. -/
abbrev ex1OutAlphabet : RankedAlphabet.{0} where
  Sym := Ex1OutSym
  rank
    | .d => 1
    | .e => 0

/-- The unary output tree $d^n(e)$ over $\Delta = \{d^1, e^0\}$ (`main.tex:329-330`). -/
def ex1Chain : ℕ → RankedTree ex1OutAlphabet
  | 0 => .node .e Fin.elim0
  | n + 1 => .node .d fun _ ↦ ex1Chain n

/-- Wrap a leaf tree with `n` unary `d` constructors. -/
private def ex1Wrap {Λ : Type} : ℕ → LeafTree ex1OutAlphabet Λ → LeafTree ex1OutAlphabet Λ
  | 0, t => t
  | n + 1, t => .node .d fun _ ↦ ex1Wrap n t

private theorem ex1Wrap_add {Λ : Type} (m n : ℕ) (t : LeafTree ex1OutAlphabet Λ) :
    ex1Wrap (m + n) t = ex1Wrap m (ex1Wrap n t) := by
  induction m with
  | zero => simp [ex1Wrap]
  | succ m ih =>
    have h : m + 1 + n = (m + n) + 1 := by omega
    rw [h]
    simp only [ex1Wrap, ih]

/-- The deterministic attributed tree transducer $A$ of Example 1 (`\label{att example}`,
`main.tex:310-334`) computing $s \mapsto d^{\mathrm{size}(s)}(e)$. -/
def example1ATT : ATT ex1InAlphabet ex1OutAlphabet PUnit.{1} PUnit.{1} where
  init := PUnit.unit
  synthRules σ _ :=
    match σ with
    | .f => {.node .d fun _ ↦ .leaf (.synth PUnit.unit ⟨1, by decide⟩)}
    | .e => {.node .d fun _ ↦ .leaf (.inh PUnit.unit)}
  inhRules σ _ i :=
    match σ, i with
    | .f, ⟨0, _⟩ => {.leaf (.inh PUnit.unit)}
    | .f, ⟨1, _⟩ => {.leaf (.synth PUnit.unit ⟨0, by decide⟩)}
    | .e, i => Fin.elim0 i
  rootRules _ := {.node .e Fin.elim0}

theorem example1ATT_isDeterministic : example1ATT.IsDeterministic := by
  refine ⟨fun σ _ ↦ ?_, fun σ _ i ↦ ?_, fun _ ↦ ?_⟩
  · cases σ <;> simp [example1ATT]
  · cases σ with
    | f =>
      rcases i with ⟨k, hk⟩
      match k, hk with
      | 0, _ => simp [example1ATT]
      | 1, _ => simp [example1ATT]
    | e => exact Fin.elim0 i
  · simp [example1ATT]

private theorem example1ATT_step_wrap (s : RankedTree ex1InAlphabet) (n : ℕ)
    {t₁ t₂ : LeafTree ex1OutAlphabet (AttrInst PUnit.{1} PUnit.{1})}
    (h : Relation.ReflTransGen (example1ATT.Step s) t₁ t₂) :
    Relation.ReflTransGen (example1ATT.Step s) (ex1Wrap n t₁) (ex1Wrap n t₂) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simpa [ex1Wrap] using ATT.reflTransGen_node_all (A := example1ATT) (s := s) .d
      (fun _ ↦ ex1Wrap n t₁) (fun _ ↦ ex1Wrap n t₂) (fun _ ↦ ih)

private theorem example1ATT_subtree_run (s : RankedTree ex1InAlphabet) :
    ∀ (v : List ℕ) (sub : RankedTree ex1InAlphabet), s.subtreeAt v = some sub →
      Relation.ReflTransGen (example1ATT.Step s)
        (.leaf (.synth PUnit.unit (1 :: v)))
        (ex1Wrap sub.size (.leaf (.inh PUnit.unit (1 :: v)))) := by
  intro v sub hsub
  induction sub generalizing v with
  | node σ ch ih =>
    have hl : s.labelAt v = some σ := (s.labelAt_eq_some_iff_subtreeAt v σ).mpr ⟨ch, hsub⟩
    cases σ with
    | e =>
      have hsize : (RankedTree.node (Γ := ex1InAlphabet) Ex1InSym.e ch).size = 1 := by
        rw [RankedTree.size_node]
        simp [ex1InAlphabet]
      rw [hsize]
      have hrule : example1ATT.HasRule s (.synth PUnit.unit (1 :: v))
          (.node .d fun _ ↦ .leaf (.inh PUnit.unit (1 :: v))) := by
        simpa [instRhs_node, instRhs_leaf_inh] using
          ATT.HasRule.synth (A := example1ATT) (a := PUnit.unit)
            (ξ := .node .d fun _ ↦ .leaf (.inh PUnit.unit)) hl (by simp [example1ATT])
      have hstep : example1ATT.Step s (.leaf (.synth PUnit.unit (1 :: v)))
          (ex1Wrap 1 (.leaf (.inh PUnit.unit (1 :: v)))) := by
        simpa [LeafTree.replaceAt_nil, ex1Wrap] using
          ATT.Step.mk (u := []) (LeafTree.leafAt_leaf_nil _) hrule
      exact Relation.ReflTransGen.single hstep
    | f =>
      have hchSub : ∀ i : Fin 2, s.subtreeAt (v ++ [i.val + 1]) = some (ch i) :=
        fun i ↦ RankedTree.subtreeAt_append_child hsub i
      have hsize : (RankedTree.node (Γ := ex1InAlphabet) Ex1InSym.f ch).size =
          1 + (ch 1).size + (ch 0).size := by
        rw [RankedTree.size_node]
        simp only [ex1InAlphabet, Fin.sum_univ_two]
        omega
      rw [hsize]
      have h1 : example1ATT.HasRule s (.synth PUnit.unit (1 :: v))
          (.node .d fun _ ↦ .leaf (.synth PUnit.unit ((1 :: v) ++ [2]))) := by
        simpa [instRhs_node, instRhs_leaf_synth] using
          ATT.HasRule.synth (A := example1ATT) (a := PUnit.unit)
            (ξ := .node .d fun _ ↦ .leaf (.synth PUnit.unit 1)) hl (by simp [example1ATT])
      have h2 := ih 1 (v ++ [2]) (hchSub 1)
      have h3 : example1ATT.HasRule s (.inh PUnit.unit ((1 :: v) ++ [2]))
          (.leaf (.synth PUnit.unit ((1 :: v) ++ [1]))) := by
        simpa [instRhs_leaf_synth] using
          ATT.HasRule.inh (A := example1ATT) (b := PUnit.unit) (j := 1)
            (ξ := .leaf (.synth PUnit.unit 0)) hl (by simp [example1ATT])
      have h4 := ih 0 (v ++ [1]) (hchSub 0)
      have h5 : example1ATT.HasRule s (.inh PUnit.unit ((1 :: v) ++ [1]))
          (.leaf (.inh PUnit.unit (1 :: v))) := by
        simpa [instRhs_leaf_inh] using
          ATT.HasRule.inh (A := example1ATT) (b := PUnit.unit) (j := 0)
            (ξ := .leaf (.inh PUnit.unit)) hl (by simp [example1ATT])
      have s1 : Relation.ReflTransGen (example1ATT.Step s)
          (.leaf (.synth PUnit.unit (1 :: v)))
          (ex1Wrap 1 (.leaf (.synth PUnit.unit ((1 :: v) ++ [2])))) :=
        Relation.ReflTransGen.single <| by
          simpa [LeafTree.replaceAt_nil, ex1Wrap] using
            ATT.Step.mk (u := []) (LeafTree.leafAt_leaf_nil _) h1
      have s2 := example1ATT_step_wrap s 1 h2
      have s3 := example1ATT_step_wrap s (1 + (ch 1).size)
        (Relation.ReflTransGen.single <| by
          simpa [LeafTree.replaceAt_nil] using
            ATT.Step.mk (u := []) (LeafTree.leafAt_leaf_nil _) h3)
      have s4 := example1ATT_step_wrap s (1 + (ch 1).size) h4
      have s5 := example1ATT_step_wrap s
        (1 + (ch 1).size + (ch 0).size)
        (Relation.ReflTransGen.single <| by
          simpa [LeafTree.replaceAt_nil] using
            ATT.Step.mk (u := []) (LeafTree.leafAt_leaf_nil _) h5)
      rw [← ex1Wrap_add] at s2
      rw [← ex1Wrap_add] at s4
      exact Relation.ReflTransGen.trans s1 <|
        Relation.ReflTransGen.trans s2 <|
        Relation.ReflTransGen.trans s3 <|
        Relation.ReflTransGen.trans s4 s5

/-- Verification of Example 1 (`\label{att example}`, `main.tex:310-334`):
for every input tree $s \in T_{\{f^2, e^0\}}$,
$(s, t) \in \tau_A \iff t = d^{\mathrm{size}(s)}(e)$. -/
theorem example1ATT_translation (s : RankedTree ex1InAlphabet) (t : RankedTree ex1OutAlphabet) :
    (s, t) ∈ example1ATT.translation ↔ t = ex1Chain s.size := by
  have hmem : (s, ex1Chain s.size) ∈ example1ATT.translation := by
    have hrun := example1ATT_subtree_run s [] s (RankedTree.subtreeAt_nil s)
    have hroot : example1ATT.HasRule s (.inh PUnit.unit [1])
        (instRootRhs (S := PUnit.{1}) (I := PUnit.{1})
          (LeafTree.node (Γ := ex1OutAlphabet) Ex1OutSym.e Fin.elim0)) :=
      ATT.HasRule.root (by simp [example1ATT])
    have hroot' : example1ATT.HasRule s (.inh PUnit.unit [1])
        (LeafTree.node (Γ := ex1OutAlphabet) Ex1OutSym.e Fin.elim0) := by
      have heq : instRootRhs (S := PUnit.{1}) (I := PUnit.{1})
          (LeafTree.node (Γ := ex1OutAlphabet) Ex1OutSym.e Fin.elim0) =
          LeafTree.node (Γ := ex1OutAlphabet) Ex1OutSym.e Fin.elim0 := by
        rw [instRootRhs_node]
        congr 1
        funext i
        exact Fin.elim0 i
      rwa [heq] at hroot
    have hend := example1ATT_step_wrap s s.size
      (Relation.ReflTransGen.single <| by
        simpa [LeafTree.replaceAt_nil] using
          ATT.Step.mk (u := []) (LeafTree.leafAt_leaf_nil _) hroot')
    have hwrap : ex1Wrap s.size (LeafTree.node Ex1OutSym.e Fin.elim0 :
        LeafTree ex1OutAlphabet (AttrInst PUnit.{1} PUnit.{1})) = (ex1Chain s.size).toLeafTree := by
      generalize s.size = n
      induction n with
      | zero =>
        simp only [ex1Wrap, ex1Chain, RankedTree.toLeafTree_node]
        congr 1; funext i; exact Fin.elim0 i
      | succ n ih =>
        simp only [ex1Wrap, ex1Chain, RankedTree.toLeafTree_node, ih]
    rw [hwrap] at hend
    exact Relation.ReflTransGen.trans hrun hend
  constructor
  · intro ht
    have hfunc := isFunctionalRel_iff.mp
      (ATT.isFunctional_iff.mp (example1ATT.isFunctionalRel_of_isDeterministic
        example1ATT_isDeterministic))
    exact hfunc s t _ ht hmem
  · rintro rfl
    exact hmem

/-- Concrete instance from Example 1 (`main.tex:332`): $f(e, e)$ translates to $d^3(e)$. -/
theorem example1ATT_f_e_e :
    (RankedTree.node (Γ := ex1InAlphabet) Ex1InSym.f
      (fun _ ↦ RankedTree.node (Γ := ex1InAlphabet) Ex1InSym.e Fin.elim0), ex1Chain 3) ∈
      example1ATT.translation := by
  rw [example1ATT_translation]
  have hsize : (RankedTree.node (Γ := ex1InAlphabet) Ex1InSym.f
      (fun _ ↦ RankedTree.node (Γ := ex1InAlphabet) Ex1InSym.e Fin.elim0)).size = 3 := by
    rw [RankedTree.size_node]
    have he : (RankedTree.node (Γ := ex1InAlphabet) Ex1InSym.e Fin.elim0).size = 1 := by
      rw [RankedTree.size_node]; simp [ex1InAlphabet]
    simp [ex1InAlphabet, he]
  rw [hsize]

end Papers.arxiv_2406_06141
