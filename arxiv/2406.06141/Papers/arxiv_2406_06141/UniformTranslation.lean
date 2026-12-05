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

public import Papers.arxiv_2406_06141.RootAndDomain
public import Papers.arxiv_2406_06141.TopDownUniformizer
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum

/-!
# Uniform Translations and Uniformizers for Attributed Tree Transducers

This module formalizes Sections 4 and 5 of Sebastian Maneth and Martin Vu, *Attributed Tree
Transducers for Partial Functions* (`arXiv:2406.06141`), unconditionally under standard Lean
axioms.

## Main definitions

* `ATT.Translation`: explicit finite derivation sequence $a_0(1) = t_1 \Rightarrow \dots
  \Rightarrow t_n \in T_\Delta$ of an $att$ on input $s$ (`main.tex:526-532`).
* `ATT.Translation.HasProductiveCycle`, `ATT.Translation.HasNonProductiveCycle`,
  `ATT.Translation.IsCycleFree`, `ATT.Translation.IsUniform` (`main.tex:533-573`).
* `ATT.uniformTranslation`: the relation $\breve{\tau}_A$ of input–output pairs admitted by a
  uniform translation (`main.tex:646-647`).
* `UnambigRuleSet`, `tildeAlphabet`, `ruleAnnotRelabeling` ($T$), `simulatingDATT` ($D'$), and
  `ATT.uniformizerDetRoot` ($D = (U, D')$) (`main.tex:674-723, 828-880`).

## Main results

* `ATT.Translation.isCycleFree_of_isUniform`: every uniform terminating translation is cycle-free.
* `ATT.exists_cycleFree_uniform_translation` (Observation 2 / `\label{observation 2}`,
  `main.tex:576-578`) and `ATT.exists_cycleFree_translation` (Observation 1 /
  `\label{observation 1}`, `main.tex:546-548`).
* `ATT.uniformTranslation_subset`, `ATT.dom_uniformTranslation` (Lemma 1 /
  `\label{uniform translation}`, `main.tex:650-652`).
* `ATT.uniformTranslation_eq_simulatingComp` (Lemma 2 / `\label{composition correct}`,
  `main.tex:773-775`).
* `ATT.isDeterministic_uniformizerDetRoot`, `ATT.isUniformizer_uniformizerDetRoot` (Lemma 3 /
  `\label{uniformizer att}`, `main.tex:939-941`).
* `ATT.exists_dattu_uniformizer` (Theorem 1 / `\label{functional}`, `main.tex:965-967`).
-/

public section

namespace Papers.arxiv_2406_06141

universe u

/-! ### Auxiliary `LeafTree` Path & Replacement Lemmas -/

private theorem leafAt_replaceAt_cases {Δ : RankedAlphabet.{u}} {Λ : Type u}
    (t rhs : LeafTree Δ Λ) (p q : List ℕ) {γ β : Λ}
    (hp : t.leafAt p = some γ) (hq : (t.replaceAt p rhs).leafAt q = some β) :
    (∃ w, q = p ++ w ∧ rhs.leafAt w = some β) ∨ (¬ p <+: q ∧ t.leafAt q = some β) := by
  induction t generalizing p q with
  | leaf x =>
    cases p with
    | nil => exact Or.inl ⟨q, rfl, by simpa using hq⟩
    | cons _ _ => simp at hp
  | node σ ch ih =>
    cases p with
    | nil => simp at hp
    | cons i p' =>
      rw [LeafTree.leafAt_node_cons] at hp
      split_ifs at hp with hi
      rw [LeafTree.replaceAt_node_cons] at hq
      cases q with
      | nil => simp at hq
      | cons k q' =>
        rw [LeafTree.leafAt_node_cons] at hq
        split_ifs at hq with hk hki
        · have hik : k = i := by dsimp at hki; omega
          subst hik
          rcases ih ⟨k - 1, by omega⟩ p' q' hp hq with ⟨w, rfl, hw⟩ | ⟨hnp, ht⟩
          · exact Or.inl ⟨w, rfl, hw⟩
          · refine Or.inr ⟨fun hpre ↦ hnp (List.cons_prefix_cons.mp hpre).2, ?_⟩
            rw [LeafTree.leafAt_node_cons, dite_eq_left_of_eq_true (eq_true hk)]
            exact ht
        · have hik : k ≠ i := by dsimp at hki; omega
          refine Or.inr ⟨fun hpre ↦ hik (List.cons_prefix_cons.mp hpre).1.symm, ?_⟩
          rw [LeafTree.leafAt_node_cons, dite_eq_left_of_eq_true (eq_true hk)]
          exact hq

private theorem subtreeAt_replaceAt_isSome {Δ : RankedAlphabet.{u}} {Λ : Type u}
    (t rhs : LeafTree Δ Λ) (p u : List ℕ) {γ : Λ}
    (hp : t.leafAt p = some γ) (hu : (t.subtreeAt u).isSome) :
    ((t.replaceAt p rhs).subtreeAt u).isSome := by
  induction t generalizing p u with
  | leaf x =>
    cases p with
    | nil =>
      cases u with
      | nil => simp
      | cons _ _ => simp at hu
    | cons _ _ => simp at hp
  | node σ ch ih =>
    cases p with
    | nil => simp at hp
    | cons i p' =>
      rw [LeafTree.leafAt_node_cons] at hp
      split_ifs at hp with hi
      rw [LeafTree.replaceAt_node_cons]
      cases u with
      | nil => simp
      | cons k u' =>
        rw [LeafTree.subtreeAt_node_cons] at hu
        split_ifs at hu with hk
        · rw [LeafTree.subtreeAt_node_cons, dite_eq_left_of_eq_true (eq_true hk)]
          by_cases hik : k = i
          · subst hik
            have hval : (⟨k - 1, by omega⟩ : Fin (Δ.rank σ)).val + 1 = k := by dsimp; omega
            simp only [hval, ↓reduceIte]
            exact ih ⟨k - 1, by omega⟩ p' u' hp hu
          · have hne : (⟨k - 1, by omega⟩ : Fin (Δ.rank σ)).val + 1 ≠ i := by dsimp; omega
            simp only [hne, ↓reduceIte]
            exact hu
        · simp at hu

private theorem prefix_eq_of_leafAt_of_subtreeAt_isSome {Δ : RankedAlphabet.{u}} {Λ : Type u}
    (t : LeafTree Δ Λ) (p u : List ℕ) {γ : Λ}
    (hp : t.leafAt p = some γ) (hu : (t.subtreeAt u).isSome) (hpre : p <+: u) :
    p = u := by
  induction t generalizing p u with
  | leaf x =>
    cases p with
    | nil =>
      cases u with
      | nil => rfl
      | cons _ _ => simp at hu
    | cons _ _ => simp at hp
  | node σ ch ih =>
    cases p with
    | nil => simp at hp
    | cons i p' =>
      rw [LeafTree.leafAt_node_cons] at hp
      split_ifs at hp with hi
      cases u with
      | nil => rcases hpre with ⟨w, hw⟩; cases hw
      | cons k u' =>
        rcases List.cons_prefix_cons.mp hpre with ⟨rfl, hpre'⟩
        rw [LeafTree.subtreeAt_node_cons, dite_eq_left_of_eq_true (eq_true hi)] at hu
        exact congrArg (List.cons i) (ih ⟨i - 1, by omega⟩ p' u' hp hu hpre')

/-! ### Translations, Cycles, and Uniformity (`main.tex:526-578`) -/

/-- A finite terminating translation $\tau = (a_0(1) = t_0 \Rightarrow \dots \Rightarrow t_n = g)$
of an $att$ `A` on input `s` (`main.tex:526-532`). -/
structure ATT.Translation {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    (A : ATT Γ Δ S I) (s : RankedTree Γ) : Type u where
  /-- Number of rewriting steps. -/
  len : ℕ
  /-- Sequence of sentential trees $t_0, \dots, t_{\mathrm{len}}$. -/
  tree : Fin (len + 1) → LeafTree Δ (AttrInst S I)
  /-- Final ground output tree. -/
  output : RankedTree Δ
  /-- The translation begins at $a_0(1)$. -/
  start_eq : tree 0 = .leaf (.synth A.init [1])
  /-- The translation terminates at `output`. -/
  end_eq : tree ⟨len, Nat.lt_succ_self len⟩ = output.toLeafTree
  /-- Consecutive trees are related by a single derivation step. -/
  step : ∀ i : Fin len, A.Step s (tree i.castSucc) (tree i.succ)

/-- A translation contains a *productive cycle* if some attribute instance $\alpha(\nu)$ reappears
at a proper descendant $u' = u \cdot w$ ($w \neq \varepsilon$) of a previous occurrence at $u$
(`main.tex:534-538`). -/
def ATT.Translation.HasProductiveCycle {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ} (τ : A.Translation s) : Prop :=
  ∃ (i j : Fin (τ.len + 1)) (u w : List ℕ) (α : AttrInst S I),
    i < j ∧ w ≠ [] ∧
    (τ.tree i).leafAt u = some α ∧
    (τ.tree j).leafAt (u ++ w) = some α

/-- A translation contains a *non-productive cycle* if some attribute instance $\alpha(\nu)$
reappears at the same position $u$ after being changed at an intermediate step
(`main.tex:539-543`). -/
def ATT.Translation.HasNonProductiveCycle {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ} (τ : A.Translation s) : Prop :=
  ∃ (i ι j : Fin (τ.len + 1)) (u : List ℕ) (α : AttrInst S I),
    i < ι ∧ ι < j ∧
    (τ.tree i).leafAt u = some α ∧
    (τ.tree j).leafAt u = some α ∧
    (τ.tree ι).leafAt u ≠ some α

/-- A translation is *cycle-free* if it contains neither a productive nor a non-productive cycle
(`main.tex:544`). -/
def ATT.Translation.IsCycleFree {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ} (τ : A.Translation s) : Prop :=
  ¬τ.HasProductiveCycle ∧ ¬τ.HasNonProductiveCycle

/-- A translation is *uniform* if whenever the same attribute instance $\alpha(\nu)$ is rewritten
at two steps, the same rule right-hand side is applied (`main.tex:556-573`). -/
def ATT.Translation.IsUniform {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ} (τ : A.Translation s) : Prop :=
  ∀ (i j : Fin τ.len) (u₁ u₂ : List ℕ) (α : AttrInst S I)
    (rhs₁ rhs₂ : LeafTree Δ (AttrInst S I)),
    (τ.tree i.castSucc).leafAt u₁ = some α →
    A.HasRule s α rhs₁ →
    τ.tree i.succ = (τ.tree i.castSucc).replaceAt u₁ rhs₁ →
    (τ.tree j.castSucc).leafAt u₂ = some α →
    A.HasRule s α rhs₂ →
    τ.tree j.succ = (τ.tree j.castSucc).replaceAt u₂ rhs₂ →
    rhs₁ = rhs₂

/-- Every translation witnesses membership of `(s, τ.output)` in `A.translation`. -/
theorem ATT.Translation.mem_translation {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ} (τ : A.Translation s) :
    (s, τ.output) ∈ A.translation := by
  have hreach : ∀ k : ℕ, (hk : k ≤ τ.len) →
      Relation.ReflTransGen (A.Step s) (τ.tree 0) (τ.tree ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      exact (ih (Nat.le_of_succ_le hk)).tail (τ.step ⟨k, hk⟩)
  have h := hreach τ.len le_rfl
  rw [τ.start_eq, τ.end_eq] at h
  exact ATT.mem_translation.mpr h

/-- Conversely, every pair `(s, g) ∈ A.translation` is realized by some `ATT.Translation`. -/
theorem ATT.exists_translation_of_mem {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ} {g : RankedTree Δ}
    (h : (s, g) ∈ A.translation) : ∃ τ : A.Translation s, τ.output = g := by
  have hseq : ∀ t : LeafTree Δ (AttrInst S I),
      Relation.ReflTransGen (A.Step s) t g.toLeafTree →
      ∃ (len : ℕ) (tree : Fin (len + 1) → LeafTree Δ (AttrInst S I)),
        tree 0 = t ∧ tree ⟨len, Nat.lt_succ_self len⟩ = g.toLeafTree ∧
        ∀ i : Fin len, A.Step s (tree i.castSucc) (tree i.succ) := by
    intro t ht
    induction ht using Relation.ReflTransGen.head_induction_on with
    | refl =>
      exact ⟨0, fun _ ↦ g.toLeafTree, rfl, rfl, fun i ↦ Fin.elim0 i⟩
    | head hstep _ ih =>
      rcases ih with ⟨len, tree, h0, hlast, hst⟩
      refine ⟨len + 1, Fin.cons (α := fun _ ↦ LeafTree Δ (AttrInst S I)) _ tree,
        rfl, ?_, fun i ↦ ?_⟩
      · change Fin.cons (α := fun _ ↦ LeafTree Δ (AttrInst S I)) _ tree
          (Fin.succ ⟨len, Nat.lt_succ_self len⟩) = _
        rw [Fin.cons_succ]
        exact hlast
      · refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa [h0] using hstep
        · simpa using hst j
  rcases hseq (.leaf (.synth A.init [1])) (ATT.mem_translation.mp h) with
    ⟨len, tree, h0, hlast, hst⟩
  exact ⟨⟨len, tree, g, h0, hlast, hst⟩, rfl⟩

/-- The uniform translation $\breve{\tau}_A$ of an $att$ `A`: all pairs $(s, t)$ realized by a
uniform translation of `A` on input `s` (`main.tex:646-647`). -/
def ATT.uniformTranslation {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    (A : ATT Γ Δ S I) : Set (RankedTree Γ × RankedTree Δ) :=
  { x | ∃ τ : A.Translation x.1, τ.IsUniform ∧ τ.output = x.2 }

theorem ATT.mem_uniformTranslation {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ} {g : RankedTree Δ} :
    (s, g) ∈ A.uniformTranslation ↔ ∃ τ : A.Translation s, τ.IsUniform ∧ τ.output = g := by rfl

/-! ### Policy-Guided Derivations & Cycle-Freeness of Uniform Translations -/

private inductive PolicyDerivesN {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    (A : ATT Γ Δ S I) (s : RankedTree Γ)
    (pol : AttrInst S I → Option (LeafTree Δ (AttrInst S I))) :
    ℕ → LeafTree Δ (AttrInst S I) → RankedTree Δ → Prop where
  | node {σ : Δ.Sym} {ch : Fin (Δ.rank σ) → LeafTree Δ (AttrInst S I)}
      {ns : Fin (Δ.rank σ) → ℕ} {gs : Fin (Δ.rank σ) → RankedTree Δ}
      (hch : ∀ i, PolicyDerivesN A s pol (ns i) (ch i) (gs i)) :
      PolicyDerivesN A s pol (∑ i, ns i) (.node σ ch) (.node σ gs)
  | leaf {n : ℕ} {α : AttrInst S I} {rhs : LeafTree Δ (AttrInst S I)} {g : RankedTree Δ}
      (hpol : pol α = some rhs) (hrule : A.HasRule s α rhs)
      (hrest : PolicyDerivesN A s pol n rhs g) :
      PolicyDerivesN A s pol (n + 1) (.leaf α) g

private theorem policyDerivesN_toLeafTree {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    (A : ATT Γ Δ S I) (s : RankedTree Γ)
    (pol : AttrInst S I → Option (LeafTree Δ (AttrInst S I))) (g : RankedTree Δ) :
    PolicyDerivesN A s pol 0 g.toLeafTree g := by
  induction g with
  | node σ ch ih =>
    have hzero : (0 : ℕ) = ∑ _ : Fin (Δ.rank σ), 0 := by simp
    rw [RankedTree.toLeafTree_node, hzero]
    exact PolicyDerivesN.node ih

private theorem policyDerivesN_node_iff {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ}
    {pol : AttrInst S I → Option (LeafTree Δ (AttrInst S I))}
    (n : ℕ) (σ : Δ.Sym) (ch : Fin (Δ.rank σ) → LeafTree Δ (AttrInst S I)) (g : RankedTree Δ) :
    PolicyDerivesN A s pol n (.node σ ch) g ↔
      ∃ (ns : Fin (Δ.rank σ) → ℕ) (gs : Fin (Δ.rank σ) → RankedTree Δ),
        n = ∑ i, ns i ∧ g = .node σ gs ∧ ∀ i, PolicyDerivesN A s pol (ns i) (ch i) (gs i) := by
  constructor
  · intro h
    cases h with
    | node hch => exact ⟨_, _, rfl, rfl, hch⟩
  · rintro ⟨ns, gs, rfl, rfl, hch⟩
    exact PolicyDerivesN.node hch

private theorem policyDerivesN_leaf_iff {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ}
    {pol : AttrInst S I → Option (LeafTree Δ (AttrInst S I))}
    (n : ℕ) (α : AttrInst S I) (g : RankedTree Δ) :
    PolicyDerivesN A s pol n (.leaf α) g ↔
      ∃ (m : ℕ) (rhs : LeafTree Δ (AttrInst S I)),
        n = m + 1 ∧ pol α = some rhs ∧ A.HasRule s α rhs ∧ PolicyDerivesN A s pol m rhs g := by
  constructor
  · intro h
    cases h with
    | leaf hpol hrule hrest => exact ⟨_, _, rfl, hpol, hrule, hrest⟩
  · rintro ⟨m, rhs, rfl, hpol, hrule, hrest⟩
    exact PolicyDerivesN.leaf hpol hrule hrest

private theorem policyDerivesN_unique {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ}
    {pol : AttrInst S I → Option (LeafTree Δ (AttrInst S I))}
    {n₁ n₂ : ℕ} {t : LeafTree Δ (AttrInst S I)} {g₁ g₂ : RankedTree Δ}
    (h₁ : PolicyDerivesN A s pol n₁ t g₁) (h₂ : PolicyDerivesN A s pol n₂ t g₂) :
    n₁ = n₂ ∧ g₁ = g₂ := by
  induction h₁ generalizing n₂ g₂ with
  | @node σ ch ns₁ gs₁ _ ih =>
    rcases (policyDerivesN_node_iff n₂ σ ch g₂).mp h₂ with ⟨ns₂, gs₂, rfl, rfl, hch₂⟩
    have hall : ∀ i, ns₁ i = ns₂ i ∧ gs₁ i = gs₂ i := fun i ↦ ih i (hch₂ i)
    exact ⟨Finset.sum_congr rfl fun i _ ↦ (hall i).1,
      congrArg (RankedTree.node σ) (funext fun i ↦ (hall i).2)⟩
  | @leaf m₁ α rhs₁ g₁ hpol₁ _ _ ih =>
    rcases (policyDerivesN_leaf_iff n₂ α g₂).mp h₂ with ⟨m₂, rhs₂, rfl, hpol₂, _, hrest₂⟩
    rw [hpol₁] at hpol₂
    have hrhs : rhs₁ = rhs₂ := Option.some.inj hpol₂
    subst hrhs
    rcases ih hrest₂ with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

private theorem policyDerivesN_of_leaf_mem {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ}
    {pol : AttrInst S I → Option (LeafTree Δ (AttrInst S I))}
    {n : ℕ} {t : LeafTree Δ (AttrInst S I)} {g : RankedTree Δ} {α : AttrInst S I}
    (hd : PolicyDerivesN A s pol n t g) (hα : α ∈ t.leafSet) :
    ∃ (m : ℕ) (g' : RankedTree Δ), m ≤ n ∧ PolicyDerivesN A s pol m (.leaf α) g' := by
  induction hd with
  | @node σ ch ns gs _ ih =>
    simp only [LeafTree.leafSet_node, Set.mem_iUnion] at hα
    rcases hα with ⟨i, hi⟩
    rcases ih i hi with ⟨m, g', hm, hdm⟩
    have hle : ns i ≤ ∑ j, ns j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    exact ⟨m, g', le_trans hm hle, hdm⟩
  | @leaf m' α' rhs g' hpol hrule hrest _ =>
    simp only [LeafTree.leafSet_leaf, Set.mem_singleton_iff] at hα
    subst hα
    exact ⟨m' + 1, g', le_rfl, PolicyDerivesN.leaf hpol hrule hrest⟩

private theorem policyDerivesN_of_step {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ}
    {pol : AttrInst S I → Option (LeafTree Δ (AttrInst S I))}
    {t rhs : LeafTree Δ (AttrInst S I)} {u : List ℕ} {α : AttrInst S I}
    {n : ℕ} {g : RankedTree Δ}
    (hleaf : t.leafAt u = some α) (hpol : pol α = some rhs) (hrule : A.HasRule s α rhs)
    (hd : PolicyDerivesN A s pol n (t.replaceAt u rhs) g) :
    PolicyDerivesN A s pol (n + 1) t g := by
  induction t generalizing u n g with
  | leaf β =>
    cases u with
    | nil =>
      simp only [LeafTree.leafAt_leaf_nil, Option.some.injEq] at hleaf
      subst hleaf
      rw [LeafTree.replaceAt_nil] at hd
      exact PolicyDerivesN.leaf hpol hrule hd
    | cons _ _ => simp at hleaf
  | node σ ch ih =>
    cases u with
    | nil => simp at hleaf
    | cons k u' =>
      rw [LeafTree.leafAt_node_cons] at hleaf
      split_ifs at hleaf with hk
      rw [LeafTree.replaceAt_node_cons] at hd
      rcases (policyDerivesN_node_iff n σ _ g).mp hd with ⟨ns, gs, rfl, rfl, hch⟩
      let j : Fin (Δ.rank σ) := ⟨k - 1, by omega⟩
      have hchj : PolicyDerivesN A s pol (ns j) ((ch j).replaceAt u' rhs) (gs j) := by
        have hj := hch j
        have hval : j.val + 1 = k := by dsimp [j]; omega
        simpa [hval] using hj
      have hnewj : PolicyDerivesN A s pol (ns j + 1) (ch j) (gs j) := ih j hleaf hchj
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
      refine PolicyDerivesN.node fun i ↦ ?_
      by_cases hij : i = j
      · subst hij; simpa [ns'] using hnewj
      · have hne : i.val + 1 ≠ k := by intro heq; apply hij; ext; dsimp [j]; omega
        have hi := hch i
        simp only [hne, ↓reduceIte] at hi
        simpa [ns', hij] using hi

/-- Every uniform terminating translation is automatically cycle-free (contains neither productive
nor non-productive cycles). -/
theorem ATT.Translation.isCycleFree_of_isUniform {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ} {τ : A.Translation s}
    (huni : τ.IsUniform) : τ.IsCycleFree := by
  classical
  let pol : AttrInst S I → Option (LeafTree Δ (AttrInst S I)) := fun α ↦
    if h : ∃ (i : Fin τ.len) (u : List ℕ) (rhs : LeafTree Δ (AttrInst S I)),
        (τ.tree i.castSucc).leafAt u = some α ∧ A.HasRule s α rhs ∧
        τ.tree i.succ = (τ.tree i.castSucc).replaceAt u rhs then
      some h.choose_spec.choose_spec.choose
    else
      none
  have hpol_step : ∀ (i : Fin τ.len) (u : List ℕ) (α : AttrInst S I)
      (rhs : LeafTree Δ (AttrInst S I)),
      (τ.tree i.castSucc).leafAt u = some α → A.HasRule s α rhs →
      τ.tree i.succ = (τ.tree i.castSucc).replaceAt u rhs → pol α = some rhs := by
    intro i u α rhs hl hrule hrep
    have hex : ∃ (i' : Fin τ.len) (u' : List ℕ) (rhs' : LeafTree Δ (AttrInst S I)),
        (τ.tree i'.castSucc).leafAt u' = some α ∧ A.HasRule s α rhs' ∧
        τ.tree i'.succ = (τ.tree i'.castSucc).replaceAt u' rhs' := ⟨i, u, rhs, hl, hrule, hrep⟩
    dsimp only [pol]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    congr 1
    rcases hex.choose_spec.choose_spec.choose_spec with ⟨hl', hrule', hrep'⟩
    exact huni hex.choose i hex.choose_spec.choose u α
      hex.choose_spec.choose_spec.choose rhs hl' hrule' hrep' hl hrule hrep
  have hpol_der : ∀ d : ℕ, ∀ (k : Fin (τ.len + 1)), τ.len - k.val = d →
      PolicyDerivesN A s pol d (τ.tree k) τ.output := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have hklt := k.isLt
      have hkeq : k = ⟨τ.len, Nat.lt_succ_self τ.len⟩ := Fin.ext (by change k.val = τ.len; omega)
      subst hkeq
      rw [τ.end_eq]
      exact policyDerivesN_toLeafTree A s pol τ.output
    | succ d ih =>
      intro k hk
      have hklt : k.val < τ.len := by omega
      let i : Fin τ.len := ⟨k.val, hklt⟩
      have hi0 : i.castSucc = k := Fin.ext rfl
      have hi1 : τ.len - i.succ.val = d := by dsimp [i]; omega
      have hnext := ih i.succ hi1
      rcases ATT.step_iff.mp (τ.step i) with ⟨u, α, rhs, hleaf, hrule, hrep⟩
      have hpolα : pol α = some rhs := hpol_step i u α rhs hleaf hrule hrep
      rw [hi0] at hleaf hrep
      rw [hrep] at hnext
      exact policyDerivesN_of_step hleaf hpolα hrule hnext
  -- Define the unique step count `rank α` for every attribute appearing in `τ`.
  let rank : AttrInst S I → ℕ := fun α ↦
    if h : ∃ n g, PolicyDerivesN A s pol n (.leaf α) g then h.choose else 0
  have hrank_spec : ∀ {n : ℕ} {α : AttrInst S I} {g : RankedTree Δ},
      PolicyDerivesN A s pol n (.leaf α) g → rank α = n := by
    intro n α g hd
    have hex : ∃ n' g', PolicyDerivesN A s pol n' (.leaf α) g' := ⟨n, g, hd⟩
    dsimp only [rank]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact (policyDerivesN_unique hex.choose_spec.choose_spec hd).1
  have hrank_lt : ∀ (i : Fin τ.len) (u : List ℕ) (α : AttrInst S I)
      (rhs : LeafTree Δ (AttrInst S I)),
      (τ.tree i.castSucc).leafAt u = some α → A.HasRule s α rhs →
      τ.tree i.succ = (τ.tree i.castSucc).replaceAt u rhs →
      ∀ β ∈ rhs.leafSet, rank β < rank α := by
    intro i u α rhs hl hrule hrep β hβ
    have htree := hpol_der (τ.len - i.castSucc.val) i.castSucc rfl
    have hmemα : α ∈ (τ.tree i.castSucc).leafSet :=
      (LeafTree.mem_leafSet_iff_exists_leafAt _ _).mpr ⟨u, hl⟩
    rcases policyDerivesN_of_leaf_mem htree hmemα with ⟨nα, gα, _, hdα⟩
    rcases (policyDerivesN_leaf_iff nα α gα).mp hdα with ⟨m, rhs', rfl, hpol', _, hrest⟩
    have hpolα := hpol_step i u α rhs hl hrule hrep
    rw [hpolα] at hpol'
    have hrhsEq : rhs = rhs' := Option.some.inj hpol'
    subst hrhsEq
    rcases policyDerivesN_of_leaf_mem hrest hβ with ⟨nβ, gβ, hle, hdβ⟩
    rw [hrank_spec hdα, hrank_spec hdβ]
    omega
  -- Core invariant tracking an occurrence of `α` at position `u` from step `i` onwards.
  have hInv : ∀ (i : Fin (τ.len + 1)) (u : List ℕ) (α : AttrInst S I),
      (τ.tree i).leafAt u = some α →
      ∀ (k : Fin (τ.len + 1)), i ≤ k →
        ((τ.tree k).subtreeAt u).isSome ∧
        ((∀ ι : Fin (τ.len + 1), i ≤ ι → ι ≤ k → (τ.tree ι).leafAt u = some α) ∨
         (∀ (w : List ℕ) (β : AttrInst S I),
           (τ.tree k).leafAt (u ++ w) = some β → rank β < rank α)) := by
    intro i u α hiu k hik
    obtain ⟨d, hd⟩ : ∃ d : ℕ, k.val = i.val + d := ⟨k.val - i.val, by omega⟩
    induction d generalizing k with
    | zero =>
      have hki : k = i := Fin.ext (by omega)
      rw [hki]
      refine ⟨?_, Or.inl fun ι h1 h2 ↦ ?_⟩
      · rw [(LeafTree.leafAt_eq_some_iff_subtreeAt _ _ _).mp hiu]; rfl
      · have hι : ι = i := le_antisymm h2 h1
        rw [hι]; exact hiu
    | succ d ih =>
      have hklt := k.isLt
      let prev : Fin (τ.len + 1) := ⟨i.val + d, by omega⟩
      let st : Fin τ.len := ⟨i.val + d, by omega⟩
      have hprev_eq : st.castSucc = prev := Fin.ext rfl
      have hk_eq : st.succ = k := Fin.ext (by dsimp [st]; omega)
      rcases ih prev (by change i.val ≤ i.val + d; omega) rfl with ⟨hsubPrev, hdisj⟩
      rcases ATT.step_iff.mp (τ.step st) with ⟨p, γ, rhs, hleafP0, hruleP, hrepK0⟩
      have hleafP : (τ.tree prev).leafAt p = some γ := by rwa [hprev_eq] at hleafP0
      have hrepK : τ.tree k = (τ.tree prev).replaceAt p rhs := by
        rw [← hk_eq, ← hprev_eq]; exact hrepK0
      have hsubK : ((τ.tree k).subtreeAt u).isSome := by
        rw [hrepK]
        exact subtreeAt_replaceAt_isSome _ _ p u hleafP hsubPrev
      refine ⟨hsubK, ?_⟩
      rcases hdisj with hstay | hlt
      · have huPrev : (τ.tree prev).leafAt u = some α :=
          hstay prev (by change i.val ≤ i.val + d; omega) le_rfl
        by_cases hpu : p = u
        · subst hpu
          rw [huPrev] at hleafP
          have hγα : γ = α := (Option.some.inj hleafP).symm
          rw [hγα] at hleafP0 hruleP
          right
          intro w β hβ
          rw [hrepK, LeafTree.leafAt_replaceAt_prefix _ p w rhs
            (LeafTree.mem_nodeSet_of_leafAt_eq_some huPrev)] at hβ
          have hmemβ : β ∈ rhs.leafSet :=
            (LeafTree.mem_leafSet_iff_exists_leafAt _ _).mpr ⟨w, hβ⟩
          exact hrank_lt st p α rhs hleafP0 hruleP hrepK0 β hmemβ
        · left
          intro ι hι1 hι2
          by_cases hιk : ι = k
          · subst hιk
            rw [hrepK]
            have hnp1 : ¬ p <+: u := by
              intro hpre
              exact hpu (prefix_eq_of_leafAt_of_subtreeAt_isSome _ p u hleafP hsubPrev hpre)
            have hnp2 : ¬ u <+: p := by
              intro hpre
              have hsubP : ((τ.tree prev).subtreeAt p).isSome := by
                rw [(LeafTree.leafAt_eq_some_iff_subtreeAt _ _ _).mp hleafP]; rfl
              exact hpu (prefix_eq_of_leafAt_of_subtreeAt_isSome _ u p huPrev hsubP hpre).symm
            rw [LeafTree.leafAt_replaceAt_of_not_prefix _ p u rhs hnp1 hnp2]
            exact huPrev
          · exact hstay ι hι1 (Fin.le_def.mpr (by
              have hlt' : ι.val < k.val := lt_of_le_of_ne (Fin.le_def.mp hι2)
                (fun h ↦ hιk (Fin.ext h))
              dsimp [prev]; omega))
      · right
        intro w β hβ
        rw [hrepK] at hβ
        rcases leafAt_replaceAt_cases _ rhs p (u ++ w) hleafP hβ with ⟨w', heq, hrhs⟩ | ⟨_, ht⟩
        · have hup : ∃ v, p = u ++ v := by
            rcases List.append_eq_append_iff.mp heq with ⟨v, hv, _⟩ | ⟨v, hv, _⟩
            · exact ⟨v, hv⟩
            · have hpu : p = u :=
                prefix_eq_of_leafAt_of_subtreeAt_isSome _ p u hleafP hsubPrev ⟨v, hv.symm⟩
              exact ⟨[], by simp [hpu]⟩
          rcases hup with ⟨v, rfl⟩
          have hγlt : rank γ < rank α := hlt v γ hleafP
          have hβlt : rank β < rank γ :=
            hrank_lt st (u ++ v) γ rhs hleafP0 hruleP hrepK0 β
              ((LeafTree.mem_leafSet_iff_exists_leafAt _ _).mpr ⟨w', hrhs⟩)
          exact lt_trans hβlt hγlt
        · exact hlt w β ht
  constructor
  · rintro ⟨i, j, u, w, α, hij, hw, hiu, hjuw⟩
    rcases (hInv i u α hiu j (le_of_lt hij)).2 with hstay | hlt
    · have hju : (τ.tree j).leafAt u = some α := hstay j (le_of_lt hij) le_rfl
      have hnone := LeafTree.leafAt_eq_none_of_strict_prefix_leaf hju hw
      rw [hnone] at hjuw; cases hjuw
    · exact Nat.lt_irrefl _ (hlt w α hjuw)
  · rintro ⟨i, ι, j, u, α, hiι, hιj, hiu, hju, hιne⟩
    rcases (hInv i u α hiu j (le_of_lt (lt_trans hiι hιj))).2 with hstay | hlt
    · exact hιne (hstay ι (le_of_lt hiι) (le_of_lt hιj))
    · have hju' : (τ.tree j).leafAt (u ++ []) = some α := by simpa using hju
      exact Nat.lt_irrefl _ (hlt [] α hju')

/-! ### Observations 1 & 2 and Lemma 1 (`main.tex:546-652`) -/

private structure PolicySeq {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    (A : ATT Γ Δ S I) (s : RankedTree Γ)
    (pol : AttrInst S I → LeafTree Δ (AttrInst S I))
    (start : LeafTree Δ (AttrInst S I)) (output : RankedTree Δ) : Type u where
  len : ℕ
  tree : Fin (len + 1) → LeafTree Δ (AttrInst S I)
  start_eq : tree 0 = start
  end_eq : tree ⟨len, Nat.lt_succ_self len⟩ = output.toLeafTree
  step : ∀ i : Fin len, ∃ (u : List ℕ) (α : AttrInst S I),
    (tree i.castSucc).leafAt u = some α ∧
    A.HasRule s α (pol α) ∧
    tree i.succ = (tree i.castSucc).replaceAt u (pol α)

private def PolicySeq.trans {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ}
    {pol : AttrInst S I → LeafTree Δ (AttrInst S I)}
    {t₁ t₂ : LeafTree Δ (AttrInst S I)} {g : RankedTree Δ}
    (hstep : ∃ (u : List ℕ) (α : AttrInst S I),
      t₁.leafAt u = some α ∧ A.HasRule s α (pol α) ∧ t₂ = t₁.replaceAt u (pol α))
    (rest : PolicySeq A s pol t₂ g) : PolicySeq A s pol t₁ g where
  len := rest.len + 1
  tree := Fin.cons (α := fun _ ↦ LeafTree Δ (AttrInst S I)) t₁ rest.tree
  start_eq := rfl
  end_eq := by
    change Fin.cons (α := fun _ ↦ LeafTree Δ (AttrInst S I)) t₁ rest.tree
      (Fin.succ ⟨rest.len, Nat.lt_succ_self rest.len⟩) = _
    rw [Fin.cons_succ]
    exact rest.end_eq
  step i := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa [rest.start_eq] using hstep
    · simpa using rest.step j

private def PolicySeq.append {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ}
    {pol : AttrInst S I → LeafTree Δ (AttrInst S I)}
    {t₁ t₂ : LeafTree Δ (AttrInst S I)} {g : RankedTree Δ}
    (len₁ : ℕ) (seq₁ : Fin (len₁ + 1) → LeafTree Δ (AttrInst S I))
    (h0 : seq₁ 0 = t₁) (hlast : seq₁ ⟨len₁, Nat.lt_succ_self len₁⟩ = t₂)
    (hst₁ : ∀ i : Fin len₁, ∃ (u : List ℕ) (α : AttrInst S I),
      (seq₁ i.castSucc).leafAt u = some α ∧ A.HasRule s α (pol α) ∧
      seq₁ i.succ = (seq₁ i.castSucc).replaceAt u (pol α))
    (rest : PolicySeq A s pol t₂ g) : PolicySeq A s pol t₁ g := by
  induction len₁ generalizing t₁ with
  | zero =>
    have heq : t₁ = t₂ := by rw [← h0, ← hlast]; rfl
    subst heq; exact rest
  | succ m ih =>
    have hfirst := hst₁ 0
    rw [show (0 : Fin (m + 1)).castSucc = 0 from rfl, h0] at hfirst
    have htail := ih (fun k ↦ seq₁ k.succ) rfl (by simpa using hlast) (fun j ↦ by
      have hj := hst₁ j.succ
      simpa using hj)
    exact PolicySeq.trans hfirst htail

private def PolicySeq.liftChild {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ}
    {pol : AttrInst S I → LeafTree Δ (AttrInst S I)}
    (σ : Δ.Sym) (ch : Fin (Δ.rank σ) → LeafTree Δ (AttrInst S I)) (j : Fin (Δ.rank σ))
    {g : RankedTree Δ} (seq : PolicySeq A s pol (ch j) g) :
    Σ' (seq' : Fin (seq.len + 1) → LeafTree Δ (AttrInst S I)),
      seq' 0 = .node σ ch ∧
      seq' ⟨seq.len, Nat.lt_succ_self seq.len⟩ = .node σ (Function.update ch j g.toLeafTree) ∧
      ∀ i : Fin seq.len, ∃ (u : List ℕ) (α : AttrInst S I),
        (seq' i.castSucc).leafAt u = some α ∧ A.HasRule s α (pol α) ∧
        seq' i.succ = (seq' i.castSucc).replaceAt u (pol α) := by
  refine ⟨fun k ↦ .node σ (Function.update ch j (seq.tree k)), ?_, ?_, ?_⟩
  · simp [seq.start_eq]
  · simp [seq.end_eq]
  · intro i
    rcases seq.step i with ⟨u, α, hl, hrule, hrep⟩
    refine ⟨(j.val + 1) :: u, α, ?_, hrule, ?_⟩
    · rw [LeafTree.leafAt_node_cons]
      have hb : 1 ≤ j.val + 1 ∧ j.val + 1 ≤ Δ.rank σ := ⟨by omega, by omega⟩
      rw [dite_eq_left_of_eq_true (eq_true hb)]
      have hj : (⟨j.val + 1 - 1, by omega⟩ : Fin (Δ.rank σ)) = j := by ext; simp
      simpa [hj] using hl
    · dsimp only
      rw [LeafTree.replaceAt_node_cons]
      congr 1
      funext r
      by_cases hr : r = j
      · subst hr; simp [hrep]
      · have hne : r.val ≠ j.val := fun h ↦ hr (Fin.ext h)
        simp [hr, hne]

private def PolicySeq.node {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ}
    {pol : AttrInst S I → LeafTree Δ (AttrInst S I)}
    (σ : Δ.Sym) (ch : Fin (Δ.rank σ) → LeafTree Δ (AttrInst S I))
    (gs : Fin (Δ.rank σ) → RankedTree Δ)
    (seqs : ∀ i, PolicySeq A s pol (ch i) (gs i)) :
    PolicySeq A s pol (.node σ ch) (.node σ gs) := by
  suffices ∀ (k : ℕ) (hk : k ≤ Δ.rank σ),
      PolicySeq A s pol
        (.node σ fun i ↦ if i.val < k then (gs i).toLeafTree else ch i)
        (.node σ gs) by
    have h0 := this 0 (Nat.zero_le _)
    simpa using h0
  intro k
  induction hrem : Δ.rank σ - k generalizing k with
  | zero =>
    intro hk
    have heq : (LeafTree.node σ fun i ↦ if i.val < k then (gs i).toLeafTree else ch i) =
        (RankedTree.node σ gs).toLeafTree := by
      rw [RankedTree.toLeafTree_node]
      congr 1; funext i
      have hi : i.val < k := by omega
      simp [hi]
    exact ⟨0, fun _ ↦ (RankedTree.node σ gs).toLeafTree, heq.symm, rfl, fun i ↦ Fin.elim0 i⟩
  | succ r ih =>
    intro hk
    have hklt : k < Δ.rank σ := by omega
    let j : Fin (Δ.rank σ) := ⟨k, hklt⟩
    let chCur : Fin (Δ.rank σ) → LeafTree Δ (AttrInst S I) :=
      fun i ↦ if i.val < k then (gs i).toLeafTree else ch i
    have hchCur_j : chCur j = ch j := by dsimp [chCur, j]; simp
    have hrest := ih (k + 1) (by omega) (by omega)
    have hupd : Function.update chCur j (gs j).toLeafTree =
        fun i ↦ if i.val < k + 1 then (gs i).toLeafTree else ch i := by
      funext i
      by_cases hij : i = j
      · subst hij; simp [j]
      · have hne : i.val ≠ k := fun h ↦ hij (Fin.ext h)
        have hiff : i.val < k + 1 ↔ i.val < k := by omega
        simp [Function.update, hij, chCur, hiff]
    let seqj : PolicySeq A s pol (chCur j) (gs j) := hchCur_j ▸ seqs j
    rcases PolicySeq.liftChild σ chCur j seqj with ⟨seq', h0, hlast, hst⟩
    rw [hupd] at hlast
    exact PolicySeq.append seqj.len seq' h0 hlast hst hrest

private theorem exists_policySeq_of_tree {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ}
    {pol : AttrInst S I → LeafTree Δ (AttrInst S I)}
    (t : LeafTree Δ (AttrInst S I))
    (h : ∀ α ∈ t.leafSet, ∃ g, Nonempty (PolicySeq A s pol (.leaf α) g)) :
    ∃ g, Nonempty (PolicySeq A s pol t g) := by
  induction t with
  | leaf α => exact h α (by simp)
  | node σ ch ih =>
    have hch : ∀ i, ∃ g, Nonempty (PolicySeq A s pol (ch i) g) :=
      fun i ↦ ih i fun α hα ↦
        h α (by simp only [LeafTree.leafSet_node, Set.mem_iUnion]; exact ⟨i, hα⟩)
    choose gs hseqs using hch
    exact ⟨.node σ gs, ⟨PolicySeq.node σ ch gs fun i ↦ Classical.choice (hseqs i)⟩⟩

/-- Observation 2 (`\label{observation 2}`, `main.tex:576-578`):
For every input tree $s \in \mathrm{dom}(A)$, there exists a translation $\tau$ of $A$ on input $s$
that is both cycle-free and uniform. -/
theorem ATT.exists_cycleFree_uniform_translation {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    (A : ATT Γ Δ S I) {s : RankedTree Γ} (hs : s ∈ A.dom) :
    ∃ τ : A.Translation s, τ.IsCycleFree ∧ τ.IsUniform := by
  classical
  let P : AttrInst S I → Prop := fun α ↦ ∃ n g, A.DerivesN s n (.leaf α) g
  let minSteps : AttrInst S I → ℕ := fun α ↦
    if h : P α then Nat.find h else 0
  let pol : AttrInst S I → LeafTree Δ (AttrInst S I) := fun α ↦
    if h : P α then
      have hspec : ∃ g, A.DerivesN s (Nat.find h) (.leaf α) g := Nat.find_spec h
      have hstep : ∃ (m : ℕ) (rhs : LeafTree Δ (AttrInst S I)),
          Nat.find h = m + 1 ∧ A.HasRule s α rhs ∧ A.DerivesN s m rhs hspec.choose :=
        (A.derivesN_leaf_iff s (Nat.find h) α hspec.choose).mp hspec.choose_spec
      hstep.choose_spec.choose
    else
      .leaf α
  have hpol_spec : ∀ α (h : P α),
      A.HasRule s α (pol α) ∧
      ∀ β ∈ (pol α).leafSet, P β ∧ minSteps β < minSteps α := by
    intro α h
    dsimp only [pol]
    rw [dite_eq_left_of_eq_true (eq_true h)]
    set hspec : ∃ g, A.DerivesN s (Nat.find h) (.leaf α) g := Nat.find_spec h
    set hstep := (A.derivesN_leaf_iff s (Nat.find h) α hspec.choose).mp hspec.choose_spec
    rcases hstep.choose_spec.choose_spec with ⟨hEq, hrule, hrest⟩
    refine ⟨hrule, fun β hβ ↦ ?_⟩
    rcases A.derivesN_of_leaf_mem hrest hβ with ⟨m', g', hm', hdm'⟩
    have hPβ : P β := ⟨m', g', hdm'⟩
    refine ⟨hPβ, ?_⟩
    dsimp only [minSteps]
    rw [dite_eq_left_of_eq_true (eq_true hPβ), dite_eq_left_of_eq_true (eq_true h)]
    have hle : Nat.find hPβ ≤ m' := Nat.find_min' hPβ ⟨g', hdm'⟩
    omega
  have hbuild : ∀ k : ℕ, ∀ α, P α → minSteps α ≤ k →
      ∃ g, Nonempty (PolicySeq A s pol (.leaf α) g) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro α hP hle
      rcases hpol_spec α hP with ⟨hrule, hleaves⟩
      have hL : ∀ β ∈ (pol α).leafSet, ∃ g, Nonempty (PolicySeq A s pol (.leaf β) g) := by
        intro β hβ
        rcases hleaves β hβ with ⟨hPβ, hlt⟩
        exact ih (minSteps β) (lt_of_lt_of_le hlt hle) β hPβ le_rfl
      rcases exists_policySeq_of_tree (pol α) hL with ⟨g, ⟨seq⟩⟩
      have hfirst : ∃ (u : List ℕ) (α' : AttrInst S I),
          (LeafTree.leaf (Γ := Δ) α).leafAt u = some α' ∧
          A.HasRule s α' (pol α') ∧ pol α = (LeafTree.leaf α).replaceAt u (pol α') :=
        ⟨[], α, by simp, hrule, by simp⟩
      exact ⟨g, ⟨PolicySeq.trans hfirst seq⟩⟩
  rcases ATT.mem_dom.mp hs with ⟨g₀, hg₀⟩
  rcases (A.mem_translation_iff_exists_derivesN s g₀).mp hg₀ with ⟨n₀, hn₀⟩
  have hPinit : P (.synth A.init [1]) := ⟨n₀, g₀, hn₀⟩
  rcases hbuild (minSteps (.synth A.init [1])) (.synth A.init [1]) hPinit le_rfl with ⟨g, ⟨seq⟩⟩
  let τ : A.Translation s := {
    len := seq.len
    tree := seq.tree
    output := g
    start_eq := seq.start_eq
    end_eq := seq.end_eq
    step := fun i ↦ by
      rcases seq.step i with ⟨u, α, hl, hrule, hrep⟩
      rw [hrep]
      exact ATT.Step.mk hl hrule
  }
  have huni : τ.IsUniform := by
    intro i j u₁ u₂ α rhs₁ rhs₂ hl₁ hrule₁ hrep₁ hl₂ hrule₂ hrep₂
    rcases seq.step i with ⟨u₁', α₁', hl₁', hrule₁', hrep₁'⟩
    rcases seq.step j with ⟨u₂', α₂', hl₂', hrule₂', hrep₂'⟩
    have h1 := ATT.Step.unique_site hl₁ hrule₁ hl₁' (hrep₁.symm.trans hrep₁')
    have h2 := ATT.Step.unique_site hl₂ hrule₂ hl₂' (hrep₂.symm.trans hrep₂')
    rw [h1.2.2, h2.2.2, ← h1.2.1, ← h2.2.1]
  exact ⟨τ, τ.isCycleFree_of_isUniform huni, huni⟩

/-- Observation 1 (`\label{observation 1}`, `main.tex:546-548`):
For every $s \in \mathrm{dom}(A)$, a cycle-free translation of `A` on input `s` exists. -/
theorem ATT.exists_cycleFree_translation {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    (A : ATT Γ Δ S I) {s : RankedTree Γ} (hs : s ∈ A.dom) :
    ∃ τ : A.Translation s, τ.IsCycleFree := by
  rcases A.exists_cycleFree_uniform_translation hs with ⟨τ, hcf, _⟩
  exact ⟨τ, hcf⟩

/-- Lemma 1, part 1 (`\label{uniform translation}`, `main.tex:650-652`):
$\breve{\tau}_A \subseteq \tau_A$. -/
theorem ATT.uniformTranslation_subset {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    (A : ATT Γ Δ S I) : A.uniformTranslation ⊆ A.translation := by
  rintro ⟨s, g⟩ ⟨τ, _, hEq⟩
  dsimp only at τ hEq
  rw [← hEq]
  exact τ.mem_translation

/-- Lemma 1, part 2 (`\label{uniform translation}`, `main.tex:650-652`):
$\mathrm{dom}(\breve{\tau}_A) = \mathrm{dom}(\tau_A)$. -/
theorem ATT.dom_uniformTranslation {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    (A : ATT Γ Δ S I) : relDom A.uniformTranslation = A.dom := by
  ext s
  rw [mem_relDom, ATT.mem_dom]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, A.uniformTranslation_subset hg⟩
  · intro hs
    rcases A.exists_cycleFree_uniform_translation (ATT.mem_dom.mpr hs) with ⟨τ, _, huni⟩
    exact ⟨τ.output, τ, huni, rfl⟩

/-! ### Unambiguous Rule Subsets, Relabeling $T$, and Deterministic ATT $D'$ (`main.tex:674-723`) -/

/-- An unambiguous subset $\bar{R} \subseteq R_\sigma$ of rules for symbol $\sigma$: at most one
rule for each synthesized attribute $a(\pi)$ and each child inherited attribute $b(\pi j)$
(`main.tex:675-677`). -/
@[ext]
structure UnambigRuleSet {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    (A : ATT Γ Δ S I) (σ : Γ.Sym) : Type u where
  /-- Optional chosen synthesized rule for `a(π)`. -/
  synth : (a : S) → Option { ξ : LeafTree Δ (RhsVar S I (Γ.rank σ)) // ξ ∈ A.synthRules σ a }
  /-- Optional chosen inherited rule for `b(π j)`. -/
  inh : (b : I) → (j : Fin (Γ.rank σ)) →
    Option { ξ : LeafTree Δ (RhsVar S I (Γ.rank σ)) // ξ ∈ A.inhRules σ b j }

/-- Equivalence between `UnambigRuleSet A σ` and its product of finite function spaces. -/
def UnambigRuleSet.equivProd {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    (A : ATT Γ Δ S I) (σ : Γ.Sym) :
    UnambigRuleSet A σ ≃
      ((a : S) → Option { ξ : LeafTree Δ (RhsVar S I (Γ.rank σ)) // ξ ∈ A.synthRules σ a }) ×
      ((b : I) → (j : Fin (Γ.rank σ)) →
        Option { ξ : LeafTree Δ (RhsVar S I (Γ.rank σ)) // ξ ∈ A.inhRules σ b j }) where
  toFun R := (R.synth, R.inh)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeUnambigRuleSet {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I] (A : ATT Γ Δ S I) (σ : Γ.Sym) :
    Fintype (UnambigRuleSet A σ) :=
  Fintype.ofEquiv _ (UnambigRuleSet.equivProd A σ).symm

noncomputable instance instDecidableEqUnambigRuleSet {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    (A : ATT Γ Δ S I) (σ : Γ.Sym) :
    DecidableEq (UnambigRuleSet A σ) := by
  classical
  exact inferInstance

/-- The rule-annotated ranked alphabet $\tilde{\Sigma}$ whose symbols are pairs
$\langle \sigma, \bar{R} \rangle$ with $\bar{R} \subseteq R_\sigma$ unambiguous
(`main.tex:685-688`). -/
noncomputable abbrev tildeAlphabet {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
    (A : ATT Γ Δ S I) : RankedAlphabet.{u} where
  Sym := Σ σ : Γ.Sym, UnambigRuleSet A σ
  rank x := Γ.rank x.1

/-- Forget rule annotations on a tree over $\tilde{\Sigma}$. -/
def stripRuleAnnot {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
    {A : ATT Γ Δ S I} : RankedTree (tildeAlphabet A) → RankedTree Γ
  | .node x ch => .node x.1 fun i ↦ stripRuleAnnot (ch i)

private theorem stripRuleAnnot_labelAt {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
    {A : ATT Γ Δ S I} :
    ∀ (stilde : RankedTree (tildeAlphabet A)) (v : List ℕ) (x : (tildeAlphabet A).Sym),
      stilde.labelAt v = some x → (stripRuleAnnot stilde).labelAt v = some x.1 := by
  intro stilde
  induction stilde with
  | node x₀ ch ih =>
    intro v x hl
    cases v with
    | nil =>
      simp only [RankedTree.labelAt_nil, Option.some.injEq] at hl
      subst hl; simp [stripRuleAnnot]
    | cons k w =>
      rw [RankedTree.labelAt_cons] at hl
      split_ifs at hl with hk
      simp only [stripRuleAnnot, RankedTree.labelAt_cons]
      rw [dite_eq_left_of_eq_true (eq_true hk)]
      exact ih ⟨k - 1, by omega⟩ w x hl

/-- The nondeterministic single-state top-down relabeling $T$ that guesses an unambiguous rule
subset $\bar{R} \subseteq R_\sigma$ at every node (`main.tex:697-705`). -/
noncomputable def ruleAnnotRelabeling {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
    (A : ATT Γ Δ S I) : TopDownRelabeling Γ (tildeAlphabet A) PUnit.{u + 1} where
  init := PUnit.unit
  rules σ _ := by
    classical
    exact Finset.univ.image fun R : UnambigRuleSet A σ ↦ (⟨⟨σ, R⟩, rfl⟩, fun _ ↦ PUnit.unit)

private theorem ruleAnnotRelabeling_derives_iff {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
    (A : ATT Γ Δ S I) :
    ∀ (stilde : RankedTree (tildeAlphabet A)) (s : RankedTree Γ),
      (ruleAnnotRelabeling A).Derives PUnit.unit s stilde ↔ stripRuleAnnot stilde = s := by
  classical
  intro stilde
  induction stilde with
  | node x ch' ih =>
    rcases x with ⟨σ, R⟩
    intro s
    cases s with
    | node τ ch =>
      rw [(ruleAnnotRelabeling A).derives_node_iff]
      simp only [stripRuleAnnot, RankedTree.node.injEq]
      constructor
      · rintro ⟨σ', qs, ch₀, hrule, hch, heq⟩
        dsimp only [ruleAnnotRelabeling] at hrule
        rcases Finset.mem_image.mp hrule with ⟨R', _, hpair⟩
        rcases Prod.mk.inj hpair with ⟨hσ', hqs⟩
        subst hσ'
        subst hqs
        rw [RankedTree.mkNodeCast_eq] at heq
        rcases RankedTree.node.inj heq with ⟨hx, hchEq⟩
        rcases Sigma.mk.inj hx with ⟨rfl, _⟩
        have hfun := eq_of_heq hchEq
        refine ⟨rfl, heq_of_eq (funext fun i ↦ ?_)⟩
        have hi := congrFun hfun i
        simp only [Fin.cast_refl, id_eq] at hi
        exact (ih i (ch i)).mp (by rw [hi]; exact hch i)
      · rintro ⟨rfl, hchEq⟩
        have hfun := eq_of_heq hchEq
        refine ⟨⟨⟨σ, R⟩, rfl⟩, fun _ ↦ PUnit.unit, ch', ?_, fun i ↦ ?_, ?_⟩
        · dsimp only [ruleAnnotRelabeling]
          exact Finset.mem_image.mpr ⟨R, Finset.mem_univ R, rfl⟩
        · exact (ih i (ch i)).mpr (congrFun hfun i)
        · rw [RankedTree.mkNodeCast_eq]; rfl

theorem mem_translation_ruleAnnotRelabeling_iff {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
    (A : ATT Γ Δ S I) (s : RankedTree Γ) (stilde : RankedTree (tildeAlphabet A)) :
    (s, stilde) ∈ (ruleAnnotRelabeling A).translation ↔ stripRuleAnnot stilde = s := by
  rw [TopDownRelabeling.mem_translation]
  exact ruleAnnotRelabeling_derives_iff A stilde s

/-- The deterministic $att$ $D'$ executing the unambiguous rule set $\bar{R}$ annotated on each
node of $\tilde{s} \in T_{\tilde{\Sigma}}$ (`main.tex:709-722`). -/
def simulatingDATT {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
    (A : ATT Γ Δ S I) : ATT (tildeAlphabet A) Δ S I where
  init := A.init
  synthRules x a :=
    match x.2.synth a with
    | some ξ => {ξ.1}
    | none => ∅
  inhRules x b j :=
    match x.2.inh b j with
    | some ξ => {ξ.1}
    | none => ∅
  rootRules := A.rootRules

theorem isDeterministic_simulatingDATT {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
    {A : ATT Γ Δ S I} (hroot : A.HasDeterministicRoot) :
    (simulatingDATT A).IsDeterministic := by
  rw [ATT.isDeterministic_iff]
  refine ⟨fun x a ↦ ?_, fun x b j ↦ ?_, fun b ↦ ATT.hasDeterministicRoot_iff.mp hroot b⟩
  · dsimp only [simulatingDATT]
    cases x.2.synth a <;> simp
  · dsimp only [simulatingDATT]
    cases x.2.inh b j <;> simp

private theorem simulatingDATT_hasRule_sound {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
    {A : ATT Γ Δ S I} {stilde : RankedTree (tildeAlphabet A)}
    {α : AttrInst S I} {rhs : LeafTree Δ (AttrInst S I)}
    (h : (simulatingDATT A).HasRule stilde α rhs) :
    A.HasRule (stripRuleAnnot stilde) α rhs := by
  cases h with
  | @synth v x a ξ hl hξ =>
    dsimp only [simulatingDATT] at hξ
    cases hopt : x.2.synth a with
    | none => rw [hopt] at hξ; simp at hξ
    | some ξ₀ =>
      rw [hopt, Finset.mem_singleton] at hξ
      subst hξ
      exact ATT.HasRule.synth (stripRuleAnnot_labelAt stilde v x hl) ξ₀.2
  | @inh v x b j ξ hl hξ =>
    dsimp only [simulatingDATT] at hξ
    cases hopt : x.2.inh b j with
    | none => rw [hopt] at hξ; simp at hξ
    | some ξ₀ =>
      rw [hopt, Finset.mem_singleton] at hξ
      subst hξ
      exact ATT.HasRule.inh (stripRuleAnnot_labelAt stilde v x hl) ξ₀.2
  | root hξ =>
    exact ATT.HasRule.root hξ

private noncomputable def rulesUsedAt {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    (A : ATT Γ Δ S I) {s : RankedTree Γ} (τ : A.Translation s)
    (v : List ℕ) (σ : Γ.Sym) : UnambigRuleSet A σ where
  synth a := by
    classical
    exact if h : ∃ (i : Fin τ.len) (u : List ℕ) (ξ : LeafTree Δ (RhsVar S I (Γ.rank σ))),
        ξ ∈ A.synthRules σ a ∧
        (τ.tree i.castSucc).leafAt u = some (.synth a (1 :: v)) ∧
        τ.tree i.succ = (τ.tree i.castSucc).replaceAt u (instRhs (1 :: v) ξ) then
      some ⟨h.choose_spec.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.1⟩
    else
      none
  inh b j := by
    classical
    exact if h : ∃ (i : Fin τ.len) (u : List ℕ) (ξ : LeafTree Δ (RhsVar S I (Γ.rank σ))),
        ξ ∈ A.inhRules σ b j ∧
        (τ.tree i.castSucc).leafAt u = some (.inh b ((1 :: v) ++ [j.val + 1])) ∧
        τ.tree i.succ = (τ.tree i.castSucc).replaceAt u (instRhs (1 :: v) ξ) then
      some ⟨h.choose_spec.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.1⟩
    else
      none

private noncomputable def annotTreeFromTranslation {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
    (A : ATT Γ Δ S I) {s : RankedTree Γ} (τ : A.Translation s) :
    List ℕ → RankedTree Γ → RankedTree (tildeAlphabet A)
  | v, .node σ ch =>
    .node ⟨σ, rulesUsedAt A τ v σ⟩ fun i ↦
      annotTreeFromTranslation A τ (v ++ [i.val + 1]) (ch i)

private theorem stripRuleAnnot_annotTreeFromTranslation {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
    (A : ATT Γ Δ S I) {s : RankedTree Γ} (τ : A.Translation s) :
    ∀ (v : List ℕ) (sub : RankedTree Γ),
      stripRuleAnnot (annotTreeFromTranslation A τ v sub) = sub := by
  intro v sub
  induction sub generalizing v with
  | node σ ch ih =>
    simp only [annotTreeFromTranslation, stripRuleAnnot]
    congr 1; funext i; exact ih i _

private theorem labelAt_annotTreeFromTranslation {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
    (A : ATT Γ Δ S I) {s : RankedTree Γ} (τ : A.Translation s) :
    ∀ (p : List ℕ) (sub : RankedTree Γ) (w : List ℕ) (σ : Γ.Sym),
      sub.labelAt w = some σ →
      (annotTreeFromTranslation A τ p sub).labelAt w =
        some ⟨σ, rulesUsedAt A τ (p ++ w) σ⟩ := by
  intro p sub
  induction sub generalizing p with
  | node σ₀ ch ih =>
    intro w σ hl
    cases w with
    | nil =>
      simp only [RankedTree.labelAt_nil, Option.some.injEq] at hl
      subst hl
      simp [annotTreeFromTranslation]
    | cons k w' =>
      rw [RankedTree.labelAt_cons] at hl
      split_ifs at hl with hk
      simp only [annotTreeFromTranslation, RankedTree.labelAt_cons, tildeAlphabet]
      rw [dite_eq_left_of_eq_true (eq_true hk)]
      have hval : (⟨k - 1, by omega⟩ : Fin (Γ.rank σ₀)).val + 1 = k := by dsimp; omega
      have hpath : p ++ k :: w' = (p ++ [(⟨k - 1, by omega⟩ : Fin (Γ.rank σ₀)).val + 1]) ++ w' := by
        rw [hval]; simp
      rw [hpath]
      exact ih ⟨k - 1, by omega⟩ _ w' σ hl

/-- Lemma 2 (`\label{composition correct}`, `main.tex:773-775`):
Under the root-marker determinism assumption (`A.HasDeterministicRoot`), the composition
$\tau_C = \tau_T \circ \tau_{D'}$ of `ruleAnnotRelabeling A` and `simulatingDATT A` coincides
exactly with the uniform translation $\breve{\tau}_A$. -/
theorem ATT.uniformTranslation_eq_simulatingComp {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
    {A : ATT Γ Δ S I} (hroot : A.HasDeterministicRoot) :
    A.uniformTranslation =
      relComp (ruleAnnotRelabeling A).translation (simulatingDATT A).translation := by
  classical
  ext ⟨s, g⟩
  rw [ATT.mem_uniformTranslation, mem_relComp]
  constructor
  · -- `breve_tau_A ⊆ tau_C` (`main.tex:796-825`)
    rintro ⟨τ, huni, rfl⟩
    let stilde := annotTreeFromTranslation A τ [] s
    refine ⟨stilde, ?_, ?_⟩
    · rw [mem_translation_ruleAnnotRelabeling_iff]
      exact stripRuleAnnot_annotTreeFromTranslation A τ [] s
    · have hdetStep : ∀ i : Fin τ.len,
          (simulatingDATT A).Step stilde (τ.tree i.castSucc) (τ.tree i.succ) := by
        intro i
        rcases ATT.step_iff.mp (τ.step i) with ⟨u, α, rhs, hleaf, hrule, hrep⟩
        have hrule' : (simulatingDATT A).HasRule stilde α rhs := by
          cases hrule with
          | @synth v σ a ξ hl hξ =>
            have hl' : stilde.labelAt v = some ⟨σ, rulesUsedAt A τ v σ⟩ := by
              simpa using labelAt_annotTreeFromTranslation A τ [] s v σ hl
            have hex : ∃ (i' : Fin τ.len) (u' : List ℕ)
                (ξ' : LeafTree Δ (RhsVar S I (Γ.rank σ))),
                ξ' ∈ A.synthRules σ a ∧
                (τ.tree i'.castSucc).leafAt u' = some (.synth a (1 :: v)) ∧
                τ.tree i'.succ = (τ.tree i'.castSucc).replaceAt u' (instRhs (1 :: v) ξ') :=
              ⟨i, u, ξ, hξ, hleaf, hrep⟩
            have hξEq : ξ = hex.choose_spec.choose_spec.choose := by
              rcases hex.choose_spec.choose_spec.choose_spec with ⟨hξ', hl₂, hrep₂⟩
              have hrhsEq := huni i hex.choose u hex.choose_spec.choose (.synth a (1 :: v))
                (instRhs (1 :: v) ξ) (instRhs (1 :: v) hex.choose_spec.choose_spec.choose)
                hleaf (ATT.HasRule.synth hl hξ) hrep
                hl₂ (ATT.HasRule.synth hl hξ') hrep₂
              exact instRhs_injective (1 :: v) hrhsEq
            have hmem : ξ ∈ (simulatingDATT A).synthRules ⟨σ, rulesUsedAt A τ v σ⟩ a := by
              dsimp only [simulatingDATT, rulesUsedAt]
              rw [dite_eq_left_of_eq_true (eq_true hex), Finset.mem_singleton]
              exact hξEq
            exact ATT.HasRule.synth hl' hmem
          | @inh v σ b j ξ hl hξ =>
            have hl' : stilde.labelAt v = some ⟨σ, rulesUsedAt A τ v σ⟩ := by
              simpa using labelAt_annotTreeFromTranslation A τ [] s v σ hl
            have hex : ∃ (i' : Fin τ.len) (u' : List ℕ)
                (ξ' : LeafTree Δ (RhsVar S I (Γ.rank σ))),
                ξ' ∈ A.inhRules σ b j ∧
                (τ.tree i'.castSucc).leafAt u' = some (.inh b ((1 :: v) ++ [j.val + 1])) ∧
                τ.tree i'.succ = (τ.tree i'.castSucc).replaceAt u' (instRhs (1 :: v) ξ') :=
              ⟨i, u, ξ, hξ, hleaf, hrep⟩
            have hξEq : ξ = hex.choose_spec.choose_spec.choose := by
              rcases hex.choose_spec.choose_spec.choose_spec with ⟨hξ', hl₂, hrep₂⟩
              have hrhsEq := huni i hex.choose u hex.choose_spec.choose
                (.inh b ((1 :: v) ++ [j.val + 1]))
                (instRhs (1 :: v) ξ) (instRhs (1 :: v) hex.choose_spec.choose_spec.choose)
                hleaf (ATT.HasRule.inh hl hξ) hrep
                hl₂ (ATT.HasRule.inh hl hξ') hrep₂
              exact instRhs_injective (1 :: v) hrhsEq
            have hmem : ξ ∈ (simulatingDATT A).inhRules ⟨σ, rulesUsedAt A τ v σ⟩ b j := by
              dsimp only [simulatingDATT, rulesUsedAt]
              rw [dite_eq_left_of_eq_true (eq_true hex), Finset.mem_singleton]
              exact hξEq
            exact ATT.HasRule.inh hl' hmem
          | root hξ =>
            exact ATT.HasRule.root hξ
        rw [hrep]
        exact ATT.Step.mk hleaf hrule'
      let τ' : (simulatingDATT A).Translation stilde := {
        len := τ.len
        tree := τ.tree
        output := τ.output
        start_eq := τ.start_eq
        end_eq := τ.end_eq
        step := hdetStep
      }
      exact τ'.mem_translation
  · -- `tau_C ⊆ breve_tau_A` (`main.tex:778-795`)
    rintro ⟨stilde, hstilde, hg⟩
    rw [mem_translation_ruleAnnotRelabeling_iff] at hstilde
    subst hstilde
    rcases ATT.exists_translation_of_mem hg with ⟨τ', rfl⟩
    let τ : A.Translation (stripRuleAnnot stilde) := {
      len := τ'.len
      tree := τ'.tree
      output := τ'.output
      start_eq := τ'.start_eq
      end_eq := τ'.end_eq
      step := fun i ↦ by
        rcases ATT.step_iff.mp (τ'.step i) with ⟨u, α, rhs, hleaf, hrule, hrep⟩
        rw [hrep]
        exact ATT.Step.mk hleaf (simulatingDATT_hasRule_sound hrule)
    }
    have hdet : (simulatingDATT A).IsDeterministic := isDeterministic_simulatingDATT hroot
    have huni : τ.IsUniform := by
      intro i j u₁ u₂ α rhs₁ rhs₂ hl₁ hrule₁ hrep₁ hl₂ hrule₂ hrep₂
      have h1 : (simulatingDATT A).HasRule stilde α rhs₁ := by
        rcases ATT.step_iff.mp (τ'.step i) with ⟨u₁', α₁', rhs₁', hl₁', hrule₁', hrep₁'⟩
        have hu := ATT.Step.unique_site hl₁ hrule₁ hl₁' (hrep₁.symm.trans hrep₁')
        rcases hu with ⟨_, hα, hrhs⟩
        subst hα; subst hrhs; exact hrule₁'
      have h2 : (simulatingDATT A).HasRule stilde α rhs₂ := by
        rcases ATT.step_iff.mp (τ'.step j) with ⟨u₂', α₂', rhs₂', hl₂', hrule₂', hrep₂'⟩
        have hu := ATT.Step.unique_site hl₂ hrule₂ hl₂' (hrep₂.symm.trans hrep₂')
        rcases hu with ⟨_, hα, hrhs⟩
        subst hα; subst hrhs; exact hrule₂'
      exact ATT.HasRule.unique_of_isDeterministic hdet h1 h2
    exact ⟨τ, huni, rfl⟩

/-! ### Lemma 3 and Theorem 1: Uniformizers for Arbitrary ATTs (`main.tex:828-968`) -/

/-- The deterministic $att^U$ $D = (U, D')$ constructed from an $att$ `A` with deterministic
root-marker rules (`main.tex:828-880`). Here $U$ uniformizes the range-restricted top-down
relabeling $T|_{\mathrm{dom}(D')}$ and $D' = \mathtt{simulatingDATT}\ A$. -/
noncomputable def ATT.uniformizerDetRoot {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
    (A : ATT Γ Δ S I) : ATTU Γ Δ where
  Mid := tildeAlphabet A
  Synth := S
  Inh := I
  lookAround :=
    ((ruleAnnotRelabeling A).restrictRange (simulatingDATT A).domainAutomaton).uniformizerLookAround
  att := simulatingDATT A

theorem ATT.isDeterministic_uniformizerDetRoot {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
    {A : ATT Γ Δ S I} (hroot : A.HasDeterministicRoot) :
    A.uniformizerDetRoot.IsDeterministic :=
  ATTU.isDeterministic_iff.mpr (isDeterministic_simulatingDATT hroot)

/-- Lemma 3 (`\label{uniformizer att}`, `main.tex:939-941`):
If `A` has deterministic root-marker rules, then the $datt^U$ `A.uniformizerDetRoot` realizes a
uniformizer of $\tau_A$. -/
theorem ATT.isUniformizer_uniformizerDetRoot {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
    {A : ATT Γ Δ S I} (hroot : A.HasDeterministicRoot) :
    IsUniformizer A.uniformizerDetRoot.translation A.translation := by
  let T := ruleAnnotRelabeling A
  let D' := simulatingDATT A
  let Tdom := T.restrictRange D'.domainAutomaton
  let U := Tdom.uniformizerLookAround
  have hU : IsUniformizer U.translation Tdom.translation :=
    Tdom.isUniformizer_uniformizerLookAround
  have hUsub : U.translation ⊆ Tdom.translation := (isUniformizer_iff.mp hU).2.1
  have hUdom : relDom U.translation = relDom Tdom.translation := (isUniformizer_iff.mp hU).2.2
  have hTdom : Tdom.translation = { x | x ∈ T.translation ∧ x.2 ∈ D'.dom } := by
    dsimp only [Tdom]
    rw [TopDownRelabeling.translation_restrictRange, ATT.lang_domainAutomaton]
  have hCompEq : A.uniformTranslation = relComp T.translation D'.translation :=
    ATT.uniformTranslation_eq_simulatingComp hroot
  rw [isUniformizer_iff]
  refine ⟨ATTU.isFunctional_iff.mp (A.uniformizerDetRoot.isFunctionalRel_of_isDeterministic
    (ATT.isDeterministic_uniformizerDetRoot hroot)), ?_, ?_⟩
  · intro ⟨s, g⟩ hmem
    rw [ATTU.mem_translation] at hmem
    rcases hmem with ⟨stilde, hstildeU, hg⟩
    dsimp only [ATT.uniformizerDetRoot] at stilde hstildeU hg
    have hstildeTdom : (s, stilde) ∈ Tdom.translation := hUsub hstildeU
    rw [hTdom, Set.mem_ofPred_eq] at hstildeTdom
    have hcomp : (s, g) ∈ relComp T.translation D'.translation :=
      mem_relComp.mpr ⟨stilde, hstildeTdom.1, hg⟩
    rw [← hCompEq] at hcomp
    exact A.uniformTranslation_subset hcomp
  · ext s
    rw [mem_relDom, mem_relDom]
    constructor
    · rintro ⟨g, hg⟩
      rw [ATTU.mem_translation] at hg
      rcases hg with ⟨stilde, hstildeU, hg'⟩
      dsimp only [ATT.uniformizerDetRoot] at stilde hstildeU hg'
      have hstildeTdom : (s, stilde) ∈ Tdom.translation := hUsub hstildeU
      rw [hTdom, Set.mem_ofPred_eq] at hstildeTdom
      have hcomp : (s, g) ∈ relComp T.translation D'.translation :=
        mem_relComp.mpr ⟨stilde, hstildeTdom.1, hg'⟩
      rw [← hCompEq] at hcomp
      exact ⟨g, A.uniformTranslation_subset hcomp⟩
    · rintro ⟨g, hg⟩
      have hsUni : s ∈ relDom A.uniformTranslation := by
        rw [A.dom_uniformTranslation]
        exact ATT.mem_dom.mpr ⟨g, hg⟩
      rw [hCompEq, mem_relDom] at hsUni
      rcases hsUni with ⟨g₁, hcomp⟩
      rcases mem_relComp.mp hcomp with ⟨stilde₁, hstilde₁, hg₁⟩
      have hsTdom : s ∈ relDom Tdom.translation := by
        rw [mem_relDom]
        refine ⟨stilde₁, ?_⟩
        rw [hTdom, Set.mem_ofPred_eq]
        exact ⟨hstilde₁, ATT.mem_dom.mpr ⟨g₁, hg₁⟩⟩
      rw [← hUdom, mem_relDom] at hsTdom
      rcases hsTdom with ⟨stilde, hstildeU⟩
      have hstildeDom : stilde ∈ D'.dom := by
        have h := hUsub hstildeU
        rw [hTdom, Set.mem_ofPred_eq] at h
        exact h.2
      rcases ATT.mem_dom.mp hstildeDom with ⟨g', hg'⟩
      refine ⟨g', ATTU.mem_translation.mpr ⟨stilde, hstildeU, hg'⟩⟩

/-- Theorem 1 (`\label{functional}`, `main.tex:965-967`):
For any (possibly circular, nondeterministic) $att$ `A`, there exists a deterministic $att^U$ `D`
realizing a uniformizer of $\tau_A$. -/
theorem ATT.exists_dattu_uniformizer {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Finite S] [Finite I] (A : ATT Γ Δ S I) :
    ∃ D : ATTU Γ Δ, D.IsDeterministic ∧ IsUniformizer D.translation A.translation := by
  have := Fintype.ofFinite S
  have := Fintype.ofFinite I
  classical
  refine ⟨A.toDetRoot.uniformizerDetRoot,
    ATT.isDeterministic_uniformizerDetRoot A.hasDeterministicRoot_toDetRoot, ?_⟩
  rw [← A.translation_toDetRoot]
  exact ATT.isUniformizer_uniformizerDetRoot A.hasDeterministicRoot_toDetRoot

end Papers.arxiv_2406_06141
