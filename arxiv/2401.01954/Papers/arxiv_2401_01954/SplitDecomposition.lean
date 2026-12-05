module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tithi Dwary, K. V. Krishna,
   "Word-Representability of Graphs with respect to Split Recomposition", arXiv:2401.01954 (v1),
   https://arxiv.org/abs/2401.01954. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01954.WordRepresentability

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Splits, Split Components, and Split Recomposition

This module formalizes Section 2 (splits, split components, prime graphs, split recomposition
$G \odot G'$, and Remark 1) and Remark 2 of Section 3 of Tithi Dwary and K. V. Krishna,
*Word-Representability of Graphs with respect to Split Recomposition* (`arXiv:2401.01954v1`).

## Main declarations

- `Papers.arxiv_2401_01954.openNeighbors`, `Papers.arxiv_2401_01954.IsSplit`,
  `Papers.arxiv_2401_01954.IsPrimeGraph`: splits and prime graphs (Section 2).
- `Papers.arxiv_2401_01954.splitCompLeft`, `Papers.arxiv_2401_01954.splitCompRight`,
  `Papers.arxiv_2401_01954.splitCompLeft_iso_induce`,
  `Papers.arxiv_2401_01954.splitCompRight_iso_induce`: split components and their induced-subgraph
  isomorphisms (Cicerone–Di Stefano 1999; Section 2).
- `Papers.arxiv_2401_01954.splitRecomp`: split recomposition $G \odot G'$ with respect to marked
  vertices (`paper.tex`, line 105).
- `Papers.arxiv_2401_01954.splitRecomp_iso_induce_left`,
  `Papers.arxiv_2401_01954.splitRecomp_iso_induce_right`: Remark 1.
- `Papers.arxiv_2401_01954.splitCompLeft_isWordRepresentable`,
  `Papers.arxiv_2401_01954.splitCompRight_isWordRepresentable`: Remark 2.

## Source correspondence

- Section 2 (`paper.tex`, lines 96–109): definitions of neighborhood,
  split, prime graph, split components, split recomposition, and Remark 1.
- Section 3 (`paper.tex`, lines 116–120): Remark 2.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01954

open SimpleGraph

section SplitsAndRecomposition

variable {V : Type*} {V' : Type*}

/-- The open neighborhood $N_G(A) = \bigcup_{a \in A} N_G(a) \setminus A$ of a vertex subset $A$. -/
def openNeighbors (G : SimpleGraph V) (A : Set V) : Set V :=
  {b : V | b ∉ A ∧ ∃ a ∈ A, G.Adj a b}

@[simp]
lemma mem_openNeighbors_iff {G : SimpleGraph V} {A : Set V} {b : V} :
    b ∈ openNeighbors G A ↔ b ∉ A ∧ ∃ a ∈ A, G.Adj a b := Iff.rfl

/-- A bipartition $\{V_1, V_2\}$ of $V$ is a **split** of $G$ if $|V_1| \ge 2$, $|V_2| \ge 2$, and
every vertex in $N_G(V_1)$ is adjacent to every vertex in $N_G(V_2)$. -/
structure IsSplit (G : SimpleGraph V) (V₁ V₂ : Set V) : Prop where
  union_eq : V₁ ∪ V₂ = Set.univ
  disjoint : Disjoint V₁ V₂
  nontrivial_left : ∃ a ∈ V₁, ∃ b ∈ V₁, a ≠ b
  nontrivial_right : ∃ a ∈ V₂, ∃ b ∈ V₂, a ≠ b
  complete_between : ∀ x ∈ openNeighbors G V₁, ∀ y ∈ openNeighbors G V₂, G.Adj x y

/-- A graph is **prime** if it admits no split. -/
def IsPrimeGraph (G : SimpleGraph V) : Prop :=
  ∀ V₁ V₂ : Set V, ¬IsSplit G V₁ V₂

lemma IsSplit.symm {G : SimpleGraph V} {V₁ V₂ : Set V} (h : IsSplit G V₁ V₂) :
    IsSplit G V₂ V₁ where
  union_eq := Set.union_comm V₁ V₂ ▸ h.union_eq
  disjoint := h.disjoint.symm
  nontrivial_left := h.nontrivial_right
  nontrivial_right := h.nontrivial_left
  complete_between x hx y hy := (h.complete_between y hy x hx).symm

lemma IsSplit.notMem_left_iff_mem_right {G : SimpleGraph V} {V₁ V₂ : Set V}
    (h : IsSplit G V₁ V₂) {x : V} : x ∉ V₁ ↔ x ∈ V₂ := by
  refine ⟨fun hx ↦ ?_, fun hx hx1 ↦ Set.disjoint_left.mp h.disjoint hx1 hx⟩
  have hmem : x ∈ V₁ ∪ V₂ := h.union_eq ▸ Set.mem_univ x
  exact hmem.resolve_left hx

lemma IsSplit.openNeighbors_left_nonempty {G : SimpleGraph V} (hconn : G.Connected)
    {V₁ V₂ : Set V} (h : IsSplit G V₁ V₂) : (openNeighbors G V₁).Nonempty := by
  obtain ⟨a, ha, _, _, _⟩ := h.nontrivial_left
  obtain ⟨b, hb, _, _, _⟩ := h.nontrivial_right
  obtain ⟨p⟩ := hconn a b
  let rec haux : ∀ {u v : V} (q : G.Walk u v), u ∈ V₁ → v ∉ V₁ → (openNeighbors G V₁).Nonempty
    | _, _, .nil, hu, hv => absurd hu hv
    | _, _, @Walk.cons _ _ u w v hadj q, hu, hv => by
      by_cases hw : w ∈ V₁
      · exact haux q hw hv
      · exact ⟨w, hw, u, hu, hadj⟩
  exact haux p ha (h.notMem_left_iff_mem_right.mpr hb)

lemma IsSplit.openNeighbors_right_nonempty {G : SimpleGraph V} (hconn : G.Connected)
    {V₁ V₂ : Set V} (h : IsSplit G V₁ V₂) : (openNeighbors G V₂).Nonempty :=
  h.symm.openNeighbors_left_nonempty hconn

/-- The left split component of $G$ with respect to $\{V_1, V_2\}$ on $V_1 \cup \{v_1\}$, where
$v_1 = \mathrm{inr}()$ is adjacent to $N_G(V_2) \cap V_1$. -/
def splitCompLeft (G : SimpleGraph V) (V₁ V₂ : Set V) : SimpleGraph (V₁ ⊕ Unit) where
  Adj
    | .inl x, .inl y => G.Adj x.1 y.1
    | .inl x, .inr () => x.1 ∈ openNeighbors G V₂
    | .inr (), .inl y => y.1 ∈ openNeighbors G V₂
    | .inr (), .inr () => False
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> simp [adj_comm]⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

/-- The right split component of $G$ with respect to $\{V_1, V_2\}$ on $V_2 \cup \{v_2\}$, where
$v_2 = \mathrm{inr}()$ is adjacent to $N_G(V_1) \cap V_2$. -/
def splitCompRight (G : SimpleGraph V) (V₁ V₂ : Set V) : SimpleGraph (V₂ ⊕ Unit) :=
  splitCompLeft G V₂ V₁

/-- Cicerone–Di Stefano (1999): the left split component of a split $\{V_1, V_2\}$ is isomorphic
to the induced subgraph $G[V_1 \cup \{b_0\}]$ for any $b_0 \in N_G(V_1)$. -/
noncomputable def splitCompLeft_iso_induce {G : SimpleGraph V} {V₁ V₂ : Set V} (h : IsSplit G V₁ V₂)
    {b₀ : V} (hb₀ : b₀ ∈ openNeighbors G V₁) :
    splitCompLeft G V₁ V₂ ≃g G.induce (V₁ ∪ {b₀}) where
  toFun
    | .inl x => ⟨x.1, Or.inl x.2⟩
    | .inr () => ⟨b₀, Or.inr rfl⟩
  invFun x := by
    classical exact if hx : x.1 ∈ V₁ then .inl ⟨x.1, hx⟩ else .inr ()
  left_inv u := by
    classical
    cases u with
    | inl x => simp [x.2]
    | inr u =>
      cases u
      simp [hb₀.1]
  right_inv x := by
    classical
    rcases x with ⟨v, hv | rfl⟩
    · simp [hv]
    · simp [hb₀.1]
  map_rel_iff' {u v} := by
    cases u with
    | inl x =>
      cases v with
      | inl y => simp [splitCompLeft]
      | inr v =>
        cases v
        simp only [splitCompLeft, comap_adj]
        refine ⟨fun hadj ↦ ?_, fun hx ↦ (h.complete_between b₀ hb₀ x.1 hx).symm⟩
        exact ⟨Set.disjoint_left.mp h.disjoint x.2, b₀,
          h.notMem_left_iff_mem_right.mp hb₀.1, hadj.symm⟩
    | inr u =>
      cases u
      cases v with
      | inl y =>
        simp only [splitCompLeft, comap_adj]
        refine ⟨fun hadj ↦ ?_, fun hy ↦ h.complete_between b₀ hb₀ y.1 hy⟩
        exact ⟨Set.disjoint_left.mp h.disjoint y.2, b₀,
          h.notMem_left_iff_mem_right.mp hb₀.1, hadj⟩
      | inr v =>
        cases v
        simp [splitCompLeft]

/-- Cicerone–Di Stefano (1999): the right split component of a split $\{V_1, V_2\}$ is isomorphic
to the induced subgraph $G[V_2 \cup \{a_0\}]$ for any $a_0 \in N_G(V_2)$. -/
noncomputable def splitCompRight_iso_induce {G : SimpleGraph V} {V₁ V₂ : Set V}
    (h : IsSplit G V₁ V₂) {a₀ : V} (ha₀ : a₀ ∈ openNeighbors G V₂) :
    splitCompRight G V₁ V₂ ≃g G.induce (V₂ ∪ {a₀}) :=
  splitCompLeft_iso_induce h.symm ha₀

/-- The **split recomposition** $G \odot G'$ of $G$ on $V \cup \{m\}$
(with $m = \mathrm{inr}()$) and $G'$ on $V' \cup \{m'\}$
(with $m' = \mathrm{inr}()$), obtained on $V \sqcup V'$ by keeping $G[V]$ and $G'[V']$ and
joining every $a \in N_G(m)$ to every $b \in N_{G'}(m')$. -/
def splitRecomp (G : SimpleGraph (V ⊕ Unit)) (G' : SimpleGraph (V' ⊕ Unit)) :
    SimpleGraph (V ⊕ V') where
  Adj
    | .inl a, .inl b => G.Adj (.inl a) (.inl b)
    | .inr a, .inr b => G'.Adj (.inl a) (.inl b)
    | .inl a, .inr b => G.Adj (.inl a) (.inr ()) ∧ G'.Adj (.inl b) (.inr ())
    | .inr b, .inl a => G.Adj (.inl a) (.inr ()) ∧ G'.Adj (.inl b) (.inr ())
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> simp [adj_comm]⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

@[simp]
lemma splitRecomp_adj_inl_inl (G : SimpleGraph (V ⊕ Unit)) (G' : SimpleGraph (V' ⊕ Unit))
    (a b : V) : (splitRecomp G G').Adj (.inl a) (.inl b) ↔ G.Adj (.inl a) (.inl b) :=
  Iff.rfl

@[simp]
lemma splitRecomp_adj_inr_inr (G : SimpleGraph (V ⊕ Unit)) (G' : SimpleGraph (V' ⊕ Unit))
    (a b : V') : (splitRecomp G G').Adj (.inr a) (.inr b) ↔ G'.Adj (.inl a) (.inl b) :=
  Iff.rfl

@[simp]
lemma splitRecomp_adj_inl_inr (G : SimpleGraph (V ⊕ Unit)) (G' : SimpleGraph (V' ⊕ Unit))
    (a : V) (b : V') :
    (splitRecomp G G').Adj (.inl a) (.inr b) ↔
      G.Adj (.inl a) (.inr ()) ∧ G'.Adj (.inl b) (.inr ()) :=
  Iff.rfl

@[simp]
lemma splitRecomp_adj_inr_inl (G : SimpleGraph (V ⊕ Unit)) (G' : SimpleGraph (V' ⊕ Unit))
    (b : V') (a : V) :
    (splitRecomp G G').Adj (.inr b) (.inl a) ↔
      G.Adj (.inl a) (.inr ()) ∧ G'.Adj (.inl b) (.inr ()) :=
  Iff.rfl

/-- Commutativity isomorphism $G \odot G' \simeq_g G' \odot G$ for split recomposition. -/
def splitRecompCommIso (G : SimpleGraph (V ⊕ Unit)) (G' : SimpleGraph (V' ⊕ Unit)) :
    splitRecomp G G' ≃g splitRecomp G' G where
  toFun := Equiv.sumComm V V'
  invFun := Equiv.sumComm V' V
  left_inv u := by cases u <;> rfl
  right_inv u := by cases u <;> rfl
  map_rel_iff' {u v} := by
    cases u <;> cases v <;> simp [splitRecomp, and_comm]

/-- Recomputing the left and right split components of a split $\{V_1, V_2\}$ recovers $G$. -/
noncomputable def splitRecomp_splitComp_iso {G : SimpleGraph V} {V₁ V₂ : Set V}
    (h : IsSplit G V₁ V₂) :
    splitRecomp (splitCompLeft G V₁ V₂) (splitCompRight G V₁ V₂) ≃g G where
  toFun
    | .inl x => x.1
    | .inr y => y.1
  invFun v := by
    classical
    exact if hv : v ∈ V₁ then .inl ⟨v, hv⟩ else .inr ⟨v, h.notMem_left_iff_mem_right.mp hv⟩
  left_inv u := by
    classical
    cases u with
    | inl x => simp [x.2]
    | inr y =>
      have hy : y.1 ∉ V₁ := fun hy1 ↦ Set.disjoint_left.mp h.disjoint hy1 y.2
      simp [hy]
  right_inv v := by
    classical
    by_cases hv : v ∈ V₁ <;> simp [hv]
  map_rel_iff' {u v} := by
    cases u with
    | inl x =>
      cases v with
      | inl y => simp [splitRecomp, splitCompLeft]
      | inr y =>
        simp only [splitRecomp, splitCompLeft, splitCompRight, Equiv.coe_fn_mk]
        refine ⟨fun hadj ↦ ?_, fun ⟨hx, hy⟩ ↦ (h.complete_between y.1 hy x.1 hx).symm⟩
        exact ⟨⟨Set.disjoint_left.mp h.disjoint x.2, y.1, y.2, hadj.symm⟩,
          ⟨Set.disjoint_right.mp h.disjoint y.2, x.1, x.2, hadj⟩⟩
    | inr x =>
      cases v with
      | inl y =>
        simp only [splitRecomp, splitCompLeft, splitCompRight, Equiv.coe_fn_mk]
        refine ⟨fun hadj ↦ ?_, fun ⟨hy, hx⟩ ↦ h.complete_between x.1 hx y.1 hy⟩
        exact ⟨⟨Set.disjoint_left.mp h.disjoint y.2, x.1, x.2, hadj⟩,
          ⟨Set.disjoint_right.mp h.disjoint x.2, y.1, y.2, hadj.symm⟩⟩
      | inr y => simp [splitRecomp, splitCompRight, splitCompLeft]

/-- **Remark 1**: if $b \in N_G(m)$ and $b' \in N_{G'}(m')$, then $G$ is
isomorphic to $(G \odot G')[V \cup \{b'\}]$. -/
def splitRecomp_iso_induce_left (G : SimpleGraph (V ⊕ Unit)) (G' : SimpleGraph (V' ⊕ Unit))
    {b' : V'} (hb' : G'.Adj (.inl b') (.inr ())) :
    G ≃g (splitRecomp G G').induce (Set.range Sum.inl ∪ {Sum.inr b'}) where
  toFun
    | .inl a => ⟨.inl a, Or.inl ⟨a, rfl⟩⟩
    | .inr () => ⟨.inr b', Or.inr rfl⟩
  invFun
    | ⟨.inl a, _⟩ => .inl a
    | ⟨.inr _, _⟩ => .inr ()
  left_inv u := by
    cases u with
    | inl a => rfl
    | inr u => cases u; rfl
  right_inv x := by
    rcases x with ⟨u, ⟨a, rfl⟩ | h⟩
    · rfl
    · obtain rfl := Set.mem_singleton_iff.mp h
      rfl
  map_rel_iff' {u v} := by
    cases u with
    | inl a =>
      cases v with
      | inl c => simp [splitRecomp]
      | inr v =>
        cases v
        simp [splitRecomp, hb']
    | inr u =>
      cases u
      cases v with
      | inl c => simp [splitRecomp, hb', adj_comm]
      | inr v =>
        cases v
        simp [splitRecomp]

/-- **Remark 1**: if $b \in N_G(m)$ and $b' \in N_{G'}(m')$, then $G'$ is
isomorphic to $(G \odot G')[V' \cup \{b\}]$. -/
def splitRecomp_iso_induce_right (G : SimpleGraph (V ⊕ Unit)) (G' : SimpleGraph (V' ⊕ Unit))
    {b : V} (hb : G.Adj (.inl b) (.inr ())) :
    G' ≃g (splitRecomp G G').induce (Set.range Sum.inr ∪ {Sum.inl b}) where
  toFun
    | .inl a' => ⟨.inr a', Or.inl ⟨a', rfl⟩⟩
    | .inr () => ⟨.inl b, Or.inr rfl⟩
  invFun
    | ⟨.inr a', _⟩ => .inl a'
    | ⟨.inl _, _⟩ => .inr ()
  left_inv u := by
    cases u with
    | inl a' => rfl
    | inr u => cases u; rfl
  right_inv x := by
    rcases x with ⟨u, ⟨a', rfl⟩ | h⟩
    · rfl
    · obtain rfl := Set.mem_singleton_iff.mp h
      rfl
  map_rel_iff' {u v} := by
    cases u with
    | inl a' =>
      cases v with
      | inl c' => simp [splitRecomp]
      | inr v =>
        cases v
        simp [splitRecomp, hb]
    | inr u =>
      cases u
      cases v with
      | inl c' => simp [splitRecomp, hb, adj_comm]
      | inr v =>
        cases v
        simp [splitRecomp]

/-- **Remark 2**: if a connected graph $G$ is word-representable, then its
left split component is word-representable (as an induced subgraph of $G$). -/
theorem splitCompLeft_isWordRepresentable {G : SimpleGraph V} (hconn : G.Connected)
    (hG : IsWordRepresentable G) {V₁ V₂ : Set V} (h : IsSplit G V₁ V₂) :
    IsWordRepresentable (splitCompLeft G V₁ V₂) := by
  obtain ⟨b₀, hb₀⟩ := h.openNeighbors_left_nonempty hconn
  exact hG.of_embedding ((splitCompLeft_iso_induce h hb₀).toEmbedding.trans (Embedding.induce _))

/-- **Remark 2**: if a connected graph $G$ is word-representable, then its
right split component is word-representable (as an induced subgraph of $G$). -/
theorem splitCompRight_isWordRepresentable {G : SimpleGraph V} (hconn : G.Connected)
    (hG : IsWordRepresentable G) {V₁ V₂ : Set V} (h : IsSplit G V₁ V₂) :
    IsWordRepresentable (splitCompRight G V₁ V₂) :=
  splitCompLeft_isWordRepresentable hconn hG h.symm

end SplitsAndRecomposition

end Papers.arxiv_2401_01954
