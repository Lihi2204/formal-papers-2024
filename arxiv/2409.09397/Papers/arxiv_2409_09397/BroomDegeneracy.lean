module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Alex Scott, Paul Seymour,
   "Trees and near-linear stable sets", arXiv:2409.09397, https://arxiv.org/abs/2409.09397, DOI:
   https://doi.org/10.1007/s00493-025-00177-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Brooms, Multibrooms, Weightings, and Relative Degeneracy

Formalizes brooms, multibrooms, maximum weighted degree, and relative degeneracy from
Sections 1 and 3 of Nguyen–Scott–Seymour, *Trees and near-linear stable sets* (`arXiv:2409.09397`),
reusing `SimpleGraph.IsSubgraphDegenerate` from `PaperLib.Combinatorics.SimpleGraph.Degeneracy`.
The broom expansion lemma is proved in `BroomExpansion.lean`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2409.09397`):
- Section 1 (lines 159–162) & Section 3 (lines 603–605): `broomGraph`, `HasRootedBroom`,
  `multibroomGraph`, `IsMultibroom`, and tree/non-multibroom witnesses.
- Section 3 (lines 606–609): weightings and `maxWeightedDegree`.
- Section 3 (lines 625–633): weighted independent sets via `SimpleGraph.IsSubgraphDegenerate`,
  `IsRelDegenerate`, and relative-degeneracy witnesses.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_09397

open SimpleGraph

/-! ### 1. Brooms and Multibrooms -/
section BroomsAndMultibrooms

private lemma isBridge_of_cut {V : Type*} {G : SimpleGraph V} {u v : V} (S : Set V)
    (hu : u ∈ S) (hv : v ∉ S)
    (hcut : ∀ a b : V, G.Adj a b → a ∈ S → b ∉ S → a = u ∧ b = v) : G.IsBridge s(u, v) := by
  refine isBridge_iff.mpr fun ⟨w⟩ ↦ ?_
  obtain ⟨d, -, hd1, hd2⟩ := w.exists_boundary_dart S hu hv
  have hadj : G.Adj d.fst d.snd ∧ s(d.fst, d.snd) ≠ s(u, v) := by
    simpa [deleteEdges_adj] using d.adj
  obtain ⟨h1, h2⟩ := hcut d.fst d.snd hadj.1 hd1 hd2; exact hadj.2 (by rw [h1, h2])

/-- The **`(ℓ, m)`-broom** graph: a path of length `ℓ` on `Fin (ℓ + 1)` with root `Sum.inl 0`,
plus `m` leaves `Sum.inr r` (`r : Fin m`) each adjacent to `Sum.inl (Fin.last ℓ)`. -/
def broomGraph (ℓ m : ℕ) : SimpleGraph (Fin (ℓ + 1) ⊕ Fin m) where
  Adj
    | Sum.inl i, Sum.inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | Sum.inl i, Sum.inr _ => i = Fin.last ℓ | Sum.inr _, Sum.inl j => j = Fin.last ℓ
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by rintro (_ | _) (_ | _) h <;> simp_all [or_comm]⟩
  loopless := ⟨by rintro (_ | _) h <;> simp at h⟩
@[simp] lemma broomGraph_adj_inl_inl (ℓ m : ℕ) (i j : Fin (ℓ + 1)) :
    (broomGraph ℓ m).Adj (Sum.inl i) (Sum.inl j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := Iff.rfl
@[simp] lemma broomGraph_adj_inl_inr (ℓ m : ℕ) (i : Fin (ℓ + 1)) (r : Fin m) :
    (broomGraph ℓ m).Adj (Sum.inl i) (Sum.inr r) ↔ i = Fin.last ℓ := Iff.rfl
@[simp] lemma broomGraph_adj_inr_inl (ℓ m : ℕ) (r : Fin m) (j : Fin (ℓ + 1)) :
    (broomGraph ℓ m).Adj (Sum.inr r) (Sum.inl j) ↔ j = Fin.last ℓ := Iff.rfl
@[simp] lemma broomGraph_adj_inr_inr (ℓ m : ℕ) (r₁ r₂ : Fin m) :
    ¬(broomGraph ℓ m).Adj (Sum.inr r₁) (Sum.inr r₂) := id
/-- The distinguished root vertex `Sum.inl 0` of `broomGraph ℓ m`. -/
@[expose] def broomRoot (ℓ m : ℕ) : Fin (ℓ + 1) ⊕ Fin m := Sum.inl 0
lemma broomRoot_def (ℓ m : ℕ) : broomRoot ℓ m = Sum.inl 0 := rfl

/-- Every `(ℓ, m)`-broom is a tree. -/
theorem isTree_broomGraph (ℓ m : ℕ) : (broomGraph ℓ m).IsTree := by
  have hp : ∀ k (hk : k < ℓ + 1), (broomGraph ℓ m).Reachable (Sum.inl 0) (Sum.inl ⟨k, hk⟩) :=
    fun k ↦ by induction k with
    | zero => exact fun _ ↦ Reachable.refl _
    | succ k ih => exact fun hk ↦ (ih (by omega)).trans (Adj.reachable (by simp))
  have hr : ∀ x, (broomGraph ℓ m).Reachable (Sum.inl 0) x := fun
    | Sum.inl i => hp i.val i.isLt
    | Sum.inr _ => (hp ℓ (Nat.lt_succ_self ℓ)).trans (Adj.reachable (by simp [Fin.last]))
  have hl : ∀ r : Fin m, (broomGraph ℓ m).IsBridge s(Sum.inr r, Sum.inl (Fin.last ℓ)) := fun r ↦
    isBridge_of_cut {Sum.inr r} (Set.mem_singleton _) (by simp) fun a b hab ha _ ↦ by
      rw [Set.mem_singleton_iff] at ha; subst ha
      rcases b with _ | _ <;> first | exact ⟨rfl, congrArg Sum.inl hab⟩ | exact hab.elim
  refine ⟨⟨fun x y ↦ (hr x).symm.trans (hr y)⟩, isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  rintro (i | r) (j | s) hadj <;> try exact hadj.elim
  · wlog hlt : i.val + 1 = j.val generalizing i j
    · rw [Sym2.eq_swap]; exact this j i hadj.symm (hadj.resolve_left hlt)
    refine isBridge_of_cut {x | match x with | Sum.inl k => k.val ≤ i.val | Sum.inr _ => False}
      (by simp) (by simp; omega) fun a b hab ha hb ↦ ?_
    rcases a with _ | _ <;> rcases b with _ | _ <;> simp only [Set.mem_ofPred_eq] at ha hb
    · simp only [broomGraph_adj_inl_inl] at hab
      exact ⟨congrArg Sum.inl (Fin.ext (by omega)), congrArg Sum.inl (Fin.ext (by omega))⟩
    · simp only [broomGraph_adj_inl_inr, Fin.ext_iff, Fin.val_last] at hab; omega
  · rw [show i = Fin.last ℓ from hadj, Sym2.eq_swap]; exact hl s
  · rw [show j = Fin.last ℓ from hadj]; exact hl r

/-- A graph `G` contains an **induced `(ℓ, m)`-broom rooted at `v`** if there is an induced
embedding `f : broomGraph ℓ m ↪g G` sending `Sum.inl 0` to `v`. -/
def HasRootedBroom {V : Type*} (G : SimpleGraph V) (v : V) (ℓ m : ℕ) : Prop :=
  ∃ f : broomGraph ℓ m ↪g G, f (Sum.inl 0) = v
lemma hasRootedBroom_def {V : Type*} (G : SimpleGraph V) (v : V) (ℓ m : ℕ) :
    HasRootedBroom G v ℓ m ↔ ∃ f : broomGraph ℓ m ↪g G, f (Sum.inl 0) = v := Iff.rfl
@[simp, grind =] lemma hasRootedBroom_iff {V : Type*} (G : SimpleGraph V) (v : V) (ℓ m : ℕ) :
    HasRootedBroom G v ℓ m ↔ ∃ f : broomGraph ℓ m ↪g G, f (Sum.inl 0) = v := Iff.rfl
/-- Reducing the number of leaves preserves having a rooted broom. -/
lemma HasRootedBroom.mono_leaves {V : Type*} {G : SimpleGraph V} {v : V} {ℓ m' m : ℕ}
    (h : HasRootedBroom G v ℓ m) (hm : m' ≤ m) : HasRootedBroom G v ℓ m' := by
  obtain ⟨f, hf⟩ := h
  let g : Fin (ℓ + 1) ⊕ Fin m' → Fin (ℓ + 1) ⊕ Fin m
    | Sum.inl i => Sum.inl i | Sum.inr r => Sum.inr (Fin.castLE hm r)
  have h1 : Function.Injective g := by rintro (_ | _) (_ | _) h <;> simp_all [g, Fin.castLE_inj]
  have h2 : ∀ {x y}, (broomGraph ℓ m).Adj (g x) (g y) ↔ (broomGraph ℓ m').Adj x y := by
    rintro (_ | _) (_ | _) <;> simp [g]
  exact ⟨f.comp ⟨⟨g, h1⟩, h2⟩, hf⟩
/-- A rooted broom in an induced subgraph lifts to a rooted broom in the ambient graph. -/
lemma HasRootedBroom.of_induce {V : Type*} {G : SimpleGraph V} {s : Set V} {v : s} {ℓ m : ℕ}
    (h : HasRootedBroom (G.induce s) v ℓ m) : HasRootedBroom G v.1 ℓ m :=
  let ⟨f, hf⟩ := h; ⟨(Embedding.induce s).comp f, congrArg Subtype.val hf⟩
/-- An induced-`broomGraph ℓ m`-free graph contains no rooted `(ℓ, m)`-broom. -/
lemma not_hasRootedBroom_of_isInducedSubgraphFree {V : Type*} {G : SimpleGraph V} {v : V}
    {ℓ m : ℕ} (hfree : G.IsInducedSubgraphFree (broomGraph ℓ m)) :
    ¬HasRootedBroom G v ℓ m := fun ⟨f, _⟩ ↦ hfree ⟨f⟩

/-- Gluing an induced path of length `j` from `v` to `p` (disjoint from `S` before `p` and with
no cross-edges from earlier path vertices to `S \ {p}`) onto an induced `(ℓ', m)`-broom rooted at
`p` in `G.induce S` yields an induced `(j + ℓ', m)`-broom rooted at `v` in `G`. -/
lemma HasRootedBroom.of_path_add_broom {V : Type*} {G : SimpleGraph V} {v p : V} {j ℓ' m : ℕ}
    {S : Set V} (hpS : p ∈ S) (P : pathGraph (j + 1) ↪g G) (hP0 : P 0 = v)
    (hPlast : P (Fin.last j) = p) (hdisj : ∀ i : Fin (j + 1), i ≠ Fin.last j → P i ∉ S)
    (hnoedge : ∀ i : Fin (j + 1), i ≠ Fin.last j → ∀ u ∈ S, u ≠ p → ¬G.Adj (P i) u)
    (hB : HasRootedBroom (G.induce S) ⟨p, hpS⟩ ℓ' m) : HasRootedBroom G v (j + ℓ') m := by
  classical
  obtain ⟨g, hg⟩ := hB
  let isP : Fin (j + ℓ' + 1) ⊕ Fin m → Prop | Sum.inl k => k.val < j | Sum.inr _ => False
  let toT : Fin (j + ℓ' + 1) ⊕ Fin m → Fin (ℓ' + 1) ⊕ Fin m
    | Sum.inl k => Sum.inl ⟨k.val - j, by have := k.isLt; omega⟩ | Sum.inr r => Sum.inr r
  let fn : Fin (j + ℓ' + 1) ⊕ Fin m → V
    | Sum.inl k => if _ : k.val < j then P ⟨k.val, by omega⟩ else (g (toT (Sum.inl k))).1
    | Sum.inr r => (g (Sum.inr r)).1
  have hfn_le : ∀ (k : Fin (j + ℓ' + 1)) (hk : k.val ≤ j),
      fn (Sum.inl k) = P ⟨k.val, by omega⟩ := fun k hk ↦ by
    by_cases hlt : k.val < j; · simp [fn, hlt]
    · simp only [fn, toT, hlt, ↓reduceDIte]
      rw [show (⟨k.val - j, by have := k.isLt; omega⟩ : Fin (ℓ' + 1)) = 0 from
        Fin.ext (by simp; omega), hg,
        show (⟨k.val, by omega⟩ : Fin (j + 1)) = Fin.last j from Fin.ext (by simp; omega), hPlast]
  have hfn_g : ∀ x, ¬isP x → fn x = (g (toT x)).1 := fun
    | Sum.inl _, h => by simp [fn, show ¬_ < j from h] | Sum.inr _, _ => rfl
  have hne : ∀ {k : Fin (j + ℓ' + 1)} (hk : k.val < j),
      (⟨k.val, by omega⟩ : Fin (j + 1)) ≠ Fin.last j :=
    fun hk h ↦ by have := congrArg Fin.val h; simp at this; omega
  have hnotS : ∀ {k : Fin (j + ℓ' + 1)} (hk : k.val < j) {x}, ¬isP x → fn (Sum.inl k) ≠ fn x :=
    fun {k} hk {x} hx heq ↦ by
      rw [hfn_g x hx] at heq; simp only [fn, hk, ↓reduceDIte] at heq
      exact hdisj ⟨k.val, by omega⟩ (hne hk) (heq ▸ (g _).2)
  have hcross : ∀ {k : Fin (j + ℓ' + 1)} (hk : k.val < j) {x}, ¬isP x →
      (G.Adj (fn (Sum.inl k)) (fn x) ↔ (broomGraph (j + ℓ') m).Adj (Sum.inl k) x) :=
    fun {k} hk {x} hx ↦ by
      by_cases h0 : toT x = Sum.inl 0
      · rcases x with k₂ | _; swap; · simp [toT] at h0
        have hk2 : k₂.val = j := by
          have := congrArg Fin.val (Sum.inl.inj h0); simp [isP] at hx this; omega
        rw [hfn_le k hk.le, hfn_le k₂ hk2.le, P.map_rel_iff, pathGraph_adj, broomGraph_adj_inl_inl]
      · have hno : ¬G.Adj (fn (Sum.inl k)) (fn x) := by
          rw [hfn_g x hx]; simp only [fn, hk, ↓reduceDIte]
          exact hnoedge ⟨k.val, by omega⟩ (hne hk) _ (g _).2 fun h ↦
            h0 (g.injective (Subtype.ext (h.trans (congrArg Subtype.val hg).symm)))
        simp only [hno, false_iff]; rcases x with k₂ | _
        · simp only [isP] at hx; simp only [broomGraph_adj_inl_inl]
          have : j < k₂.val := by by_contra; exact h0 (congrArg Sum.inl (Fin.ext (by simp; omega)))
          omega
        · simp only [broomGraph_adj_inl_inr, Fin.ext_iff, Fin.val_last]; omega
  refine ⟨⟨⟨fn, fun x₁ x₂ heq ↦ ?_⟩, fun {x₁ x₂} ↦ ?_⟩,
    by change fn (Sum.inl 0) = v; simpa [hP0] using hfn_le 0 (Nat.zero_le j)⟩
  · by_cases h1 : isP x₁ <;> by_cases h2 : isP x₂
    · rcases x₁ with k₁ | _; swap; · exact h1.elim
      rcases x₂ with k₂ | _; swap; · exact h2.elim
      have hk1 : k₁.val < j := h1; have hk2 : k₂.val < j := h2
      have hv := congrArg Fin.val (P.injective (by simpa [fn, hk1, hk2] using heq :
        P ⟨k₁.val, by omega⟩ = P ⟨k₂.val, by omega⟩))
      exact congrArg Sum.inl (Fin.ext hv)
    · rcases x₁ with _ | _ <;> first | exact (hnotS h1 h2 heq).elim | exact h1.elim
    · rcases x₂ with _ | _ <;> first | exact (hnotS h2 h1 heq.symm).elim | exact h2.elim
    · rw [hfn_g x₁ h1, hfn_g x₂ h2] at heq; have ht := g.injective (Subtype.ext heq)
      rcases x₁ with k₁ | _ <;> rcases x₂ with k₂ | _ <;> simp only [isP, toT] at h1 h2 ht
      · have hv := congrArg Fin.val (Sum.inl.inj ht)
        exact congrArg Sum.inl (Fin.ext (by simp at hv; omega))
      · exact absurd ht (by simp)
      · exact absurd ht (by simp)
      · exact congrArg Sum.inr (Sum.inr.inj ht)
  · change G.Adj (fn x₁) (fn x₂) ↔ (broomGraph (j + ℓ') m).Adj x₁ x₂
    by_cases h1 : isP x₁ <;> by_cases h2 : isP x₂
    · rcases x₁ with k₁ | _; swap; · exact h1.elim
      rcases x₂ with k₂ | _; swap; · exact h2.elim
      rw [hfn_le k₁ (le_of_lt h1), hfn_le k₂ (le_of_lt h2), P.map_rel_iff, pathGraph_adj,
        broomGraph_adj_inl_inl]
    · rcases x₁ with _ | _ <;> first | exact hcross h1 h2 | exact h1.elim
    · rcases x₂ with _ | _ <;>
        first | (rw [adj_comm, (broomGraph _ _).adj_comm]; exact hcross h2 h1) | exact h2.elim
    · rw [hfn_g x₁ h1, hfn_g x₂ h2]; change (G.induce S).Adj _ _ ↔ _; rw [g.map_rel_iff]
      rcases x₁ with _ | _ <;> rcases x₂ with _ | _ <;>
        simp only [isP, toT, broomGraph_adj_inl_inl, broomGraph_adj_inl_inr,
          broomGraph_adj_inr_inl, broomGraph_adj_inr_inr, Fin.ext_iff, Fin.val_last] at h1 h2 ⊢ <;>
        omega

/-- The **multibroom** graph obtained from `b` vertex-disjoint brooms of lengths `ℓ i` and leaf
counts `m i` (`i : Fin b`) by identifying their roots into `none`. -/
def multibroomGraph {b : ℕ} (ℓ m : Fin b → ℕ) :
    SimpleGraph (Option (Σ i : Fin b, Fin (ℓ i) ⊕ Fin (m i))) where
  Adj
    | none, some ⟨_, Sum.inl j⟩ | some ⟨_, Sum.inl j⟩, none => j.val = 0
    | some ⟨i₁, Sum.inl j₁⟩, some ⟨i₂, Sum.inl j₂⟩ =>
        i₁ = i₂ ∧ (j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val)
    | some ⟨i₁, Sum.inl j⟩, some ⟨i₂, Sum.inr _⟩ => i₁ = i₂ ∧ j.val + 1 = ℓ i₁
    | some ⟨i₁, Sum.inr _⟩, some ⟨i₂, Sum.inl j⟩ => i₁ = i₂ ∧ j.val + 1 = ℓ i₂
    | _, _ => False
  symm := ⟨by rintro (_ | ⟨_, _ | _⟩) (_ | ⟨_, _ | _⟩) h <;>
    first | exact h | (obtain ⟨rfl, h⟩ := h; simp_all [or_comm])⟩
  loopless := ⟨by rintro (_ | ⟨_, _ | _⟩) h <;> simp at h⟩
lemma multibroomGraph_adj_none_none {b : ℕ} (ℓ m : Fin b → ℕ) :
    ¬(multibroomGraph ℓ m).Adj none none := id
@[simp] lemma multibroomGraph_adj_none_some_inl {b : ℕ} (ℓ m : Fin b → ℕ) (i : Fin b)
    (j : Fin (ℓ i)) : (multibroomGraph ℓ m).Adj none (some ⟨i, Sum.inl j⟩) ↔ j.val = 0 := Iff.rfl
@[simp] lemma multibroomGraph_adj_some_inl_none {b : ℕ} (ℓ m : Fin b → ℕ) (i : Fin b)
    (j : Fin (ℓ i)) : (multibroomGraph ℓ m).Adj (some ⟨i, Sum.inl j⟩) none ↔ j.val = 0 := Iff.rfl
@[simp] lemma multibroomGraph_adj_none_some_inr {b : ℕ} (ℓ m : Fin b → ℕ) (i : Fin b)
    (r : Fin (m i)) : ¬(multibroomGraph ℓ m).Adj none (some ⟨i, Sum.inr r⟩) := id
@[simp] lemma multibroomGraph_adj_some_inr_none {b : ℕ} (ℓ m : Fin b → ℕ) (i : Fin b)
    (r : Fin (m i)) : ¬(multibroomGraph ℓ m).Adj (some ⟨i, Sum.inr r⟩) none := id
@[simp] lemma multibroomGraph_adj_some_inl_inl {b : ℕ} (ℓ m : Fin b → ℕ) (i₁ i₂ : Fin b)
    (j₁ : Fin (ℓ i₁)) (j₂ : Fin (ℓ i₂)) :
    (multibroomGraph ℓ m).Adj (some ⟨i₁, Sum.inl j₁⟩) (some ⟨i₂, Sum.inl j₂⟩) ↔
      i₁ = i₂ ∧ (j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val) := Iff.rfl
@[simp] lemma multibroomGraph_adj_some_inl_inr {b : ℕ} (ℓ m : Fin b → ℕ) (i₁ i₂ : Fin b)
    (j : Fin (ℓ i₁)) (r : Fin (m i₂)) :
    (multibroomGraph ℓ m).Adj (some ⟨i₁, Sum.inl j⟩) (some ⟨i₂, Sum.inr r⟩) ↔
      i₁ = i₂ ∧ j.val + 1 = ℓ i₁ := Iff.rfl
@[simp] lemma multibroomGraph_adj_some_inr_inl {b : ℕ} (ℓ m : Fin b → ℕ) (i₁ i₂ : Fin b)
    (r : Fin (m i₁)) (j : Fin (ℓ i₂)) :
    (multibroomGraph ℓ m).Adj (some ⟨i₁, Sum.inr r⟩) (some ⟨i₂, Sum.inl j⟩) ↔
      i₁ = i₂ ∧ j.val + 1 = ℓ i₂ := Iff.rfl
@[simp] lemma multibroomGraph_adj_some_inr_inr {b : ℕ} (ℓ m : Fin b → ℕ) (i₁ i₂ : Fin b)
    (r₁ : Fin (m i₁)) (r₂ : Fin (m i₂)) :
    ¬(multibroomGraph ℓ m).Adj (some ⟨i₁, Sum.inr r₁⟩) (some ⟨i₂, Sum.inr r₂⟩) := id

/-- Every multibroom with positive branch lengths `1 ≤ ℓ i` is a tree. -/
theorem isTree_multibroomGraph {b : ℕ} {ℓ m : Fin b → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) :
    (multibroomGraph ℓ m).IsTree := by
  have hp : ∀ (i : Fin b) k (hk : k < ℓ i),
      (multibroomGraph ℓ m).Reachable none (some ⟨i, Sum.inl ⟨k, hk⟩⟩) := fun i k ↦ by
    induction k with
    | zero => exact fun _ ↦ Adj.reachable (by simp)
    | succ k ih => exact fun hk ↦ (ih (by omega)).trans (Adj.reachable (by simp))
  have hr : ∀ x, (multibroomGraph ℓ m).Reachable none x := fun
    | none => Reachable.refl _ | some ⟨i, Sum.inl j⟩ => hp i j.val j.isLt
    | some ⟨i, Sum.inr _⟩ =>
        have := hℓ i; (hp i (ℓ i - 1) (by omega)).trans (Adj.reachable (by simp; omega))
  have hrb : ∀ (i : Fin b) (j : Fin (ℓ i)), j.val = 0 →
      (multibroomGraph ℓ m).IsBridge s(some ⟨i, Sum.inl j⟩, none) := fun i j hj ↦
    isBridge_of_cut {x | match x with | some ⟨i', _⟩ => i' = i | none => False} rfl (by simp)
      fun a b hab ha hb ↦ by
        rcases a with _ | ⟨ia, ja | _⟩ <;> rcases b with _ | ⟨_, _ | _⟩ <;>
          (try exact ha.elim) <;> (try exact hab.elim) <;> try exact (hb (hab.1.symm.trans ha)).elim
        obtain rfl : ia = i := ha; exact ⟨by rw [show ja = j from Fin.ext (hab.trans hj.symm)], rfl⟩
  have hlb : ∀ (i : Fin b) (r : Fin (m i)) (j : Fin (ℓ i)), j.val + 1 = ℓ i →
      (multibroomGraph ℓ m).IsBridge s(some ⟨i, Sum.inr r⟩, some ⟨i, Sum.inl j⟩) := fun i r j hj ↦
    isBridge_of_cut {some ⟨i, Sum.inr r⟩} (Set.mem_singleton _) (by simp) fun a b hab ha _ ↦ by
      rw [Set.mem_singleton_iff] at ha; subst ha
      rcases b with _ | ⟨_, jb | _⟩ <;> first | exact hab.elim | obtain ⟨rfl, _⟩ := hab
      exact ⟨rfl, by rw [show jb = j from Fin.ext (by omega)]⟩
  refine ⟨⟨fun x y ↦ (hr x).symm.trans (hr y)⟩, isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  rintro (_ | ⟨i₁, j₁ | r₁⟩) (_ | ⟨i₂, j₂ | r₂⟩) hadj <;> try exact hadj.elim
  · rw [Sym2.eq_swap]; exact hrb i₂ j₂ hadj
  · exact hrb i₁ j₁ hadj
  · obtain ⟨rfl, hadj⟩ := hadj
    wlog hlt : j₁.val + 1 = j₂.val generalizing j₁ j₂
    · rw [Sym2.eq_swap]; exact this j₂ j₁ hadj.symm (hadj.resolve_left hlt)
    rw [Sym2.eq_swap]
    refine isBridge_of_cut {x | match x with
      | some ⟨i, Sum.inl k⟩ => i = i₁ ∧ j₂.val ≤ k.val
      | some ⟨i, Sum.inr _⟩ => i = i₁ | none => False} (by simp) (by simp; omega) ?_
    rintro (_ | ⟨ia, ja | _⟩) (_ | ⟨_, jb | _⟩) hab ha hb <;>
      (try exact ha.elim) <;> (try exact hab.elim) <;> try exact (hb (hab.1.symm.trans ha.1)).elim
    · obtain ⟨-, _⟩ := ha; simp only [multibroomGraph_adj_some_inl_none] at hab; omega
    · obtain ⟨rfl, _⟩ := ha; obtain ⟨rfl, _⟩ := hab
      have : jb.val < j₂.val := by by_contra; exact hb ⟨rfl, by omega⟩
      exact ⟨by rw [show ja = j₂ from Fin.ext (by omega)],
        by rw [show jb = j₁ from Fin.ext (by omega)]⟩
    · obtain rfl : ia = i₁ := ha; obtain ⟨rfl, _⟩ := hab; have := j₂.isLt
      exact (hb ⟨rfl, by omega⟩).elim
  · obtain ⟨rfl, hlast⟩ := hadj; rw [Sym2.eq_swap]; exact hlb i₁ r₂ j₁ hlast
  · obtain ⟨rfl, hlast⟩ := hadj; exact hlb i₁ r₁ j₂ hlast

/-- A graph `T` is a **multibroom** if it is isomorphic to `multibroomGraph ℓ m` for some `b ≥ 1`
and branch lengths `ℓ i ≥ 1`. -/
def IsMultibroom {W : Type*} (T : SimpleGraph W) : Prop :=
  ∃ (b : ℕ) (ℓ m : Fin b → ℕ), 1 ≤ b ∧ (∀ i, 1 ≤ ℓ i) ∧ Nonempty (T ≃g multibroomGraph ℓ m)
lemma isMultibroom_def {W : Type*} (T : SimpleGraph W) : IsMultibroom T ↔
    ∃ (b : ℕ) (ℓ m : Fin b → ℕ), 1 ≤ b ∧ (∀ i, 1 ≤ ℓ i) ∧ Nonempty (T ≃g multibroomGraph ℓ m) :=
  Iff.rfl
@[simp, grind =] lemma isMultibroom_iff {W : Type*} (T : SimpleGraph W) : IsMultibroom T ↔
    ∃ (b : ℕ) (ℓ m : Fin b → ℕ), 1 ≤ b ∧ (∀ i, 1 ≤ ℓ i) ∧ Nonempty (T ≃g multibroomGraph ℓ m) :=
  Iff.rfl
/-- Every multibroom is a tree. -/
lemma IsMultibroom.isTree {W : Type*} {T : SimpleGraph W} (h : IsMultibroom T) : T.IsTree :=
  let ⟨_, _, _, _, hℓ, ⟨e⟩⟩ := h; e.isTree_iff.mpr (isTree_multibroomGraph hℓ)

/-- Every `(ℓ, m)`-broom with `1 ≤ ℓ` is a multibroom. -/
lemma isMultibroom_broomGraph {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) : IsMultibroom (broomGraph ℓ m) := by
  refine ⟨1, fun _ ↦ ℓ, fun _ ↦ m, le_rfl, fun _ ↦ hℓ, ⟨?_⟩⟩
  let toF : Fin (ℓ + 1) ⊕ Fin m → Option (Σ _ : Fin 1, Fin ℓ ⊕ Fin m)
    | Sum.inl ⟨0, _⟩ => none | Sum.inl ⟨k + 1, hk⟩ => some ⟨0, Sum.inl ⟨k, by omega⟩⟩
    | Sum.inr r => some ⟨0, Sum.inr r⟩
  let invF : Option (Σ _ : Fin 1, Fin ℓ ⊕ Fin m) → Fin (ℓ + 1) ⊕ Fin m
    | none => Sum.inl 0 | some ⟨_, Sum.inl j⟩ => Sum.inl ⟨j.val + 1, by omega⟩
    | some ⟨_, Sum.inr r⟩ => Sum.inr r
  refine ⟨⟨toF, invF, fun | Sum.inl ⟨0, _⟩ => rfl | Sum.inl ⟨_ + 1, _⟩ => rfl | Sum.inr _ => rfl,
    fun x ↦ by rcases x with _ | ⟨i, _ | _⟩; · rfl
               all_goals simp only [invF, toF, Fin.eq_zero i]⟩, fun {x y} ↦ ?_⟩
  change (multibroomGraph (fun _ : Fin 1 ↦ ℓ) (fun _ ↦ m)).Adj (toF x) (toF y) ↔ _
  rcases x with (⟨_ | _, _⟩ | _) <;> rcases y with (⟨_ | _, _⟩ | _) <;>
    simp only [toF, multibroomGraph_adj_none_none, multibroomGraph_adj_none_some_inl,
      multibroomGraph_adj_some_inl_none, multibroomGraph_adj_none_some_inr,
      multibroomGraph_adj_some_inr_none, multibroomGraph_adj_some_inl_inl,
      multibroomGraph_adj_some_inl_inr, multibroomGraph_adj_some_inr_inl,
      multibroomGraph_adj_some_inr_inr, broomGraph_adj_inl_inl, broomGraph_adj_inl_inr,
      broomGraph_adj_inr_inl, broomGraph_adj_inr_inr, Fin.ext_iff, Fin.val_last, true_and] <;>
    first | exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩ | exact ⟨fun h ↦ h.elim, fun h ↦ by omega⟩

/-- Being a multibroom is invariant under graph isomorphism. -/
lemma Iso.isMultibroom_iff {W₁ W₂ : Type*} {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂}
    (e : T₁ ≃g T₂) : IsMultibroom T₁ ↔ IsMultibroom T₂ :=
  ⟨fun ⟨b, ℓ, m, hb, hℓ, ⟨f⟩⟩ ↦ ⟨b, ℓ, m, hb, hℓ, ⟨e.symm.trans f⟩⟩,
   fun ⟨b, ℓ, m, hb, hℓ, ⟨f⟩⟩ ↦ ⟨b, ℓ, m, hb, hℓ, ⟨e.trans f⟩⟩⟩
/-- Positive witness: `pathGraph 3` is a multibroom (isomorphic to `broomGraph 2 0`). -/
theorem isMultibroom_pathGraph_three : IsMultibroom (pathGraph 3) :=
  (Iso.isMultibroom_iff (⟨⟨Sum.inl, fun | Sum.inl i => i | Sum.inr r => r.elim0, fun _ ↦ rfl,
    fun | Sum.inl _ => rfl | Sum.inr r => r.elim0⟩,
    fun {_ _} ↦ by simp [pathGraph_adj]⟩ : pathGraph 3 ≃g broomGraph 2 0)).mpr
    (isMultibroom_broomGraph (by omega))
/-- Negative witness: `cycleGraph 3` is not a multibroom (it is not acyclic). -/
theorem not_isMultibroom_cycleGraph_three : ¬IsMultibroom (cycleGraph 3) := fun h ↦
  (isAcyclic_iff_free_cycleGraph.mp h.isTree.isAcyclic 3 le_rfl) ⟨Copy.id _⟩

/-- An 8-vertex tree (`P_6` on `0-1-2-3-4-5` plus leaf `6` at `2` and leaf `7` at `3`) that is
not a multibroom. -/
def nonMultibroomTree : SimpleGraph (Fin 8) where
  Adj u v := (u.val + 1 = v.val ∧ v.val ≤ 5) ∨ (v.val + 1 = u.val ∧ u.val ≤ 5) ∨
    (u = 2 ∧ v = 6) ∨ (u = 6 ∧ v = 2) ∨ (u = 3 ∧ v = 7) ∨ (u = 7 ∧ v = 3)
  symm := ⟨by decide⟩; loopless := ⟨by decide⟩
private instance instDecidableRelNonMultibroomTree : DecidableRel nonMultibroomTree.Adj :=
  fun _ _ ↦ by dsimp [nonMultibroomTree]; infer_instance

/-- `nonMultibroomTree` is a tree. -/
theorem isTree_nonMultibroomTree : nonMultibroomTree.IsTree := by
  have r01 : nonMultibroomTree.Reachable 0 1 := Adj.reachable (by decide)
  have r02 := r01.trans (Adj.reachable (by decide : nonMultibroomTree.Adj 1 2))
  have r03 := r02.trans (Adj.reachable (by decide : nonMultibroomTree.Adj 2 3))
  have r04 := r03.trans (Adj.reachable (by decide : nonMultibroomTree.Adj 3 4))
  have hreach : ∀ v : Fin 8, nonMultibroomTree.Reachable 0 v := fun v ↦ by
    fin_cases v; exacts [Reachable.refl 0, r01, r02, r03, r04,
      r04.trans (Adj.reachable (by decide)), r02.trans (Adj.reachable (by decide)),
      r03.trans (Adj.reachable (by decide))]
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  exact ⟨⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩,
    by change nonMultibroomTree.edgeFinset.card + 1 = 8; decide⟩

private lemma multibroomGraph_eq_none_of_deep_branch {b : ℕ} {ℓ m : Fin b → ℕ}
    {x a₁ a₂ a₃ w₁ w₂ : Option (Σ i : Fin b, Fin (ℓ i) ⊕ Fin (m i))}
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
    (hxa1 : (multibroomGraph ℓ m).Adj x a₁) (hxa2 : (multibroomGraph ℓ m).Adj x a₂)
    (hxa3 : (multibroomGraph ℓ m).Adj x a₃) (ha1w : (multibroomGraph ℓ m).Adj a₁ w₁)
    (hw1 : w₁ ≠ x) (ha2w : (multibroomGraph ℓ m).Adj a₂ w₂) (hw2 : w₂ ≠ x) : x = none := by
  rcases x with _ | ⟨i, j | _⟩; · rfl
  · let L : Option (Σ i : Fin b, Fin (ℓ i) ⊕ Fin (m i)) :=
      if _ : 0 < j.val then some ⟨i, Sum.inl ⟨j.val - 1, by omega⟩⟩ else none
    by_cases hlast : j.val + 1 = ℓ i
    · have hnl : ∀ u w, (multibroomGraph ℓ m).Adj (some ⟨i, Sum.inl j⟩) u →
          (multibroomGraph ℓ m).Adj u w → w ≠ some ⟨i, Sum.inl j⟩ → u = L := by
        rintro (_ | ⟨_, ju | _⟩) w hxu huw hw
        · simp [L, show j.val = 0 from hxu]
        · obtain ⟨rfl, _⟩ := hxu; have := ju.isLt; have hp : 0 < j.val := by omega
          simp only [L, hp, ↓reduceDIte]
          rw [show ju = ⟨j.val - 1, by omega⟩ from Fin.ext (by simp; omega)]
        · obtain ⟨rfl, _⟩ := hxu
          rcases w with _ | ⟨_, jw | _⟩ <;> first | exact huw.elim | obtain ⟨rfl, _⟩ := huw
          exact (hw (by rw [show jw = j from Fin.ext (by omega)])).elim
      exact absurd ((hnl a₁ w₁ hxa1 ha1w hw1).trans (hnl a₂ w₂ hxa2 ha2w hw2).symm) ha12
    · let R : Option (Σ i : Fin b, Fin (ℓ i) ⊕ Fin (m i)) :=
        some ⟨i, Sum.inl ⟨j.val + 1, by omega⟩⟩
      have hnb : ∀ a, (multibroomGraph ℓ m).Adj (some ⟨i, Sum.inl j⟩) a → a = L ∨ a = R := by
        rintro (_ | ⟨_, ja | _⟩) hxa
        · exact Or.inl (by simp [L, show j.val = 0 from hxa])
        · obtain ⟨rfl, h1 | h2⟩ := hxa
          · exact Or.inr (by rw [show ja = ⟨j.val + 1, by omega⟩ from Fin.ext (by simp; omega)])
          · have hp : 0 < j.val := by omega
            exact Or.inl (by simp only [L, hp, ↓reduceDIte]
                             rw [show ja = ⟨j.val - 1, by omega⟩ from Fin.ext (by simp; omega)])
        · exact (hlast hxa.2).elim
      rcases hnb a₁ hxa1 with rfl | rfl <;> rcases hnb a₂ hxa2 with rfl | rfl <;>
        rcases hnb a₃ hxa3 with rfl | rfl <;>
        first | exact absurd rfl ha12 | exact absurd rfl ha13 | exact absurd rfl ha23
  · rcases a₁ with _ | ⟨_, ja1 | _⟩ <;> rcases a₂ with _ | ⟨_, ja2 | _⟩ <;>
      first | exact hxa1.elim | exact hxa2.elim | (obtain ⟨rfl, _⟩ := hxa1; obtain ⟨rfl, _⟩ := hxa2)
    exact absurd (by rw [show ja1 = ja2 from Fin.ext (by omega)]) ha12

/-- Negative witness: `nonMultibroomTree` is a tree that is not a multibroom. -/
theorem not_isMultibroom_nonMultibroomTree : ¬IsMultibroom nonMultibroomTree := by
  rintro ⟨_, _, _, _, _, ⟨e⟩⟩
  have hr : ∀ v a₁ a₂ a₃ w₁ w₂ : Fin 8,
      (a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧ w₁ ≠ v ∧ w₂ ≠ v ∧ nonMultibroomTree.Adj v a₁ ∧
        nonMultibroomTree.Adj v a₂ ∧ nonMultibroomTree.Adj v a₃ ∧
        nonMultibroomTree.Adj a₁ w₁ ∧ nonMultibroomTree.Adj a₂ w₂) → e v = none :=
    fun _ _ _ _ _ _ ⟨h12, h13, h23, hw1, hw2, ha1, ha2, ha3, hw1a, hw2a⟩ ↦
      multibroomGraph_eq_none_of_deep_branch (e.injective.ne h12) (e.injective.ne h13)
        (e.injective.ne h23) (e.map_rel_iff.mpr ha1) (e.map_rel_iff.mpr ha2)
        (e.map_rel_iff.mpr ha3) (e.map_rel_iff.mpr hw1a) (e.injective.ne hw1)
        (e.map_rel_iff.mpr hw2a) (e.injective.ne hw2)
  exact absurd (e.injective ((hr 2 1 3 6 0 4 (by decide)).trans
    (hr 3 2 4 7 1 5 (by decide)).symm)) (by decide)

end BroomsAndMultibrooms

/-! ### 2. Weightings and Maximum Weighted Degree -/
section WeightedDegree
open Finset

/-- The **maximum weighted degree** $\Delta(G, w) = \max_{v \in V(G)} w(N_G(v))$ of a finite
weighted graph `(G, w)` (`0` on the empty graph). -/
@[expose] noncomputable def maxWeightedDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ) : ℝ :=
  if h : (univ : Finset V).Nonempty then univ.sup' h (fun v ↦ ∑ u ∈ G.neighborFinset v, w u) else 0
lemma maxWeightedDegree_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) : maxWeightedDegree G w = if h : (Finset.univ : Finset V).Nonempty then
      Finset.univ.sup' h (fun v ↦ ∑ u ∈ G.neighborFinset v, w u) else 0 := rfl
/-- Every vertex's neighborhood weight is at most `maxWeightedDegree G w`. -/
lemma sum_neighborFinset_le_maxWeightedDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ) (v : V) :
    ∑ u ∈ G.neighborFinset v, w u ≤ maxWeightedDegree G w := by
  have hne : (univ : Finset V).Nonempty := ⟨v, mem_univ v⟩
  simp only [maxWeightedDegree_def, hne, ↓reduceDIte]
  exact le_sup' (fun x ↦ ∑ u ∈ G.neighborFinset x, w u) (mem_univ v)
/-- On a nonempty finite graph, `maxWeightedDegree G w` is attained at some vertex. -/
lemma exists_eq_maxWeightedDegree {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ) :
    ∃ v : V, ∑ u ∈ G.neighborFinset v, w u = maxWeightedDegree G w := by
  obtain ⟨v, -, hv⟩ := exists_mem_eq_sup' univ_nonempty (fun x ↦ ∑ u ∈ G.neighborFinset x, w u)
  exact ⟨v, by simp only [maxWeightedDegree_def, univ_nonempty, ↓reduceDIte, hv]⟩
/-- For a nonnegative weighting, `maxWeightedDegree G w` is nonnegative. -/
lemma maxWeightedDegree_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) : 0 ≤ maxWeightedDegree G w := by
  by_cases hne : (univ : Finset V).Nonempty
  · exact (sum_nonneg fun u _ ↦ hw u).trans (sum_neighborFinset_le_maxWeightedDegree G w hne.choose)
  · simp [maxWeightedDegree_def, hne]

end WeightedDegree

/-! ### 3. Degeneracy and Relative Degeneracy -/
section Degeneracy
open Finset

/-- Every finite `d`-subgraph-degenerate graph with a real weighting `w` has an independent set of
weight at least `w(V) / (d + 1)`. -/
theorem exists_weighted_indepSet_of_isSubgraphDegenerate {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} (h : G.IsSubgraphDegenerate d) (w : V → ℝ) :
    ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ (∑ v : V, w v) / ((d : ℝ) + 1) ≤ ∑ v ∈ S, w v := by
  classical
  obtain ⟨c⟩ := h.colorable_of_finite
  obtain ⟨i, -, himax⟩ := exists_max_image (univ : Finset (Fin (d + 1)))
    (fun j ↦ ∑ v ∈ univ.filter (fun v ↦ c v = j), w v) ⟨0, mem_univ 0⟩
  refine ⟨univ.filter (fun v ↦ c v = i), fun u hu v hv _ hadj ↦ by
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
      exact c.valid hadj (hu.trans hv.symm), ?_⟩
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 1),
    (sum_fiberwise_of_maps_to (g := c) (fun _ _ ↦ mem_univ _) w).symm]
  exact (sum_le_sum fun j _ ↦ himax j (mem_univ j)).trans_eq (by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, mul_comm])

/-- A subset `X ⊆ V(G)` is **`d`-degenerate in `G`** (relatively `d`-degenerate) if `X` can be
ordered `x_0, ..., x_{n-1}` so that each `x_i` has at most `d` neighbors in
`{x_{i+1}, ..., x_{n-1}} ∪ (V(G) \ X)`. -/
def IsRelDegenerate {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Finset V) (d : ℕ) : Prop :=
  let _ := Classical.decRel G.Adj; let _ := Classical.decEq V
  ∃ e : Fin X.card ≃ X, ∀ i : Fin X.card, (univ.filter (fun u : V ↦
    G.Adj (e i).1 u ∧ (u ∉ X ∨ ∃ j : Fin X.card, i < j ∧ (e j).1 = u))).card ≤ d
lemma isRelDegenerate_def {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Finset V) (d : ℕ) :
    IsRelDegenerate G X d ↔ let _ := Classical.decRel G.Adj; let _ := Classical.decEq V
      ∃ e : Fin X.card ≃ X, ∀ i : Fin X.card, (univ.filter (fun u : V ↦
        G.Adj (e i).1 u ∧ (u ∉ X ∨ ∃ j : Fin X.card, i < j ∧ (e j).1 = u))).card ≤ d := Iff.rfl
/-- The empty subset is relatively `d`-degenerate in any finite graph. -/
lemma isRelDegenerate_empty {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    IsRelDegenerate G ∅ d := by
  classical
  have : IsEmpty ((∅ : Finset V) : Type _) := ⟨fun x ↦ notMem_empty x.1 x.2⟩
  have : IsEmpty (Fin (∅ : Finset V).card) := by simp
  exact ⟨Equiv.equivOfIsEmpty _ _, fun i ↦ (IsEmpty.false i).elim⟩
/-- Relative degeneracy is monotone in the degree bound `d`. -/
lemma isRelDegenerate_mono_d {V : Type*} [Fintype V] {G : SimpleGraph V} {X : Finset V}
    {d₁ d₂ : ℕ} (h : IsRelDegenerate G X d₁) (hle : d₁ ≤ d₂) : IsRelDegenerate G X d₂ :=
  let ⟨e, he⟩ := h; ⟨e, fun i ↦ (he i).trans hle⟩

/-- If no vertex of `X` has any neighbor in `G`, then `X` is relatively `0`-degenerate in `G`. -/
lemma isRelDegenerate_zero_of_forall_not_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    {X : Finset V} (h : ∀ x ∈ X, ∀ y : V, ¬G.Adj x y) : IsRelDegenerate G X 0 := by
  classical
  exact ⟨X.equivFin.symm, fun i ↦ Nat.le_zero.mpr (card_eq_zero.mpr
    (filter_eq_empty_iff.mpr fun w _ hw ↦ h _ (X.equivFin.symm i).2 w hw.1))⟩

private noncomputable abbrev preVal {V : Type*} (s : Set V) (X : Finset V) : Finset s :=
  X.preimage Subtype.val Subtype.val_injective.injOn

private lemma card_preimage_val {V : Type*} {s : Set V} {X : Finset V} (hXs : (X : Set V) ⊆ s) :
    (preVal s X).card = X.card :=
  card_bij (fun x _ ↦ x.1) (fun _ hx ↦ mem_preimage.mp hx)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ⟨⟨x, hXs hx⟩, mem_preimage.mpr hx, rfl⟩)

/-- Relative degeneracy is invariant under graph isomorphisms preserving the distinguished vertex
subset. -/
lemma isRelDegenerate_of_iso {A B : Type*} [Fintype A] [Fintype B]
    {G₁ : SimpleGraph A} {G₂ : SimpleGraph B} (iso : G₁ ≃g G₂) {XA : Finset A} {XB : Finset B}
    {d : ℕ} (hX : ∀ a, a ∈ XA ↔ iso a ∈ XB) (h : IsRelDegenerate G₁ XA d) :
    IsRelDegenerate G₂ XB d := by
  classical
  obtain ⟨e₁, he₁⟩ := h
  have hcard : XB.card = XA.card := card_bij (fun w _ ↦ iso.symm w)
    (fun w hw ↦ (hX _).mpr (by simp [hw])) (fun _ _ _ _ h ↦ iso.symm.injective h)
    (fun v hv ↦ ⟨iso v, (hX v).mp hv, iso.symm_apply_apply v⟩)
  let eX : XA ≃ XB := ⟨fun x ↦ ⟨iso x.1, (hX x.1).mp x.2⟩,
    fun y ↦ ⟨iso.symm y.1, (hX _).mpr (by simp [y.2])⟩,
    fun x ↦ Subtype.ext (iso.symm_apply_apply x.1), fun y ↦ Subtype.ext (iso.apply_symm_apply y.1)⟩
  refine ⟨(finCongr hcard).trans (e₁.trans eX), fun i ↦ (card_le_card_of_injOn iso.symm ?_
    (fun _ _ _ _ h ↦ iso.symm.injective h)).trans (he₁ (finCongr hcard i))⟩
  intro u hu; simp only [mem_coe, mem_filter, mem_univ, true_and] at hu ⊢
  exact ⟨by simpa [eX] using iso.symm.map_rel_iff.mpr hu.1, hu.2.elim
    (fun huX ↦ Or.inl fun hm ↦ huX (by simpa using (hX (iso.symm u)).mp hm))
    (fun ⟨j, hij, hju⟩ ↦ Or.inr ⟨finCongr hcard j, hij, (iso.symm_apply_eq.mpr hju.symm).symm⟩)⟩

/-- If `X` is relatively `d`-degenerate in `G`, then `G[X]` is `d`-subgraph-degenerate. -/
theorem isRelDegenerate_isSubgraphDegenerate_induce {V : Type*} [Fintype V] {G : SimpleGraph V}
    {X : Finset V} {d : ℕ} (h : IsRelDegenerate G X d) :
    (G.induce (X : Set V)).IsSubgraphDegenerate d := by
  classical
  rw [SimpleGraph.isSubgraphDegenerate_iff_forall_induce]
  obtain ⟨e, he⟩ := h
  intro S hS
  let I := S.image e.symm
  let i₀ := I.min' (hS.image e.symm)
  obtain ⟨v, hvS, hv_eq⟩ := mem_image.mp (min'_mem I (hS.image e.symm))
  have hv_eq' : e i₀ = v := by dsimp only [i₀]; rw [← hv_eq, Equiv.apply_symm_apply]
  refine ⟨⟨v, hvS⟩, ?_⟩
  rw [← card_neighborFinset_eq_degree]
  refine (card_le_card_of_injOn (fun w ↦ w.1.1) ?_
    fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h)).trans (he i₀)
  intro w hw
  rw [mem_coe, mem_neighborFinset] at hw
  simp only [mem_coe, mem_filter, mem_univ, true_and]
  exact ⟨hv_eq'.symm ▸ hw, Or.inr ⟨e.symm w.1, lt_of_le_of_ne
    (min'_le I (e.symm w.1) (mem_image_of_mem e.symm w.2))
    (fun heq ↦ hw.ne (Subtype.ext (hv_eq'.symm.trans (by rw [heq, Equiv.apply_symm_apply])))),
    by simp⟩⟩

private lemma card_filter_le_subtype {V : Type*} [Fintype V] {s : Set V} [Fintype s]
    {p : V → Prop} {q : s → Prop} {dp : DecidablePred p} {dq : DecidablePred q}
    (hmem : ∀ u, p u → u ∈ s) (himp : ∀ u (hu : p u), q ⟨u, hmem u hu⟩) :
    (@Finset.filter V p dp univ).card ≤ (@Finset.filter s q dq univ).card := by
  let _ := dp; let _ := dq
  by_cases hne : (univ.filter p).Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne; have hs₀ : u₀ ∈ s := hmem u₀ (mem_filter.mp hu₀).2
    refine card_le_card_of_injOn (fun u ↦ if hu : p u then ⟨u, hmem u hu⟩ else ⟨u₀, hs₀⟩)
      (fun u hu ↦ by
        have hp : p u := (mem_filter.mp (mem_coe.mp hu)).2
        simp only [mem_coe, mem_filter, mem_univ, true_and, hp, ↓reduceDIte]; exact himp u hp)
      fun u₁ hu₁ u₂ hu₂ heq ↦ by
        have h1 : p u₁ := (mem_filter.mp (mem_coe.mp hu₁)).2
        have h2 : p u₂ := (mem_filter.mp (mem_coe.mp hu₂)).2
        simp only [h1, h2, ↓reduceDIte] at heq; exact congrArg Subtype.val heq
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _

/-- **Concatenation of relative degeneracy**: if `X` is `d`-degenerate in `G` and `X'` is
`d`-degenerate in `G \ X` (`Disjoint X X'`), then `X ∪ X'` is `d`-degenerate in `G`. -/
theorem isRelDegenerate_union {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {X X' : Finset V} {d : ℕ} (hdisj : Disjoint X X') (hX : IsRelDegenerate G X d)
    (hX' : IsRelDegenerate (G.induce ((X : Set V)ᶜ))
      (X'.preimage Subtype.val (Subtype.val_injective.injOn)) d) :
    IsRelDegenerate G (X ∪ X') d := by
  let Xc : Set V := (X : Set V)ᶜ; let X's : Finset Xc := preVal Xc X'
  change IsRelDegenerate (G.induce Xc) X's d at hX'
  obtain ⟨e₁, he₁⟩ := hX; obtain ⟨e₂, he₂⟩ := hX'
  have hcard_u : (X ∪ X').card = X.card + X's.card := by
    rw [card_union_of_disjoint hdisj, card_preimage_val fun _ hx ↦ disjoint_right.mp hdisj hx]
  let e : Fin (X ∪ X').card ≃ (X ∪ X' : Finset V) :=
    ⟨fun k ↦ if hk : k.val < X.card then ⟨(e₁ ⟨k.val, hk⟩).1, mem_union_left X' (e₁ _).2⟩
      else ⟨(e₂ ⟨k.val - X.card, by have := k.isLt; omega⟩).1.1,
        mem_union_right X (mem_preimage.mp (e₂ _).2)⟩,
     fun u ↦ if hu : u.1 ∈ X then
        ⟨(e₁.symm ⟨u.1, hu⟩).val, by have := (e₁.symm ⟨u.1, hu⟩).isLt; omega⟩
      else let v₂ : X's := ⟨⟨u.1, hu⟩, mem_preimage.mpr ((mem_union.mp u.2).resolve_left hu)⟩
        ⟨X.card + (e₂.symm v₂).val, by have := (e₂.symm v₂).isLt; omega⟩,
     fun k ↦ by
      by_cases hk : k.val < X.card; · simp [hk, (e₁ ⟨k.val, hk⟩).2]
      · let j : Fin X's.card := ⟨k.val - X.card, by have := k.isLt; omega⟩
        have hnot : (e₂ j).1.1 ∉ X := (e₂ j).1.2
        have hsym : e₂.symm ⟨(e₂ j).1, (e₂ j).2⟩ = j := e₂.symm_apply_apply j
        apply Fin.ext; simp only [hk, ↓reduceDIte, hnot, hsym, j]; omega,
     fun u ↦ by
      by_cases hu : u.1 ∈ X
      · have := (e₁.symm ⟨u.1, hu⟩).isLt; apply Subtype.ext; simp [hu, this]
      · apply Subtype.ext; simp [hu]⟩
  have heL : ∀ (k : Fin (X ∪ X').card) (hk : k.val < X.card), (e k).1 = (e₁ ⟨k.val, hk⟩).1 :=
    fun k hk ↦ by simp [e, hk]
  have heR : ∀ (k : Fin (X ∪ X').card) (hk : ¬k.val < X.card),
      (e k).1 = (e₂ ⟨k.val - X.card, by have := k.isLt; omega⟩).1.1 := fun k hk ↦ by simp [e, hk]
  refine ⟨e, fun k ↦ ?_⟩; by_cases hk : k.val < X.card
  · refine (card_le_card_of_injOn id (fun u hu ↦ ?_) fun _ _ _ _ h ↦ h).trans (he₁ ⟨k.val, hk⟩)
    simp only [mem_coe, mem_filter, mem_univ, true_and, id_eq] at hu ⊢
    refine ⟨heL k hk ▸ hu.1, hu.2.elim (fun huU ↦ Or.inl fun h ↦ huU (mem_union_left X' h))
      fun ⟨k', hkk', hk'u⟩ ↦ ?_⟩
    by_cases hk' : k'.val < X.card
    · exact Or.inr ⟨⟨k'.val, hk'⟩, hkk', (heL k' hk').symm.trans hk'u⟩
    · exact Or.inl (hk'u ▸ (heR k' hk').symm ▸
        (e₂ ⟨k'.val - X.card, by have := k'.isLt; omega⟩).1.2)
  · let kr : Fin X's.card := ⟨k.val - X.card, by have := k.isLt; omega⟩
    refine (card_filter_le_subtype (s := Xc) ?_ ?_).trans (he₂ kr)
    · intro u hu; exact hu.2.elim (fun huU h ↦ huU (mem_union_left X' h)) fun ⟨k', hkk', hk'u⟩ ↦
        have hk' : ¬k'.val < X.card := by have : k.val < k'.val := hkk'; omega
        hk'u ▸ (heR k' hk').symm ▸ (e₂ ⟨k'.val - X.card, by have := k'.isLt; omega⟩).1.2
    · intro u hu
      refine ⟨show G.Adj (e₂ kr).1.1 u from heR k hk ▸ hu.1, hu.2.elim
        (fun huU ↦ Or.inl fun hm ↦ huU (mem_union_right X (mem_preimage.mp hm)))
        fun ⟨k', hkk', hk'u⟩ ↦ ?_⟩
      have hk' : ¬k'.val < X.card := by have : k.val < k'.val := hkk'; omega
      exact Or.inr ⟨⟨k'.val - X.card, by have := k'.isLt; omega⟩,
        Fin.mk_lt_mk.mpr (by have : k.val < k'.val := hkk'; omega),
        Subtype.ext ((heR k' hk').symm.trans hk'u)⟩

/-- **Restriction of relative degeneracy**: deleting vertices outside `X` preserves relative
`d`-degeneracy of `X`. -/
theorem isRelDegenerate_induce_of_subset {V : Type*} [Fintype V] {G : SimpleGraph V}
    {X : Finset V} {s : Set V} [Fintype s] {d : ℕ} (hXs : (X : Set V) ⊆ s)
    (h : IsRelDegenerate G X d) :
    IsRelDegenerate (G.induce s) (X.preimage Subtype.val (Subtype.val_injective.injOn)) d := by
  classical
  obtain ⟨e, he⟩ := h
  let eX : X ≃ preVal s X := ⟨fun x ↦ ⟨⟨x.1, hXs x.2⟩, mem_preimage.mpr x.2⟩,
    fun y ↦ ⟨y.1.1, mem_preimage.mp y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨(finCongr (card_preimage_val hXs)).trans (e.trans eX), fun i ↦ (card_le_card_of_injOn
    Subtype.val ?_ fun _ _ _ _ h ↦ Subtype.ext h).trans (he (finCongr (card_preimage_val hXs) i))⟩
  intro u hu; simp only [mem_coe, mem_filter, mem_univ, true_and] at hu ⊢
  exact ⟨hu.1, hu.2.elim (fun hm ↦ Or.inl fun hX ↦ hm (mem_preimage.mpr hX))
    fun ⟨j, hij, hju⟩ ↦ Or.inr ⟨finCongr (card_preimage_val hXs) j, hij, congrArg Subtype.val hju⟩⟩

/-- If `X ⊆ s` and all neighbors of `X` in `G` lie in `s`, then relative `d`-degeneracy of `X` in
`G.induce s` lifts to relative `d`-degeneracy of `X` in `G`. -/
lemma isRelDegenerate_of_induce_of_adj_mem {V : Type*} [Fintype V] {G : SimpleGraph V}
    {X : Finset V} {s : Set V} [Fintype s] {d : ℕ}
    (hXs : (X : Set V) ⊆ s) (hadj : ∀ x ∈ X, ∀ u : V, G.Adj x u → u ∈ s)
    (h : IsRelDegenerate (G.induce s)
      (X.preimage Subtype.val (Subtype.val_injective.injOn)) d) : IsRelDegenerate G X d := by
  classical
  obtain ⟨es, hes⟩ := h; have hcard := (card_preimage_val hXs).symm
  let eX : preVal s X ≃ X := ⟨fun y ↦ ⟨y.1.1, mem_preimage.mp y.2⟩,
    fun x ↦ ⟨⟨x.1, hXs x.2⟩, mem_preimage.mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨(finCongr hcard).trans (es.trans eX), fun i ↦
    (card_filter_le_subtype (s := s) ?_ ?_).trans (hes (finCongr hcard i))⟩
  · intro u hu; exact hadj _ (mem_preimage.mp (es (finCongr hcard i)).2) u hu.1
  · intro u hu; exact ⟨hu.1, hu.2.elim (fun hm ↦ Or.inl fun hXs' ↦ hm (mem_preimage.mp hXs'))
      fun ⟨j, hij, hju⟩ ↦ Or.inr ⟨finCongr hcard j, hij, Subtype.ext hju⟩⟩

/-- If all neighbors of `u` lie in `Y`, then `{u}` is `0`-degenerate in `G \ Y`. -/
theorem isRelDegenerate_singleton_of_neighbor_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} {Y : Finset V} (hN : G.neighborFinset u ⊆ Y) :
    IsRelDegenerate (G.induce ((Y : Set V)ᶜ))
      (({u} : Finset V).preimage Subtype.val (Subtype.val_injective.injOn)) 0 :=
  isRelDegenerate_zero_of_forall_not_adj fun _ hx y hadj ↦
    y.2 (hN ((G.mem_neighborFinset u y.1).mpr (mem_singleton.mp (mem_preimage.mp hx) ▸ hadj)))

/-- Positive witness: `Finset.univ` is relatively `1`-degenerate in `pathGraph 3`. -/
theorem isRelDegenerate_pathGraph_three_univ : IsRelDegenerate (pathGraph 3) Finset.univ 1 := by
  let e : Fin (univ : Finset (Fin 3)).card ≃ (univ : Finset (Fin 3)) :=
    (finCongr (by decide : (univ : Finset (Fin 3)).card = 3)).trans
      ⟨fun i ↦ ⟨i, mem_univ i⟩, fun x ↦ x.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨e, fun i ↦ (card_le_card_of_injOn (fun _ ↦ (0 : Fin 1))
    (fun _ _ ↦ mem_coe.mpr (mem_univ _)) fun u₁ hu₁ u₂ hu₂ _ ↦ ?_).trans (by simp)⟩
  simp only [mem_coe, mem_filter, mem_univ, not_true_eq_false, false_or, true_and] at hu₁ hu₂
  obtain ⟨h1, j₁, hij1, rfl⟩ := hu₁; obtain ⟨h2, j₂, hij2, rfl⟩ := hu₂
  simp only [e, Equiv.trans_apply, finCongr_apply, Equiv.coe_fn_mk, pathGraph_adj,
    Fin.val_cast] at h1 h2
  have : i.val < j₁.val := hij1; have : i.val < j₂.val := hij2
  refine Fin.ext ?_
  simp only [e, Equiv.trans_apply, finCongr_apply, Equiv.coe_fn_mk, Fin.val_cast]; omega

/-- Negative witness: `{1}` is not relatively `1`-degenerate in `pathGraph 3`, even though the
induced subgraph on `{1}` is `0`-degenerate, because `1` has two neighbors outside `{1}`. -/
theorem not_isRelDegenerate_pathGraph_three_mid :
    ¬IsRelDegenerate (pathGraph 3) ({1} : Finset (Fin 3)) 1 := by
  rintro ⟨e, he⟩; let i0 : Fin ({1} : Finset (Fin 3)).card := ⟨0, by decide⟩
  have h2 := (card_le_card_of_injOn (s := ({0, 2} : Finset (Fin 3))) id (fun u hu ↦ by
    simp only [mem_coe, mem_insert, mem_singleton] at hu
    simp only [mem_coe, mem_filter, mem_univ, true_and, id_eq, mem_singleton.mp (e i0).2,
      pathGraph_adj, mem_singleton]
    rcases hu with rfl | rfl <;> exact ⟨by decide, Or.inl (by decide)⟩)
    fun _ _ _ _ h ↦ h).trans (he i0)
  have hcard : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  omega

/-- Negative witness: `Finset.univ` is not relatively `1`-degenerate in `cycleGraph 3`. -/
theorem not_isRelDegenerate_cycleGraph_three_univ :
    ¬IsRelDegenerate (cycleGraph 3) Finset.univ 1 := by
  rintro ⟨e, he⟩
  let f : ℕ → Fin (univ : Finset (Fin 3)).card := fun n ↦ ⟨n % 3, by simp; omega⟩
  have hne : ∀ a b : Fin (univ : Finset (Fin 3)).card, a.val ≠ b.val → (e a).1 ≠ (e b).1 :=
    fun a b hab h ↦ hab (congrArg Fin.val (e.injective (Subtype.ext h)))
  have h2 := (card_le_card_of_injOn (s := ({(e (f 1)).1, (e (f 2)).1} : Finset (Fin 3))) id
    (fun u hu ↦ by
      simp only [mem_coe, mem_insert, mem_singleton] at hu
      simp only [mem_coe, mem_filter, mem_univ, true_and, id_eq, cycleGraph_three_eq_top, top_adj]
      rcases hu with rfl | rfl
      · exact ⟨hne (f 0) (f 1) (by decide), Or.inr ⟨f 1, Fin.mk_lt_mk.mpr (by decide), rfl⟩⟩
      · exact ⟨hne (f 0) (f 2) (by decide), Or.inr ⟨f 2, Fin.mk_lt_mk.mpr (by decide), rfl⟩⟩)
    fun _ _ _ _ h ↦ h).trans (he (f 0))
  rw [card_pair (hne (f 1) (f 2) (by decide))] at h2; omega

end Degeneracy

end Papers.arxiv_2409_09397
