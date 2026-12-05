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

public import PaperLib.Combinatorics.FractionalColoring.MultiColoring
public import Papers.arxiv_2409_09397.BroomDegeneracy

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_09397.BroomExpansion

/-!
# Fractional Colouring and Linear Stable Sets for Multibrooms

Formalizes the multibroom theorems from Sections 1 and 3 of Nguyen–Scott–Seymour,
*Trees and near-linear stable sets* (`arXiv:2409.09397`):

- `\label{lpmulti}` / `\label{lpmultiagain}`: `exists_weighted_indepSet_of_isMultibroom` — every
  `{T, K_{k+1}}`-free finite graph (for a multibroom `T` and `k ≥ 1`) with any nonnegative vertex
  weighting `w` contains a stable set carrying at least a constant fraction `c > 0` of `w(G)`.
- `\label{linmultibrooms}`: `exists_pos_mul_card_le_indepNum_of_isMultibroom` — linear-sized
  stable sets `α(G) ≥ c |V(G)|` for `{T, K_{k+1}}`-free graphs.
- LP-duality equivalence (Section 3, lines 610–623): `fracmultibrooms_iff_lpmulti`.
- `\label{fracmultibrooms}`: `exists_fractionalChromaticNumber_le_of_isMultibroom`,
  `exists_multiColorable_of_isMultibroom`, and
  `exists_hasABFractionalColoring_of_isMultibroom` — bounded fractional chromatic number
  `χ*(G) ≤ c` and bounded `(a, b)`-multicolourings for `{T, K_{k+1}}`-free graphs.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2409.09397`):
- Section 1 (`\label{fracmultibrooms}`, lines 178–186):
  `exists_fractionalChromaticNumber_le_of_isMultibroom`,
  `exists_multiColorable_of_isMultibroom`,
  `exists_hasABFractionalColoring_of_isMultibroom`.
- Section 1 (`\label{linmultibrooms}`, lines 189–191):
  `exists_pos_mul_card_le_indepNum_of_isMultibroom`.
- Section 3 (LP duality, lines 610–623): `fracmultibrooms_iff_lpmulti`.
- Section 3 (`\label{lpmulti}` / `\label{lpmultiagain}`, lines 619–623, 768–843):
  `exists_weighted_indepSet_of_isMultibroom`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_09397

open SimpleGraph Finset

/-! ### 1. Auxiliary Induced-Subgraph, Weight, and Multibroom-Prefix Lemmas -/

section Helpers

private def valEmb {V : Type*} (s : Set V) : s ↪ V := ⟨Subtype.val, Subtype.val_injective⟩

private noncomputable abbrev preVal {V : Type*} (s : Set V) (X : Finset V) : Finset s :=
  X.preimage Subtype.val Subtype.val_injective.injOn

private lemma mem_map_val_iff {V : Type*} {s : Set V} {A : Finset s} {x : V} :
    x ∈ A.map (valEmb s) ↔ ∃ hx : x ∈ s, ⟨x, hx⟩ ∈ A := by
  simp only [mem_map, valEmb, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨h ▸ a.2, by rwa [show (⟨x, h ▸ a.2⟩ : s) = a from Subtype.ext h.symm]⟩,
    fun ⟨hx, ha⟩ ↦ ⟨⟨x, hx⟩, ha, rfl⟩⟩

private lemma isRelDegenerate_induce_nested_right {V : Type*} {G : SimpleGraph V}
    {s₁ s₂ : Set V} [Fintype s₂] {t₁ : Set s₁} [Fintype t₁] {X₁ : Finset t₁} {X₂ : Finset s₂}
    {d : ℕ} (h12 : ∀ a : t₁, a.1.1 ∈ s₂) (h21 : ∀ b : s₂, ∃ h : b.1 ∈ s₁, (⟨b.1, h⟩ : s₁) ∈ t₁)
    (hX : ∀ a : t₁, a ∈ X₁ ↔ ⟨a.1.1, h12 a⟩ ∈ X₂)
    (h : IsRelDegenerate ((G.induce s₁).induce t₁) X₁ d) : IsRelDegenerate (G.induce s₂) X₂ d :=
  isRelDegenerate_of_iso ⟨⟨fun a ↦ ⟨a.1.1, h12 a⟩,
    fun b ↦ ⟨⟨b.1, (h21 b).1⟩, (h21 b).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun {_ _} ↦ Iff.rfl⟩ hX h

private lemma isRelDegenerate_induce_nested_both {V : Type*} {G : SimpleGraph V}
    {s₁ s₂ : Set V} {t₁ : Set s₁} {t₂ : Set s₂} [Fintype t₁] [Fintype t₂]
    {X₁ : Finset t₁} {X₂ : Finset t₂} {d : ℕ}
    (h12 : ∀ a : t₁, ∃ h : a.1.1 ∈ s₂, (⟨a.1.1, h⟩ : s₂) ∈ t₂)
    (h21 : ∀ b : t₂, ∃ h : b.1.1 ∈ s₁, (⟨b.1.1, h⟩ : s₁) ∈ t₁)
    (hX : ∀ a : t₁, a ∈ X₁ ↔ ⟨⟨a.1.1, (h12 a).1⟩, (h12 a).2⟩ ∈ X₂)
    (h : IsRelDegenerate ((G.induce s₁).induce t₁) X₁ d) :
    IsRelDegenerate ((G.induce s₂).induce t₂) X₂ d :=
  isRelDegenerate_of_iso ⟨⟨fun a ↦ ⟨⟨a.1.1, (h12 a).1⟩, (h12 a).2⟩,
    fun b ↦ ⟨⟨b.1, (h21 b).1⟩, (h21 b).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun {_ _} ↦ Iff.rfl⟩ hX h

private lemma sum_union_le {α : Type*} [DecidableEq α] {A B : Finset α} {w : α → ℝ}
    (hw : ∀ x, 0 ≤ w x) : ∑ x ∈ A ∪ B, w x ≤ ∑ x ∈ A, w x + ∑ x ∈ B, w x := by
  linarith [sum_union_inter (s₁ := A) (s₂ := B) (f := w), sum_nonneg (s := A ∩ B) fun x _ ↦ hw x]

private lemma sum_biUnion_le {α β : Type*} [DecidableEq β] {s : Finset α} {f : α → Finset β}
    {w : β → ℝ} (hw : ∀ x, 0 ≤ w x) : ∑ x ∈ s.biUnion f, w x ≤ ∑ a ∈ s, ∑ x ∈ f a, w x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [biUnion_insert, sum_insert ha]
    linarith [sum_union_le (A := f a) (B := t.biUnion f) hw]

private lemma cliqueNum_le_of_cliqueFree {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : G.CliqueFree (k + 1)) : G.cliqueNum ≤ k := by
  by_contra hgt; push Not at hgt
  obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨K', hK'sub, hK'card⟩ := Finset.exists_subset_card_eq (hK.2.symm ▸ hgt)
  exact h K' ⟨hK.1.subset (Finset.coe_subset.mpr hK'sub), hK'card⟩

private lemma cliqueFree_of_cliqueNum_lt {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : G.cliqueNum < k) : G.CliqueFree k := fun K hK ↦ by
  have hle := hK.1.card_le_cliqueNum; rw [hK.2] at hle; omega

private lemma cliqueNum_induce_neighborFinset_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hω : G.cliqueNum ≤ k) (v : V) :
    (G.induce (G.neighborFinset v : Set V)).cliqueNum < k := by
  classical
  obtain ⟨K, hK⟩ := (G.induce (G.neighborFinset v : Set V)).exists_isNClique_cliqueNum
  have hv_not : v ∉ K.map (valEmb _) := fun h ↦
    G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (mem_map_val_iff.mp h).1)
  have hK'_cl : G.IsClique ((insert v (K.map (valEmb _)) : Finset V) : Set V) := by
    intro a ha b hb hne
    simp only [coe_insert, coe_map, valEmb, Function.Embedding.coeFn_mk, Set.mem_insert_iff,
      Set.mem_image, mem_coe] at ha hb
    rcases ha with rfl | ⟨u, hu, rfl⟩ <;> rcases hb with rfl | ⟨u', hu', rfl⟩
    · exact absurd rfl hne
    · exact (G.mem_neighborFinset _ u'.1).mp u'.2
    · exact ((G.mem_neighborFinset _ u.1).mp u.2).symm
    · exact hK.1 hu hu' fun heq ↦ hne (congrArg Subtype.val heq)
  have hle : (G.induce (G.neighborFinset v : Set V)).cliqueNum + 1 ≤ G.cliqueNum := by
    rw [← hK.2, ← card_map (valEmb _), ← card_insert_of_notMem hv_not]
    exact hK'_cl.card_le_cliqueNum
  omega

private lemma hsub_induce {V : Type*} {G : SimpleGraph V} {k : ℕ} {d : ℝ} {w : V → ℝ}
    (hsub : ∀ A : Finset V, (G.induce (A : Set V)).cliqueNum < k →
      ∃ I : Finset V, I ⊆ A ∧ G.IsIndepSet (I : Set V) ∧ (∑ u ∈ A, w u) / d ≤ ∑ u ∈ I, w u)
    (s : Set V) :
    ∀ A : Finset s, ((G.induce s).induce (A : Set s)).cliqueNum < k →
      ∃ I : Finset s, I ⊆ A ∧ (G.induce s).IsIndepSet (I : Set s) ∧
        (∑ u ∈ A, w u.1) / d ≤ ∑ u ∈ I, w u.1 := by
  classical
  intro A hA; let AV : Finset V := A.map (valEmb s)
  let iso : (G.induce s).induce (A : Set s) ≃g G.induce (AV : Set V) :=
    ⟨⟨fun x ↦ ⟨x.1.1, mem_map.mpr ⟨x.1, x.2, rfl⟩⟩,
      fun y ↦ ⟨⟨y.1, (mem_map_val_iff.mp y.2).1⟩, (mem_map_val_iff.mp y.2).2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, fun {_ _} ↦ Iff.rfl⟩
  obtain ⟨IV, hIVA, hIV_ind, hIV_wt⟩ := hsub AV (by rwa [← cliqueNum_congr iso])
  let I : Finset s := preVal s IV
  have hI_map : I.map (valEmb s) = IV := by
    ext x; rw [mem_map_val_iff]
    exact ⟨fun ⟨_, hx⟩ ↦ mem_preimage.mp hx,
      fun hx ↦ ⟨(mem_map_val_iff.mp (hIVA hx)).1, mem_preimage.mpr hx⟩⟩
  refine ⟨I, fun u hu ↦ (mem_map_val_iff.mp (hIVA (mem_preimage.mp hu))).2,
    fun _ ha _ hb hab hadj ↦ hIV_ind (mem_preimage.mp ha) (mem_preimage.mp hb)
      (fun h ↦ hab (Subtype.ext h)) hadj, ?_⟩
  have h1 : ∑ u ∈ AV, w u = ∑ u ∈ A, w u.1 := sum_map A _ w
  have h2 : ∑ u ∈ IV, w u = ∑ u ∈ I, w u.1 := by rw [← hI_map, sum_map]; rfl
  rwa [← h1, ← h2]

private lemma exists_adj_of_connected_of_ne {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (hne : u ≠ v) : ∃ w : V, G.Adj u w := by
  obtain ⟨p⟩ := hconn u v
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj _ => exact ⟨_, hadj⟩

/-- Vertex set of the first `r` branches of `multibroomGraph ℓ m`, together with the root `none`. -/
private abbrev multibroomPrefix {b : ℕ} (ℓ m : Fin b → ℕ) (r : ℕ) :
    Set (Option (Σ i : Fin b, Fin (ℓ i) ⊕ Fin (m i))) :=
  {x | match x with | none => True | some ⟨i, _⟩ => i.val < r}

private lemma connected_induce_multibroomPrefix {b : ℕ} {ℓ m : Fin b → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i)
    (r : ℕ) : ((multibroomGraph ℓ m).induce (multibroomPrefix ℓ m r)).Connected := by
  let Gp := (multibroomGraph ℓ m).induce (multibroomPrefix ℓ m r)
  have : Nonempty (multibroomPrefix ℓ m r) := ⟨⟨none, trivial⟩⟩
  have hp : ∀ (i : Fin b) (hi : i.val < r) (k : ℕ) (hk : k < ℓ i),
      Gp.Reachable ⟨none, trivial⟩ ⟨some ⟨i, Sum.inl ⟨k, hk⟩⟩, hi⟩ := fun i hi k ↦ by
    induction k with
    | zero => exact fun _ ↦ Adj.reachable (by simp [Gp])
    | succ k ih => exact fun hk ↦ (ih (by omega)).trans (Adj.reachable (by simp [Gp]))
  have hr : ∀ x : multibroomPrefix ℓ m r, Gp.Reachable ⟨none, trivial⟩ x := by
    rintro ⟨_ | ⟨i, j | s⟩, hx⟩
    · exact Reachable.refl _
    · exact hp i hx j.val j.isLt
    · have hi := hℓ i
      exact (hp i hx (ℓ i - 1) (by omega)).trans
        (Adj.reachable (show (multibroomGraph ℓ m).Adj _ _ by simp; omega))
  exact ⟨fun x y ↦ (hr x).symm.trans (hr y)⟩

/-- Attaches a rooted `(ℓ ⟨r, hr⟩, m ⟨r, hr⟩)`-broom `g` onto an induced embedding `f` of the
first `r` branches of `multibroomGraph ℓ m`, when `g` meets `f` only at the root `v` and sends
no cross-edges to the earlier branches. -/
private lemma extend_multibroomPrefix {V : Type*} {G : SimpleGraph V} {b r : ℕ}
    {ℓ m : Fin b → ℕ} (hr : r < b) (hℓ_idx : 1 ≤ ℓ ⟨r, hr⟩) {v : V}
    (f : (multibroomGraph ℓ m).induce (multibroomPrefix ℓ m r) ↪g G)
    (hf0 : f ⟨none, trivial⟩ = v)
    (g : broomGraph (ℓ ⟨r, hr⟩) (m ⟨r, hr⟩) ↪g G) (hg0 : g (Sum.inl 0) = v)
    (hdisj : ∀ y, y ≠ Sum.inl 0 → ∀ x : multibroomPrefix ℓ m r, x.1 ≠ none →
      g y ≠ f x ∧ ¬G.Adj (f x) (g y)) :
    ∃ f' : (multibroomGraph ℓ m).induce (multibroomPrefix ℓ m (r + 1)) ↪g G,
      f' ⟨none, trivial⟩ = v := by
  let idx : Fin b := ⟨r, hr⟩
  let toB : Fin (ℓ idx) ⊕ Fin (m idx) → Fin (ℓ idx + 1) ⊕ Fin (m idx)
    | Sum.inl j => Sum.inl ⟨j.val + 1, by omega⟩ | Sum.inr s => Sum.inr s
  let liftB (i : Fin b) (hi : i = idx) (y : Fin (ℓ i) ⊕ Fin (m i)) :
      Fin (ℓ idx + 1) ⊕ Fin (m idx) := toB (hi ▸ y)
  have hne0 : ∀ i (hi : i = idx) y, liftB i hi y ≠ Sum.inl 0 := fun i hi y ↦ by
    subst hi; rcases y with j | s <;> simp [liftB, toB]
  have hinjB : ∀ i₁ i₂ (h1 : i₁ = idx) (h2 : i₂ = idx) y₁ y₂,
      liftB i₁ h1 y₁ = liftB i₂ h2 y₂ →
        (⟨i₁, y₁⟩ : Σ i, Fin (ℓ i) ⊕ Fin (m i)) = ⟨i₂, y₂⟩ := fun i₁ i₂ h1 h2 y₁ y₂ heq ↦ by
    subst h1; subst h2
    rcases y₁ with j₁ | s₁ <;> rcases y₂ with j₂ | s₂
    · simp only [liftB, toB, Sum.inl.injEq, Fin.mk.injEq, add_left_inj] at heq
      exact congrArg (fun j ↦ (⟨idx, Sum.inl j⟩ : Σ i, Fin (ℓ i) ⊕ Fin (m i))) (Fin.ext heq)
    · simp only [liftB, toB, reduceCtorEq] at heq
    · simp only [liftB, toB, reduceCtorEq] at heq
    · simp only [liftB, toB, Sum.inr.injEq] at heq
      rw [heq]
  have hadj0 : ∀ i (hi : i = idx) y,
      (broomGraph (ℓ idx) (m idx)).Adj (Sum.inl 0) (liftB i hi y) ↔
        (multibroomGraph ℓ m).Adj none (some ⟨i, y⟩) := fun i hi y ↦ by
    subst hi; rcases y with j | s
    · simp only [liftB, toB, broomGraph_adj_inl_inl, multibroomGraph_adj_none_some_inl,
        Fin.val_zero]
      exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    · simp only [liftB, toB, broomGraph_adj_inl_inr, multibroomGraph_adj_none_some_inr, Fin.ext_iff,
        Fin.val_zero, Fin.val_last, iff_false]
      exact fun h ↦ by have : 1 ≤ ℓ idx := hℓ_idx; omega
  have hadjB : ∀ i₁ i₂ (h1 : i₁ = idx) (h2 : i₂ = idx) y₁ y₂,
      (broomGraph (ℓ idx) (m idx)).Adj (liftB i₁ h1 y₁) (liftB i₂ h2 y₂) ↔
        (multibroomGraph ℓ m).Adj (some ⟨i₁, y₁⟩) (some ⟨i₂, y₂⟩) := fun i₁ i₂ h1 h2 y₁ y₂ ↦ by
    subst h1; subst h2
    rcases y₁ with j₁ | s₁ <;> rcases y₂ with j₂ | s₂ <;>
      simp [liftB, toB, Fin.ext_iff, Fin.val_last]
  let fn : multibroomPrefix ℓ m (r + 1) → V
    | ⟨none, _⟩ => v
    | ⟨some ⟨i, y⟩, hi⟩ =>
        if hlt : i.val < r then f ⟨some ⟨i, y⟩, hlt⟩
        else g (liftB i (Fin.ext (by change i.val < r + 1 at hi; simp [idx]; omega)) y)
  have hfn_inj : Function.Injective fn := by
    rintro ⟨_ | ⟨i₁, y₁⟩, h1⟩ ⟨_ | ⟨i₂, y₂⟩, h2⟩ heq
    · rfl
    · by_cases hlt2 : i₂.val < r <;> simp only [fn, hlt2, ↓reduceDIte] at heq
      · exact absurd (congrArg Subtype.val (f.injective (hf0.trans heq))) (by simp)
      · exact absurd (g.injective (hg0.trans heq)).symm (hne0 i₂ _ y₂)
    · by_cases hlt1 : i₁.val < r <;> simp only [fn, hlt1, ↓reduceDIte] at heq
      · exact absurd (congrArg Subtype.val (f.injective (heq.trans hf0.symm))) (by simp)
      · exact absurd (g.injective (heq.trans hg0.symm)) (hne0 i₁ _ y₁)
    · by_cases hlt1 : i₁.val < r <;> by_cases hlt2 : i₂.val < r <;>
        simp only [fn, hlt1, hlt2, ↓reduceDIte] at heq
      · exact Subtype.ext (congrArg (Subtype.val : multibroomPrefix ℓ m r → _) (f.injective heq))
      · exact absurd heq.symm (hdisj _ (hne0 i₂ _ y₂) ⟨some ⟨i₁, y₁⟩, hlt1⟩ (by simp)).1
      · exact absurd heq (hdisj _ (hne0 i₁ _ y₁) ⟨some ⟨i₂, y₂⟩, hlt2⟩ (by simp)).1
      · exact Subtype.ext (congrArg some (hinjB i₁ i₂ _ _ y₁ y₂ (g.injective heq)))
  have hcross_adj : ∀ (i₁ : Fin b) (hlt1 : i₁.val < r) y₁ (i₂ : Fin b) (h2 : i₂.val < r + 1)
      (hlt2 : ¬i₂.val < r) y₂,
      (G.Adj (f ⟨some ⟨i₁, y₁⟩, hlt1⟩) (g (liftB i₂ (Fin.ext (by simp [idx]; omega)) y₂)) ↔
        (multibroomGraph ℓ m).Adj (some ⟨i₁, y₁⟩) (some ⟨i₂, y₂⟩)) := fun i₁ hlt1 y₁ i₂ h2 hlt2 y₂ ↦
    iff_of_false (hdisj _ (hne0 i₂ _ y₂) ⟨some ⟨i₁, y₁⟩, hlt1⟩ (by simp)).2 (by
      have hneI : i₁ ≠ i₂ := fun h ↦ hlt2 (h ▸ hlt1)
      rcases y₁ with j₁ | s₁ <;> rcases y₂ with j₂ | s₂ <;> simp [hneI])
  refine ⟨⟨⟨fn, hfn_inj⟩, fun {a b'} ↦ ?_⟩, rfl⟩
  change G.Adj (fn a) (fn b') ↔ (multibroomGraph ℓ m).Adj a.1 b'.1
  rcases a with ⟨_ | ⟨i₁, y₁⟩, h1⟩ <;> rcases b' with ⟨_ | ⟨i₂, y₂⟩, h2⟩
  · simp [fn]
  · by_cases hlt2 : i₂.val < r <;> simp only [fn, hlt2, ↓reduceDIte]
    · rw [← hf0, f.map_rel_iff]; rfl
    · rw [← hg0, g.map_rel_iff]; exact hadj0 i₂ _ y₂
  · by_cases hlt1 : i₁.val < r <;> simp only [fn, hlt1, ↓reduceDIte]
    · rw [← hf0, f.map_rel_iff]; rfl
    · rw [← hg0, g.map_rel_iff, (broomGraph _ _).adj_comm, (multibroomGraph ℓ m).adj_comm]
      exact hadj0 i₁ _ y₁
  · by_cases hlt1 : i₁.val < r <;> by_cases hlt2 : i₂.val < r <;>
      simp only [fn, hlt1, hlt2, ↓reduceDIte]
    · exact f.map_rel_iff
    · exact hcross_adj i₁ hlt1 y₁ i₂ h2 hlt2 y₂
    · rw [G.adj_comm, (multibroomGraph ℓ m).adj_comm]; exact hcross_adj i₂ hlt2 y₂ i₁ h1 hlt1 y₁
    · rw [g.map_rel_iff]; exact hadjB i₁ i₂ _ _ y₁ y₂

/-- Extending a relatively `d`-degenerate pair `(X, Y)` in `G` by a relatively `d`-degenerate
pair `(X', Y')` in `G \ (X ∪ Y)` preserves relative `d`-degeneracy of `X ∪ X'` in
`G \ (Y ∪ Y')`. -/
private lemma multibroom_extend_relDegenerate {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y : Finset V} {d : ℕ}
    (hXY_deg : IsRelDegenerate (G.induce ((Y : Set V)ᶜ)) (preVal _ X) d)
    {X' Y' : Finset ((univ \ (X ∪ Y) : Finset V) : Set V)}
    (hdeg' : IsRelDegenerate ((G.induce ((univ \ (X ∪ Y) : Finset V) : Set V)).induce
      ((Y' : Set _)ᶜ)) (preVal _ X') d) :
    IsRelDegenerate (G.induce (((Y ∪ Y'.map (valEmb _) : Finset V) : Set V)ᶜ))
      (preVal _ (X ∪ X'.map (valEmb _))) d := by
  classical
  let U : Finset V := univ \ (X ∪ Y)
  let XV : Finset V := X'.map (valEmb (U : Set V))
  let YV : Finset V := Y'.map (valEmb (U : Set V))
  have hdisj_X_XV : Disjoint X XV :=
    disjoint_sdiff.mono subset_union_left fun _ hx ↦ (mem_map_val_iff.mp hx).1
  have hdisj_X_YV : Disjoint X YV :=
    disjoint_sdiff.mono subset_union_left fun _ hx ↦ (mem_map_val_iff.mp hx).1
  let sNew : Set V := ((Y ∪ YV : Finset V) : Set V)ᶜ
  let Xn : Finset sNew := preVal sNew X
  let XVn : Finset sNew := preVal sNew XV
  rw [show preVal sNew (X ∪ XV) = Xn ∪ XVn by
    ext a; simp only [Xn, XVn, preVal, mem_union, mem_preimage]]
  refine isRelDegenerate_union (disjoint_left.mpr fun _ h1 h2 ↦
    disjoint_left.mp hdisj_X_XV (mem_preimage.mp h1) (mem_preimage.mp h2)) ?_ ?_
  · let t1 : Set ((Y : Set V)ᶜ : Set V) := {u | u.1 ∉ YV}
    refine isRelDegenerate_induce_nested_right (t₁ := t1)
      (fun a h ↦ (mem_union.mp h).elim a.1.2 a.2)
      (fun b ↦ ⟨fun h ↦ b.2 (mem_union_left YV h), fun h ↦ b.2 (mem_union_right Y h)⟩)
      (fun _ ↦ by simp [Xn]) (isRelDegenerate_induce_of_subset (s := t1)
        (fun _ hu ↦ disjoint_left.mp hdisj_X_YV (mem_preimage.mp hu)) hXY_deg)
  · refine isRelDegenerate_induce_nested_both (fun a ↦ ?_) (fun b ↦ ?_)
      (fun a ↦ by
        simp only [XVn, XV, mem_preimage, mem_map_val_iff]
        exact ⟨fun h ↦ ⟨a.1.2, h⟩, fun ⟨_, h⟩ ↦ h⟩) hdeg'
    · have ha_sNew : a.1.1 ∈ sNew := fun h ↦ (mem_union.mp h).elim
        (fun hY ↦ (mem_sdiff.mp a.1.2).2 (mem_union_right X hY))
        (fun hYV ↦ a.2 (mem_map_val_iff.mp hYV).2)
      refine ⟨ha_sNew, fun hX ↦ ?_⟩
      have hX' : (⟨a.1.1, ha_sNew⟩ : sNew) ∈ preVal sNew X := hX
      exact (mem_sdiff.mp a.1.2).2 (mem_union_left Y (by simpa [preVal] using hX'))
    · have hbU : b.1.1 ∈ U := mem_sdiff.mpr ⟨mem_univ _, fun hXY ↦
        (mem_union.mp hXY).elim (fun hX ↦ b.2 (mem_preimage.mpr hX))
          (fun hY ↦ b.1.2 (mem_union_left YV hY))⟩
      exact ⟨hbU, fun hY' ↦ b.1.2 (mem_union_right Y (mem_map_val_iff.mpr ⟨hbU, hY'⟩))⟩

/-- Double-counting bound (`paper.tex` lines 798–802): the set `Z` of vertices outside `S ∪ {v}`
sending weight at least `w'(S) / (2 * t)` into `S` has total weight at most `2 * t * Δ`. -/
private lemma multibroom_double_count {V' : Type*} [Fintype V'] [DecidableEq V']
    {G' : SimpleGraph V'} [DecidableRel G'.Adj] {w' : V' → ℝ} (hw' : ∀ u, 0 ≤ w' u)
    {v : V'} {S : Finset V'} (hS_pos : 0 < ∑ x ∈ S, w' x) {t : ℕ} (ht_pos : (0 : ℝ) < (t : ℝ)) :
    ∑ z ∈ (univ \ insert v S).filter (fun z ↦
        (∑ x ∈ S, w' x) / (2 * (t : ℝ)) ≤ ∑ x ∈ G'.neighborFinset z ∩ S, w' x), w' z ≤
      2 * (t : ℝ) * maxWeightedDegree G' w' := by
  let Z : Finset V' := (univ \ insert v S).filter fun z ↦
    (∑ x ∈ S, w' x) / (2 * (t : ℝ)) ≤ ∑ x ∈ G'.neighborFinset z ∩ S, w' x
  let Δ : ℝ := maxWeightedDegree G' w'
  have hP1 : (∑ z ∈ Z, w' z) * ((∑ x ∈ S, w' x) / (2 * (t : ℝ))) ≤
      ∑ z ∈ Z, ∑ x ∈ S, if G'.Adj z x then w' z * w' x else 0 := by
    rw [sum_mul]
    refine sum_le_sum fun z hz ↦ (mul_le_mul_of_nonneg_left (mem_filter.mp hz).2 (hw' z)).trans_eq
      (by rw [mul_sum, ← sum_filter]; refine sum_congr ?_ fun _ _ ↦ rfl
          ext x; simp [mem_inter, mem_neighborFinset, and_comm])
  have hP2 : ∑ z ∈ Z, ∑ x ∈ S, (if G'.Adj z x then w' z * w' x else 0) ≤
      (∑ x ∈ S, w' x) * Δ := by
    rw [sum_comm, sum_mul]
    refine sum_le_sum fun x _ ↦ ?_
    have hrew : ∑ z ∈ Z, (if G'.Adj z x then w' z * w' x else 0) =
        w' x * ∑ z ∈ Z.filter (fun z ↦ G'.Adj x z), w' z := by
      rw [mul_sum, ← sum_filter]
      exact sum_congr (by ext z; simp [adj_comm]) fun z _ ↦ mul_comm _ _
    rw [hrew]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
      (fun z hz ↦ (G'.mem_neighborFinset x z).mpr (mem_filter.mp hz).2)
      (fun z _ _ ↦ hw' z)).trans (sum_neighborFinset_le_maxWeightedDegree G' w' x)) (hw' x)
  have hdiv : ((∑ z ∈ Z, w' z) / (2 * (t : ℝ))) * (∑ x ∈ S, w' x) ≤ Δ * (∑ x ∈ S, w' x) := by
    linarith [hP1.trans hP2, show (∑ z ∈ Z, w' z) * ((∑ x ∈ S, w' x) / (2 * (t : ℝ))) =
      ((∑ z ∈ Z, w' z) / (2 * (t : ℝ))) * (∑ x ∈ S, w' x) by ring]
  have hle_div := le_of_mul_le_mul_right hdiv hS_pos
  rwa [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (t : ℝ)), mul_comm] at hle_div

/-- Claim (1) of `\label{lpmultiagain}` (`paper.tex` lines 806–840): given a connected induced
subgraph `H ⊆ G' \ (Z ∪ Z')` containing `v` with `|H| ≤ t` and any `1 ≤ ℓ' ≤ ℓ`, `m' ≤ m`,
either `G' \ (Z ∪ Z')` contains an induced `(ℓ', m')`-broom rooted at `v` avoiding `H \ {v}` and
all edges to `H \ {v}`, or we contradict maximality of `(X, Y)`. -/
private lemma multibroom_claim1 {V' : Type*} [Fintype V'] [DecidableEq V']
    {G' : SimpleGraph V'} [DecidableRel G'.Adj] {w' : V' → ℝ} (hw' : ∀ u, 0 ≤ w' u)
    {k_cur ℓ m t : ℕ} (hk_cur1 : 1 ≤ k_cur) (ht_real : (2 : ℝ) ≤ (t : ℝ))
    {d : ℝ} (hd1 : 1 ≤ d)
    (hωG' : G'.cliqueNum ≤ k_cur)
    (hsubG' : ∀ A : Finset V', (G'.induce (A : Set V')).cliqueNum < k_cur →
      ∃ I : Finset V', I ⊆ A ∧ G'.IsIndepSet (I : Set V') ∧
        (∑ u ∈ A, w' u) / d ≤ ∑ u ∈ I, w' u)
    (hno_ext : ∀ (X' Y' : Finset V'), Disjoint X' Y' → (X' ∪ Y').Nonempty →
      ∑ u ∈ X' ∪ Y', w' u ≤ (d ^ 2 * (2 : ℝ) ^ (2 * ℓ + 3) * (t : ℝ)) * ∑ u ∈ X', w' u →
      IsRelDegenerate (G'.induce ((Y' : Set V')ᶜ)) (preVal _ X') (k_cur ^ m) → False)
    {v : V'} (hvΔ : ∑ u ∈ G'.neighborFinset v, w' u = maxWeightedDegree G' w')
    (hΔ_pos : 0 < maxWeightedDegree G' w')
    {S : Finset V'} (hS_sub : S ⊆ G'.neighborFinset v) (hS_ind : G'.IsIndepSet (S : Set V'))
    (hΔ_le_dS : maxWeightedDegree G' w' ≤ d * ∑ u ∈ S, w' u)
    (hS_small : ∀ u ∈ S, w' u < (∑ x ∈ S, w' x) / (2 * (t : ℝ)))
    {Z Z' : Finset V'}
    (hZ_def : Z = (univ \ insert v S).filter fun z ↦
      (∑ x ∈ S, w' x) / (2 * (t : ℝ)) ≤ ∑ x ∈ G'.neighborFinset z ∩ S, w' x)
    (hZ'_def : Z' = G'.neighborFinset v \ S)
    (hZ_wt : ∑ z ∈ Z, w' z ≤ 2 * (t : ℝ) * maxWeightedDegree G' w')
    (hZ'_wt : ∑ z ∈ Z', w' z ≤ maxWeightedDegree G' w')
    (hv_not_ZZ' : v ∉ Z ∪ Z')
    {H : Finset V'} (hvH : v ∈ H) (hHcard : H.card ≤ t) (hHdisj : Disjoint H (Z ∪ Z'))
    (hHconn : (G'.induce (H : Set V')).Connected)
    {ℓ' m' : ℕ} (hℓ'1 : 1 ≤ ℓ') (hℓ'le : ℓ' ≤ ℓ) (hm'le : m' ≤ m) :
    ∃ g : broomGraph ℓ' m' ↪g G'.induce ((univ \ (Z ∪ Z') : Finset V') : Set V'),
      g (Sum.inl 0) = ⟨v, mem_sdiff.mpr ⟨mem_univ _, hv_not_ZZ'⟩⟩ ∧
      ∀ y, y ≠ Sum.inl 0 → ∀ u ∈ H.erase v, (g y).1 ≠ u ∧ ¬G'.Adj u (g y).1 := by
  let Δ : ℝ := maxWeightedDegree G' w'
  let p : ℝ := d ^ 2 * (2 : ℝ) ^ (2 * ℓ + 3) * (t : ℝ)
  have hd_pos : 0 < d := by linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have hS_pos : 0 < ∑ x ∈ S, w' x := by nlinarith
  let U_clean : Finset V' := univ \ (Z ∪ Z')
  let G_clean : SimpleGraph U_clean := G'.induce (U_clean : Set V')
  have hv_clean : v ∈ U_clean := mem_sdiff.mpr ⟨mem_univ _, hv_not_ZZ'⟩
  let W : Finset V' := (univ \ (Z ∪ Z' ∪ {v})).filter fun x ↦
    ∃ u ∈ H.erase v, x = u ∨ G'.Adj u x
  have hv_not_W : v ∉ W := fun h ↦ by have h1 := (mem_filter.mp h).1; simp at h1
  -- Bound 1: `w'(W ∩ S) ≤ w'(S) / 2`.
  have hWS_wt : ∑ x ∈ W ∩ S, w' x ≤ (∑ x ∈ S, w' x) / 2 := by
    have hsub_W : W ∩ S ⊆ (H.erase v).biUnion fun u ↦ (insert u (G'.neighborFinset u)) ∩ S := by
      intro x hx; obtain ⟨hxW, hxS⟩ := mem_inter.mp hx
      obtain ⟨u, huH, hux⟩ := (mem_filter.mp hxW).2
      exact mem_biUnion.mpr ⟨u, huH, mem_inter.mpr ⟨hux.elim
        (fun h ↦ mem_insert.mpr (Or.inl h))
        (fun h ↦ mem_insert_of_mem ((G'.mem_neighborFinset u x).mpr h)), hxS⟩⟩
    have hterm : ∀ u ∈ H.erase v, ∑ x ∈ (insert u (G'.neighborFinset u)) ∩ S, w' x ≤
        (∑ x ∈ S, w' x) / (2 * (t : ℝ)) := by
      intro u hu; obtain ⟨huv, huH⟩ := mem_erase.mp hu
      by_cases huS : u ∈ S
      · have heq : (insert u (G'.neighborFinset u)) ∩ S = {u} := by
          ext x; simp only [mem_inter, mem_insert, mem_neighborFinset, mem_singleton]
          exact ⟨fun ⟨hx, hxS⟩ ↦ hx.elim id fun hux ↦ (hS_ind huS hxS hux.ne hux).elim,
            fun h ↦ ⟨Or.inl h, h ▸ huS⟩⟩
        rw [heq, sum_singleton]; exact (hS_small u huS).le
      · have heq : (insert u (G'.neighborFinset u)) ∩ S = G'.neighborFinset u ∩ S := by
          ext x; simp only [mem_inter, mem_insert]
          exact ⟨fun ⟨hx, hxS⟩ ↦ ⟨hx.resolve_left fun h ↦ huS (h ▸ hxS), hxS⟩,
            fun ⟨hnb, hxS⟩ ↦ ⟨Or.inr hnb, hxS⟩⟩
        rw [heq]; by_contra hgt; push Not at hgt
        exact disjoint_left.mp hHdisj huH (mem_union_left Z' (hZ_def ▸ mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [huv, huS]⟩, hgt.le⟩))
    have h1 : ∑ x ∈ W ∩ S, w' x ≤
        ((H.erase v).card : ℝ) * ((∑ x ∈ S, w' x) / (2 * (t : ℝ))) :=
      ((sum_le_sum_of_subset_of_nonneg hsub_W fun x _ _ ↦ hw' x).trans
        (sum_biUnion_le hw')).trans ((sum_le_sum hterm).trans_eq
          (by simp [sum_const, nsmul_eq_mul]))
    have hcard_r : ((H.erase v).card : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast card_erase_le.trans hHcard
    exact h1.trans ((mul_le_mul_of_nonneg_right hcard_r (by positivity)).trans_eq
      (by field_simp [ht_pos.ne']))
  -- Bound 2: `w'(W ∪ {v}) ≤ t * Δ`.
  have hWv_wt : ∑ x ∈ insert v W, w' x ≤ (t : ℝ) * Δ := by
    by_cases hHe : (H.erase v).Nonempty
    · have hsub_nb : insert v W ⊆ H.biUnion fun u ↦ G'.neighborFinset u := by
        intro x hx
        rcases mem_insert.mp hx with hxv | hxW
        · rw [hxv]; obtain ⟨u₀, hu₀⟩ := hHe
          obtain ⟨⟨w₁, hw₁H⟩, hadj⟩ := exists_adj_of_connected_of_ne hHconn
            (u := ⟨v, hvH⟩) (v := ⟨u₀, (mem_erase.mp hu₀).2⟩)
            (fun h ↦ (mem_erase.mp hu₀).1 (congrArg Subtype.val h).symm)
          exact mem_biUnion.mpr ⟨w₁, hw₁H, (G'.mem_neighborFinset w₁ v).mpr hadj.symm⟩
        · obtain ⟨u, hu, hxu | hux⟩ := (mem_filter.mp hxW).2
          · rw [hxu]
            obtain ⟨⟨w₁, hw₁H⟩, hadj⟩ := exists_adj_of_connected_of_ne hHconn
              (u := ⟨u, (mem_erase.mp hu).2⟩) (v := ⟨v, hvH⟩)
              (fun h ↦ (mem_erase.mp hu).1 (congrArg Subtype.val h))
            exact mem_biUnion.mpr ⟨w₁, hw₁H, (G'.mem_neighborFinset w₁ u).mpr hadj.symm⟩
          · exact mem_biUnion.mpr ⟨u, (mem_erase.mp hu).2, (G'.mem_neighborFinset u x).mpr hux⟩
      have h1 : ∑ x ∈ insert v W, w' x ≤ (H.card : ℝ) * Δ :=
        ((sum_le_sum_of_subset_of_nonneg hsub_nb fun x _ _ ↦ hw' x).trans
          (sum_biUnion_le hw')).trans ((sum_le_sum fun u _ ↦
            sum_neighborFinset_le_maxWeightedDegree G' w' u).trans_eq
            (by dsimp only [Δ]; rw [sum_const, nsmul_eq_mul]))
      exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hHcard) hΔ_pos.le)
    · rw [not_nonempty_iff_eq_empty] at hHe
      have hW_empty : W = ∅ := filter_eq_empty_iff.mpr fun _ _ ⟨u, hu, _⟩ ↦
        notMem_empty u (hHe ▸ hu)
      rw [hW_empty, insert_empty_eq, sum_singleton]
      obtain ⟨u, hu⟩ : (G'.neighborFinset v).Nonempty := by
        by_contra h; rw [not_nonempty_iff_eq_empty] at h; rw [h, sum_empty] at hvΔ; linarith
      have hv_le_Δ : w' v ≤ Δ :=
        (single_le_sum (f := w') (fun x _ ↦ hw' x)
          ((G'.mem_neighborFinset u v).mpr ((G'.mem_neighborFinset v u).mp hu).symm)).trans
          (sum_neighborFinset_le_maxWeightedDegree G' w' u)
      nlinarith
  -- Apply the broom expansion lemma to `G'' = G' \ (Z ∪ Z' ∪ W)`.
  let U'' : Finset V' := univ \ (Z ∪ Z' ∪ W)
  have hv_U'' : v ∈ U'' := mem_sdiff.mpr ⟨mem_univ _, fun h ↦
    (mem_union.mp h).elim hv_not_ZZ' hv_not_W⟩
  let G'' : SimpleGraph U'' := G'.induce (U'' : Set V')
  let w'' : U'' → ℝ := fun u ↦ w' u.1
  rcases exists_rootedBroom_or_relDegenerate (m := m') hℓ'1 hd1
      ((G'.cliqueNum_induce_le _).trans hωG') (fun u ↦ hw' u.1)
      (hsub_induce hsubG' (U'' : Set V')) ⟨v, hv_U''⟩ with
    hB | ⟨X's, Y''s, hdisj'', hvX'', _, hwt'', hnb'', hdeg''⟩
  · obtain ⟨g_raw, hg_raw0⟩ := (hasRootedBroom_iff ..).mp hB
    let inc : G'' ↪g G_clean :=
      ⟨⟨fun x ↦ ⟨x.1, mem_sdiff.mpr ⟨mem_univ _, fun h ↦
          (mem_sdiff.mp x.2).2 (mem_union_left W h)⟩⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : U_clean → V') h)⟩, fun {_ _} ↦ Iff.rfl⟩
    refine ⟨inc.comp g_raw, Subtype.ext (congrArg (Subtype.val : U'' → V') hg_raw0),
      fun y hy u hu ↦ ?_⟩
    have hgy_U'' := (g_raw y).2
    have hgy_ne_v : (g_raw y).1 ≠ v := fun h ↦
      hy (g_raw.injective (Subtype.ext (h.trans (congrArg Subtype.val hg_raw0).symm)))
    have hgy_notW : (g_raw y).1 ∉ W := fun hW ↦ (mem_sdiff.mp hgy_U'').2 (mem_union_right _ hW)
    have hgy_in : (g_raw y).1 ∈ univ \ (Z ∪ Z' ∪ {v}) := mem_sdiff.mpr ⟨mem_univ _, fun h ↦
      (mem_union.mp h).elim (fun hZZ' ↦ (mem_sdiff.mp hgy_U'').2 (mem_union_left W hZZ'))
        fun hv' ↦ hgy_ne_v (mem_singleton.mp hv')⟩
    exact ⟨fun heq ↦ hgy_notW (mem_filter.mpr ⟨hgy_in, u, hu, Or.inl heq⟩),
      fun hadj ↦ hgy_notW (mem_filter.mpr ⟨hgy_in, u, hu, Or.inr hadj⟩)⟩
  · exfalso
    let X' : Finset V' := X's.map (valEmb _)
    let Y'' : Finset V' := Y''s.map (valEmb _)
    let Y' : Finset V' := Y'' ∪ Z ∪ Z' ∪ insert v W
    have hdisj_X'_Y' : Disjoint X' Y' := disjoint_left.mpr fun x hxX hxY ↦ by
      have hxnot := (mem_sdiff.mp (mem_map_val_iff.mp hxX).1).2
      simp only [Y', mem_union, mem_insert] at hxY
      rcases hxY with ((hxY'' | hxZ) | hxZ') | rfl | hxW
      · exact disjoint_left.mp hdisj'' (mem_map_val_iff.mp hxX).2 (mem_map_val_iff.mp hxY'').2
      · exact hxnot (mem_union_left W (mem_union_left Z' hxZ))
      · exact hxnot (mem_union_left W (mem_union_right Z hxZ'))
      · exact hvX'' (mem_map_val_iff.mp hxX).2
      · exact hxnot (mem_union_right _ hxW)
    have hSW_sub : S \ W ⊆ (G''.neighborFinset ⟨v, hv_U''⟩).map (valEmb _) := by
      intro x hx; obtain ⟨hxS, hxnotW⟩ := mem_sdiff.mp hx
      have hxU'' : x ∈ U'' := mem_sdiff.mpr ⟨mem_univ _, fun h ↦ by
        rw [hZ_def, hZ'_def] at h
        simp only [mem_union, mem_filter, mem_sdiff, mem_insert] at h
        rcases h with (⟨⟨_, h1⟩, _⟩ | ⟨_, h2⟩) | hxW
        exacts [h1 (Or.inr hxS), h2 hxS, hxnotW hxW]⟩
      exact mem_map_val_iff.mpr ⟨hxU'', (G''.mem_neighborFinset ⟨v, hv_U''⟩ ⟨x, hxU''⟩).mpr
        ((G'.mem_neighborFinset v x).mp (hS_sub hxS))⟩
    have hnb_ge : Δ / (2 * d) ≤ ∑ u ∈ G''.neighborFinset ⟨v, hv_U''⟩, w'' u := by
      have hpart : ∑ x ∈ S \ W, w' x + ∑ x ∈ W ∩ S, w' x = ∑ x ∈ S, w' x := by
        have hsd := Finset.sum_sdiff (f := w') (inter_subset_right (s₁ := W) (s₂ := S))
        rwa [show S \ (W ∩ S) = S \ W by ext x; simp] at hsd
      have hSW_le : ∑ x ∈ S \ W, w' x ≤ ∑ u ∈ G''.neighborFinset ⟨v, hv_U''⟩, w'' u :=
        (sum_le_sum_of_subset_of_nonneg hSW_sub fun x _ _ ↦ hw' x).trans_eq (by rw [sum_map]; rfl)
      have hΔ_half : Δ / (2 * d) ≤ (∑ x ∈ S, w' x) / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hsum_X' : ∑ u ∈ X', w' u = ∑ u ∈ X's, w'' u := by rw [sum_map]; rfl
    have hsum_X'Y'' : ∑ u ∈ X' ∪ Y'', w' u = ∑ u ∈ X's ∪ Y''s, w'' u := by
      rw [← map_union, sum_map]; rfl
    have hX'_nonneg : 0 ≤ ∑ u ∈ X', w' u := sum_nonneg fun u _ ↦ hw' u
    have hX'Y''_le : ∑ u ∈ X' ∪ Y'', w' u ≤ d * (2 : ℝ) ^ (2 * ℓ) * ∑ u ∈ X', w' u := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < d * (2 : ℝ) ^ (2 * ℓ'))] at hwt''
      have hpow : (2 : ℝ) ^ (2 * ℓ') ≤ (2 : ℝ) ^ (2 * ℓ) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [hsum_X'Y'', hsum_X']
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hd_pos.le)
        (hsum_X' ▸ hX'_nonneg)
      linarith
    have hΔ_le : Δ ≤ d ^ 2 * (2 : ℝ) ^ (2 * ℓ + 1) * ∑ u ∈ X', w' u := by
      have h1 : Δ / (2 * d) ≤ d * (2 : ℝ) ^ (2 * ℓ) * ∑ u ∈ X', w' u :=
        hnb_ge.trans (hnb''.trans (hsum_X'Y''.symm.trans_le hX'Y''_le))
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * d)] at h1
      have hpow1 : (2 : ℝ) ^ (2 * ℓ + 1) = 2 * (2 : ℝ) ^ (2 * ℓ) := by rw [pow_succ]; ring
      linarith [show d * (2 : ℝ) ^ (2 * ℓ) * (∑ u ∈ X', w' u) * (2 * d) =
        d ^ 2 * (2 : ℝ) ^ (2 * ℓ + 1) * ∑ u ∈ X', w' u by rw [hpow1]; ring]
    have hwt_X'Y' : ∑ u ∈ X' ∪ Y', w' u ≤ p * ∑ u ∈ X', w' u := by
      have hsub_u : X' ∪ Y' = ((X' ∪ Y'') ∪ Z) ∪ (Z' ∪ insert v W) := by
        ext x; simp only [Y', mem_union]
        exact ⟨fun h ↦ by rcases h with h | (((h | h) | h) | h) <;> simp [h],
          fun h ↦ by rcases h with ((h | h) | h) | (h | h) <;> simp [h]⟩
      have hsum_tot : ∑ u ∈ X' ∪ Y', w' u ≤ ∑ u ∈ X' ∪ Y'', w' u + (3 * (t : ℝ) + 1) * Δ := by
        rw [hsub_u]
        linarith [sum_union_le (A := (X' ∪ Y'') ∪ Z) (B := Z' ∪ insert v W) hw',
          sum_union_le (A := X' ∪ Y'') (B := Z) hw',
          sum_union_le (A := Z') (B := insert v W) hw']
      have hcoeff : d * (2 : ℝ) ^ (2 * ℓ) +
          (3 * (t : ℝ) + 1) * (d ^ 2 * (2 : ℝ) ^ (2 * ℓ + 1)) ≤ p := by
        have hpow1 : (2 : ℝ) ^ (2 * ℓ + 1) = 2 * (2 : ℝ) ^ (2 * ℓ) := by rw [pow_succ]; ring
        have hpow3 : (2 : ℝ) ^ (2 * ℓ + 3) = 8 * (2 : ℝ) ^ (2 * ℓ) := by
          rw [pow_add]; norm_num; ring
        have hstep : d + (3 * (t : ℝ) + 1) * (2 * d ^ 2) ≤ 8 * d ^ 2 * (t : ℝ) := by nlinarith
        have hmul := mul_le_mul_of_nonneg_right hstep (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * ℓ))
        dsimp only [p]; rw [hpow1, hpow3]; linarith
      linarith [mul_le_mul_of_nonneg_left hΔ_le (by positivity : (0 : ℝ) ≤ 3 * (t : ℝ) + 1),
        mul_le_mul_of_nonneg_right hcoeff hX'_nonneg]
    have hdeg_X' : IsRelDegenerate (G'.induce ((Y' : Set V')ᶜ)) (preVal _ X') (k_cur ^ m) := by
      refine isRelDegenerate_induce_nested_right (fun a haY' ↦ ?_) (fun b ↦ ?_)
        (fun a ↦ by
          simp only [X', mem_preimage, mem_map_val_iff]
          exact ⟨fun h ↦ ⟨a.1.2, h⟩, fun ⟨_, h⟩ ↦ h⟩)
        (isRelDegenerate_mono_d hdeg'' (Nat.pow_le_pow_right hk_cur1 hm'le))
      · have haU'' := (mem_sdiff.mp a.1.2).2; have ha_not := a.2
        simp only [Set.mem_compl_iff, mem_coe, mem_insert, Subtype.ext_iff] at ha_not
        dsimp only [Y', Y''] at haY'
        simp only [mem_coe, mem_union, mem_insert, mem_map_val_iff] at haY'
        rcases haY' with ((⟨_, h⟩ | h) | h) | h | h
        · exact ha_not (Or.inr h)
        · exact haU'' (mem_union_left W (mem_union_left Z' h))
        · exact haU'' (mem_union_left W (mem_union_right Z h))
        · exact ha_not (Or.inl h)
        · exact haU'' (mem_union_right _ h)
      · have hbU'' : b.1 ∈ U'' := mem_sdiff.mpr ⟨mem_univ _, fun h ↦ by
          simp only [mem_union] at h
          rcases h with (hZ | hZ') | hW
          · exact b.2 (mem_union_left _ (mem_union_left _ (mem_union_right _ hZ)))
          · exact b.2 (mem_union_left _ (mem_union_right _ hZ'))
          · exact b.2 (mem_union_right _ (mem_insert_of_mem hW))⟩
        exact ⟨hbU'', fun h ↦ (mem_insert.mp h).elim
          (fun hv_eq ↦ b.2 (mem_union_right _ (mem_insert.mpr
            (Or.inl (congrArg Subtype.val hv_eq)))))
          (fun hY'' ↦ b.2 (mem_union_left _ (mem_union_left _ (mem_union_left _
            (mem_map_val_iff.mpr ⟨hbU'', hY''⟩)))))⟩
    exact hno_ext X' Y' hdisj_X'_Y'
      ⟨v, mem_union_right X' (mem_union_right _ (mem_insert_self v W))⟩ hwt_X'Y' hdeg_X'

end Helpers

/-! ### 2. Weighted Linear Stable Sets for Multibrooms -/

section WeightedMultibroom

/-- Core inductive theorem proving `\label{lpmulti}` / `\label{lpmultiagain}` directly for the
canonical multibroom `multibroomGraph ℓ_fn m_fn`. -/
private theorem exists_weighted_indepSet_multibroomGraph.{v}
    {b : ℕ} (ℓ_fn m_fn : Fin b → ℕ) (hb : 1 ≤ b) (hℓ_fn : ∀ i, 1 ≤ ℓ_fn i) :
    ∀ k : ℕ, 1 ≤ k →
      ∃ c : ℝ, 0 < c ∧
        ∀ {V : Type v} [Fintype V] (G : SimpleGraph V),
          G.IsInducedSubgraphFree (multibroomGraph ℓ_fn m_fn) → G.CliqueFree (k + 1) →
          ∀ (w : V → ℝ), (∀ u : V, 0 ≤ w u) →
            ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ c * ∑ u : V, w u ≤ ∑ u ∈ S, w u := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · refine ⟨1, zero_lt_one, fun {V} _ G _ hcl w _ ↦ ⟨univ, ?_, by simp⟩⟩
      classical
      intro u _ v _ huv hadj
      exact hcl {u, v} ⟨fun a ha b hb hab ↦ by
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          first | exact absurd rfl hab | exact hadj | exact hadj.symm, card_pair huv⟩
    obtain ⟨c', hc'_pos, hIH⟩ := ih hk_pos
    let d : ℝ := max c'⁻¹ 1
    have hd1 : 1 ≤ d := le_max_right _ _
    have hd_pos : 0 < d := by linarith
    have hc'inv_le : c'⁻¹ ≤ d := le_max_left _ _
    let ℓ : ℕ := univ.sup ℓ_fn; let m : ℕ := univ.sup m_fn
    have hℓ_ge : ∀ i : Fin b, ℓ_fn i ≤ ℓ := fun i ↦ le_sup (f := ℓ_fn) (mem_univ i)
    have hm_ge : ∀ i : Fin b, m_fn i ≤ m := fun i ↦ le_sup (f := m_fn) (mem_univ i)
    let i0 : Fin b := ⟨0, hb⟩
    have hℓ1 : 1 ≤ ℓ := (hℓ_fn i0).trans (hℓ_ge i0)
    let t : ℕ := Fintype.card (Option (Σ i : Fin b, Fin (ℓ_fn i) ⊕ Fin (m_fn i)))
    have ht2 : 2 ≤ t := by
      let x0 : Option (Σ i : Fin b, Fin (ℓ_fn i) ⊕ Fin (m_fn i)) := none
      let x1 : Option (Σ i : Fin b, Fin (ℓ_fn i) ⊕ Fin (m_fn i)) :=
        some ⟨i0, Sum.inl ⟨0, hℓ_fn i0⟩⟩
      have hle : ({x0, x1} : Finset _).card ≤ (univ : Finset _).card := card_le_univ _
      rw [card_pair (by simp [x0, x1]), card_univ] at hle; exact hle
    have ht_real : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
    let k_cur : ℕ := k + 1
    have hk_cur1 : 1 ≤ k_cur := by omega
    let p : ℝ := d ^ 2 * (2 : ℝ) ^ (2 * ℓ + 3) * (t : ℝ)
    have hp_pos : 0 < p := by positivity
    have hp1 : 1 ≤ p := by
      have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * ℓ + 3) := one_le_pow₀ (by norm_num)
      have hd2 : (1 : ℝ) ≤ d ^ 2 := by nlinarith
      have h12 : (1 : ℝ) ≤ d ^ 2 * (2 : ℝ) ^ (2 * ℓ + 3) := by nlinarith
      dsimp only [p]; nlinarith
    let c : ℝ := (p * (((k_cur ^ m : ℕ) : ℝ) + 1))⁻¹
    refine ⟨c, by positivity, fun {V} _ G hGfree hGcl w hw ↦ ?_⟩
    classical
    have hωG : G.cliqueNum ≤ k_cur := cliqueNum_le_of_cliqueFree hGcl
    have hsubG : ∀ (A : Finset V), (G.induce (A : Set V)).cliqueNum < k_cur →
        ∃ I : Finset V, I ⊆ A ∧ G.IsIndepSet (I : Set V) ∧
          (∑ u ∈ A, w u) / d ≤ ∑ u ∈ I, w u := fun A hA ↦ by
      obtain ⟨Is, hIs_ind, hIs_wt⟩ := hIH (G.induce (A : Set V)) (hGfree.induce _)
        (cliqueFree_of_cliqueNum_lt hA) (fun u ↦ w u.1) (fun u ↦ hw u.1)
      refine ⟨Is.map (valEmb _), fun x hx ↦ (mem_map_val_iff.mp hx).1,
        fun _ ha _ hb hab hadj ↦ hIs_ind (mem_map_val_iff.mp ha).2 (mem_map_val_iff.mp hb).2
          (fun h ↦ hab (congrArg Subtype.val h)) hadj, ?_⟩
      have hsumA : ∑ u : (A : Set V), w u.1 = ∑ u ∈ A, w u :=
        sum_bij (fun u _ ↦ u.1) (fun u _ ↦ u.2) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun x hx ↦ ⟨⟨x, hx⟩, mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      have hsumI : ∑ u ∈ Is.map (valEmb _), w u = ∑ u ∈ Is, w u.1 := by rw [sum_map]; rfl
      rw [hsumI, div_le_iff₀ hd_pos]
      have h1 : ∑ u ∈ A, w u ≤ c'⁻¹ * ∑ u ∈ Is, w u.1 := by
        rw [← hsumA]
        have := mul_le_mul_of_nonneg_left hIs_wt (inv_nonneg.mpr hc'_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hc'_pos.ne', one_mul] at this
      exact h1.trans ((mul_le_mul_of_nonneg_right hc'inv_le
        (sum_nonneg fun u _ ↦ hw u.1)).trans_eq (mul_comm _ _))
    -- Choose disjoint `X, Y ⊆ V` maximizing `|X ∪ Y|` with `w(X ∪ Y) ≤ p * w(X)` and
    -- `X` relatively `k_cur^m`-degenerate in `G \ Y`.
    let Ppred : Finset V × Finset V → Prop := fun q ↦ Disjoint q.1 q.2 ∧
      ∑ u ∈ q.1 ∪ q.2, w u ≤ p * ∑ u ∈ q.1, w u ∧
      IsRelDegenerate (G.induce ((q.2 : Set V)ᶜ)) (preVal _ q.1) (k_cur ^ m)
    let P_set : Finset (Finset V × Finset V) := (univ : Finset (Finset V × Finset V)).filter Ppred
    have hP_ne : P_set.Nonempty := ⟨(∅, ∅), mem_filter.mpr ⟨mem_univ _, disjoint_empty_left _,
      by simp, by simpa [preVal] using isRelDegenerate_empty _ _⟩⟩
    obtain ⟨⟨X, Y⟩, hXY_mem, hXY_max⟩ := exists_max_image P_set (fun q ↦ (q.1 ∪ q.2).card) hP_ne
    obtain ⟨hXY_disj, hXY_wt, hXY_deg⟩ := (mem_filter.mp hXY_mem).2
    dsimp only at hXY_disj hXY_wt hXY_deg hXY_max
    -- If `X ∪ Y = univ`, extract a heavy independent set from the `k_cur^m`-degenerate `G[X]`.
    by_cases hfull : X ∪ Y = univ
    · let Xsub : Finset ((Y : Set V)ᶜ : Set V) := preVal ((Y : Set V)ᶜ) X
      let Xset : Set ((Y : Set V)ᶜ : Set V) := (Xsub : Set ((Y : Set V)ᶜ : Set V))
      have hX_deg :
          ((G.induce ((Y : Set V)ᶜ)).induce Xset).IsSubgraphDegenerate (k_cur ^ m) :=
        isRelDegenerate_isSubgraphDegenerate_induce hXY_deg
      obtain ⟨Ss, hSs_ind, hSs_wt⟩ :=
        exists_weighted_indepSet_of_isSubgraphDegenerate hX_deg (fun u : Xset ↦ w u.1.1)
      let S : Finset V := Ss.image (fun u : Xset ↦ u.1.1)
      have hsumS : ∑ u ∈ S, w u = ∑ u ∈ Ss, w u.1.1 :=
        sum_image fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h)
      have hsumX : ∑ u : Xset, w u.1.1 = ∑ u ∈ X, w u :=
        sum_bij (fun u _ ↦ u.1.1) (fun u _ ↦ mem_preimage.mp u.2)
          (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))
          (fun x hx ↦ ⟨⟨⟨x, disjoint_left.mp hXY_disj hx⟩, mem_preimage.mpr hx⟩, mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      refine ⟨S, fun a ha b hb hab hadj ↦ ?_, ?_⟩
      · simp only [S, coe_image, Set.mem_image, mem_coe] at ha hb
        obtain ⟨a', ha', rfl⟩ := ha; obtain ⟨b', hb', rfl⟩ := hb
        exact hSs_ind ha' hb' (fun h ↦ hab (congrArg (fun z : Xset ↦ z.1.1) h)) hadj
      · rw [hsumS]; rw [hsumX] at hSs_wt; rw [hfull] at hXY_wt
        have hkm_pos : (0 : ℝ) < ((k_cur ^ m : ℕ) : ℝ) + 1 := by positivity
        have h1 : (∑ u : V, w u) / p ≤ ∑ u ∈ X, w u := by rw [div_le_iff₀ hp_pos]; linarith
        have h2 : (∑ u : V, w u) / (p * (((k_cur ^ m : ℕ) : ℝ) + 1)) ≤
            (∑ u ∈ X, w u) / (((k_cur ^ m : ℕ) : ℝ) + 1) := by
          rw [← div_div]; exact div_le_div_of_nonneg_right h1 hkm_pos.le
        exact (show c * ∑ u : V, w u = _ by simp [c, div_eq_inv_mul]).trans_le (h2.trans hSs_wt)
    -- Otherwise `G' = G \ (X ∪ Y)` is nonempty; derive a contradiction by embedding `T` into `G'`.
    exfalso
    let U : Finset V := univ \ (X ∪ Y)
    have hU_ne : U.Nonempty := by
      by_contra h; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h
      exact hfull (Subset.antisymm (subset_univ _) h)
    let V' := ↥(U : Set V)
    have : Nonempty V' := ⟨⟨hU_ne.choose, hU_ne.choose_spec⟩⟩
    let G' : SimpleGraph V' := G.induce (U : Set V)
    let w' : V' → ℝ := fun u ↦ w u.1
    have hw' : ∀ u : V', 0 ≤ w' u := fun u ↦ hw u.1
    have hno_ext : ∀ (X' Y' : Finset V'), Disjoint X' Y' → (X' ∪ Y').Nonempty →
        ∑ u ∈ X' ∪ Y', w' u ≤ p * ∑ u ∈ X', w' u →
        IsRelDegenerate (G'.induce ((Y' : Set V')ᶜ)) (preVal _ X') (k_cur ^ m) → False := by
      intro X' Y' hdisj' hne' hwt' hdeg'
      let XV : Finset V := X'.map (valEmb _); let YV : Finset V := Y'.map (valEmb _)
      have hXV_U : XV ⊆ U := fun x hx ↦ (mem_map_val_iff.mp hx).1
      have hYV_U : YV ⊆ U := fun x hx ↦ (mem_map_val_iff.mp hx).1
      have hdisj_X_XV : Disjoint X XV := disjoint_sdiff.mono subset_union_left hXV_U
      have hdisj_X_YV : Disjoint X YV := disjoint_sdiff.mono subset_union_left hYV_U
      have hdisj_Y_XV : Disjoint Y XV := disjoint_sdiff.mono subset_union_right hXV_U
      have hdisj_XV_YV : Disjoint XV YV := disjoint_left.mpr fun _ h1 h2 ↦
        disjoint_left.mp hdisj' (mem_map_val_iff.mp h1).2 (mem_map_val_iff.mp h2).2
      have hdisj_big : Disjoint (X ∪ Y) (XV ∪ YV) :=
        disjoint_sdiff.mono_right (union_subset hXV_U hYV_U)
      have hrearr : (X ∪ XV) ∪ (Y ∪ YV) = (X ∪ Y) ∪ (XV ∪ YV) := by
        ext u; simp only [mem_union]
        exact ⟨fun h ↦ by rcases h with (h | h) | (h | h) <;> simp [h],
          fun h ↦ by rcases h with (h | h) | (h | h) <;> simp [h]⟩
      have hcard_le := hXY_max (X ∪ XV, Y ∪ YV) (mem_filter.mpr ⟨mem_univ _,
        disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hXY_disj, hdisj_X_YV⟩,
          disjoint_union_right.mpr ⟨hdisj_Y_XV.symm, hdisj_XV_YV⟩⟩,
        by rw [hrearr, sum_union hdisj_big, sum_union hdisj_X_XV,
            show ∑ u ∈ XV, w u = ∑ u ∈ X', w' u by rw [sum_map]; rfl,
            show ∑ u ∈ XV ∪ YV, w u = ∑ u ∈ X' ∪ Y', w' u by rw [← map_union, sum_map]; rfl]
           linarith,
        multibroom_extend_relDegenerate hXY_deg hdeg'⟩)
      dsimp only at hcard_le
      rw [hrearr, card_union_of_disjoint hdisj_big, ← map_union, card_map] at hcard_le
      have hpos : 0 < (X' ∪ Y').card := card_pos.mpr hne'
      omega
    -- (a) Every vertex in `V'` has strictly positive weight.
    have hw'_pos : ∀ u : V', 0 < w' u := fun u ↦ by
      by_contra hle; push Not at hle
      exact hno_ext ∅ {u} (disjoint_empty_left _) (by simp)
        (by simp [le_antisymm hle (hw' u)]) (by simpa [preVal] using isRelDegenerate_empty _ _)
    -- (b) Choose `v ∈ V'` maximizing weighted degree `Δ = Δ(G', w')`; then `Δ > 0`.
    let Δ : ℝ := maxWeightedDegree G' w'
    obtain ⟨v, hvΔ⟩ := exists_eq_maxWeightedDegree G' w'
    change ∑ u ∈ G'.neighborFinset v, w' u = Δ at hvΔ
    have hΔ_pos : 0 < Δ := by
      by_contra hle; push Not at hle
      have hΔ0 : Δ = 0 := le_antisymm hle (maxWeightedDegree_nonneg G' hw')
      have hNv_empty : G'.neighborFinset v = ∅ := by
        by_contra hne
        obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.mpr hne
        linarith [hw'_pos u, single_le_sum (f := w') (fun x _ ↦ hw' x) hu]
      exact hno_ext {v} ∅ (disjoint_empty_right _) (by simp) (by simp; nlinarith [hw' v])
        (isRelDegenerate_mono_d
          (isRelDegenerate_singleton_of_neighbor_subset (by simp [hNv_empty])) (Nat.zero_le _))
    -- (c) Pick a stable set `S ⊆ N_{G'}(v)` with `d * w'(S) ≥ Δ`.
    have hsubG' := hsub_induce hsubG (U : Set V)
    have hωG' : G'.cliqueNum ≤ k_cur := (G.cliqueNum_induce_le _).trans hωG
    obtain ⟨S, hS_sub, hS_ind, hS_wt⟩ := hsubG' (G'.neighborFinset v)
      (cliqueNum_induce_neighborFinset_lt hωG' v)
    rw [hvΔ] at hS_wt
    have hΔ_le_dS : Δ ≤ d * ∑ u ∈ S, w' u := by rwa [div_le_iff₀ hd_pos, mul_comm] at hS_wt
    have hS_pos : 0 < ∑ u ∈ S, w' u := by nlinarith
    -- (d) Every vertex `u ∈ S` has weight `< w'(S) / (2 * t)`.
    have hS_small : ∀ u ∈ S, w' u < (∑ x ∈ S, w' x) / (2 * (t : ℝ)) := fun u huS ↦ by
      by_contra hge; push Not at hge
      have h1 : ∑ x ∈ S, w' x ≤ 2 * (t : ℝ) * w' u := by
        rwa [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (t : ℝ)), mul_comm] at hge
      have hΔ_le_u : Δ ≤ 2 * d * (t : ℝ) * w' u := by nlinarith
      have hpow : (32 : ℝ) ≤ (2 : ℝ) ^ (2 * ℓ + 3) := by
        exact_mod_cast Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2) (by omega : 5 ≤ 2 * ℓ + 3)
      have hp_ge : 1 + 2 * d * (t : ℝ) ≤ p := by
        have hd2 : d ≤ d ^ 2 := by nlinarith
        have hdt : 1 ≤ d ^ 2 * (t : ℝ) := by nlinarith
        dsimp only [p]; nlinarith
      have hdisj_u : Disjoint ({u} : Finset V') (G'.neighborFinset u) :=
        disjoint_singleton_left.mpr (G'.notMem_neighborFinset_self u)
      refine hno_ext {u} (G'.neighborFinset u) hdisj_u (by simp) ?_
        (isRelDegenerate_mono_d (isRelDegenerate_singleton_of_neighbor_subset Subset.rfl)
          (Nat.zero_le _))
      rw [sum_union hdisj_u, sum_singleton]
      have hnb_le := sum_neighborFinset_le_maxWeightedDegree G' w' u
      change ∑ x ∈ G'.neighborFinset u, w' x ≤ Δ at hnb_le; nlinarith [hw' u]
    -- (e) Define `Z` and `Z'`, and bound `w'(Z) ≤ 2 * t * Δ`, `w'(Z') ≤ Δ`.
    let Z : Finset V' := (univ \ insert v S).filter fun z ↦
      (∑ x ∈ S, w' x) / (2 * (t : ℝ)) ≤ ∑ x ∈ G'.neighborFinset z ∩ S, w' x
    let Z' : Finset V' := G'.neighborFinset v \ S
    have hZ_wt : ∑ z ∈ Z, w' z ≤ 2 * (t : ℝ) * Δ := multibroom_double_count hw' hS_pos ht_pos
    have hZ'_wt : ∑ z ∈ Z', w' z ≤ Δ :=
      (sum_le_sum_of_subset_of_nonneg sdiff_subset fun z _ _ ↦ hw' z).trans_eq hvΔ
    have hv_not_ZZ' : v ∉ Z ∪ Z' := by
      simp only [Z, Z', mem_union, mem_filter, mem_sdiff, mem_insert, mem_neighborFinset]
      rintro (⟨⟨_, h⟩, _⟩ | ⟨h, _⟩); exacts [h (Or.inl trivial), G'.loopless.irrefl v h]
    -- (f)–(g) Apply Claim (1) inductively `b` times to embed `multibroomGraph ℓ_fn m_fn`.
    let U_clean : Finset V' := univ \ (Z ∪ Z')
    let G_clean : SimpleGraph U_clean := G'.induce (U_clean : Set V')
    have hv_clean : v ∈ U_clean := mem_sdiff.mpr ⟨mem_univ _, hv_not_ZZ'⟩
    have hembed : ∀ r : ℕ, r ≤ b →
        ∃ f : (multibroomGraph ℓ_fn m_fn).induce (multibroomPrefix ℓ_fn m_fn r) ↪g G_clean,
          f ⟨none, trivial⟩ = ⟨v, hv_clean⟩ := by
      intro r
      induction r with
      | zero =>
        intro _
        have honly : ∀ x : multibroomPrefix ℓ_fn m_fn 0, x = ⟨none, trivial⟩ := by
          rintro ⟨_ | ⟨i, _⟩, hx⟩; · rfl
          · exact absurd hx (Nat.not_lt_zero _)
        refine ⟨⟨⟨fun _ ↦ ⟨v, hv_clean⟩, fun a b' _ ↦ (honly a).trans (honly b').symm⟩,
          fun {a b'} ↦ by rw [honly a, honly b']; simp⟩, rfl⟩
      | succ r ihr =>
        intro hr
        obtain ⟨f, hf0⟩ := ihr (by omega)
        let H : Finset V' := univ.image fun x ↦ (f x).1
        have hvH : v ∈ H := mem_image.mpr ⟨⟨none, trivial⟩, mem_univ _, congrArg Subtype.val hf0⟩
        have hHcard : H.card ≤ t :=
          card_image_le.trans (card_univ.trans_le (Fintype.card_subtype_le _))
        have hHdisj : Disjoint H (Z ∪ Z') := disjoint_left.mpr fun _ hu hZZ' ↦ by
          obtain ⟨x, -, rfl⟩ := mem_image.mp hu; exact (mem_sdiff.mp (f x).2).2 hZZ'
        have hHconn : (G'.induce (H : Set V')).Connected := by
          let toH : (multibroomGraph ℓ_fn m_fn).induce (multibroomPrefix ℓ_fn m_fn r) →g
              G'.induce (H : Set V') :=
            ⟨fun x ↦ ⟨(f x).1, mem_image_of_mem _ (mem_univ x)⟩,
              fun {x y} hadj ↦ f.map_rel_iff.mpr hadj⟩
          refine { nonempty := ⟨⟨v, hvH⟩⟩, preconnected := fun a b' ↦ ?_ }
          obtain ⟨xa, -, hxa⟩ := mem_image.mp a.2; obtain ⟨xb, -, hxb⟩ := mem_image.mp b'.2
          obtain ⟨p⟩ := connected_induce_multibroomPrefix hℓ_fn r xa xb
          exact ⟨(Subtype.ext hxa : toH xa = a) ▸ (Subtype.ext hxb : toH xb = b') ▸ p.map toH⟩
        let idx : Fin b := ⟨r, hr⟩
        obtain ⟨g, hg0, hg_disj⟩ := multibroom_claim1 hw' hk_cur1 ht_real hd1 hωG' hsubG' hno_ext
          hvΔ hΔ_pos hS_sub hS_ind hΔ_le_dS hS_small rfl rfl hZ_wt hZ'_wt hv_not_ZZ'
          hvH hHcard hHdisj hHconn (hℓ_fn idx) (hℓ_ge idx) (hm_ge idx)
        refine extend_multibroomPrefix hr (hℓ_fn idx) f hf0 g hg0 fun y hy x hx ↦ ?_
        obtain ⟨hne, hno⟩ := hg_disj y hy (f x).1 (mem_erase.mpr
          ⟨fun h ↦ hx (congrArg Subtype.val (f.injective ((Subtype.ext h).trans hf0.symm))),
            mem_image_of_mem _ (mem_univ x)⟩)
        exact ⟨fun h ↦ hne (congrArg Subtype.val h), hno⟩
    obtain ⟨f_all, -⟩ := hembed b le_rfl
    have hpref_univ : multibroomPrefix ℓ_fn m_fn b = Set.univ := by
      ext x; rcases x with _ | ⟨i, _⟩
      · simp [multibroomPrefix]
      · simp [multibroomPrefix]
    let e_all : multibroomGraph ℓ_fn m_fn ≃g
        (multibroomGraph ℓ_fn m_fn).induce (multibroomPrefix ℓ_fn m_fn b) :=
      ⟨⟨fun x ↦ ⟨x, hpref_univ ▸ Set.mem_univ x⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩,
        fun {_ _} ↦ Iff.rfl⟩
    exact hGfree ⟨((Embedding.induce (U : Set V)).comp
      (Embedding.induce (U_clean : Set V'))).comp (f_all.comp e_all.toEmbedding)⟩

/-- **Weighted linear stable sets for multibrooms (`\label{lpmulti}` / `\label{lpmultiagain}`).**
For every multibroom `T` and every integer `k ≥ 1`, there exists `c > 0` such that every finite
`{T, K_{k+1}}`-free graph `G` equipped with any nonnegative vertex weighting `w : V(G) → ℝ≥0`
contains a stable set `S` with `w(S) ≥ c · w(G)`. -/
theorem exists_weighted_indepSet_of_isMultibroom.{u, v}
    {W : Type u} {T : SimpleGraph W} (hT : IsMultibroom T)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type v} [Fintype V] (G : SimpleGraph V),
        G.IsInducedSubgraphFree T → G.CliqueFree (k + 1) →
        ∀ (w : V → ℝ), (∀ u : V, 0 ≤ w u) →
          ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧
            c * ∑ u : V, w u ≤ ∑ u ∈ S, w u := by
  obtain ⟨b, ℓ_fn, m_fn, hb, hℓ_fn, ⟨eT⟩⟩ := (isMultibroom_iff T).mp hT
  obtain ⟨c, hc, h⟩ := exists_weighted_indepSet_multibroomGraph.{v} ℓ_fn m_fn hb hℓ_fn k hk
  exact ⟨c, hc, fun G hfree hcl w hw ↦
    h G ((Iso.isInducedSubgraphFree_iff_right G eT).mp hfree) hcl w hw⟩

end WeightedMultibroom

/-! ### 3. Linear Stable Sets and Fractional Colouring Corollaries -/

section MainCorollaries

/-- **Linear-sized stable sets for multibrooms.** For every multibroom
`T` and every integer `k ≥ 1`, there exists `c > 0` such that every finite `{T, K_{k+1}}`-free
graph `G` satisfies `α(G) ≥ c · |V(G)|`. -/
theorem exists_pos_mul_card_le_indepNum_of_isMultibroom.{u, v}
    {W : Type u} {T : SimpleGraph W} (hT : IsMultibroom T)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type v} [Fintype V] (G : SimpleGraph V),
        G.IsInducedSubgraphFree T → G.CliqueFree (k + 1) →
        c * (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ) := by
  obtain ⟨c, hc, h⟩ := exists_weighted_indepSet_of_isMultibroom.{u, v} hT hk
  refine ⟨c, hc, fun {V} _ G hfree hcl ↦ ?_⟩
  obtain ⟨S, hSind, hSwt⟩ := h G hfree hcl (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at hSwt
  exact hSwt.trans (by exact_mod_cast hSind.card_le_indepNum)

/-- **LP-duality equivalence (Section 3, lines 610–623).** For any forbidden graph `T` and `k : ℕ`,
having a uniform upper bound `χ*(G) ≤ c` (`c > 1`) on the fractional chromatic number of all finite
`{T, K_{k+1}}`-free graphs is equivalent to having a uniform constant `c' > 0` such that every
nonnegative weighting of every finite `{T, K_{k+1}}`-free graph admits a stable set carrying at
least fraction `c'` of the total weight. -/
theorem fracmultibrooms_iff_lpmulti.{u, v}
    {W : Type u} (T : SimpleGraph W) (k : ℕ) :
    (∃ c : ℝ, 1 < c ∧
      ∀ {V : Type v} [Fintype V] (G : SimpleGraph V),
        G.IsInducedSubgraphFree T → G.CliqueFree (k + 1) →
        G.fractionalChromaticNumber ≤ c) ↔
    (∃ c : ℝ, 0 < c ∧
      ∀ {V : Type v} [Fintype V] (G : SimpleGraph V),
        G.IsInducedSubgraphFree T → G.CliqueFree (k + 1) →
        ∀ (w : V → ℝ), (∀ u : V, 0 ≤ w u) →
          ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧
            c * ∑ u : V, w u ≤ ∑ u ∈ S, w u) := by
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C⁻¹, inv_pos.mpr (by linarith), fun G hfree hcl ↦
      (G.fractionalChromaticNumber_le_iff_forall_weighted_indepSet (by linarith)).mp
        (h G hfree hcl)⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨max c⁻¹ 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun G hfree hcl ↦
      (G.fractionalChromaticNumber_le_of_forall_weighted_indepSet hc (h G hfree hcl)).trans
        (le_max_left _ _)⟩

/-- **Fractional Gyárfás–Sumner theorem for multibrooms.** For every
multibroom `T` and every integer `k ≥ 1`, there exists `c > 1` such that `χ*(G) ≤ c` for every
finite `{T, K_{k+1}}`-free graph `G`. -/
theorem exists_fractionalChromaticNumber_le_of_isMultibroom.{u, v}
    {W : Type u} {T : SimpleGraph W} (hT : IsMultibroom T)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : ℝ, 1 < c ∧
      ∀ {V : Type v} [Fintype V] (G : SimpleGraph V),
        G.IsInducedSubgraphFree T → G.CliqueFree (k + 1) →
        G.fractionalChromaticNumber ≤ c :=
  (fracmultibrooms_iff_lpmulti.{u, v} T k).mpr
    (exists_weighted_indepSet_of_isMultibroom.{u, v} hT hk)

/-- Canonical `SimpleGraph.MultiColorable` form of `\label{fracmultibrooms}`. For every
multibroom `T` and every integer `k ≥ 1`, there exists `c > 1` such that every finite
`{T, K_{k+1}}`-free graph `G` is `(a, b)`-multicolorable for some `1 ≤ a`, `1 ≤ b` with
`a / b ≤ c`. -/
theorem exists_multiColorable_of_isMultibroom.{u, v}
    {W : Type u} {T : SimpleGraph W} (hT : IsMultibroom T)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : ℝ, 1 < c ∧
      ∀ {V : Type v} [Fintype V] (G : SimpleGraph V),
        G.IsInducedSubgraphFree T → G.CliqueFree (k + 1) →
        ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ G.MultiColorable a b ∧ (a : ℝ) / (b : ℝ) ≤ c := by
  obtain ⟨c, hc, h⟩ := exists_fractionalChromaticNumber_le_of_isMultibroom.{u, v} hT hk
  exact ⟨c, hc, fun G hfree hcl ↦ exists_multiColorable_le (by linarith) (h G hfree hcl)⟩

/-- **`(a, b)`-fractional colouring form of `\label{fracmultibrooms}`.** For every multibroom `T`
and every integer `k ≥ 1`, there exists `c > 1` such that every finite `{T, K_{k+1}}`-free graph
`G` admits an `(a, b)`-fractional colouring with `a / b ≤ c`. -/
theorem exists_hasABFractionalColoring_of_isMultibroom.{u, v}
    {W : Type u} {T : SimpleGraph W} (hT : IsMultibroom T)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : ℝ, 1 < c ∧
      ∀ {V : Type v} [Fintype V] (G : SimpleGraph V),
        G.IsInducedSubgraphFree T → G.CliqueFree (k + 1) →
        ∃ a b : ℕ, G.HasABFractionalColoring a b ∧ (a : ℝ) / (b : ℝ) ≤ c := by
  obtain ⟨c, hc, h⟩ := exists_multiColorable_of_isMultibroom.{u, v} hT hk
  exact ⟨c, hc, fun G hfree hcl ↦
    let ⟨a, b, ha, hb, hm, hle⟩ := h G hfree hcl
    ⟨a, b, hm.hasABFractionalColoring ha hb, hle⟩⟩

end MainCorollaries

end Papers.arxiv_2409_09397
