/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Meike Weiß and Alice C. Niemeyer, "Strong Embeddings of 3-Connected Cubic Planar Graphs on
Surfaces of non-negative Euler Characteristic", arXiv:2407.17972 (Discrete Mathematics &
Theoretical Computer Science, vol. 28:3, 2026, dmtcs:16872, DOI: 10.46298/dmtcs.16872),
https://arxiv.org/abs/2407.17972. Original paper copyright (c) 2024-2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.GraphMinor.PlanarAccessFace
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation
public import Papers.arxiv_2407_17972.TargetSubgraphs

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/-!
# The $k$-Prism Graph, Its Spherical Bipyramid Dual, and Strong $K_{2,r}$ Subgraph Counts

Constructs the $k$-prism graph `prismGraph k` on `Bool × Fin k` (inner and outer $k$-cycles joined
by $k$ spoke edges, as in Figure 14 of `arXiv:2407.17972`) and its $k$-bipyramid dual graph
`bipyramidGraph k` on `Bool ⊕ Fin k`. For all $k \ge 3$, we establish cubic regularity
(`prismGraph_isRegularOfDegree_three`), $3$-vertex-connectivity
(`prismGraph_isVertexConnected_three`), an explicit spherical rotation map `prismRotMap`
(`prismRotMap_isSpherical`), planarity (`prismGraph_isWagnerPlanar`), the dual isomorphism
`prismDualIso : dualGraph (prismRotMap hk) ≃g bipyramidGraph k`, and an injective family
`bipyramidK2rSubgraph k` yielding at least $\binom{k}{r}$ strong-$K_{2,r}$ subgraphs whenever
$3 \le r$ (`choose_le_card_strongK2m_bipyramid`, `choose_le_card_strongK2m_prismDual`).

## Main declarations

* `Papers.«arxiv-2407.17972».prismGraph`, `Papers.«arxiv-2407.17972».bipyramidGraph`,
  `Papers.«arxiv-2407.17972».prismGraph_card_verts`.
* `Papers.«arxiv-2407.17972».prismGraph_isRegularOfDegree_three`,
  `Papers.«arxiv-2407.17972».prismGraph_isVertexConnected_three`,
  `Papers.«arxiv-2407.17972».prismGraph_isWagnerPlanar`.
* `Papers.«arxiv-2407.17972».prismRotMap`, `Papers.«arxiv-2407.17972».prismRotMap_isSpherical`,
  `Papers.«arxiv-2407.17972».prismPlanarRotation`, `Papers.«arxiv-2407.17972».prismFaceEquiv`,
  `Papers.«arxiv-2407.17972».prismDualIso`.
* `Papers.«arxiv-2407.17972».bipyramidK2rSubgraph`,
  `Papers.«arxiv-2407.17972».bipyramidK2rSubgraph_injective`,
  `Papers.«arxiv-2407.17972».bipyramidK2rSubgraphIso`,
  `Papers.«arxiv-2407.17972».bipyramidK2rSubgraph_isStrongK2m`,
  `Papers.«arxiv-2407.17972».bipyramidK2rSubgraph_pair_isStrongK2m`,
  `Papers.«arxiv-2407.17972».bipyramidK2rSubgraph_four_isStrongK2m`,
  `Papers.«arxiv-2407.17972».choose_le_card_strongK2m_bipyramid`,
  `Papers.«arxiv-2407.17972».choose_le_card_strongK2m_prismDual`.

## Source correspondence

* `main_final.tex`: Section 4, Theorem 23 (`L563-575`) and `Figures/Exponential_Subgraphs.tex`.
-/

public section

namespace Papers.arxiv_2407_17972

open SimpleGraph Equiv TauCeti

/-! ### 1. Cyclic Step Helpers and Definitions of `prismGraph` and `bipyramidGraph` -/

private def cycNext {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.1 + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩

private def cycPrev {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.1 + k - 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩

private lemma add_one_mod_eq {k : ℕ} (i : Fin k) :
    (i.1 + 1) % k = if i.1 + 1 = k then 0 else i.1 + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma add_sub_one_mod_eq {k : ℕ} (i : Fin k) :
    (i.1 + k - 1) % k = if i.1 = 0 then k - 1 else i.1 - 1 := by
  split_ifs with h
  · rw [h, zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · have heq : i.1 + k - 1 = (i.1 - 1) + k := by omega
    rw [heq, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)

@[simp] private lemma cycNext_cycPrev {k : ℕ} (i : Fin k) : cycNext (cycPrev i) = i := by
  ext; simp only [cycNext, cycPrev, add_sub_one_mod_eq]; split_ifs with h
  · rw [show k - 1 + 1 = k by omega, Nat.mod_self, h]
  · rw [show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]

@[simp] private lemma cycPrev_cycNext {k : ℕ} (i : Fin k) : cycPrev (cycNext i) = i := by
  ext; simp only [cycPrev, cycNext, add_one_mod_eq]; split_ifs with h
  · rw [show 0 + k - 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]
  · rw [show i.1 + 1 + k - 1 = i.1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

private lemma add_one_mod_eq_iff_eq_cycNext {k : ℕ} (i j : Fin k) :
    (i.1 + 1) % k = j.1 ↔ j = cycNext i := by
  simp [Fin.ext_iff, cycNext, eq_comm]

private lemma add_one_mod_eq_iff_eq_cycPrev {k : ℕ} (i j : Fin k) :
    (j.1 + 1) % k = i.1 ↔ j = cycPrev i := by
  simp only [Fin.ext_iff, cycPrev, add_one_mod_eq, add_sub_one_mod_eq]; split_ifs <;> omega

private lemma cycNext_ne_self {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : cycNext i ≠ i := by
  simp only [ne_eq, Fin.ext_iff, cycNext, add_one_mod_eq]; split_ifs <;> omega

private lemma cycPrev_ne_self {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : cycPrev i ≠ i := by
  simp only [ne_eq, Fin.ext_iff, cycPrev, add_sub_one_mod_eq]; split_ifs <;> omega

private lemma cycNext_ne_cycPrev {k : ℕ} (hk : 3 ≤ k) (i : Fin k) : cycNext i ≠ cycPrev i := by
  simp only [ne_eq, Fin.ext_iff, cycNext, cycPrev, add_one_mod_eq, add_sub_one_mod_eq]
  split_ifs <;> omega

/-- The $k$-prism graph on `Bool × Fin k`: vertices `(false, i)` and `(true, i)` form the inner
and outer $k$-cycles respectively, joined by spoke edges `(false, i) - (true, i)`. -/
def prismGraph (k : ℕ) : SimpleGraph (Bool × Fin k) where
  Adj u v :=
    (u.1 ≠ v.1 ∧ u.2 = v.2) ∨
      (u.1 = v.1 ∧ ((u.2.1 + 1) % k = v.2.1 ∨ (v.2.1 + 1) % k = u.2.1) ∧ u.2 ≠ v.2)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hb, hi⟩ | ⟨hb, hmod, hne⟩
    · exact Or.inl ⟨hb.symm, hi.symm⟩
    · exact Or.inr ⟨hb.symm, hmod.symm, hne.symm⟩⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨hb, _⟩ | ⟨_, _, hne⟩ <;> [exact hb rfl; exact hne rfl]⟩

theorem prismGraph_adj_def (k : ℕ) :
    (prismGraph k).Adj = fun u v ↦
      (u.1 ≠ v.1 ∧ u.2 = v.2) ∨
        (u.1 = v.1 ∧ ((u.2.1 + 1) % k = v.2.1 ∨ (v.2.1 + 1) % k = u.2.1) ∧ u.2 ≠ v.2) := by
  rfl

@[grind =]
theorem prismGraph_adj_iff {k : ℕ} {u v : Bool × Fin k} :
    (prismGraph k).Adj u v ↔
      (u.1 ≠ v.1 ∧ u.2 = v.2) ∨
        (u.1 = v.1 ∧ ((u.2.1 + 1) % k = v.2.1 ∨ (v.2.1 + 1) % k = u.2.1) ∧ u.2 ≠ v.2) := by
  rfl

/-- Decidable adjacency instance on `prismGraph k`. -/
instance instDecidableRelPrismGraphAdj (k : ℕ) : DecidableRel (prismGraph k).Adj :=
  fun _ _ ↦ decidable_of_iff _ prismGraph_adj_iff.symm

theorem prismGraph_adj_mk_iff {k : ℕ} {b₁ b₂ : Bool} {i j : Fin k} :
    (prismGraph k).Adj (b₁, i) (b₂, j) ↔
      (b₁ ≠ b₂ ∧ i = j) ∨
        (b₁ = b₂ ∧ ((i.1 + 1) % k = j.1 ∨ (j.1 + 1) % k = i.1) ∧ i ≠ j) := by
  rfl

@[simp, grind =] theorem prismGraph_adj_false_true {k : ℕ} (i j : Fin k) :
    (prismGraph k).Adj (false, i) (true, j) ↔ i = j := by simp [prismGraph_adj_mk_iff]

@[simp, grind =] theorem prismGraph_adj_true_false {k : ℕ} (i j : Fin k) :
    (prismGraph k).Adj (true, i) (false, j) ↔ i = j := by simp [prismGraph_adj_mk_iff]

@[simp] theorem prismGraph_adj_not_left {k : ℕ} (b : Bool) (i : Fin k) :
    (prismGraph k).Adj (!b, i) (b, i) :=
  prismGraph_adj_mk_iff.mpr (Or.inl ⟨Bool.not_ne_self b, rfl⟩)

@[simp] theorem prismGraph_adj_not_right {k : ℕ} (b : Bool) (i : Fin k) :
    (prismGraph k).Adj (b, i) (!b, i) :=
  prismGraph_adj_mk_iff.mpr (Or.inl ⟨(Bool.not_ne_self b).symm, rfl⟩)

@[simp, grind =] theorem prismGraph_adj_same_iff {k : ℕ} (b : Bool) (i j : Fin k) :
    (prismGraph k).Adj (b, i) (b, j) ↔
      ((i.1 + 1) % k = j.1 ∨ (j.1 + 1) % k = i.1) ∧ i ≠ j := by simp [prismGraph_adj_mk_iff]

private lemma prismGraph_adj_same_eq_cyc {k : ℕ} (hk : 2 ≤ k) (b : Bool) (i j : Fin k) :
    (prismGraph k).Adj (b, i) (b, j) ↔ j = cycNext i ∨ j = cycPrev i := by
  rw [prismGraph_adj_same_iff, add_one_mod_eq_iff_eq_cycNext, add_one_mod_eq_iff_eq_cycPrev]
  refine ⟨fun h ↦ h.1, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨Or.inl rfl, (cycNext_ne_self hk i).symm⟩
  · exact ⟨Or.inr rfl, (cycPrev_ne_self hk i).symm⟩

/-- The $k$-bipyramid graph on `Bool ⊕ Fin k`: two non-adjacent pole vertices `.inl false` and
`.inl true` are adjacent to all $k$ equatorial cycle vertices `.inr i` (`i : Fin k`). -/
def bipyramidGraph (k : ℕ) : SimpleGraph (Bool ⊕ Fin k) where
  Adj u v := match u, v with
    | .inl _, .inl _ => False | .inl _, .inr _ => True | .inr _, .inl _ => True
    | .inr i, .inr j => i ≠ j ∧ ((i.1 + 1) % k = j.1 ∨ (j.1 + 1) % k = i.1)
  symm := ⟨fun u v h ↦ match u, v, h with
    | .inl _, .inl _, h => h
    | .inl _, .inr _, _ => trivial
    | .inr _, .inl _, _ => trivial
    | .inr _, .inr _, h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by rcases u with _ | i <;> [exact h; exact h.1 rfl]⟩

theorem bipyramidGraph_adj_def (k : ℕ) :
    (bipyramidGraph k).Adj = fun u v ↦ match u, v with
      | .inl _, .inl _ => False | .inl _, .inr _ => True | .inr _, .inl _ => True
      | .inr i, .inr j => i ≠ j ∧ ((i.1 + 1) % k = j.1 ∨ (j.1 + 1) % k = i.1) := by rfl

theorem bipyramidGraph_adj_iff {k : ℕ} {u v : Bool ⊕ Fin k} :
    (bipyramidGraph k).Adj u v ↔ match u, v with
      | .inl _, .inl _ => False | .inl _, .inr _ => True | .inr _, .inl _ => True
      | .inr i, .inr j => i ≠ j ∧ ((i.1 + 1) % k = j.1 ∨ (j.1 + 1) % k = i.1) := by rfl

@[simp] theorem bipyramidGraph_adj_inl_inl {k : ℕ} (b₁ b₂ : Bool) :
    ¬ (bipyramidGraph k).Adj (.inl b₁) (.inl b₂) := by rw [bipyramidGraph_adj_iff]; exact id

@[simp] theorem bipyramidGraph_adj_inl_inr {k : ℕ} (b : Bool) (i : Fin k) :
    (bipyramidGraph k).Adj (.inl b) (.inr i) := by rw [bipyramidGraph_adj_iff]; trivial

@[simp] theorem bipyramidGraph_adj_inr_inl {k : ℕ} (i : Fin k) (b : Bool) :
    (bipyramidGraph k).Adj (.inr i) (.inl b) := by rw [bipyramidGraph_adj_iff]; trivial

@[simp, grind =] theorem bipyramidGraph_adj_inr_inr {k : ℕ} (i j : Fin k) :
    (bipyramidGraph k).Adj (.inr i) (.inr j) ↔
      i ≠ j ∧ ((i.1 + 1) % k = j.1 ∨ (j.1 + 1) % k = i.1) := by rfl

/-- Decidable adjacency instance on `bipyramidGraph k`. -/
instance instDecidableRelBipyramidGraphAdj (k : ℕ) : DecidableRel (bipyramidGraph k).Adj :=
  fun u v ↦ by
    rcases u with b₁ | i <;> rcases v with b₂ | j
    · exact isFalse (bipyramidGraph_adj_inl_inl b₁ b₂)
    · exact isTrue (bipyramidGraph_adj_inl_inr b₁ j)
    · exact isTrue (bipyramidGraph_adj_inr_inl i b₂)
    · exact decidable_of_iff _ (bipyramidGraph_adj_inr_inr i j).symm

/-! ### 2. Cubic Regularity and $3$-Vertex-Connectivity of `prismGraph` -/

/-- The vertex count of `prismGraph k` is `2 * k`. -/
theorem prismGraph_card_verts (k : ℕ) : Fintype.card (Bool × Fin k) = 2 * k := by simp

/-- For `k ≥ 3`, `prismGraph k` is cubic (`IsRegularOfDegree 3`). -/
theorem prismGraph_isRegularOfDegree_three {k : ℕ} (hk : 3 ≤ k) :
    (prismGraph k).IsRegularOfDegree 3 := by
  rintro ⟨b, i⟩
  have hnbhd : (prismGraph k).neighborFinset (b, i) =
      {(!b, i), (b, cycNext i), (b, cycPrev i)} := by
    ext ⟨b', j⟩
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    by_cases hb : b = b'
    · subst hb
      rw [prismGraph_adj_same_eq_cyc (by omega)]
      have hne : b ≠ !b := (Bool.not_ne_self b).symm
      simp [hne]
    · have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
      subst hb'
      simp [prismGraph_adj_mk_iff, Bool.not_ne_self b, eq_comm]
  rw [← card_neighborFinset_eq_degree, hnbhd]
  have h12 : (!b, i) ∉ ({(b, cycNext i), (b, cycPrev i)} : Finset (Bool × Fin k)) := by
    simp [Bool.not_ne_self b]
  have h23 : (b, cycNext i) ≠ (b, cycPrev i) := by simp [cycNext_ne_cycPrev hk i]
  rw [Finset.card_insert_of_notMem h12, Finset.card_pair h23]

private lemma cycNext_iterate_val {k : ℕ} (x₀ : Fin k) :
    ∀ m : ℕ, ((cycNext^[m]) (cycNext x₀)).1 = (x₀.1 + 1 + m) % k
  | 0 => rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply']
    change (((cycNext^[m]) (cycNext x₀)).1 + 1) % k = _
    rw [cycNext_iterate_val x₀ m, Nat.mod_add_mod, Nat.add_assoc]

private lemma cycle_step_ne {k : ℕ} (x₀ : Fin k) {t : ℕ} (ht : t < k - 1) :
    (cycNext^[t]) (cycNext x₀) ≠ x₀ := by
  intro hEq
  have hv := congrArg Fin.val hEq
  rw [cycNext_iterate_val x₀ t] at hv
  by_cases hlt : x₀.1 + 1 + t < k
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have hsub : x₀.1 + 1 + t = (x₀.1 + 1 + t - k) + k := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma exists_cycle_step_eq {k : ℕ} (hk : 3 ≤ k) (x₀ i : Fin k) (hi : i ≠ x₀) :
    ∃ t : ℕ, t < k - 1 ∧ (cycNext^[t]) (cycNext x₀) = i := by
  have hne : i.1 ≠ x₀.1 := Fin.val_ne_of_ne hi
  refine ⟨if x₀.1 < i.1 then i.1 - x₀.1 - 1 else i.1 + k - x₀.1 - 1, by split_ifs <;> omega, ?_⟩
  ext; rw [cycNext_iterate_val]; split_ifs with hlt
  · rw [show x₀.1 + 1 + (i.1 - x₀.1 - 1) = i.1 by omega, Nat.mod_eq_of_lt i.2]
  · rw [show x₀.1 + 1 + (i.1 + k - x₀.1 - 1) = i.1 + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

private lemma cycle_reachable_of_atMostOne {k : ℕ} (hk : 3 ≤ k) {s : Set (Bool × Fin k)}
    (b : Bool) {x₀ : Fin k} (hx₀ : ∀ j : Fin k, (b, j) ∈ s → j = x₀)
    {i₁ i₂ : Fin k} (hi₁ : (b, i₁) ∉ s) (hi₂ : (b, i₂) ∉ s) :
    ((prismGraph k).induce sᶜ).Reachable ⟨(b, i₁), hi₁⟩ ⟨(b, i₂), hi₂⟩ := by
  have hbase : (b, cycNext x₀) ∉ s := fun hm ↦ cycNext_ne_self (by omega) x₀ (hx₀ _ hm)
  suffices hreach : ∀ (i : Fin k) (hi : (b, i) ∉ s),
      ((prismGraph k).induce sᶜ).Reachable ⟨(b, cycNext x₀), hbase⟩ ⟨(b, i), hi⟩ from
    (hreach i₁ hi₁).symm.trans (hreach i₂ hi₂)
  intro i hi
  by_cases hix : i = x₀
  · subst hix
    exact Adj.reachable ((prismGraph_adj_same_eq_cyc (by omega) b _ _).mpr
      (Or.inr (cycPrev_cycNext i).symm))
  · obtain ⟨t, ht, hteq⟩ := exists_cycle_step_eq hk x₀ i hix
    have hstep : ∀ m : ℕ, (hm : m < k - 1) →
        ((prismGraph k).induce sᶜ).Reachable ⟨(b, cycNext x₀), hbase⟩
          ⟨(b, (cycNext^[m]) (cycNext x₀)), fun hmem ↦ cycle_step_ne x₀ hm (hx₀ _ hmem)⟩ := by
      intro m
      induction m with
      | zero => exact fun _ ↦ Reachable.refl _
      | succ m ih =>
        intro hm
        have hadj : ((prismGraph k).induce sᶜ).Adj
            ⟨(b, (cycNext^[m]) (cycNext x₀)), fun hmem ↦ cycle_step_ne x₀ (by omega) (hx₀ _ hmem)⟩
            ⟨(b, (cycNext^[m + 1]) (cycNext x₀)),
              fun hmem ↦ cycle_step_ne x₀ hm (hx₀ _ hmem)⟩ := by
          change (prismGraph k).Adj (b, (cycNext^[m]) (cycNext x₀))
            (b, (cycNext^[m + 1]) (cycNext x₀))
          rw [Function.iterate_succ_apply', prismGraph_adj_same_eq_cyc (by omega)]
          exact Or.inl rfl
        exact (ih (by omega)).trans hadj.reachable
    convert hstep t ht using 1
    exact Subtype.ext (Prod.ext rfl hteq.symm)

private lemma not_three_mem_of_encard_lt_three {α : Type*} {s : Set α} (hs : s.encard < 3)
    {a b c : α} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  have hsub : ({a, b, c} : Set α) ⊆ s := by rintro x (rfl | rfl | rfl) <;> assumption
  have hle := Set.encard_le_encard hsub
  rw [Set.encard_insert_of_notMem (by simp [hab, hac]),
    Set.encard_insert_of_notMem (by simp [hbc]), Set.encard_singleton] at hle
  exact not_le_of_gt hs hle

/-- For `k ≥ 3`, `prismGraph k` is $3$-vertex-connected. -/
theorem prismGraph_isVertexConnected_three {k : ℕ} (hk : 3 ≤ k) :
    (prismGraph k).IsVertexConnected 3 := by
  rw [isVertexConnected_iff]
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, prismGraph_card_verts]
    exact_mod_cast (by omega : 4 ≤ 2 * k)
  · by_cases hboth : ∀ b : Bool, ∃ x₀ : Fin k, ∀ j : Fin k, (b, j) ∈ s → j = x₀
    · obtain ⟨xf, hxf⟩ := hboth false
      obtain ⟨xt, hxt⟩ := hboth true
      have hex : ∃ i₀ : Fin k, i₀ ≠ xf ∧ i₀ ≠ xt := by
        by_cases h0 : (⟨0, by omega⟩ : Fin k) ≠ xf ∧ (⟨0, by omega⟩ : Fin k) ≠ xt
        · exact ⟨⟨0, by omega⟩, h0⟩
        · by_cases h1 : (⟨1, by omega⟩ : Fin k) ≠ xf ∧ (⟨1, by omega⟩ : Fin k) ≠ xt
          · exact ⟨⟨1, by omega⟩, h1⟩
          · refine ⟨⟨2, by omega⟩, ?_⟩
            simp only [ne_eq, not_and_or, Classical.not_not, Fin.ext_iff] at h0 h1 ⊢; omega
      obtain ⟨i₀, hi₀f, hi₀t⟩ := hex
      have hmf : (false, i₀) ∉ s := fun hm ↦ hi₀f (hxf i₀ hm)
      have hmt : (true, i₀) ∉ s := fun hm ↦ hi₀t (hxt i₀ hm)
      have hspoke : ((prismGraph k).induce sᶜ).Reachable ⟨(false, i₀), hmf⟩ ⟨(true, i₀), hmt⟩ :=
        Adj.reachable (prismGraph_adj_not_right false i₀)
      have hreach : ∀ u : (sᶜ : Set (Bool × Fin k)),
          ((prismGraph k).induce sᶜ).Reachable ⟨(false, i₀), hmf⟩ u := by
        rintro ⟨⟨_ | _, j⟩, hj⟩
        · exact cycle_reachable_of_atMostOne hk false hxf hmf hj
        · exact hspoke.trans (cycle_reachable_of_atMostOne hk true hxt hmt hj)
      exact fun u v ↦ (hreach u).symm.trans (hreach v)
    · push Not at hboth
      obtain ⟨b₁, hb₁⟩ := hboth
      have htwo : ∃ j₁ j₂ : Fin k, j₁ ≠ j₂ ∧ (b₁, j₁) ∈ s ∧ (b₁, j₂) ∈ s := by
        by_cases hemp : ∃ j₁ : Fin k, (b₁, j₁) ∈ s
        · obtain ⟨j₁, hj₁⟩ := hemp; obtain ⟨j₂, hj₂, hne⟩ := hb₁ j₁
          exact ⟨j₁, j₂, Ne.symm hne, hj₁, hj₂⟩
        · exact False.elim (let ⟨j, hj, _⟩ := hb₁ ⟨0, by omega⟩; hemp ⟨j, hj⟩)
      obtain ⟨j₁, j₂, hj12, hj₁s, hj₂s⟩ := htwo
      have hclean : ∀ j : Fin k, (!b₁, j) ∉ s := fun j hjs ↦
        not_three_mem_of_encard_lt_three hs hjs hj₁s hj₂s
          (fun h ↦ Bool.not_ne_self b₁ (congrArg Prod.fst h))
          (fun h ↦ Bool.not_ne_self b₁ (congrArg Prod.fst h))
          (fun h ↦ hj12 (congrArg Prod.snd h))
      let i₀ : Fin k := ⟨0, by omega⟩
      have hbase : (!b₁, i₀) ∉ s := hclean i₀
      have htriv : ∀ j : Fin k, (!b₁, j) ∈ s → j = i₀ := fun j hj ↦ False.elim (hclean j hj)
      have hreach : ∀ u : (sᶜ : Set (Bool × Fin k)),
          ((prismGraph k).induce sᶜ).Reachable ⟨(!b₁, i₀), hbase⟩ u := by
        rintro ⟨⟨b, j⟩, hj⟩
        by_cases hb : b = !b₁
        · subst hb; exact cycle_reachable_of_atMostOne hk (!b₁) htriv hbase hj
        · have hb' : b = b₁ := by revert hb; cases b <;> cases b₁ <;> decide
          subst b
          have hadj : ((prismGraph k).induce sᶜ).Adj ⟨(!b₁, j), hclean j⟩ ⟨(b₁, j), hj⟩ :=
            prismGraph_adj_not_left b₁ j
          exact (cycle_reachable_of_atMostOne hk (!b₁) htriv hbase (hclean j)).trans hadj.reachable
      exact fun u v ↦ (hreach u).symm.trans (hreach v)

/-- For `k ≥ 3`, `prismGraph k` is connected. -/
theorem prismGraph_connected {k : ℕ} (hk : 3 ≤ k) : (prismGraph k).Connected :=
  (prismGraph_isVertexConnected_three hk).connected (by decide)

/-! ### 3. Explicit Spherical Rotation Map, Planarity, and Bipyramid Dual Isomorphism -/

private lemma permCongr_zpow {α β : Type*} (e : α ≃ β) (σ : Perm α) (n : ℤ) :
    e.permCongr σ ^ n = e.permCongr (σ ^ n) := by
  induction n using Int.induction_on with
  | zero => ext b; simp
  | succ n ih => rw [zpow_add_one, zpow_add_one, ih, Equiv.permCongr_mul]
  | pred n ih =>
    have hinv : (e.permCongr σ)⁻¹ = e.permCongr σ⁻¹ :=
      inv_eq_of_mul_eq_one_right (by rw [← Equiv.permCongr_mul, mul_inv_cancel]; ext; simp)
    rw [zpow_sub_one, zpow_sub_one, ih, hinv, Equiv.permCongr_mul]

private inductive DartKind | spoke | next | prev deriving DecidableEq

private def dartKindEquivFin3 : DartKind ≃ Fin 3 where
  toFun | .spoke => 0 | .next => 1 | .prev => 2
  invFun | 0 => .spoke | 1 => .next | 2 => .prev
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance instFiniteDartKind : Finite DartKind :=
  Finite.of_equiv (Fin 3) dartKindEquivFin3.symm

private def dartSndModel {k : ℕ} (b : Bool) (i : Fin k) : DartKind → Bool × Fin k
  | .spoke => (!b, i) | .next => (b, cycNext i) | .prev => (b, cycPrev i)

private lemma adj_dartSndModel {k : ℕ} (hk : 3 ≤ k) (b : Bool) (i : Fin k) (kd : DartKind) :
    (prismGraph k).Adj (b, i) (dartSndModel b i kd) := by
  cases kd
  · exact prismGraph_adj_not_right b i
  · exact (prismGraph_adj_same_eq_cyc (by omega) b i _).mpr (Or.inl rfl)
  · exact (prismGraph_adj_same_eq_cyc (by omega) b i _).mpr (Or.inr rfl)

private def prismDartEquiv {k : ℕ} (hk : 3 ≤ k) :
    (Bool × Fin k × DartKind) ≃ (prismGraph k).Dart where
  toFun x := ⟨((x.1, x.2.1), dartSndModel x.1 x.2.1 x.2.2), adj_dartSndModel hk x.1 x.2.1 x.2.2⟩
  invFun d :=
    (d.fst.1, d.fst.2,
      if d.snd.1 != d.fst.1 then .spoke
      else if d.snd.2 == cycNext d.fst.2 then .next else .prev)
  left_inv := by
    rintro ⟨b, i, _ | _ | _⟩
    · simp [dartSndModel]
    · simp [dartSndModel]
    · simp [dartSndModel, (cycNext_ne_cycPrev hk i).symm]
  right_inv d := by
    rcases d with ⟨⟨⟨b, i⟩, ⟨b', j⟩⟩, hadj⟩
    rw [prismGraph_adj_mk_iff] at hadj
    refine Dart.ext _ _ (Prod.ext rfl ?_)
    rcases hadj with ⟨hb, hi⟩ | ⟨hb, hmod, _⟩
    · have hb' : b' = !b := by revert hb; cases b <;> cases b' <;> decide
      subst hb' hi; simp [dartSndModel]
    · subst hb
      rcases hmod with hnext | hprev
      · obtain rfl := (add_one_mod_eq_iff_eq_cycNext i j).mp hnext
        simp [dartSndModel]
      · obtain rfl := (add_one_mod_eq_iff_eq_cycPrev i j).mp hprev
        simp [dartSndModel, (cycNext_ne_cycPrev hk i).symm]

private def rotModel (k : ℕ) : Perm (Bool × Fin k × DartKind) where
  toFun
    | (false, i, .prev) => (false, i, .next) | (false, i, .next) => (false, i, .spoke)
    | (false, i, .spoke) => (false, i, .prev) | (true, i, .prev) => (true, i, .spoke)
    | (true, i, .spoke) => (true, i, .next) | (true, i, .next) => (true, i, .prev)
  invFun
    | (false, i, .next) => (false, i, .prev) | (false, i, .spoke) => (false, i, .next)
    | (false, i, .prev) => (false, i, .spoke) | (true, i, .spoke) => (true, i, .prev)
    | (true, i, .next) => (true, i, .spoke) | (true, i, .prev) => (true, i, .next)
  left_inv := by rintro ⟨_ | _, _, _ | _ | _⟩ <;> rfl
  right_inv := by rintro ⟨_ | _, _, _ | _ | _⟩ <;> rfl

private lemma rotModel_fst {k : ℕ} (x : Bool × Fin k × DartKind) :
    (rotModel k x).1 = x.1 ∧ (rotModel k x).2.1 = x.2.1 := by
  rcases x with ⟨_ | _, _, _ | _ | _⟩ <;> exact ⟨rfl, rfl⟩

private def symmModel (k : ℕ) : Perm (Bool × Fin k × DartKind) where
  toFun
    | (b, i, .spoke) => (!b, i, .spoke)
    | (b, i, .next) => (b, cycNext i, .prev)
    | (b, i, .prev) => (b, cycPrev i, .next)
  invFun
    | (b, i, .spoke) => (!b, i, .spoke)
    | (b, i, .next) => (b, cycNext i, .prev)
    | (b, i, .prev) => (b, cycPrev i, .next)
  left_inv := by rintro ⟨_, _, _ | _ | _⟩ <;> simp
  right_inv := by rintro ⟨_, _, _ | _ | _⟩ <;> simp

private lemma prismDartEquiv_symmModel {k : ℕ} (hk : 3 ≤ k) (x : Bool × Fin k × DartKind) :
    prismDartEquiv hk (symmModel k x) = (prismDartEquiv hk x).symm := by
  rcases x with ⟨_, _, _ | _ | _⟩ <;>
    exact Dart.ext _ _ (by simp [prismDartEquiv, symmModel, dartSndModel, Dart.symm])

private lemma permCongr_symmModel {k : ℕ} (hk : 3 ≤ k) :
    (prismDartEquiv hk).permCongr (symmModel k) = paDartSymm (prismGraph k) := by
  ext d : 1
  obtain ⟨x, rfl⟩ := (prismDartEquiv hk).surjective d
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, prismDartEquiv_symmModel, paDartSymm_apply]

/-- Explicit spherical rotation map on `prismGraph k` (`k ≥ 3`), with opposite cyclic orientations
on the inner (`false`) and outer (`true`) $k$-cycles so that the map has two $k$-gon faces and $k$
spoke-quadrilateral faces. -/
def prismRotMap {k : ℕ} (hk : 3 ≤ k) : RotationMap (prismGraph k) where
  rot := (prismDartEquiv hk).permCongr (rotModel k)
  fst_rot d := by
    obtain ⟨x, rfl⟩ := (prismDartEquiv hk).surjective d
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact Prod.ext (rotModel_fst x).1 (rotModel_fst x).2
  sameCycle_rot {d₁ d₂} hfst := by
    obtain ⟨⟨b₁, i₁, kd₁⟩, rfl⟩ := (prismDartEquiv hk).surjective d₁
    obtain ⟨⟨b₂, i₂, kd₂⟩, rfl⟩ := (prismDartEquiv hk).surjective d₂
    cases Prod.mk.inj hfst with
    | intro hb hi =>
      subst hb hi
      have hsc : (rotModel k).SameCycle (b₁, i₁, kd₁) (b₁, i₁, kd₂) := by
        rcases b₁ with _ | _ <;> rcases kd₁ with _ | _ | _ <;> rcases kd₂ with _ | _ | _ <;>
          first | exact ⟨(0 : ℕ), rfl⟩ | exact ⟨(1 : ℕ), rfl⟩ | exact ⟨(2 : ℕ), rfl⟩
      obtain ⟨n, hn⟩ := hsc
      exact ⟨n, by rw [permCongr_zpow, Equiv.permCongr_apply, Equiv.symm_apply_apply, hn]⟩

private def faceModel (k : ℕ) : Perm (Bool × Fin k × DartKind) := rotModel k * symmModel k

private lemma prismRotMap_facePerm_eq {k : ℕ} (hk : 3 ≤ k) :
    (prismRotMap hk).facePerm = (prismDartEquiv hk).permCongr (faceModel k) := by
  change (prismDartEquiv hk).permCongr (rotModel k) * paDartSymm (prismGraph k) = _
  rw [← permCongr_symmModel hk, ← Equiv.permCongr_mul]; rfl

private def dartFaceLabel {k : ℕ} : Bool × Fin k × DartKind → Bool ⊕ Fin k
  | (false, _, .next) => .inl false | (true, _, .prev) => .inl true
  | (false, i, .prev) => .inr (cycPrev i) | (false, i, .spoke) => .inr i
  | (true, i, .next) => .inr i | (true, i, .spoke) => .inr (cycPrev i)

private def faceRepModel {k : ℕ} (hk : 3 ≤ k) : Bool ⊕ Fin k → Bool × Fin k × DartKind
  | .inl false => (false, ⟨0, by omega⟩, .next)
  | .inl true => (true, ⟨0, by omega⟩, .prev)
  | .inr j => (false, j, .spoke)

private lemma dartFaceLabel_faceRepModel {k : ℕ} (hk : 3 ≤ k) (w : Bool ⊕ Fin k) :
    dartFaceLabel (faceRepModel hk w) = w := by rcases w with (_ | _) | _ <;> rfl

private lemma dartFaceLabel_faceModel {k : ℕ} (x : Bool × Fin k × DartKind) :
    dartFaceLabel (faceModel k x) = dartFaceLabel x := by
  rcases x with ⟨_ | _, _, _ | _ | _⟩ <;> simp [faceModel, rotModel, symmModel, dartFaceLabel]

private lemma dartFaceLabel_faceModel_zpow {k : ℕ} (n : ℤ) (x : Bool × Fin k × DartKind) :
    dartFaceLabel (((faceModel k) ^ n) x) = dartFaceLabel x := by
  induction n using Int.induction_on generalizing x with
  | zero => rfl
  | succ n ih => rw [zpow_add_one, Perm.mul_apply, ih, dartFaceLabel_faceModel]
  | pred n ih =>
    rw [zpow_sub_one, Perm.mul_apply, ih]
    have h := dartFaceLabel_faceModel ((faceModel k).symm x)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

private lemma sameCycle_faceRepModel {k : ℕ} (hk : 3 ≤ k) (x : Bool × Fin k × DartKind) :
    (faceModel k).SameCycle (faceRepModel hk (dartFaceLabel x)) x := by
  have hk0 : 0 < k := by omega
  rcases x with ⟨_ | _, i, _ | _ | _⟩
  · exact ⟨0, rfl⟩
  · have hiter : ∀ m : ℕ, (hm : m < k) →
        ((faceModel k) ^ (m : ℤ)) (false, ⟨0, hk0⟩, .next) = (false, ⟨m, hm⟩, .next) := by
      intro m
      induction m with
      | zero => exact fun _ ↦ rfl
      | succ m ih =>
        intro hm
        rw [show ((m + 1 : ℕ) : ℤ) = 1 + (m : ℤ) by omega, zpow_add, zpow_one, Perm.mul_apply,
          ih (by omega)]
        simp [faceModel, rotModel, symmModel, cycNext, Nat.mod_eq_of_lt hm]
    exact ⟨(i.1 : ℤ), hiter i.1 i.2⟩
  · refine ⟨(3 : ℕ), ?_⟩
    simp [faceRepModel, dartFaceLabel, pow_succ, Perm.mul_apply, faceModel, rotModel, symmModel]
  · refine ⟨(2 : ℕ), ?_⟩
    simp [faceRepModel, dartFaceLabel, pow_succ, Perm.mul_apply, faceModel, rotModel, symmModel]
  · exact ⟨(1 : ℕ), rfl⟩
  · have hiter : ∀ m : ℕ, (hm : m < k) →
        ((faceModel k) ^ (-(m : ℤ))) (true, ⟨0, hk0⟩, .prev) = (true, ⟨m, hm⟩, .prev) := by
      intro m
      induction m with
      | zero => exact fun _ ↦ rfl
      | succ m ih =>
        intro hm
        rw [show -((m + 1 : ℕ) : ℤ) = (-1 : ℤ) + -(m : ℤ) by omega, zpow_add, zpow_neg_one,
          Perm.mul_apply, ih (by omega)]
        have hprev : faceModel k (true, ⟨m + 1, hm⟩, .prev) = (true, ⟨m, by omega⟩, .prev) := by
          simp [faceModel, rotModel, symmModel, cycPrev, add_sub_one_mod_eq]
        exact (faceModel k).injective (by rw [Perm.inv_def, Equiv.apply_symm_apply, hprev])
    exact ⟨-(i.1 : ℤ), hiter i.1 i.2⟩

private lemma sameCycle_faceModel_iff {k : ℕ} (hk : 3 ≤ k) (x y : Bool × Fin k × DartKind) :
    (faceModel k).SameCycle x y ↔ dartFaceLabel x = dartFaceLabel y :=
  ⟨fun ⟨n, h⟩ ↦ h ▸ (dartFaceLabel_faceModel_zpow n x).symm, fun hEq ↦
    (sameCycle_faceRepModel hk x).symm.trans (hEq ▸ sameCycle_faceRepModel hk y)⟩

private lemma sameCycle_facePerm_iff {k : ℕ} (hk : 3 ≤ k) (d₁ d₂ : (prismGraph k).Dart) :
    (prismRotMap hk).facePerm.SameCycle d₁ d₂ ↔
      dartFaceLabel ((prismDartEquiv hk).symm d₁) =
        dartFaceLabel ((prismDartEquiv hk).symm d₂) := by
  rw [prismRotMap_facePerm_eq hk, ← sameCycle_faceModel_iff hk]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, (prismDartEquiv hk).injective ?_⟩
    rw [permCongr_zpow, Equiv.permCongr_apply] at hn
    rw [Equiv.apply_symm_apply]
    exact hn
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [permCongr_zpow, Equiv.permCongr_apply, hn, Equiv.apply_symm_apply]⟩

/-- Equivalence between the faces of `prismRotMap hk` (`k ≥ 3`) and `Bool ⊕ Fin k`: `.inl false`
and `.inl true` are the inner and outer $k$-gon faces, and `.inr j` (`j : Fin k`) are the $k$
spoke-quadrilateral faces. -/
def prismFaceEquiv {k : ℕ} (hk : 3 ≤ k) : (prismRotMap hk).Face ≃ Bool ⊕ Fin k where
  toFun := Quotient.lift (fun d ↦ dartFaceLabel ((prismDartEquiv hk).symm d))
    fun d₁ d₂ hsc ↦ (sameCycle_facePerm_iff hk d₁ d₂).mp hsc
  invFun w := (prismRotMap hk).faceOf (prismDartEquiv hk (faceRepModel hk w))
  left_inv f := by
    induction f using Quotient.inductionOn with | _ d =>
    change (prismRotMap hk).faceOf
        (prismDartEquiv hk (faceRepModel hk (dartFaceLabel ((prismDartEquiv hk).symm d)))) =
      (prismRotMap hk).faceOf d
    rw [RotationMap.faceOf_eq_iff, sameCycle_facePerm_iff hk, Equiv.symm_apply_apply,
      dartFaceLabel_faceRepModel]
  right_inv w := by
    change dartFaceLabel ((prismDartEquiv hk).symm (prismDartEquiv hk (faceRepModel hk w))) = w
    rw [Equiv.symm_apply_apply, dartFaceLabel_faceRepModel]

private lemma prismGraph_card_dart {k : ℕ} (hk : 3 ≤ k) :
    Nat.card (prismGraph k).Dart = 6 * k := by
  rw [Nat.card_congr (prismDartEquiv hk).symm, Nat.card_prod, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.card_fin,
    Nat.card_congr dartKindEquivFin3, Nat.card_fin]
  ring

/-- For `k ≥ 3`, the explicit rotation map `prismRotMap hk` on `prismGraph k` is spherical. -/
theorem prismRotMap_isSpherical {k : ℕ} (hk : 3 ≤ k) : (prismRotMap hk).IsSpherical := by
  have hne : Nonempty (prismGraph k).Dart :=
    ⟨prismDartEquiv hk (false, ⟨0, by omega⟩, .spoke)⟩
  rw [(prismRotMap hk).isSpherical_iff_of_connected (prismGraph_connected hk)]
  have hrot : orbitCount (prismRotMap hk).rot = 2 * k := by
    rw [(prismRotMap hk).orbitCount_rot_eq_card
      (fun ⟨b, i⟩ ↦ ⟨(!b, i), prismGraph_adj_not_right b i⟩),
      Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.card_fin]
  have hdart := prismGraph_card_dart hk
  have hedge : orbitCount (paDartSymm (prismGraph k)) = 3 * k := by
    rw [RotationMap.orbitCount_dartSymmPerm_eq_card_edgeSet]
    have h2 := RotationMap.two_mul_card_edgeSet_eq_card_dart (prismGraph k)
    omega
  have hface : orbitCount (prismRotMap hk).facePerm = 2 + k := by
    rw [TauCeti.orbitCount_def]
    change Nat.card (prismRotMap hk).Face = 2 + k
    rw [Nat.card_congr (prismFaceEquiv hk), Nat.card_sum,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.card_fin]
  omega

/-- Genus-zero `PlanarRotation` structure on `prismGraph k` (`k ≥ 3`) induced by `prismRotMap`. -/
def prismPlanarRotation {k : ℕ} (hk : 3 ≤ k) : PlanarRotation (prismGraph k) where
  rot := (prismRotMap hk).rot
  fst_rot := (prismRotMap hk).fst_rot
  sameCycle_of_fst_eq _ _ h := (prismRotMap hk).sameCycle_rot h
  euler_eq_two := by
    have hne : Nonempty (prismGraph k).Dart :=
      ⟨prismDartEquiv hk (false, ⟨0, by omega⟩, .spoke)⟩
    have hsph := ((prismRotMap hk).isSpherical_iff_of_connected (prismGraph_connected hk)).mp
      (prismRotMap_isSpherical hk)
    have hrev : dartRev (prismGraph k) = paDartSymm (prismGraph k) := Equiv.ext fun _ ↦ rfl
    have hmul : orbitCount (dartRev (prismGraph k) * (prismRotMap hk).rot) =
        orbitCount (prismRotMap hk).facePerm := by
      rw [hrev, TauCeti.orbitCount_mul_comm]; rfl
    rw [hmul, hrev]
    exact_mod_cast hsph

/-- For `k ≥ 3`, `prismGraph k` is map-planar. -/
theorem prismGraph_isMapPlanar {k : ℕ} (hk : 3 ≤ k) : (prismGraph k).IsMapPlanar :=
  (prismPlanarRotation hk).isMapPlanar (prismGraph_connected hk)
    ⟨prismDartEquiv hk (false, ⟨0, by omega⟩, .spoke)⟩

/-- For `k ≥ 3`, `prismGraph k` is planar (`IsWagnerPlanar`). -/
theorem prismGraph_isWagnerPlanar {k : ℕ} (hk : 3 ≤ k) : (prismGraph k).IsWagnerPlanar :=
  (prismPlanarRotation hk).isWagnerPlanar (prismGraph_connected hk)
    ⟨prismDartEquiv hk (false, ⟨0, by omega⟩, .spoke)⟩

private lemma bipyramidGraph_adj_dartFaceLabel_symm {k : ℕ} (hk : 3 ≤ k)
    (x : Bool × Fin k × DartKind) :
    (bipyramidGraph k).Adj (dartFaceLabel x) (dartFaceLabel (symmModel k x)) := by
  rcases x with ⟨_ | _, i, _ | _ | _⟩
  · simp only [dartFaceLabel, symmModel]
    exact (bipyramidGraph_adj_inr_inr _ _).mpr ⟨(cycPrev_ne_self (by omega) i).symm,
      Or.inr ((add_one_mod_eq_iff_eq_cycPrev i (cycPrev i)).mpr rfl)⟩
  · simp [dartFaceLabel, symmModel]
  · simp [dartFaceLabel, symmModel]
  · simp only [dartFaceLabel, symmModel]
    exact (bipyramidGraph_adj_inr_inr _ _).mpr ⟨cycPrev_ne_self (by omega) i,
      Or.inl ((add_one_mod_eq_iff_eq_cycPrev i (cycPrev i)).mpr rfl)⟩
  · simp [dartFaceLabel, symmModel]
  · simp [dartFaceLabel, symmModel]

private lemma exists_model_of_bipyramidGraph_adj {k : ℕ} {w₁ w₂ : Bool ⊕ Fin k}
    (h : (bipyramidGraph k).Adj w₁ w₂) :
    ∃ x : Bool × Fin k × DartKind,
      dartFaceLabel x = w₁ ∧ dartFaceLabel (symmModel k x) = w₂ := by
  rw [bipyramidGraph_adj_iff] at h
  rcases w₁ with (_ | _) | i <;> rcases w₂ with (_ | _) | j
  · exact False.elim h
  · exact False.elim h
  · exact ⟨(false, j, .next), rfl, by simp [symmModel, dartFaceLabel]⟩
  · exact False.elim h
  · exact False.elim h
  · exact ⟨(true, cycNext j, .prev), rfl, by simp [symmModel, dartFaceLabel]⟩
  · exact ⟨(false, cycNext i, .prev), by simp [dartFaceLabel], by simp [symmModel, dartFaceLabel]⟩
  · exact ⟨(true, i, .next), rfl, rfl⟩
  · rcases h.2 with hnext | hprev
    · obtain rfl := (add_one_mod_eq_iff_eq_cycNext i j).mp hnext
      exact ⟨(true, cycNext i, .spoke), by simp [dartFaceLabel], rfl⟩
    · obtain rfl := (add_one_mod_eq_iff_eq_cycPrev i j).mp hprev
      exact ⟨(false, i, .spoke), rfl, rfl⟩

/-- Explicit graph isomorphism between the planar dual `dualGraph (prismRotMap hk)` of the
$k$-prism (`k ≥ 3`) and the $k$-bipyramid graph `bipyramidGraph k`. -/
def prismDualIso {k : ℕ} (hk : 3 ≤ k) :
    dualGraph (prismRotMap hk) ≃g bipyramidGraph k where
  toEquiv := prismFaceEquiv hk
  map_rel_iff' {f₁ f₂} := by
    have hf_apply : ∀ d : (prismGraph k).Dart,
        prismFaceEquiv hk ((prismRotMap hk).faceOf d) =
          dartFaceLabel ((prismDartEquiv hk).symm d) := fun _ ↦ rfl
    change (bipyramidGraph k).Adj (prismFaceEquiv hk f₁) (prismFaceEquiv hk f₂) ↔
      (dualGraph (prismRotMap hk)).Adj f₁ f₂
    rw [dualGraph_adj_iff]
    constructor
    · intro hadj
      obtain ⟨x, hx1, hx2⟩ := exists_model_of_bipyramidGraph_adj hadj
      refine ⟨fun hEq ↦ hadj.ne (congrArg (prismFaceEquiv hk) hEq), prismDartEquiv hk x, ?_, ?_⟩
      · exact (prismFaceEquiv hk).injective (by rw [hf_apply, Equiv.symm_apply_apply, hx1])
      · exact (prismFaceEquiv hk).injective
          (by rw [← prismDartEquiv_symmModel hk x, hf_apply, Equiv.symm_apply_apply, hx2])
    · rintro ⟨_, d, rfl, rfl⟩
      obtain ⟨x, rfl⟩ := (prismDartEquiv hk).surjective d
      rw [← prismDartEquiv_symmModel hk x, hf_apply, hf_apply,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact bipyramidGraph_adj_dartFaceLabel_symm hk x

@[simp] theorem prismDualIso_apply {k : ℕ} (hk : 3 ≤ k) (f : (prismRotMap hk).Face) :
    prismDualIso hk f = prismFaceEquiv hk f := by rfl

@[simp] theorem prismDualIso_symm_apply {k : ℕ} (hk : 3 ≤ k) (w : Bool ⊕ Fin k) :
    (prismDualIso hk).symm w = (prismFaceEquiv hk).symm w := by rfl

/-! ### 4. Counting $\binom{k}{r}$ Strong-$K_{2,r}$ Subgraphs in `bipyramidGraph` and Dual -/

/-- Subgraph of `bipyramidGraph k` with vertices `{.inl false, .inl true} ∪ (.inr '' S)` and edges
between the two poles `.inl false`, `.inl true` and `.inr '' S`. -/
def bipyramidK2rSubgraph (k : ℕ) (S : Finset (Fin k)) : (bipyramidGraph k).Subgraph where
  verts := {v : Bool ⊕ Fin k | match v with | .inl _ => True | .inr i => i ∈ S}
  Adj u v := match u, v with
    | .inl _, .inr j => j ∈ S | .inr i, .inl _ => i ∈ S | _, _ => False
  adj_sub {u v} h := by rcases u with _ | _ <;> rcases v with _ | _ <;> simp_all
  edge_vert {u v} h := by rcases u with _ | _ <;> rcases v with _ | _ <;> simp_all
  symm := ⟨fun u v h ↦ by rcases u with _ | _ <;> rcases v with _ | _ <;> exact h⟩

theorem bipyramidK2rSubgraph_verts_def (k : ℕ) (S : Finset (Fin k)) :
    (bipyramidK2rSubgraph k S).verts =
      {v : Bool ⊕ Fin k | match v with | .inl _ => True | .inr i => i ∈ S} := by rfl

theorem bipyramidK2rSubgraph_verts_eq (k : ℕ) (S : Finset (Fin k)) :
    (bipyramidK2rSubgraph k S).verts =
      ({.inl false, .inl true} : Set (Bool ⊕ Fin k)) ∪ (Sum.inr '' (S : Set (Fin k))) := by
  ext v; rcases v with (_ | _) | i <;> simp [bipyramidK2rSubgraph_verts_def]

@[simp] theorem mem_bipyramidK2rSubgraph_verts_inl {k : ℕ} (S : Finset (Fin k)) (b : Bool) :
    Sum.inl b ∈ (bipyramidK2rSubgraph k S).verts := by rw [bipyramidK2rSubgraph_verts_def]; trivial

@[simp, grind =] theorem mem_bipyramidK2rSubgraph_verts_inr {k : ℕ} (S : Finset (Fin k))
    (i : Fin k) : Sum.inr i ∈ (bipyramidK2rSubgraph k S).verts ↔ i ∈ S := by rfl

theorem bipyramidK2rSubgraph_adj_def (k : ℕ) (S : Finset (Fin k)) :
    (bipyramidK2rSubgraph k S).Adj = fun u v ↦ match u, v with
      | .inl _, .inr j => j ∈ S | .inr i, .inl _ => i ∈ S | _, _ => False := by rfl

theorem bipyramidK2rSubgraph_adj_iff {k : ℕ} {S : Finset (Fin k)} {u v : Bool ⊕ Fin k} :
    (bipyramidK2rSubgraph k S).Adj u v ↔ match u, v with
      | .inl _, .inr j => j ∈ S | .inr i, .inl _ => i ∈ S | _, _ => False := by rfl

@[simp] theorem bipyramidK2rSubgraph_adj_inl_inl {k : ℕ} (S : Finset (Fin k)) (b₁ b₂ : Bool) :
    ¬ (bipyramidK2rSubgraph k S).Adj (.inl b₁) (.inl b₂) := by
  rw [bipyramidK2rSubgraph_adj_iff]; exact id

@[simp, grind =] theorem bipyramidK2rSubgraph_adj_inl_inr {k : ℕ} (S : Finset (Fin k)) (b : Bool)
    (j : Fin k) : (bipyramidK2rSubgraph k S).Adj (.inl b) (.inr j) ↔ j ∈ S := by rfl

@[simp, grind =] theorem bipyramidK2rSubgraph_adj_inr_inl {k : ℕ} (S : Finset (Fin k)) (i : Fin k)
    (b : Bool) : (bipyramidK2rSubgraph k S).Adj (.inr i) (.inl b) ↔ i ∈ S := by rfl

@[simp] theorem bipyramidK2rSubgraph_adj_inr_inr {k : ℕ} (S : Finset (Fin k)) (i j : Fin k) :
    ¬ (bipyramidK2rSubgraph k S).Adj (.inr i) (.inr j) := by
  rw [bipyramidK2rSubgraph_adj_iff]; exact id

/-- The map `S ↦ bipyramidK2rSubgraph k S` is injective. -/
theorem bipyramidK2rSubgraph_injective (k : ℕ) :
    Function.Injective (bipyramidK2rSubgraph k) := fun S₁ S₂ hEq ↦ by
  ext i
  rw [← mem_bipyramidK2rSubgraph_verts_inr S₁ i, hEq, mem_bipyramidK2rSubgraph_verts_inr]

private def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun | false => 0 | true => 1
  invFun | 0 => false | 1 => true
  left_inv b := by cases b <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- When `S.card = r`, `(bipyramidK2rSubgraph k S).coe` is isomorphic to $K_{2, r}$. -/
noncomputable def bipyramidK2rSubgraphIso {k r : ℕ} (S : Finset (Fin k)) (hS : S.card = r) :
    (bipyramidK2rSubgraph k S).coe ≃g completeBipartiteGraph (Fin 2) (Fin r) :=
  let eS : S ≃ Fin r := S.equivFinOfCardEq hS
  { toFun := fun
      | ⟨.inl b, _⟩ => .inl (boolEquivFin2 b)
      | ⟨.inr i, hi⟩ => .inr (eS ⟨i, hi⟩)
    invFun := fun
      | .inl x => ⟨.inl (boolEquivFin2.symm x), mem_bipyramidK2rSubgraph_verts_inl S _⟩
      | .inr a => ⟨.inr (eS.symm a).1, (mem_bipyramidK2rSubgraph_verts_inr S _).mpr (eS.symm a).2⟩
    left_inv := fun
      | ⟨.inl _, _⟩ => Subtype.ext (congrArg Sum.inl (boolEquivFin2.symm_apply_apply _))
      | ⟨.inr i, hi⟩ =>
        Subtype.ext (congrArg Sum.inr (congrArg Subtype.val (eS.symm_apply_apply ⟨i, hi⟩)))
    right_inv := fun
      | .inl x => congrArg Sum.inl (boolEquivFin2.apply_symm_apply x)
      | .inr a => congrArg Sum.inr (eS.apply_symm_apply a)
    map_rel_iff' := by
      rintro ⟨b₁ | i, hu⟩ ⟨b₂ | j, hv⟩
      · simp
      · simp only [Equiv.coe_fn_mk, completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inr,
          Sum.isRight_inl, Sum.isLeft_inr, and_self, Bool.false_eq_true, or_false, true_iff,
          Subgraph.coe_adj, bipyramidK2rSubgraph_adj_inl_inr]
        exact (mem_bipyramidK2rSubgraph_verts_inr S j).mp hv
      · simp only [Equiv.coe_fn_mk, completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inl,
          Sum.isRight_inr, Sum.isLeft_inl, and_self, Bool.false_eq_true, false_or, true_iff,
          Subgraph.coe_adj, bipyramidK2rSubgraph_adj_inr_inl]
        exact (mem_bipyramidK2rSubgraph_verts_inr S i).mp hu
      · simp }

/-- When `S.card = r` and `3 ≤ r`, `bipyramidK2rSubgraph k S` satisfies `Subgraph.IsStrongK2m`. -/
theorem bipyramidK2rSubgraph_isStrongK2m {k r : ℕ} (S : Finset (Fin k)) (hS : S.card = r)
    (hr3 : 3 ≤ r) : Subgraph.IsStrongK2m (bipyramidK2rSubgraph k S) r := by
  rw [Subgraph.isStrongK2m_iff]
  refine ⟨bipyramidK2rSubgraphIso S hS, ?_, fun _ ↦ False.elim (by omega)⟩
  exact bipyramidGraph_adj_inl_inl false true

/-- When `S.card = 2` and the two equatorial vertices in `S` are non-adjacent in
`bipyramidGraph k`, `bipyramidK2rSubgraph k S` satisfies `Subgraph.IsStrongK2m _ 2`. -/
theorem bipyramidK2rSubgraph_pair_isStrongK2m {k : ℕ} (S : Finset (Fin k)) (hS : S.card = 2)
    (hnadj : ∀ i ∈ S, ∀ j ∈ S, ¬ (bipyramidGraph k).Adj (.inr i) (.inr j)) :
    Subgraph.IsStrongK2m (bipyramidK2rSubgraph k S) 2 := by
  rw [Subgraph.isStrongK2m_iff]
  refine ⟨bipyramidK2rSubgraphIso S hS, bipyramidGraph_adj_inl_inl false true, fun _ a b _ ↦ ?_⟩
  exact hnadj _ ((S.equivFinOfCardEq hS).symm a).2 _ ((S.equivFinOfCardEq hS).symm b).2

/-- Opposite equatorial vertices `{0, 2}` in `bipyramidGraph 4` yield a strong-$K_{2,2}$
subgraph. -/
theorem bipyramidK2rSubgraph_four_isStrongK2m :
    Subgraph.IsStrongK2m (bipyramidK2rSubgraph 4 {0, 2}) 2 :=
  bipyramidK2rSubgraph_pair_isStrongK2m {0, 2} (by decide) (by decide)

/-- For `3 ≤ r`, `bipyramidGraph k` contains at least $\binom{k}{r}$ strong-$K_{2, r}$ subgraphs. -/
theorem choose_le_card_strongK2m_bipyramid {k r : ℕ} (hr3 : 3 ≤ r) :
    Nat.choose k r ≤ Nat.card {H : (bipyramidGraph k).Subgraph // Subgraph.IsStrongK2m H r} := by
  have hfin : Finite {H : (bipyramidGraph k).Subgraph // Subgraph.IsStrongK2m H r} :=
    Finite.of_equiv _ (subgraphStrongK2mEquivEdgeSet (bipyramidGraph k) (by omega : 1 ≤ r)).symm
  let P : Finset (Finset (Fin k)) := Finset.powersetCard r (Finset.univ : Finset (Fin k))
  let f : P → {H : (bipyramidGraph k).Subgraph // Subgraph.IsStrongK2m H r} :=
    fun S ↦ ⟨bipyramidK2rSubgraph k S.1,
      bipyramidK2rSubgraph_isStrongK2m S.1 (Finset.mem_powersetCard.mp S.2).2 hr3⟩
  have hf : Function.Injective f := fun S₁ S₂ hEq ↦
    Subtype.ext (bipyramidK2rSubgraph_injective k (congrArg Subtype.val hEq))
  have hcard : Nat.card P = Nat.choose k r := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  exact Nat.card_le_card_of_injective f hf

/-- For `3 ≤ k` and `3 ≤ r`, the planar dual `dualGraph (prismRotMap hk)` of `prismGraph k`
contains at least $\binom{k}{r}$ strong-$K_{2, r}$ subgraphs. -/
theorem choose_le_card_strongK2m_prismDual {k r : ℕ} (hk : 3 ≤ k) (hr3 : 3 ≤ r) :
    Nat.choose k r ≤
      Nat.card {H : (dualGraph (prismRotMap hk)).Subgraph // Subgraph.IsStrongK2m H r} := by
  rw [Nat.card_congr (Subgraph.strongK2mEquiv (prismDualIso hk) r)]
  exact choose_le_card_strongK2m_bipyramid hr3

/-- For `3 ≤ k` and `2 ≤ t`, the planar dual `dualGraph (prismRotMap hk)` contains at least
$\binom{k}{2t}$ strong torus target subgraphs (`Subgraph.IsStrongTorus`). -/
theorem choose_le_card_strongTorus_prismDual {k t : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) :
    Nat.choose k (2 * t) ≤
      Nat.card {H : (dualGraph (prismRotMap hk)).Subgraph // Subgraph.IsStrongTorus H} := by
  have hfin : Finite {H : (dualGraph (prismRotMap hk)).Subgraph // Subgraph.IsStrongTorus H} := by
    let emb : {H : (dualGraph (prismRotMap hk)).Subgraph // Subgraph.IsStrongTorus H} →
        Set (Sym2 (Bool ⊕ Fin k)) :=
      fun H ↦ ((Subgraph.strongTorusEquiv (prismDualIso hk) H).1).edgeSet
    refine Finite.of_injective emb fun H₁ H₂ hEq ↦ ?_
    apply (Subgraph.strongTorusEquiv (prismDualIso hk)).injective
    refine Subtype.ext ?_
    rw [((Subgraph.strongTorusEquiv (prismDualIso hk) H₁).2).eq_edgeSubgraph,
      ((Subgraph.strongTorusEquiv (prismDualIso hk) H₂).2).eq_edgeSubgraph]
    exact congrArg (edgeSubgraph (bipyramidGraph k)) hEq
  refine (choose_le_card_strongK2m_prismDual hk (r := 2 * t) (by omega)).trans ?_
  let incl : {H : (dualGraph (prismRotMap hk)).Subgraph // Subgraph.IsStrongK2m H (2 * t)} →
      {H : (dualGraph (prismRotMap hk)).Subgraph // Subgraph.IsStrongTorus H} :=
    fun H ↦ ⟨H.1, (Subgraph.isStrongTorus_iff _).mpr (Or.inr ⟨t, by omega, H.2⟩)⟩
  exact Nat.card_le_card_of_injective incl fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

/-- For `3 ≤ k` and `2 ≤ t`, the planar dual `dualGraph (prismRotMap hk)` contains at least
$\binom{k}{2t - 1}$ strong Klein-bottle target subgraphs (`Subgraph.IsStrongKleinBottle`). -/
theorem choose_le_card_strongKleinBottle_prismDual {k t : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) :
    Nat.choose k (2 * t - 1) ≤
      Nat.card {H : (dualGraph (prismRotMap hk)).Subgraph // Subgraph.IsStrongKleinBottle H} := by
  have hfin :
      Finite {H : (dualGraph (prismRotMap hk)).Subgraph // Subgraph.IsStrongKleinBottle H} := by
    let emb : {H : (dualGraph (prismRotMap hk)).Subgraph // Subgraph.IsStrongKleinBottle H} →
        Set (Sym2 (Bool ⊕ Fin k)) :=
      fun H ↦ ((Subgraph.strongKleinBottleEquiv (prismDualIso hk) H).1).edgeSet
    refine Finite.of_injective emb fun H₁ H₂ hEq ↦ ?_
    apply (Subgraph.strongKleinBottleEquiv (prismDualIso hk)).injective
    refine Subtype.ext ?_
    rw [((Subgraph.strongKleinBottleEquiv (prismDualIso hk) H₁).2).eq_edgeSubgraph,
      ((Subgraph.strongKleinBottleEquiv (prismDualIso hk) H₂).2).eq_edgeSubgraph]
    exact congrArg (edgeSubgraph (bipyramidGraph k)) hEq
  refine (choose_le_card_strongK2m_prismDual hk (r := 2 * t - 1) (by omega)).trans ?_
  let incl : {H : (dualGraph (prismRotMap hk)).Subgraph // Subgraph.IsStrongK2m H (2 * t - 1)} →
      {H : (dualGraph (prismRotMap hk)).Subgraph // Subgraph.IsStrongKleinBottle H} :=
    fun H ↦ ⟨H.1,
      (Subgraph.isStrongKleinBottle_iff _).mpr (Or.inr (Or.inr (Or.inr ⟨t, ht, H.2⟩)))⟩
  exact Nat.card_le_card_of_injective incl fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

end Papers.arxiv_2407_17972
