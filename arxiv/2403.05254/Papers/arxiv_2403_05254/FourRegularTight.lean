module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saieed Akbari, Reza Hosseini Dolatabadi,
   Mohsen Jamaali, Sandi Klavžar, Nazanin Movarraei, "On the Δ-edge stability number of
   graphs", arXiv:2403.05254 (v2), https://arxiv.org/abs/2403.05254, DOI:
   https://doi.org/10.1016/j.ejc.2025.104167. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05254.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tight 2-Connected 4-Regular Graphs for Section 4 (`G_k`, Figure 1)

This module formalizes the infinite family of `2`-connected, `4`-regular graphs `G_k` of order
`n = 11 * k` constructed in Section 4 (Figure 1, `\label{fig:Gk}`) of Akbari, Hosseini Dolatabadi,
Jamaali, Klavžar, and Movarraei (`arXiv:2403.05254v2`), demonstrating tightness of the `4`-regular
bound `\mathrm{es}_\Delta(G) \leq \frac{6}{11} n`:

- **Graph construction (`Papers.«arxiv-2403.05254».fourRegularTightGraph`)**: on vertex type
  `Fin k ⊕ (Fin k × Bool × Fin 5)` of cardinality `11 * k` (`card_fourRegularTightVerts`), `G_k`
  consists of `k` junction vertices `v_j = .inl j` and `2k` blocks `H_{j, b} ≅ K_5 - e` whose two
  endpoints `0, 1` of the missing edge `e = {0, 1}` attach cyclically to consecutive junction
  vertices (`fourRegularTightGraph_def`, `fourRegularTightGraph_adj`,
  `fourRegularTightGraph_adj_inl_inl`, `fourRegularTightGraph_adj_inl_inr`,
  `fourRegularTightGraph_adj_inr_inl`, `fourRegularTightGraph_adj_inr_inr`).
- **Regularity and connectivity**: `G_k` is `4`-regular for every `k`
  (`isRegularOfDegree_fourRegularTightGraph`), connected for `1 ≤ k`
  (`connected_fourRegularTightGraph`), and `2`-vertex-connected if and only if `2 ≤ k` among
  nonempty graphs (`isVertexConnected_two_fourRegularTightGraph`,
  `not_isVertexConnected_two_fourRegularTightGraph_one`).
- **Exact invariants and sharpness**: `\alpha'(G_k) = 5k`
  (`maxMatchingSize_fourRegularTightGraph`), `\mathrm{es}_\Delta(G_k) = 6k`
  (`edgeStability_fourRegularTightGraph`), and attainment of `(6 / 11 : ℝ) * n` by `2`-connected
  `4`-regular graphs (`edgeStability_fourRegularTightGraph_real`,
  `exists_two_connected_four_regular_tight`).

## Source correspondence

- Section 4, Figure 1 (`\label{fig:Gk}`, `main.tex`, lines
  330–465): construction of `G_k` from `2k` copies of `K_5 - e` and `k` junction vertices, proof of
  `2`-connectivity and `4`-regularity, and calculation of `\alpha'(G_k) = 5k` and
  `\mathrm{es}_\Delta(G_k) = 6k = \frac{6}{11} n`.
-/

public section

namespace Papers.arxiv_2403_05254

open Finset SimpleGraph

universe u

private abbrev TightVerts (k : ℕ) := Fin k ⊕ (Fin k × Bool × Fin 5)

/-! ### 1. Construction of `G_k` (Figure 1) and Vertex Count -/

/-- The tight `4`-regular graph `G_k` of order `11 * k` on `Fin k ⊕ (Fin k × Bool × Fin 5)`.
Vertices `.inl j` (`j : Fin k`) are the `k` junction vertices, and vertices `.inr (i, b, x)`
(`i : Fin k`, `b : Bool`, `x : Fin 5`) form `2k` copies of `K_5 - e` (missing the edge between
`0` and `1`), with right attachment `x = 1` joined to `.inl i` and left attachment `x = 0` joined
cyclically to `.inl j` when `i.1 = (j.1 + 1) % k`. -/
def fourRegularTightGraph (k : ℕ) : SimpleGraph (Fin k ⊕ (Fin k × Bool × Fin 5)) where
  Adj u v :=
    match u, v with
    | .inl _, .inl _ => False
    | .inl j, .inr (i, _, x) => (i = j ∧ x = 1) ∨ (i.1 = (j.1 + 1) % k ∧ x = 0)
    | .inr (i, _, x), .inl j => (i = j ∧ x = 1) ∨ (i.1 = (j.1 + 1) % k ∧ x = 0)
    | .inr (i₁, b₁, x), .inr (i₂, b₂, y) =>
        i₁ = i₂ ∧ b₁ = b₂ ∧ x ≠ y ∧ ¬ (x = 0 ∧ y = 1) ∧ ¬ (x = 1 ∧ y = 0)
  symm := ⟨fun u v h ↦ by
    rcases u with j₁ | ⟨i₁, b₁, x⟩ <;> rcases v with j₂ | ⟨i₂, b₂, y⟩
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm,
        fun ⟨hy0, hx1⟩ ↦ h.2.2.2.2 ⟨hx1, hy0⟩, fun ⟨hy1, hx0⟩ ↦ h.2.2.2.1 ⟨hx0, hy1⟩⟩⟩
  loopless := ⟨fun u h ↦ by rcases u with j | ⟨i, b, x⟩ <;> simp_all⟩

/-- Definitional unfolding of adjacency in `fourRegularTightGraph`. -/
lemma fourRegularTightGraph_def (k : ℕ) (u v : Fin k ⊕ (Fin k × Bool × Fin 5)) :
    (fourRegularTightGraph k).Adj u v ↔
      match u, v with
      | .inl _, .inl _ => False
      | .inl j, .inr (i, _, x) => (i = j ∧ x = 1) ∨ (i.1 = (j.1 + 1) % k ∧ x = 0)
      | .inr (i, _, x), .inl j => (i = j ∧ x = 1) ∨ (i.1 = (j.1 + 1) % k ∧ x = 0)
      | .inr (i₁, b₁, x), .inr (i₂, b₂, y) =>
          i₁ = i₂ ∧ b₁ = b₂ ∧ x ≠ y ∧ ¬ (x = 0 ∧ y = 1) ∧ ¬ (x = 1 ∧ y = 0) :=
  Iff.rfl

/-- Characterization of adjacency in `fourRegularTightGraph`. -/
theorem fourRegularTightGraph_adj {k : ℕ} {u v : Fin k ⊕ (Fin k × Bool × Fin 5)} :
    (fourRegularTightGraph k).Adj u v ↔
      match u, v with
      | .inl _, .inl _ => False
      | .inl j, .inr (i, _, x) => (i = j ∧ x = 1) ∨ (i.1 = (j.1 + 1) % k ∧ x = 0)
      | .inr (i, _, x), .inl j => (i = j ∧ x = 1) ∨ (i.1 = (j.1 + 1) % k ∧ x = 0)
      | .inr (i₁, b₁, x), .inr (i₂, b₂, y) =>
          i₁ = i₂ ∧ b₁ = b₂ ∧ x ≠ y ∧ ¬ (x = 0 ∧ y = 1) ∧ ¬ (x = 1 ∧ y = 0) :=
  Iff.rfl

/-- No two junction vertices are adjacent in `fourRegularTightGraph k`. -/
@[simp]
theorem fourRegularTightGraph_adj_inl_inl (k : ℕ) (j₁ j₂ : Fin k) :
    ¬ (fourRegularTightGraph k).Adj (.inl j₁) (.inl j₂) :=
  id

/-- Adjacency between a junction vertex `.inl j` and a block vertex `.inr (i, b, x)`. -/
@[simp, grind =]
theorem fourRegularTightGraph_adj_inl_inr (k : ℕ) (j i : Fin k) (b : Bool) (x : Fin 5) :
    (fourRegularTightGraph k).Adj (.inl j) (.inr (i, b, x)) ↔
      (i = j ∧ x = 1) ∨ (i.1 = (j.1 + 1) % k ∧ x = 0) :=
  Iff.rfl

/-- Adjacency between a block vertex `.inr (i, b, x)` and a junction vertex `.inl j`. -/
@[simp, grind =]
theorem fourRegularTightGraph_adj_inr_inl (k : ℕ) (i : Fin k) (b : Bool) (x : Fin 5)
    (j : Fin k) :
    (fourRegularTightGraph k).Adj (.inr (i, b, x)) (.inl j) ↔
      (i = j ∧ x = 1) ∨ (i.1 = (j.1 + 1) % k ∧ x = 0) :=
  Iff.rfl

/-- Adjacency between two block vertices in `fourRegularTightGraph k`: they lie in the same copy
`(i, b)` of `K_5 - e`, are distinct, and do not form the missing edge `{0, 1}`. -/
@[simp, grind =]
theorem fourRegularTightGraph_adj_inr_inr (k : ℕ) (i₁ i₂ : Fin k) (b₁ b₂ : Bool)
    (x y : Fin 5) :
    (fourRegularTightGraph k).Adj (.inr (i₁, b₁, x)) (.inr (i₂, b₂, y)) ↔
      i₁ = i₂ ∧ b₁ = b₂ ∧ x ≠ y ∧ ¬ (x = 0 ∧ y = 1) ∧ ¬ (x = 1 ∧ y = 0) :=
  Iff.rfl

/-- Decidability of adjacency in `fourRegularTightGraph k`. -/
instance instDecidableRelFourRegularTightGraphAdj (k : ℕ) :
    DecidableRel (fourRegularTightGraph k).Adj := fun u v ↦
  match u, v with
  | .inl j₁, .inl j₂ => isFalse (fourRegularTightGraph_adj_inl_inl k j₁ j₂)
  | .inl j, .inr (i, b, x) =>
      decidable_of_iff _ (fourRegularTightGraph_adj_inl_inr k j i b x).symm
  | .inr (i, b, x), .inl j =>
      decidable_of_iff _ (fourRegularTightGraph_adj_inr_inl k i b x j).symm
  | .inr (i₁, b₁, x), .inr (i₂, b₂, y) =>
      decidable_of_iff _ (fourRegularTightGraph_adj_inr_inr k i₁ i₂ b₁ b₂ x y).symm

/-- The vertex type of `fourRegularTightGraph k` has exact cardinality `11 * k`. -/
theorem card_fourRegularTightVerts (k : ℕ) :
    Fintype.card (Fin k ⊕ (Fin k × Bool × Fin 5)) = 11 * k := by
  simp
  ring

/-! ### 2. Cyclic Indexing and `4`-Regularity -/

private def nextFin {k : ℕ} (j : Fin k) : Fin k :=
  ⟨(j.1 + 1) % k, Nat.mod_lt _ j.pos⟩

private def prevFin {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.1 + k - 1) % k, Nat.mod_lt _ i.pos⟩

private lemma val_eq_succ_mod_iff_eq_nextFin {k : ℕ} {i j : Fin k} :
    i.1 = (j.1 + 1) % k ↔ i = nextFin j := by
  simp [Fin.ext_iff, nextFin]

private lemma nextFin_prevFin {k : ℕ} (i : Fin k) : nextFin (prevFin i) = i := by
  ext
  simp only [nextFin, prevFin]
  by_cases hi : i.1 = 0
  · rw [hi, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k),
      show k - 1 + 1 = k from by omega, Nat.mod_self]
  · rw [show i.1 + k - 1 = (i.1 - 1) + k from by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i.1 - 1 < k), show i.1 - 1 + 1 = i.1 from by omega,
      Nat.mod_eq_of_lt i.isLt]

private lemma prevFin_nextFin {k : ℕ} (j : Fin k) : prevFin (nextFin j) = j := by
  ext
  simp only [nextFin, prevFin]
  by_cases hj : j.1 + 1 < k
  · rw [Nat.mod_eq_of_lt hj, show j.1 + 1 + k - 1 = j.1 + k from by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  · rw [show j.1 + 1 = k from by omega, Nat.mod_self, zero_add,
      Nat.mod_eq_of_lt (by omega : k - 1 < k)]
    omega

private lemma val_eq_succ_mod_iff_eq_prevFin {k : ℕ} {i j : Fin k} :
    i.1 = (j.1 + 1) % k ↔ j = prevFin i := by
  rw [val_eq_succ_mod_iff_eq_nextFin]
  exact ⟨fun h ↦ by rw [h, prevFin_nextFin], fun h ↦ by rw [h, nextFin_prevFin]⟩

private lemma prevFin_ne_self {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : prevFin i ≠ i := by
  intro h
  have hval : i.1 = (i.1 + 1) % k := by
    have h' := congrArg nextFin h
    rw [nextFin_prevFin] at h'
    exact congrArg Fin.val h'
  by_cases hi : i.1 + 1 < k
  · rw [Nat.mod_eq_of_lt hi] at hval; omega
  · rw [show i.1 + 1 = k from by omega, Nat.mod_self] at hval; omega

/-- For every `k : ℕ`, `fourRegularTightGraph k` is `4`-regular. -/
theorem isRegularOfDegree_fourRegularTightGraph (k : ℕ) :
    (fourRegularTightGraph k).IsRegularOfDegree 4 := by
  rintro (j | ⟨i, b, x⟩) <;> rw [← card_neighborFinset_eq_degree]
  · rw [show (fourRegularTightGraph k).neighborFinset (.inl j) =
        {.inr (j, false, 1), .inr (j, true, 1),
          .inr (nextFin j, false, 0), .inr (nextFin j, true, 0)} by
      ext (j' | ⟨i', b', y⟩); · simp
      · cases b' <;> fin_cases y <;> simp [val_eq_succ_mod_iff_eq_nextFin]]
    simp
  · fin_cases x
    · refine Eq.trans (congrArg Finset.card (a₂ := {.inl (prevFin i), .inr (i, b, 2),
          .inr (i, b, 3), .inr (i, b, 4)}) ?_) (by simp)
      ext (j | ⟨i', b', y⟩); · simp [val_eq_succ_mod_iff_eq_prevFin]
      · fin_cases y <;> simp [eq_comm]
    · refine Eq.trans (congrArg Finset.card (a₂ := {.inl i, .inr (i, b, 2),
          .inr (i, b, 3), .inr (i, b, 4)}) ?_) (by simp)
      ext (j | ⟨i', b', y⟩); · simp [eq_comm]
      · fin_cases y <;> simp [eq_comm]
    · refine Eq.trans (congrArg Finset.card (a₂ := {.inr (i, b, 0), .inr (i, b, 1),
          .inr (i, b, 3), .inr (i, b, 4)}) ?_) (by simp)
      ext (j | ⟨i', b', y⟩); · simp
      · fin_cases y <;> simp [eq_comm]
    · refine Eq.trans (congrArg Finset.card (a₂ := {.inr (i, b, 0), .inr (i, b, 1),
          .inr (i, b, 2), .inr (i, b, 4)}) ?_) (by simp)
      ext (j | ⟨i', b', y⟩); · simp
      · fin_cases y <;> simp [eq_comm]
    · refine Eq.trans (congrArg Finset.card (a₂ := {.inr (i, b, 0), .inr (i, b, 1),
          .inr (i, b, 2), .inr (i, b, 3)}) ?_) (by simp)
      ext (j | ⟨i', b', y⟩); · simp
      · fin_cases y <;> simp [eq_comm]

/-! ### 3. Connectedness (`1 ≤ k`) and `2`-Vertex-Connectivity (`2 ≤ k`) -/

private lemma reach_avoid {V : Type*} {G : SimpleGraph V} {z x y : V}
    (hx : x ≠ z) (hy : y ≠ z) (hadj : G.Adj x y) :
    (G.induce ({z} : Set V)ᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩ :=
  Adj.reachable hadj

private lemma adj_inl_nextFin_zero {k : ℕ} (j : Fin k) (b : Bool) :
    (fourRegularTightGraph k).Adj (.inl j) (.inr (nextFin j, b, 0)) := by simp [nextFin]

private lemma adj_inr_one_inl {k : ℕ} (i : Fin k) (b : Bool) :
    (fourRegularTightGraph k).Adj (.inr (i, b, 1)) (.inl i) := by simp

private lemma adj_inr_zero_inl_prevFin {k : ℕ} (i : Fin k) (b : Bool) :
    (fourRegularTightGraph k).Adj (.inr (i, b, 0)) (.inl (prevFin i)) := by
  simp [val_eq_succ_mod_iff_eq_prevFin]

private lemma reach_avoid_inl_nextFin {k : ℕ} {z : TightVerts k}
    (j : Fin k) (b : Bool) (hj : Sum.inl j ≠ z) (hnj : Sum.inl (nextFin j) ≠ z)
    (hb : ∀ x : Fin 5, Sum.inr (nextFin j, b, x) ≠ z) :
    ((fourRegularTightGraph k).induce ({z} : Set (TightVerts k))ᶜ).Reachable
      ⟨.inl j, hj⟩ ⟨.inl (nextFin j), hnj⟩ :=
  (reach_avoid hj (hb 0) (adj_inl_nextFin_zero j b)).trans <|
    (reach_avoid (hb 0) (hb 2) (by simp)).trans <|
      (reach_avoid (hb 2) (hb 1) (by simp)).trans <|
        reach_avoid (hb 1) hnj (adj_inr_one_inl (nextFin j) b)

/-- For every `k ≥ 1`, `fourRegularTightGraph k` is connected. -/
theorem connected_fourRegularTightGraph {k : ℕ} (hk : 1 ≤ k) :
    (fourRegularTightGraph k).Connected := by
  let j₀ : Fin k := ⟨0, hk⟩
  have hstep : ∀ j : Fin k, (fourRegularTightGraph k).Reachable (.inl j) (.inl (nextFin j)) :=
    fun j ↦ (Adj.reachable (adj_inl_nextFin_zero j false)).trans <|
      (Adj.reachable (by simp : (fourRegularTightGraph k).Adj
        (.inr (nextFin j, false, 0)) (.inr (nextFin j, false, 2)))).trans <|
        (Adj.reachable (by simp : (fourRegularTightGraph k).Adj
          (.inr (nextFin j, false, 2)) (.inr (nextFin j, false, 1)))).trans <|
          Adj.reachable (adj_inr_one_inl (nextFin j) false)
  have hinl : ∀ n : ℕ, (fourRegularTightGraph k).Reachable (.inl j₀)
      (.inl ⟨n % k, Nat.mod_lt _ hk⟩) := fun n ↦ by
    induction n with
    | zero => rw [show (⟨0 % k, Nat.mod_lt _ hk⟩ : Fin k) = j₀ by ext; simp [j₀]]
    | succ n ih =>
      have hn : nextFin ⟨n % k, Nat.mod_lt _ hk⟩ = ⟨(n + 1) % k, Nat.mod_lt _ hk⟩ := by
        ext; simp [nextFin]
      exact ih.trans (hn ▸ hstep ⟨n % k, Nat.mod_lt _ hk⟩)
  have hinl_fin : ∀ i : Fin k, (fourRegularTightGraph k).Reachable (.inl j₀) (.inl i) := fun i ↦
    (show (⟨i.1 % k, Nat.mod_lt _ hk⟩ : Fin k) = i by ext; exact Nat.mod_eq_of_lt i.isLt) ▸
      hinl i.1
  have hall : ∀ u : TightVerts k, (fourRegularTightGraph k).Reachable (.inl j₀) u := by
    rintro (j | ⟨i, b, x⟩)
    · exact hinl_fin j
    · have h1 := (hinl_fin i).trans (Adj.reachable (adj_inr_one_inl i b).symm)
      have h2 := h1.trans (Adj.reachable (by simp : (fourRegularTightGraph k).Adj
        (.inr (i, b, 1)) (.inr (i, b, 2))))
      fin_cases x <;> dsimp only
      · exact h2.trans (Adj.reachable (by simp))
      · exact h1
      · exact h2
      · exact h1.trans (Adj.reachable (by simp))
      · exact h1.trans (Adj.reachable (by simp))
  exact (connected_iff _).mpr ⟨fun u v ↦ (hall u).symm.trans (hall v), ⟨.inl j₀⟩⟩

private lemma preconnected_compl_inl {k : ℕ} (hk : 2 ≤ k) (j₀ : Fin k) :
    ((fourRegularTightGraph k).induce
      ({(Sum.inl j₀ : TightVerts k)} : Set (TightVerts k))ᶜ).Preconnected := by
  let z : TightVerts k := .inl j₀
  let C : Set (TightVerts k) := ({z} : Set (TightVerts k))ᶜ
  let idx (t : ℕ) : Fin k := ⟨(j₀.1 + 1 + t) % k, Nat.mod_lt _ (by omega)⟩
  have hidx_ne : ∀ t : ℕ, t + 2 ≤ k → Sum.inl (idx t) ≠ z := fun t ht h ↦ by
    have hval : (j₀.1 + 1 + t) % k = j₀.1 := congrArg Fin.val (Sum.inl.inj h)
    by_cases hlt : j₀.1 + 1 + t < k
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · rw [show j₀.1 + 1 + t = (j₀.1 + 1 + t - k) + k from by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : j₀.1 + 1 + t - k < k)] at hval; omega
  have h0_ne : Sum.inl (idx 0) ≠ z := hidx_ne 0 hk
  have hinl_chain : ∀ t : ℕ, (ht : t + 2 ≤ k) → ((fourRegularTightGraph k).induce C).Reachable
      ⟨.inl (idx 0), h0_ne⟩ ⟨.inl (idx t), hidx_ne t ht⟩ := fun t ↦ by
    induction t with
    | zero => exact fun _ ↦ Reachable.refl _
    | succ t ih =>
      intro ht
      have ht' : t + 2 ≤ k := by omega
      have hnext : nextFin (idx t) = idx (t + 1) := by
        ext; simp only [nextFin, idx]
        rw [show j₀.1 + 1 + (t + 1) = (j₀.1 + 1 + t) + 1 from by omega, Nat.add_mod]; simp
      have hstep := reach_avoid_inl_nextFin (z := z) (idx t) false (hidx_ne t ht')
        (hnext.symm ▸ hidx_ne (t + 1) ht) (fun _ h ↦ nomatch h)
      exact (ih ht').trans ((Subtype.ext (congrArg Sum.inl hnext) :
        (⟨.inl (nextFin (idx t)), _⟩ : C) = ⟨.inl (idx (t + 1)), _⟩) ▸ hstep)
  have hinl_all : ∀ (j : Fin k) (hj : Sum.inl j ≠ z),
      ((fourRegularTightGraph k).induce C).Reachable ⟨.inl (idx 0), h0_ne⟩ ⟨.inl j, hj⟩ := by
    intro j hj
    have hjne : j.1 ≠ j₀.1 := fun h ↦ hj (congrArg Sum.inl (Fin.ext h))
    let t : ℕ := if j₀.1 < j.1 then j.1 - j₀.1 - 1 else j.1 + k - j₀.1 - 1
    have ht : t + 2 ≤ k := by dsimp [t]; split_ifs <;> omega
    have hjt : idx t = j := by
      ext; simp only [idx, t]
      split_ifs with hlt
      · rw [show j₀.1 + 1 + (j.1 - j₀.1 - 1) = j.1 from by omega, Nat.mod_eq_of_lt j.isLt]
      · rw [show j₀.1 + 1 + (j.1 + k - j₀.1 - 1) = j.1 + k from by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    exact (Subtype.ext (congrArg Sum.inl hjt) : (⟨.inl (idx t), _⟩ : C) = ⟨.inl j, hj⟩) ▸
      hinl_chain t ht
  have hall : ∀ u : C, ((fourRegularTightGraph k).induce C).Reachable
      ⟨.inl (idx 0), h0_ne⟩ u := by
    rintro ⟨j | ⟨i, b, x⟩, hu⟩
    · exact hinl_all j hu
    · have hnr : ∀ y : Fin 5, (Sum.inr (i, b, y) : TightVerts k) ≠ z := fun _ h ↦ nomatch h
      have h2x : ((fourRegularTightGraph k).induce C).Reachable
          ⟨.inr (i, b, 2), hnr 2⟩ ⟨.inr (i, b, x), hu⟩ := by
        fin_cases x <;> dsimp only
        · exact reach_avoid (hnr 2) hu (by simp)
        · exact reach_avoid (hnr 2) hu (by simp)
        · exact Reachable.refl _
        · exact reach_avoid (hnr 2) hu (by simp)
        · exact reach_avoid (hnr 2) hu (by simp)
      by_cases hij : i = j₀
      · subst hij
        have hpne : Sum.inl (prevFin i) ≠ z := fun h ↦ prevFin_ne_self hk i (Sum.inl.inj h)
        exact (hinl_all (prevFin i) hpne).trans <|
          (reach_avoid hpne (hnr 0) (adj_inr_zero_inl_prevFin i b).symm).trans <|
            (reach_avoid (hnr 0) (hnr 2) (by simp)).trans h2x
      · have hine : Sum.inl i ≠ z := fun h ↦ hij (Sum.inl.inj h)
        exact (hinl_all i hine).trans <|
          (reach_avoid hine (hnr 1) (adj_inr_one_inl i b).symm).trans <|
            (reach_avoid (hnr 1) (hnr 2) (by simp)).trans h2x
  exact fun u v ↦ (hall u).symm.trans (hall v)

private lemma preconnected_compl_inr {k : ℕ} (hk : 1 ≤ k) (i₀ : Fin k) (b₀ : Bool)
    (x₀ : Fin 5) :
    ((fourRegularTightGraph k).induce
      ({(Sum.inr (i₀, b₀, x₀) : TightVerts k)} : Set (TightVerts k))ᶜ).Preconnected := by
  let z : TightVerts k := .inr (i₀, b₀, x₀)
  let C : Set (TightVerts k) := ({z} : Set (TightVerts k))ᶜ
  let j₀ : Fin k := ⟨0, hk⟩
  have hinl_ne : ∀ j : Fin k, (Sum.inl j : TightVerts k) ≠ z := fun _ h ↦ nomatch h
  have hbsafe : ∀ (i : Fin k) (y : Fin 5), (Sum.inr (i, !b₀, y) : TightVerts k) ≠ z := by
    intro i y h; simp only [z, Sum.inr.injEq, Prod.mk.injEq] at h; cases b₀ <;> simp at h
  have hinl_chain : ∀ n : ℕ, ((fourRegularTightGraph k).induce C).Reachable
      ⟨.inl j₀, hinl_ne j₀⟩ ⟨.inl ⟨n % k, Nat.mod_lt _ hk⟩, hinl_ne _⟩ := fun n ↦ by
    induction n with
    | zero =>
      have hsub : (⟨.inl ⟨0 % k, Nat.mod_lt _ hk⟩, hinl_ne _⟩ : C) = ⟨.inl j₀, hinl_ne j₀⟩ :=
        Subtype.ext (congrArg Sum.inl (by ext; simp [j₀]))
      rw [hsub]
    | succ n ih =>
      let jn : Fin k := ⟨n % k, Nat.mod_lt _ hk⟩
      have hn : nextFin jn = ⟨(n + 1) % k, Nat.mod_lt _ hk⟩ := by ext; simp [nextFin, jn]
      have hstep := reach_avoid_inl_nextFin (z := z) jn (!b₀) (hinl_ne jn)
        (hinl_ne (nextFin jn)) (hbsafe (nextFin jn))
      exact ih.trans ((Subtype.ext (congrArg Sum.inl hn) :
        (⟨.inl (nextFin jn), _⟩ : C) = ⟨.inl ⟨(n + 1) % k, _⟩, _⟩) ▸ hstep)
  have hinl_all : ∀ j : Fin k, ((fourRegularTightGraph k).induce C).Reachable
      ⟨.inl j₀, hinl_ne j₀⟩ ⟨.inl j, hinl_ne j⟩ := fun j ↦ by
    have hj : (⟨j.1 % k, Nat.mod_lt _ hk⟩ : Fin k) = j := by ext; exact Nat.mod_eq_of_lt j.isLt
    exact (Subtype.ext (congrArg Sum.inl hj) : (⟨.inl ⟨j.1 % k, _⟩, _⟩ : C) = ⟨.inl j, _⟩) ▸
      hinl_chain j.1
  let m : Fin 5 := if x₀ = 2 then 3 else 2
  have hm_ne_x0 : m ≠ x₀ := by dsimp [m]; fin_cases x₀ <;> decide
  have hm_ne : ∀ (i : Fin k) (b : Bool), (Sum.inr (i, b, m) : TightVerts k) ≠ z := fun i b h ↦ by
    simp only [z, Sum.inr.injEq, Prod.mk.injEq] at h; exact hm_ne_x0 h.2.2
  have hm_reach : ∀ (i : Fin k) (b : Bool) (y : Fin 5) (hy : Sum.inr (i, b, y) ≠ z),
      ((fourRegularTightGraph k).induce C).Reachable ⟨.inr (i, b, m), hm_ne i b⟩
        ⟨.inr (i, b, y), hy⟩ := fun i b y hy ↦ by
    by_cases hym : y = m
    · subst hym; exact Reachable.refl _
    · refine reach_avoid (hm_ne i b) hy ?_
      dsimp [m] at hym ⊢; fin_cases x₀ <;> fin_cases y <;> simp_all
  have hall : ∀ u : C, ((fourRegularTightGraph k).induce C).Reachable
      ⟨.inl j₀, hinl_ne j₀⟩ u := by
    rintro ⟨j | ⟨i, b, x⟩, hu⟩
    · exact hinl_all j
    · by_cases hx1 : x₀ = 1
      · have h0_ne : (Sum.inr (i, b, 0) : TightVerts k) ≠ z := fun h ↦ by
          simp only [z, hx1, Sum.inr.injEq, Prod.mk.injEq] at h; exact absurd h.2.2 (by decide)
        exact (hinl_all (prevFin i)).trans <|
          (reach_avoid (hinl_ne _) h0_ne (adj_inr_zero_inl_prevFin i b).symm).trans <|
            (hm_reach i b 0 h0_ne).symm.trans (hm_reach i b x hu)
      · have h1_ne : (Sum.inr (i, b, 1) : TightVerts k) ≠ z := fun h ↦ by
          simp only [z, Sum.inr.injEq, Prod.mk.injEq] at h; exact hx1 h.2.2.symm
        exact (hinl_all i).trans <|
          (reach_avoid (hinl_ne _) h1_ne (adj_inr_one_inl i b).symm).trans <|
            (hm_reach i b 1 h1_ne).symm.trans (hm_reach i b x hu)
  exact fun u v ↦ (hall u).symm.trans (hall v)

/-- For every `k ≥ 2`, `fourRegularTightGraph k` is `2`-vertex-connected. -/
theorem isVertexConnected_two_fourRegularTightGraph {k : ℕ} (hk : 2 ≤ k) :
    (fourRegularTightGraph k).IsVertexConnected 2 := by
  rw [isVertexConnected_iff]
  refine ⟨?_, fun {s} hs ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, card_fourRegularTightVerts]
    exact_mod_cast (show 3 ≤ 11 * k by omega)
  · by_cases hse : s = ∅
    · subst hse; intro u v
      obtain ⟨p⟩ := (connected_fourRegularTightGraph (by omega)).preconnected u.1 v.1
      exact ⟨p.induce (∅ : Set (TightVerts k))ᶜ fun _ _ ↦ by simp⟩
    · obtain ⟨z, rfl⟩ := Set.encard_eq_one.mp (le_antisymm (Order.le_of_lt_add_one hs)
        (Set.one_le_encard_iff_nonempty.mpr (Set.nonempty_iff_ne_empty.mpr hse)))
      rcases z with j₀ | ⟨i₀, b₀, x₀⟩
      · exact preconnected_compl_inl hk j₀
      · exact preconnected_compl_inr (by omega) i₀ b₀ x₀

/-- Sharpness of `2 ≤ k` in `isVertexConnected_two_fourRegularTightGraph`: for `k = 1`, the
unique junction vertex `.inl 0` separates the two `K_5 - e` blocks, so `fourRegularTightGraph 1`
is not `2`-vertex-connected. -/
theorem not_isVertexConnected_two_fourRegularTightGraph_one :
    ¬ (fourRegularTightGraph 1).IsVertexConnected 2 := by
  intro h
  let C : Set (TightVerts 1) := ({(Sum.inl 0 : TightVerts 1)} : Set (TightVerts 1))ᶜ
  have hpre : ((fourRegularTightGraph 1).induce C).Preconnected :=
    (isVertexConnected_iff.mp h).2 (s := {(Sum.inl 0 : TightVerts 1)}) (by simp)
  obtain ⟨p⟩ := hpre ⟨.inr (0, false, 0), fun hc ↦ nomatch hc⟩
    ⟨.inr (0, true, 0), fun hc ↦ nomatch hc⟩
  let side : C → Bool
    | ⟨.inl _, _⟩ => false
    | ⟨.inr (_, b, _), _⟩ => b
  have hwalk : ∀ {u v : C}, ((fourRegularTightGraph 1).induce C).Walk u v → side u = side v := by
    intro u v q
    induction q with
    | nil => rfl
    | @cons a b c hadj _ ih =>
      rcases a with ⟨j | ⟨i₁, b₁, x₁⟩, ha⟩
      · exact False.elim (ha (congrArg Sum.inl (Subsingleton.elim j 0)))
      · rcases b with ⟨j | ⟨i₂, b₂, x₂⟩, hb⟩
        · exact False.elim (hb (congrArg Sum.inl (Subsingleton.elim j 0)))
        · exact (fourRegularTightGraph_adj_inr_inr 1 i₁ i₂ b₁ b₂ x₁ x₂ |>.mp hadj).2.1.trans ih
  exact Bool.false_ne_true (hwalk p)

/-! ### 4. Maximum Matching Size `5 * k` -/

private lemma exists_inr_pair_of_edge_not_inl {k : ℕ} {e : Sym2 (TightVerts k)}
    (he : e ∈ (fourRegularTightGraph k).edgeSet) (hnot : ¬ ∃ j : Fin k, Sum.inl j ∈ e) :
    ∃ (i : Fin k) (b : Bool) (x₁ x₂ : Fin 5),
      x₁ ≠ x₂ ∧ e = s(.inr (i, b, x₁), .inr (i, b, x₂)) := by
  induction e using Sym2.ind with | _ u v =>
  rcases u with j | ⟨i₁, b₁, x₁⟩
  · exact False.elim (hnot ⟨j, Sym2.mem_mk_left _ _⟩)
  · rcases v with j | ⟨i₂, b₂, x₂⟩
    · exact False.elim (hnot ⟨j, Sym2.mem_mk_right _ _⟩)
    · obtain ⟨rfl, rfl, hxy, -, -⟩ :
        (fourRegularTightGraph k).Adj (.inr (i₁, b₁, x₁)) (.inr (i₂, b₂, x₂)) := he
      exact ⟨i₁, b₁, x₁, x₂, hxy, rfl⟩

private lemma card_matching_fourRegularTightGraph_le (k : ℕ)
    {M : Finset (Sym2 (TightVerts k))}
    (hM : (fourRegularTightGraph k).IsMatchingSet (M : Set (Sym2 (TightVerts k)))) :
    M.card ≤ 5 * k := by
  classical
  let P : Sym2 (TightVerts k) → Prop := fun e ↦ ∃ j : Fin k, Sum.inl j ∈ e
  let Mj := M.filter P
  let Mb := M.filter (fun e ↦ ¬ P e)
  have hpart : Mj.card + Mb.card = M.card := Finset.card_filter_add_card_filter_not P
  have hMj_sub : Mj ⊆ Finset.univ.biUnion (fun j : Fin k ↦ M.filter (fun e ↦ Sum.inl j ∈ e)) :=
    fun e he ↦ by
      obtain ⟨heM, j, hje⟩ := Finset.mem_filter.mp he
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨heM, hje⟩⟩
  have hMj_le : Mj.card ≤ k := by
    refine (Finset.card_le_card hMj_sub).trans ((Finset.card_biUnion_le).trans ?_)
    refine (Finset.sum_le_sum fun j _ ↦ Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_).trans
      (by simp)
    by_contra hne
    exact Set.disjoint_left.mp
      (hM.2 (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1 hne)
      (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
  let B (p : Fin k × Bool) := Mb.filter (fun e ↦ ∃ x : Fin 5, Sum.inr (p.1, p.2, x) ∈ e)
  have hMb_sub : Mb ⊆ Finset.univ.biUnion B := fun e he ↦ by
    obtain ⟨heM, hnot⟩ := Finset.mem_filter.mp he
    obtain ⟨i, b, x₁, _, -, rfl⟩ := exists_inr_pair_of_edge_not_inl (hM.1 heM) hnot
    exact Finset.mem_biUnion.mpr ⟨(i, b), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨he, x₁, Sym2.mem_mk_left _ _⟩⟩
  have hB_le : ∀ p : Fin k × Bool, (B p).card ≤ 2 := by
    rintro ⟨i, b⟩
    let S (e : Sym2 (TightVerts k)) : Finset (Fin 5) :=
      Finset.univ.filter (fun x : Fin 5 ↦ Sum.inr (i, b, x) ∈ e)
    have hdisj : Set.PairwiseDisjoint (B (i, b) : Set (Sym2 (TightVerts k))) S := by
      intro e₁ he₁ e₂ he₂ hne
      change Disjoint (S e₁) (S e₂); rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact Set.disjoint_left.mp
        (hM.2 (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).1 hne)
        (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
    have hScard : ∀ e ∈ B (i, b), (S e).card = 2 := fun e he ↦ by
      obtain ⟨heMb, x₀, hx₀⟩ := Finset.mem_filter.mp he
      obtain ⟨heM, hnot⟩ := Finset.mem_filter.mp heMb
      obtain ⟨i₁, b₁, x₁, x₂, hxy, rfl⟩ := exists_inr_pair_of_edge_not_inl (hM.1 heM) hnot
      have hib : i₁ = i ∧ b₁ = b := by
        rcases Sym2.mem_iff.mp hx₀ with h | h <;>
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.1.symm⟩
      rcases hib with ⟨rfl, rfl⟩
      rw [show S s(.inr (i₁, b₁, x₁), .inr (i₁, b₁, x₂)) = {x₁, x₂} by ext y; simp [S],
        Finset.card_pair hxy]
    have hsum : 2 * (B (i, b)).card ≤ 5 := calc
      2 * (B (i, b)).card = ∑ e ∈ B (i, b), (S e).card := by
        rw [Finset.sum_congr rfl fun e he ↦ hScard e he]; simp [mul_comm]
      _ = ((B (i, b)).biUnion S).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 5 := by simp
    omega
  have hMb_le : Mb.card ≤ 4 * k := by
    refine (Finset.card_le_card hMb_sub).trans ((Finset.card_biUnion_le).trans ?_)
    exact (Finset.sum_le_sum fun p _ ↦ hB_le p).trans (by simp; omega)
  omega

private def tightMatchingEdge (k : ℕ) (p : Fin k × Fin 5) : Sym2 (TightVerts k) :=
  match p.2 with
  | 0 => s(.inl p.1, .inr (p.1, false, 1))
  | 1 => s(.inr (p.1, false, 0), .inr (p.1, false, 2))
  | 2 => s(.inr (p.1, false, 3), .inr (p.1, false, 4))
  | 3 => s(.inr (p.1, true, 0), .inr (p.1, true, 2))
  | 4 => s(.inr (p.1, true, 3), .inr (p.1, true, 4))

private def vertSlice {k : ℕ} : TightVerts k → Fin k
  | .inl j => j
  | .inr (j, _, _) => j

private lemma vertSlice_mem_tightMatchingEdge {k : ℕ} {p : Fin k × Fin 5}
    {w : TightVerts k} (hw : w ∈ tightMatchingEdge k p) : vertSlice w = p.1 := by
  rcases p with ⟨j, r⟩; fin_cases r <;>
    · simp only [tightMatchingEdge, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> rfl

private lemma disjoint_tightMatchingEdge {k : ℕ} {p q : Fin k × Fin 5} (hpq : p ≠ q) :
    Disjoint (tightMatchingEdge k p : Set (TightVerts k))
      (tightMatchingEdge k q : Set (TightVerts k)) := by
  rw [Set.disjoint_left]; intro w hwp hwq
  have hj : p.1 = q.1 :=
    (vertSlice_mem_tightMatchingEdge hwp).symm.trans (vertSlice_mem_tightMatchingEdge hwq)
  rcases p with ⟨j₁, r₁⟩; rcases q with ⟨j₂, r₂⟩
  dsimp at hj; subst hj
  have hr : r₁ ≠ r₂ := fun h ↦ hpq (Prod.ext rfl h)
  fin_cases r₁ <;> fin_cases r₂
  all_goals try exact False.elim (hr rfl)
  all_goals
    simp only [tightMatchingEdge, SetLike.mem_coe, Sym2.mem_iff] at hwp hwq
    rcases hwp with rfl | rfl <;> simp at hwq

/-- The maximum matching size of `fourRegularTightGraph k` is `5 * k`. -/
theorem maxMatchingSize_fourRegularTightGraph (k : ℕ) :
    (fourRegularTightGraph k).maxMatchingSize = 5 * k := by
  apply le_antisymm
  · exact maxMatchingSize_le_iff.mpr fun M hM ↦ card_matching_fourRegularTightGraph_le k hM
  · classical
    have hinj : Function.Injective (tightMatchingEdge k) := fun ⟨j, r⟩ q hpq ↦ by
      by_contra hne
      have hne_set : (tightMatchingEdge k (j, r) : Set (TightVerts k)).Nonempty := by
        fin_cases r <;> exact ⟨_, Sym2.mem_mk_left _ _⟩
      obtain ⟨w, hw⟩ := hne_set
      exact Set.disjoint_left.mp (disjoint_tightMatchingEdge hne) hw (hpq ▸ hw)
    let M : Finset (Sym2 (TightVerts k)) := Finset.univ.image (tightMatchingEdge k)
    have hM : (fourRegularTightGraph k).IsMatchingSet (M : Set (Sym2 (TightVerts k))) := by
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
      · obtain ⟨⟨j, r⟩, -, rfl⟩ := Finset.mem_image.mp he
        fin_cases r <;> simp [tightMatchingEdge]
      · obtain ⟨p₁, -, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨p₂, -, rfl⟩ := Finset.mem_image.mp he₂
        exact disjoint_tightMatchingEdge fun h ↦ hne (congrArg _ h)
    have hcard : M.card = 5 * k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, mul_comm]
    exact hcard ▸ hM.card_le_maxMatchingSize

/-! ### 5. Exact Δ-Edge Stability Number `6 * k` and `(6 / 11) * n` Sharpness -/

/-- The Δ-edge stability number of `fourRegularTightGraph k` equals `6 * k`. -/
theorem edgeStability_fourRegularTightGraph (k : ℕ) :
    edgeStability (fourRegularTightGraph k) = 6 * k := by
  by_cases hk : k = 0
  · subst hk
    rw [edgeStability_def, mul_zero]
    refine Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨∅, isMitigatingSet_iff.mpr ⟨by simp, ?_⟩, rfl⟩)
    rintro (j | ⟨j, _, _⟩) <;> exact Fin.elim0 j
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hne : fourRegularTightGraph k ≠ ⊥ :=
      ne_bot_iff_exists_adj.mpr ⟨.inl ⟨0, hkpos⟩, .inr (⟨0, hkpos⟩, false, 1), by simp⟩
    have hcore : core (fourRegularTightGraph k) = Finset.univ :=
      core_eq_univ_of_isRegularOfDegree (isRegularOfDegree_fourRegularTightGraph k)
    have hiso : (fourRegularTightGraph k).induce (core (fourRegularTightGraph k) : Set _) ≃g
        fourRegularTightGraph k :=
      { toEquiv :=
          { toFun := Subtype.val
            invFun := fun v ↦ ⟨v, Finset.mem_coe.mpr (hcore ▸ Finset.mem_univ v)⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := Iff.rfl }
    rw [edgeStability_eq_card_core_sub_maxMatchingSize hne, maxMatchingSize_congr hiso, hcore,
      Finset.card_univ, card_fourRegularTightVerts, maxMatchingSize_fourRegularTightGraph]
    omega

/-- Real-valued sharpness identity for `fourRegularTightGraph k`:
`edgeStability (fourRegularTightGraph k) = (6 / 11) * |V(G_k)|`. -/
theorem edgeStability_fourRegularTightGraph_real (k : ℕ) :
    (edgeStability (fourRegularTightGraph k) : ℝ) =
      (6 / 11 : ℝ) * Fintype.card (Fin k ⊕ (Fin k × Bool × Fin 5)) := by
  rw [edgeStability_fourRegularTightGraph, card_fourRegularTightVerts]
  push_cast
  ring

/-- **Existence of `2`-connected `4`-regular graphs attaining `(6 / 11) * |V|`**: for every
`k ≥ 2`, there exists a finite `2`-vertex-connected, `4`-regular simple graph `G` of order
`11 * k` with maximum matching size `5 * k` attaining `edgeStability G = (6 / 11) * |V|`. -/
theorem exists_two_connected_four_regular_tight (k : ℕ) (hk : 2 ≤ k) :
    ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = 11 * k ∧
        G.IsVertexConnected 2 ∧
        G.IsRegularOfDegree 4 ∧
        G.maxMatchingSize = 5 * k ∧
        (edgeStability G : ℝ) = (6 / 11 : ℝ) * Fintype.card V := by
  classical
  let V₀ := TightVerts k
  let G₀ := fourRegularTightGraph k
  let G : SimpleGraph (ULift.{u} V₀) := G₀.comap ULift.down
  let e : G ≃g G₀ :=
    { toEquiv := Equiv.ulift
      map_rel_iff' := Iff.rfl }
  have hcard : Fintype.card (ULift.{u} V₀) = 11 * k :=
    (Fintype.card_ulift V₀).trans (card_fourRegularTightVerts k)
  refine ⟨ULift.{u} V₀, inferInstance, G, inferInstance, hcard,
    e.isVertexConnected_iff.mp (isVertexConnected_two_fourRegularTightGraph hk),
    fun v ↦ (e.degree_eq v).symm.trans (isRegularOfDegree_fourRegularTightGraph k (e v)),
    (maxMatchingSize_congr e).trans (maxMatchingSize_fourRegularTightGraph k), ?_⟩
  rw [edgeStability_congr e, edgeStability_fourRegularTightGraph, hcard]
  push_cast
  ring

end Papers.arxiv_2403_05254
