module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Fuidio, Eduardo Canale, Rafael
   Sotelo, "QUBO formulation for the Snake-in-the-box and Coil-in-the-box problems",
   arXiv:2409.04476, https://arxiv.org/abs/2409.04476v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Qubo.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coil-in-the-Box Gadget Graph, Oriented Digraph, and Cycle Penalties

Undirected gadget graph `citbGadgetGraph N` (Figure 1), oriented gadget digraph
`citbDirectedGadget N` (Figure 2), embedded cycle family `citbCycleSet k` and `citbCycleIso k`,
and the backward-induction characterization of zero `H_C` and `H_R` penalties for the
Coil-in-the-Box QUBO formulation (Section III-D and Appendix) from Fuidio, Canale, and Sotelo,
*"QUBO formulation for the Snake-in-the-box and Coil-in-the-box problems"*, `arXiv:2409.04476v1`.

## Main declarations

- **Gadget vertices**: `CitbVertex`, `citbVertexEquiv`, `card_citbVertex`, `card_citbVertex_cube`.
- **Undirected and directed gadget graphs**: `citbGadgetAdj`, `citbGadgetGraph`,
  `citbDirectedAdj`, `citbDirectedGadget`, `hrOutSum`, and `hrOutSum_eq`.
- **Embedded cycle family**: `citbCycleSet`, `citbCycleFinset`, `card_citbCycleFinset`,
  `ncard_citbCycleSet`, `citbCycleIso`, and `connected_induce_citbCycleSet`.
- **Penalties and characterization**: `hcCitb`, `hrCitb`, `hcCitb_eq_zero_and_hrCitb_eq_zero_iff`,
  `hcCitb_eq_one_of_lt_three`, `exists_hrCitb_flip_diff_eq_four`, and
  `exists_hrCitb_flip_valid_cycle_diff_eq_two`.

## Source correspondence

- Section III-D (`V_path`, `V_cycles`, `E_path`, `E_cycles`, Figures 1–2): `CitbVertex`,
  `citbGadgetGraph`, `citbDirectedGadget`, `card_citbVertex_cube`, `hrOutSum`.
- Section III-D (`H_C`, `H_R`): `hcCitb`, `hrCitb`, `hcCitb_eq_zero_and_hrCitb_eq_zero_iff`.
-/

public section

namespace Papers.arxiv_2409_04476

open PaperLib

/-! ### Section 1: Gadget Vertices -/

section Vertices

/-- Vertex type of the Coil-in-the-Box gadget graph of path length `N`:
`path i` represents vertex `i.1 + 1` in `{1, ..., N}`, and `cycle k` represents
auxiliary cycle-closing vertex `(1, k.1 + 3)` in `{(1, 3), ..., (1, N)}`. -/
inductive CitbVertex (N : ℕ) : Type
  | path (i : Fin N) : CitbVertex N
  | cycle (k : Fin (N - 2)) : CitbVertex N
  deriving DecidableEq

/-- Canonical equivalence between `CitbVertex N` and `Fin N ⊕ Fin (N - 2)`. -/
def citbVertexEquiv (N : ℕ) : CitbVertex N ≃ Fin N ⊕ Fin (N - 2) where
  toFun
    | .path i => Sum.inl i
    | .cycle k => Sum.inr k
  invFun
    | Sum.inl i => .path i
    | Sum.inr k => .cycle k
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

@[simp, grind =]
lemma citbVertexEquiv_path {N : ℕ} (i : Fin N) :
    citbVertexEquiv N (.path i) = Sum.inl i := (rfl)

@[simp, grind =]
lemma citbVertexEquiv_cycle {N : ℕ} (k : Fin (N - 2)) :
    citbVertexEquiv N (.cycle k) = Sum.inr k := (rfl)

@[simp, grind =]
lemma citbVertexEquiv_symm_inl {N : ℕ} (i : Fin N) :
    (citbVertexEquiv N).symm (Sum.inl i) = .path i := (rfl)

@[simp, grind =]
lemma citbVertexEquiv_symm_inr {N : ℕ} (k : Fin (N - 2)) :
    (citbVertexEquiv N).symm (Sum.inr k) = .cycle k := (rfl)

/-- Canonical `Fintype` instance on `CitbVertex N`. -/
instance instFintypeCitbVertex (N : ℕ) : Fintype (CitbVertex N) :=
  Fintype.ofEquiv (Fin N ⊕ Fin (N - 2)) (citbVertexEquiv N).symm

/-- Splitting a sum over `CitbVertex N` into path vertices and cycle vertices. -/
theorem sum_citbVertex {α : Type*} [AddCommMonoid α] {N : ℕ} (f : CitbVertex N → α) :
    (∑ v : CitbVertex N, f v) =
      (∑ i : Fin N, f (.path i)) + ∑ k : Fin (N - 2), f (.cycle k) := by
  have h := Fintype.sum_equiv (citbVertexEquiv N) f
    (fun s ↦ match s with | Sum.inl i => f (.path i) | Sum.inr k => f (.cycle k))
    (fun v ↦ by cases v <;> simp)
  rw [h, Fintype.sum_sum_type]

/-- Universal quantification over `CitbVertex N` splits into path and cycle components. -/
theorem forall_citbVertex {N : ℕ} (P : CitbVertex N → Prop) :
    (∀ v, P v) ↔ (∀ i : Fin N, P (.path i)) ∧ ∀ k : Fin (N - 2), P (.cycle k) :=
  ⟨fun h ↦ ⟨fun i ↦ h (.path i), fun k ↦ h (.cycle k)⟩,
    fun ⟨hp, hc⟩ v ↦ match v with | .path i => hp i | .cycle k => hc k⟩

/-- Existential quantification over `CitbVertex N` splits into path and cycle components. -/
theorem exists_citbVertex {N : ℕ} (P : CitbVertex N → Prop) :
    (∃ v, P v) ↔ (∃ i : Fin N, P (.path i)) ∨ ∃ k : Fin (N - 2), P (.cycle k) :=
  ⟨fun ⟨v, hv⟩ ↦ match v with | .path i => Or.inl ⟨i, hv⟩ | .cycle k => Or.inr ⟨k, hv⟩,
    fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨.path i, hi⟩) (fun ⟨k, hk⟩ ↦ ⟨.cycle k, hk⟩)⟩

/-- Total vertex cardinality of `CitbVertex N`. -/
theorem card_citbVertex (N : ℕ) : Fintype.card (CitbVertex N) = N + (N - 2) := by
  rw [Fintype.card_congr (citbVertexEquiv N), Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]

/-- For hypercube dimension `n ≥ 2` and `N = 2 ^ n - 1`, `CitbVertex N` has `2 ^ (n + 1) - 4`
vertices. -/
theorem card_citbVertex_cube {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (CitbVertex (2 ^ n - 1)) = 2 ^ (n + 1) - 4 := by
  rw [card_citbVertex]
  have hpow : 4 ≤ 2 ^ n := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have hpow1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
  omega

end Vertices

/-! ### Section 2: Undirected Gadget Graph -/

section UndirectedGadget

/-- Adjacency relation of the undirected Coil-in-the-Box gadget graph. -/
def citbGadgetAdj {N : ℕ} : CitbVertex N → CitbVertex N → Prop
  | .path i, .path j => (SimpleGraph.pathGraph N).Adj i j
  | .path i, .cycle k => i.1 = 0 ∨ i.1 = k.1 + 2
  | .cycle k, .path i => i.1 = 0 ∨ i.1 = k.1 + 2
  | .cycle _, .cycle _ => False

lemma citbGadgetAdj_symm {N : ℕ} {u v : CitbVertex N} (h : citbGadgetAdj u v) :
    citbGadgetAdj v u := by
  cases u <;> cases v
  · exact (SimpleGraph.pathGraph N).adj_symm h
  · exact h
  · exact h
  · exact h

lemma citbGadgetAdj_loopless {N : ℕ} (u : CitbVertex N) : ¬citbGadgetAdj u u := by
  cases u with
  | path i => exact (SimpleGraph.pathGraph N).loopless.irrefl i
  | cycle k => exact id

/-- Decidability of `citbGadgetAdj`. -/
instance instDecidableRelCitbGadgetAdj (N : ℕ) :
    DecidableRel (citbGadgetAdj (N := N)) := fun u v ↦
  match u, v with
  | .path i, .path j => inferInstanceAs (Decidable ((SimpleGraph.pathGraph N).Adj i j))
  | .path i, .cycle k => inferInstanceAs (Decidable (i.1 = 0 ∨ i.1 = k.1 + 2))
  | .cycle k, .path i => inferInstanceAs (Decidable (i.1 = 0 ∨ i.1 = k.1 + 2))
  | .cycle _, .cycle _ => inferInstanceAs (Decidable False)

/-- Undirected Coil-in-the-Box gadget graph `G₁` of path length `N`. -/
def citbGadgetGraph (N : ℕ) : SimpleGraph (CitbVertex N) where
  Adj := citbGadgetAdj
  symm := ⟨fun _ _ ↦ citbGadgetAdj_symm⟩
  loopless := ⟨citbGadgetAdj_loopless⟩

lemma citbGadgetGraph_adj {N : ℕ} (u v : CitbVertex N) :
    (citbGadgetGraph N).Adj u v ↔ citbGadgetAdj u v := (Iff.rfl)

/-- Decidability of adjacency in `citbGadgetGraph N`. -/
instance instDecidableRelCitbGadgetGraphAdj (N : ℕ) :
    DecidableRel (citbGadgetGraph N).Adj :=
  fun u v ↦ decidable_of_iff (citbGadgetAdj u v) (citbGadgetGraph_adj u v).symm

@[simp]
theorem citbGadgetGraph_adj_path_path {N : ℕ} (i j : Fin N) :
    (citbGadgetGraph N).Adj (.path i) (.path j) ↔ (SimpleGraph.pathGraph N).Adj i j :=
  (Iff.rfl)

@[simp]
theorem citbGadgetGraph_adj_path_cycle {N : ℕ} (i : Fin N) (k : Fin (N - 2)) :
    (citbGadgetGraph N).Adj (.path i) (.cycle k) ↔ i.1 = 0 ∨ i.1 = k.1 + 2 :=
  (Iff.rfl)

@[simp]
theorem citbGadgetGraph_adj_cycle_path {N : ℕ} (k : Fin (N - 2)) (i : Fin N) :
    (citbGadgetGraph N).Adj (.cycle k) (.path i) ↔ i.1 = 0 ∨ i.1 = k.1 + 2 :=
  (Iff.rfl)

@[simp]
theorem citbGadgetGraph_adj_cycle_cycle {N : ℕ} (k l : Fin (N - 2)) :
    ¬(citbGadgetGraph N).Adj (.cycle k) (.cycle l) :=
  id

end UndirectedGadget

/-! ### Section 3: Oriented Gadget Digraph and Outgoing Sum -/

section DirectedGadget

/-- Adjacency relation of the oriented Coil-in-the-Box gadget digraph. -/
def citbDirectedAdj {N : ℕ} : CitbVertex N → CitbVertex N → Prop
  | .path i, .path j => i.1 + 1 = j.1
  | .path i, .cycle k => i.1 = k.1 + 2
  | .cycle _, .path i => i.1 = 0
  | .cycle _, .cycle _ => False

/-- Decidability of `citbDirectedAdj`. -/
instance instDecidableRelCitbDirectedAdj (N : ℕ) :
    DecidableRel (citbDirectedAdj (N := N)) := fun u v ↦
  match u, v with
  | .path i, .path j => inferInstanceAs (Decidable (i.1 + 1 = j.1))
  | .path i, .cycle k => inferInstanceAs (Decidable (i.1 = k.1 + 2))
  | .cycle _, .path i => inferInstanceAs (Decidable (i.1 = 0))
  | .cycle _, .cycle _ => inferInstanceAs (Decidable False)

/-- Oriented Coil-in-the-Box gadget digraph of path length `N`. -/
def citbDirectedGadget (N : ℕ) : Digraph (CitbVertex N) where
  Adj := citbDirectedAdj

lemma citbDirectedGadget_adj {N : ℕ} (u v : CitbVertex N) :
    (citbDirectedGadget N).Adj u v ↔ citbDirectedAdj u v := (Iff.rfl)

/-- Decidability of adjacency in `citbDirectedGadget N`. -/
instance instDecidableRelCitbDirectedGadgetAdj (N : ℕ) :
    DecidableRel (citbDirectedGadget N).Adj :=
  fun u v ↦ decidable_of_iff (citbDirectedAdj u v) (citbDirectedGadget_adj u v).symm

@[simp]
theorem citbDirectedGadget_adj_path_path {N : ℕ} (i j : Fin N) :
    (citbDirectedGadget N).Adj (.path i) (.path j) ↔ i.1 + 1 = j.1 :=
  (Iff.rfl)

@[simp]
theorem citbDirectedGadget_adj_path_cycle {N : ℕ} (i : Fin N) (k : Fin (N - 2)) :
    (citbDirectedGadget N).Adj (.path i) (.cycle k) ↔ i.1 = k.1 + 2 :=
  (Iff.rfl)

@[simp]
theorem citbDirectedGadget_adj_cycle_path {N : ℕ} (k : Fin (N - 2)) (i : Fin N) :
    (citbDirectedGadget N).Adj (.cycle k) (.path i) ↔ i.1 = 0 :=
  (Iff.rfl)

@[simp]
theorem citbDirectedGadget_adj_cycle_cycle {N : ℕ} (k l : Fin (N - 2)) :
    ¬(citbDirectedGadget N).Adj (.cycle k) (.cycle l) :=
  id

/-- Outgoing indicator sum `\sum_{v : u \to v} p_v` for a path vertex `u` in
`citbDirectedGadget N`. -/
def hrOutSum {N : ℕ} (p : CitbVertex N → ℝ) (u : Fin N) : ℝ :=
  ∑ v : CitbVertex N, if (citbDirectedGadget N).Adj (.path u) v then p v else 0

lemma hrOutSum_def {N : ℕ} (p : CitbVertex N → ℝ) :
    hrOutSum p =
      fun u ↦ ∑ v : CitbVertex N, if (citbDirectedGadget N).Adj (.path u) v then p v else 0 :=
  (rfl)

lemma hrOutSum_apply {N : ℕ} (p : CitbVertex N → ℝ) (u : Fin N) :
    hrOutSum p u =
      ∑ v : CitbVertex N, if (citbDirectedGadget N).Adj (.path u) v then p v else 0 :=
  (rfl)

/-- Closed-form decomposition of `hrOutSum p u` into the forward path neighbor (when
`u.1 + 1 < N`) and the outgoing cycle vertex (when `2 ≤ u.1`). -/
theorem hrOutSum_eq {N : ℕ} (p : CitbVertex N → ℝ) (u : Fin N) :
    hrOutSum p u =
      (if h₁ : u.1 + 1 < N then p (.path ⟨u.1 + 1, h₁⟩) else 0) +
        (if h₂ : 2 ≤ u.1 then p (.cycle ⟨u.1 - 2, by omega⟩) else 0) := by
  rw [hrOutSum_apply, sum_citbVertex]
  congr 1
  · by_cases h₁ : u.1 + 1 < N
    · rw [dite_eq_left h₁]
      let j₀ : Fin N := ⟨u.1 + 1, h₁⟩
      have hcongr : (∑ j : Fin N,
          if (citbDirectedGadget N).Adj (.path u) (.path j) then p (.path j) else 0) =
          ∑ j : Fin N, if j = j₀ then p (.path j) else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [citbDirectedGadget_adj_path_path, Fin.ext_iff, j₀, eq_comm]
      rw [hcongr, Finset.sum_ite_eq' Finset.univ j₀ (fun j ↦ p (.path j)),
        ite_eq_left (Finset.mem_univ j₀)]
    · rw [dite_eq_right h₁]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : ¬(citbDirectedGadget N).Adj (.path u) (.path j) := by
        rw [citbDirectedGadget_adj_path_path]
        omega
      exact ite_eq_right hne
  · by_cases h₂ : 2 ≤ u.1
    · rw [dite_eq_left h₂]
      let k₀ : Fin (N - 2) := ⟨u.1 - 2, by omega⟩
      have hcongr : (∑ k : Fin (N - 2),
          if (citbDirectedGadget N).Adj (.path u) (.cycle k) then p (.cycle k) else 0) =
          ∑ k : Fin (N - 2), if k = k₀ then p (.cycle k) else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hiff : (citbDirectedGadget N).Adj (.path u) (.cycle k) ↔ k = k₀ := by
          rw [citbDirectedGadget_adj_path_cycle, Fin.ext_iff]
          dsimp [k₀]
          omega
        simp only [hiff]
      rw [hcongr, Finset.sum_ite_eq' Finset.univ k₀ (fun k ↦ p (.cycle k)),
        ite_eq_left (Finset.mem_univ k₀)]
    · rw [dite_eq_right h₂]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : ¬(citbDirectedGadget N).Adj (.path u) (.cycle k) := by
        rw [citbDirectedGadget_adj_path_cycle]
        omega
      exact ite_eq_right hne

/-- Evaluation of `hrOutSum` at an interior path vertex with `2 ≤ u.1` and `u.1 + 1 < N`. -/
theorem hrOutSum_eq_add {N : ℕ} (p : CitbVertex N → ℝ) (u : Fin N)
    (h₁ : u.1 + 1 < N) (h₂ : 2 ≤ u.1) :
    hrOutSum p u = p (.path ⟨u.1 + 1, h₁⟩) + p (.cycle ⟨u.1 - 2, by omega⟩) := by
  rw [hrOutSum_eq, dite_eq_left h₁, dite_eq_left h₂]

/-- Evaluation of `hrOutSum` at early path vertices `u.1 < 2` with `u.1 + 1 < N`. -/
theorem hrOutSum_eq_path {N : ℕ} (p : CitbVertex N → ℝ) (u : Fin N)
    (h₁ : u.1 + 1 < N) (h₂ : u.1 < 2) :
    hrOutSum p u = p (.path ⟨u.1 + 1, h₁⟩) := by
  rw [hrOutSum_eq, dite_eq_left h₁, dite_eq_right (by omega), add_zero]

/-- Evaluation of `hrOutSum` at the final path vertex `u.1 + 1 = N` when `2 ≤ u.1`. -/
theorem hrOutSum_eq_cycle {N : ℕ} (p : CitbVertex N → ℝ) (u : Fin N)
    (h₁ : u.1 + 1 = N) (h₂ : 2 ≤ u.1) :
    hrOutSum p u = p (.cycle ⟨u.1 - 2, by omega⟩) := by
  rw [hrOutSum_eq, dite_eq_right (by omega), dite_eq_left h₂, zero_add]

/-- Evaluation of `hrOutSum` at the final path vertex `u.1 + 1 = N` when `u.1 < 2`. -/
theorem hrOutSum_eq_zero {N : ℕ} (p : CitbVertex N → ℝ) (u : Fin N)
    (h₁ : u.1 + 1 = N) (h₂ : u.1 < 2) :
    hrOutSum p u = 0 := by
  rw [hrOutSum_eq, dite_eq_right (by omega), dite_eq_right (by omega), add_zero]

/-- Evaluating `hrOutSum` at the zero vector yields `0`. -/
@[simp]
theorem hrOutSum_zero {N : ℕ} (u : Fin N) : hrOutSum (0 : CitbVertex N → ℝ) u = 0 := by
  simp [hrOutSum_apply]

/-- `hrOutSum p u` is nonnegative whenever `p` is entrywise nonnegative. -/
theorem hrOutSum_nonneg {N : ℕ} {p : CitbVertex N → ℝ} (hp : ∀ v, 0 ≤ p v) (u : Fin N) :
    0 ≤ hrOutSum p u := by
  rw [hrOutSum_apply]
  refine Finset.sum_nonneg fun v _ ↦ ?_
  split_ifs
  · exact hp v
  · exact le_rfl

/-- On binary inputs `p`, `hrOutSum p u` takes natural-number values in `ℝ`. -/
theorem exists_nat_hrOutSum {N : ℕ} {p : CitbVertex N → ℝ} (hp : UnitCommitment.IsBinaryVec p)
    (u : Fin N) : ∃ m : ℕ, hrOutSum p u = m := by
  rw [hrOutSum_eq]
  have hterm : ∀ v : CitbVertex N, ∃ m : ℕ, p v = m := fun v ↦ by
    rcases (UnitCommitment.isBinaryVec_iff p).mp hp v with h0 | h1
    · exact ⟨0, by simp [h0]⟩
    · exact ⟨1, by simp [h1]⟩
  by_cases h₁ : u.1 + 1 < N <;> by_cases h₂ : 2 ≤ u.1
  · obtain ⟨m₁, hm₁⟩ := hterm (.path ⟨u.1 + 1, h₁⟩)
    obtain ⟨m₂, hm₂⟩ := hterm (.cycle ⟨u.1 - 2, by omega⟩)
    exact ⟨m₁ + m₂, by simp [h₁, h₂, hm₁, hm₂]⟩
  · obtain ⟨m₁, hm₁⟩ := hterm (.path ⟨u.1 + 1, h₁⟩)
    exact ⟨m₁, by simp [h₁, h₂, hm₁]⟩
  · obtain ⟨m₂, hm₂⟩ := hterm (.cycle ⟨u.1 - 2, by omega⟩)
    exact ⟨m₂, by simp [h₁, h₂, hm₂]⟩
  · exact ⟨0, by simp [h₁, h₂]⟩

end DirectedGadget

/-! ### Section 4: Embedded Cycles in `citbGadgetGraph` -/

section EmbeddedCycles

/-- Canonical `(k.1 + 4)`-cycle vertex subset in `CitbVertex N`, consisting of `path i` for
`i.1 ≤ k.1 + 2` together with `cycle k`. -/
def citbCycleSet {N : ℕ} (k : Fin (N - 2)) : Set (CitbVertex N) :=
  {v | match v with | .path i => i.1 ≤ k.1 + 2 | .cycle l => l = k}

lemma citbCycleSet_def {N : ℕ} (k : Fin (N - 2)) :
    citbCycleSet k = {v | match v with | .path i => i.1 ≤ k.1 + 2 | .cycle l => l = k} :=
  (rfl)

@[simp, grind =]
lemma mem_citbCycleSet_path {N : ℕ} (k : Fin (N - 2)) (i : Fin N) :
    CitbVertex.path i ∈ citbCycleSet k ↔ i.1 ≤ k.1 + 2 :=
  (Iff.rfl)

@[simp, grind =]
lemma mem_citbCycleSet_cycle {N : ℕ} (k l : Fin (N - 2)) :
    CitbVertex.cycle l ∈ citbCycleSet k ↔ l = k :=
  (Iff.rfl)

lemma mem_citbCycleSet {N : ℕ} (k : Fin (N - 2)) (v : CitbVertex N) :
    v ∈ citbCycleSet k ↔ (∃ i : Fin N, v = .path i ∧ i.1 ≤ k.1 + 2) ∨ v = .cycle k := by
  cases v with
  | path i => simp
  | cycle l => simp

/-- Computable decidability of membership in `citbCycleSet k`. -/
instance instDecidablePredMemCitbCycleSet {N : ℕ} (k : Fin (N - 2)) :
    DecidablePred (· ∈ citbCycleSet k) := fun v ↦
  match v with
  | .path i => decidable_of_iff (i.1 ≤ k.1 + 2) (mem_citbCycleSet_path k i).symm
  | .cycle l => decidable_of_iff (l = k) (mem_citbCycleSet_cycle k l).symm

/-- Finite-set version of `citbCycleSet k`. -/
def citbCycleFinset {N : ℕ} (k : Fin (N - 2)) : Finset (CitbVertex N) :=
  insert (.cycle k)
    ((Finset.univ : Finset (Fin (k.1 + 3))).map
      ⟨fun (j : Fin (k.1 + 3)) ↦ .path ⟨j.1, by omega⟩, fun _ _ hab ↦
        Fin.ext (congrArg (Fin.val : Fin N → ℕ) (CitbVertex.path.inj hab))⟩)

@[simp]
theorem mem_citbCycleFinset {N : ℕ} (k : Fin (N - 2)) (v : CitbVertex N) :
    v ∈ citbCycleFinset k ↔ v ∈ citbCycleSet k := by
  rw [citbCycleFinset, Finset.mem_insert, Finset.mem_map]
  cases v with
  | path i =>
    simp only [mem_citbCycleSet_path]
    constructor
    · rintro (h | ⟨j, _, hj⟩)
      · cases h
      · have hjlt : j.1 < k.1 + 3 := j.2
        have hval : j.1 = i.1 := congrArg (Fin.val : Fin N → ℕ) (CitbVertex.path.inj hj)
        omega
    · intro hi
      exact Or.inr ⟨⟨i.1, by omega⟩, Finset.mem_univ _, rfl⟩
  | cycle l =>
    simp [eq_comm]

@[simp, norm_cast]
theorem coe_citbCycleFinset {N : ℕ} (k : Fin (N - 2)) :
    (citbCycleFinset k : Set (CitbVertex N)) = citbCycleSet k := by
  ext v
  exact mem_citbCycleFinset k v

/-- The finset `citbCycleFinset k` has cardinality `k.1 + 4`. -/
theorem card_citbCycleFinset {N : ℕ} (k : Fin (N - 2)) :
    (citbCycleFinset k).card = k.1 + 4 := by
  rw [citbCycleFinset, Finset.card_insert_of_notMem]
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · simp

/-- The set `citbCycleSet k` has cardinality `k.1 + 4`. -/
theorem ncard_citbCycleSet {N : ℕ} (k : Fin (N - 2)) :
    (citbCycleSet k).ncard = k.1 + 4 := by
  rw [← coe_citbCycleFinset, Set.ncard_coe_finset, card_citbCycleFinset]

private def citbCycleVertex {N : ℕ} (k : Fin (N - 2)) (j : Fin (k.1 + 4)) : citbCycleSet k :=
  if h : j.1 ≤ k.1 + 2 then ⟨.path ⟨j.1, by omega⟩, by simpa using h⟩
  else ⟨.cycle k, by simp⟩

private def citbCycleIndex {N : ℕ} (k : Fin (N - 2)) (v : citbCycleSet k) : Fin (k.1 + 4) :=
  match v.1, v.2 with
  | .path i, hi => ⟨i.1, by have := (mem_citbCycleSet_path k i).mp hi; omega⟩
  | .cycle _, _ => ⟨k.1 + 3, by omega⟩

/-- Explicit graph isomorphism from `cycleGraph (k.1 + 4)` onto the induced subgraph
`(citbGadgetGraph N).induce (citbCycleSet k)`. -/
def citbCycleIso {N : ℕ} (k : Fin (N - 2)) :
    SimpleGraph.cycleGraph (k.1 + 4) ≃g (citbGadgetGraph N).induce (citbCycleSet k) where
  toFun := citbCycleVertex k
  invFun := citbCycleIndex k
  left_inv j := by
    have hjlt : j.1 < k.1 + 4 := j.2
    dsimp [citbCycleVertex]
    split_ifs with h
    · rfl
    · exact Fin.ext (by change k.1 + 3 = j.1; omega)
  right_inv v := by
    rcases v with ⟨v, hv⟩
    cases v with
    | path i =>
      dsimp [citbCycleIndex, citbCycleVertex]
      have hi : i.1 ≤ k.1 + 2 := (mem_citbCycleSet_path k i).mp hv
      simp [hi]
    | cycle l =>
      have hl : l = k := (mem_citbCycleSet_cycle k l).mp hv
      subst hl
      dsimp [citbCycleIndex, citbCycleVertex]
      simp
  map_rel_iff' {a b} := by
    have hadj_fin : ∀ x y : Fin (k.1 + 4),
        x - y = 1 ↔ (y.1 + 1 < k.1 + 4 ∧ x.1 = y.1 + 1) ∨ (y.1 + 1 = k.1 + 4 ∧ x.1 = 0) := by
      intro x y
      rw [sub_eq_iff_eq_add, Fin.ext_iff, Fin.val_add]
      have h1 : ((1 : Fin (k.1 + 4)) : ℕ) = 1 := by
        rw [Fin.val_one']
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1, add_comm 1 y.1]
      by_cases hy : y.1 + 1 < k.1 + 4
      · rw [Nat.mod_eq_of_lt hy]
        constructor
        · intro hx
          exact Or.inl ⟨hy, hx⟩
        · rintro (⟨_, hx⟩ | ⟨hbot, _⟩)
          · exact hx
          · omega
      · have hy' : y.1 + 1 = k.1 + 4 := by omega
        rw [hy', Nat.mod_self]
        constructor
        · intro hx
          exact Or.inr ⟨rfl, hx⟩
        · rintro (⟨htop, _⟩ | ⟨_, hx⟩)
          · omega
          · exact hx
    have hcyc : (SimpleGraph.cycleGraph (k.1 + 4)).Adj a b ↔ a - b = 1 ∨ b - a = 1 := by
      simpa [add_assoc] using (SimpleGraph.cycleGraph_adj (n := k.1 + 2) (u := a) (v := b))
    rw [hcyc, hadj_fin a b, hadj_fin b a]
    dsimp [citbCycleVertex]
    by_cases ha : a.1 ≤ k.1 + 2 <;> by_cases hb : b.1 ≤ k.1 + 2
    · simp only [ha, hb, ↓reduceDIte, SimpleGraph.induce_adj, citbGadgetGraph_adj_path_path,
        SimpleGraph.pathGraph_adj]
      omega
    · simp only [ha, hb, ↓reduceDIte, SimpleGraph.induce_adj, citbGadgetGraph_adj_path_cycle]
      omega
    · simp only [ha, hb, ↓reduceDIte, SimpleGraph.induce_adj, citbGadgetGraph_adj_cycle_path]
      omega
    · simp only [ha, hb, ↓reduceDIte, SimpleGraph.induce_adj, citbGadgetGraph_adj_cycle_cycle,
        false_iff]
      omega

@[simp]
theorem citbCycleIso_apply_of_le {N : ℕ} (k : Fin (N - 2)) (j : Fin (k.1 + 4))
    (hj : j.1 ≤ k.1 + 2) :
    ((citbCycleIso k j : citbCycleSet k) : CitbVertex N) = .path ⟨j.1, by omega⟩ := by
  change (citbCycleVertex k j : CitbVertex N) = _
  simp [citbCycleVertex, hj]

@[simp]
theorem citbCycleIso_apply_last {N : ℕ} (k : Fin (N - 2)) :
    ((citbCycleIso k ⟨k.1 + 3, by omega⟩ : citbCycleSet k) : CitbVertex N) = .cycle k := by
  change (citbCycleVertex k ⟨k.1 + 3, by omega⟩ : CitbVertex N) = _
  simp [citbCycleVertex]

/-- Every induced subgraph `(citbGadgetGraph N).induce (citbCycleSet k)` is connected. -/
theorem connected_induce_citbCycleSet {N : ℕ} (k : Fin (N - 2)) :
    ((citbGadgetGraph N).induce (citbCycleSet k)).Connected :=
  (citbCycleIso k).connected_iff.mp (SimpleGraph.connected_cycleGraph_add_one (n := k.1 + 3))

end EmbeddedCycles

/-! ### Section 5: CITB Cycle Penalties and Backward-Induction Theorem -/

section Penalties

/-- Single-cycle selection penalty `H_C(p) = (1 - \sum_{u \in V_{cycle}} p_u)^2`. -/
def hcCitb {N : ℕ} (p : CitbVertex N → ℝ) : ℝ :=
  (1 - ∑ k : Fin (N - 2), p (.cycle k)) ^ 2

lemma hcCitb_def {N : ℕ} (p : CitbVertex N → ℝ) :
    hcCitb p = (1 - ∑ k : Fin (N - 2), p (.cycle k)) ^ 2 := (rfl)

@[simp, grind =]
lemma hcCitb_apply {N : ℕ} (p : CitbVertex N → ℝ) :
    hcCitb p = (1 - ∑ k : Fin (N - 2), p (.cycle k)) ^ 2 := (rfl)

/-- Directed path-consistency penalty
`H_R(p) = \sum_{u \in V_{path}} (p_u - \sum_{v : u \to v} p_v)^2`. -/
def hrCitb {N : ℕ} (p : CitbVertex N → ℝ) : ℝ :=
  ∑ u : Fin N, (p (.path u) - hrOutSum p u) ^ 2

lemma hrCitb_def {N : ℕ} (p : CitbVertex N → ℝ) :
    hrCitb p = ∑ u : Fin N, (p (.path u) - hrOutSum p u) ^ 2 := (rfl)

@[simp, grind =]
lemma hrCitb_apply {N : ℕ} (p : CitbVertex N → ℝ) :
    hrCitb p = ∑ u : Fin N, (p (.path u) - hrOutSum p u) ^ 2 := (rfl)

/-- `hcCitb p` is always nonnegative. -/
theorem hcCitb_nonneg {N : ℕ} (p : CitbVertex N → ℝ) : 0 ≤ hcCitb p :=
  sq_nonneg _

/-- `hrCitb p` is always nonnegative. -/
theorem hrCitb_nonneg {N : ℕ} (p : CitbVertex N → ℝ) : 0 ≤ hrCitb p :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma exists_nat_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ a ∈ s, ∃ m : ℕ, f a = m) : ∃ m : ℕ, ∑ a ∈ s, f a = m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s has ih =>
    obtain ⟨m₁, hm₁⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨m₂, hm₂⟩ := ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    exact ⟨m₁ + m₂, by rw [Finset.sum_insert has, hm₁, hm₂, Nat.cast_add]⟩

private lemma exists_nat_sub_sq {m₁ m₂ : ℕ} : ∃ m : ℕ, ((m₁ : ℝ) - (m₂ : ℝ)) ^ 2 = m := by
  rcases le_total m₁ m₂ with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨d ^ 2, ?_⟩
    push_cast
    ring
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨d ^ 2, ?_⟩
    push_cast
    ring

/-- On binary vectors `p`, `hcCitb p` takes natural-number values in `ℝ`. -/
theorem exists_nat_hcCitb {N : ℕ} {p : CitbVertex N → ℝ} (hp : UnitCommitment.IsBinaryVec p) :
    ∃ m : ℕ, hcCitb p = m := by
  have hsum : ∃ m : ℕ, ∑ k : Fin (N - 2), p (.cycle k) = m := by
    refine exists_nat_sum Finset.univ (fun k ↦ p (.cycle k)) fun k _ ↦ ?_
    rcases (UnitCommitment.isBinaryVec_iff p).mp hp (.cycle k) with h0 | h1
    · exact ⟨0, by simp [h0]⟩
    · exact ⟨1, by simp [h1]⟩
  obtain ⟨m, hm⟩ := hsum
  rw [hcCitb_apply, hm]
  simpa using exists_nat_sub_sq (m₁ := 1) (m₂ := m)

/-- On binary vectors `p`, `hrCitb p` takes natural-number values in `ℝ`. -/
theorem exists_nat_hrCitb {N : ℕ} {p : CitbVertex N → ℝ} (hp : UnitCommitment.IsBinaryVec p) :
    ∃ m : ℕ, hrCitb p = m := by
  rw [hrCitb_apply]
  refine exists_nat_sum Finset.univ (fun u ↦ (p (.path u) - hrOutSum p u) ^ 2) fun u _ ↦ ?_
  obtain ⟨m₂, hm₂⟩ := exists_nat_hrOutSum hp u
  rcases (UnitCommitment.isBinaryVec_iff p).mp hp (.path u) with h0 | h1
  · rw [h0, hm₂]
    simpa using exists_nat_sub_sq (m₁ := 0) (m₂ := m₂)
  · rw [h1, hm₂]
    simpa using exists_nat_sub_sq (m₁ := 1) (m₂ := m₂)

/-- Evaluating `hcCitb` at the zero vector yields `1`. -/
theorem hcCitb_zero {N : ℕ} : hcCitb (0 : CitbVertex N → ℝ) = 1 := by
  simp

/-- Evaluating `hrCitb` at the zero vector yields `0`. -/
theorem hrCitb_zero {N : ℕ} : hrCitb (0 : CitbVertex N → ℝ) = 0 := by
  simp

/-- `hcCitb p = 0` iff the sum of `p` over cycle vertices equals `1`. -/
theorem hcCitb_eq_zero_iff {N : ℕ} (p : CitbVertex N → ℝ) :
    hcCitb p = 0 ↔ ∑ k : Fin (N - 2), p (.cycle k) = 1 := by
  rw [hcCitb_apply, sq_eq_zero_iff, sub_eq_zero, eq_comm]

/-- `hrCitb p = 0` iff `p (.path u) = hrOutSum p u` for every path vertex `u`. -/
theorem hrCitb_eq_zero_iff {N : ℕ} (p : CitbVertex N → ℝ) :
    hrCitb p = 0 ↔ ∀ u : Fin N, p (.path u) = hrOutSum p u := by
  rw [hrCitb_apply, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h u ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h u (Finset.mem_univ _))),
    fun h u _ ↦ by rw [h u, sub_self, sq, mul_zero]⟩

/-- Any binary vector supported on `citbCycleSet k` satisfies `hcCitb p = 0`. -/
theorem hcCitb_eq_zero_of_iff_mem_citbCycleSet {N : ℕ} (k : Fin (N - 2))
    {p : CitbVertex N → ℝ} (hp : UnitCommitment.IsBinaryVec p)
    (hmem : ∀ v, p v = 1 ↔ v ∈ citbCycleSet k) : hcCitb p = 0 := by
  rw [hcCitb_eq_zero_iff]
  have hcongr : (∑ j : Fin (N - 2), p (.cycle j)) =
      ∑ j : Fin (N - 2), if j = k then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = k
    · rw [ite_eq_left hj, (hmem (.cycle j)).mpr (by simpa using hj)]
    · rw [ite_eq_right hj]
      rcases (UnitCommitment.isBinaryVec_iff p).mp hp (.cycle j) with h0 | h1
      · exact h0
      · exact absurd ((hmem (.cycle j)).mp h1) (by simpa using hj)
  rw [hcongr, Finset.sum_ite_eq' Finset.univ k (fun _ ↦ (1 : ℝ))]
  exact ite_eq_left (Finset.mem_univ k)

/-- Any binary vector supported on `citbCycleSet k` satisfies `hrCitb p = 0`. -/
theorem hrCitb_eq_zero_of_iff_mem_citbCycleSet {N : ℕ} (k : Fin (N - 2))
    {p : CitbVertex N → ℝ} (hp : UnitCommitment.IsBinaryVec p)
    (hmem : ∀ v, p v = 1 ↔ v ∈ citbCycleSet k) : hrCitb p = 0 := by
  have hp_zero : ∀ v, v ∉ citbCycleSet k → p v = 0 := fun v hv ↦ by
    rcases (UnitCommitment.isBinaryVec_iff p).mp hp v with h0 | h1
    · exact h0
    · exact absurd ((hmem v).mp h1) hv
  rw [hrCitb_eq_zero_iff]
  intro u
  have hc : ∀ l : Fin (N - 2), p (.cycle l) = if l = k then 1 else 0 := fun l ↦ by
    split_ifs with hl
    · exact (hmem (.cycle l)).mpr (by simpa using hl)
    · exact hp_zero (.cycle l) (by simpa using hl)
  rcases lt_trichotomy u.1 (k.1 + 2) with hu_lt | hu_eq | hu_gt
  · have hu1 : u.1 + 1 < N := by omega
    have hpu : p (.path u) = 1 := (hmem (.path u)).mpr (by simpa using le_of_lt hu_lt)
    have hpnext : p (.path ⟨u.1 + 1, hu1⟩) = 1 := (hmem _).mpr (by simp; omega)
    rw [hpu, hrOutSum_eq, dite_eq_left hu1, hpnext]
    split_ifs with hu2
    · simp [hc, Fin.ext_iff]; omega
    · rw [add_zero]
  · have hpu : p (.path u) = 1 := (hmem (.path u)).mpr (by simpa using le_of_eq hu_eq)
    have hu2 : 2 ≤ u.1 := by omega
    have hcyc : p (.cycle ⟨u.1 - 2, by omega⟩) = 1 := by
      simp [hc, Fin.ext_iff]; omega
    rw [hpu, hrOutSum_eq, dite_eq_left hu2, hcyc]
    split_ifs with hu1
    · have hpnext : p (.path ⟨u.1 + 1, hu1⟩) = 0 := hp_zero _ (by simp; omega)
      rw [hpnext, zero_add]
    · rw [zero_add]
  · have hpu : p (.path u) = 0 := hp_zero (.path u) (by simp; omega)
    have hu2 : 2 ≤ u.1 := by omega
    have hcyc : p (.cycle ⟨u.1 - 2, by omega⟩) = 0 := by
      simp [hc, Fin.ext_iff]; omega
    rw [hpu, hrOutSum_eq, dite_eq_left hu2, hcyc]
    split_ifs with hu1
    · have hpnext : p (.path ⟨u.1 + 1, hu1⟩) = 0 := hp_zero _ (by simp; omega)
      rw [hpnext, zero_add]
    · rw [zero_add]

/-- The indicator vector of `citbCycleSet k` zeroes `hcCitb`. -/
theorem hcCitb_ind_citbCycleSet {N : ℕ} (k : Fin (N - 2))
    [DecidablePred (· ∈ citbCycleSet k)] :
    hcCitb (fun v ↦ if v ∈ citbCycleSet k then (1 : ℝ) else 0) = 0 := by
  refine hcCitb_eq_zero_of_iff_mem_citbCycleSet k ?_ ?_
  · rw [UnitCommitment.isBinaryVec_iff]
    intro v
    split_ifs <;> simp
  · intro v
    split_ifs with hv <;> simp [hv]

/-- The indicator vector of `citbCycleSet k` zeroes `hrCitb`. -/
theorem hrCitb_ind_citbCycleSet {N : ℕ} (k : Fin (N - 2))
    [DecidablePred (· ∈ citbCycleSet k)] :
    hrCitb (fun v ↦ if v ∈ citbCycleSet k then (1 : ℝ) else 0) = 0 := by
  refine hrCitb_eq_zero_of_iff_mem_citbCycleSet k ?_ ?_
  · rw [UnitCommitment.isBinaryVec_iff]
    intro v
    split_ifs <;> simp
  · intro v
    split_ifs with hv <;> simp [hv]

/-- **Backward-induction characterization of `hcCitb p = 0 ∧ hrCitb p = 0`**: for `3 ≤ N` and a
binary vector `p`, `hcCitb p = 0 ∧ hrCitb p = 0` holds if and only if `p` is the indicator of
some canonical cycle set `citbCycleSet k`. -/
theorem hcCitb_eq_zero_and_hrCitb_eq_zero_iff {N : ℕ} (hN : 3 ≤ N)
    {p : CitbVertex N → ℝ} (hp : UnitCommitment.IsBinaryVec p) :
    hcCitb p = 0 ∧ hrCitb p = 0 ↔
      ∃ k : Fin (N - 2), ∀ v, p v = 1 ↔ v ∈ citbCycleSet k := by
  constructor
  · rintro ⟨hhc, hhr⟩
    rw [hcCitb_eq_zero_iff] at hhc
    rw [hrCitb_eq_zero_iff] at hhr
    have hex : ∃ k : Fin (N - 2), p (.cycle k) = 1 := by
      by_contra hnone
      push Not at hnone
      have h0 : ∀ k : Fin (N - 2), p (.cycle k) = 0 := fun k ↦
        ((UnitCommitment.isBinaryVec_iff p).mp hp (.cycle k)).resolve_right (hnone k)
      have hsum0 : ∑ k : Fin (N - 2), p (.cycle k) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ h0 k
      linarith
    obtain ⟨k, hk⟩ := hex
    have huniq : ∀ j : Fin (N - 2), j ≠ k → p (.cycle j) = 0 := by
      intro j hjk
      rcases (UnitCommitment.isBinaryVec_iff p).mp hp (.cycle j) with h0 | h1
      · exact h0
      · exfalso
        have hsum_ge : p (.cycle k) + p (.cycle j) ≤ ∑ l : Fin (N - 2), p (.cycle l) := by
          have hkj : ({k, j} : Finset (Fin (N - 2))) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hkj
            (fun l _ _ ↦ hp.nonneg (.cycle l))
          rwa [Finset.sum_pair hjk.symm] at hle
        linarith
    have hback : ∀ d : ℕ, ∀ i : Fin N, i.1 + d = N - 1 →
        (p (.path i) = 1 ↔ i.1 ≤ k.1 + 2) := by
      intro d
      induction d with
      | zero =>
        intro i hi
        have hi1 : ¬(i.1 + 1 < N) := by omega
        have hi2 : 2 ≤ i.1 := by omega
        have hpi := hhr i
        rw [hrOutSum_eq] at hpi
        simp only [hi1, ↓reduceDIte, hi2, zero_add] at hpi
        rw [hpi]
        by_cases hle : i.1 ≤ k.1 + 2
        · have heqk : (⟨i.1 - 2, by omega⟩ : Fin (N - 2)) = k := Fin.ext (by dsimp; omega)
          rw [heqk, hk]
          exact ⟨fun _ ↦ hle, fun _ ↦ rfl⟩
        · have hnek : (⟨i.1 - 2, by omega⟩ : Fin (N - 2)) ≠ k :=
            Fin.ext_iff.not.mpr (by dsimp; omega)
          rw [huniq _ hnek]
          exact ⟨fun h ↦ absurd h zero_ne_one, fun h ↦ absurd h hle⟩
      | succ d ih =>
        intro i hi
        have hi1 : i.1 + 1 < N := by omega
        let i' : Fin N := ⟨i.1 + 1, hi1⟩
        have hih := ih i' (by dsimp [i']; omega)
        have hpi := hhr i
        rw [hrOutSum_eq] at hpi
        simp only [hi1, ↓reduceDIte] at hpi
        by_cases hi2 : 2 ≤ i.1
        · simp only [hi2, ↓reduceDIte] at hpi
          by_cases hle : i.1 ≤ k.1 + 2
          · refine ⟨fun _ ↦ hle, fun _ ↦ ?_⟩
            by_cases heq : i.1 = k.1 + 2
            · have hp_next : p (.path i') = 0 :=
                ((UnitCommitment.isBinaryVec_iff p).mp hp (.path i')).resolve_right
                  (fun h ↦ by have := hih.mp h; dsimp [i'] at this; omega)
              have heqk : (⟨i.1 - 2, by omega⟩ : Fin (N - 2)) = k :=
                Fin.ext (by dsimp; omega)
              rw [hpi, hp_next, heqk, hk, zero_add]
            · have hp_next : p (.path i') = 1 := hih.mpr (by dsimp [i']; omega)
              have hnek : (⟨i.1 - 2, by omega⟩ : Fin (N - 2)) ≠ k :=
                Fin.ext_iff.not.mpr (by dsimp; omega)
              rw [hpi, hp_next, huniq _ hnek, add_zero]
          · have hp_next : p (.path i') = 0 :=
              ((UnitCommitment.isBinaryVec_iff p).mp hp (.path i')).resolve_right
                (fun h ↦ by have := hih.mp h; dsimp [i'] at this; omega)
            have hnek : (⟨i.1 - 2, by omega⟩ : Fin (N - 2)) ≠ k :=
              Fin.ext_iff.not.mpr (by dsimp; omega)
            rw [hpi, hp_next, huniq _ hnek, add_zero]
            exact ⟨fun h ↦ absurd h zero_ne_one, fun h ↦ absurd h hle⟩
        · simp only [hi2, ↓reduceDIte, add_zero] at hpi
          have hp_next : p (.path i') = 1 := hih.mpr (by dsimp [i']; omega)
          rw [hpi, hp_next]
          exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
    refine ⟨k, fun v ↦ ?_⟩
    cases v with
    | path i =>
      rw [mem_citbCycleSet_path]
      exact hback (N - 1 - i.1) i (by omega)
    | cycle j =>
      rw [mem_citbCycleSet_cycle]
      constructor
      · intro hj
        by_contra hne
        have h0 := huniq j hne
        linarith
      · rintro rfl
        exact hk
  · rintro ⟨k, hmem⟩
    exact ⟨hcCitb_eq_zero_of_iff_mem_citbCycleSet k hp hmem,
      hrCitb_eq_zero_of_iff_mem_citbCycleSet k hp hmem⟩

/-- When `N < 3`, `Fin (N - 2)` is empty, so `hcCitb p = 1` for every `p`. -/
theorem hcCitb_eq_one_of_lt_three {N : ℕ} (hN : N < 3) (p : CitbVertex N → ℝ) :
    hcCitb p = 1 := by
  have hempty : N - 2 = 0 := by omega
  rw [hcCitb_apply]
  have hsum : ∑ k : Fin (N - 2), p (.cycle k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ absurd k.2 (by omega)
  rw [hsum, sub_zero, one_pow]

/-- Explicit `N = 7` binary vector witness where flipping `p (.path 5)` from `1` to `0` increases
`hrCitb` by `4` (from `3` to `7`). -/
theorem exists_hrCitb_flip_diff_eq_four :
    ∃ p : CitbVertex 7 → ℝ,
      UnitCommitment.IsBinaryVec p ∧
      p (.path ⟨5, by omega⟩) = 1 ∧
      hrCitb p = 3 ∧
      hrCitb (Function.update p (.path ⟨5, by omega⟩) 0) = 7 := by
  let p : CitbVertex 7 → ℝ := fun v ↦ match v with
    | .path i => if 4 ≤ i.1 then 1 else 0
    | .cycle k => if k.1 = 3 then 1 else 0
  refine ⟨p, ?_, by simp [p], ?_, ?_⟩
  · rw [UnitCommitment.isBinaryVec_iff]
    intro v
    cases v <;> dsimp [p] <;> split_ifs <;> simp
  · rw [hrCitb_apply]
    simp only [hrOutSum_eq, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      Nat.reduceLeDiff, p]
    norm_num
  · rw [hrCitb_apply]
    simp only [hrOutSum_eq, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      Nat.reduceLeDiff, Function.update_apply, p]
    norm_num

/-- Explicit `N = 7` valid-cycle indicator (`k = 1`, `{1, 2, 3, 4, (1, 4)}`) where flipping
`p (.path 3)` from `1` to `0` increases `hrCitb` from `0` to `2`. -/
theorem exists_hrCitb_flip_valid_cycle_diff_eq_two :
    ∃ p : CitbVertex 7 → ℝ,
      UnitCommitment.IsBinaryVec p ∧
      (∀ v, p v = 1 ↔ v ∈ citbCycleSet (⟨1, by omega⟩ : Fin (7 - 2))) ∧
      hcCitb p = 0 ∧
      hrCitb p = 0 ∧
      p (.path ⟨3, by omega⟩) = 1 ∧
      hrCitb (Function.update p (.path ⟨3, by omega⟩) 0) = 2 := by
  let k₀ : Fin (7 - 2) := ⟨1, by omega⟩
  let p : CitbVertex 7 → ℝ := fun v ↦ if v ∈ citbCycleSet k₀ then 1 else 0
  have hp : UnitCommitment.IsBinaryVec p := by
    rw [UnitCommitment.isBinaryVec_iff]
    intro v
    dsimp [p]
    split_ifs <;> simp
  have hmem : ∀ v, p v = 1 ↔ v ∈ citbCycleSet k₀ := fun v ↦ by
    dsimp [p]
    split_ifs with hv <;> simp [hv]
  refine ⟨p, hp, hmem, hcCitb_eq_zero_of_iff_mem_citbCycleSet k₀ hp hmem,
    hrCitb_eq_zero_of_iff_mem_citbCycleSet k₀ hp hmem, ?_, ?_⟩
  · simp [p, k₀]
  · rw [hrCitb_apply]
    simp only [hrOutSum_eq, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      Nat.reduceLeDiff, Function.update_apply, p, k₀, mem_citbCycleSet_path,
      mem_citbCycleSet_cycle]
    norm_num

end Penalties

end Papers.arxiv_2409_04476
