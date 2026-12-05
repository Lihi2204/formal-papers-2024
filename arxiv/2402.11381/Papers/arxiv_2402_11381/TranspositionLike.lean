/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Coleman, Gabrielle Fischberg, Charles
   Gong, Joshua Harrington, Tony W. H. Wong, "Paired $(n-1)$-to-$(n-1)$ disjoint path covers in
   bipartite transposition-like graphs", arXiv:2402.11381, https://arxiv.org/abs/2402.11381,
   DOI: https://doi.org/10.1016/j.dam.2025.07.038. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PairedPathCover.Defs
public import PaperLib.Combinatorics.SimpleGraph.PairedPathCover.Basic
public import Papers.arxiv_2402_11381.Weld

/-!
# Transposition-Like Graphs

This module formalizes transposition-like graphs of rank $n$ (`IsTranspositionLike`),
their refined rank-$1$ variant requiring every base graph to be a singleton or even-order
(`IsEvenOrUnitTranspositionLike`), the equitable-bipartition theorem for bipartite
transposition-like graphs of rank $n \ge 2$, and the inductive transposition-like structure of
Cayley transposition graphs `transpositionGraph`.

## Main declarations

* `IsTranspositionLike`, `isTranspositionLike_zero`,
  `isTranspositionLike_one`, `isTranspositionLike_succ_succ`: inductive
  definition of rank-$n$ transposition-like graphs via Hamiltonian-connectedness or
  Hamiltonian-laceability at rank $1$ and $\ge n$-layer welds at rank $n \ge 2$.
* `IsTranspositionLike.one_le_rank`, `IsTranspositionLike.finite`,
  `IsTranspositionLike.preconnected`,
  `IsTranspositionLike.isHamiltonianLaceable_of_bipartite_one`,
  `IsTranspositionLike.factorial_le_natCard`,
  `IsTranspositionLike.iso_transport`, `iso_isTranspositionLike_iff`:
  rank positivity, vertex finiteness, preconnectedness, rank-$1$ bipartite laceability,
  factorial vertex-count lower bound $n! \le |V|$, and isomorphism invariance.
* `IsTranspositionLike.isEquitableBipartition`,
  `IsTranspositionLike.exists_isEquitableBipartition`: every bipartite
  transposition-like graph of rank $n \ge 2$ is equitable.
* `IsEvenOrUnitTranspositionLike`, `isEvenOrUnitTranspositionLike_zero`,
  `isEvenOrUnitTranspositionLike_one`,
  `isEvenOrUnitTranspositionLike_succ_succ`,
  `IsEvenOrUnitTranspositionLike.isTranspositionLike`,
  `IsEvenOrUnitTranspositionLike.finite`,
  `IsEvenOrUnitTranspositionLike.preconnected`,
  `IsEvenOrUnitTranspositionLike.iso_transport`,
  `iso_isEvenOrUnitTranspositionLike_iff`,
  `IsEvenOrUnitTranspositionLike.even_natCard_of_bipartite`: transposition-like graphs
  whose rank-$1$ base layers have order $1$ or even order, together with finiteness,
  preconnectedness, isomorphism invariance, and even vertex count when bipartite of rank $n \ge 2$.
* `isEvenOrUnitTranspositionLike_transpositionGraph`,
  `isTranspositionLike_transpositionGraph`,
  `isTranspositionLike_transpositionGraph_one`,
  `isTranspositionLike_transpositionGraph_two`,
  `isTranspositionLike_transpositionGraph_three`,
  `isEquitableBipartition_transpositionGraph_four`,
  `isTranspositionLike_transpositionGraph_four`: rank-$n$ transposition-like structure
  of `transpositionGraph n` for $n \ge 1$ and concrete witnesses at ranks $1$–$4$.

## Source correspondence

* `main.tex`:
  * `\label{def:transpositionlike}`: `IsTranspositionLike` and its recursive characterization
    (`isTranspositionLike_zero`, `isTranspositionLike_one`, `isTranspositionLike_succ_succ`).
  * `\label{lem:bipartiteequitable}`: `IsTranspositionLike.isEquitableBipartition`,
    `IsTranspositionLike.exists_isEquitableBipartition`.
  * `\label{sec:intro}`: `IsEvenOrUnitTranspositionLike` (rank-$1$ singleton-or-even condition),
    factorial lower bound (`IsTranspositionLike.factorial_le_natCard`), and Cayley transposition
    graphs $\Gamma(S_n, \mathcal{T}_n)$ (`isEvenOrUnitTranspositionLike_transpositionGraph`,
    `isTranspositionLike_transpositionGraph`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_11381

open SimpleGraph

universe u v

private def induceImageIso {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) : G.induce S ≃g H.induce (e '' S) where
  toFun x := ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨e.symm y.1, by
    obtain ⟨x, hx, hxy⟩ := y.2
    rwa [e.symm_apply_eq.mpr hxy.symm]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := e.map_rel_iff

section TranspositionLike

/-- A graph `G` is transposition-like of rank `n` (`n ≥ 1`) if at rank `1` it is
Hamiltonian-connected or Hamiltonian-laceable, and at rank `n + 2` it is a weld of `ℓ ≥ n + 2`
induced layers each of which is transposition-like of rank `n + 1`. -/
def IsTranspositionLike : ∀ {V : Type u}, SimpleGraph V → ℕ → Prop
  | _, _, 0 => False
  | _, G, 1 => G.IsHamiltonianConnected ∨ G.IsHamiltonianLaceable
  | _, G, n + 2 =>
    ∃ (ℓ : ℕ) (L : Fin ℓ → Set _), n + 2 ≤ ℓ ∧ IsWeld G L ∧
      ∀ i : Fin ℓ, IsTranspositionLike (G.induce (L i)) (n + 1)

variable {V : Type*} {G : SimpleGraph V}

/-- Rank-`0` characterization of `IsTranspositionLike`. -/
@[simp]
theorem isTranspositionLike_zero : IsTranspositionLike G 0 ↔ False :=
  Iff.rfl

/-- Definitional characterization of `IsTranspositionLike` at rank `1`. -/
theorem isTranspositionLike_one :
    IsTranspositionLike G 1 ↔ G.IsHamiltonianConnected ∨ G.IsHamiltonianLaceable :=
  Iff.rfl

/-- Definitional characterization of `IsTranspositionLike` at rank `n + 2`. -/
theorem isTranspositionLike_succ_succ {n : ℕ} :
    IsTranspositionLike G (n + 2) ↔
      ∃ (ℓ : ℕ) (L : Fin ℓ → Set V), n + 2 ≤ ℓ ∧ IsWeld G L ∧
        ∀ i : Fin ℓ, IsTranspositionLike (G.induce (L i)) (n + 1) :=
  Iff.rfl

/-- Any transposition-like graph has rank at least `1`. -/
theorem IsTranspositionLike.one_le_rank {n : ℕ} (h : IsTranspositionLike G n) : 1 ≤ n := by
  cases n with
  | zero => exact False.elim (isTranspositionLike_zero.mp h)
  | succ k => exact Nat.succ_le_succ (Nat.zero_le k)

/-- Every transposition-like graph has finitely many vertices. -/
theorem IsTranspositionLike.finite {n : ℕ} (h : IsTranspositionLike G n) : Finite V := by
  induction n generalizing V G with
  | zero => exact False.elim (isTranspositionLike_zero.mp h)
  | succ m ih =>
    cases m with
    | zero =>
      rcases isTranspositionLike_one.mp h with hHC | hHL
      · by_contra hinf
        have : Infinite V := not_finite_iff_infinite.mp hinf
        obtain ⟨u, v, huv⟩ := exists_pair_ne V
        rw [isHamiltonianConnected_def, isPairedPathCoverable_def] at hHC
        have hcov := hHC (fun _ ↦ u) (fun _ ↦ v) (Function.injective_of_subsingleton _)
          (Function.injective_of_subsingleton _) (fun _ _ ↦ huv)
        exact absurd hcov.finite hinf
      · exact hHL.finite
    | succ k =>
      obtain ⟨ℓ, L, _, hweld, hlayers⟩ := isTranspositionLike_succ_succ.mp h
      exact hweld.finite_of_layers fun i ↦ ih (hlayers i)

/-- Every transposition-like graph is preconnected. -/
theorem IsTranspositionLike.preconnected {n : ℕ} (h : IsTranspositionLike G n) :
    G.Preconnected := by
  induction n generalizing V G with
  | zero => exact False.elim (isTranspositionLike_zero.mp h)
  | succ m ih =>
    cases m with
    | zero =>
      rcases isTranspositionLike_one.mp h with hHC | hHL
      · exact hHC.preconnected
      · exact hHL.preconnected
    | succ k =>
      obtain ⟨ℓ, L, hℓ, hweld, hlayers⟩ := isTranspositionLike_succ_succ.mp h
      let i₀ : Fin ℓ := ⟨0, by omega⟩
      exact hweld.preconnected_of_layer (i₀ := i₀) (ih (hlayers i₀))

/-- A bipartite transposition-like graph of rank `1` is Hamiltonian-laceable. -/
theorem IsTranspositionLike.isHamiltonianLaceable_of_bipartite_one
    (h : IsTranspositionLike G 1) (hb : G.IsBipartite) : G.IsHamiltonianLaceable := by
  rcases isTranspositionLike_one.mp h with hHC | hHL
  · exact hHC.isHamiltonianLaceable hb
  · exact hHL

/-- A nonempty transposition-like graph of rank `n` has at least `n!` vertices. -/
theorem IsTranspositionLike.factorial_le_natCard {n : ℕ} [Nonempty V]
    (h : IsTranspositionLike G n) : Nat.factorial n ≤ Nat.card V := by
  induction n generalizing V G with
  | zero => exact False.elim (isTranspositionLike_zero.mp h)
  | succ m ih =>
    cases m with
    | zero =>
      have : Finite V := h.finite
      rw [Nat.factorial_one]
      exact Nat.card_pos
    | succ k =>
      obtain ⟨ℓ, L, hℓ, hweld, hlayers⟩ := isTranspositionLike_succ_succ.mp h
      let i₀ : Fin ℓ := ⟨0, by omega⟩
      let v₀ : V := Classical.arbitrary V
      have hne : Nonempty (L i₀) := ⟨⟨hweld.layerNeighbor v₀ i₀, hweld.layerNeighbor_mem v₀ i₀⟩⟩
      have hsub : Nat.factorial (k + 1) ≤ (L i₀).ncard := by
        rw [← Nat.card_coe_set_eq]
        exact @ih _ (G.induce (L i₀)) hne (hlayers i₀)
      rw [hweld.natCard_eq i₀, Fintype.card_fin, Nat.factorial_succ]
      exact Nat.mul_le_mul hℓ hsub

/-- Graph isomorphisms transport `IsTranspositionLike` forward. -/
theorem IsTranspositionLike.iso_transport {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} {n : ℕ} (h : IsTranspositionLike G n) (e : G ≃g H) :
    IsTranspositionLike H n := by
  induction n generalizing V W G H with
  | zero => exact False.elim (isTranspositionLike_zero.mp h)
  | succ m ih =>
    cases m with
    | zero =>
      rw [isTranspositionLike_one] at h ⊢
      exact h.elim (fun hHC ↦ Or.inl (e.isHamiltonianConnected_iff.mp hHC))
        (fun hHL ↦ Or.inr (e.isHamiltonianLaceable_iff.mp hHL))
    | succ k =>
      obtain ⟨ℓ, L, hℓ, hweld, hlayers⟩ := isTranspositionLike_succ_succ.mp h
      refine isTranspositionLike_succ_succ.mpr ⟨ℓ, fun i ↦ e '' L i, hℓ, hweld.iso_transport e,
        fun i ↦ ih (hlayers i) (induceImageIso e (L i))⟩

/-- Graph isomorphisms preserve `IsTranspositionLike`. -/
theorem iso_isTranspositionLike_iff {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (n : ℕ) :
    IsTranspositionLike G n ↔ IsTranspositionLike H n :=
  ⟨fun h ↦ h.iso_transport e, fun h ↦ h.iso_transport e.symm⟩

end TranspositionLike

section EquitableBipartition

variable {V : Type*} {G : SimpleGraph V}

/-- Any bipartition `(V₁, V₂)` of a transposition-like graph of rank `n ≥ 2` is equitable. -/
theorem IsTranspositionLike.isEquitableBipartition {n : ℕ} {V₁ V₂ : Set V}
    (hn : 2 ≤ n) (h : IsTranspositionLike G n) (hbip : G.IsFullBipartition V₁ V₂) :
    G.IsEquitableBipartition V₁ V₂ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨ℓ, L, hℓ, hweld, _⟩ := isTranspositionLike_succ_succ.mp h
  have : Finite V := h.finite
  refine hweld.isEquitableBipartition_of_two_le_natCard hbip ?_
  rw [Nat.card_fin]
  omega

/-- Every bipartite transposition-like graph of rank `n ≥ 2` admits an equitable bipartition. -/
theorem IsTranspositionLike.exists_isEquitableBipartition {n : ℕ}
    (hn : 2 ≤ n) (h : IsTranspositionLike G n) (hb : G.IsBipartite) :
    ∃ V₁ V₂ : Set V, G.IsEquitableBipartition V₁ V₂ := by
  obtain ⟨V₁, V₂, hbip⟩ := hb.exists_isFullBipartition
  exact ⟨V₁, V₂, h.isEquitableBipartition hn hbip⟩

end EquitableBipartition

section EvenOrUnitTranspositionLike

/-- A graph `G` is even-or-unit transposition-like of rank `n` (`n ≥ 1`) if it is
transposition-like of rank `n` and every rank-`1` base graph in its weld decomposition has either
`1` vertex or an even number of vertices. -/
def IsEvenOrUnitTranspositionLike : ∀ {V : Type u}, SimpleGraph V → ℕ → Prop
  | _, _, 0 => False
  | V, G, 1 =>
    (G.IsHamiltonianConnected ∨ G.IsHamiltonianLaceable) ∧
      (Nat.card V = 1 ∨ Even (Nat.card V))
  | _, G, n + 2 =>
    ∃ (ℓ : ℕ) (L : Fin ℓ → Set _), n + 2 ≤ ℓ ∧ IsWeld G L ∧
      ∀ i : Fin ℓ, IsEvenOrUnitTranspositionLike (G.induce (L i)) (n + 1)

variable {V : Type*} {G : SimpleGraph V}

/-- Rank-`0` characterization of `IsEvenOrUnitTranspositionLike`. -/
@[simp]
theorem isEvenOrUnitTranspositionLike_zero : IsEvenOrUnitTranspositionLike G 0 ↔ False :=
  Iff.rfl

/-- Definitional characterization of `IsEvenOrUnitTranspositionLike` at rank `1`. -/
theorem isEvenOrUnitTranspositionLike_one :
    IsEvenOrUnitTranspositionLike G 1 ↔
      (G.IsHamiltonianConnected ∨ G.IsHamiltonianLaceable) ∧
        (Nat.card V = 1 ∨ Even (Nat.card V)) :=
  Iff.rfl

/-- Definitional characterization of `IsEvenOrUnitTranspositionLike` at rank
`n + 2`. -/
theorem isEvenOrUnitTranspositionLike_succ_succ {n : ℕ} :
    IsEvenOrUnitTranspositionLike G (n + 2) ↔
      ∃ (ℓ : ℕ) (L : Fin ℓ → Set V), n + 2 ≤ ℓ ∧ IsWeld G L ∧
        ∀ i : Fin ℓ, IsEvenOrUnitTranspositionLike (G.induce (L i)) (n + 1) :=
  Iff.rfl

/-- Forgetting the rank-`1` cardinality condition sends `IsEvenOrUnitTranspositionLike` to
`IsTranspositionLike`. -/
theorem IsEvenOrUnitTranspositionLike.isTranspositionLike {n : ℕ}
    (h : IsEvenOrUnitTranspositionLike G n) : IsTranspositionLike G n := by
  induction n generalizing V G with
  | zero => exact False.elim (isEvenOrUnitTranspositionLike_zero.mp h)
  | succ m ih =>
    cases m with
    | zero => exact isTranspositionLike_one.mpr (isEvenOrUnitTranspositionLike_one.mp h).1
    | succ k =>
      obtain ⟨ℓ, L, hℓ, hweld, hlayers⟩ := isEvenOrUnitTranspositionLike_succ_succ.mp h
      exact isTranspositionLike_succ_succ.mpr ⟨ℓ, L, hℓ, hweld, fun i ↦ ih (hlayers i)⟩

/-- Every even-or-unit transposition-like graph has finitely many vertices. -/
theorem IsEvenOrUnitTranspositionLike.finite {n : ℕ}
    (h : IsEvenOrUnitTranspositionLike G n) : Finite V :=
  h.isTranspositionLike.finite

/-- Every even-or-unit transposition-like graph is preconnected. -/
theorem IsEvenOrUnitTranspositionLike.preconnected {n : ℕ}
    (h : IsEvenOrUnitTranspositionLike G n) : G.Preconnected :=
  h.isTranspositionLike.preconnected

/-- Graph isomorphisms transport `IsEvenOrUnitTranspositionLike` forward. -/
theorem IsEvenOrUnitTranspositionLike.iso_transport {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}
    (h : IsEvenOrUnitTranspositionLike G n) (e : G ≃g H) :
    IsEvenOrUnitTranspositionLike H n := by
  induction n generalizing V W G H with
  | zero => exact False.elim (isEvenOrUnitTranspositionLike_zero.mp h)
  | succ m ih =>
    cases m with
    | zero =>
      rw [isEvenOrUnitTranspositionLike_one] at h ⊢
      have hcard : Nat.card V = Nat.card W := Nat.card_congr e.toEquiv
      refine ⟨h.1.elim (fun hHC ↦ Or.inl (e.isHamiltonianConnected_iff.mp hHC))
        (fun hHL ↦ Or.inr (e.isHamiltonianLaceable_iff.mp hHL)), ?_⟩
      rw [← hcard]
      exact h.2
    | succ k =>
      obtain ⟨ℓ, L, hℓ, hweld, hlayers⟩ := isEvenOrUnitTranspositionLike_succ_succ.mp h
      refine isEvenOrUnitTranspositionLike_succ_succ.mpr
        ⟨ℓ, fun i ↦ e '' L i, hℓ, hweld.iso_transport e,
          fun i ↦ ih (hlayers i) (induceImageIso e (L i))⟩

/-- Graph isomorphisms preserve `IsEvenOrUnitTranspositionLike`. -/
theorem iso_isEvenOrUnitTranspositionLike_iff {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (n : ℕ) :
    IsEvenOrUnitTranspositionLike G n ↔ IsEvenOrUnitTranspositionLike H n :=
  ⟨fun h ↦ h.iso_transport e, fun h ↦ h.iso_transport e.symm⟩

/-- Every bipartite even-or-unit transposition-like graph of rank `n ≥ 2` has an even number of
vertices. -/
theorem IsEvenOrUnitTranspositionLike.even_natCard_of_bipartite {n : ℕ}
    (h : IsEvenOrUnitTranspositionLike G n) (hn : 2 ≤ n) (hb : G.IsBipartite) :
    Even (Nat.card V) := by
  obtain ⟨V₁, V₂, hEq⟩ := h.isTranspositionLike.exists_isEquitableBipartition hn hb
  exact hEq.even_natCard

end EvenOrUnitTranspositionLike

section CayleyConnection

private lemma isFullBipartition_sign_transpositionGraph (n : ℕ) :
    (transpositionGraph n).IsFullBipartition
      {σ : Equiv.Perm (Fin n) | Equiv.Perm.sign σ = 1}
      {σ : Equiv.Perm (Fin n) | Equiv.Perm.sign σ = -1} :=
  isFullBipartition_def.mpr
    ⟨isBipartiteWith_transpositionGraph n, union_sign_transpositionGraph n⟩

/-- For every `n ≥ 1`, the Cayley transposition graph `transpositionGraph n` is even-or-unit
transposition-like of rank `n`. -/
theorem isEvenOrUnitTranspositionLike_transpositionGraph :
    ∀ {n : ℕ}, 1 ≤ n → IsEvenOrUnitTranspositionLike (transpositionGraph n) n
  | 0, hn => absurd hn (by omega)
  | 1, _ => by
    rw [isEvenOrUnitTranspositionLike_one]
    exact ⟨Or.inl (transpositionGraphOneIso.isHamiltonianConnected_iff.mpr
      isHamiltonianConnected_completeGraph_one), Or.inl natCard_perm_fin_one⟩
  | m + 2, _ => by
    rw [isEvenOrUnitTranspositionLike_succ_succ]
    refine ⟨m + 2, transpositionLayer (m + 1), le_rfl, isWeld_transpositionGraph (m + 1),
      fun k ↦ ?_⟩
    exact iso_isEvenOrUnitTranspositionLike_iff (transpositionLayerIso (m + 1) k) (m + 1) |>.mpr
      (isEvenOrUnitTranspositionLike_transpositionGraph (n := m + 1) (by omega))

/-- For every `n ≥ 1`, the Cayley transposition graph `transpositionGraph n` is
transposition-like of rank `n`. -/
theorem isTranspositionLike_transpositionGraph {n : ℕ} (hn : 1 ≤ n) :
    IsTranspositionLike (transpositionGraph n) n :=
  (isEvenOrUnitTranspositionLike_transpositionGraph hn).isTranspositionLike

/-- Concrete rank-`1` witness for `transpositionGraph 1`: it is even-or-unit
transposition-like of rank `1`, Hamiltonian-connected, Hamiltonian-laceable, and has `1` vertex. -/
theorem isTranspositionLike_transpositionGraph_one :
    IsEvenOrUnitTranspositionLike (transpositionGraph 1) 1 ∧
      IsTranspositionLike (transpositionGraph 1) 1 ∧
      (transpositionGraph 1).IsHamiltonianConnected ∧
      (transpositionGraph 1).IsHamiltonianLaceable ∧
      Nat.card (Equiv.Perm (Fin 1)) = 1 :=
  ⟨isEvenOrUnitTranspositionLike_transpositionGraph (n := 1) (by decide),
    isTranspositionLike_transpositionGraph (n := 1) (by decide),
    transpositionGraphOneIso.isHamiltonianConnected_iff.mpr
      isHamiltonianConnected_completeGraph_one,
    transpositionGraphOneIso.isHamiltonianLaceable_iff.mpr
      isHamiltonianLaceable_completeGraph_one,
    natCard_perm_fin_one⟩

/-- Concrete rank-`2` witness for `transpositionGraph 2`: it is even-or-unit
transposition-like of rank `2`, equitably bipartite with `2` vertices. -/
theorem isTranspositionLike_transpositionGraph_two :
    IsEvenOrUnitTranspositionLike (transpositionGraph 2) 2 ∧
      IsTranspositionLike (transpositionGraph 2) 2 ∧
      (transpositionGraph 2).IsEquitableBipartition
        {σ : Equiv.Perm (Fin 2) | Equiv.Perm.sign σ = 1}
        {σ : Equiv.Perm (Fin 2) | Equiv.Perm.sign σ = -1} ∧
      Nat.card (Equiv.Perm (Fin 2)) = 2 := by
  have ht : IsTranspositionLike (transpositionGraph 2) 2 :=
    isTranspositionLike_transpositionGraph (n := 2) (by decide)
  exact ⟨isEvenOrUnitTranspositionLike_transpositionGraph (n := 2) (by decide), ht,
    ht.isEquitableBipartition (by decide) (isFullBipartition_sign_transpositionGraph 2),
    by rw [natCard_perm_fin]; decide⟩

/-- Concrete rank-`3` witness for `transpositionGraph 3`: it is even-or-unit
transposition-like of rank `3`, equitably bipartite with `6` vertices. -/
theorem isTranspositionLike_transpositionGraph_three :
    IsEvenOrUnitTranspositionLike (transpositionGraph 3) 3 ∧
      IsTranspositionLike (transpositionGraph 3) 3 ∧
      (transpositionGraph 3).IsEquitableBipartition
        {σ : Equiv.Perm (Fin 3) | Equiv.Perm.sign σ = 1}
        {σ : Equiv.Perm (Fin 3) | Equiv.Perm.sign σ = -1} ∧
      Nat.card (Equiv.Perm (Fin 3)) = 6 := by
  have ht : IsTranspositionLike (transpositionGraph 3) 3 :=
    isTranspositionLike_transpositionGraph (n := 3) (by decide)
  exact ⟨isEvenOrUnitTranspositionLike_transpositionGraph (n := 3) (by decide), ht,
    ht.isEquitableBipartition (by decide) (isFullBipartition_sign_transpositionGraph 3),
    by rw [natCard_perm_fin]; decide⟩

/-- Rank-`4` equitable sign bipartition of `transpositionGraph 4`, deduced directly via
`IsTranspositionLike.isEquitableBipartition`. -/
theorem isEquitableBipartition_transpositionGraph_four :
    (transpositionGraph 4).IsEquitableBipartition
      {σ : Equiv.Perm (Fin 4) | Equiv.Perm.sign σ = 1}
      {σ : Equiv.Perm (Fin 4) | Equiv.Perm.sign σ = -1} :=
  (isTranspositionLike_transpositionGraph (n := 4) (by decide)).isEquitableBipartition
    (by decide) (isFullBipartition_sign_transpositionGraph 4)

/-- Concrete rank-`4` witness for `transpositionGraph 4`: it is even-or-unit
transposition-like of rank `4`, equitably bipartite with `24` vertices, and each of its `4`
layers induces a rank-`3` transposition-like subgraph. -/
theorem isTranspositionLike_transpositionGraph_four :
    IsEvenOrUnitTranspositionLike (transpositionGraph 4) 4 ∧
      IsTranspositionLike (transpositionGraph 4) 4 ∧
      (transpositionGraph 4).IsEquitableBipartition
        {σ : Equiv.Perm (Fin 4) | Equiv.Perm.sign σ = 1}
        {σ : Equiv.Perm (Fin 4) | Equiv.Perm.sign σ = -1} ∧
      Nat.card (Equiv.Perm (Fin 4)) = 24 ∧
      ∀ k : Fin 4,
        IsTranspositionLike ((transpositionGraph 4).induce (transpositionLayer 3 k)) 3 :=
  ⟨isEvenOrUnitTranspositionLike_transpositionGraph (n := 4) (by decide),
    isTranspositionLike_transpositionGraph (n := 4) (by decide),
    isEquitableBipartition_transpositionGraph_four,
    by rw [natCard_perm_fin]; decide,
    fun k ↦ iso_isTranspositionLike_iff (transpositionLayerIso 3 k) 3 |>.mpr
      (isTranspositionLike_transpositionGraph (n := 3) (by decide))⟩

end CayleyConnection

end Papers.arxiv_2402_11381
