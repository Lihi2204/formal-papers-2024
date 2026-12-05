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

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Data.Finite.Perm

/-!
# Cayley Transposition Graphs

This module develops the Cayley transposition graph $\Gamma(S_n, \mathcal{T}_n)$ directly on
Mathlib's `Equiv.Perm (Fin n)` and `SimpleGraph.mulCayley`, establishing its basic API, left
regular action automorphisms, sign bipartition, inductive layer-weld decomposition, and small
rank witnesses.

## Main declarations

* `transpositionSet`, `transpositionSet_def`, `mem_transpositionSet_iff`,
  `mem_transpositionSet_iff_ne`, `swap_mem_transpositionSet`, `inv_mem_transpositionSet`,
  `sign_of_mem_transpositionSet`, `one_notMem_transpositionSet`: the generating set
  $\mathcal{T}_n$ of transpositions in $S_n$.
* `transpositionGraph`, `transpositionGraph_def`,
  `transpositionGraph_adj`, `transpositionGraph_adj_iff_exists_swap`,
  `transpositionGraph_adj_mul_swap`, `leftMulIsoTranspositionGraph`: the
  Cayley transposition graph $\Gamma(S_n, \mathcal{T}_n)$ and left-multiplication automorphisms.
* `isBipartiteWith_transpositionGraph`, `isBipartite_transpositionGraph`,
  `union_sign_transpositionGraph`,
  `ncard_sign_one_eq_neg_one_transpositionGraph`: the equitable sign bipartition of
  $\Gamma(S_n, \mathcal{T}_n)$ for $n \ge 2$.
* `transpositionLayer`, `transpositionLayer_def`,
  `mem_transpositionLayer_iff`, `pairwise_disjoint_transpositionLayer`,
  `iUnion_transpositionLayer`, `existsUnique_adj_transpositionLayer`,
  `transpositionLayerIso`, `ncard_transpositionLayer`: inductive
  layer-weld decomposition of $\Gamma(S_{n+1}, \mathcal{T}_{n+1})$ into $n + 1$ copies of
  $\Gamma(S_n, \mathcal{T}_n)$ joined by perfect matchings.
* `natCard_perm_fin`, `natCard_perm_fin_one`,
  `transpositionGraph_one_eq_bot`, `transpositionGraphOneIso`,
  `transpositionGraphTwoIso`: cardinality $|S_n| = n!$ and concrete characterizations
  at ranks $1$ and $2$.

## Source correspondence

* `main.tex`:
  * Cayley graph $\Gamma(S_n, \mathcal{T}_n)$ definition (`transpositionSet`,
    `transpositionGraph`, `transpositionGraph_adj`).
  * Layer-weld decomposition of $\Gamma(S_n, \mathcal{T}_n)$ into $n$ copies of
    $\Gamma(S_{n-1}, \mathcal{T}_{n-1})$ joined by perfect matchings (`transpositionLayer`,
    `existsUnique_adj_transpositionLayer`, `transpositionLayerIso`).
  * Bipartition and equitability of $\Gamma(S_n, \mathcal{T}_n)$
    (`isBipartiteWith_transpositionGraph`, `ncard_sign_one_eq_neg_one_transpositionGraph`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_11381

open SimpleGraph

section TranspositionSet

/-- The set of transpositions in `Equiv.Perm (Fin n)`, consisting of swaps `Equiv.swap i j` with
`i < j`. -/
def transpositionSet (n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  {τ | ∃ i j : Fin n, i < j ∧ τ = Equiv.swap i j}

/-- Definitional expansion of `transpositionSet`. -/
lemma transpositionSet_def (n : ℕ) :
    transpositionSet n = {τ : Equiv.Perm (Fin n) | ∃ i j : Fin n, i < j ∧ τ = Equiv.swap i j} :=
  rfl

@[simp, grind =]
theorem mem_transpositionSet_iff {n : ℕ} {τ : Equiv.Perm (Fin n)} :
    τ ∈ transpositionSet n ↔ ∃ i j : Fin n, i < j ∧ τ = Equiv.swap i j :=
  Iff.rfl

/-- A permutation lies in `transpositionSet n` if and only if it is a swap of two distinct
elements. -/
theorem mem_transpositionSet_iff_ne {n : ℕ} {τ : Equiv.Perm (Fin n)} :
    τ ∈ transpositionSet n ↔ ∃ i j : Fin n, i ≠ j ∧ τ = Equiv.swap i j := by
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨i, j, hij.ne, rfl⟩
  · rintro ⟨i, j, hne, rfl⟩
    rcases hne.lt_or_gt with hij | hji
    · exact ⟨i, j, hij, rfl⟩
    · exact ⟨j, i, hji, Equiv.swap_comm i j⟩

/-- Any swap of distinct elements of `Fin n` belongs to `transpositionSet n`. -/
theorem swap_mem_transpositionSet {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Equiv.swap i j ∈ transpositionSet n :=
  mem_transpositionSet_iff_ne.mpr ⟨i, j, hij, rfl⟩

/-- `transpositionSet n` is closed under inversion. -/
theorem inv_mem_transpositionSet {n : ℕ} {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ transpositionSet n) :
    τ⁻¹ ∈ transpositionSet n := by
  obtain ⟨i, j, hij, rfl⟩ := hτ
  simpa using ⟨i, j, hij, rfl⟩

/-- Every element of `transpositionSet n` has permutation sign `-1`. -/
theorem sign_of_mem_transpositionSet {n : ℕ} {τ : Equiv.Perm (Fin n)}
    (hτ : τ ∈ transpositionSet n) :
    Equiv.Perm.sign τ = -1 := by
  obtain ⟨i, j, hij, rfl⟩ := hτ
  exact Equiv.Perm.sign_swap hij.ne

/-- The identity permutation does not belong to `transpositionSet n`. -/
theorem one_notMem_transpositionSet (n : ℕ) : (1 : Equiv.Perm (Fin n)) ∉ transpositionSet n := by
  intro h
  have hs := sign_of_mem_transpositionSet h
  simp at hs

end TranspositionSet

section TranspositionGraph

/-- The Cayley transposition graph $\Gamma(S_n, \mathcal{T}_n)$ on `Equiv.Perm (Fin n)`, where
`σ` and `ρ` are adjacent if and only if `σ⁻¹ * ρ` is a transposition. -/
def transpositionGraph (n : ℕ) : SimpleGraph (Equiv.Perm (Fin n)) :=
  SimpleGraph.mulCayley (transpositionSet n)

/-- Definitional expansion of `transpositionGraph`. -/
lemma transpositionGraph_def (n : ℕ) :
    transpositionGraph n = SimpleGraph.mulCayley (transpositionSet n) :=
  rfl

@[simp, grind =]
theorem transpositionGraph_adj {n : ℕ} {σ ρ : Equiv.Perm (Fin n)} :
    (transpositionGraph n).Adj σ ρ ↔ σ⁻¹ * ρ ∈ transpositionSet n := by
  rw [transpositionGraph_def, mulCayley_adj]
  refine ⟨fun ⟨_, h⟩ ↦ h.elim id fun h' ↦ ?_, fun h ↦ ⟨fun hEq ↦ ?_, Or.inl h⟩⟩
  · simpa using inv_mem_transpositionSet h'
  · subst hEq
    simp only [inv_mul_cancel] at h
    exact one_notMem_transpositionSet n h

/-- Two permutations in `Fin n` are adjacent in `transpositionGraph n` if and only if they differ
on the right by a swap `Equiv.swap i j` with `i < j`. -/
theorem transpositionGraph_adj_iff_exists_swap {n : ℕ} {σ ρ : Equiv.Perm (Fin n)} :
    (transpositionGraph n).Adj σ ρ ↔ ∃ i j : Fin n, i < j ∧ ρ = σ * Equiv.swap i j := by
  rw [transpositionGraph_adj, mem_transpositionSet_iff]
  exact exists₂_congr fun _ _ ↦ and_congr_right fun _ ↦ inv_mul_eq_iff_eq_mul

/-- Right multiplication by `Equiv.swap i j` yields an adjacent vertex in `transpositionGraph n`
if and only if `i ≠ j`. -/
theorem transpositionGraph_adj_mul_swap {n : ℕ} (σ : Equiv.Perm (Fin n)) {i j : Fin n} :
    (transpositionGraph n).Adj σ (σ * Equiv.swap i j) ↔ i ≠ j := by
  rw [transpositionGraph_adj, inv_mul_cancel_left, mem_transpositionSet_iff_ne]
  refine ⟨fun ⟨a, b, hab, hEq⟩ ↦ ?_, fun h ↦ ⟨i, j, h, rfl⟩⟩
  rintro rfl
  have hs := congrArg Equiv.Perm.sign hEq
  rw [Equiv.swap_self, ← Equiv.Perm.one_def, Equiv.Perm.sign_one, Equiv.Perm.sign_swap hab] at hs
  cases hs

/-- Left multiplication by `g : Equiv.Perm (Fin n)` is a graph automorphism of
`transpositionGraph n`. -/
def leftMulIsoTranspositionGraph {n : ℕ} (g : Equiv.Perm (Fin n)) :
    transpositionGraph n ≃g transpositionGraph n where
  toEquiv := Equiv.mulLeft g
  map_rel_iff' := mulCayley_adj_mul_iff_right

@[simp]
lemma leftMulIsoTranspositionGraph_apply {n : ℕ} (g σ : Equiv.Perm (Fin n)) :
    leftMulIsoTranspositionGraph g σ = g * σ :=
  rfl

@[simp]
lemma leftMulIsoTranspositionGraph_symm_apply {n : ℕ} (g σ : Equiv.Perm (Fin n)) :
    (leftMulIsoTranspositionGraph g).symm σ = g⁻¹ * σ :=
  rfl

end TranspositionGraph

section Bipartition

/-- `transpositionGraph n` is bipartite with parts given by even permutations (`sign σ = 1`) and
odd permutations (`sign σ = -1`). -/
theorem isBipartiteWith_transpositionGraph (n : ℕ) :
    (transpositionGraph n).IsBipartiteWith
      {σ : Equiv.Perm (Fin n) | Equiv.Perm.sign σ = 1}
      {σ : Equiv.Perm (Fin n) | Equiv.Perm.sign σ = -1} := by
  refine ⟨Set.disjoint_left.mpr fun σ h1 h2 ↦ ?_, fun σ ρ hadj ↦ ?_⟩
  · have hEq : (1 : ℤˣ) = -1 := h1.symm.trans h2
    cases hEq
  · have hsign : Equiv.Perm.sign (σ⁻¹ * ρ) = -1 :=
      sign_of_mem_transpositionSet (transpositionGraph_adj.mp hadj)
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv] at hsign
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with hρ | hρ <;>
      simp_all

/-- `transpositionGraph n` is bipartite. -/
theorem isBipartite_transpositionGraph (n : ℕ) : (transpositionGraph n).IsBipartite :=
  (isBipartiteWith_transpositionGraph n).isBipartite

/-- The even and odd permutation sets cover all vertices of `transpositionGraph n`. -/
theorem union_sign_transpositionGraph (n : ℕ) :
    {σ : Equiv.Perm (Fin n) | Equiv.Perm.sign σ = 1} ∪
      {σ : Equiv.Perm (Fin n) | Equiv.Perm.sign σ = -1} = Set.univ := by
  ext σ
  simp [Int.units_eq_one_or]

/-- For `n ≥ 2`, the even and odd permutation parts of `transpositionGraph n` have equal
cardinality. -/
theorem ncard_sign_one_eq_neg_one_transpositionGraph {n : ℕ} (hn : 2 ≤ n) :
    ({σ : Equiv.Perm (Fin n) | Equiv.Perm.sign σ = 1}).ncard =
      ({σ : Equiv.Perm (Fin n) | Equiv.Perm.sign σ = -1}).ncard := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let τ : Equiv.Perm (Fin n) := Equiv.swap i0 i1
  have hτ : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hne
  refine Set.BijOn.ncard_eq (f := (τ * ·)) ⟨?_, ?_, ?_⟩
  · intro σ hσ
    change Equiv.Perm.sign σ = 1 at hσ
    change Equiv.Perm.sign (τ * σ) = -1
    rw [Equiv.Perm.sign_mul, hτ, hσ, mul_one]
  · intro σ₁ _ σ₂ _ h
    exact mul_left_cancel h
  · intro ρ hρ
    refine ⟨τ⁻¹ * ρ, ?_, by simp⟩
    change Equiv.Perm.sign ρ = -1 at hρ
    change Equiv.Perm.sign (τ⁻¹ * ρ) = 1
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, hτ, hρ]
    decide

end Bipartition

section LayerDecomposition

/-- The `k`-th layer of `transpositionGraph (n + 1)`, consisting of permutations sending
`Fin.last n` to `k`. -/
def transpositionLayer (n : ℕ) (k : Fin (n + 1)) : Set (Equiv.Perm (Fin (n + 1))) :=
  {σ | σ (Fin.last n) = k}

/-- Definitional expansion of `transpositionLayer`. -/
lemma transpositionLayer_def (n : ℕ) (k : Fin (n + 1)) :
    transpositionLayer n k = {σ : Equiv.Perm (Fin (n + 1)) | σ (Fin.last n) = k} :=
  rfl

@[simp, grind =]
theorem mem_transpositionLayer_iff {n : ℕ} {k : Fin (n + 1)} {σ : Equiv.Perm (Fin (n + 1))} :
    σ ∈ transpositionLayer n k ↔ σ (Fin.last n) = k :=
  Iff.rfl

/-- Distinct layers `transpositionLayer n k` are pairwise disjoint. -/
theorem pairwise_disjoint_transpositionLayer (n : ℕ) :
    Pairwise (Function.onFun Disjoint (transpositionLayer n)) := by
  intro k l hkl
  exact Set.disjoint_left.mpr fun σ hk hl ↦ hkl (hk.symm.trans hl)

/-- The layers `transpositionLayer n k` partition all permutations of `Fin (n + 1)`. -/
theorem iUnion_transpositionLayer (n : ℕ) :
    (⋃ k : Fin (n + 1), transpositionLayer n k) = Set.univ := by
  ext σ
  simp

/-- Between any two distinct layers `k ≠ l`, every vertex `σ` in layer `k` has a unique neighbor
in layer `l`. -/
theorem existsUnique_adj_transpositionLayer (n : ℕ) {k l : Fin (n + 1)} (hkl : k ≠ l)
    {σ : Equiv.Perm (Fin (n + 1))} (hσ : σ ∈ transpositionLayer n k) :
    ∃! ρ ∈ transpositionLayer n l, (transpositionGraph (n + 1)).Adj σ ρ := by
  refine ⟨σ * Equiv.swap (σ.symm l) (Fin.last n), ⟨?_, ?_⟩, ?_⟩
  · rw [mem_transpositionLayer_iff, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
      Equiv.apply_symm_apply]
  · rw [transpositionGraph_adj, inv_mul_cancel_left]
    have hne : σ.symm l ≠ Fin.last n := by
      intro h
      apply hkl
      rw [← hσ, ← h, Equiv.apply_symm_apply]
    exact mem_transpositionSet_iff.mpr
      ⟨σ.symm l, Fin.last n, (Fin.le_last _).lt_of_ne hne, rfl⟩
  · rintro ρ ⟨hρl, hadj⟩
    obtain ⟨i, j, hij, hEq⟩ := mem_transpositionSet_iff.mp (transpositionGraph_adj.mp hadj)
    have hρ_eq : ρ = σ * Equiv.swap i j := inv_mul_eq_iff_eq_mul.mp hEq
    have hi_ne : i ≠ Fin.last n := (hij.trans_le (Fin.le_last j)).ne
    have hj_eq : j = Fin.last n := by
      by_contra hj_ne
      have hfix : Equiv.swap i j (Fin.last n) = Fin.last n :=
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hi_ne) (Ne.symm hj_ne)
      have hkl' : k = l := by
        calc
          k = σ (Fin.last n) := hσ.symm
          _ = σ (Equiv.swap i j (Fin.last n)) := by rw [hfix]
          _ = ρ (Fin.last n) := by rw [hρ_eq, Equiv.Perm.mul_apply]
          _ = l := hρl
      exact hkl hkl'
    subst hj_eq
    have hi_eq : i = σ.symm l := by
      apply σ.injective
      calc
        σ i = σ (Equiv.swap i (Fin.last n) (Fin.last n)) := by rw [Equiv.swap_apply_right]
        _ = ρ (Fin.last n) := by rw [hρ_eq, Equiv.Perm.mul_apply]
        _ = l := hρl
        _ = σ (σ.symm l) := (Equiv.apply_symm_apply σ l).symm
    rw [hρ_eq, hi_eq]

/-- Each layer `transpositionLayer n k` of `transpositionGraph (n + 1)` induces a subgraph
isomorphic to `transpositionGraph n`. -/
def transpositionLayerIso (n : ℕ) (k : Fin (n + 1)) :
    (transpositionGraph (n + 1)).induce (transpositionLayer n k) ≃g transpositionGraph n :=
  RelIso.symm
    { toEquiv :=
        { toFun := fun τ ↦
            ⟨(finSuccEquivLast.trans τ.optionCongr).trans (finSuccEquiv' k).symm, by simp⟩
          invFun := fun σ ↦
            let f : Equiv.Perm (Fin (n + 1)) := σ.1
            have hf : f (Fin.last n) = k := σ.2
            ((finSuccAboveEquiv (Fin.last n)).trans
              (f.subtypeEquiv fun x ↦ not_congr (by rw [← hf, f.injective.eq_iff]))).trans
              (finSuccAboveEquiv k).symm
          left_inv := fun τ ↦ by
            refine Equiv.ext fun i ↦ ?_
            simp only [Equiv.trans_apply]
            apply (finSuccAboveEquiv k).injective
            rw [Equiv.apply_symm_apply]
            ext
            simp [finSuccAboveEquiv_apply]
          right_inv := fun σ ↦ by
            apply Subtype.ext
            refine Equiv.ext fun x ↦ Fin.lastCases ?_ (fun i ↦ ?_) x
            · simp only [Equiv.trans_apply, finSuccEquivLast_last, Equiv.optionCongr_apply,
                Option.map_none, finSuccEquiv'_symm_none]
              exact σ.2.symm
            · simp only [Equiv.trans_apply, finSuccEquivLast_castSucc, Equiv.optionCongr_apply,
                Option.map_some, finSuccEquiv'_symm_some]
              have hsucc : ∀ y : { y : Fin (n + 1) // y ≠ k },
                  k.succAbove ((finSuccAboveEquiv k).symm y) = y.1 := fun y ↦ by
                have hy := congrArg Subtype.val ((finSuccAboveEquiv k).apply_symm_apply y)
                rwa [finSuccAboveEquiv_apply] at hy
              rw [hsucc]
              simp [finSuccAboveEquiv_apply] }
      map_rel_iff' := fun {τ₁ τ₂} ↦ by
        dsimp [induce]
        let σ₁ : Equiv.Perm (Fin (n + 1)) :=
          (finSuccEquivLast.trans τ₁.optionCongr).trans (finSuccEquiv' k).symm
        let σ₂ : Equiv.Perm (Fin (n + 1)) :=
          (finSuccEquivLast.trans τ₂.optionCongr).trans (finSuccEquiv' k).symm
        have hmul : σ₁⁻¹ * σ₂ =
            (finSuccEquivLast.trans (τ₁⁻¹ * τ₂).optionCongr).trans finSuccEquivLast.symm := by
          refine Equiv.ext fun x ↦ ?_
          simp only [σ₁, σ₂, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.trans_apply,
            Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
          rw [← Equiv.optionCongr_symm]
          cases finSuccEquivLast x <;>
            simp only [Equiv.optionCongr_apply, Option.map_none, Option.map_some,
              finSuccEquivLast_symm_none, finSuccEquivLast_symm_some, Equiv.Perm.mul_apply]
        change (transpositionGraph (n + 1)).Adj σ₁ σ₂ ↔ (transpositionGraph n).Adj τ₁ τ₂
        rw [transpositionGraph_adj, hmul, transpositionGraph_adj, mem_transpositionSet_iff,
          mem_transpositionSet_iff]
        constructor
        · rintro ⟨a, b, hab, hEq⟩
          have hfix : Equiv.swap a b (Fin.last n) = Fin.last n := by
            have := congrArg (fun f : Equiv.Perm (Fin (n + 1)) ↦ f (Fin.last n)) hEq
            simpa using this.symm
          have ha_lt : a < Fin.last n := hab.trans_le (Fin.le_last b)
          have hb_ne : b ≠ Fin.last n := by
            rintro rfl
            rw [Equiv.swap_apply_right] at hfix
            exact ha_lt.ne hfix
          have hb_lt : b < Fin.last n := (Fin.le_last b).lt_of_ne hb_ne
          obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr ha_lt.ne
          obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hb_lt.ne
          refine ⟨i, j, Fin.castSucc_lt_castSucc_iff.mp hab, ?_⟩
          refine Equiv.ext fun m ↦ Fin.castSucc_injective n ?_
          have hm := congrArg (fun f : Equiv.Perm (Fin (n + 1)) ↦ f (Fin.castSucc m)) hEq
          simpa [Function.Injective.map_swap (Fin.castSucc_injective n)] using hm
        · rintro ⟨i, j, hij, hτ⟩
          refine ⟨Fin.castSucc i, Fin.castSucc j, Fin.castSucc_lt_castSucc_iff.mpr hij, ?_⟩
          refine Equiv.ext fun x ↦ Fin.lastCases ?_ (fun m ↦ ?_) x
          · simp [Equiv.swap_apply_of_ne_of_ne
              (Fin.castSucc_ne_last i).symm (Fin.castSucc_ne_last j).symm]
          · simp [hτ, Function.Injective.map_swap (Fin.castSucc_injective n)] }

@[simp]
theorem succAbove_transpositionLayerIso_apply (n : ℕ) (k : Fin (n + 1))
    (σ : transpositionLayer n k) (i : Fin n) :
    k.succAbove (transpositionLayerIso n k σ i) =
      (σ : Equiv.Perm (Fin (n + 1))) (Fin.castSucc i) := by
  change (finSuccAboveEquiv k (transpositionLayerIso n k σ i)).1 = _
  simp [transpositionLayerIso, finSuccAboveEquiv_apply]

@[simp]
theorem transpositionLayerIso_symm_apply_last (n : ℕ) (k : Fin (n + 1))
    (τ : Equiv.Perm (Fin n)) :
    ((transpositionLayerIso n k).symm τ : Equiv.Perm (Fin (n + 1))) (Fin.last n) = k := by
  simp [transpositionLayerIso]

@[simp]
theorem transpositionLayerIso_symm_apply_castSucc (n : ℕ) (k : Fin (n + 1))
    (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    ((transpositionLayerIso n k).symm τ : Equiv.Perm (Fin (n + 1))) (Fin.castSucc i) =
      k.succAbove (τ i) := by
  simp [transpositionLayerIso]

/-- Each layer `transpositionLayer n k` has cardinality `n!`. -/
theorem ncard_transpositionLayer (n : ℕ) (k : Fin (n + 1)) :
    (transpositionLayer n k).ncard = Nat.factorial n := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (transpositionLayerIso n k).toEquiv,
    Nat.card_perm, Nat.card_fin]

end LayerDecomposition

section ConcreteFacts

/-- The number of permutations of `Fin n` is `n!`. -/
theorem natCard_perm_fin (n : ℕ) : Nat.card (Equiv.Perm (Fin n)) = Nat.factorial n := by
  rw [Nat.card_perm, Nat.card_fin]

/-- The vertex type of `transpositionGraph 1` has cardinality `1`. -/
theorem natCard_perm_fin_one : Nat.card (Equiv.Perm (Fin 1)) = 1 := by
  rw [natCard_perm_fin, Nat.factorial_one]

/-- `transpositionGraph 1` has no edges. -/
theorem transpositionGraph_one_eq_bot : transpositionGraph 1 = ⊥ := by
  ext σ ρ
  rw [Subsingleton.elim ρ σ, bot_adj, iff_false]
  exact (transpositionGraph 1).loopless.irrefl σ

/-- `transpositionGraph 1` is isomorphic to the complete graph on `Fin 1`. -/
def transpositionGraphOneIso : transpositionGraph 1 ≃g completeGraph (Fin 1) where
  toFun _ := 0
  invFun _ := 1
  left_inv σ := Subsingleton.elim _ σ
  right_inv i := Subsingleton.elim _ i
  map_rel_iff' {σ ρ} := by
    rw [Subsingleton.elim ρ σ]
    simp

/-- `transpositionGraph 2` is isomorphic to the complete graph on `Fin 2`. -/
def transpositionGraphTwoIso : transpositionGraph 2 ≃g completeGraph (Fin 2) :=
  have hswap : ∀ σ : Equiv.Perm (Fin 2), σ = Equiv.swap 0 (σ 0) := by
    intro σ
    refine Equiv.ext fun x ↦ ?_
    have h01 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun ⟨a, ha⟩ ↦ by omega
    rcases h01 x with rfl | rfl
    · simp
    · rcases h01 (σ 0) with h0 | h0
      · have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        rcases h01 (σ 1) with h1 | h1
        · exact absurd (h1.trans h0.symm) hne
        · simp [h0, h1]
      · have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        rcases h01 (σ 1) with h1 | h1
        · simp [h0, h1]
        · exact absurd (h1.trans h0.symm) hne
  { toEquiv :=
      { toFun := fun σ ↦ σ 0
        invFun := fun k ↦ Equiv.swap 0 k
        left_inv := fun σ ↦ (hswap σ).symm
        right_inv := fun k ↦ by simp }
    map_rel_iff' := fun {σ ρ} ↦ by
      simp only [top_adj, completeGraph_eq_top, Ne, Equiv.coe_fn_mk]
      constructor
      · intro hne
        rw [hswap σ, hswap ρ, transpositionGraph_adj]
        have h01 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun ⟨a, ha⟩ ↦ by omega
        rcases h01 (σ 0) with hσ | hσ <;> rcases h01 (ρ 0) with hρ | hρ
        · exact absurd (hσ.trans hρ.symm) hne
        · rw [hσ, hρ, Equiv.swap_self, ← Equiv.Perm.one_def, inv_one, one_mul]
          exact swap_mem_transpositionSet (i := (0 : Fin 2)) (j := 1) (by decide)
        · rw [hσ, hρ, Equiv.swap_self, ← Equiv.Perm.one_def, mul_one, Equiv.swap_inv]
          exact swap_mem_transpositionSet (i := (0 : Fin 2)) (j := 1) (by decide)
        · exact absurd (hσ.trans hρ.symm) hne
      · intro hadj h0
        apply (transpositionGraph 2).ne_of_adj hadj
        rw [hswap σ, hswap ρ, h0] }

@[simp]
lemma transpositionGraphTwoIso_apply (σ : Equiv.Perm (Fin 2)) :
    transpositionGraphTwoIso σ = σ 0 :=
  rfl

@[simp]
lemma transpositionGraphTwoIso_symm_apply (k : Fin 2) :
    transpositionGraphTwoIso.symm k = Equiv.swap 0 k :=
  rfl

end ConcreteFacts

end Papers.arxiv_2402_11381
