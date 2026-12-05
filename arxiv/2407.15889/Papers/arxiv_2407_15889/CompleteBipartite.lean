module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ji, Michael Li, Daniel Wang, "Periods
   and atomic firing sequences of parallel chip-firing games on directed graphs",
   arXiv:2407.15889, https://arxiv.org/abs/2407.15889. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15889.Prelims
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete Bipartite Graph Orientations and Factorial Period Lower Bounds (`arXiv:2407.15889`)

Formalizes Section 3.4 of David Ji, Michael Li, and Daniel Wang, *Periods and atomic firing
sequences of parallel chip-firing games on directed graphs* (`arXiv:2407.15889`). All results use
standard Lean axioms on canonical `Mathlib` and `PaperLib` carriers (`Digraph`,
`completeBipartiteGraph`, `Digraph.IsOrientationOf`, `Digraph.IsStronglyConnected`,
`Digraph.parallelPeriod`, `Digraph.parallelFireCount`, `Digraph.convergentPeriod`,
`Asymptotics.IsBigO`).

## Source correspondence

Section 3.4 of `sn-article.tex` (lines 658–829):
- Conjecture 3.13 (`\label{conj_bipartite}`, 659–664): `achievablePeriodsBipartite`,
  `tauBipartite`, `ConjBipartite`.
- Useful $K_{a,a}$ (666–675): `usefulBipartite`, `bipartiteFinEquiv`,
  `usefulBipartite_isOrientationOf`, `usefulBipartite_isStronglyConnected`,
  `usefulBipartite_outDegree`.
- Lemma 3.14 (`\label{vertex4}`, 717–724) & Theorem 3.15 (`\label{bipartites}`, 728–810):
  `vertex4_max_fire`, `bipOrigMatrix`, `bipOrigRhs`, `bipEchelonMatrix`, `bipEchelonRhs`, `bipSol`,
  `bipPeriodSeq`, `usefulBipartite_convergentPeriod_ge`,
  `usefulBipartite_factorial_le_convergentPeriod`, `usefulBipartite_convergentPeriod_isOmega`.
- Useful $K_{a,b}$ & Corollary 3.17 (`\label{aneqb}`, 816–828): `usefulBipartiteSinkSet`,
  `IsUsefulBipartiteUnequal`, `exists_isUsefulBipartiteUnequal`,
  `usefulBipartiteUnequal_factorial_le_convergentPeriod`,
  `usefulBipartiteUnequal_convergentPeriod_isOmega`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_15889

open Finset Function Relation
open scoped Matrix

/-! ### 1. Extremal Period Conjecture on Orientations of `K_{a,b}` -/

section ConjectureBipartite

/-- Achievable parallel chip-firing periods on orientations of `K_{a,b}`. -/
noncomputable def achievablePeriodsBipartite (a b : ℕ) : Set ℕ :=
  {T : ℕ | ∃ (D : Digraph (Fin a ⊕ Fin b)) (c₀ : Fin a ⊕ Fin b → ℕ),
    D.IsOrientationOf (completeBipartiteGraph (Fin a) (Fin b)) ∧ D.parallelPeriod c₀ = T}

/-- Definitional unfolding of `achievablePeriodsBipartite`. -/
theorem achievablePeriodsBipartite_def (a b : ℕ) : achievablePeriodsBipartite a b =
    {T : ℕ | ∃ (D : Digraph (Fin a ⊕ Fin b)) (c₀ : Fin a ⊕ Fin b → ℕ),
      D.IsOrientationOf (completeBipartiteGraph (Fin a) (Fin b)) ∧ D.parallelPeriod c₀ = T} :=
  by rfl

/-- Membership characterization for `achievablePeriodsBipartite`. -/
@[simp] theorem mem_achievablePeriodsBipartite_iff (a b T : ℕ) :
    T ∈ achievablePeriodsBipartite a b ↔ ∃ (D : Digraph (Fin a ⊕ Fin b))
      (c₀ : Fin a ⊕ Fin b → ℕ), D.IsOrientationOf (completeBipartiteGraph (Fin a) (Fin b)) ∧
        D.parallelPeriod c₀ = T := by exact Iff.rfl

/-- Maximum achievable period `τ(a, b)` over orientations of `K_{a,b}`, via `sSup` on `ℕ`. -/
noncomputable def tauBipartite (a b : ℕ) : ℕ := sSup (achievablePeriodsBipartite a b)

/-- Definitional unfolding of `tauBipartite`. -/
theorem tauBipartite_def (a b : ℕ) :
    tauBipartite a b = sSup (achievablePeriodsBipartite a b) := by rfl

/-- Open conjecture asserting boundedness of `achievablePeriodsBipartite` and `τ(a, b) = Θ(a!)`
uniformly for `a ≤ b`. -/
def ConjBipartite : Prop :=
  (∀ a b : ℕ, BddAbove (achievablePeriodsBipartite a b)) ∧
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ a₀ : ℕ, ∀ a b : ℕ, a₀ ≤ a → a ≤ b →
      c₁ * (a.factorial : ℝ) ≤ (tauBipartite a b : ℝ) ∧
        (tauBipartite a b : ℝ) ≤ c₂ * (a.factorial : ℝ)

/-- Definitional unfolding of `ConjBipartite`. -/
theorem conjBipartite_def : ConjBipartite =
    ((∀ a b : ℕ, BddAbove (achievablePeriodsBipartite a b)) ∧ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∃ a₀ : ℕ, ∀ a b : ℕ, a₀ ≤ a → a ≤ b → c₁ * (a.factorial : ℝ) ≤ (tauBipartite a b : ℝ) ∧
        (tauBipartite a b : ℝ) ≤ c₂ * (a.factorial : ℝ)) := by rfl

/-- Characterization of `ConjBipartite`. -/
theorem conjBipartite_iff : ConjBipartite ↔
    (∀ a b : ℕ, BddAbove (achievablePeriodsBipartite a b)) ∧ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∃ a₀ : ℕ, ∀ a b : ℕ, a₀ ≤ a → a ≤ b → c₁ * (a.factorial : ℝ) ≤ (tauBipartite a b : ℝ) ∧
        (tauBipartite a b : ℝ) ≤ c₂ * (a.factorial : ℝ) := by exact Iff.rfl

end ConjectureBipartite

/-! ### 2. Useful Orientation of `K_{a,a}` -/

section UsefulBipartite

/-- The `0`-indexed useful orientation of `K_{a,a}` on `Fin (2 * a)` (`i` = `v_{i+1}`). -/
def usefulBipartite (a : ℕ) : Digraph (Fin (2 * a)) where
  Adj u v := (u.val + 1 = v.val) ∨ (u.val + 1 = 2 * a ∧ v.val = 0) ∨
    (u.val = 0 ∧ v.val % 2 = 1 ∧ v.val + 1 < 2 * a) ∨
    (0 < v.val ∧ u.val % 2 ≠ v.val % 2 ∧ v.val + 2 ≤ u.val)

/-- Definitional unfolding of `usefulBipartite`. -/
theorem usefulBipartite_def (a : ℕ) : usefulBipartite a = ⟨fun u v : Fin (2 * a) ↦
    (u.val + 1 = v.val) ∨ (u.val + 1 = 2 * a ∧ v.val = 0) ∨
      (u.val = 0 ∧ v.val % 2 = 1 ∧ v.val + 1 < 2 * a) ∨
      (0 < v.val ∧ u.val % 2 ≠ v.val % 2 ∧ v.val + 2 ≤ u.val)⟩ := by rfl

/-- Adjacency characterization for `usefulBipartite`. -/
@[simp] theorem usefulBipartite_adj (a : ℕ) (u v : Fin (2 * a)) :
    (usefulBipartite a).Adj u v ↔ (u.val + 1 = v.val) ∨ (u.val + 1 = 2 * a ∧ v.val = 0) ∨
      (u.val = 0 ∧ v.val % 2 = 1 ∧ v.val + 1 < 2 * a) ∨
      (0 < v.val ∧ u.val % 2 ≠ v.val % 2 ∧ v.val + 2 ≤ u.val) := by exact Iff.rfl

/-- Interleaving `Fin a ⊕ Fin a ≃ Fin (2 * a)` (`inl i ↦ 2 * i`, `inr j ↦ 2 * j + 1`). -/
def bipartiteFinEquiv (a : ℕ) : Fin a ⊕ Fin a ≃ Fin (2 * a) where
  toFun | Sum.inl i => ⟨2 * i.val, by omega⟩ | Sum.inr j => ⟨2 * j.val + 1, by omega⟩
  invFun k := if _ : k.val % 2 = 0 then Sum.inl ⟨k.val / 2, by omega⟩
    else Sum.inr ⟨k.val / 2, by omega⟩
  left_inv
    | Sum.inl i => by have := i.isLt; simp [Nat.mul_mod_right]
    | Sum.inr j => by have := j.isLt; simp [Fin.ext_iff]; omega
  right_inv k := by have := k.isLt; dsimp only; split_ifs <;> exact Fin.ext (by dsimp; omega)

/-- Forward evaluation of `bipartiteFinEquiv` on `Sum.inl`. -/
@[simp] theorem bipartiteFinEquiv_apply_inl (a : ℕ) (i : Fin a) :
    (bipartiteFinEquiv a (Sum.inl i)).val = 2 * i.val := by rfl

/-- Forward evaluation of `bipartiteFinEquiv` on `Sum.inr`. -/
@[simp] theorem bipartiteFinEquiv_apply_inr (a : ℕ) (j : Fin a) :
    (bipartiteFinEquiv a (Sum.inr j)).val = 2 * j.val + 1 := by rfl

private lemma usefulBipartite_isOriented {a : ℕ} (_ : 2 ≤ a) : (usefulBipartite a).IsOriented := by
  intro u v huv hvu; rw [usefulBipartite_adj] at huv hvu
  rcases huv with h | h | h | h <;> rcases hvu with h' | h' | h' | h' <;> omega

private lemma usefulBipartite_parity_ne_of_adj {a : ℕ} {u v : Fin (2 * a)}
    (h : (usefulBipartite a).Adj u v) : u.val % 2 ≠ v.val % 2 := by
  rw [usefulBipartite_adj] at h; rcases h with h | h | h | h <;> omega

private lemma usefulBipartite_adj_or_adj {a : ℕ} {u v : Fin (2 * a)}
    (hpar : u.val % 2 ≠ v.val % 2) : (usefulBipartite a).Adj u v ∨ (usefulBipartite a).Adj v u := by
  have := u.isLt; have := v.isLt; rw [usefulBipartite_adj, usefulBipartite_adj]
  by_cases h1 : u.val + 1 = v.val; { exact Or.inl (Or.inl h1) }
  by_cases h2 : v.val + 1 = u.val; { exact Or.inr (Or.inl h2) }
  by_cases hu0 : u.val = 0
  · exact if hv : v.val + 1 = 2 * a then Or.inr (Or.inr (Or.inl ⟨hv, hu0⟩))
      else Or.inl (Or.inr (Or.inr (Or.inl ⟨hu0, by omega, by omega⟩)))
  by_cases hv0 : v.val = 0
  · exact if hu : u.val + 1 = 2 * a then Or.inl (Or.inr (Or.inl ⟨hu, hv0⟩))
      else Or.inr (Or.inr (Or.inr (Or.inl ⟨hv0, by omega, by omega⟩)))
  by_cases hlt : u.val < v.val
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))

/-- For `2 ≤ a`, pulling back `usefulBipartite a` along `bipartiteFinEquiv a` gives an orientation
of `completeBipartiteGraph (Fin a) (Fin a)`. -/
theorem usefulBipartite_isOrientationOf {a : ℕ} (ha : 2 ≤ a) :
    ((usefulBipartite a).mapEquiv (bipartiteFinEquiv a).symm).IsOrientationOf
      (completeBipartiteGraph (Fin a) (Fin a)) := by
  rw [Digraph.isOrientationOf_iff]; refine ⟨fun x y hxy hyx ↦ ?_, ?_⟩
  · rw [Digraph.mapEquiv_adj, Equiv.symm_symm] at hxy hyx
    exact usefulBipartite_isOriented ha hxy hyx
  · ext x y; simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
      Digraph.mapEquiv_adj, Equiv.symm_symm, completeBipartiteGraph_adj]
    refine ⟨fun ⟨_, hadj⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hpar := hadj.elim usefulBipartite_parity_ne_of_adj
        fun h ↦ (usefulBipartite_parity_ne_of_adj h).symm
      rcases x with _ | _ <;> rcases y with _ | _ <;> simp at hpar ⊢
    · have hpar : (bipartiteFinEquiv a x).val % 2 ≠ (bipartiteFinEquiv a y).val % 2 := by
        rcases x with _ | _ <;> rcases y with _ | _ <;> simp at h ⊢
      exact ⟨fun heq ↦ hpar (heq ▸ rfl), usefulBipartite_adj_or_adj hpar⟩

/-- For `2 ≤ a`, `usefulBipartite a` is strongly connected. -/
theorem usefulBipartite_isStronglyConnected {a : ℕ} (ha : 2 ≤ a) :
    (usefulBipartite a).IsStronglyConnected := by
  have hfrom0 : ∀ k (hk : k < 2 * a),
      ReflTransGen (usefulBipartite a).Adj ⟨0, by omega⟩ ⟨k, hk⟩ := fun k ↦ by
    induction k with
    | zero => exact fun _ ↦ .refl
    | succ k ih =>
      exact fun hk ↦ (ih (by omega)).tail ((usefulBipartite_adj a _ _).mpr (Or.inl rfl))
  have hto0 : ∀ d (u : Fin (2 * a)), 2 * a - u.val ≤ d →
      ReflTransGen (usefulBipartite a).Adj u ⟨0, by omega⟩ := fun d ↦ by
    induction d with
    | zero => intro u _; have := u.isLt; omega
    | succ d ih =>
      intro u hu; have := u.isLt; by_cases hlast : u.val + 1 = 2 * a
      · exact .single ((usefulBipartite_adj a _ _).mpr (Or.inr (Or.inl ⟨hlast, rfl⟩)))
      · exact .head ((usefulBipartite_adj a _ _).mpr (Or.inl rfl))
          (ih ⟨u.val + 1, by omega⟩ (by dsimp; omega))
  intro u v; exact (hto0 (2 * a) u (by omega)).trans (hfrom0 v.val v.isLt)

/-- For `2 ≤ a`, vertex `0` (`v₁`) in `usefulBipartite a` has outdegree `a - 1`. -/
theorem usefulBipartite_outDegree_zero {a : ℕ} (ha : 2 ≤ a) :
    (usefulBipartite a).outDegree ⟨0, by omega⟩ = a - 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, ← Fintype.card_fin (a - 1), ← card_univ]; symm
  refine Finset.card_bij (fun k _ ↦ ⟨2 * k.val + 1, by have := k.isLt; omega⟩)
    (fun k _ ↦ by
      have := k.isLt; simp only [mem_filter, mem_univ, true_and, usefulBipartite_adj]
      exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)) fun w hw ↦ ?_
  have := w.isLt; simp only [mem_filter, mem_univ, true_and, usefulBipartite_adj] at hw
  have : w.val % 2 = 1 ∧ w.val + 1 < 2 * a := by rcases hw with h | h | h | h <;> omega
  exact ⟨⟨w.val / 2, by omega⟩, mem_univ _, Fin.ext (by dsimp; omega)⟩

/-- For `2 ≤ a`, vertex `1` (`v₂`) in `usefulBipartite a` has outdegree `1`. -/
theorem usefulBipartite_outDegree_one {a : ℕ} (ha : 2 ≤ a) :
    (usefulBipartite a).outDegree ⟨1, by omega⟩ = 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, card_eq_one]
  refine ⟨⟨2, by omega⟩, ?_⟩; ext w; have := w.isLt
  simp only [mem_filter, mem_univ, true_and, mem_singleton, usefulBipartite_adj, Fin.ext_iff]
  exact ⟨fun h ↦ by rcases h with h | h | h | h <;> omega, fun h ↦ Or.inl (by dsimp at h ⊢; omega)⟩

/-- For `2 ≤ a`, every vertex `v` with `2 ≤ v.val` in `usefulBipartite a` has outdegree
`v.val / 2`. -/
theorem usefulBipartite_outDegree_of_two_le {a : ℕ} (ha : 2 ≤ a) {v : Fin (2 * a)}
    (hv : 2 ≤ v.val) : (usefulBipartite a).outDegree v = v.val / 2 := by
  classical
  have := v.isLt; rw [Digraph.outDegree_eq_card_filter, ← Fintype.card_fin (v.val / 2), ← card_univ]
  symm
  let f : Fin (v.val / 2) → Fin (2 * a) := fun k ↦
    if k.val + 1 < v.val / 2 then ⟨2 * k.val + 1 + v.val % 2, by omega⟩
    else if h : v.val + 1 < 2 * a then ⟨v.val + 1, h⟩ else ⟨0, by omega⟩
  refine Finset.card_bij (fun k _ ↦ f k)
    (fun k _ ↦ by
      have := k.isLt; simp only [mem_filter, mem_univ, true_and, usefulBipartite_adj, f]; split_ifs
      · exact Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨by omega, rfl⟩))
    (fun k₁ _ k₂ _ heq ↦ by
      have := k₁.isLt; have := k₂.isLt; have hval := congrArg Fin.val heq
      dsimp only [f] at hval; split_ifs at hval <;> dsimp at hval <;> exact Fin.ext (by omega))
    fun w hw ↦ ?_
  have := w.isLt; simp only [mem_filter, mem_univ, true_and, usefulBipartite_adj] at hw
  rcases hw with hw | hw | hw | hw
  · refine ⟨⟨v.val / 2 - 1, by omega⟩, mem_univ _,
      Fin.ext (by dsimp [f]; split_ifs <;> dsimp <;> omega)⟩
  · refine ⟨⟨v.val / 2 - 1, by omega⟩, mem_univ _,
      Fin.ext (by dsimp [f]; split_ifs <;> dsimp <;> omega)⟩
  · exact absurd hw.1 (by omega)
  · refine ⟨⟨(w.val - 1) / 2, by omega⟩, mem_univ _,
      Fin.ext (by dsimp [f]; split_ifs <;> dsimp <;> omega)⟩

/-- Uniform outdegree formula for `usefulBipartite a` when `2 ≤ a`. -/
theorem usefulBipartite_outDegree {a : ℕ} (ha : 2 ≤ a) (v : Fin (2 * a)) :
    (usefulBipartite a).outDegree v =
      if v.val = 0 then a - 1 else if v.val = 1 then 1 else v.val / 2 := by
  by_cases h0 : v.val = 0
  · simp [show v = ⟨0, by omega⟩ from Fin.ext h0, usefulBipartite_outDegree_zero ha]
  · by_cases h1 : v.val = 1
    · simp [show v = ⟨1, by omega⟩ from Fin.ext h1, usefulBipartite_outDegree_one ha]
    · simp only [h0, h1, ↓reduceIte]; exact usefulBipartite_outDegree_of_two_le ha (by omega)

end UsefulBipartite

/-! ### 3. Maximum Firing Vertex at `v₄` (Lemma 3.14) -/

section Vertex4MaxFire

private lemma parallelFireCount_le_of_outDegree_eq_one {V : Type*} [Fintype V] {D : Digraph V}
    (c₀ : V → ℕ) {u v : V} (hv : D.outDegree v = 1) (hadj : D.Adj u v) :
    D.parallelFireCount c₀ u ≤ D.parallelFireCount c₀ v := by
  classical
  have hbal := D.parallelFireCount_mul_outDegree_eq_sum_inNeighbors c₀ v; rw [hv, mul_one] at hbal
  rw [hbal]; exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_filter.mpr ⟨mem_univ u, hadj⟩)

/-- **Lemma 3.14 (`vertex4`)**: for `3 ≤ a`, vertex `3` (`v₄`) fires at least as many times as
every other vertex in any parallel chip-firing game on `usefulBipartite a`. -/
theorem vertex4_max_fire {a : ℕ} (ha : 3 ≤ a) (c₀ : Fin (2 * a) → ℕ) (i : Fin (2 * a)) :
    (usefulBipartite a).parallelFireCount c₀ i ≤
      (usefulBipartite a).parallelFireCount c₀ ⟨3, by omega⟩ := by
  have ha2 : 2 ≤ a := by omega
  have hd2 : (usefulBipartite a).outDegree ⟨2, by omega⟩ = 1 := by
    simpa using usefulBipartite_outDegree_of_two_le ha2 (v := ⟨2, by omega⟩) (by dsimp; omega)
  have hd3 : (usefulBipartite a).outDegree ⟨3, by omega⟩ = 1 := by
    simpa using usefulBipartite_outDegree_of_two_le ha2 (v := ⟨3, by omega⟩) (by dsimp; omega)
  have h23 := parallelFireCount_le_of_outDegree_eq_one c₀ hd3
    ((usefulBipartite_adj a ⟨2, by omega⟩ ⟨3, by omega⟩).mpr (Or.inl rfl))
  have h12 := parallelFireCount_le_of_outDegree_eq_one c₀ hd2
    ((usefulBipartite_adj a ⟨1, by omega⟩ ⟨2, by omega⟩).mpr (Or.inl rfl))
  have h41 := parallelFireCount_le_of_outDegree_eq_one c₀ (usefulBipartite_outDegree_one ha2)
    ((usefulBipartite_adj a ⟨4, by omega⟩ ⟨1, by omega⟩).mpr
      (Or.inr (Or.inr (Or.inr ⟨by simp, by simp, by simp⟩))))
  by_cases hi4 : i.val = 4
  · rw [show i = ⟨4, by omega⟩ from Fin.ext hi4]; exact h41.trans (h12.trans h23)
  by_cases hpar : i.val % 2 = 0
  · refine parallelFireCount_le_of_outDegree_eq_one c₀ hd3 ?_; rw [usefulBipartite_adj]
    by_cases hi0 : i.val = 0; { exact Or.inr (Or.inr (Or.inl ⟨hi0, by simp, by simp; omega⟩)) }
    by_cases hi2 : i.val = 2; { exact Or.inl (by dsimp; omega) }
    exact Or.inr (Or.inr (Or.inr ⟨by simp, by simp; omega, by dsimp; omega⟩))
  · by_cases hi1 : i.val = 1
    · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1]; exact h12.trans h23
    by_cases hi3 : i.val = 3; { rw [show i = ⟨3, by omega⟩ from Fin.ext hi3] }
    refine le_trans (parallelFireCount_le_of_outDegree_eq_one c₀ hd2 ?_) h23
    rw [usefulBipartite_adj]
    exact Or.inr (Or.inr (Or.inr ⟨by simp, by simp; omega, by dsimp; omega⟩))

end Vertex4MaxFire

/-! ### 4. Firing-Count Linear System, Echelon Positivity, and Factorial Bound (Theorem 3.15) -/

section BipartiteLinearSystem

/-- Coefficient matrix `A` of the reduced balance system `(bipartite_simplified_system)` of
`usefulBipartite a` (`f₁ = 1`), indexed by `Fin (2 * a - 1)`. -/
def bipOrigMatrix (a : ℕ) : Matrix (Fin (2 * a - 1)) (Fin (2 * a - 1)) ℤ :=
  Matrix.of fun i j ↦
    if i.val = j.val then if i.val = 0 then 1 else ((i.val + 1) / 2 : ℤ)
    else if j.val + 1 = i.val then -1
    else if i.val + 3 ≤ j.val ∧ i.val % 2 ≠ j.val % 2 then -1 else 0

/-- Definitional unfolding of `bipOrigMatrix`. -/
theorem bipOrigMatrix_def (a : ℕ) : bipOrigMatrix a = Matrix.of fun i j : Fin (2 * a - 1) ↦
    if i.val = j.val then if i.val = 0 then 1 else ((i.val + 1) / 2 : ℤ)
    else if j.val + 1 = i.val then -1
    else if i.val + 3 ≤ j.val ∧ i.val % 2 ≠ j.val % 2 then -1 else 0 := by rfl

/-- Entrywise evaluation of `bipOrigMatrix`. -/
@[simp] theorem bipOrigMatrix_apply (a : ℕ) (i j : Fin (2 * a - 1)) : bipOrigMatrix a i j =
    if i.val = j.val then if i.val = 0 then 1 else ((i.val + 1) / 2 : ℤ)
    else if j.val + 1 = i.val then -1
    else if i.val + 3 ≤ j.val ∧ i.val % 2 ≠ j.val % 2 then -1 else 0 := by rfl

/-- Right-hand side vector `B` of the reduced balance system `(bipartite_simplified_system)`. -/
def bipOrigRhs (a : ℕ) : Fin (2 * a - 1) → ℤ :=
  fun i ↦ if i.val % 2 = 0 ∧ i.val + 2 < 2 * a then 1 else 0

/-- Definitional unfolding of `bipOrigRhs`. -/
theorem bipOrigRhs_def (a : ℕ) : bipOrigRhs a = fun i : Fin (2 * a - 1) ↦
    if i.val % 2 = 0 ∧ i.val + 2 < 2 * a then 1 else 0 := by rfl

/-- Entrywise evaluation of `bipOrigRhs`. -/
@[simp] theorem bipOrigRhs_apply (a : ℕ) (i : Fin (2 * a - 1)) :
    bipOrigRhs a i = if i.val % 2 = 0 ∧ i.val + 2 < 2 * a then 1 else 0 := by rfl

/-- Row-echelon matrix obtained by taking prefix row sums of `bipOrigMatrix a`. -/
def bipEchelonMatrix (a : ℕ) : Matrix (Fin (2 * a - 1)) (Fin (2 * a - 1)) ℤ :=
  Matrix.of fun i j ↦ ∑ r ∈ Finset.Iic i, bipOrigMatrix a r j

/-- Definitional unfolding of `bipEchelonMatrix`. -/
theorem bipEchelonMatrix_def (a : ℕ) : bipEchelonMatrix a =
    Matrix.of fun i j : Fin (2 * a - 1) ↦ ∑ r ∈ Finset.Iic i, bipOrigMatrix a r j := by rfl

/-- Entrywise evaluation of `bipEchelonMatrix`. -/
@[simp] theorem bipEchelonMatrix_apply (a : ℕ) (i j : Fin (2 * a - 1)) :
    bipEchelonMatrix a i j = ∑ r ∈ Finset.Iic i, bipOrigMatrix a r j := by rfl

/-- Row-echelon right-hand side obtained by taking prefix sums of `bipOrigRhs a`. -/
def bipEchelonRhs (a : ℕ) (i : Fin (2 * a - 1)) : ℤ := ∑ r ∈ Finset.Iic i, bipOrigRhs a r

/-- Definitional unfolding of `bipEchelonRhs`. -/
theorem bipEchelonRhs_def (a : ℕ) :
    bipEchelonRhs a = fun i : Fin (2 * a - 1) ↦ ∑ r ∈ Finset.Iic i, bipOrigRhs a r := by rfl

/-- Entrywise evaluation of `bipEchelonRhs`. -/
@[simp] theorem bipEchelonRhs_apply (a : ℕ) (i : Fin (2 * a - 1)) :
    bipEchelonRhs a i = ∑ r ∈ Finset.Iic i, bipOrigRhs a r := by rfl

private def bipOrigEntry (r j : ℕ) : ℤ :=
  if r = j then if r = 0 then 1 else ((r + 1) / 2 : ℤ)
  else if j + 1 = r then -1 else if r + 3 ≤ j ∧ r % 2 ≠ j % 2 then -1 else 0

private lemma count_lt_mod_ne (k p : ℕ) :
    (∑ r ∈ Finset.range k, if r % 2 ≠ p % 2 then (1 : ℤ) else 0) = ((k + p % 2) / 2 : ℤ) := by
  induction k with
  | zero => simp; omega
  | succ k ih => rw [Finset.sum_range_succ, ih]; split_ifs <;> omega

private lemma sum_range_bipOrigEntry_diag (j : ℕ) :
    ∑ r ∈ Finset.range (j + 1), bipOrigEntry r j = 1 := by
  rcases j with _ | _ | _ | k
  · simp [bipOrigEntry]
  · simp [bipOrigEntry, Finset.sum_range_succ]
  · simp [bipOrigEntry, Finset.sum_range_succ]
  · have hmain : (∑ r ∈ Finset.range (k + 1), bipOrigEntry r (k + 3)) =
        - ∑ r ∈ Finset.range (k + 1), if r % 2 ≠ (k + 3) % 2 then (1 : ℤ) else 0 := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have := Finset.mem_range.mp hr
      simp only [bipOrigEntry, show r ≠ k + 3 by omega, ↓reduceIte, show k + 3 + 1 ≠ r by omega,
        show r + 3 ≤ k + 3 by omega, true_and]; split_ifs <;> rfl
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, hmain,
      count_lt_mod_ne (k + 1) (k + 3)]
    simp only [bipOrigEntry, show k + 3 ≠ 0 by omega, show k + 1 ≠ k + 3 by omega,
      show k + 2 ≠ k + 3 by omega, show ¬ (k + 1 + 3 ≤ k + 3) by omega,
      show ¬ (k + 2 + 3 ≤ k + 3) by omega, ↓reduceIte, false_and]; omega

/-- Every diagonal entry of `bipEchelonMatrix a` equals `1`. -/
theorem bipEchelonMatrix_diag (a : ℕ) (i : Fin (2 * a - 1)) : bipEchelonMatrix a i i = 1 := by
  have hi := i.isLt; rw [bipEchelonMatrix_apply]
  refine (Finset.sum_bij (fun r _ ↦ r.val)
    (fun r hr ↦ mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp (mem_Iic.mp hr))))
    (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, by have := mem_range.mp hm; omega⟩,
      mem_Iic.mpr (Fin.le_def.mpr (by have := mem_range.mp hm; dsimp; omega)), rfl⟩)
    (fun _ _ ↦ rfl)).trans (sum_range_bipOrigEntry_diag i.val)

/-- Every strictly lower-triangular entry (`j < i`) of `bipEchelonMatrix a` equals `0`. -/
theorem bipEchelonMatrix_eq_zero_of_lt (a : ℕ) {i j : Fin (2 * a - 1)} (hij : j < i) :
    bipEchelonMatrix a i j = 0 := by
  rw [bipEchelonMatrix_apply]
  let j1 : Fin (2 * a - 1) := ⟨j.val + 1, by have := i.isLt; omega⟩
  have hsub : insert j1 (Finset.Iic j) ⊆ Finset.Iic i := insert_subset_iff.mpr
    ⟨mem_Iic.mpr (Fin.le_def.mpr (by dsimp [j1]; omega)), Iic_subset_Iic.mpr hij.le⟩
  have hj1 : j1 ∉ Finset.Iic j := by rw [mem_Iic, Fin.le_def]; dsimp [j1]; omega
  rw [← sum_sdiff hsub, sum_insert hj1, ← bipEchelonMatrix_apply, bipEchelonMatrix_diag a j,
    sum_eq_zero fun r hr ↦ by
      simp only [mem_sdiff, mem_Iic, mem_insert, not_or, Fin.ext_iff] at hr
      have : r.val ≠ j1.val := hr.2.1; have : ¬ r ≤ j := hr.2.2; rw [Fin.le_def] at this
      dsimp [j1] at *; simp only [bipOrigMatrix_apply]; split_ifs <;> omega, zero_add]
  simp only [bipOrigMatrix_apply, j1]; split_ifs <;> omega

/-- Every strictly upper-triangular entry (`i < j`) of `bipEchelonMatrix a` is nonpositive. -/
theorem bipEchelonMatrix_nonpos_of_lt (a : ℕ) {i j : Fin (2 * a - 1)} (hij : i < j) :
    bipEchelonMatrix a i j ≤ 0 := by
  rw [bipEchelonMatrix_apply]; refine sum_nonpos fun r hr ↦ ?_
  have hrlt : r.val < j.val := (mem_Iic.mp hr).trans_lt hij
  simp only [bipOrigMatrix_apply, show r.val ≠ j.val by omega, ↓reduceIte,
    show j.val + 1 ≠ r.val by omega]; split_ifs <;> omega

private lemma unitUpper_mulVec_apply {m : ℕ} {R : Type*} [Ring R]
    (U : Matrix (Fin m) (Fin m) R) (hdiag : ∀ i, U i i = 1) (hlo : ∀ i j, j < i → U i j = 0)
    (z : Fin m → R) (i : Fin m) :
    (U *ᵥ z) i = z i + ∑ j : Fin m, if i < j then U i j * z j else 0 := by
  rw [Matrix.mulVec, dotProduct, sum_congr rfl fun j _ ↦ show U i j * z j =
      (if j = i then z i else 0) + (if i < j then U i j * z j else 0) by
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij, hij.ne']
    · simp [hdiag i]
    · simp [hij.ne, not_lt.mpr hij.le, hlo i j hij], sum_add_distrib, sum_ite_eq']; simp

private def unitUpperBackSub {m : ℕ} (U : Matrix (Fin m) (Fin m) ℤ) (rhs : Fin m → ℤ)
    (i : Fin m) : ℤ :=
  rhs i - ∑ j : Fin m, if _ : i < j then U i j * unitUpperBackSub U rhs j else 0
termination_by m - i.val
decreasing_by have : i.val < j.val := ‹i < j›; omega

private lemma unitUpperBackSub_mulVec {m : ℕ} (U : Matrix (Fin m) (Fin m) ℤ)
    (hdiag : ∀ i, U i i = 1) (hlo : ∀ i j, j < i → U i j = 0) (rhs : Fin m → ℤ) :
    U *ᵥ unitUpperBackSub U rhs = rhs := by
  ext i; rw [unitUpper_mulVec_apply U hdiag hlo, unitUpperBackSub]; simp only [dite_eq_ite]; ring

private lemma unitUpper_mulVec_unique {m : ℕ} {R : Type*} [Ring R]
    (U : Matrix (Fin m) (Fin m) R) (hdiag : ∀ i, U i i = 1) (hlo : ∀ i j, j < i → U i j = 0)
    {x y : Fin m → R} (hxy : U *ᵥ x = U *ᵥ y) (i : Fin m) : x i = y i := by
  suffices ∀ d (i : Fin m), m - i.val ≤ d → x i = y i from this m i (by omega)
  intro d; induction d with
  | zero => intro i _; exact absurd i.isLt (by omega)
  | succ d ih =>
    intro i _; have row := congrFun hxy i
    rw [unitUpper_mulVec_apply U hdiag hlo, unitUpper_mulVec_apply U hdiag hlo] at row
    have htail : (∑ j : Fin m, if i < j then U i j * x j else 0) =
        ∑ j : Fin m, if i < j then U i j * y j else 0 := sum_congr rfl fun j _ ↦ by
      split_ifs with hlt
      · exact congrArg _ (ih j (by have : i.val < j.val := hlt; omega))
      · rfl
    exact add_right_cancel (htail ▸ row)

private lemma le_of_unitUpper_mulVec_ge {m : ℕ} (U : Matrix (Fin m) (Fin m) ℤ)
    (hdiag : ∀ i, U i i = 1) (hlo : ∀ i j, j < i → U i j = 0) (hup : ∀ i j, i < j → U i j ≤ 0)
    {c : ℤ} (hc : 0 ≤ c) {x : Fin m → ℤ} (hx : ∀ i, c ≤ (U *ᵥ x) i) (i : Fin m) : c ≤ x i := by
  suffices ∀ d (i : Fin m), m - i.val ≤ d → c ≤ x i from this m i (by omega)
  intro d; induction d with
  | zero => intro i _; exact absurd i.isLt (by omega)
  | succ d ih =>
    intro i _; have hrow := hx i; rw [unitUpper_mulVec_apply U hdiag hlo] at hrow
    have hnonpos : ∑ j : Fin m, (if i < j then U i j * x j else 0) ≤ 0 := sum_nonpos fun j _ ↦ by
      split_ifs with hlt
      · exact mul_nonpos_of_nonpos_of_nonneg (hup i j hlt)
          (hc.trans (ih j (by have : i.val < j.val := hlt; omega)))
      · exact le_refl 0
    linarith

/-- Unique integer solution of `bipEchelonMatrix a *ᵥ x = bipEchelonRhs a`. -/
def bipSol (a : ℕ) : Fin (2 * a - 1) → ℤ :=
  unitUpperBackSub (bipEchelonMatrix a) (bipEchelonRhs a)

/-- `bipSol a` satisfies `bipEchelonMatrix a *ᵥ bipSol a = bipEchelonRhs a`. -/
theorem bipEchelonMatrix_mulVec_bipSol (a : ℕ) : bipEchelonMatrix a *ᵥ bipSol a = bipEchelonRhs a :=
  unitUpperBackSub_mulVec (bipEchelonMatrix a) (bipEchelonMatrix_diag a)
    (fun _ _ hij ↦ bipEchelonMatrix_eq_zero_of_lt a hij) (bipEchelonRhs a)

private lemma bipEchelonMatrix_mulVec_eq (a : ℕ) (x : Fin (2 * a - 1) → ℤ) (i : Fin (2 * a - 1)) :
    (bipEchelonMatrix a *ᵥ x) i = ∑ t ∈ Finset.Iic i, (bipOrigMatrix a *ᵥ x) t := by
  simp only [Matrix.mulVec, dotProduct, bipEchelonMatrix_apply, sum_mul]; exact sum_comm

/-- `bipSol a` satisfies `bipOrigMatrix a *ᵥ bipSol a = bipOrigRhs a`. -/
theorem bipOrigMatrix_mulVec_bipSol (a : ℕ) : bipOrigMatrix a *ᵥ bipSol a = bipOrigRhs a := by
  ext i; have hpre : ∀ k, ∑ t ∈ Finset.Iic k, (bipOrigMatrix a *ᵥ bipSol a) t =
      ∑ t ∈ Finset.Iic k, bipOrigRhs a t := fun k ↦ by
    rw [← bipEchelonMatrix_mulVec_eq]; exact congrFun (bipEchelonMatrix_mulVec_bipSol a) k
  by_cases hi : i.val = 0
  · have hbot : Finset.Iic i = {i} := by
      ext t; simp only [mem_Iic, mem_singleton, Fin.ext_iff]; rw [Fin.le_def, hi]; omega
    have h := hpre i; rwa [hbot, sum_singleton, sum_singleton] at h
  · let prev : Fin (2 * a - 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hIic : Finset.Iic i = insert i (Finset.Iic prev) := by
      ext t; simp only [mem_Iic, mem_insert, Fin.ext_iff, Fin.le_def, prev]; omega
    have hnot : i ∉ Finset.Iic prev := by rw [mem_Iic, Fin.le_def]; dsimp [prev]; omega
    have h := hpre i; rw [hIic, sum_insert hnot, sum_insert hnot, hpre prev] at h
    exact add_right_cancel h

private lemma one_le_bipSol {a : ℕ} (ha : 2 ≤ a) (i : Fin (2 * a - 1)) : 1 ≤ bipSol a i := by
  refine le_of_unitUpper_mulVec_ge (bipEchelonMatrix a) (bipEchelonMatrix_diag a)
    (fun _ _ hij ↦ bipEchelonMatrix_eq_zero_of_lt a hij)
    (fun _ _ hij ↦ bipEchelonMatrix_nonpos_of_lt a hij) (by omega) (fun k ↦ ?_) i
  rw [bipEchelonMatrix_mulVec_bipSol, bipEchelonRhs_apply]
  exact le_trans (by simp [bipOrigRhs_apply, show 2 < 2 * a by omega])
    (single_le_sum (fun r _ ↦ by simp [bipOrigRhs_apply]; split_ifs <;> omega)
      (mem_Iic.mpr (Fin.le_def.mpr (by dsimp; omega) : (⟨0, by omega⟩ : Fin (2 * a - 1)) ≤ k)))

private lemma bipSol_last {a : ℕ} (ha : 2 ≤ a) : bipSol a ⟨2 * a - 2, by omega⟩ = (a : ℤ) - 1 := by
  let last : Fin (2 * a - 1) := ⟨2 * a - 2, by omega⟩
  have hrow := congrFun (bipEchelonMatrix_mulVec_bipSol a) last
  rw [Matrix.mulVec, dotProduct, sum_eq_single last (fun j _ hj ↦ by
    have hjlt : j < last := Fin.lt_def.mpr (by
      have := j.isLt; have : j.val ≠ last.val := fun h ↦ hj (Fin.ext h); dsimp [last] at *; omega)
    rw [bipEchelonMatrix_eq_zero_of_lt a hjlt, zero_mul]) (by simp),
    bipEchelonMatrix_diag a last, one_mul] at hrow
  have hIic : Finset.Iic last = univ := eq_univ_iff_forall.mpr fun r ↦ by
    have := r.isLt; rw [mem_Iic, Fin.le_def]; dsimp [last]; omega
  rw [hrow, bipEchelonRhs_apply, hIic]; simp only [bipOrigRhs_apply]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ if r % 2 = 0 ∧ r + 2 < 2 * a then (1 : ℤ) else 0)
    (2 * a - 1), show 2 * a - 1 = 2 * (a - 1) + 1 by omega, sum_range_succ,
    ite_eq_right_iff.mpr (fun _ ↦ by omega), add_zero, show (∑ r ∈ Finset.range (2 * (a - 1)),
      if r % 2 = 0 ∧ r + 2 < 2 * a then (1 : ℤ) else 0) =
    ∑ r ∈ Finset.range (2 * (a - 1)), if r % 2 ≠ 1 % 2 then (1 : ℤ) else 0 from
    sum_congr rfl fun r hr ↦ by
      have := mem_range.mp hr
      simp only [show r + 2 < 2 * a by omega, and_true,
        show (r % 2 = 0 ↔ r % 2 ≠ 1 % 2) by omega], count_lt_mod_ne (2 * (a - 1)) 1]; omega

private lemma bipSol_penult {a : ℕ} (ha : 3 ≤ a) :
    bipSol a ⟨2 * a - 3, by omega⟩ = ((a : ℤ) - 1) ^ 2 := by
  let last : Fin (2 * a - 1) := ⟨2 * a - 2, by omega⟩
  let pen : Fin (2 * a - 1) := ⟨2 * a - 3, by omega⟩
  have hrow := congrFun (bipOrigMatrix_mulVec_bipSol a) last
  rw [Matrix.mulVec, dotProduct, ← add_sum_erase _ _ (mem_univ last), ← add_sum_erase _ _
    (mem_erase.mpr ⟨by simp [last, pen, Fin.ext_iff]; omega, mem_univ pen⟩)] at hrow
  have hzero : ∑ j ∈ (univ.erase last).erase pen, bipOrigMatrix a last j * bipSol a j = 0 :=
    sum_eq_zero fun j hj ↦ by
      simp only [mem_erase, mem_univ, and_true] at hj
      have h1 : j.val ≠ 2 * a - 2 := fun h ↦ hj.2 (Fin.ext h)
      have h2 : j.val ≠ 2 * a - 3 := fun h ↦ hj.1 (Fin.ext h)
      have hz : bipOrigMatrix a last j = 0 := by
        have := j.isLt; simp only [bipOrigMatrix_apply, last]; split_ifs <;> omega
      rw [hz, zero_mul]
  rw [hzero, add_zero, show bipOrigMatrix a last pen = -1 by
      simp [bipOrigMatrix_apply, last, pen]; split_ifs <;> omega,
    show bipOrigMatrix a last last = (a : ℤ) - 1 by
      simp only [bipOrigMatrix_apply, last, ↓reduceIte, show 2 * a - 2 ≠ 0 by omega]; omega,
    show bipOrigRhs a last = 0 by simp [bipOrigRhs_apply, last]; omega,
    bipSol_last (by omega)] at hrow; linarith

/-- Recursive period-length lower bound `T_a` (`f_4` for `a ≥ 3`, `1` for `a ≤ 2`). -/
def bipPeriodSeq (a : ℕ) : ℕ := if _ : 3 ≤ a then (bipSol a ⟨2, by omega⟩).natAbs else 1

/-- Definitional unfolding of `bipPeriodSeq`. -/
theorem bipPeriodSeq_def (a : ℕ) :
    bipPeriodSeq a = if _ : 3 ≤ a then (bipSol a ⟨2, by omega⟩).natAbs else 1 := by rfl

private lemma bipPeriodSeq_three : bipPeriodSeq 3 = 8 := by
  have hsol : bipSol 3 = ![5, 7, 8, 4, 2] := by
    ext i; refine unitUpper_mulVec_unique (bipEchelonMatrix 3) (bipEchelonMatrix_diag 3)
      (fun _ _ hij ↦ bipEchelonMatrix_eq_zero_of_lt 3 hij) ?_ i
    rw [bipEchelonMatrix_mulVec_bipSol]; ext r
    fin_cases r <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
      bipEchelonRhs_apply, bipEchelonMatrix_apply, bipOrigMatrix_apply, bipOrigRhs_apply,
      Finset.Iic] <;> decide
  simp [bipPeriodSeq_def, hsol]

private lemma bipPeriodSeq_step {a : ℕ} (ha : 3 ≤ a) :
    a * bipPeriodSeq (a - 1) < bipPeriodSeq a := by
  by_cases ha3 : a = 3; · subst ha3; rw [bipPeriodSeq_three]; simp [bipPeriodSeq_def]
  have ha4 : 4 ≤ a := by omega
  let m' : ℕ := 2 * (a - 1) - 1
  let x' : Fin m' → ℤ := fun i ↦ bipSol a ⟨i.val, by have := i.isLt; omega⟩
  let k : ℤ := 1 + ((a : ℤ) - 1) ^ 2
  have hrem : ∀ i : Fin m', 0 ≤ (bipOrigMatrix (a - 1) *ᵥ (x' - k • bipSol (a - 1))) i := fun i ↦ by
    have hi_lt := i.isLt
    rw [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      bipOrigMatrix_mulVec_bipSol]
    have hrow := congrFun (bipOrigMatrix_mulVec_bipSol a) ⟨i.val, by omega⟩
    have hlen : m' + 1 + 1 = 2 * a - 1 := by omega
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (finCongr hlen), Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc] at hrow
    have hmain : (∑ j : Fin m', bipOrigMatrix a ⟨i.val, by omega⟩
          (finCongr hlen j.castSucc.castSucc) * bipSol a (finCongr hlen j.castSucc.castSucc)) =
        (bipOrigMatrix (a - 1) *ᵥ x') i := by
      rw [Matrix.mulVec, dotProduct]; refine sum_congr rfl fun j _ ↦ ?_
      have := j.isLt; dsimp only [x', finCongr_apply, Fin.val_cast, Fin.val_castSucc]; rfl
    rw [hmain, show finCongr hlen (Fin.last m').castSucc = ⟨2 * a - 3, by omega⟩ from
        Fin.ext (by simp [m']; omega), show finCongr hlen (Fin.last (m' + 1)) =
        ⟨2 * a - 2, by omega⟩ from Fin.ext (by simp [m']; omega),
      bipSol_penult ha, bipSol_last (by omega)] at hrow
    have hjpen : bipOrigMatrix a ⟨i.val, by omega⟩ ⟨2 * a - 3, by omega⟩ =
        -bipOrigRhs (a - 1) i := by
      simp only [bipOrigMatrix_apply, bipOrigRhs_apply, show i.val ≠ 2 * a - 3 by omega, ↓reduceIte,
        show (2 * a - 3) + 1 ≠ i.val by omega]; split_ifs <;> first | rfl | (exfalso; omega)
    have hjlast : bipOrigMatrix a ⟨i.val, by omega⟩ ⟨2 * a - 2, by omega⟩ ≤ 0 := by
      simp only [bipOrigMatrix_apply]; split_ifs <;> omega
    have hrhs : bipOrigRhs a ⟨i.val, by omega⟩ =
        bipOrigRhs (a - 1) i + if i.val = m' - 1 then 1 else 0 := by
      simp only [bipOrigRhs_apply]; split_ifs <;> omega
    rw [hjpen, hrhs] at hrow; dsimp only [k]
    nlinarith [show (0 : ℤ) ≤ if i.val = m' - 1 then 1 else 0 by split_ifs <;> omega,
      show (0 : ℤ) ≤ (a : ℤ) - 1 by omega]
  have h2 := le_of_unitUpper_mulVec_ge (bipEchelonMatrix (a - 1)) (bipEchelonMatrix_diag (a - 1))
    (fun _ _ hij ↦ bipEchelonMatrix_eq_zero_of_lt (a - 1) hij)
    (fun _ _ hij ↦ bipEchelonMatrix_nonpos_of_lt (a - 1) hij) (le_refl 0)
    (fun i ↦ by rw [bipEchelonMatrix_mulVec_eq]; exact sum_nonneg fun t _ ↦ hrem t) ⟨2, by omega⟩
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_nonneg, x'] at h2
  have hpos_prev : 1 ≤ bipSol (a - 1) ⟨2, by omega⟩ := one_le_bipSol (by omega) ⟨2, by omega⟩
  have hk_gt : (a : ℤ) < k := by dsimp only [k]; nlinarith [show (3 : ℤ) ≤ a by omega]
  have hsp : (bipPeriodSeq (a - 1) : ℤ) = bipSol (a - 1) ⟨2, by omega⟩ := by
    simp [bipPeriodSeq_def, show 3 ≤ a - 1 by omega]; omega
  have hsc : (bipPeriodSeq a : ℤ) = bipSol a ⟨2, by omega⟩ := by
    simp [bipPeriodSeq_def, ha]; nlinarith
  exact_mod_cast (by nlinarith : (a : ℤ) * (bipPeriodSeq (a - 1) : ℤ) < (bipPeriodSeq a : ℤ))

private lemma factorial_le_bipPeriodSeq {a : ℕ} (ha : 3 ≤ a) : a.factorial ≤ bipPeriodSeq a := by
  induction a, ha using Nat.le_induction with
  | base => rw [bipPeriodSeq_three]; decide
  | succ a ha ih =>
    have hstep := bipPeriodSeq_step (a := a + 1) (by omega)
    rw [Nat.add_sub_cancel] at hstep; rw [Nat.factorial_succ]
    exact le_trans (Nat.mul_le_mul_left _ ih) hstep.le

private lemma usefulBipartite_sum_outDegree {a : ℕ} (ha : 2 ≤ a) :
    ∑ v : Fin (2 * a), (usefulBipartite a).outDegree v = a * a := by
  rw [← (bipartiteFinEquiv a).sum_comp, Fintype.sum_sum_type, ← sum_add_distrib]
  have hpair : ∀ i : Fin a, (usefulBipartite a).outDegree (bipartiteFinEquiv a (Sum.inl i)) +
      (usefulBipartite a).outDegree (bipartiteFinEquiv a (Sum.inr i)) =
        2 * i.val + if i.val = 0 then a else 0 := fun i ↦ by
    rw [usefulBipartite_outDegree ha, usefulBipartite_outDegree ha]
    simp only [bipartiteFinEquiv_apply_inl, bipartiteFinEquiv_apply_inr]
    by_cases hi0 : i.val = 0
    · simp [hi0]; omega
    · simp only [hi0, ↓reduceIte, show 2 * i.val ≠ 0 by omega, show 2 * i.val ≠ 1 by omega,
        show 2 * i.val + 1 ≠ 0 by omega, show 2 * i.val + 1 ≠ 1 by omega]; omega
  calc ∑ i : Fin a, ((usefulBipartite a).outDegree (bipartiteFinEquiv a (Sum.inl i)) +
          (usefulBipartite a).outDegree (bipartiteFinEquiv a (Sum.inr i)))
      = 2 * (∑ i ∈ Finset.range a, i) + a := by
          simp_rw [hpair, sum_add_distrib, ← mul_sum, Fin.sum_univ_eq_sum_range (fun x ↦ x) a]
          rw [sum_eq_single (⟨0, by omega⟩ : Fin a)
            (fun i _ hi ↦ by simp [show i.val ≠ 0 from fun h ↦ hi (Fin.ext h)]) (by simp)]; simp
    _ = a * (a - 1) + a := by
        rw [sum_range_id, Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd]
    _ = a * a := by zify [show 1 ≤ a by omega]; ring

private lemma usefulBipartite_sum_outDegree_sub_one {a : ℕ} (ha : 2 ≤ a) :
    ∑ v : Fin (2 * a), ((usefulBipartite a).outDegree v - 1) = a * (a - 2) := by
  have hdeg :=
    stronglyConnected_one_le_outDegree (usefulBipartite_isStronglyConnected ha) (by simp; omega)
  rw [sum_outDegree_sub_one_eq (usefulBipartite a) hdeg, ← Digraph.sum_outDegree_eq_arcCount,
    usefulBipartite_sum_outDegree ha, Fintype.card_fin]
  zify [show 2 * a ≤ a * a by nlinarith, show 2 ≤ a by omega]; ring

private lemma usefulBipartite_period_ge_of_chip_sum {a : ℕ} (ha : 3 ≤ a)
    {c₀ : Fin (2 * a) → ℕ} (hc : a * (a - 2) + 1 ≤ ∑ v : Fin (2 * a), c₀ v) :
    bipPeriodSeq a ≤ (usefulBipartite a).parallelPeriod c₀ := by
  classical
  have ha2 : 2 ≤ a := by omega
  have hpos := stronglyConnected_forall_fireCount_pos_of_sum_gt
    (usefulBipartite_isStronglyConnected ha2) c₀
    (by rw [usefulBipartite_sum_outDegree_sub_one ha2]; omega)
  set f := (usefulBipartite a).parallelFireCount c₀
  let f₀ : ℤ := (f ⟨0, by omega⟩ : ℤ)
  let fVec : Fin (2 * a - 1) → ℤ := fun j ↦ (f ⟨j.val + 1, by omega⟩ : ℤ)
  have hbalZ : bipOrigMatrix a *ᵥ fVec = f₀ • bipOrigRhs a := by
    ext i; have hi_lt := i.isLt
    have h1 : f ⟨i.val + 1, by omega⟩ * (usefulBipartite a).outDegree ⟨i.val + 1, by omega⟩ =
        (if (usefulBipartite a).Adj ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩ then f ⟨0, by omega⟩
          else 0) + ∑ j : Fin (2 * a - 1), if (usefulBipartite a).Adj ⟨j.val + 1, by omega⟩
            ⟨i.val + 1, by omega⟩ then f ⟨j.val + 1, by omega⟩ else 0 := by
      have hbal := (usefulBipartite a).parallelFireCount_mul_outDegree_eq_sum_inNeighbors c₀
        ⟨i.val + 1, by omega⟩
      simp only [sum_filter] at hbal
      rw [← Equiv.sum_comp (finCongr (show (2 * a - 1) + 1 = 2 * a by omega)),
        Fin.sum_univ_succ] at hbal
      simpa [f, show finCongr (show (2 * a - 1) + 1 = 2 * a by omega) 0 = ⟨0, by omega⟩ from rfl,
        show ∀ j : Fin (2 * a - 1), finCongr (show (2 * a - 1) + 1 = 2 * a by omega) j.succ =
          ⟨j.val + 1, by omega⟩ from fun _ ↦ rfl] using hbal
    have hadj0 : (usefulBipartite a).Adj ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩ ↔
        i.val % 2 = 0 ∧ i.val + 2 < 2 * a := by
      rw [usefulBipartite_adj]; dsimp only
      exact ⟨fun h ↦ by rcases h with h | h | h | h <;> omega,
        fun ⟨_, _⟩ ↦ Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))⟩
    have hadj_off : ∀ j : Fin (2 * a - 1), j ≠ i →
        ((usefulBipartite a).Adj ⟨j.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩ ↔
          j.val + 1 = i.val ∨ (i.val + 3 ≤ j.val ∧ i.val % 2 ≠ j.val % 2)) := fun j _ ↦ by
      have := j.isLt; rw [usefulBipartite_adj]; dsimp only
      refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun _ ↦ Or.inl (by omega))
        fun ⟨_, _⟩ ↦ Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩
      rcases h with h | h | h | h <;>
        [exact Or.inl (by omega); omega; omega; exact Or.inr ⟨by omega, by omega⟩]
    have hterm : ∀ j : Fin (2 * a - 1), bipOrigMatrix a i j * fVec j =
        (if j = i then fVec i * ((usefulBipartite a).outDegree ⟨i.val + 1, by omega⟩ : ℤ)
          else 0) - if (usefulBipartite a).Adj ⟨j.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩ then
            fVec j else 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji
        have hdeg : ((usefulBipartite a).outDegree ⟨j.val + 1, by omega⟩ : ℤ) =
            if j.val = 0 then 1 else ((j.val + 1) / 2 : ℤ) := by
          rw [usefulBipartite_outDegree ha2]; dsimp only; by_cases hj0 : j.val = 0 <;> simp [hj0]
        simp only [bipOrigMatrix_apply, ↓reduceIte, sub_zero, hdeg, fVec,
          (usefulBipartite_isOriented ha2).isLoopless.not_adj_self _]; ring
      · have hne : i.val ≠ j.val := fun h ↦ hji (Fin.ext h.symm)
        simp only [bipOrigMatrix_apply, hne, ↓reduceIte, hji, zero_sub, hadj_off j hji, fVec]
        split_ifs <;> omega
    rw [Matrix.mulVec, dotProduct]; simp only [hterm, sum_sub_distrib, sum_ite_eq', mem_univ,
      ↓reduceIte, Pi.smul_apply, smul_eq_mul, bipOrigRhs_apply]
    have hz : fVec i * ((usefulBipartite a).outDegree ⟨i.val + 1, by omega⟩ : ℤ) =
        (if (usefulBipartite a).Adj ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩ then f₀ else 0) +
          ∑ j : Fin (2 * a - 1), if (usefulBipartite a).Adj ⟨j.val + 1, by omega⟩
            ⟨i.val + 1, by omega⟩ then fVec j else 0 := by dsimp only [fVec, f₀]; exact_mod_cast h1
    rw [hadj0] at hz; split_ifs at hz ⊢ <;> omega
  have hech_eq : bipEchelonMatrix a *ᵥ fVec = bipEchelonMatrix a *ᵥ (f₀ • bipSol a) := by
    ext k; rw [bipEchelonMatrix_mulVec_eq, bipEchelonMatrix_mulVec_eq, hbalZ, Matrix.mulVec_smul,
      bipOrigMatrix_mulVec_bipSol a]
  have h2 := unitUpper_mulVec_unique (bipEchelonMatrix a) (bipEchelonMatrix_diag a)
    (fun _ _ hij ↦ bipEchelonMatrix_eq_zero_of_lt a hij) hech_eq ⟨2, by omega⟩
  have hseqZ : (bipPeriodSeq a : ℤ) = bipSol a ⟨2, by omega⟩ := by
    have := one_le_bipSol ha2 ⟨2, by omega⟩; simp [bipPeriodSeq_def, ha]; omega
  simp only [Pi.smul_apply, smul_eq_mul, fVec, f₀, ← hseqZ] at h2
  have hmul : f ⟨3, by omega⟩ = f ⟨0, by omega⟩ * bipPeriodSeq a := by exact_mod_cast h2
  exact (hmul ▸ Nat.le_mul_of_pos_left _ (hpos ⟨0, by omega⟩)).trans
    ((usefulBipartite a).parallelFireCount_le_parallelPeriod c₀ ⟨3, by omega⟩)

/-- **Theorem 3.15 (recursive lower bound, `bipartites`)**: for `3 ≤ a`, the convergent period
of `usefulBipartite a` at threshold `a * (a - 2) + 1` is at least `bipPeriodSeq a`. -/
theorem usefulBipartite_convergentPeriod_ge {a : ℕ} (ha : 3 ≤ a) :
    let _ : Nonempty (Fin (2 * a)) := ⟨⟨0, by omega⟩⟩
    bipPeriodSeq a ≤ (usefulBipartite a).convergentPeriod (a * (a - 2) + 1) := by
  intro inst; obtain ⟨c₀, _, hT⟩ := (usefulBipartite a).exists_convergentPeriod_witness _
  rw [← hT]; exact usefulBipartite_period_ge_of_chip_sum ha ‹_›

/-- **Theorem 3.15 (factorial lower bound, `bipartites`)**: for `3 ≤ a`, the convergent period
of `usefulBipartite a` at threshold `a * (a - 2) + 1` is at least `a!`. -/
theorem usefulBipartite_factorial_le_convergentPeriod {a : ℕ} (ha : 3 ≤ a) :
    let _ : Nonempty (Fin (2 * a)) := ⟨⟨0, by omega⟩⟩
    a.factorial ≤ (usefulBipartite a).convergentPeriod (a * (a - 2) + 1) :=
  (factorial_le_bipPeriodSeq ha).trans (usefulBipartite_convergentPeriod_ge ha)

/-- **Theorem 3.15 (asymptotic `= Ω(a!)`, `bipartites`)**: the convergent period of
`usefulBipartite a` at threshold `a * (a - 2) + 1` is `Ω(a!)`. -/
theorem usefulBipartite_convergentPeriod_isOmega :
    (fun a : ℕ ↦ (a.factorial : ℝ)) =O[Filter.atTop]
      (fun a : ℕ ↦ if h : 1 ≤ a then
        let _ : Nonempty (Fin (2 * a)) := ⟨⟨0, by omega⟩⟩
        ((usefulBipartite a).convergentPeriod (a * (a - 2) + 1) : ℝ) else 0) := by
  refine Asymptotics.IsBigO.of_bound' (Filter.eventually_atTop.mpr ⟨3, fun a ha ↦ ?_⟩)
  simp only [show 1 ≤ a by omega, ↓reduceDIte, Real.norm_natCast]
  exact_mod_cast usefulBipartite_factorial_le_convergentPeriod ha

end BipartiteLinearSystem

/-! ### 5. Useful Orientations of `K_{a,b}` (`a ≤ b`) and Corollary 3.17 (`aneqb`) -/

section BipartiteUnequal

/-- The sink vertex subset `S` (`Fin a` and the first `a` vertices of `Fin b`). -/
def usefulBipartiteSinkSet (a b : ℕ) : Set (Fin a ⊕ Fin b) :=
  {v | match v with | Sum.inl _ => True | Sum.inr j => j.val < a}

/-- Definitional unfolding of `usefulBipartiteSinkSet`. -/
theorem usefulBipartiteSinkSet_def (a b : ℕ) : usefulBipartiteSinkSet a b =
    {v | match v with | Sum.inl _ => True | Sum.inr j => j.val < a} := by rfl

/-- Membership characterization for `usefulBipartiteSinkSet`. -/
@[simp] theorem mem_usefulBipartiteSinkSet_iff (a b : ℕ) (v : Fin a ⊕ Fin b) :
    v ∈ usefulBipartiteSinkSet a b ↔
      match v with | Sum.inl _ => True | Sum.inr j => j.val < a := by exact Iff.rfl

/-- A digraph `D` on `Fin a ⊕ Fin b` is a useful orientation of `K_{a,b}` if it orients
`completeBipartiteGraph (Fin a) (Fin b)`, `D.induce (usefulBipartiteSinkSet a b)` is isomorphic to
`usefulBipartite a`, and `usefulBipartiteSinkSet a b` is the unique sink SCC carrier. -/
def IsUsefulBipartiteUnequal (a b : ℕ) (D : Digraph (Fin a ⊕ Fin b)) : Prop :=
  D.IsOrientationOf (completeBipartiteGraph (Fin a) (Fin b)) ∧
    Nonempty ((D.induce (usefulBipartiteSinkSet a b)).Iso (usefulBipartite a)) ∧
    (∀ v ∉ usefulBipartiteSinkSet a b, ¬ (D.toSCC v).IsSink) ∧
    (∀ u ∈ usefulBipartiteSinkSet a b, ∀ w, D.Adj u w → w ∈ usefulBipartiteSinkSet a b)

/-- Definitional unfolding of `IsUsefulBipartiteUnequal`. -/
theorem isUsefulBipartiteUnequal_def (a b : ℕ) (D : Digraph (Fin a ⊕ Fin b)) :
    IsUsefulBipartiteUnequal a b D = (D.IsOrientationOf (completeBipartiteGraph (Fin a) (Fin b)) ∧
      Nonempty ((D.induce (usefulBipartiteSinkSet a b)).Iso (usefulBipartite a)) ∧
      (∀ v ∉ usefulBipartiteSinkSet a b, ¬ (D.toSCC v).IsSink) ∧
      (∀ u ∈ usefulBipartiteSinkSet a b, ∀ w,
        D.Adj u w → w ∈ usefulBipartiteSinkSet a b)) := by rfl

/-- Characterization of `IsUsefulBipartiteUnequal`. -/
theorem isUsefulBipartiteUnequal_iff (a b : ℕ) (D : Digraph (Fin a ⊕ Fin b)) :
    IsUsefulBipartiteUnequal a b D ↔ (D.IsOrientationOf (completeBipartiteGraph (Fin a) (Fin b)) ∧
      Nonempty ((D.induce (usefulBipartiteSinkSet a b)).Iso (usefulBipartite a)) ∧
      (∀ v ∉ usefulBipartiteSinkSet a b, ¬ (D.toSCC v).IsSink) ∧
      (∀ u ∈ usefulBipartiteSinkSet a b, ∀ w,
        D.Adj u w → w ∈ usefulBipartiteSinkSet a b)) := by exact Iff.rfl

private def sinkSetEquiv (a b : ℕ) (hab : a ≤ b) : usefulBipartiteSinkSet a b ≃ Fin (2 * a) where
  toFun
    | ⟨Sum.inl i, _⟩ => bipartiteFinEquiv a (Sum.inl i)
    | ⟨Sum.inr j, hj⟩ => bipartiteFinEquiv a (Sum.inr ⟨j.val, hj⟩)
  invFun k := match (bipartiteFinEquiv a).symm k with
    | Sum.inl i => ⟨Sum.inl i, trivial⟩
    | Sum.inr j => ⟨Sum.inr ⟨j.val, by omega⟩, j.isLt⟩
  left_inv := by rintro ⟨i | j, hx⟩ <;> simp only [Equiv.symm_apply_apply]
  right_inv k := by
    rcases h : (bipartiteFinEquiv a).symm k with i | j <;>
      (have hk := congrArg (bipartiteFinEquiv a) h; simp only [Equiv.apply_symm_apply] at hk
       dsimp only; rw [h]; exact hk.symm)

private lemma sinkSetEquiv_inl (a b : ℕ) (hab : a ≤ b) (i : Fin a) (h) :
    sinkSetEquiv a b hab ⟨Sum.inl i, h⟩ = bipartiteFinEquiv a (Sum.inl i) := rfl

private lemma sinkSetEquiv_inr (a b : ℕ) (hab : a ≤ b) (j : Fin b) (h) :
    sinkSetEquiv a b hab ⟨Sum.inr j, h⟩ = bipartiteFinEquiv a (Sum.inr ⟨j.val, h⟩) := rfl

/-- For `2 ≤ a ≤ b`, there exists a useful orientation of `K_{a,b}`. -/
theorem exists_isUsefulBipartiteUnequal {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∃ D : Digraph (Fin a ⊕ Fin b), IsUsefulBipartiteUnequal a b D := by
  let S := usefulBipartiteSinkSet a b
  let D : Digraph (Fin a ⊕ Fin b) :=
    { Adj := fun u v ↦ match u, v with
        | Sum.inl _, Sum.inl _ | Sum.inr _, Sum.inr _ => False
        | Sum.inl i, Sum.inr j => if hj : j.val < a then
            (usefulBipartite a).Adj (bipartiteFinEquiv a (Sum.inl i))
              (bipartiteFinEquiv a (Sum.inr ⟨j.val, hj⟩)) else False
        | Sum.inr j, Sum.inl i => if hj : j.val < a then
            (usefulBipartite a).Adj (bipartiteFinEquiv a (Sum.inr ⟨j.val, hj⟩))
              (bipartiteFinEquiv a (Sum.inl i)) else True }
  have hclosed : ∀ u ∈ S, ∀ w : Fin a ⊕ Fin b, D.Adj u w → w ∈ S := by
    rintro (i | j) _ (i' | j') h <;> first
      | exact trivial | exact False.elim h | (dsimp only [D] at h; split_ifs at h with hj; exact hj)
  refine ⟨D, ?_, ⟨⟨sinkSetEquiv a b hab, ?_⟩⟩, ?_, hclosed⟩
  · rw [Digraph.isOrientationOf_iff]; refine ⟨?_, ?_⟩
    · rintro (iu | ju) (iv | jv) huv hvu <;> first
        | exact huv
        | (dsimp only [D] at huv hvu; split_ifs at huv hvu
           exact usefulBipartite_isOriented ha huv hvu)
    · ext u v; simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
        completeBipartiteGraph_adj]
      refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hcomp ↦ ?_⟩
      · rcases u with _ | _ <;> rcases v with _ | _ <;> simp [D] at h ⊢
      · refine ⟨by rintro rfl; rcases u with _ | _ <;> simp at hcomp, ?_⟩
        rcases u with i | j <;> rcases v with i' | j'
        · simp at hcomp
        · dsimp only [D]; split_ifs
          <;> [exact usefulBipartite_adj_or_adj (by simp); exact Or.inr trivial]
        · dsimp only [D]; split_ifs
          <;> [exact usefulBipartite_adj_or_adj (by simp); exact Or.inl trivial]
        · simp at hcomp
  · intro x y; rw [Digraph.induce_adj]; rcases x with ⟨i | j, hx⟩ <;> rcases y with ⟨i' | j', hy⟩
    · simp only [D, sinkSetEquiv_inl]
      exact ⟨fun h ↦ absurd (usefulBipartite_parity_ne_of_adj h) (by simp), False.elim⟩
    · simp only [D, sinkSetEquiv_inl, sinkSetEquiv_inr, show j'.val < a from hy, ↓reduceDIte]
    · simp only [D, sinkSetEquiv_inl, sinkSetEquiv_inr, show j.val < a from hx, ↓reduceDIte]
    · simp only [D, sinkSetEquiv_inr]
      exact ⟨fun h ↦ absurd (usefulBipartite_parity_ne_of_adj h) (by simp), False.elim⟩
  · intro v hv hs; let u₀ : Fin a ⊕ Fin b := Sum.inl ⟨0, by omega⟩
    have hvu₀ : D.Adj v u₀ := by
      rcases v with i | j; · exact absurd trivial hv
      have hj : ¬ j.val < a := by simpa [S] using hv
      simp only [D, u₀, hj, ↓reduceDIte]
    have hrt := (Digraph.toSCC_eq_iff.mp (hs.mem_carrier_of_adj rfl hvu₀)).1
    have hmem : ∀ w, ReflTransGen D.Adj u₀ w → w ∈ S := fun w hw ↦ by
      induction hw with | refl => exact trivial | tail _ h ih => exact hclosed _ ih _ h
    exact hv (hmem v hrt)

/-- **Corollary 3.17 (`aneqb`)**: for `3 ≤ a ≤ b` and useful orientation `D` of `K_{a,b}`,
the convergent period at `(b - a) * (a - 1) + a * (a - 2) + 1` is at least `a!`. -/
theorem usefulBipartiteUnequal_factorial_le_convergentPeriod {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b)
    {D : Digraph (Fin a ⊕ Fin b)} (hD : IsUsefulBipartiteUnequal a b D) :
    let _ : Nonempty (Fin a ⊕ Fin b) := ⟨Sum.inl ⟨0, by omega⟩⟩
    a.factorial ≤ D.convergentPeriod ((b - a) * (a - 1) + a * (a - 2) + 1) := by
  classical
  intro inst; let S := usefulBipartiteSinkSet a b; let c := (b - a) * (a - 1) + a * (a - 2) + 1
  obtain ⟨hOri, ⟨φ⟩, hnonsink, hclosed⟩ := hD
  obtain ⟨c₀, hc₀, hT⟩ := D.exists_convergentPeriod_witness c
  rw [← hT, ← sink_restriction_period_eq D c₀ hclosed hnonsink]
  let cU : Fin (2 * a) → ℕ := fun y ↦ D.parallelPeriodicOrbit c₀ 0 (φ.symm y).1
  rw [show (fun x : S ↦ D.parallelPeriodicOrbit c₀ 0 x.1) = cU ∘ φ from by ext x; simp [cU],
    φ.parallelPeriod_eq cU]
  have hsum_U : ∑ y : Fin (2 * a), cU y = ∑ x : S, D.parallelPeriodicOrbit c₀ 0 x.1 :=
    φ.symm.toEquiv.sum_comp (fun x : S ↦ D.parallelPeriodicOrbit c₀ 0 x.1)
  have hdeg_le : ∀ w : Fin a ⊕ Fin b, w ∉ S → D.outDegree w ≤ a := by
    rintro (i | j) hw; · exact absurd trivial hw
    rw [Digraph.outDegree_eq_card_filter]
    have hsub : univ.filter (fun u ↦ D.Adj (Sum.inr j) u) ⊆ univ.image Sum.inl := fun u hu ↦ by
      have hadj := hOri.adj_of_adj (mem_filter.mp hu).2
      rcases u with i | _ <;> [exact mem_image.mpr ⟨i, mem_univ i, rfl⟩; simp at hadj]
    exact (card_le_card hsub).trans (card_image_le.trans (Fintype.card_fin a).le)
  have hcomp_card : #(univ.filter (· ∉ S)) = b - a := by
    rw [← Fintype.card_fin (b - a), ← card_univ]; symm
    refine Finset.card_bij (fun k _ ↦ Sum.inr ⟨a + k.val, Nat.add_lt_of_lt_sub' k.isLt⟩)
      (fun _ _ ↦ by simp [mem_filter, S])
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val (Sum.inr.inj h); dsimp at this; omega))
      fun w hw ↦ ?_
    rcases w with _ | j; · exact absurd trivial (mem_filter.mp hw).2
    have := j.isLt; have hj : a ≤ j.val := by simpa [S] using (mem_filter.mp hw).2
    exact ⟨⟨j.val - a, by omega⟩, mem_univ _, congrArg Sum.inr (Fin.ext (by dsimp; omega))⟩
  have hcomp_sum : ∑ w ∈ univ.filter (· ∉ S), (D.outDegree w - 1) ≤ (b - a) * (a - 1) :=
    (sum_le_sum (g := fun _ ↦ a - 1) fun w hw ↦ by
      have := hdeg_le w (mem_filter.mp hw).2; omega).trans_eq
      (by rw [sum_const, smul_eq_mul, hcomp_card])
  have hcU_sum : a * (a - 2) + 1 ≤ ∑ y : Fin (2 * a), cU y := by
    have := sink_restriction_sum_le D c₀ hnonsink; rw [hsum_U]; dsimp only [S, c] at *; omega
  exact (factorial_le_bipPeriodSeq ha).trans (usefulBipartite_period_ge_of_chip_sum ha hcU_sum)

/-- **Corollary 3.17 (uniform `= Ω(a!)`, `aneqb`)**: over all `1 ≤ a ≤ b` and all useful
orientations `D` of `K_{a,b}`, the convergent period at threshold
`(b - a) * (a - 1) + a * (a - 2) + 1` is uniformly `Ω(a!)` as `a → ∞`. -/
theorem usefulBipartiteUnequal_convergentPeriod_isOmega :
    (fun x : Σ p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2},
        {D : Digraph (Fin p.1.1 ⊕ Fin p.1.2) // IsUsefulBipartiteUnequal p.1.1 p.1.2 D} ↦
      (x.1.1.1.factorial : ℝ)) =O[Filter.comap (fun x ↦ x.1.1.1) Filter.atTop]
    (fun x ↦
      let _ : Nonempty (Fin x.1.1.1 ⊕ Fin x.1.1.2) :=
        ⟨Sum.inl ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one x.1.2.1⟩⟩
      (x.2.1.convergentPeriod
        ((x.1.1.2 - x.1.1.1) * (x.1.1.1 - 1) + x.1.1.1 * (x.1.1.1 - 2) + 1) : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound' ?_; rw [Filter.eventually_comap]
  refine Filter.eventually_atTop.mpr ⟨3, fun n hn x hx ↦ ?_⟩
  have ha3 : 3 ≤ x.1.1.1 := hx.symm ▸ hn; simp only [Real.norm_natCast]
  exact_mod_cast usefulBipartiteUnequal_factorial_le_convergentPeriod ha3 x.1.2.2 x.2.2

end BipartiteUnequal

end Papers.arxiv_2407_15889
