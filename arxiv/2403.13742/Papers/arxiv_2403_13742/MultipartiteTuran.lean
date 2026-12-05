

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Aragão, João Pedro Marciano, Walner
   Mendonça, "Degree conditions for Ramsey goodness of paths", arXiv:2403.13742,
   https://arxiv.org/abs/2403.13742. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.ComponentRoot

/-!
# Balanced and Odd-Multipartite Minimum-Degree Triangle Theorems

This module formalizes Section 5.2 of Aragão–Marciano–Mendonça,
*Degree conditions for Ramsey goodness of paths* (`arXiv:2403.13742`), proving under standard Lean
axioms:

1. **Theorem 5.2 (`\label{thm:r-partite-turan}`, Bollobás–Erdős–Straus 1974)**: Every balanced
   $m$-partite graph $H$ with parts of size $N$ and $\delta(H) > \lfloor m / 2 \rfloor N$
   contains a triangle (`(⊤ : SimpleGraph (Fin 3)) ⊑ H`), proved unconditionally for all
   $m, N \in \mathbb{N}$ via Mantel's bound for even $m$, extremal cross-degree maximization for
   $m = 3$, and the Andrásfai–Erdős–Sós $2 / 5$ odd-girth / bipartition reduction for odd $m \ge 5$.
2. **Corollary 5.3**: The unbalanced odd-multipartite blow-up
   triangle criterion under equation `\label{eq:cond-of-cor}`
   ($|N_H(u)^c \setminus A_i| < k |A_j|$), including:
   - a compiling counterexample and disproof on `Empty` showing that the indexed-tuple formulation
     requires `[Nonempty V]`,
   - the sharp repaired indexed-tuple theorem (`SimpleGraph.exists_triangle_of_odd_multipartite`)
     requiring only `[Nonempty V]` (automatically forcing $1 \le k$ and $1 \le |A_j|$ for all $j$),
   - the unconditional `Finpartition` formulation
     (`SimpleGraph.exists_triangle_of_finpartition_odd_multipartite`), where `#P.parts = 2 * k + 1`
     and `Finpartition.nonempty_of_mem_parts` supply nonemptiness automatically.
3. **Sharpness and intended-domain witnesses**:
   - $C_5$ (`cycleGraph 5`, $m = 5, N = 1, \delta = 2 = \lfloor 5 / 2 \rfloor \cdot 1$) establishing
     sharpness of the strict inequality in Theorem 5.2,
   - a non-complete balanced $5$-partite graph on $10$ vertices ($m = 5, N = 2, \delta = 6 > 4$)
     witnessing the $m = 2 k + 1 \ge 5$ regime of Theorem 5.2,
   - a genuinely unbalanced non-complete $3$-partite graph on $8$ vertices with part sizes $2, 3, 3$
     achieving exact equality $|N_H(u)^c \setminus A_i| = 1 = k \min_j |A_j| - 1$ at every vertex
     and witnessing both forms of Corollary 5.3.

## Main declarations

* `SimpleGraph.exists_triangle_of_balanced_multipartite`: balanced $m$-partite minimum-degree
  triangle theorem (`(m / 2) * N < H.minDegree → (⊤ : SimpleGraph (Fin 3)) ⊑ H`).
* `SimpleGraph.empty_odd_multipartite_counterexample`,
  `SimpleGraph.not_exists_triangle_of_odd_multipartite_without_nonempty`: `Empty` counterexample and
  disproof of the unguarded indexed-tuple odd-multipartite claim without `[Nonempty V]`.
* `SimpleGraph.exists_triangle_of_odd_multipartite`: sharp repaired indexed-tuple odd-multipartite
  blow-up triangle theorem under `[Nonempty V]`.
* `SimpleGraph.exists_triangle_of_finpartition_odd_multipartite`: unconditional `Finpartition`
  odd-multipartite blow-up triangle theorem.
* `SimpleGraph.cycleGraph_five_sharpness_balanced_multipartite`: sharpness of `<` in the balanced
  multipartite triangle theorem on `cycleGraph 5`.
* `SimpleGraph.balanced_five_partite_witness`: non-complete $10$-vertex balanced $5$-partite
  intended-domain witness.
* `SimpleGraph.unbalanced_three_partite_witness`: genuinely unbalanced $(2, 3, 3)$ non-complete
  $3$-partite intended-domain witness on `Fin 8`.

## Source correspondence

Source file: `main.tex`:
* Lines 501–506 (`\label{thm:r-partite-turan}`, Theorem 5.2) —
  `SimpleGraph.exists_triangle_of_balanced_multipartite`,
  `SimpleGraph.cycleGraph_five_sharpness_balanced_multipartite`,
  `SimpleGraph.balanced_five_partite_witness`.
* Lines 511–534 (`\label{cor:r-partite-turan}`, Corollary 5.3, and `\label{eq:cond-of-cor}`) —
  `SimpleGraph.exists_triangle_of_odd_multipartite`,
  `SimpleGraph.exists_triangle_of_finpartition_odd_multipartite`,
  `SimpleGraph.empty_odd_multipartite_counterexample`,
  `SimpleGraph.not_exists_triangle_of_odd_multipartite_without_nonempty`,
  `SimpleGraph.unbalanced_three_partite_witness`.

## Formalization Notes

* **Erratum (Corollary 5.3 / `\label{cor:r-partite-turan}`, `main.tex` lines 511–518)**: Stated for
  an indexed tuple of parts $A_1, \ldots, A_{2k+1}$ without requiring $V(H) \ne \emptyset$ (or
  nonempty parts), the universal quantifier $\forall i, j \in [m], \forall u \in A_i,
  |N_H(u)^c \setminus A_i| < k |A_j|$ holds vacuously when $V(H) = \emptyset$ and every
  $A_i = \emptyset$ (for every $k \in \mathbb{N}$, including $k \ge 1$), while $H$ contains no
  triangle (`empty_odd_multipartite_counterexample`,
  `not_exists_triangle_of_odd_multipartite_without_nonempty`). Adding `[Nonempty V]` repairs the
  indexed-tuple statement (`exists_triangle_of_odd_multipartite`) with no extra assumptions on $k$
  or individual parts, since picking $u_0 \in A_{i_0}$ immediately forces $0 < k |A_j|$ for every
  $j$. In the `Finpartition` formulation (`exists_triangle_of_finpartition_odd_multipartite`), parts
  are nonempty by definition and `#P.parts = 2 * k + 1 ≥ 1`, so no `[Nonempty V]` binder is needed.
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Triangle Containment and Periodic Closed Walks -/

private lemma top_fin_three_isContained_iff {V : Type*} {H : SimpleGraph V} :
    (⊤ : SimpleGraph (Fin 3)) ⊑ H ↔ ∃ u v w : V, H.Adj u v ∧ H.Adj v w ∧ H.Adj u w := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f 0, f 1, f 2,
      f.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1),
      f.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2),
      f.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)⟩
  · rintro ⟨u, v, w, huv, hvw, huw⟩
    let g : Fin 3 → V := fun | 0 => u | 1 => v | 2 => w
    have hinj : Function.Injective g := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp [g] at hab
      all_goals first
        | rfl
        | exact (H.ne_of_adj huv hab).elim
        | exact (H.ne_of_adj huw hab).elim
        | exact (H.ne_of_adj huv.symm hab).elim
        | exact (H.ne_of_adj hvw hab).elim
        | exact (H.ne_of_adj huw.symm hab).elim
        | exact (H.ne_of_adj hvw.symm hab).elim
    refine ⟨⟨⟨g, fun {a b} hab ↦ ?_⟩, hinj⟩⟩
    rw [top_adj] at hab
    fin_cases a <;> fin_cases b <;> dsimp [g]
    all_goals first
      | exact (hab rfl).elim | exact huv | exact huw | exact huv.symm
      | exact hvw | exact huw.symm | exact hvw.symm

private def IsPeriodicWalk {V : Type*} (H : SimpleGraph V) (ℓ : ℕ) (f : ℕ → V) : Prop :=
  0 < ℓ ∧ (∀ r, f (r + ℓ) = f r) ∧ ∀ r, H.Adj (f r) (f (r + 1))

private lemma isPeriodicWalk_of_segment {V : Type*} {H : SimpleGraph V} {d : ℕ} (hd : 0 < d)
    (g₀ : ℕ → V) (hloop : g₀ d = g₀ 0) (hadj : ∀ r < d, H.Adj (g₀ r) (g₀ (r + 1))) :
    IsPeriodicWalk H d (fun r ↦ g₀ (r % d)) := by
  refine ⟨hd, fun r ↦ ?_, fun r ↦ ?_⟩
  · dsimp only
    rw [Nat.add_mod_right]
  · dsimp only
    have hlt : r % d < d := Nat.mod_lt r hd
    have hmod : (r + 1) % d = (r % d + 1) % d := by
      conv_lhs => rw [← Nat.div_add_mod r d]
      rw [add_assoc, Nat.mul_add_mod]
    rw [hmod]
    rcases lt_or_eq_of_le (by omega : r % d + 1 ≤ d) with hlt' | heq
    · rw [Nat.mod_eq_of_lt hlt']
      exact hadj (r % d) hlt
    · have h2 : g₀ ((r % d + 1) % d) = g₀ (r % d + 1) := by
        rw [heq, Nat.mod_self, ← hloop]
      rw [h2]
      exact hadj (r % d) hlt

private lemma isPeriodicWalk_of_closed_walk {V : Type*} {H : SimpleGraph V} {u : V}
    (p : H.Walk u u) (hpos : 0 < p.length) :
    IsPeriodicWalk H p.length (fun r ↦ p.getVert (r % p.length)) :=
  isPeriodicWalk_of_segment hpos p.getVert
    (p.getVert_length.trans p.getVert_zero.symm) fun _ hr ↦ p.adj_getVert_succ hr

private lemma isPeriodicWalk_chord {V : Type*} {H : SimpleGraph V} {ℓ : ℕ} {f : ℕ → V}
    (hf : IsPeriodicWalk H ℓ f) {x : V} {s d : ℕ}
    (hxs : H.Adj x (f s)) (hxd : H.Adj x (f (s + d))) :
    ∃ g : ℕ → V, IsPeriodicWalk H (d + 2) g := by
  classical
  let g₀ : ℕ → V := fun | 0 => x | t + 1 => if t ≤ d then f (s + t) else x
  refine ⟨fun r ↦ g₀ (r % (d + 2)), isPeriodicWalk_of_segment (by omega) g₀ ?_ ?_⟩
  · change (if d + 1 ≤ d then f (s + (d + 1)) else x) = x
    split_ifs with h
    · omega
    · rfl
  · intro r hr
    cases r with
    | zero =>
      change H.Adj x (if 0 ≤ d then f (s + 0) else x)
      split_ifs with h
      · rw [Nat.add_zero]; exact hxs
      · omega
    | succ t =>
      change H.Adj (if t ≤ d then f (s + t) else x) (if t + 1 ≤ d then f (s + (t + 1)) else x)
      rcases lt_or_eq_of_le (by omega : t ≤ d) with htd | rfl
      · split_ifs with h1 h2
        · rw [← Nat.add_assoc]; exact hf.2.2 (s + t)
        all_goals omega
      · split_ifs with h1 h2
        · omega
        · exact hxd.symm
        all_goals omega

private lemma exists_three_lt_of_three_le_card {S : Finset ℕ} (hS : 3 ≤ #S) :
    ∃ i₁ ∈ S, ∃ i₂ ∈ S, ∃ i₃ ∈ S, i₁ < i₂ ∧ i₂ < i₃ := by
  have hne₁ : S.Nonempty := card_pos.mp (by omega)
  let i₁ := S.min' hne₁
  have hi₁ : i₁ ∈ S := S.min'_mem hne₁
  have hcard₂ : 2 ≤ #(S.erase i₁) := by have := card_erase_add_one hi₁; omega
  have hne₂ : (S.erase i₁).Nonempty := card_pos.mp (by omega)
  let i₂ := (S.erase i₁).min' hne₂
  have hi₂_mem : i₂ ∈ S.erase i₁ := (S.erase i₁).min'_mem hne₂
  have hi₂ : i₂ ∈ S := mem_of_mem_erase hi₂_mem
  have hlt₁₂ : i₁ < i₂ := lt_of_le_of_ne (S.min'_le i₂ hi₂) (mem_erase.mp hi₂_mem).1.symm
  have hcard₃ : 1 ≤ #((S.erase i₁).erase i₂) := by have := card_erase_add_one hi₂_mem; omega
  have hne₃ : ((S.erase i₁).erase i₂).Nonempty := card_pos.mp (by omega)
  let i₃ := ((S.erase i₁).erase i₂).min' hne₃
  have hi₃_mem : i₃ ∈ (S.erase i₁).erase i₂ := ((S.erase i₁).erase i₂).min'_mem hne₃
  have hi₃_S₂ : i₃ ∈ S.erase i₁ := mem_of_mem_erase hi₃_mem
  exact ⟨i₁, hi₁, i₂, hi₂, i₃, mem_of_mem_erase hi₃_S₂, hlt₁₂,
    lt_of_le_of_ne ((S.erase i₁).min'_le i₃ hi₃_S₂) (mem_erase.mp hi₃_mem).1.symm⟩

/-! ### 2. Andrásfai–Erdős–Sós Odd-Walk Elimination and Bipartition -/

/-- A finite triangle-free graph satisfying `2 * Fintype.card V < 5 * H.minDegree` contains no
closed walk of odd length. -/
private lemma no_odd_closed_walk_of_triangleFree {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (htri : ∀ a b c : V, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj a c))
    (hdeg5 : 2 * Fintype.card V < 5 * H.minDegree)
    (u : V) (p : H.Walk u u) : ¬ Odd p.length := by
  classical
  intro hodd_p
  have hex : ∃ n : ℕ, Odd n ∧ ∃ f : ℕ → V, IsPeriodicWalk H n f := by
    have hpos : 0 < p.length := by
      rcases p.length.eq_zero_or_pos with h0 | hpos
      · exact (Nat.not_odd_zero (h0 ▸ hodd_p)).elim
      · exact hpos
    exact ⟨p.length, hodd_p, _, isPeriodicWalk_of_closed_walk p hpos⟩
  let ℓ : ℕ := Nat.find hex
  have hspec : Odd ℓ ∧ ∃ f : ℕ → V, IsPeriodicWalk H ℓ f := Nat.find_spec hex
  obtain ⟨hodd, f, hf⟩ := hspec
  have hmin : ∀ m < ℓ, Odd m → ¬ ∃ g : ℕ → V, IsPeriodicWalk H m g := by
    intro m hm hodd_m hg
    exact Nat.find_min hex hm ⟨hodd_m, hg⟩
  have hℓ_ne1 : ℓ ≠ 1 := fun h1 ↦ by
    have h0 := hf.2.1 0; rw [zero_add, h1] at h0
    exact H.ne_of_adj (hf.2.2 0) h0.symm
  have hℓ_ne3 : ℓ ≠ 3 := fun h3 ↦ by
    have h0 := hf.2.1 0; rw [zero_add, h3] at h0
    exact htri (f 0) (f 1) (f 2) ⟨hf.2.2 0, hf.2.2 1, (h0 ▸ hf.2.2 2).symm⟩
  have h5le : 5 ≤ ℓ := by have := Nat.odd_iff.mp hodd; omega
  have hchord_forbid : ∀ (x : V) (s d : ℕ), H.Adj x (f s) → H.Adj x (f (s + d)) →
      d ≠ 1 ∧ ¬ (Odd d ∧ d + 2 < ℓ) := by
    intro x s d hxs hxd
    refine ⟨fun h ↦ by subst h; exact htri x (f s) (f (s + 1)) ⟨hxs, hf.2.2 s, hxd⟩, ?_⟩
    rintro ⟨⟨t, rfl⟩, hlt⟩
    exact hmin _ hlt ⟨t + 1, by omega⟩ (isPeriodicWalk_chord hf hxs hxd)
  have hcount_le : ∀ x : V, #((range ℓ).filter (fun i ↦ H.Adj x (f i))) ≤ 2 := by
    intro x
    by_contra! h3
    obtain ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, h12, h23⟩ := exists_three_lt_of_three_le_card h3
    rw [mem_filter, mem_range] at hi₁ hi₂ hi₃
    have hi₁_per : H.Adj x (f (i₁ + ℓ)) := by rw [hf.2.1 i₁]; exact hi₁.2
    let d₁ := i₂ - i₁; let d₂ := i₃ - i₂; let d₃ := i₁ + ℓ - i₃
    have hd1 : H.Adj x (f (i₁ + d₁)) := by rw [show i₁ + d₁ = i₂ by omega]; exact hi₂.2
    have hd2 : H.Adj x (f (i₂ + d₂)) := by rw [show i₂ + d₂ = i₃ by omega]; exact hi₃.2
    have hd3 : H.Adj x (f (i₃ + d₃)) := by rw [show i₃ + d₃ = i₁ + ℓ by omega]; exact hi₁_per
    obtain ⟨hne1, hno1⟩ := hchord_forbid x i₁ d₁ hi₁.2 hd1
    obtain ⟨hne2, hno2⟩ := hchord_forbid x i₂ d₂ hi₂.2 hd2
    obtain ⟨hne3, hno3⟩ := hchord_forbid x i₃ d₃ hi₃.2 hd3
    have hodd_or : Odd d₁ ∨ Odd d₂ ∨ Odd d₃ := by simp only [Nat.odd_iff] at hodd ⊢; omega
    rcases hodd_or with ho1 | ho2 | ho3
    · exact hno1 ⟨ho1, by omega⟩
    · exact hno2 ⟨ho2, by omega⟩
    · exact hno3 ⟨ho3, by omega⟩
  have hsum_deg : ℓ * H.minDegree ≤ ∑ i ∈ range ℓ, H.degree (f i) :=
    (by rw [sum_const, card_range, smul_eq_mul] : ℓ * H.minDegree = ∑ _ ∈ range ℓ, H.minDegree) ▸
      sum_le_sum fun i _ ↦ H.minDegree_le_degree (f i)
  have hdouble : (∑ i ∈ range ℓ, H.degree (f i)) =
      ∑ x : V, #((range ℓ).filter (fun i ↦ H.Adj x (f i))) := by
    calc
      (∑ i ∈ range ℓ, H.degree (f i)) =
          ∑ i ∈ range ℓ, ∑ x : V, if H.Adj (f i) x then 1 else 0 := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [← card_neighborFinset_eq_degree, ← card_filter]
        congr 1; ext x; simp
      _ = ∑ x : V, ∑ i ∈ range ℓ, if H.Adj (f i) x then 1 else 0 := sum_comm
      _ = ∑ x : V, #((range ℓ).filter (fun i ↦ H.Adj x (f i))) := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [card_filter]
        exact sum_congr rfl fun _ _ ↦ by simp only [adj_comm]
  have hsum_upper : (∑ x : V, #((range ℓ).filter (fun i ↦ H.Adj x (f i)))) ≤ 2 * Fintype.card V :=
    (sum_le_sum fun x _ ↦ hcount_le x).trans_eq
      (by rw [sum_const, card_univ, smul_eq_mul, mul_comm])
  have h5deg : 5 * H.minDegree ≤ ℓ * H.minDegree := Nat.mul_le_mul_right H.minDegree h5le
  omega

/-- A finite graph with no odd closed walks admits a partition of `Finset.univ` into two disjoint
finsets `B₀, B₁` across which all edges go. -/
private lemma exists_bipartition_of_no_odd_closed_walk {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (hnoodd : ∀ (u : V) (p : H.Walk u u), ¬ Odd p.length) :
    ∃ B₀ B₁ : Finset V,
      Disjoint B₀ B₁ ∧ B₀ ∪ B₁ = Finset.univ ∧
      (∀ u ∈ B₀, ∀ v, H.Adj u v → v ∈ B₁) ∧
      (∀ u ∈ B₁, ∀ v, H.Adj u v → v ∈ B₀) := by
  classical
  let B₀ : Finset V := Finset.univ.filter fun v ↦ Even (H.componentPath v).length
  let B₁ : Finset V := Finset.univ.filter fun v ↦ ¬ Even (H.componentPath v).length
  have hparity : ∀ {u v : V}, H.Adj u v →
      (Even (H.componentPath u).length ↔ ¬ Even (H.componentPath v).length) := by
    intro u v huv
    have hroot : H.componentRoot u = H.componentRoot v :=
      H.componentRoot_eq_componentRoot_iff.mpr huv.reachable
    let wu : H.Walk (H.componentRoot u) u := H.componentPath u
    let wv : H.Walk (H.componentRoot u) v := (H.componentPath v).copy hroot.symm rfl
    let q : H.Walk (H.componentRoot u) (H.componentRoot u) :=
      wu.append (Walk.cons huv wv.reverse)
    have hlen : q.length = (H.componentPath u).length + ((H.componentPath v).length + 1) := by
      simp [q, wu, wv]
    have hnot_odd : ¬ Odd q.length := hnoodd (H.componentRoot u) q
    rw [hlen, Nat.odd_iff] at hnot_odd
    simp only [Nat.even_iff]
    omega
  have hdisjB : Disjoint B₀ B₁ :=
    Finset.disjoint_left.mpr fun _ hx₀ hx₁ ↦ (mem_filter.mp hx₁).2 (mem_filter.mp hx₀).2
  refine ⟨B₀, B₁, hdisjB, filter_union_filter_not_eq _ _, ?_, ?_⟩
  · intro u hu v huv
    simp only [B₀, B₁, mem_filter, mem_univ, true_and] at hu ⊢
    exact (hparity huv).mp hu
  · intro u hu v huv
    simp only [B₀, B₁, mem_filter, mem_univ, true_and] at hu ⊢
    exact not_not.mp ((hparity huv).not.mp hu)

/-! ### 3. Case Helpers for Balanced Multipartite Graphs -/

private lemma exists_third_fin3 {i j : Fin 3} (hij : i ≠ j) :
    ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
  revert i j hij
  decide

private lemma balanced_three_partite_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {N : ℕ} (hN : 1 ≤ N)
    (P : Fin 3 → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hcov : Finset.univ.biUnion P = Finset.univ)
    (hbal : ∀ i, #(P i) = N)
    (hpart : ∀ i, ∀ u ∈ P i, ∀ v ∈ P i, ¬ H.Adj u v)
    (hdeg : N < H.minDegree)
    (htri : ∀ a b c : V, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj a c)) : False := by
  have hdeg_split : ∀ (a b c : Fin 3), b ≠ a → c ≠ a → b ≠ c →
      (Finset.univ : Finset (Fin 3)) = {a, b, c} →
      ∀ x ∈ P a, H.degree x = #(H.neighborFinset x ∩ P b) + #(H.neighborFinset x ∩ P c) := by
    intro a b c hba hca hbc huniv x hx
    have hunion : H.neighborFinset x = Finset.univ.biUnion fun r ↦ H.neighborFinset x ∩ P r := by
      ext y; simp only [mem_biUnion, mem_inter]
      refine ⟨fun hy ↦ ?_, fun ⟨_, _, hy, _⟩ ↦ hy⟩
      have hy_univ : y ∈ Finset.univ.biUnion P := by rw [hcov]; exact mem_univ y
      obtain ⟨r, hr, hyr⟩ := mem_biUnion.mp hy_univ
      exact ⟨r, hr, hy, hyr⟩
    have hcard_sum : H.degree x = ∑ r : Fin 3, #(H.neighborFinset x ∩ P r) := by
      rw [← card_neighborFinset_eq_degree]; conv_lhs => rw [hunion]
      exact card_biUnion fun r _ s _ hrs ↦ (hdisj hrs).mono inter_subset_right inter_subset_right
    have ha_empty : H.neighborFinset x ∩ P a = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
      rw [mem_inter, mem_neighborFinset] at hy; exact hpart a x hx y hy.2 hy.1
    rw [hcard_sum, huniv, sum_insert (by simp [hba.symm, hca.symm]),
      sum_insert (by simp [hbc]), sum_singleton, ha_empty, card_empty, zero_add]
  obtain ⟨u_init, hu_init⟩ : (P 0).Nonempty := card_pos.mp (by rw [hbal 0]; omega)
  let S : Finset (Fin 3 × Fin 3 × V) := Finset.univ.filter fun q ↦ q.2.2 ∈ P q.1 ∧ q.1 ≠ q.2.1
  have hS_ne : S.Nonempty :=
    ⟨(0, 1, u_init), mem_filter.mpr ⟨mem_univ _, hu_init, (by decide : (0 : Fin 3) ≠ 1)⟩⟩
  obtain ⟨⟨i₀, j₀, u₀⟩, hmem₀, hmax₀⟩ := S.exists_max_image
    (fun q ↦ #(H.neighborFinset q.2.2 ∩ P q.2.1)) hS_ne
  obtain ⟨-, hu₀, hij₀⟩ := mem_filter.mp hmem₀
  set M : ℕ := #(H.neighborFinset u₀ ∩ P j₀)
  have hmax : ∀ i j : Fin 3, i ≠ j → ∀ u ∈ P i, #(H.neighborFinset u ∩ P j) ≤ M :=
    fun i j hij u hu ↦ hmax₀ (i, j, u) (mem_filter.mpr ⟨mem_univ _, hu, hij⟩)
  have hM_le : M ≤ N := (card_le_card inter_subset_right).trans_eq (hbal j₀)
  obtain ⟨k₀, hk₀i₀, hk₀j₀, huniv₀⟩ := exists_third_fin3 hij₀
  have hdeg_u₀ := hdeg_split i₀ j₀ k₀ hij₀.symm hk₀i₀ hk₀j₀.symm huniv₀ u₀ hu₀
  have hmin_u₀ : N + 1 ≤ H.degree u₀ := Nat.succ_le_of_lt (hdeg.trans_le (H.minDegree_le_degree u₀))
  obtain ⟨w, hw_inter⟩ := card_pos.mp (by omega : 0 < #(H.neighborFinset u₀ ∩ P k₀))
  rw [mem_inter, mem_neighborFinset] at hw_inter
  obtain ⟨hu₀w, hw⟩ := hw_inter
  have huniv_w : (Finset.univ : Finset (Fin 3)) = {k₀, i₀, j₀} := by
    ext r; have := Finset.ext_iff.mp huniv₀ r
    simp only [mem_insert, mem_singleton] at this ⊢; tauto
  have hdeg_w := hdeg_split k₀ i₀ j₀ hk₀i₀.symm hk₀j₀.symm hij₀ huniv_w w hw
  have hwi₀ : #(H.neighborFinset w ∩ P i₀) ≤ M := hmax k₀ i₀ hk₀i₀ w hw
  have hdisj_wj₀ : Disjoint (H.neighborFinset w ∩ P j₀) (H.neighborFinset u₀ ∩ P j₀) :=
    Finset.disjoint_left.mpr fun z hzw hzu₀ ↦ by
      rw [mem_inter, mem_neighborFinset] at hzw hzu₀; exact htri u₀ w z ⟨hu₀w, hzw.1, hzu₀.1⟩
  have hwj₀ : #(H.neighborFinset w ∩ P j₀) + M ≤ N := by
    rw [← card_union_of_disjoint hdisj_wj₀, ← hbal j₀]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have hmin_w : N + 1 ≤ H.degree w := Nat.succ_le_of_lt (hdeg.trans_le (H.minDegree_le_degree w))
  omega

private lemma balanced_odd_ge_five_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {k N : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N)
    (P : Fin (2 * k + 1) → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hcov : Finset.univ.biUnion P = Finset.univ)
    (hbal : ∀ i, #(P i) = N)
    (hpart : ∀ i, ∀ u ∈ P i, ∀ v ∈ P i, ¬ H.Adj u v)
    (hcardV : Fintype.card V = (2 * k + 1) * N)
    (hdeg : k * N < H.minDegree)
    (htri : ∀ a b c : V, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj a c)) : False := by
  have hdeg_le : k * N + 1 ≤ H.minDegree := Nat.succ_le_of_lt hdeg
  have hdeg5 : 2 * Fintype.card V < 5 * H.minDegree := by rw [hcardV]; nlinarith
  obtain ⟨B₀, B₁, hdisjB, hunionB, hadj₀, hadj₁⟩ :=
    exists_bipartition_of_no_odd_closed_walk H (no_odd_closed_walk_of_triangleFree H htri hdeg5)
  have hcardB : #B₀ + #B₁ = (2 * k + 1) * N := by
    rw [← card_union_of_disjoint hdisjB, hunionB, card_univ, hcardV]
  let a : Fin (2 * k + 1) → ℕ := fun i ↦ #(P i ∩ B₀)
  let b : Fin (2 * k + 1) → ℕ := fun i ↦ #(P i ∩ B₁)
  have hab : ∀ i, a i + b i = N := fun i ↦ by
    dsimp only [a, b]
    rw [← card_union_of_disjoint (hdisjB.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, hunionB, inter_univ, hbal i]
  have hsum_a : ∑ i, a i = #B₀ := by
    have hB₀_eq : B₀ = Finset.univ.biUnion fun i ↦ P i ∩ B₀ := by
      rw [← biUnion_inter, hcov, univ_inter]
    conv_rhs => rw [hB₀_eq, card_biUnion
      (fun i _ j _ hij ↦ (hdisj hij).mono inter_subset_left inter_subset_left)]
  have hbound_side : ∀ (U W : Finset V), (∀ u ∈ U, ∀ v, H.Adj u v → v ∈ W) →
      ∀ i, 0 < #(P i ∩ U) → k * N + 1 + #(P i ∩ W) ≤ #W := by
    intro U W hadjUW i hpos
    obtain ⟨u, hu⟩ := card_pos.mp hpos; rw [mem_inter] at hu
    have hdisj_u : Disjoint (H.neighborFinset u) (P i ∩ W) :=
      Finset.disjoint_left.mpr fun v hvu hvP ↦
        hpart i u hu.1 v (mem_inter.mp hvP).1 ((H.mem_neighborFinset u v).mp hvu)
    have hsub_u : H.neighborFinset u ∪ (P i ∩ W) ⊆ W :=
      union_subset (fun v hv ↦ hadjUW u hu.2 v ((H.mem_neighborFinset u v).mp hv))
        inter_subset_right
    have hle := card_le_card hsub_u
    rw [card_union_of_disjoint hdisj_u, card_neighborFinset_eq_degree] at hle
    have hdu : k * N + 1 ≤ H.degree u := hdeg_le.trans (H.minDegree_le_degree u)
    omega
  have hpure : ∀ i, b i = 0 ∨ a i = 0 := by
    intro i; by_contra! hboth
    have h1 := hbound_side B₀ B₁ hadj₀ i (Nat.pos_of_ne_zero hboth.2)
    have h2 := hbound_side B₁ B₀ hadj₁ i (Nat.pos_of_ne_zero hboth.1)
    have hi := hab i
    dsimp only [a, b] at hi; nlinarith
  let S₀ : Finset (Fin (2 * k + 1)) := Finset.univ.filter fun i ↦ b i = 0
  set s : ℕ := #S₀
  have hs_le : s ≤ 2 * k + 1 := (card_le_card (subset_univ S₀)).trans_eq (by simp)
  have hB₀_eq_mul : #B₀ = s * N := by
    rw [← hsum_a, ← sum_filter_add_sum_filter_not Finset.univ (fun i ↦ b i = 0)]
    have h1 : ∑ i ∈ S₀, a i = s * N := by
      refine (sum_congr rfl (g := fun _ ↦ N) fun i hi ↦ ?_).trans (by rw [sum_const, smul_eq_mul])
      have := (mem_filter.mp hi).2; have := hab i; omega
    have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ b i = 0), a i = 0 :=
      sum_eq_zero fun i hi ↦ (hpure i).resolve_left (mem_filter.mp hi).2
    change (∑ i ∈ S₀, a i) + ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ b i = 0), a i = s * N
    rw [h1, h2, add_zero]
  rcases le_or_gt (k + 1) s with hks | hsk
  · have hB₀_lb : (k + 1) * N ≤ #B₀ := hB₀_eq_mul ▸ Nat.mul_le_mul_right N hks
    obtain ⟨u, hu⟩ : B₀.Nonempty := card_pos.mp (by nlinarith)
    have hdu : H.degree u ≤ #B₁ := by
      rw [← card_neighborFinset_eq_degree]
      exact card_le_card fun v hv ↦ hadj₀ u hu v ((H.mem_neighborFinset u v).mp hv)
    have hmin_u : k * N + 1 ≤ H.degree u := hdeg_le.trans (H.minDegree_le_degree u)
    nlinarith
  · have hB₀_ub : #B₀ ≤ k * N := hB₀_eq_mul ▸ Nat.mul_le_mul_right N (by omega)
    obtain ⟨v, hv⟩ : B₁.Nonempty := card_pos.mp (by nlinarith)
    have hdv : H.degree v ≤ #B₀ := by
      rw [← card_neighborFinset_eq_degree]
      exact card_le_card fun u hu ↦ hadj₁ v hv u ((H.mem_neighborFinset v u).mp hu)
    have hmin_v : k * N + 1 ≤ H.degree v := hdeg_le.trans (H.minDegree_le_degree v)
    nlinarith

/-! ### 4. Balanced Multipartite Minimum-Degree Triangle Theorem -/

/-- Every finite balanced `m`-partite graph `H` whose `m` pairwise-disjoint independent parts each
have cardinality `N` and whose minimum degree satisfies `(m / 2) * N < H.minDegree` contains a
triangle (`(⊤ : SimpleGraph (Fin 3)) ⊑ H`). -/
theorem exists_triangle_of_balanced_multipartite {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {m N : ℕ} (P : Fin m → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hcov : ∀ v : V, ∃ i, v ∈ P i)
    (hbal : ∀ i, #(P i) = N)
    (hpart : ∀ i, ∀ u ∈ P i, ∀ v ∈ P i, ¬ H.Adj u v)
    (hdeg : (m / 2) * N < H.minDegree) :
    (⊤ : SimpleGraph (Fin 3)) ⊑ H := by
  classical
  have hbiUnion : Finset.univ.biUnion P = Finset.univ := by
    ext v
    simp only [mem_biUnion, mem_univ, true_and, iff_true]
    exact hcov v
  have hcardV : Fintype.card V = m * N := by
    rw [← card_univ, ← hbiUnion, card_biUnion (fun i _ j _ hij ↦ hdisj hij)]
    simp [hbal]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by simpa using hcardV)
    simp at hdeg
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by simpa using hcardV)
    simp at hdeg
  by_contra hnot
  have htri : ∀ a b c : V, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj a c) := by
    intro a b c h
    exact hnot (top_fin_three_isContained_iff.mpr ⟨a, b, c, h⟩)
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk_pos : 1 ≤ k := by omega
    have hdiv : (k + k) / 2 = k := by omega
    rw [hdiv] at hdeg
    have hmin_le : k * N + 1 ≤ H.minDegree := Nat.succ_le_of_lt hdeg
    have hV_pos : 0 < Fintype.card V := by
      rw [hcardV]
      nlinarith
    have : Nonempty V := Fintype.card_pos_iff.mp hV_pos
    let u : V := Classical.arbitrary V
    have hdu : k * N + 1 ≤ H.degree u := hmin_le.trans (H.minDegree_le_degree u)
    obtain ⟨v, hv⟩ : (H.neighborFinset u).Nonempty := by
      rw [← card_pos, card_neighborFinset_eq_degree]
      omega
    have huv : H.Adj u v := by rwa [mem_neighborFinset] at hv
    have hdv : k * N + 1 ≤ H.degree v := hmin_le.trans (H.minDegree_le_degree v)
    have hdisj_uv : Disjoint (H.neighborFinset u) (H.neighborFinset v) := by
      rw [Finset.disjoint_left]
      intro w hwu hwv
      rw [mem_neighborFinset] at hwu hwv
      exact htri u v w ⟨huv, hwv, hwu⟩
    have hunion_le : #(H.neighborFinset u ∪ H.neighborFinset v) ≤ Fintype.card V :=
      (card_le_card (subset_univ _)).trans_eq card_univ
    rw [card_union_of_disjoint hdisj_uv, card_neighborFinset_eq_degree,
      card_neighborFinset_eq_degree, hcardV] at hunion_le
    nlinarith
  · rcases k with _ | _ | k'
    · obtain ⟨u, hu⟩ : (P 0).Nonempty := card_pos.mp (by rw [hbal 0]; omega)
      have hdu0 : H.degree u = 0 := by
        rw [← card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
        intro v hv
        rw [mem_neighborFinset] at hv
        obtain ⟨i, hvi⟩ := hcov v
        fin_cases i
        exact hpart 0 u hu v hvi hv
      have hmin_u := H.minDegree_le_degree u
      omega
    · have hdiv : (2 * 1 + 1) / 2 = 1 := by omega
      rw [hdiv, one_mul] at hdeg
      exact balanced_three_partite_contradiction H hN_pos P hdisj hbiUnion hbal hpart hdeg htri
    · have hdiv : (2 * (k' + 2) + 1) / 2 = k' + 2 := by omega
      rw [hdiv] at hdeg
      exact balanced_odd_ge_five_contradiction H (by omega) hN_pos P hdisj hbiUnion hbal hpart
        hcardV hdeg htri

/-! ### 5. Unbalanced Odd-Multipartite Blow-Up Corollary and Empty-Graph Erratum -/

/-- On the empty vertex type `Empty`, for every `k : ℕ`, the empty `(2 * k + 1)`-tuple of parts is
pairwise disjoint, covers `Finset.univ`, has independent parts in `⊥`, and vacuously satisfies the
strict non-neighbor bound `#((Finset.univ \ H.neighborFinset u) \ A i) < k * #(A j)` for every
`u ∈ A i`, while `⊥ : SimpleGraph Empty` contains no triangle. -/
theorem empty_odd_multipartite_counterexample (k : ℕ) :
    let H : SimpleGraph Empty := ⊥
    let A : Fin (2 * k + 1) → Finset Empty := fun _ ↦ ∅
    (Pairwise fun i j ↦ Disjoint (A i) (A j)) ∧
      Finset.univ.biUnion A = Finset.univ ∧
      (∀ i, ∀ u ∈ A i, ∀ v ∈ A i, ¬ H.Adj u v) ∧
      (∀ i j, ∀ u ∈ A i, #((Finset.univ \ H.neighborFinset u) \ A i) < k * #(A j)) ∧
      ¬ (⊤ : SimpleGraph (Fin 3)) ⊑ H := by
  dsimp only
  refine ⟨fun _ _ _ ↦ disjoint_empty_left _, ?_, ?_, ?_, ?_⟩
  · ext x; exact x.elim
  · intro _ u; exact u.elim
  · intro _ _ u; exact u.elim
  · rintro ⟨f⟩; exact (f 0).elim

/-- Without `[Nonempty V]`, an indexed `(2 * k + 1)`-partite graph satisfying
`#((Finset.univ \ H.neighborFinset u) \ A i) < k * #(A j)` for all `i, j` and `u ∈ A i` need not
contain a triangle, for any `k : ℕ`. -/
theorem not_exists_triangle_of_odd_multipartite_without_nonempty (k : ℕ) :
    ¬ (∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
        (A : Fin (2 * k + 1) → Finset V),
        (Pairwise fun i j ↦ Disjoint (A i) (A j)) →
        Finset.univ.biUnion A = Finset.univ →
        (∀ i, ∀ u ∈ A i, ∀ v ∈ A i, ¬ H.Adj u v) →
        (∀ i j, ∀ u ∈ A i, #((Finset.univ \ H.neighborFinset u) \ A i) < k * #(A j)) →
        (⊤ : SimpleGraph (Fin 3)) ⊑ H) := by
  intro h
  obtain ⟨hdisj, hcov, hpart, hcond, hno⟩ := empty_odd_multipartite_counterexample k
  exact hno (h (⊥ : SimpleGraph Empty) (fun _ ↦ ∅) hdisj hcov hpart hcond)

private lemma odd_blowup_weighted_adj_ge {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {k : ℕ} (A : Fin (2 * k + 1) → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hcov : Finset.univ.biUnion A = Finset.univ)
    (hcond : ∀ i j, ∀ u ∈ A i, #((Finset.univ \ H.neighborFinset u) \ A i) < k * #(A j))
    (hA_pos : ∀ j, 0 < #(A j)) (i : Fin (2 * k + 1)) {u : V} (hu : u ∈ A i) :
    k * (∏ j : Fin (2 * k + 1), #(A j)) + 1 ≤
      ∑ j ∈ Finset.univ.erase i,
        #((A j).filter (H.Adj u)) * ∏ r ∈ Finset.univ.erase j, #(A r) := by
  let w : Fin (2 * k + 1) → ℕ := fun j ↦ ∏ r ∈ Finset.univ.erase j, #(A r)
  let N : ℕ := ∏ j : Fin (2 * k + 1), #(A j)
  have hN_pos : 0 < N := Finset.prod_induction _ (0 < ·) (fun _ _ ha hb ↦ Nat.mul_pos ha hb)
    Nat.zero_lt_one fun j _ ↦ hA_pos j
  have hw_mul : ∀ j : Fin (2 * k + 1), #(A j) * w j = N := fun j ↦
    mul_prod_erase Finset.univ (fun r ↦ #(A r)) (mem_univ j)
  obtain ⟨j_min, -, hj_min⟩ := Finset.univ.exists_min_image (fun j ↦ #(A j)) Finset.univ_nonempty
  have hmin_pos : 0 < #(A j_min) := hA_pos j_min
  have hsum_compl :
      (∑ j ∈ Finset.univ.erase i, #((A j).filter (H.Adj u)) * w j) +
          (∑ j ∈ Finset.univ.erase i, #((A j).filter (fun v ↦ ¬ H.Adj u v)) * w j) =
        2 * k * N := by
    rw [← sum_add_distrib]
    calc
      (∑ j ∈ Finset.univ.erase i,
          (#((A j).filter (H.Adj u)) * w j + #((A j).filter (fun v ↦ ¬ H.Adj u v)) * w j)) =
          ∑ _ ∈ Finset.univ.erase i, N := sum_congr rfl fun j _ ↦ by
        rw [← add_mul, card_filter_add_card_filter_not, hw_mul j]
      _ = 2 * k * N := by
        rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
          Nat.add_sub_cancel, smul_eq_mul]
  have hnonadj_eq :
      (∑ j ∈ Finset.univ.erase i, #((A j).filter (fun v ↦ ¬ H.Adj u v))) =
        #((Finset.univ \ H.neighborFinset u) \ A i) := by
    rw [← card_biUnion
      (fun j _ j' _ hjj' ↦ (hdisj hjj').mono (filter_subset _ _) (filter_subset _ _))]
    congr 1; ext v
    simp only [mem_biUnion, mem_erase, mem_univ, and_true, mem_filter, mem_sdiff,
      mem_neighborFinset]
    constructor
    · rintro ⟨j, hji, hvj, hnadj⟩
      exact ⟨⟨trivial, hnadj⟩, Finset.disjoint_left.mp (hdisj hji) hvj⟩
    · rintro ⟨⟨-, hnadj⟩, hnot_i⟩
      have hv_univ : v ∈ Finset.univ.biUnion A := by rw [hcov]; exact mem_univ v
      obtain ⟨j, -, hvj⟩ := mem_biUnion.mp hv_univ
      exact ⟨j, fun hji ↦ hnot_i (hji ▸ hvj), hvj, hnadj⟩
  have hmul_lt :
      #(A j_min) * (∑ j ∈ Finset.univ.erase i, #((A j).filter (fun v ↦ ¬ H.Adj u v)) * w j) <
        #(A j_min) * (k * N) := by
    calc
      #(A j_min) * (∑ j ∈ Finset.univ.erase i, #((A j).filter (fun v ↦ ¬ H.Adj u v)) * w j) =
          ∑ j ∈ Finset.univ.erase i,
            #((A j).filter (fun v ↦ ¬ H.Adj u v)) * (#(A j_min) * w j) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ ↦ Nat.mul_left_comm _ _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, #((A j).filter (fun v ↦ ¬ H.Adj u v)) * N :=
        sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ <|
          (Nat.mul_le_mul_right (w j) (hj_min j (mem_univ j))).trans_eq (hw_mul j)
      _ = #((Finset.univ \ H.neighborFinset u) \ A i) * N := by rw [← sum_mul, hnonadj_eq]
      _ < (k * #(A j_min)) * N := Nat.mul_lt_mul_of_pos_right (hcond i j_min u hu) hN_pos
      _ = #(A j_min) * (k * N) := by rw [← Nat.mul_assoc, Nat.mul_comm k, Nat.mul_assoc]
  have hcompl_lt := Nat.lt_of_mul_lt_mul_left hmul_lt
  change k * N + 1 ≤ ∑ j ∈ Finset.univ.erase i, #((A j).filter (H.Adj u)) * w j
  nlinarith

/-- Every nonempty finite `(2 * k + 1)`-partite graph `H` whose pairwise-disjoint independent parts
`A : Fin (2 * k + 1) → Finset V` cover `Finset.univ` and satisfy
`#((Finset.univ \ H.neighborFinset u) \ A i) < k * #(A j)` for all `i, j` and `u ∈ A i` contains a
triangle (`(⊤ : SimpleGraph (Fin 3)) ⊑ H`). -/
theorem exists_triangle_of_odd_multipartite {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {k : ℕ} (A : Fin (2 * k + 1) → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hcov : Finset.univ.biUnion A = Finset.univ)
    (hpart : ∀ i, ∀ u ∈ A i, ∀ v ∈ A i, ¬ H.Adj u v)
    (hcond : ∀ i j, ∀ u ∈ A i, #((Finset.univ \ H.neighborFinset u) \ A i) < k * #(A j)) :
    (⊤ : SimpleGraph (Fin 3)) ⊑ H := by
  classical
  have hv₀_mem : Classical.arbitrary V ∈ Finset.univ.biUnion A := by rw [hcov]; exact mem_univ _
  obtain ⟨i₀, -, hu₀_mem⟩ := mem_biUnion.mp hv₀_mem
  have hA_pos : ∀ j : Fin (2 * k + 1), 0 < #(A j) := fun j ↦
    Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt (hcond i₀ j _ hu₀_mem))
  let w : Fin (2 * k + 1) → ℕ := fun i ↦ ∏ j ∈ Finset.univ.erase i, #(A j)
  let N : ℕ := ∏ j : Fin (2 * k + 1), #(A j)
  have hN_pos : 0 < N := Finset.prod_induction _ (0 < ·) (fun _ _ ha hb ↦ Nat.mul_pos ha hb)
    Nat.zero_lt_one fun j _ ↦ hA_pos j
  have hw_mul : ∀ i : Fin (2 * k + 1), #(A i) * w i = N := fun i ↦
    mul_prod_erase Finset.univ (fun j ↦ #(A j)) (mem_univ i)
  let Fiber (i : Fin (2 * k + 1)) : Type _ := {u : V // u ∈ A i} × Fin (w i)
  let V' : Type _ := Σ i : Fin (2 * k + 1), Fiber i
  let proj : V' → V := fun x ↦ x.2.1.1
  let H' : SimpleGraph V' := H.comap proj
  let emb (i : Fin (2 * k + 1)) : Fiber i ↪ V' := ⟨fun p ↦ ⟨i, p⟩, sigma_mk_injective⟩
  let P' : Fin (2 * k + 1) → Finset V' := fun i ↦ Finset.univ.map (emb i)
  have hdisj' : Pairwise fun i j ↦ Disjoint (P' i) (P' j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨p, -, rfl⟩ := mem_map.mp hxi
    obtain ⟨q, -, heq⟩ := mem_map.mp hxj
    exact hij (congrArg Sigma.fst heq).symm
  have hcov' : ∀ x : V', ∃ i, x ∈ P' i := fun ⟨i, p⟩ ↦ ⟨i, mem_map_of_mem (emb i) (mem_univ p)⟩
  have hbal' : ∀ i, #(P' i) = N := fun i ↦ by
    rw [card_map, card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, hw_mul i]
  have hpart' : ∀ i, ∀ x ∈ P' i, ∀ y ∈ P' i, ¬ H'.Adj x y := by
    intro i x hx y hy
    obtain ⟨⟨⟨u, hu⟩, _⟩, -, rfl⟩ := mem_map.mp hx
    obtain ⟨⟨⟨v, hv⟩, _⟩, -, rfl⟩ := mem_map.mp hy
    exact hpart i u hu v hv
  have hV'_ne : Nonempty V' :=
    let ⟨x, _⟩ := card_pos.mp (by rw [hbal' 0]; exact hN_pos : 0 < #(P' 0)); ⟨x⟩
  have hdeg_each : ∀ x : V', k * N + 1 ≤ H'.degree x := by
    rintro ⟨i, ⟨u, hu⟩, r⟩
    have hnf : H'.neighborFinset ⟨i, ⟨u, hu⟩, r⟩ =
        Finset.univ.filter (fun y : V' ↦ H'.Adj ⟨i, ⟨u, hu⟩, r⟩ y) := by ext y; simp
    have hbij : #(Finset.univ.filter fun y : V' ↦ H'.Adj ⟨i, ⟨u, hu⟩, r⟩ y) =
        ∑ j : Fin (2 * k + 1), #((A j).filter (H.Adj u)) * w j := by
      rw [card_filter, Fintype.sum_sigma]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [Fintype.sum_prod_type]
      calc
        (∑ v : {v : V // v ∈ A j}, ∑ _ : Fin (w j), if H.Adj u v.1 then 1 else 0) =
            ∑ v : {v : V // v ∈ A j}, if H.Adj u v.1 then w j else 0 :=
          sum_congr rfl fun v _ ↦ by split_ifs <;> simp
        _ = ∑ v ∈ A j, if H.Adj u v then w j else 0 := by
          rw [← sum_attach (A j) fun v ↦ if H.Adj u v then w j else 0]; rfl
        _ = #((A j).filter (H.Adj u)) * w j := by rw [← sum_filter, sum_const, smul_eq_mul]
    have hi_zero : #((A i).filter (H.Adj u)) = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      exact fun v hv ↦ hpart i u hu v (mem_filter.mp hv).1 (mem_filter.mp hv).2
    rw [← card_neighborFinset_eq_degree, hnf, hbij, ← add_sum_erase Finset.univ _ (mem_univ i),
      hi_zero, zero_mul, zero_add]
    exact odd_blowup_weighted_adj_ge H A hdisj hcov hcond hA_pos i hu
  have hmin_deg' : ((2 * k + 1) / 2) * N < H'.minDegree := by
    rw [show (2 * k + 1) / 2 = k by omega]
    exact Nat.lt_of_succ_le (H'.le_minDegree_of_forall_le_degree (k * N + 1) hdeg_each)
  obtain ⟨x, y, z, hxy, hyz, hxz⟩ := top_fin_three_isContained_iff.mp
    (exists_triangle_of_balanced_multipartite H' P' hdisj' hcov' hbal' hpart' hmin_deg')
  exact top_fin_three_isContained_iff.mpr ⟨proj x, proj y, proj z, hxy, hyz, hxz⟩

/-- Unconditional `Finpartition` formulation of the odd-multipartite blow-up triangle theorem:
if `P : Finpartition (Finset.univ : Finset V)` has `#P.parts = 2 * k + 1`, each part `A ∈ P.parts`
is `H`-independent, and `#((Finset.univ \ H.neighborFinset u) \ A) < k * #B` for all
`A, B ∈ P.parts` and `u ∈ A`, then `H` contains a triangle (`(⊤ : SimpleGraph (Fin 3)) ⊑ H`). -/
theorem exists_triangle_of_finpartition_odd_multipartite
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {k : ℕ}
    (P : Finpartition (Finset.univ : Finset V))
    (hparts : #P.parts = 2 * k + 1)
    (hpart : ∀ A ∈ P.parts, ∀ u ∈ A, ∀ v ∈ A, ¬ H.Adj u v)
    (hcond : ∀ A ∈ P.parts, ∀ B ∈ P.parts, ∀ u ∈ A,
      #((Finset.univ \ H.neighborFinset u) \ A) < k * #B) :
    (⊤ : SimpleGraph (Fin 3)) ⊑ H := by
  obtain ⟨A₀, hA₀⟩ : P.parts.Nonempty := card_pos.mp (by omega)
  obtain ⟨v₀, -⟩ := P.nonempty_of_mem_parts hA₀
  have : Nonempty V := ⟨v₀⟩
  let e : Fin (2 * k + 1) ≃ {A // A ∈ P.parts} := (P.parts.equivFinOfCardEq hparts).symm
  let A : Fin (2 * k + 1) → Finset V := fun i ↦ (e i).1
  have hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j) := by
    intro i j hij
    refine P.disjoint (e i).2 (e j).2 ?_
    intro heq
    exact hij (e.injective (Subtype.ext heq))
  have hcov : Finset.univ.biUnion A = Finset.univ := by
    ext v
    simp only [mem_biUnion, mem_univ, true_and, iff_true]
    obtain ⟨B, hB, hvB⟩ := P.exists_mem (mem_univ v)
    exact ⟨e.symm ⟨B, hB⟩, by simpa [A] using hvB⟩
  exact exists_triangle_of_odd_multipartite H A hdisj hcov
    (fun i u hu v hv ↦ hpart (A i) (e i).2 u hu v hv)
    (fun i j u hu ↦ hcond (A i) (e i).2 (A j) (e j).2 u hu)

/-! ### 6. Sharpness and Intended-Domain Non-Vacuity Witnesses -/

/-- Sharpness of the strict inequality `(m / 2) * N < H.minDegree` in
`exists_triangle_of_balanced_multipartite`: `cycleGraph 5` is a balanced `5`-partite graph with
singleton parts (`m = 5`, `N = 1`) and minimum degree `2 = (5 / 2) * 1`, yet contains no
triangle. -/
theorem cycleGraph_five_sharpness_balanced_multipartite :
    let H := cycleGraph 5
    let P : Fin 5 → Finset (Fin 5) := fun i ↦ {i}
    (Pairwise fun i j ↦ Disjoint (P i) (P j)) ∧
      (∀ v : Fin 5, ∃ i, v ∈ P i) ∧
      (∀ i, #(P i) = 1) ∧
      (∀ i, ∀ u ∈ P i, ∀ v ∈ P i, ¬ H.Adj u v) ∧
      H.minDegree = (5 / 2) * 1 ∧
      ¬ (⊤ : SimpleGraph (Fin 3)) ⊑ H := by
  dsimp only
  refine ⟨?_, fun v ↦ ⟨v, mem_singleton_self v⟩, fun _ ↦ card_singleton _, ?_, ?_, ?_⟩
  · intro i j hij
    exact disjoint_singleton.mpr hij
  · intro i u hu v hv huv
    rw [mem_singleton] at hu hv
    subst hu hv
    exact (cycleGraph 5).ne_of_adj huv rfl
  · have hreg : (cycleGraph 5).IsRegularOfDegree 2 := fun v ↦ cycleGraph_degree_three_le (n := 2)
    rw [hreg.minDegree_eq]
  · rw [top_fin_three_isContained_iff]
    rintro ⟨u, v, w, huv, hvw, huw⟩
    rw [cycleGraph_adj] at huv hvw huw
    revert u v w huv hvw huw
    decide

private def balancedFiveGraph : SimpleGraph (Fin 5 × Fin 2) where
  Adj x y := x.1 ≠ y.1 ∧ ¬ (x.2 = y.2 ∧ (x.1 - y.1 = 2 ∨ y.1 - x.1 = 2))
  symm := ⟨fun _ _ ⟨hne, hno⟩ ↦ ⟨hne.symm, fun ⟨heq, hor⟩ ↦ hno ⟨heq.symm, hor.symm⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private instance : DecidableRel balancedFiveGraph.Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable (x.1 ≠ y.1 ∧ ¬ (x.2 = y.2 ∧ (x.1 - y.1 = 2 ∨ y.1 - x.1 = 2))))

/-- Non-vacuity witness in the odd `m ≥ 5` (`m = 5, N = 2`) regime of
`exists_triangle_of_balanced_multipartite`: a `6`-regular non-complete balanced `5`-partite graph
on `Fin 5 × Fin 2` (`10` vertices, strictly sparser than the complete `5`-partite graph) satisfies
all hypotheses and contains a triangle. -/
theorem balanced_five_partite_witness :
    ∃ (H : SimpleGraph (Fin 5 × Fin 2)) (_ : DecidableRel H.Adj)
      (P : Fin 5 → Finset (Fin 5 × Fin 2)),
      (Pairwise fun i j ↦ Disjoint (P i) (P j)) ∧
      (∀ x : Fin 5 × Fin 2, ∃ i, x ∈ P i) ∧
      (∀ i, #(P i) = 2) ∧
      (∀ i, ∀ u ∈ P i, ∀ v ∈ P i, ¬ H.Adj u v) ∧
      ¬ H.Adj (0, 0) (2, 0) ∧
      (5 / 2) * 2 < H.minDegree ∧
      (⊤ : SimpleGraph (Fin 3)) ⊑ H := by
  let P : Fin 5 → Finset (Fin 5 × Fin 2) := fun i ↦ {(i, 0), (i, 1)}
  have hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [P, mem_insert, mem_singleton] at hxi hxj
    rcases hxi with rfl | rfl <;> rcases hxj with h | h
    all_goals exact hij (congrArg Prod.fst h)
  have hcov : ∀ x : Fin 5 × Fin 2, ∃ i, x ∈ P i := by
    rintro ⟨i, b⟩
    refine ⟨i, ?_⟩
    fin_cases b <;> simp [P]
  have hbal : ∀ i, #(P i) = 2 := fun i ↦
    card_pair fun h ↦ by
      have h2 : (0 : Fin 2) = 1 := congrArg Prod.snd h
      exact absurd h2 (by decide)
  have hpart : ∀ i, ∀ u ∈ P i, ∀ v ∈ P i, ¬ balancedFiveGraph.Adj u v := by
    intro i u hu v hv huv
    simp only [P, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> exact huv.1 rfl
  have hnot02 : ¬ balancedFiveGraph.Adj (0, 0) (2, 0) := by decide
  have hdeg : (5 / 2) * 2 < balancedFiveGraph.minDegree := by
    have hreg : balancedFiveGraph.IsRegularOfDegree 6 := by
      rintro ⟨i, b⟩
      rw [← card_neighborFinset_eq_degree]
      have hset : balancedFiveGraph.neighborFinset (i, b) =
          {(i + 1, 0), (i + 1, 1), (i + 2, 1 - b), (i + 3, 1 - b), (i + 4, 0), (i + 4, 1)} := by
        ext y
        rw [mem_neighborFinset]
        simp only [mem_insert, mem_singleton]
        revert i b y
        decide
      rw [hset,
        card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; revert i b; decide),
        card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; revert i b; decide),
        card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; revert i b; decide),
        card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; revert i b; decide),
        card_insert_of_notMem (by simp only [mem_singleton]; revert i b; decide),
        card_singleton]
    rw [hreg.minDegree_eq]
    omega
  exact ⟨balancedFiveGraph, inferInstance, P, hdisj, hcov, hbal, hpart, hnot02, hdeg,
    exists_triangle_of_balanced_multipartite balancedFiveGraph P hdisj hcov hbal hpart hdeg⟩

private def unbalancedThreePartIdx (x : Fin 8) : Fin 3 :=
  if x.val < 2 then 0 else if x.val < 5 then 1 else 2

private def unbalancedThreePart : Fin 3 → Finset (Fin 8)
  | 0 => {0, 1}
  | 1 => {2, 3, 4}
  | 2 => {5, 6, 7}

private def unbalancedPartner : Fin 8 → Fin 8
  | 0 => 2 | 1 => 5 | 2 => 0 | 3 => 6 | 4 => 7 | 5 => 1 | 6 => 3 | 7 => 4

private def unbalancedThreeGraph : SimpleGraph (Fin 8) where
  Adj x y := unbalancedThreePartIdx x ≠ unbalancedThreePartIdx y ∧ y ≠ unbalancedPartner x
  symm := ⟨by
    intro x y ⟨hne, hnp⟩
    refine ⟨hne.symm, ?_⟩
    revert x y hnp
    decide⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private instance : DecidableRel unbalancedThreeGraph.Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable (unbalancedThreePartIdx x ≠ unbalancedThreePartIdx y ∧ y ≠ unbalancedPartner x))

/-- Intended-domain non-vacuity witness on `Fin 8` (`k = 1`, `2 * k + 1 = 3`) with genuinely
unbalanced part sizes `(2, 3, 3)` (`{0, 1}`, `{2, 3, 4}`, `{5, 6, 7}`) and a missing cross-part
perfect matching `{{0, 2}, {1, 5}, {3, 6}, {4, 7}}` so that every vertex achieves
`#((Finset.univ \ H.neighborFinset u) \ A i) = 1 < 1 * #(A j)` with zero slack against the smallest
part, witnessing both `exists_triangle_of_odd_multipartite` and
`exists_triangle_of_finpartition_odd_multipartite`. -/
theorem unbalanced_three_partite_witness :
    ∃ (H : SimpleGraph (Fin 8)) (_ : DecidableRel H.Adj)
      (A : Fin 3 → Finset (Fin 8)) (P : Finpartition (Finset.univ : Finset (Fin 8))),
      #(A 0) = 2 ∧ #(A 1) = 3 ∧ #(A 2) = 3 ∧
      (Pairwise fun i j ↦ Disjoint (A i) (A j)) ∧
      Finset.univ.biUnion A = Finset.univ ∧
      #P.parts = 2 * 1 + 1 ∧
      (∀ i, ∀ u ∈ A i, ∀ v ∈ A i, ¬ H.Adj u v) ∧
      (∀ B ∈ P.parts, ∀ u ∈ B, ∀ v ∈ B, ¬ H.Adj u v) ∧
      (∀ i, ∀ u ∈ A i, #((Finset.univ \ H.neighborFinset u) \ A i) = 1) ∧
      (∀ i j, ∀ u ∈ A i, #((Finset.univ \ H.neighborFinset u) \ A i) < 1 * #(A j)) ∧
      (∀ B ∈ P.parts, ∀ C ∈ P.parts, ∀ u ∈ B,
        #((Finset.univ \ H.neighborFinset u) \ B) < 1 * #C) ∧
      (⊤ : SimpleGraph (Fin 3)) ⊑ H := by
  have hmemA : ∀ (i : Fin 3) (x : Fin 8),
      x ∈ unbalancedThreePart i ↔ unbalancedThreePartIdx x = i := by
    intro i x
    fin_cases i <;> simp only [unbalancedThreePart, mem_insert, mem_singleton] <;> revert x <;>
      decide
  have hc0 : #(unbalancedThreePart 0) = 2 := card_pair (by decide)
  have hc1 : #(unbalancedThreePart 1) = 3 := by
    change #({2, 3, 4} : Finset (Fin 8)) = 3
    rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; decide),
      card_pair (by decide)]
  have hc2 : #(unbalancedThreePart 2) = 3 := by
    change #({5, 6, 7} : Finset (Fin 8)) = 3
    rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; decide),
      card_pair (by decide)]
  have hdisj : Pairwise fun i j ↦ Disjoint (unbalancedThreePart i) (unbalancedThreePart j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact hij ((hmemA i x).mp hxi |>.symm.trans ((hmemA j x).mp hxj))
  have hcov : Finset.univ.biUnion unbalancedThreePart = Finset.univ := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, iff_true]
    exact ⟨unbalancedThreePartIdx x, (hmemA _ x).mpr rfl⟩
  have hpart : ∀ i, ∀ u ∈ unbalancedThreePart i, ∀ v ∈ unbalancedThreePart i,
      ¬ unbalancedThreeGraph.Adj u v := by
    intro i u hu v hv huv
    exact huv.1 (((hmemA i u).mp hu).trans ((hmemA i v).mp hv).symm)
  have hexact : ∀ i, ∀ u ∈ unbalancedThreePart i,
      #((Finset.univ \ unbalancedThreeGraph.neighborFinset u) \ unbalancedThreePart i) = 1 := by
    intro i u hu
    have hset : ((Finset.univ \ unbalancedThreeGraph.neighborFinset u) \ unbalancedThreePart i) =
        {unbalancedPartner u} := by
      ext v
      have hui : unbalancedThreePartIdx u = i := (hmemA i u).mp hu
      subst hui
      simp only [mem_sdiff, mem_univ, true_and, mem_neighborFinset, hmemA, mem_singleton]
      change (¬ (unbalancedThreePartIdx u ≠ unbalancedThreePartIdx v ∧ v ≠ unbalancedPartner u) ∧
        ¬ unbalancedThreePartIdx v = unbalancedThreePartIdx u) ↔ v = unbalancedPartner u
      revert u v
      decide
    rw [hset, card_singleton]
  have hcond : ∀ i j, ∀ u ∈ unbalancedThreePart i,
      #((Finset.univ \ unbalancedThreeGraph.neighborFinset u) \ unbalancedThreePart i) <
        1 * #(unbalancedThreePart j) := by
    intro i j u hu
    rw [hexact i u hu]
    cases j using Fin.cases with
    | zero => rw [hc0]; omega
    | succ j1 =>
      cases j1 using Fin.cases with
      | zero =>
        change 1 < 1 * #(unbalancedThreePart 1)
        rw [hc1]; omega
      | succ j2 =>
        have hj2 : j2 = 0 := Subsingleton.elim j2 0
        subst hj2
        change 1 < 1 * #(unbalancedThreePart 2)
        rw [hc2]; omega
  have hne : ∀ {i j : Fin 3}, i ≠ j → unbalancedThreePart i ≠ unbalancedThreePart j := by
    intro i j hij h
    obtain ⟨x, hx⟩ : (unbalancedThreePart i).Nonempty := by
      cases i using Fin.cases with
      | zero => exact ⟨0, by simp [unbalancedThreePart]⟩
      | succ i1 =>
        cases i1 using Fin.cases with
        | zero => exact ⟨2, by simp [unbalancedThreePart]⟩
        | succ i2 => rw [Subsingleton.elim i2 0]; exact ⟨5, by simp [unbalancedThreePart]⟩
    exact hij (((hmemA i x).mp hx).symm.trans ((hmemA j x).mp (h ▸ hx)))
  let P : Finpartition (Finset.univ : Finset (Fin 8)) :=
    { parts := {unbalancedThreePart 0, unbalancedThreePart 1, unbalancedThreePart 2}
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro B hB C hC hBC
        simp only [mem_coe, mem_insert, mem_singleton] at hB hC
        rcases hB with rfl | rfl | rfl <;> rcases hC with rfl | rfl | rfl
        all_goals first | exact (hBC rfl).elim | exact hdisj (by decide)
      sup_parts := by
        ext x
        simp only [Finset.mem_sup, id_eq, mem_insert, mem_singleton, mem_univ, iff_true]
        refine ⟨unbalancedThreePart (unbalancedThreePartIdx x), ?_, (hmemA _ x).mpr rfl⟩
        cases unbalancedThreePartIdx x using Fin.cases with
        | zero => exact Or.inl rfl
        | succ j =>
          cases j using Fin.cases with
          | zero => exact Or.inr (Or.inl rfl)
          | succ k =>
            rw [Subsingleton.elim k 0]
            exact Or.inr (Or.inr rfl)
      bot_notMem := by
        simp only [Finset.bot_eq_empty, mem_insert, mem_singleton, not_or, unbalancedThreePart]
        exact ⟨(insert_ne_empty _ _).symm, (insert_ne_empty _ _).symm,
          (insert_ne_empty _ _).symm⟩ }
  have hPparts : #P.parts = 2 * 1 + 1 := by
    change #({unbalancedThreePart 0, unbalancedThreePart 1, unbalancedThreePart 2} :
      Finset (Finset (Fin 8))) = 3
    rw [card_insert_of_notMem (by simp [hne (by decide : (0 : Fin 3) ≠ 1),
        hne (by decide : (0 : Fin 3) ≠ 2)]),
      card_insert_of_notMem (by simp [hne (by decide : (1 : Fin 3) ≠ 2)]), card_singleton]
  have hPpart : ∀ B ∈ P.parts, ∀ u ∈ B, ∀ v ∈ B, ¬ unbalancedThreeGraph.Adj u v := by
    intro B hB; simp only [P, mem_insert, mem_singleton] at hB
    rcases hB with rfl | rfl | rfl <;> first | exact hpart 0 | exact hpart 1 | exact hpart 2
  have hPcond : ∀ B ∈ P.parts, ∀ C ∈ P.parts, ∀ u ∈ B,
      #((Finset.univ \ unbalancedThreeGraph.neighborFinset u) \ B) < 1 * #C := by
    intro B hB C hC; simp only [P, mem_insert, mem_singleton] at hB hC
    rcases hB with rfl | rfl | rfl <;> rcases hC with rfl | rfl | rfl <;> exact hcond _ _
  exact ⟨unbalancedThreeGraph, inferInstance, unbalancedThreePart, P, hc0, hc1, hc2, hdisj, hcov,
    hPparts, hpart, hPpart, hexact, hcond, hPcond,
    exists_triangle_of_finpartition_odd_multipartite unbalancedThreeGraph P hPparts hPpart hPcond⟩

end SimpleGraph
