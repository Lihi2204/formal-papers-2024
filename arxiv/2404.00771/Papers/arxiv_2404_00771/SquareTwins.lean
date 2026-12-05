/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Savari Prabhu, T. Jenifer Janany, Sandi
   Klavžar, "Metric dimensions of generalized Sierpiński graphs over squares", arXiv:2404.00771v1,
   https://arxiv.org/abs/2404.00771v1, DOI: https://doi.org/10.1016/j.amc.2025.129528. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric
public import PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph

/-!
# Twin Structure and Counts of Generalized Sierpiński Graphs over Squares

This module determines the exact vertex-degree bounds, twin characterization, twin-set structure,
and twin counts of the generalized Sierpiński graphs `(cycleGraph 4).sierpinskiGraph r` for
`r ≥ 2` (with degree bounds and false-twin reduction valid for all `r ≥ 1`):

1. **Degree bounds and false-twin reduction (`1 ≤ r`)**:
   Every vertex of `(cycleGraph 4).sierpinskiGraph r` has degree `2` or `3`, always possessing its
   two distinct neighbors at the last coordinate `r - 1`. Since `cycleGraph 4` is bipartite,
   `(cycleGraph 4).sierpinskiGraph r` is triangle-free (`CliqueFree 3`), reducing `IsTwin` to
   `IsFalseTwin`.
2. **Prefix-block and recursive twin classification (`2 ≤ r`)**:
   Twins share the same prefix block (`u 0 = v 0`). On `r + 1` (`1 ≤ r`), twins
   `Fin.cons a u` and `Fin.cons b w` satisfy `a = b`, `IsTwin u w` on `r`, and
   `u, w ∉ {Function.const (Fin r) (a + 1), Function.const (Fin r) (a + 3)}`. For `2 ≤ r`, any
   twin `v` of `u` equals `Function.update u ⟨r - 1, _⟩ (u ⟨r - 1, _⟩ + 2)` and both `u` and `v`
   have degree `2`.
3. **Degree-`2` and `4`-cycle characterization (`2 ≤ r`)**:
   No two adjacent vertices of `(cycleGraph 4).sierpinskiGraph r` both have degree `2`.
   Consequently, a vertex `u` is a twin vertex if and only if it has degree `2` and lies in an
   embedded (equivalently, explicit `4`-vertex) `4`-cycle containing another vertex of degree `2`.
4. **Twin sets, cardinality, and exact counts (`2 ≤ r`)**:
   Every twin set has cardinality `2`. For every `a : Fin 4`, the constant vertices
   `Function.const (Fin r) (a + 1)` and `Function.const (Fin r) (a + 3)` are twin vertices lying
   in distinct twin sets, yielding the recursive decomposition of `twinSets` on `r + 1`, the
   recurrence `k_{r+1} = 4 * (k_r - 2)`, and the closed forms
   `twinSets.ncard = 4 * (2 + 4 ^ (r - 2)) / 3` and
   `twinVertices.ncard = 8 * (2 + 4 ^ (r - 2)) / 3`.

## Main declarations

* `SimpleGraph.degree_sierpinskiGraph_cycleGraph_four_eq_two_or_three`,
  `SimpleGraph.two_le_degree_sierpinskiGraph_cycleGraph_four`,
  `SimpleGraph.isTwin_sierpinskiGraph_cycleGraph_four_iff_isFalseTwin`.
* `SimpleGraph.head_eq_of_isTwin_sierpinskiGraph_cycleGraph_four`,
  `SimpleGraph.head_eq_of_isTwin_sierpinskiGraph_cycleGraph_four_succ`,
  `SimpleGraph.isTwin_sierpinskiGraph_cycleGraph_four_succ_cons_iff`,
  `SimpleGraph.isTwin_sierpinskiGraph_cycleGraph_four_two_iff`,
  `SimpleGraph.eq_update_last_add_two_of_isTwin_sierpinskiGraph_cycleGraph_four`,
  `SimpleGraph.eq_update_finLast_add_two_of_isTwin_sierpinskiGraph_cycleGraph_four`,
  `SimpleGraph.degree_eq_two_of_isTwin_sierpinskiGraph_cycleGraph_four`,
  `SimpleGraph.isTwin_const_update_last_add_two_sierpinskiGraph_cycleGraph_four`.
* `SimpleGraph.ne_degree_two_of_adj_sierpinskiGraph_cycleGraph_four`,
  `SimpleGraph.isTwinVertex_sierpinskiGraph_cycleGraph_four_iff_degree_two_and_fourCycle`,
  `SimpleGraph.isTwinVertex_sierpinskiGraph_cycleGraph_four_iff_degree_two_and_cycle_verts`.
* `SimpleGraph.forall_mem_twinSets_ncard_eq_two_sierpinskiSquare`,
  `SimpleGraph.isTwinVertex_const_sierpinskiGraph_cycleGraph_four`,
  `SimpleGraph.distinct_twinSet_const_add_one_add_three_sierpinskiGraph_cycleGraph_four`,
  `SimpleGraph.twinSets_sierpinskiGraph_cycleGraph_four_succ`,
  `SimpleGraph.ncard_twinSets_sierpinskiGraph_cycleGraph_four_succ`,
  `SimpleGraph.ncard_twinSets_sierpinskiGraph_cycleGraph_four`,
  `SimpleGraph.ncard_twinVertices_sierpinskiGraph_cycleGraph_four`.
* Witnesses: `SimpleGraph.isTwin_sierpinskiGraph_cycleGraph_four_one_zero_two`,
  `SimpleGraph.ncard_twinSets_sierpinskiGraph_cycleGraph_four_three`,
  `SimpleGraph.ncard_twinVertices_sierpinskiGraph_cycleGraph_four_three`.

## Source correspondence

* `gsemd15arXiv.tex` (`arXiv:2404.00771v1`), Section 4, proof of
  `\label{main}` (line 287): characterization of twin vertices via degree `2` and `4`-cycles
  containing a second degree-`2` vertex, cardinality-`2` twin sets, and twin-set/twin-vertex counts
  for $S_{C_4}^r$ (`r ≥ 2`).
-/

@[expose] public section

namespace Papers.arxiv_2404_00771

open SimpleGraph

/-! ### 1. Degree bounds and false-twin reduction -/

section DegreeAndFalseTwin

private lemma isBipartite_cycleGraph_four : (cycleGraph 4).IsBipartite :=
  ⟨Coloring.mk (fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) (by decide)⟩

private lemma cycleGraph_four_adj_iff (a b : Fin 4) :
    (cycleGraph 4).Adj a b ↔ b = a + 1 ∨ b = a + 3 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma cycleGraph_four_add_one_ne_add_three (a : Fin 4) : a + 1 ≠ a + 3 := by
  fin_cases a <;> decide

private lemma isTwin_cycleGraph_four_iff (a b : Fin 4) :
    (cycleGraph 4).IsTwin a b ↔ b = a + 2 := by
  have hcf : (cycleGraph 4).CliqueFree 3 := isBipartite_cycleGraph_four.cliqueFree (by decide)
  have hdeg : ∃ x y : Fin 4, x ≠ y ∧ (cycleGraph 4).Adj a x ∧ (cycleGraph 4).Adj a y :=
    ⟨a + 1, a + 3, cycleGraph_four_add_one_ne_add_three a,
      (cycleGraph_four_adj_iff a (a + 1)).mpr (Or.inl rfl),
      (cycleGraph_four_adj_iff a (a + 3)).mpr (Or.inr rfl)⟩
  rw [hcf.isTwin_iff_isFalseTwin hdeg, isFalseTwin_iff, Set.ext_iff]
  simp only [mem_neighborSet, cycleGraph_four_adj_iff]
  fin_cases a <;> fin_cases b <;> decide

private lemma adj_update_last_of_adj {r : ℕ} (hr : 1 ≤ r) (x : Fin r → Fin 4) {c : Fin 4}
    (hc : (cycleGraph 4).Adj (x ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) c) :
    ((cycleGraph 4).sierpinskiGraph r).Adj x
      (Function.update x ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ c) := by
  let last : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  rw [sierpinskiGraph_adj_iff]
  refine ⟨last, fun i hi ↦ ?_, by simpa [last] using hc, fun i hi ↦ ?_⟩
  · simp only [last, Function.update_of_ne (Fin.ne_of_lt hi)]
  · exfalso; have hi_lt := i.isLt; have hval := Fin.lt_def.mp hi; dsimp [last] at hval; omega

private lemma eq_of_adj_of_witness_lt_last {r : ℕ} (hr : 1 ≤ r) (x y₁ y₂ : Fin r → Fin 4)
    {p₁ p₂ : Fin r}
    (hp₁ : p₁ < ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)
    (hp₂ : p₂ < ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)
    (hw₁ : (∀ i < p₁, x i = y₁ i) ∧ (cycleGraph 4).Adj (x p₁) (y₁ p₁) ∧
      (∀ i > p₁, x i = y₁ p₁ ∧ y₁ i = x p₁))
    (hw₂ : (∀ i < p₂, x i = y₂ i) ∧ (cycleGraph 4).Adj (x p₂) (y₂ p₂) ∧
      (∀ i > p₂, x i = y₂ p₂ ∧ y₂ i = x p₂)) :
    y₁ = y₂ := by
  let last : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
  · have hadj : (cycleGraph 4).Adj (x p₂) (y₂ p₂) := hw₂.2.1
    rw [(hw₁.2.2 p₂ hlt).1, ← (hw₁.2.2 last hp₁).1, (hw₂.2.2 last hp₂).1] at hadj
    exact ((cycleGraph 4).loopless.irrefl _ hadj).elim
  · funext i; rcases lt_trichotomy i p₁ with hi | rfl | hi
    · exact (hw₁.1 i hi).symm.trans (hw₂.1 i hi)
    · exact (hw₁.2.2 last hp₁).1.symm.trans (hw₂.2.2 last hp₂).1
    · exact (hw₁.2.2 i hi).2.trans (hw₂.2.2 i hi).2.symm
  · have hadj : (cycleGraph 4).Adj (x p₁) (y₁ p₁) := hw₁.2.1
    rw [(hw₂.2.2 p₁ hgt).1, ← (hw₂.2.2 last hp₂).1, (hw₁.2.2 last hp₁).1] at hadj
    exact ((cycleGraph 4).loopless.irrefl _ hadj).elim

private lemma witness_lt_last_of_adj_of_ne_last_neighbors {r : ℕ} (hr : 1 ≤ r)
    {x y : Fin r → Fin 4} (hxy : ((cycleGraph 4).sierpinskiGraph r).Adj x y)
    (hy1 : y ≠ Function.update x ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
      (x ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ + 1))
    (hy3 : y ≠ Function.update x ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
      (x ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ + 3)) :
    ∃ p : Fin r, p < ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ ∧
      (∀ i < p, x i = y i) ∧ (cycleGraph 4).Adj (x p) (y p) ∧
      (∀ i > p, x i = y p ∧ y i = x p) := by
  let last : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  obtain ⟨p, hlt, hadj, hgt⟩ := sierpinskiGraph_adj_iff.mp hxy
  have hp_le : p ≤ last := Fin.le_def.mpr (by dsimp [last]; have := p.isLt; omega)
  rcases eq_or_lt_of_le hp_le with rfl | hplt
  · have hxy_upd : ∀ c : Fin 4, y last = c → y = Function.update x last c := fun c hc ↦
      funext fun i ↦ by
        by_cases hil : i = last
        · rw [hil, hc, Function.update_self]
        · rw [Function.update_of_ne hil, hlt i (lt_of_le_of_ne
            (Fin.le_def.mpr (by dsimp [last]; have := i.isLt; omega)) hil)]
    rcases (cycleGraph_four_adj_iff (x last) (y last)).mp hadj with h1 | h3
    · exact (hy1 (hxy_upd _ h1)).elim
    · exact (hy3 (hxy_upd _ h3)).elim
  · exact ⟨p, hplt, hlt, hadj, hgt⟩

/-- For `1 ≤ r`, every vertex of `(cycleGraph 4).sierpinskiGraph r` has degree `2` or `3`. -/
theorem degree_sierpinskiGraph_cycleGraph_four_eq_two_or_three {r : ℕ} (hr : 1 ≤ r)
    (x : Fin r → Fin 4) :
    ((cycleGraph 4).sierpinskiGraph r).degree x = 2 ∨
      ((cycleGraph 4).sierpinskiGraph r).degree x = 3 := by
  let last : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  let y₁ : Fin r → Fin 4 := Function.update x last (x last + 1)
  let y₃ : Fin r → Fin 4 := Function.update x last (x last + 3)
  have hy13 : y₁ ≠ y₃ := fun h ↦
    cycleGraph_four_add_one_ne_add_three (x last) (by simpa [y₁, y₃] using congrFun h last)
  have h2le : 2 ≤ ((cycleGraph 4).sierpinskiGraph r).degree x := by
    have hsub : ({y₁, y₃} : Finset (Fin r → Fin 4)) ⊆
        ((cycleGraph 4).sierpinskiGraph r).neighborFinset x := by
      rintro y hy; rw [mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact adj_update_last_of_adj hr x ((cycleGraph_four_adj_iff _ _).mpr (Or.inl rfl))
      · exact adj_update_last_of_adj hr x ((cycleGraph_four_adj_iff _ _).mpr (Or.inr rfl))
    rw [← card_neighborFinset_eq_degree, ← Finset.card_pair hy13]
    exact Finset.card_le_card hsub
  have hsdiff_le : (((cycleGraph 4).sierpinskiGraph r).neighborFinset x \ {y₁, y₃}).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ ↦ ?_
    simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
      not_or] at hz₁ hz₂
    obtain ⟨p₁, hp₁, hw₁⟩ := witness_lt_last_of_adj_of_ne_last_neighbors hr hz₁.1 hz₁.2.1 hz₁.2.2
    obtain ⟨p₂, hp₂, hw₂⟩ := witness_lt_last_of_adj_of_ne_last_neighbors hr hz₂.1 hz₂.2.1 hz₂.2.2
    exact eq_of_adj_of_witness_lt_last hr x z₁ z₂ hp₁ hp₂ hw₁ hw₂
  have hle3 : ((cycleGraph 4).sierpinskiGraph r).degree x ≤ 3 := by
    rw [← card_neighborFinset_eq_degree]
    have hsum : (((cycleGraph 4).sierpinskiGraph r).neighborFinset x).card ≤
        (((cycleGraph 4).sierpinskiGraph r).neighborFinset x \ {y₁, y₃}).card +
          ({y₁, y₃} : Finset (Fin r → Fin 4)).card := Finset.card_le_card_sdiff_add_card
    have hpair : ({y₁, y₃} : Finset (Fin r → Fin 4)).card = 2 := Finset.card_pair hy13
    omega
  omega

/-- For `1 ≤ r`, every vertex of `(cycleGraph 4).sierpinskiGraph r` has degree at least `2`. -/
theorem two_le_degree_sierpinskiGraph_cycleGraph_four {r : ℕ} (hr : 1 ≤ r) (x : Fin r → Fin 4) :
    2 ≤ ((cycleGraph 4).sierpinskiGraph r).degree x := by
  rcases degree_sierpinskiGraph_cycleGraph_four_eq_two_or_three hr x with h | h <;> omega

/-- For `1 ≤ r`, two vertices of `(cycleGraph 4).sierpinskiGraph r` are twins if and only if they
are false twins. -/
theorem isTwin_sierpinskiGraph_cycleGraph_four_iff_isFalseTwin {r : ℕ} (hr : 1 ≤ r)
    (u v : Fin r → Fin 4) :
    ((cycleGraph 4).sierpinskiGraph r).IsTwin u v ↔
      ((cycleGraph 4).sierpinskiGraph r).IsFalseTwin u v := by
  have hcf : ((cycleGraph 4).sierpinskiGraph r).CliqueFree 3 :=
    (isBipartite_cycleGraph_four.cliqueFree (by decide)).sierpinskiGraph r (by decide)
  have h2 := two_le_degree_sierpinskiGraph_cycleGraph_four hr u
  rw [← card_neighborFinset_eq_degree] at h2
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega :
    1 < (((cycleGraph 4).sierpinskiGraph r).neighborFinset u).card)
  rw [mem_neighborFinset] at ha hb
  exact hcf.isTwin_iff_isFalseTwin ⟨a, b, hab, ha, hb⟩

end DegreeAndFalseTwin

/-! ### 2. Prefix-block and recursive twin classification (`2 ≤ r`) -/

section RecursiveTwins

private lemma degree_sierpinskiGraph_cycleGraph_four_const {r : ℕ} (hr : 1 ≤ r) (c : Fin 4) :
    ((cycleGraph 4).sierpinskiGraph r).degree (Function.const (Fin r) c) = 2 := by
  let last : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  let x := Function.const (Fin r) c
  let y₁ := Function.update x last (c + 1); let y₃ := Function.update x last (c + 3)
  have hy13 : y₁ ≠ y₃ := fun h ↦
    cycleGraph_four_add_one_ne_add_three c (by simpa [y₁, y₃] using congrFun h last)
  have hsub : ((cycleGraph 4).sierpinskiGraph r).neighborFinset x ⊆ {y₁, y₃} := fun y hy ↦ by
    rw [mem_neighborFinset] at hy
    by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    obtain ⟨p, hp, _, hadj, hgt⟩ :=
      witness_lt_last_of_adj_of_ne_last_neighbors hr hy hnot.1 hnot.2
    have hyp : c = y p := (hgt last hp).1
    rw [show x p = c from rfl, ← hyp] at hadj; exact (cycleGraph 4).loopless.irrefl _ hadj
  have hle2 : ((cycleGraph 4).sierpinskiGraph r).degree (Function.const (Fin r) c) ≤ 2 := by
    rw [← card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_pair hy13)
  have h2le := two_le_degree_sierpinskiGraph_cycleGraph_four hr (Function.const (Fin r) c)
  omega

private lemma degree_sierpinskiGraph_cycleGraph_four_succ_cons_of_mem {r : ℕ} (hr : 1 ≤ r)
    (a : Fin 4) {u : Fin r → Fin 4}
    (hu : u = Function.const (Fin r) (a + 1) ∨ u = Function.const (Fin r) (a + 3)) :
    ((cycleGraph 4).sierpinskiGraph (r + 1)).degree (Fin.cons a u) = 3 := by
  have h2le_r := two_le_degree_sierpinskiGraph_cycleGraph_four hr u
  rw [← card_neighborFinset_eq_degree] at h2le_r
  obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ := Finset.one_lt_card.mp (by omega :
    1 < (((cycleGraph 4).sierpinskiGraph r).neighborFinset u).card)
  rw [mem_neighborFinset] at hz₁ hz₂
  let b : Fin 4 := u ⟨0, hr⟩
  have hbu : u = Function.const (Fin r) b := by rcases hu with rfl | rfl <;> rfl
  have hab : (cycleGraph 4).Adj a b := by
    rcases hu with rfl | rfl
    · exact (cycleGraph_four_adj_iff a (a + 1)).mpr (Or.inl rfl)
    · exact (cycleGraph_four_adj_iff a (a + 3)).mpr (Or.inr rfl)
  let y₁ : Fin (r + 1) → Fin 4 := Fin.cons a z₁
  let y₂ : Fin (r + 1) → Fin 4 := Fin.cons a z₂
  let y₃ : Fin (r + 1) → Fin 4 := Fin.cons b (Function.const (Fin r) a)
  have hy12 : y₁ ≠ y₂ := fun h ↦ hz12 ((Fin.cons_right_injective (α := fun _ ↦ Fin 4) a) h)
  have hy13 : y₁ ≠ y₃ := fun h ↦ hab.ne (congrFun h 0)
  have hy23 : y₂ ≠ y₃ := fun h ↦ hab.ne (congrFun h 0)
  have h3le : 3 ≤ ((cycleGraph 4).sierpinskiGraph (r + 1)).degree (Fin.cons a u) := by
    have hsub : ({y₁, y₂, y₃} : Finset (Fin (r + 1) → Fin 4)) ⊆
        ((cycleGraph 4).sierpinskiGraph (r + 1)).neighborFinset (Fin.cons a u) := by
      rintro y hy; rw [mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact (sierpinskiGraph_succ_adj_of_head_eq (G := cycleGraph 4)
          (x := Fin.cons a u) (y := y₁) rfl).mpr (by simpa [y₁] using hz₁)
      · exact (sierpinskiGraph_succ_adj_of_head_eq (G := cycleGraph 4)
          (x := Fin.cons a u) (y := y₂) rfl).mpr (by simpa [y₂] using hz₂)
      · exact (sierpinskiGraph_succ_adj_cons_iff (cycleGraph 4) r a b u _).mpr
          (Or.inr ⟨hab, hbu, rfl⟩)
    rw [← card_neighborFinset_eq_degree]
    have hcard : ({y₁, y₂, y₃} : Finset (Fin (r + 1) → Fin 4)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hy12, hy13]), Finset.card_pair hy23]
    exact hcard ▸ Finset.card_le_card hsub
  rcases degree_sierpinskiGraph_cycleGraph_four_eq_two_or_three (by omega : 1 ≤ r + 1)
      (Fin.cons a u) with h | h <;> omega

private lemma not_adj_cons_of_ne_const {r : ℕ} {a : Fin 4} {u : Fin r → Fin 4}
    {y : Fin (r + 1) → Fin 4}
    (hu1 : u ≠ Function.const (Fin r) (a + 1)) (hu3 : u ≠ Function.const (Fin r) (a + 3))
    (hy0 : y 0 ≠ a) : ¬ ((cycleGraph 4).sierpinskiGraph (r + 1)).Adj (Fin.cons a u) y := by
  intro hadj
  obtain ⟨hadj0, htu, _⟩ := (sierpinskiGraph_succ_adj_of_head_ne (G := cycleGraph 4)
    (x := Fin.cons a u) (y := y) (by simpa using hy0.symm)).mp hadj
  simp only [Fin.cons_zero, Fin.tail_cons] at hadj0 htu
  rcases (cycleGraph_four_adj_iff a (y 0)).mp hadj0 with h1 | h3
  · exact hu1 (htu.trans (by rw [h1]))
  · exact hu3 (htu.trans (by rw [h3]))

private lemma degree_sierpinskiGraph_cycleGraph_four_succ_cons_of_ne {r : ℕ}
    (a : Fin 4) {u : Fin r → Fin 4}
    (hu1 : u ≠ Function.const (Fin r) (a + 1)) (hu3 : u ≠ Function.const (Fin r) (a + 3)) :
    ((cycleGraph 4).sierpinskiGraph (r + 1)).degree (Fin.cons a u) =
      ((cycleGraph 4).sierpinskiGraph r).degree u := by
  have himg : ((cycleGraph 4).sierpinskiGraph (r + 1)).neighborFinset (Fin.cons a u) =
      (((cycleGraph 4).sierpinskiGraph r).neighborFinset u).image (Fin.cons a) := by
    ext y; simp only [mem_neighborFinset, Finset.mem_image]
    constructor
    · intro hadj
      by_cases hy0 : y 0 = a
      · refine ⟨Fin.tail y, ?_, by rw [← hy0, Fin.cons_self_tail]⟩
        simpa using (sierpinskiGraph_succ_adj_of_head_eq (G := cycleGraph 4)
          (x := Fin.cons a u) (y := y) (by simpa using hy0.symm)).mp hadj
      · exact (not_adj_cons_of_ne_const hu1 hu3 hy0 hadj).elim
    · rintro ⟨z, hz, rfl⟩
      exact (sierpinskiGraph_succ_adj_of_head_eq (G := cycleGraph 4)
        (x := Fin.cons a u) (y := Fin.cons a z) rfl).mpr (by
          rw [Fin.tail_cons, Fin.tail_cons]; exact hz)
  rw [← card_neighborFinset_eq_degree, himg,
    Finset.card_image_of_injective _ (Fin.cons_right_injective (α := fun _ ↦ Fin 4) a),
    card_neighborFinset_eq_degree]

private lemma tail_ne_const_of_degree_cons_eq_two {r : ℕ} (hr : 1 ≤ r) (a : Fin 4)
    {u : Fin r → Fin 4}
    (hdeg : ((cycleGraph 4).sierpinskiGraph (r + 1)).degree (Fin.cons a u) = 2) :
    u ≠ Function.const (Fin r) (a + 1) ∧ u ≠ Function.const (Fin r) (a + 3) ∧
      ((cycleGraph 4).sierpinskiGraph r).degree u = 2 := by
  have hu1 : u ≠ Function.const (Fin r) (a + 1) := fun h ↦ by
    rw [degree_sierpinskiGraph_cycleGraph_four_succ_cons_of_mem hr a (Or.inl h)] at hdeg; omega
  have hu3 : u ≠ Function.const (Fin r) (a + 3) := fun h ↦ by
    rw [degree_sierpinskiGraph_cycleGraph_four_succ_cons_of_mem hr a (Or.inr h)] at hdeg; omega
  rw [degree_sierpinskiGraph_cycleGraph_four_succ_cons_of_ne a hu1 hu3] at hdeg
  exact ⟨hu1, hu3, hdeg⟩

/-- For `2 ≤ r`, twin vertices in `(cycleGraph 4).sierpinskiGraph r` lie in the same prefix
block (`u 0 = v 0`). -/
theorem head_eq_of_isTwin_sierpinskiGraph_cycleGraph_four {r : ℕ} (hr : 2 ≤ r)
    {u v : Fin r → Fin 4} (h : ((cycleGraph 4).sierpinskiGraph r).IsTwin u v) :
    u ⟨0, Nat.zero_lt_of_lt hr⟩ = v ⟨0, Nat.zero_lt_of_lt hr⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hft := (isTwin_sierpinskiGraph_cycleGraph_four_iff_isFalseTwin (by omega) u v).mp h
  have h2 := two_le_degree_sierpinskiGraph_cycleGraph_four hk (Fin.tail u)
  rw [← card_neighborFinset_eq_degree] at h2
  obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ := Finset.one_lt_card.mp (by omega :
    1 < (((cycleGraph 4).sierpinskiGraph k).neighborFinset (Fin.tail u)).card)
  rw [mem_neighborFinset] at hz₁ hz₂
  have hv_cons : ∀ z, ((cycleGraph 4).sierpinskiGraph k).Adj (Fin.tail u) z →
      ((cycleGraph 4).sierpinskiGraph (k + 1)).Adj v (Fin.cons (u 0) z) := fun z hz ↦ by
    rw [← mem_neighborSet, ← hft.2, mem_neighborSet]
    exact (sierpinskiGraph_succ_adj_of_head_eq (G := cycleGraph 4)
      (x := u) (y := Fin.cons (u 0) z) rfl).mpr (by simpa using hz)
  by_contra hne
  have hne1 : v 0 ≠ (Fin.cons (α := fun _ ↦ Fin 4) (u 0) z₁) 0 :=
    fun h0 ↦ hne (by simpa using h0.symm)
  have hne2 : v 0 ≠ (Fin.cons (α := fun _ ↦ Fin 4) (u 0) z₂) 0 :=
    fun h0 ↦ hne (by simpa using h0.symm)
  obtain ⟨-, -, htz1⟩ := (sierpinskiGraph_succ_adj_of_head_ne (G := cycleGraph 4) hne1).mp
    (hv_cons z₁ hz₁)
  obtain ⟨-, -, htz2⟩ := (sierpinskiGraph_succ_adj_of_head_ne (G := cycleGraph 4) hne2).mp
    (hv_cons z₂ hz₂)
  simp only [Fin.tail_cons] at htz1 htz2
  exact hz12 (htz1.trans htz2.symm)

/-- For `1 ≤ r`, twin vertices in `(cycleGraph 4).sierpinskiGraph (r + 1)` have equal leading
entry `u 0 = v 0`. -/
theorem head_eq_of_isTwin_sierpinskiGraph_cycleGraph_four_succ {r : ℕ} (hr : 1 ≤ r)
    {u v : Fin (r + 1) → Fin 4} (h : ((cycleGraph 4).sierpinskiGraph (r + 1)).IsTwin u v) :
    u 0 = v 0 :=
  head_eq_of_isTwin_sierpinskiGraph_cycleGraph_four (by omega : 2 ≤ r + 1) h

/-- For `1 ≤ r`, recursive characterization of twin pairs in
`(cycleGraph 4).sierpinskiGraph (r + 1)` under `Fin.cons`. -/
theorem isTwin_sierpinskiGraph_cycleGraph_four_succ_cons_iff {r : ℕ} (hr : 1 ≤ r)
    (a b : Fin 4) (u w : Fin r → Fin 4) :
    ((cycleGraph 4).sierpinskiGraph (r + 1)).IsTwin (Fin.cons a u) (Fin.cons b w) ↔
      a = b ∧ ((cycleGraph 4).sierpinskiGraph r).IsTwin u w ∧
        u ≠ Function.const (Fin r) (a + 1) ∧ u ≠ Function.const (Fin r) (a + 3) ∧
        w ≠ Function.const (Fin r) (a + 1) ∧ w ≠ Function.const (Fin r) (a + 3) := by
  constructor
  · intro h
    have hab : a = b :=
      head_eq_of_isTwin_sierpinskiGraph_cycleGraph_four_succ hr h
    subst hab
    have hft := (isTwin_sierpinskiGraph_cycleGraph_four_iff_isFalseTwin (by omega)
      (Fin.cons a u) (Fin.cons a w)).mp h
    have huw_ne : u ≠ w := fun heq ↦ hft.1 (by simp [heq])
    have huw_twin : ((cycleGraph 4).sierpinskiGraph r).IsTwin u w := by
      rw [isTwin_sierpinskiGraph_cycleGraph_four_iff_isFalseTwin hr, isFalseTwin_iff]
      refine ⟨huw_ne, Set.ext fun z ↦ ?_⟩
      have hz := Set.ext_iff.mp hft.2 (Fin.cons a z)
      simp only [mem_neighborSet] at hz ⊢
      have h1 := sierpinskiGraph_succ_adj_of_head_eq (G := cycleGraph 4)
        (x := Fin.cons a u) (y := Fin.cons a z) rfl
      have h2 := sierpinskiGraph_succ_adj_of_head_eq (G := cycleGraph 4)
        (x := Fin.cons a w) (y := Fin.cons a z) rfl
      simp only [Fin.tail_cons] at h1 h2; rwa [h1, h2] at hz
    have havoid : ∀ {x y : Fin r → Fin 4},
        ((cycleGraph 4).sierpinskiGraph (r + 1)).IsFalseTwin (Fin.cons a x) (Fin.cons a y) →
        ∀ c : Fin 4, (cycleGraph 4).Adj a c → x ≠ Function.const (Fin r) c := by
      intro x y hxy c hc hxc
      have hx_adj : ((cycleGraph 4).sierpinskiGraph (r + 1)).Adj (Fin.cons a x)
          (Fin.cons c (Function.const (Fin r) a)) :=
        (sierpinskiGraph_succ_adj_cons_iff (cycleGraph 4) r a c x _).mpr (Or.inr ⟨hc, hxc, rfl⟩)
      have hy_adj : ((cycleGraph 4).sierpinskiGraph (r + 1)).Adj (Fin.cons a y)
          (Fin.cons c (Function.const (Fin r) a)) := by
        rw [← mem_neighborSet, ← hxy.2, mem_neighborSet]; exact hx_adj
      obtain ⟨-, hyc, -⟩ := (sierpinskiGraph_succ_adj_of_head_ne (G := cycleGraph 4)
        (show (Fin.cons a y) 0 ≠ (Fin.cons c (Function.const (Fin r) a)) 0 from hc.ne)).mp hy_adj
      simp only [Fin.cons_zero, Fin.tail_cons] at hyc; exact hxy.1 (by rw [hxc, hyc])
    refine ⟨rfl, huw_twin,
      havoid hft (a + 1) ((cycleGraph_four_adj_iff a (a + 1)).mpr (Or.inl rfl)),
      havoid hft (a + 3) ((cycleGraph_four_adj_iff a (a + 3)).mpr (Or.inr rfl)),
      havoid hft.symm (a + 1) ((cycleGraph_four_adj_iff a (a + 1)).mpr (Or.inl rfl)),
      havoid hft.symm (a + 3) ((cycleGraph_four_adj_iff a (a + 3)).mpr (Or.inr rfl))⟩
  · rintro ⟨rfl, huw, hu1, hu3, hw1, hw3⟩
    have huw_ft := (isTwin_sierpinskiGraph_cycleGraph_four_iff_isFalseTwin hr u w).mp huw
    rw [isTwin_sierpinskiGraph_cycleGraph_four_iff_isFalseTwin (by omega), isFalseTwin_iff]
    refine ⟨fun h ↦ huw_ft.1 ((Fin.cons_right_injective (α := fun _ ↦ Fin 4) a) h),
      Set.ext fun y ↦ ?_⟩
    simp only [mem_neighborSet]
    by_cases hy0 : y 0 = a
    · have hcons : y = Fin.cons a (Fin.tail y) := by rw [← hy0, Fin.cons_self_tail]
      have h1 := sierpinskiGraph_succ_adj_of_head_eq (G := cycleGraph 4)
        (x := Fin.cons a u) (y := Fin.cons a (Fin.tail y)) rfl
      have h2 := sierpinskiGraph_succ_adj_of_head_eq (G := cycleGraph 4)
        (x := Fin.cons a w) (y := Fin.cons a (Fin.tail y)) rfl
      simp only [Fin.tail_cons] at h1 h2
      rw [hcons, h1, h2]
      simpa only [mem_neighborSet] using Set.ext_iff.mp huw_ft.2 (Fin.tail y)
    · exact ⟨fun h ↦ (not_adj_cons_of_ne_const hu1 hu3 hy0 h).elim,
        fun h ↦ (not_adj_cons_of_ne_const hw1 hw3 hy0 h).elim⟩

private lemma isTwin_sierpinskiGraph_cycleGraph_four_one_iff (u v : Fin 1 → Fin 4) :
    ((cycleGraph 4).sierpinskiGraph 1).IsTwin u v ↔ v 0 = u 0 + 2 := by
  let iso := sierpinskiGraphOneIso (cycleGraph 4)
  rw [← iso.isTwin_iff u v, sierpinskiGraphOneIso_apply, sierpinskiGraphOneIso_apply,
    isTwin_cycleGraph_four_iff]

/-- Exact classification of twins in `(cycleGraph 4).sierpinskiGraph 2`. -/
theorem isTwin_sierpinskiGraph_cycleGraph_four_two_iff (u v : Fin 2 → Fin 4) :
    ((cycleGraph 4).sierpinskiGraph 2).IsTwin u v ↔
      u 0 = v 0 ∧ v 1 = u 1 + 2 ∧ (u 1 = u 0 ∨ u 1 = u 0 + 2) := by
  have hu : u = Fin.cons (u 0) (Fin.tail u) := (Fin.cons_self_tail u).symm
  have hv : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
  conv_lhs => rw [hu, hv]
  rw [isTwin_sierpinskiGraph_cycleGraph_four_succ_cons_iff (le_refl 1),
    isTwin_sierpinskiGraph_cycleGraph_four_one_iff]
  have hconst : ∀ x : Fin 1 → Fin 4, ∀ c : Fin 4,
      (x ≠ Function.const (Fin 1) c ↔ x 0 ≠ c) := fun x c ↦
    ⟨fun h heq ↦ h (funext fun i ↦ by rw [Fin.eq_zero i]; exact heq),
      fun h heq ↦ h (congrFun heq 0)⟩
  have htu : (Fin.tail u) 0 = u 1 := rfl
  have htv : (Fin.tail v) 0 = v 1 := rfl
  simp only [hconst, htu, htv]
  have hfin : ∀ a x y : Fin 4,
      (y = x + 2 ∧ x ≠ a + 1 ∧ x ≠ a + 3 ∧ y ≠ a + 1 ∧ y ≠ a + 3) ↔
        (y = x + 2 ∧ (x = a ∨ x = a + 2)) := fun a x y ↦ by
    fin_cases a <;> fin_cases x <;> fin_cases y <;> decide
  exact and_congr_right fun _ ↦ hfin (u 0) (u 1) (v 1)

private lemma update_cons_last_eq {k : ℕ} (hk : 1 ≤ k) (a : Fin 4) (u : Fin k → Fin 4)
    (c : Fin 4) :
    Function.update (Fin.cons a u) ⟨k, Nat.lt_succ_self k⟩ c =
      Fin.cons (α := fun _ ↦ Fin 4) a
        (Function.update u ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ c) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    have hne : (0 : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ :=
      Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp; omega))
    simp [Function.update_of_ne hne]
  | succ j =>
    by_cases hj : j = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    · have hjs : j.succ = ⟨k, Nat.lt_succ_self k⟩ := by
        ext; have hv := congrArg Fin.val hj; dsimp at hv ⊢; omega
      rw [Fin.cons_succ, hjs, Function.update_self, hj, Function.update_self]
    · have hjs : j.succ ≠ ⟨k, Nat.lt_succ_self k⟩ := by
        intro heq; apply hj; ext; have hv := congrArg Fin.val heq; dsimp at hv ⊢; omega
      rw [Fin.cons_succ, Function.update_of_ne hj, Function.update_of_ne hjs]; rfl

/-- For `2 ≤ r`, any twin `v` of `u` in `(cycleGraph 4).sierpinskiGraph r` is obtained by
updating the last coordinate `r - 1` by adding `2` modulo `4`. -/
theorem eq_update_last_add_two_of_isTwin_sierpinskiGraph_cycleGraph_four {r : ℕ} (hr : 2 ≤ r)
    {u v : Fin r → Fin 4} (h : ((cycleGraph 4).sierpinskiGraph r).IsTwin u v) :
    v = Function.update u ⟨r - 1, Nat.sub_lt (Nat.zero_lt_of_lt hr) Nat.one_pos⟩
      (u ⟨r - 1, Nat.sub_lt (Nat.zero_lt_of_lt hr) Nat.one_pos⟩ + 2) := by
  induction r, hr using Nat.le_induction with
  | base =>
    obtain ⟨h0, h1, _⟩ := (isTwin_sierpinskiGraph_cycleGraph_four_two_iff u v).mp h
    funext i; fin_cases i <;> [exact h0.symm; exact h1]
  | succ k hk ih =>
    have hu : u = Fin.cons (u 0) (Fin.tail u) := (Fin.cons_self_tail u).symm
    have hv : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
    rw [hu, hv] at h
    obtain ⟨h0, htail, _, _, _, _⟩ :=
      (isTwin_sierpinskiGraph_cycleGraph_four_succ_cons_iff (by omega : 1 ≤ k) _ _ _ _).mp h
    have hsub_eq : (⟨k + 1 - 1, Nat.sub_lt (Nat.zero_lt_of_lt (Nat.le_succ_of_le hk))
        Nat.one_pos⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := by ext; simp
    have hlast : u ⟨k, Nat.lt_succ_self k⟩ =
        Fin.tail u ⟨k - 1, Nat.sub_lt (Nat.zero_lt_of_lt hk) Nat.one_pos⟩ := by
      have hidx : (⟨k - 1, Nat.sub_lt (Nat.zero_lt_of_lt hk) Nat.one_pos⟩ : Fin k).succ =
          ⟨k, Nat.lt_succ_self k⟩ := by ext; dsimp; omega
      change u ⟨k, Nat.lt_succ_self k⟩ = u (⟨k - 1, _⟩ : Fin k).succ; rw [hidx]
    conv_lhs => rw [hv, ih htail, ← h0]
    conv_rhs => rw [hsub_eq, hlast, hu]
    exact (update_cons_last_eq (by omega) (u 0) (Fin.tail u) _).symm

/-- For `1 ≤ r`, any twin `v` of `u` in `(cycleGraph 4).sierpinskiGraph (r + 1)` is obtained
by updating `Fin.last r` by adding `2` modulo `4`. -/
theorem eq_update_finLast_add_two_of_isTwin_sierpinskiGraph_cycleGraph_four {r : ℕ} (hr : 1 ≤ r)
    {u v : Fin (r + 1) → Fin 4} (h : ((cycleGraph 4).sierpinskiGraph (r + 1)).IsTwin u v) :
    v = Function.update u (Fin.last r) (u (Fin.last r) + 2) :=
  eq_update_last_add_two_of_isTwin_sierpinskiGraph_cycleGraph_four (by omega : 2 ≤ r + 1) h

/-- For `2 ≤ r`, both vertices in any twin pair of `(cycleGraph 4).sierpinskiGraph r` have
degree `2`. -/
theorem degree_eq_two_of_isTwin_sierpinskiGraph_cycleGraph_four {r : ℕ} (hr : 2 ≤ r)
    {u v : Fin r → Fin 4} (h : ((cycleGraph 4).sierpinskiGraph r).IsTwin u v) :
    ((cycleGraph 4).sierpinskiGraph r).degree u = 2 ∧
      ((cycleGraph 4).sierpinskiGraph r).degree v = 2 := by
  induction r, hr using Nat.le_induction with
  | base =>
    obtain ⟨h0, h1, h1c⟩ := (isTwin_sierpinskiGraph_cycleGraph_four_two_iff u v).mp h
    have hconst : ∀ x : Fin 1 → Fin 4, ∀ c : Fin 4, (x ≠ Function.const (Fin 1) c ↔ x 0 ≠ c) :=
      fun x c ↦ ⟨fun hn heq ↦ hn (funext fun i ↦ by rw [Fin.eq_zero i]; exact heq),
        fun hn heq ↦ hn (congrFun heq 0)⟩
    have hne : ∀ a x : Fin 4, x = a ∨ x = a + 2 → x ≠ a + 1 ∧ x ≠ a + 3 := fun a x hx ↦ by
      revert hx; fin_cases a <;> fin_cases x <;> decide
    obtain ⟨hu1, hu3⟩ := hne (u 0) (u 1) h1c
    have h1v : v 1 = v 0 ∨ v 1 = v 0 + 2 := by
      rw [h1, ← h0]; rcases h1c with hc | hc
      · right; rw [hc]
      · left; rw [hc]; generalize u 0 = a; fin_cases a <;> decide
    obtain ⟨hv1, hv3⟩ := hne (v 0) (v 1) h1v
    have hdeg1 : ∀ z : Fin 1 → Fin 4, ((cycleGraph 4).sierpinskiGraph 1).degree z = 2 := fun z ↦ by
      have hc : z = Function.const (Fin 1) (z 0) := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
      rw [hc]; exact degree_sierpinskiGraph_cycleGraph_four_const (le_refl 1) (z 0)
    rw [← Fin.cons_self_tail u, degree_sierpinskiGraph_cycleGraph_four_succ_cons_of_ne (u 0)
      ((hconst _ _).mpr hu1) ((hconst _ _).mpr hu3), hdeg1,
      ← Fin.cons_self_tail v, degree_sierpinskiGraph_cycleGraph_four_succ_cons_of_ne (v 0)
      ((hconst _ _).mpr hv1) ((hconst _ _).mpr hv3), hdeg1]
    exact ⟨rfl, rfl⟩
  | succ k hk ih =>
    have hu : u = Fin.cons (u 0) (Fin.tail u) := (Fin.cons_self_tail u).symm
    have hv : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
    rw [hu, hv] at h
    obtain ⟨h0, htail, hu1, hu3, hw1, hw3⟩ :=
      (isTwin_sierpinskiGraph_cycleGraph_four_succ_cons_iff (by omega : 1 ≤ k) _ _ _ _).mp h
    obtain ⟨hdu, hdv⟩ := ih htail
    rw [hu, degree_sierpinskiGraph_cycleGraph_four_succ_cons_of_ne _ hu1 hu3, hdu,
      hv, degree_sierpinskiGraph_cycleGraph_four_succ_cons_of_ne _ (h0 ▸ hw1) (h0 ▸ hw3), hdv]
    exact ⟨rfl, rfl⟩

/-- For `1 ≤ r` and `c : Fin 4`, the constant word `Function.const (Fin r) c` and its
last-coordinate opposite `Function.update (Function.const (Fin r) c) ⟨r - 1, _⟩ (c + 2)` are
twins in `(cycleGraph 4).sierpinskiGraph r`. -/
theorem isTwin_const_update_last_add_two_sierpinskiGraph_cycleGraph_four {r : ℕ} (hr : 1 ≤ r)
    (c : Fin 4) :
    ((cycleGraph 4).sierpinskiGraph r).IsTwin (Function.const (Fin r) c)
      (Function.update (Function.const (Fin r) c) ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ (c + 2)) := by
  induction r, hr using Nat.le_induction with
  | base => rw [isTwin_sierpinskiGraph_cycleGraph_four_one_iff]; simp
  | succ k hk ih =>
    have hconst_eq : Function.const (Fin (k + 1)) c =
        Fin.cons c (Function.const (Fin k) c) := by
      funext i; cases i using Fin.cases <;> rfl
    have hsub_eq : (⟨k + 1 - 1, Nat.sub_lt (Nat.zero_lt_of_lt (Nat.le_succ_of_le hk))
        Nat.one_pos⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := by ext; simp
    rw [hconst_eq, hsub_eq, update_cons_last_eq hk c (Function.const (Fin k) c) (c + 2),
      isTwin_sierpinskiGraph_cycleGraph_four_succ_cons_iff hk]
    have hne1 : c ≠ c + 1 := by fin_cases c <;> decide
    have hne3 : c ≠ c + 3 := by fin_cases c <;> decide
    have h21 : c + 2 ≠ c + 1 := by fin_cases c <;> decide
    have h23 : c + 2 ≠ c + 3 := by fin_cases c <;> decide
    refine ⟨rfl, ih,
      fun h ↦ hne1 (congrFun h ⟨0, hk⟩), fun h ↦ hne3 (congrFun h ⟨0, hk⟩),
      fun h ↦ h21 (by simpa using congrFun h ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩),
      fun h ↦ h23 (by simpa using congrFun h ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)⟩

end RecursiveTwins

/-! ### 3. Degree-`2` and `4`-cycle characterization (`2 ≤ r`) -/

section DegreeTwoAndFourCycle

private lemma degree_succ_eq_three_of_adj_of_head_ne {k : ℕ} (hk : 1 ≤ k)
    {u v : Fin (k + 1) → Fin 4} (h0 : u 0 ≠ v 0)
    (hadj : ((cycleGraph 4).sierpinskiGraph (k + 1)).Adj u v) :
    ((cycleGraph 4).sierpinskiGraph (k + 1)).degree v = 3 := by
  obtain ⟨hadj0, -, htv⟩ := (sierpinskiGraph_succ_adj_of_head_ne (G := cycleGraph 4) h0).mp hadj
  have htv_mem : Fin.tail v = Function.const (Fin k) (v 0 + 1) ∨
      Fin.tail v = Function.const (Fin k) (v 0 + 3) := by
    rcases (cycleGraph_four_adj_iff (v 0) (u 0)).mp hadj0.symm with h1 | h3
    · left; rw [htv, h1]
    · right; rw [htv, h3]
  rw [← Fin.cons_self_tail v, degree_sierpinskiGraph_cycleGraph_four_succ_cons_of_mem hk _ htv_mem]

/-- For `2 ≤ r`, no two adjacent vertices in `(cycleGraph 4).sierpinskiGraph r` both have
degree `2`. -/
theorem ne_degree_two_of_adj_sierpinskiGraph_cycleGraph_four {r : ℕ} (hr : 2 ≤ r)
    {u v : Fin r → Fin 4} (hadj : ((cycleGraph 4).sierpinskiGraph r).Adj u v)
    (hu : ((cycleGraph 4).sierpinskiGraph r).degree u = 2) :
    ((cycleGraph 4).sierpinskiGraph r).degree v ≠ 2 := by
  induction r, hr using Nat.le_induction with
  | base =>
    by_cases h0 : u 0 = v 0
    · have htail := (sierpinskiGraph_succ_adj_of_head_eq (G := cycleGraph 4) h0).mp hadj
      have hadj1 : (cycleGraph 4).Adj (u 1) (v 1) :=
        (sierpinskiGraphOneIso (cycleGraph 4)).map_adj_iff.mpr htail
      intro hv
      obtain ⟨hu1, hu3, _⟩ := tail_ne_const_of_degree_cons_eq_two (le_refl 1) (u 0)
        ((Fin.cons_self_tail u).symm ▸ hu)
      obtain ⟨hv1, hv3, _⟩ := tail_ne_const_of_degree_cons_eq_two (le_refl 1) (v 0)
        ((Fin.cons_self_tail v).symm ▸ hv)
      have hne : ∀ a : Fin 1 → Fin 4, ∀ c : Fin 4, a ≠ Function.const (Fin 1) c → a 0 ≠ c :=
        fun a c h heq ↦ h (funext fun i ↦ by rw [Fin.eq_zero i]; exact heq)
      have hu1' := hne _ _ hu1; have hu3' := hne _ _ hu3
      have hv1' := hne _ _ hv1; have hv3' := hne _ _ hv3
      change u 1 ≠ u 0 + 1 at hu1'; change u 1 ≠ u 0 + 3 at hu3'
      change v 1 ≠ v 0 + 1 at hv1'; change v 1 ≠ v 0 + 3 at hv3'
      rw [← h0] at hv1' hv3'
      revert hu1' hu3' hv1' hv3' hadj1
      generalize u 0 = a; generalize u 1 = b; generalize v 1 = c
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    · rw [degree_succ_eq_three_of_adj_of_head_ne (le_refl 1) h0 hadj]; decide
  | succ k hk ih =>
    by_cases h0 : u 0 = v 0
    · have htail := (sierpinskiGraph_succ_adj_of_head_eq (G := cycleGraph 4) h0).mp hadj
      obtain ⟨-, -, hdu⟩ := tail_ne_const_of_degree_cons_eq_two (by omega) (u 0)
        ((Fin.cons_self_tail u).symm ▸ hu)
      intro hv
      obtain ⟨-, -, hdv⟩ := tail_ne_const_of_degree_cons_eq_two (by omega) (v 0)
        ((Fin.cons_self_tail v).symm ▸ hv)
      exact ih htail hdu hdv
    · rw [degree_succ_eq_three_of_adj_of_head_ne (by omega) h0 hadj]; decide

private lemma isFalseTwin_of_deg2_fourCycle {r : ℕ} {u a b c : Fin r → Fin 4}
    (hdeg_u : ((cycleGraph 4).sierpinskiGraph r).degree u = 2)
    (hdeg_b : ((cycleGraph 4).sierpinskiGraph r).degree b = 2)
    (hub : u ≠ b) (hac : a ≠ c)
    (hua : ((cycleGraph 4).sierpinskiGraph r).Adj u a)
    (hab : ((cycleGraph 4).sierpinskiGraph r).Adj a b)
    (hbc : ((cycleGraph 4).sierpinskiGraph r).Adj b c)
    (hcu : ((cycleGraph 4).sierpinskiGraph r).Adj c u) :
    ((cycleGraph 4).sierpinskiGraph r).IsFalseTwin u b := by
  have hnu : ((cycleGraph 4).sierpinskiGraph r).neighborFinset u = {a, c} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]
      rcases hz with rfl | rfl <;> [exact hua; exact hcu.symm]
    · rw [card_neighborFinset_eq_degree, hdeg_u, Finset.card_pair hac]
  have hnb : ((cycleGraph 4).sierpinskiGraph r).neighborFinset b = {a, c} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]
      rcases hz with rfl | rfl <;> [exact hab.symm; exact hbc]
    · rw [card_neighborFinset_eq_degree, hdeg_b, Finset.card_pair hac]
  refine ⟨hub, Set.ext fun z ↦ ?_⟩
  rw [mem_neighborSet, mem_neighborSet, ← mem_neighborFinset, ← mem_neighborFinset, hnu, hnb]

private lemma fourCycle_deg2_index_eq_two {r : ℕ} (hr : 2 ≤ r)
    {f : cycleGraph 4 ↪g (cycleGraph 4).sierpinskiGraph r}
    (hdu : ((cycleGraph 4).sierpinskiGraph r).degree (f 0) = 2)
    {i : Fin 4} (hi0 : i ≠ 0) (hdi : ((cycleGraph 4).sierpinskiGraph r).degree (f i) = 2) :
    i = 2 := by
  fin_cases i
  · exact (hi0 rfl).elim
  · exfalso; exact ne_degree_two_of_adj_sierpinskiGraph_cycleGraph_four hr
      (f.map_adj_iff.mpr ((cycleGraph_four_adj_iff 0 1).mpr (Or.inl rfl))) hdu hdi
  · rfl
  · exfalso; exact ne_degree_two_of_adj_sierpinskiGraph_cycleGraph_four hr
      (f.map_adj_iff.mpr ((cycleGraph_four_adj_iff 0 3).mpr (Or.inr rfl))) hdu hdi

private def lastCoordCycleEmb {r : ℕ} (hr : 2 ≤ r) (u : Fin r → Fin 4) :
    cycleGraph 4 ↪g (cycleGraph 4).sierpinskiGraph r where
  toFun i := Function.update u ⟨r - 1, Nat.sub_lt (Nat.zero_lt_of_lt hr) Nat.one_pos⟩
    (u ⟨r - 1, Nat.sub_lt (Nat.zero_lt_of_lt hr) Nat.one_pos⟩ + i)
  inj' i j hij := by
    let last : Fin r := ⟨r - 1, Nat.sub_lt (Nat.zero_lt_of_lt hr) Nat.one_pos⟩
    have hval := congrFun hij last
    simp only [last, Function.update_self] at hval
    exact add_left_cancel hval
  map_rel_iff' {i j} := by
    let last : Fin r := ⟨r - 1, Nat.sub_lt (Nat.zero_lt_of_lt hr) Nat.one_pos⟩
    change ((cycleGraph 4).sierpinskiGraph r).Adj
        (Function.update u last (u last + i)) (Function.update u last (u last + j)) ↔
      (cycleGraph 4).Adj i j
    constructor
    · intro hadj; obtain ⟨p, _, hadjp, _⟩ := sierpinskiGraph_adj_iff.mp hadj
      have hp_le : p ≤ last := Fin.le_def.mpr (by dsimp [last]; have := p.isLt; omega)
      rcases eq_or_lt_of_le hp_le with rfl | hplt
      · simp only [Function.update_self] at hadjp; rw [cycleGraph_four_adj_iff] at hadjp ⊢
        rcases hadjp with h1 | h3
        · exact Or.inl (add_left_cancel (by rw [← add_assoc]; exact h1))
        · exact Or.inr (add_left_cancel (by rw [← add_assoc]; exact h3))
      · have hne := Fin.ne_of_lt hplt
        rw [Function.update_of_ne hne, Function.update_of_ne hne] at hadjp
        exact ((cycleGraph 4).loopless.irrefl _ hadjp).elim
    · intro hij; rw [sierpinskiGraph_adj_iff]
      refine ⟨last, fun q hq ↦ ?_, ?_, fun q hq ↦ ?_⟩
      · have hne := Fin.ne_of_lt hq; rw [Function.update_of_ne hne, Function.update_of_ne hne]
      · simp only [Function.update_self]; rw [cycleGraph_four_adj_iff] at hij ⊢
        rcases hij with rfl | rfl <;> [left; right] <;> exact (add_assoc _ _ _).symm
      · exfalso; have hq_lt := q.isLt; have hval := Fin.lt_def.mp hq
        dsimp [last] at hval; omega

/-- For `2 ≤ r`, a vertex `u` of `(cycleGraph 4).sierpinskiGraph r` is a twin vertex if and only
if `u` has degree `2` and lies in an embedded `4`-cycle containing another vertex of degree `2`. -/
theorem isTwinVertex_sierpinskiGraph_cycleGraph_four_iff_degree_two_and_fourCycle {r : ℕ}
    (hr : 2 ≤ r) (u : Fin r → Fin 4) :
    ((cycleGraph 4).sierpinskiGraph r).IsTwinVertex u ↔
      ((cycleGraph 4).sierpinskiGraph r).degree u = 2 ∧
        ∃ f : cycleGraph 4 ↪g (cycleGraph 4).sierpinskiGraph r,
          f 0 = u ∧ ∃ i : Fin 4, i ≠ 0 ∧ ((cycleGraph 4).sierpinskiGraph r).degree (f i) = 2 := by
  constructor
  · rintro ⟨v, huv⟩
    obtain ⟨hdu, hdv⟩ := degree_eq_two_of_isTwin_sierpinskiGraph_cycleGraph_four hr huv
    have hv_eq := eq_update_last_add_two_of_isTwin_sierpinskiGraph_cycleGraph_four hr huv
    refine ⟨hdu, lastCoordCycleEmb hr u, ?_, 2, by decide, ?_⟩
    · funext j; change Function.update u _ (u _ + 0) j = u j; simp
    · have hf2 : lastCoordCycleEmb hr u 2 = v := by rw [hv_eq]; rfl
      rw [hf2]; exact hdv
  · rintro ⟨hdeg_u, f, hf0, i, hi0, hdeg_fi⟩
    obtain rfl := fourCycle_deg2_index_eq_two hr (hf0.symm ▸ hdeg_u) hi0 hdeg_fi
    exact ⟨f 2, Or.inl (isFalseTwin_of_deg2_fourCycle hdeg_u hdeg_fi
      (hf0 ▸ f.injective.ne (by decide : (0 : Fin 4) ≠ 2))
      (f.injective.ne (by decide : (1 : Fin 4) ≠ 3))
      (hf0 ▸ f.map_adj_iff.mpr ((cycleGraph_four_adj_iff 0 1).mpr (Or.inl rfl)))
      (f.map_adj_iff.mpr ((cycleGraph_four_adj_iff 1 2).mpr (Or.inl rfl)))
      (f.map_adj_iff.mpr ((cycleGraph_four_adj_iff 2 3).mpr (Or.inl rfl)))
      (hf0 ▸ f.map_adj_iff.mpr ((cycleGraph_four_adj_iff 3 0).mpr (Or.inl rfl))))⟩

/-- Explicit `4`-vertex cycle characterization of twin vertices in
`(cycleGraph 4).sierpinskiGraph r` for `2 ≤ r`. -/
theorem isTwinVertex_sierpinskiGraph_cycleGraph_four_iff_degree_two_and_cycle_verts {r : ℕ}
    (hr : 2 ≤ r) (u : Fin r → Fin 4) :
    ((cycleGraph 4).sierpinskiGraph r).IsTwinVertex u ↔
      ((cycleGraph 4).sierpinskiGraph r).degree u = 2 ∧
        ∃ a b c : Fin r → Fin 4,
          u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
          ((cycleGraph 4).sierpinskiGraph r).Adj u a ∧
          ((cycleGraph 4).sierpinskiGraph r).Adj a b ∧
          ((cycleGraph 4).sierpinskiGraph r).Adj b c ∧
          ((cycleGraph 4).sierpinskiGraph r).Adj c u ∧
          (((cycleGraph 4).sierpinskiGraph r).degree a = 2 ∨
            ((cycleGraph 4).sierpinskiGraph r).degree b = 2 ∨
            ((cycleGraph 4).sierpinskiGraph r).degree c = 2) := by
  constructor
  · intro htw
    obtain ⟨hdu, f, hf0, i, hi0, hdi⟩ :=
      (isTwinVertex_sierpinskiGraph_cycleGraph_four_iff_degree_two_and_fourCycle hr u).mp htw
    obtain rfl := fourCycle_deg2_index_eq_two hr (hf0.symm ▸ hdu) hi0 hdi
    refine ⟨hdu, f 1, f 2, f 3, hf0 ▸ f.injective.ne (by decide),
      hf0 ▸ f.injective.ne (by decide), hf0 ▸ f.injective.ne (by decide),
      f.injective.ne (by decide), f.injective.ne (by decide), f.injective.ne (by decide),
      hf0 ▸ f.map_adj_iff.mpr ((cycleGraph_four_adj_iff 0 1).mpr (Or.inl rfl)),
      f.map_adj_iff.mpr ((cycleGraph_four_adj_iff 1 2).mpr (Or.inl rfl)),
      f.map_adj_iff.mpr ((cycleGraph_four_adj_iff 2 3).mpr (Or.inl rfl)),
      hf0 ▸ f.map_adj_iff.mpr ((cycleGraph_four_adj_iff 3 0).mpr (Or.inl rfl)),
      Or.inr (Or.inl hdi)⟩
  · rintro ⟨hdu, a, b, c, -, hub, -, -, hac, -, hua, hab, hbc, hcu, hda | hdb | hdc⟩
    · exact (ne_degree_two_of_adj_sierpinskiGraph_cycleGraph_four hr hua hdu hda).elim
    · exact ⟨b, Or.inl (isFalseTwin_of_deg2_fourCycle hdu hdb hub hac hua hab hbc hcu)⟩
    · exact (ne_degree_two_of_adj_sierpinskiGraph_cycleGraph_four hr hcu.symm hdu hdc).elim

end DegreeTwoAndFourCycle

/-! ### 4. Twin sets, cardinality, and exact counts (`2 ≤ r`) -/

section TwinCounts

private lemma twinClass_eq_pair_of_isTwin {r : ℕ} (hr : 2 ≤ r) {u w : Fin r → Fin 4}
    (huw : ((cycleGraph 4).sierpinskiGraph r).IsTwin u w) :
    {v : Fin r → Fin 4 | ((cycleGraph 4).sierpinskiGraph r).twinSetoid.r u v} = {u, w} := by
  have hw := eq_update_last_add_two_of_isTwin_sierpinskiGraph_cycleGraph_four hr huw
  ext v
  simp only [Set.mem_ofPred_eq, twinSetoid_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.elim (fun heq ↦ Or.inl heq.symm) fun huv ↦ Or.inr
      ((eq_update_last_add_two_of_isTwin_sierpinskiGraph_cycleGraph_four hr huv).trans hw.symm),
    fun h ↦ h.elim (fun heq ↦ Or.inl heq.symm) fun hvw ↦ Or.inr (hvw ▸ huw)⟩

/-- For `2 ≤ r`, every twin set of `(cycleGraph 4).sierpinskiGraph r` has cardinality `2`. -/
theorem forall_mem_twinSets_ncard_eq_two_sierpinskiSquare {r : ℕ} (hr : 2 ≤ r)
    {C : Set (Fin r → Fin 4)} (hC : C ∈ ((cycleGraph 4).sierpinskiGraph r).twinSets) :
    C.ncard = 2 := by
  obtain ⟨u, ⟨w, huw⟩, rfl⟩ := hC
  rw [twinClass_eq_pair_of_isTwin hr huw, Set.ncard_pair huw.ne]

/-- For `1 ≤ r` and `c : Fin 4`, `Function.const (Fin r) c` is a twin vertex of
`(cycleGraph 4).sierpinskiGraph r`. -/
theorem isTwinVertex_const_sierpinskiGraph_cycleGraph_four {r : ℕ} (hr : 1 ≤ r) (c : Fin 4) :
    ((cycleGraph 4).sierpinskiGraph r).IsTwinVertex (Function.const (Fin r) c) :=
  ⟨_, isTwin_const_update_last_add_two_sierpinskiGraph_cycleGraph_four hr c⟩

/-- For `2 ≤ r` and `a : Fin 4`, `Function.const (Fin r) (a + 1)` and
`Function.const (Fin r) (a + 3)` belong to distinct twin sets of
`(cycleGraph 4).sierpinskiGraph r`. -/
theorem distinct_twinSet_const_add_one_add_three_sierpinskiGraph_cycleGraph_four {r : ℕ}
    (hr : 2 ≤ r) (a : Fin 4) :
    ∃ C₁ ∈ ((cycleGraph 4).sierpinskiGraph r).twinSets,
      ∃ C₃ ∈ ((cycleGraph 4).sierpinskiGraph r).twinSets,
        C₁ ≠ C₃ ∧ Function.const (Fin r) (a + 1) ∈ C₁ ∧ Function.const (Fin r) (a + 3) ∈ C₃ := by
  let G := (cycleGraph 4).sierpinskiGraph r
  let C₁ : Set (Fin r → Fin 4) := {v | G.twinSetoid.r (Function.const (Fin r) (a + 1)) v}
  let C₃ : Set (Fin r → Fin 4) := {v | G.twinSetoid.r (Function.const (Fin r) (a + 3)) v}
  refine ⟨C₁, ⟨_, isTwinVertex_const_sierpinskiGraph_cycleGraph_four (by omega) (a + 1), rfl⟩,
    C₃, ⟨_, isTwinVertex_const_sierpinskiGraph_cycleGraph_four (by omega) (a + 3), rfl⟩, ?_,
    G.twinSetoid.refl _, G.twinSetoid.refl _⟩
  intro heq
  have hmem : Function.const (Fin r) (a + 3) ∈ C₁ :=
    heq ▸ (G.twinSetoid.refl _ : Function.const (Fin r) (a + 3) ∈ C₃)
  rcases (twinSetoid_iff G _ _).mp hmem with h0 | htw
  · exact cycleGraph_four_add_one_ne_add_three a (congrFun h0 ⟨0, Nat.zero_lt_of_lt hr⟩)
  · exact cycleGraph_four_add_one_ne_add_three a
      (head_eq_of_isTwin_sierpinskiGraph_cycleGraph_four hr htw)

private lemma twinClass_cons_eq_image {r : ℕ} (hr : 2 ≤ r) (a : Fin 4) {u v : Fin r → Fin 4}
    (huv : ((cycleGraph 4).sierpinskiGraph r).IsTwin u v)
    (hu1 : u ≠ Function.const (Fin r) (a + 1)) (hu3 : u ≠ Function.const (Fin r) (a + 3))
    (hv1 : v ≠ Function.const (Fin r) (a + 1)) (hv3 : v ≠ Function.const (Fin r) (a + 3)) :
    {w : Fin (r + 1) → Fin 4 |
        ((cycleGraph 4).sierpinskiGraph (r + 1)).twinSetoid.r (Fin.cons a u) w} =
      Fin.cons a '' {z : Fin r → Fin 4 | ((cycleGraph 4).sierpinskiGraph r).twinSetoid.r u z} := by
  have hcons_tw : ((cycleGraph 4).sierpinskiGraph (r + 1)).IsTwin (Fin.cons a u) (Fin.cons a v) :=
    (isTwin_sierpinskiGraph_cycleGraph_four_succ_cons_iff (by omega : 1 ≤ r) _ _ _ _).mpr
      ⟨rfl, huv, hu1, hu3, hv1, hv3⟩
  rw [twinClass_eq_pair_of_isTwin hr huv, twinClass_eq_pair_of_isTwin (by omega) hcons_tw,
    Set.image_pair]

/-- For `2 ≤ r`, the twin sets of `(cycleGraph 4).sierpinskiGraph (r + 1)` are the disjoint union
over `a : Fin 4` of the `Fin.cons a`-images of twin sets of `(cycleGraph 4).sierpinskiGraph r`
avoiding `Function.const (Fin r) (a + 1)` and `Function.const (Fin r) (a + 3)`. -/
theorem twinSets_sierpinskiGraph_cycleGraph_four_succ {r : ℕ} (hr : 2 ≤ r) :
    ((cycleGraph 4).sierpinskiGraph (r + 1)).twinSets =
      ⋃ a : Fin 4, (fun D : Set (Fin r → Fin 4) ↦ Fin.cons a '' D) ''
        {D ∈ ((cycleGraph 4).sierpinskiGraph r).twinSets |
          Function.const (Fin r) (a + 1) ∉ D ∧ Function.const (Fin r) (a + 3) ∉ D} := by
  let G := (cycleGraph 4).sierpinskiGraph r
  ext C; simp only [mem_twinSets, isTwinSet_iff, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨y, hxy⟩, rfl⟩
    have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    rw [hx, (Fin.cons_self_tail y).symm] at hxy
    obtain ⟨_, htail, hx1, hx3, hy1, hy3⟩ :=
      (isTwin_sierpinskiGraph_cycleGraph_four_succ_cons_iff (by omega : 1 ≤ r) _ _ _ _).mp hxy
    let D : Set (Fin r → Fin 4) := {z | G.twinSetoid.r (Fin.tail x) z}
    have hD_pair : D = {Fin.tail x, Fin.tail y} := twinClass_eq_pair_of_isTwin hr htail
    refine ⟨x 0, D, ⟨⟨Fin.tail x, ⟨Fin.tail y, htail⟩, rfl⟩,
      by rw [hD_pair]; rintro (h | h) <;> [exact hx1 h.symm; exact hy1 h.symm],
      by rw [hD_pair]; rintro (h | h) <;> [exact hx3 h.symm; exact hy3 h.symm]⟩, ?_⟩
    rw [← twinClass_cons_eq_image hr (x 0) htail hx1 hx3 hy1 hy3, ← hx]
  · rintro ⟨a, D, ⟨⟨u, ⟨v, huv⟩, rfl⟩, hD1, hD3⟩, rfl⟩
    have hu1 : u ≠ Function.const (Fin r) (a + 1) := fun h ↦ hD1 (h ▸ G.twinSetoid.refl u)
    have hu3 : u ≠ Function.const (Fin r) (a + 3) := fun h ↦ hD3 (h ▸ G.twinSetoid.refl u)
    have hv1 : v ≠ Function.const (Fin r) (a + 1) := fun h ↦ hD1 (h ▸ Or.inr huv)
    have hv3 : v ≠ Function.const (Fin r) (a + 3) := fun h ↦ hD3 (h ▸ Or.inr huv)
    exact ⟨Fin.cons a u, ⟨Fin.cons a v,
      (isTwin_sierpinskiGraph_cycleGraph_four_succ_cons_iff (by omega : 1 ≤ r) _ _ _ _).mpr
        ⟨rfl, huv, hu1, hu3, hv1, hv3⟩⟩,
      (twinClass_cons_eq_image hr a huv hu1 hu3 hv1 hv3).symm⟩

private lemma two_le_ncard_twinSets_sierpinskiGraph_cycleGraph_four {r : ℕ} (hr : 2 ≤ r) :
    2 ≤ ((cycleGraph 4).sierpinskiGraph r).twinSets.ncard := by
  obtain ⟨C₁, hC₁, C₃, hC₃, hne, -, -⟩ :=
    distinct_twinSet_const_add_one_add_three_sierpinskiGraph_cycleGraph_four hr 0
  have hsub : ({C₁, C₃} : Set (Set (Fin r → Fin 4))) ⊆
      ((cycleGraph 4).sierpinskiGraph r).twinSets := by rintro C (rfl | rfl) <;> assumption
  simpa [Set.ncard_pair hne] using Set.ncard_le_ncard hsub (Set.toFinite _)

/-- For `2 ≤ r`, the number of twin sets of `(cycleGraph 4).sierpinskiGraph (r + 1)` satisfies
`k_{r+1} = 4 * (k_r - 2)`. -/
theorem ncard_twinSets_sierpinskiGraph_cycleGraph_four_succ {r : ℕ} (hr : 2 ≤ r) :
    ((cycleGraph 4).sierpinskiGraph (r + 1)).twinSets.ncard =
      4 * (((cycleGraph 4).sierpinskiGraph r).twinSets.ncard - 2) := by
  let G := (cycleGraph 4).sierpinskiGraph r
  let piece (a : Fin 4) : Set (Set (Fin (r + 1) → Fin 4)) :=
    Set.image (Fin.cons (α := fun _ ↦ Fin 4) a) ''
      {D ∈ G.twinSets | Function.const (Fin r) (a + 1) ∉ D ∧ Function.const (Fin r) (a + 3) ∉ D}
  have hpiece_card : ∀ a : Fin 4, (piece a).ncard = G.twinSets.ncard - 2 := fun a ↦ by
    obtain ⟨C₁, hC₁, C₃, hC₃, hne, h1_mem, h3_mem⟩ :=
      distinct_twinSet_const_add_one_add_three_sierpinskiGraph_cycleGraph_four hr a
    have hfilt_eq : {D ∈ G.twinSets | Function.const (Fin r) (a + 1) ∉ D ∧
        Function.const (Fin r) (a + 3) ∉ D} = G.twinSets \ {C₁, C₃} := by
      ext D; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      refine ⟨fun ⟨hD, hD1, hD3⟩ ↦ ⟨hD, fun h ↦ hD1 (h ▸ h1_mem), fun h ↦ hD3 (h ▸ h3_mem)⟩,
        fun ⟨hD, hDC1, hDC3⟩ ↦ ⟨hD, fun h1 ↦ hDC1 ?_, fun h3 ↦ hDC3 ?_⟩⟩
      · exact G.pairwiseDisjoint_twinSets.eq hD hC₁ (Set.not_disjoint_iff.mpr ⟨_, h1, h1_mem⟩)
      · exact G.pairwiseDisjoint_twinSets.eq hD hC₃ (Set.not_disjoint_iff.mpr ⟨_, h3, h3_mem⟩)
    have hinj : Function.Injective (Set.image (Fin.cons (n := r) (α := fun _ ↦ Fin 4) a)) :=
      (Fin.cons_right_injective (n := r) (α := fun _ ↦ Fin 4) a).image_injective
    have hsub : ({C₁, C₃} : Set (Set (Fin r → Fin 4))) ⊆ G.twinSets := by
      rintro D (rfl | rfl) <;> assumption
    rw [show piece a = Set.image (Fin.cons (n := r) (α := fun _ ↦ Fin 4) a) ''
        {D ∈ G.twinSets | Function.const (Fin r) (a + 1) ∉ D ∧
          Function.const (Fin r) (a + 3) ∉ D} from rfl,
      Set.ncard_image_of_injective _ hinj, hfilt_eq,
      Set.ncard_sdiff hsub (Set.toFinite _), Set.ncard_pair hne]
  have hdisj : Pairwise fun a b : Fin 4 ↦ Disjoint (piece a) (piece b) := by
    intro a b hab; rw [Set.disjoint_left]; rintro C ⟨D₁, ⟨hD₁, -⟩, rfl⟩ ⟨D₂, -, heq⟩
    have hne1 : D₁.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hemp ↦ by
      have h2 := two_le_ncard_of_mem_twinSets hD₁; simp [hemp] at h2
    obtain ⟨u, hu⟩ := hne1
    have hmem : Fin.cons (n := r) (α := fun _ ↦ Fin 4) a u ∈
        Fin.cons (n := r) (α := fun _ ↦ Fin 4) b '' D₂ := by
      rw [heq]; exact Set.mem_image_of_mem _ hu
    obtain ⟨w, -, hw⟩ := hmem; exact hab (congrFun hw 0).symm
  rw [twinSets_sierpinskiGraph_cycleGraph_four_succ hr]
  have hfin_union : ∀ s : Finset (Fin 4),
      (⋃ a ∈ s, piece a).ncard = ∑ a ∈ s, (piece a).ncard := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.set_biUnion_insert, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _),
        Finset.sum_insert has, ih]
      rw [Set.disjoint_iUnion_right]; intro b; rw [Set.disjoint_iUnion_right]; intro hb
      exact hdisj (fun h ↦ has (h ▸ hb))
  have huniv : (⋃ a : Fin 4, piece a) = ⋃ a ∈ (Finset.univ : Finset (Fin 4)), piece a := by
    ext C; simp
  rw [huniv, hfin_union Finset.univ]
  change ∑ a : Fin 4, (piece a).ncard = 4 * (G.twinSets.ncard - 2)
  simp [hpiece_card]

private lemma ncard_twinSets_sierpinskiGraph_cycleGraph_four_two :
    ((cycleGraph 4).sierpinskiGraph 2).twinSets.ncard = 4 := by
  let G := (cycleGraph 4).sierpinskiGraph 2
  let pair (a : Fin 4) : Set (Fin 2 → Fin 4) :=
    {Function.const (Fin 2) a, Function.update (Function.const (Fin 2) a) 1 (a + 2)}
  have hpair_twin : ∀ a : Fin 4,
      G.IsTwin (Function.const (Fin 2) a)
        (Function.update (Function.const (Fin 2) a) 1 (a + 2)) :=
    isTwin_const_update_last_add_two_sierpinskiGraph_cycleGraph_four (by decide)
  have hsets : G.twinSets = Set.range pair := by
    ext C; simp only [mem_twinSets, isTwinSet_iff, Set.mem_range]
    constructor
    · rintro ⟨u, ⟨v, huv⟩, rfl⟩
      obtain ⟨h0, h1, hu1⟩ := (isTwin_sierpinskiGraph_cycleGraph_four_two_iff u v).mp huv
      rw [twinClass_eq_pair_of_isTwin (le_refl 2) huv]
      let a := u 0; refine ⟨a, ?_⟩
      rcases hu1 with hu1' | hu1'
      · have hv1 : v 1 = a + 2 := by rw [h1, hu1']
        rw [show u = Function.const (Fin 2) a from
            funext fun i ↦ by fin_cases i <;> [rfl; exact hu1'],
          show v = Function.update (Function.const (Fin 2) a) 1 (a + 2) from
            funext fun i ↦ by fin_cases i <;> [exact h0.symm; exact hv1]]
      · have hv1 : v 1 = a := by
          rw [h1, hu1']; change a + 2 + 2 = a; generalize a = c; fin_cases c <;> decide
        rw [show u = Function.update (Function.const (Fin 2) a) 1 (a + 2) from
            funext fun i ↦ by fin_cases i <;> [rfl; exact hu1'],
          show v = Function.const (Fin 2) a from
            funext fun i ↦ by fin_cases i <;> [exact h0.symm; exact hv1],
          Set.pair_comm]
    · rintro ⟨a, rfl⟩
      exact ⟨Function.const (Fin 2) a, ⟨_, hpair_twin a⟩,
        (twinClass_eq_pair_of_isTwin (le_refl 2) (hpair_twin a)).symm⟩
  have hinj : Function.Injective pair := fun a b hab ↦ by
    have ha : Function.const (Fin 2) a ∈ pair a := Set.mem_insert _ _
    rw [hab] at ha; rcases ha with h | h <;> exact congrFun h 0
  rw [hsets, Set.ncard_range_of_injective hinj, Nat.card_fin]

/-- Exact number of twin sets of `(cycleGraph 4).sierpinskiGraph r` for `2 ≤ r`. -/
theorem ncard_twinSets_sierpinskiGraph_cycleGraph_four {r : ℕ} (hr : 2 ≤ r) :
    ((cycleGraph 4).sierpinskiGraph r).twinSets.ncard = 4 * (2 + 4 ^ (r - 2)) / 3 := by
  have h3 : 3 * ((cycleGraph 4).sierpinskiGraph r).twinSets.ncard = 4 * (2 + 4 ^ (r - 2)) := by
    induction r, hr using Nat.le_induction with
    | base => rw [ncard_twinSets_sierpinskiGraph_cycleGraph_four_two]; norm_num
    | succ k hk ih =>
      have hsucc := ncard_twinSets_sierpinskiGraph_cycleGraph_four_succ hk
      have h2le := two_le_ncard_twinSets_sierpinskiGraph_cycleGraph_four hk
      have hpow : 4 ^ (k + 1 - 2) = 4 * 4 ^ (k - 2) := by
        rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ']
      rw [hsucc, hpow]; omega
  omega

/-- Exact number of twin vertices of `(cycleGraph 4).sierpinskiGraph r` for `2 ≤ r`. -/
theorem ncard_twinVertices_sierpinskiGraph_cycleGraph_four {r : ℕ} (hr : 2 ≤ r) :
    ((cycleGraph 4).sierpinskiGraph r).twinVertices.ncard = 8 * (2 + 4 ^ (r - 2)) / 3 := by
  let G := (cycleGraph 4).sierpinskiGraph r
  let T := (Set.toFinite G.twinSets).toFinset
  have hpart : (T : Set (Set (Fin r → Fin 4))) = G.twinSets := Set.Finite.coe_toFinset _
  have hdisj : (T : Set (Set (Fin r → Fin 4))).PairwiseDisjoint
      fun C ↦ (Set.toFinite C).toFinset := fun C₁ hC₁ C₂ hC₂ hne ↦ by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro x hx₁ hx₂; rw [Set.Finite.mem_toFinset] at hx₁ hx₂
    exact Set.disjoint_left.mp (G.pairwiseDisjoint_twinSets (hpart ▸ hC₁) (hpart ▸ hC₂) hne)
      hx₁ hx₂
  have hbi : ((T.biUnion fun C ↦ (Set.toFinite C).toFinset : Finset (Fin r → Fin 4)) :
      Set (Fin r → Fin 4)) = G.twinVertices := by
    ext x; simp only [Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, Set.Finite.mem_toFinset]
    rw [← G.sUnion_twinSets, Set.mem_sUnion, ← hpart]
    exact ⟨fun ⟨C, hCT, hxC⟩ ↦ ⟨C, hCT, hxC⟩, fun ⟨C, hCT, hxC⟩ ↦ ⟨C, hCT, hxC⟩⟩
  have htw_card : G.twinVertices.ncard = 2 * G.twinSets.ncard := by
    rw [← hbi, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
    have hsum2 : ∑ C ∈ T, (Set.toFinite C).toFinset.card = ∑ _C ∈ T, 2 :=
      Finset.sum_congr rfl fun C hC ↦ by
        rw [← Set.ncard_coe_finset (Set.toFinite C).toFinset, Set.Finite.coe_toFinset]
        exact forall_mem_twinSets_ncard_eq_two_sierpinskiSquare hr (hpart ▸ Finset.mem_coe.mpr hC)
    rw [hsum2, Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset T, hpart, mul_comm]
  have hsets := ncard_twinSets_sierpinskiGraph_cycleGraph_four hr
  have hdiv : 3 ∣ 4 * (2 + 4 ^ (r - 2)) := by
    have hmod : ∀ m : ℕ, (2 + 4 ^ m) % 3 = 0 := fun m ↦ by
      induction m with | zero => decide | succ m ih => rw [pow_succ]; omega
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero (hmod (r - 2))) 4
  have h3_sets : 3 * G.twinSets.ncard = 4 * (2 + 4 ^ (r - 2)) := by
    rw [hsets]; exact Nat.mul_div_cancel' hdiv
  rw [htw_card]; omega

end TwinCounts

/-! ### 5. Concrete witnesses and boundary sharpness -/

section Witnesses

/-- Sharpness witness at `r = 1`: `fun _ ↦ 0` and `fun _ ↦ 2` are twins in
`(cycleGraph 4).sierpinskiGraph 1` with distinct `0`-th entries (`2 ≤ r` is sharp for prefix-block
containment). -/
theorem isTwin_sierpinskiGraph_cycleGraph_four_one_zero_two :
    ((cycleGraph 4).sierpinskiGraph 1).IsTwin (Function.const (Fin 1) 0)
        (Function.const (Fin 1) 2) ∧
      Function.const (Fin 1) (0 : Fin 4) 0 ≠ Function.const (Fin 1) (2 : Fin 4) 0 := by
  refine ⟨(isTwin_sierpinskiGraph_cycleGraph_four_one_iff _ _).mpr rfl, by decide⟩

/-- Concrete twin-set count on `(cycleGraph 4).sierpinskiGraph 3`: `8` twin sets. -/
theorem ncard_twinSets_sierpinskiGraph_cycleGraph_four_three :
    ((cycleGraph 4).sierpinskiGraph 3).twinSets.ncard = 8 := by
  rw [ncard_twinSets_sierpinskiGraph_cycleGraph_four (by decide)]; norm_num

/-- Concrete twin-vertex count on `(cycleGraph 4).sierpinskiGraph 3`: `16` twin vertices. -/
theorem ncard_twinVertices_sierpinskiGraph_cycleGraph_four_three :
    ((cycleGraph 4).sierpinskiGraph 3).twinVertices.ncard = 16 := by
  rw [ncard_twinVertices_sierpinskiGraph_cycleGraph_four (by decide)]; norm_num

end Witnesses

end Papers.arxiv_2404_00771
