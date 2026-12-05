module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Spectral conditions
   implying the existence of doubly chorded cycles without or with constraints",
   arXiv:2406.17820, https://arxiv.org/abs/2406.17820. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17820.ConstrainedMaxReduce

import Mathlib.Tactic.FinCases

/-!
# Section 4 Case 3.2.1: Eliminating `partX0Star = ∅`, `partX0Prime.Nonempty`, `partY1.Nonempty`

Formalizes Section 4 Case 3.2.1 (`\label{double2}`, `main.tex` lines 1010–1053) of Xu and Zhou
(`arXiv:2406.17820`, under standard Lean axioms), plus shared cycle/partition helpers
(`nodup_four_of`, `nodup_six_of`, `nodup_seven_of`, `hasDCC1_cycle6`, `hasDCC1_cycle7`):

* **Common-`Y`-neighbor (`case321_common_Y`)**: eliminates `2 ≤ |Y*|` via `(1, 2, 2)` cut-vertex
  cycles, then splits off `graphF2 |X₀'|` on `{u} ∪ N_G[w]` at `u` against `graphK11 (4 + |X₀'|)`.
* **Disjoint-`Y` (`case321_disjoint_Y`)**: uses `part_eq1_slack_of_partX0Prime_nonempty` (`≤ 5`),
  kills `|Y₁| = 1` by adding edge `v₂ w`, and kills `(|X₀'|, |Y₁|) = (1, 2)` via `graphH321`,
  `graphH321B0`, and `graphH321B1` against `graphK11 6`.
-/

public section

namespace Papers.arxiv_2406_17820

open SimpleGraph
open scoped Matrix

/-! ### 1. Cycle, Partition, and Isomorphism Helpers -/

section Helpers

/-- Pairwise distinctness of four vertices yields `[a, b, c, d].Nodup`. -/
lemma nodup_four_of {V : Type*} {a b c d : V} (h1 : a ≠ b ∧ a ≠ c ∧ a ≠ d)
    (h2 : b ≠ c ∧ b ≠ d) (h3 : c ≠ d) : [a, b, c, d].Nodup := by
  simpa [List.nodup_cons, not_or] using ⟨h1, h2, h3⟩

/-- Pairwise distinctness of six vertices yields `[a, b, c, d, e, f].Nodup`. -/
lemma nodup_six_of {V : Type*} {a b c d e f : V}
    (h : (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f) ∧ (b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f) ∧
      (c ≠ d ∧ c ≠ e ∧ c ≠ f) ∧ (d ≠ e ∧ d ≠ f) ∧ e ≠ f) : [a, b, c, d, e, f].Nodup := by
  simpa [List.nodup_cons, not_or] using h

/-- Pairwise distinctness of seven vertices yields `[a, b, c, d, e, f, g].Nodup`. -/
lemma nodup_seven_of {V : Type*} {a b c d e f g : V}
    (h : (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ a ≠ g) ∧
      (b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧ b ≠ g) ∧ (c ≠ d ∧ c ≠ e ∧ c ≠ f ∧ c ≠ g) ∧
      (d ≠ e ∧ d ≠ f ∧ d ≠ g) ∧ (e ≠ f ∧ e ≠ g) ∧ f ≠ g) :
    [a, b, c, d, e, f, g].Nodup := by
  simpa [List.nodup_cons, not_or] using h

private lemma hasDCC1_of_isPath_four {V : Type*} {G : SimpleGraph V} {a y : V} {q : G.Walk a y}
    (hq : q.IsPath) (hlen : 2 ≤ q.length) (hya : G.Adj y a) (v : V) (hv : v ∈ q.support)
    {w₁ w₂ w₃ w₄ : V} (hnd : [w₁, w₂, w₃, w₄].Nodup) (hm₁ : w₁ ∈ q.support)
    (hm₂ : w₂ ∈ q.support) (hm₃ : w₃ ∈ q.support) (hm₄ : w₄ ∈ q.support) (ha₁ : G.Adj v w₁)
    (ha₂ : G.Adj v w₂) (ha₃ : G.Adj v w₃) (ha₄ : G.Adj v w₄) : HasDCC1 G := by
  classical
  refine hasDCC1_of_cycle_four_neighbors (v := v) (isCycle_cons_of_isPath hq hlen hya)
    (List.mem_cons_of_mem _ hv) [w₁, w₂, w₃, w₄].toFinset
    (by rw [List.toFinset_card_of_nodup hnd]; rfl) fun w hw ↦ ?_
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  exacts [⟨by simp [hm₁], ha₁⟩, ⟨by simp [hm₂], ha₂⟩, ⟨by simp [hm₃], ha₃⟩,
    ⟨by simp [hm₄], ha₄⟩]

/-- A 6-cycle `a - b - c - d - e - f - a` together with two chords from `a` to distinct vertices
in `{c, d, e}` gives `HasDCC1 G`. -/
lemma hasDCC1_cycle6 {V : Type*} {G : SimpleGraph V} {a b c d e f x₁ x₂ : V}
    (hn : [a, b, c, d, e, f].Nodup) (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hef : G.Adj e f) (hfa : G.Adj f a) (hne : x₁ ≠ x₂)
    (hx₁ : x₁ = c ∨ x₁ = d ∨ x₁ = e) (hx₂ : x₂ = c ∨ x₂ = d ∨ x₂ = e)
    (hax₁ : G.Adj a x₁) (hax₂ : G.Adj a x₂) : HasDCC1 G := by
  let q : G.Walk a f := .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef .nil))))
  have hnd := hn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  have hm : ∀ {x}, x = c ∨ x = d ∨ x = e → x ∈ q.support ∧ b ≠ x ∧ f ≠ x := by
    rintro x (rfl | rfl | rfl) <;> simp_all [q, ne_comm]
  exact hasDCC1_of_isPath_four ((Walk.isPath_def (p := q)).mpr hn) (by simp [q]) hfa a
    (by simp [q]) (nodup_four_of ⟨hnd.2.1.2.2.2, (hm hx₁).2.1, (hm hx₂).2.1⟩
      ⟨(hm hx₁).2.2, (hm hx₂).2.2⟩ hne) (by simp [q]) (by simp [q]) (hm hx₁).1 (hm hx₂).1
    hab hfa.symm hax₁ hax₂

/-- A 7-cycle `a - b - c - d - e - f - g - a` together with two chords from `a` to distinct
vertices in `{c, d, e, f}` gives `HasDCC1 G`. -/
lemma hasDCC1_cycle7 {V : Type*} {G : SimpleGraph V} {a b c d e f g x₁ x₂ : V}
    (hn : [a, b, c, d, e, f, g].Nodup) (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hef : G.Adj e f) (hfg : G.Adj f g) (hga : G.Adj g a) (hne : x₁ ≠ x₂)
    (hx₁ : x₁ = c ∨ x₁ = d ∨ x₁ = e ∨ x₁ = f) (hx₂ : x₂ = c ∨ x₂ = d ∨ x₂ = e ∨ x₂ = f)
    (hax₁ : G.Adj a x₁) (hax₂ : G.Adj a x₂) : HasDCC1 G := by
  let q : G.Walk a g :=
    .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef (.cons hfg .nil)))))
  have hnd := hn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  have hm : ∀ {x}, x = c ∨ x = d ∨ x = e ∨ x = f → x ∈ q.support ∧ b ≠ x ∧ g ≠ x := by
    rintro x (rfl | rfl | rfl | rfl) <;> simp_all [q, ne_comm]
  exact hasDCC1_of_isPath_four ((Walk.isPath_def (p := q)).mpr hn) (by simp [q]) hga a
    (by simp [q]) (nodup_four_of ⟨hnd.2.1.2.2.2.2, (hm hx₁).2.1, (hm hx₂).2.1⟩
      ⟨(hm hx₁).2.2, (hm hx₂).2.2⟩ hne) (by simp [q]) (by simp [q]) (hm hx₁).1 (hm hx₂).1
    hab hga.symm hax₁ hax₂

private lemma ne_of_mem_partX0_mem_partX1 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : Finset V} {a b : V} (ha : a ∈ partX0 G X) (hb : b ∈ partX1 G X) : a ≠ b :=
  fun h ↦ by
    have := (mem_partX0_iff.mp ha).2; have := (mem_partX1_iff.mp hb).2.1; subst h; omega

/-- Vertices in `partX0 G X` and `partX2 G X` are distinct. -/
lemma ne_of_mem_partX0_mem_partX2 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Finset V} {a b : V} (ha : a ∈ partX0 G X)
    (hb : b ∈ partX2 G X) : a ≠ b := fun h ↦ (mem_partX2_iff.mp hb).2.1 (h ▸ ha)

/-- Vertices in `partX0 G X` and `partX2Center G X` are distinct. -/
lemma ne_of_mem_partX0_mem_partX2Center {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Finset V} {a b : V} (ha : a ∈ partX0 G X)
    (hb : b ∈ partX2Center G X) : a ≠ b :=
  ne_of_mem_partX0_mem_partX2 ha (mem_partX2Center_iff.mp hb).1

/-- Vertices in `partX0 G X` and `partX3 G X` are distinct. -/
lemma ne_of_mem_partX0_mem_partX3 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Finset V} {a b : V} (ha : a ∈ partX0 G X)
    (hb : b ∈ partX3 G X) : a ≠ b := fun h ↦ by
  have := (mem_partX0_iff.mp ha).2; have := (mem_partX3_iff.mp hb).2.1; subst h; omega

private lemma ne_of_mem_partX1_mem_partX3 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Finset V} {a b : V} (ha : a ∈ partX1 G X)
    (hb : b ∈ partX3 G X) : a ≠ b := fun h ↦ by
  have := (mem_partX1_iff.mp ha).2.1; have := (mem_partX3_iff.mp hb).2.1; subst h; omega

private lemma iff_fin6_of_lt {V : Type*} (G : SimpleGraph V) (H : SimpleGraph (Fin 6))
    (f : Fin 6 → V)
    (h01 : G.Adj (f 0) (f 1) ↔ H.Adj 0 1) (h02 : G.Adj (f 0) (f 2) ↔ H.Adj 0 2)
    (h03 : G.Adj (f 0) (f 3) ↔ H.Adj 0 3) (h04 : G.Adj (f 0) (f 4) ↔ H.Adj 0 4)
    (h05 : G.Adj (f 0) (f 5) ↔ H.Adj 0 5) (h12 : G.Adj (f 1) (f 2) ↔ H.Adj 1 2)
    (h13 : G.Adj (f 1) (f 3) ↔ H.Adj 1 3) (h14 : G.Adj (f 1) (f 4) ↔ H.Adj 1 4)
    (h15 : G.Adj (f 1) (f 5) ↔ H.Adj 1 5) (h23 : G.Adj (f 2) (f 3) ↔ H.Adj 2 3)
    (h24 : G.Adj (f 2) (f 4) ↔ H.Adj 2 4) (h25 : G.Adj (f 2) (f 5) ↔ H.Adj 2 5)
    (h34 : G.Adj (f 3) (f 4) ↔ H.Adj 3 4) (h35 : G.Adj (f 3) (f 5) ↔ H.Adj 3 5)
    (h45 : G.Adj (f 4) (f 5) ↔ H.Adj 4 5) (a b : Fin 6) :
    G.Adj (f a) (f b) ↔ H.Adj a b := by
  have sw : ∀ {i j : Fin 6}, (G.Adj (f i) (f j) ↔ H.Adj i j) →
      (G.Adj (f j) (f i) ↔ H.Adj j i) := fun {i j} h ↦
    (G.adj_comm (f j) (f i)).trans (h.trans (H.adj_comm i j))
  fin_cases a <;> fin_cases b <;> first
    | exact iff_of_false (G.loopless.irrefl _) (H.loopless.irrefl _)
    | exact h01 | exact h02 | exact h03 | exact h04 | exact h05
    | exact h12 | exact h13 | exact h14 | exact h15 | exact h23
    | exact h24 | exact h25 | exact h34 | exact h35 | exact h45
    | exact sw h01 | exact sw h02 | exact sw h03 | exact sw h04 | exact sw h05
    | exact sw h12 | exact sw h13 | exact sw h14 | exact sw h15 | exact sw h23
    | exact sw h24 | exact sw h25 | exact sw h34 | exact sw h35 | exact sw h45

private lemma fin6_nodup_inj {V : Type*} {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (hnd : [v₀, v₁, v₂, v₃, v₄, v₅].Nodup) :
    Function.Injective (fun a : Fin 6 ↦
      match a with | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄ | 5 => v₅) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  intro a b h; fin_cases a <;> fin_cases b <;> dsimp at h <;>
    first | rfl | exact absurd h (by tauto)

private lemma exists_adj_ne_of_not_isCutVertex {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {u v w : V} (hcut : ¬ IsCutVertex G v) (hwv : w ≠ v) (hwu : w ≠ u)
    (hvu : u ≠ v) : ∃ y : V, y ≠ v ∧ G.Adj w y := by
  obtain ⟨P, _, hvP⟩ := exists_path_avoiding_of_not_isCutVertex hconn hcut hwv hvu
  rcases P with _ | @⟨_, z, _, hadj, P'⟩
  · exact absurd rfl hwu
  · exact ⟨z, fun h ↦ hvP (h ▸ List.mem_cons_of_mem _ P'.start_mem_support), hadj⟩

section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A neighbor of `u` and a non-neighbor `y ≠ u` are distinct. -/
lemma ne_of_mem_X_mem_Y {u x y : V} (hx : x ∈ G.neighborFinset u)
    (hy : y ∈ Finset.univ \ insert u (G.neighborFinset u)) : x ≠ y :=
  fun h ↦ (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert_of_mem (h ▸ hx))

/-- Any vertex in `Y = univ \ insert u (G.neighborFinset u)` is distinct from `u`. -/
lemma ne_u_of_mem_Y {u y : V} (hy : y ∈ Finset.univ \ insert u (G.neighborFinset u)) :
    y ≠ u := fun h ↦ (Finset.mem_sdiff.mp hy).2 (by subst h; exact Finset.mem_insert_self _ _)

/-- When `partX0Star G X Y = ∅`, we have `partX0Prime G X Y = partX0 G X`. -/
lemma mem_partX0Prime_eq_partX0 {u : V}
    (hX0s : partX0Star G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u)) = ∅) :
    partX0Prime G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) =
      partX0 G (G.neighborFinset u) := by
  rw [← partX0Star_union_partX0Prime G _ _, hX0s, Finset.empty_union]

private lemma partX2_eq_empty_of_partX2Center_eq_empty (hDCC1 : ¬ HasDCC1 G) {u : V}
    (h2c : partX2Center G (G.neighborFinset u) = ∅) :
    partX2 G (G.neighborFinset u) = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
    have hnot : v ∉ partX2Center G (G.neighborFinset u) := h2c ▸ Finset.notMem_empty v
    obtain ⟨_, c, ⟨hcC, _⟩, _⟩ := degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff
      (isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u) (Finset.mem_sdiff.mpr ⟨hv, hnot⟩)
    exact Finset.notMem_empty c (h2c ▸ hcC)

private lemma partY2_eq_empty_of_partX2_eq_empty {u : V}
    (h2 : partX2 G (G.neighborFinset u) = ∅) :
    partY2 G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) = ∅ ∧
      partY2Prime G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) = ∅ := by
  refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_,
    Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_⟩
  · obtain ⟨_, v, hv, _⟩ := mem_partY2_iff.mp hw
    exact Finset.notMem_empty v (h2 ▸ (mem_partX2PendantTwo_iff.mp hv).1)
  · obtain ⟨_, c, hc, _⟩ := mem_partY2Prime_iff.mp hw
    exact Finset.notMem_empty c (h2 ▸ (mem_partX2Center_iff.mp hc).1)

private lemma card_partX0Prime_add_parts_le_six (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (h5 : 5 ≤ Fintype.card V)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ} {u : V}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hx_max : ∀ v, x v ≤ x u) (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    (hX0s : partX0Star G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u)) = ∅) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    (partX0Prime G X Y).card + (partX1 G X).card + 2 * (partX2Center G X).card +
      3 * (partY0 G X Y).card + 2 * (partY0Prime G X Y).card + (partY1 G X Y).card +
      (partY2Prime G X Y).card + (partY2 G X Y).card ≤ 6 := by
  intro X Y
  have h := crossEdgeCount_partX0Star_partY0_ge hDCC1 hconn h5 hspec hx_eig (hx_pos u) hx_max hcut
  have hc0 : (partX0Star G X Y).card = 0 := by dsimp only [X, Y]; rw [hX0s, Finset.card_empty]
  have he0 : crossEdgeCount G (partX0Star G X Y) (partY0 G X Y) = 0 := by
    dsimp only [X, Y]; rw [hX0s, crossEdgeCount_eq_sum_degIn_left]; simp
  dsimp only [X, Y] at h hc0 he0 ⊢; omega

/-- Twice the induced edge count on `X = N_G(u)` expressed via `partX1`, `partX2`, `partX2Center`,
and `partX3`. -/
lemma two_mul_inducedEdgeCount_X (hDCC1 : ¬ HasDCC1 G) (u : V) :
    let X := G.neighborFinset u
    2 * inducedEdgeCount G X = (partX1 G X).card + 2 * (partX2 G X).card -
      2 * (partX2Center G X).card + 2 * (partX3 G X).card := by
  intro X
  have hP4 := isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u
  have hle := three_mul_card_partX2Center_le_card_partX2 hP4
  obtain ⟨m, hm⟩ := two_dvd_card_partX1 G X
  rw [inducedEdgeCount_eq_card_edgeFinset_induce, card_edgeFinset_induce_eq_partX hP4, hm]
  dsimp only [X] at hle ⊢; omega

/-- Decomposition of `crossEdgeCount G X Y` when `partX0Star G X Y = ∅`. -/
lemma crossEdgeCount_X_Y_eq_of_partX0Star_empty (hDCC1 : ¬ HasDCC1 G)
    (hconn : G.Connected) {u : V} (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    (hX0s : partX0Star G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u)) = ∅) :
    let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
    crossEdgeCount G X Y = crossEdgeCount G (partX0Prime G X Y) Y +
      crossEdgeCount G (partX1 G X) Y + crossEdgeCount G (partX2 G X) Y := by
  intro X Y
  obtain ⟨d01, d03, d13, d2⟩ := disjoint_partX G X
  have hXeq : partX0 G X ∪ partX1 G X ∪ partX3 G X ∪ partX2 G X = X := by
    conv_rhs => rw [← partX_union_eq G X]
    ext v; simp only [Finset.mem_union]; tauto
  have hx3 := crossEdgeCount_partX3_eq_zero hDCC1 hconn hcut
  have hx0 := mem_partX0Prime_eq_partX0 hX0s
  conv_lhs => rw [← hXeq]
  rw [crossEdgeCount_union_left G d2,
    crossEdgeCount_union_left G (Finset.disjoint_union_left.mpr ⟨d03, d13⟩),
    crossEdgeCount_union_left G d01]
  dsimp only [X, Y] at hx3 hx0 ⊢; rw [hx3, add_zero, hx0]

private lemma eq_of_mem_partX1_common_Y (hDCC1 : ¬ HasDCC1 G) {u v₁ v₂ x w z : V}
    (hv₁ : v₁ ∈ partX1 G (G.neighborFinset u)) (hv₂ : v₂ ∈ partX1 G (G.neighborFinset u))
    (hv₁₂ : G.Adj v₁ v₂) (hx : x ∈ partX0 G (G.neighborFinset u))
    (hw : w ∈ Finset.univ \ insert u (G.neighborFinset u)) (hv₁w : G.Adj v₁ w)
    (hv₂w : G.Adj v₂ w) (hz : z ∈ Finset.univ \ insert u (G.neighborFinset u))
    (hv₁z : G.Adj v₁ z) (hxz : G.Adj x z) : z = w := by
  by_contra hzw
  have hv₁X := (mem_partX1_iff.mp hv₁).1; have hv₂X := (mem_partX1_iff.mp hv₂).1
  have hxX := (mem_partX0_iff.mp hx).1
  have huv₁ := (G.mem_neighborFinset u v₁).mp hv₁X
  have huv₂ := (G.mem_neighborFinset u v₂).mp hv₂X
  have hux := (G.mem_neighborFinset u x).mp hxX
  have hnd : [v₁, z, x, u, v₂, w].Nodup := nodup_six_of
    ⟨⟨ne_of_mem_X_mem_Y hv₁X hz, (ne_of_mem_partX0_mem_partX1 hx hv₁).symm, huv₁.ne.symm,
      hv₁₂.ne, ne_of_mem_X_mem_Y hv₁X hw⟩,
     ⟨(ne_of_mem_X_mem_Y hxX hz).symm, ne_u_of_mem_Y hz, (ne_of_mem_X_mem_Y hv₂X hz).symm,
      hzw⟩,
     ⟨hux.ne.symm, ne_of_mem_partX0_mem_partX1 hx hv₂, ne_of_mem_X_mem_Y hxX hw⟩,
     ⟨huv₂.ne, (ne_u_of_mem_Y hw).symm⟩, ne_of_mem_X_mem_Y hv₂X hw⟩
  exact hDCC1 (hasDCC1_cycle6 hnd hv₁z hxz.symm hux.symm huv₂ hv₂w hv₁w.symm huv₂.ne
    (.inr (.inl rfl)) (.inr (.inr rfl)) huv₁.symm hv₁₂)

private lemma fin6_kill_not_partX3 (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (hmax : ∀ (H' : SimpleGraph V) (dH' : DecidableRel H'.Adj),
      ¬ HasDCC1 H' → @SimpleGraph.adjSpectralRadius V _ H' dH' ≤ G.adjSpectralRadius)
    {u v₁ v₂ x₁ w₁ w₂ : V} (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    {H : SimpleGraph (Fin 6)} [DecidableRel H.Adj] (hnd : [u, v₁, v₂, x₁, w₁, w₂].Nodup)
    (hnot3 : ∀ z ∈ ({u, v₁, v₂, x₁, w₁, w₂} : Finset V), z ∉ partX3 G (G.neighborFinset u))
    (hcov : ∀ z, z ∉ partX3 G (G.neighborFinset u) →
      z = u ∨ z = v₁ ∨ z = v₂ ∨ z = x₁ ∨ z = w₁ ∨ z = w₂)
    (hadj : ∀ a b : Fin 6,
      let f : Fin 6 → V | 0 => u | 1 => v₁ | 2 => v₂ | 3 => x₁ | 4 => w₁ | 5 => w₂
      G.Adj (f a) (f b) ↔ H.Adj a b)
    (hlt_base : H.adjSpectralRadius < (graphK11 6).adjSpectralRadius)
    (hlt_coal : ∀ r : ℕ, 1 ≤ r →
      (coalesce (windmillGraph r) H (Sum.inl ()) 0).adjSpectralRadius <
        (coalesce (windmillGraph r) (graphK11 6)
          (Sum.inl ()) ⟨0, ⟨0, by simp⟩⟩).adjSpectralRadius) : False := by
  let f : Fin 6 → V | 0 => u | 1 => v₁ | 2 => v₂ | 3 => x₁ | 4 => w₁ | 5 => w₂
  let toF (a : Fin 6) : {z : V | z ∉ partX3 G (G.neighborFinset u)} :=
    ⟨f a, hnot3 (f a) (by fin_cases a <;> simp [f])⟩
  have hbij : Function.Bijective toF := by
    refine ⟨fun a b h ↦ fin6_nodup_inj hnd (Subtype.mk.inj h), fun ⟨z, hz⟩ ↦ ?_⟩
    rcases hcov z hz with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
  let iso : G.induce {z : V | z ∉ partX3 G (G.neighborFinset u)} ≃g H :=
    { toEquiv := (Equiv.ofBijective toF hbij).symm
      map_rel_iff' := fun {x y} ↦ by
        obtain ⟨a, rfl⟩ := hbij.2 x; obtain ⟨b, rfl⟩ := hbij.2 y
        simp only [Equiv.ofBijective_symm_apply_apply]; exact (hadj a b).symm }
  exact false_of_induce_not_mem_partX3_iso_lt_graphK11 hDCC1 hconn hmax hcut iso
    (Equiv.ofBijective_symm_apply_apply toF hbij 0) (by omega) (Fintype.card_fin 6)
    hlt_base hlt_coal

end
end Helpers

/-! ### 2. Case 3.2.1(A): Common `Y`-Neighbor for an Adjacent `X₁`-Pair -/

section Case321CommonY

private lemma case321_common_Y_kill_pair_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected) {u : V}
    (hcut : ∀ v ≠ u, ¬ IsCutVertex G v) {a b x₀ w z : V}
    (ha : a ∈ partX1 G (G.neighborFinset u)) (hb : b ∈ partX1 G (G.neighborFinset u))
    (hab : G.Adj a b) (hx₀ : x₀ ∈ partX0 G (G.neighborFinset u))
    (hw : w ∈ Finset.univ \ insert u (G.neighborFinset u))
    (hz : z ∈ Finset.univ \ insert u (G.neighborFinset u)) (hzw : z ≠ w)
    (haw : G.Adj a w) (hbw : G.Adj b w) (haz : G.Adj a z) (hnbz : ¬ G.Adj b z)
    (hx₀w : G.Adj x₀ w) (hX2 : partX2 G (G.neighborFinset u) = ∅)
    (hX1 : partX1 G (G.neighborFinset u) = {a, b})
    (hX0 : partX0 G (G.neighborFinset u) = {x₀})
    (hY : Finset.univ \ insert u (G.neighborFinset u) = {w, z}) : False := by
  set X := G.neighborFinset u; set Y := Finset.univ \ insert u X
  have haX := (mem_partX1_iff.mp ha).1; have hbX := (mem_partX1_iff.mp hb).1
  have hx₀X := (mem_partX0_iff.mp hx₀).1
  have hua := (G.mem_neighborFinset u a).mp haX; have hub := (G.mem_neighborFinset u b).mp hbX
  have hux₀ := (G.mem_neighborFinset u x₀).mp hx₀X
  have hnx₀z : ¬ G.Adj x₀ z := fun h ↦
    hzw (eq_of_mem_partX1_common_Y hDCC1 ha hb hab hx₀ hw haw hbw hz haz h)
  obtain ⟨y, hya, hzy⟩ := exists_adj_ne_of_not_isCutVertex hconn (hcut a hua.ne.symm)
    (ne_of_mem_X_mem_Y haX hz).symm (ne_u_of_mem_Y hz) hua.ne
  have hyw : y = w := by
    by_cases hyu : y = u
    · exact absurd (hyu ▸ hzy.symm) (fun h ↦ (Finset.mem_sdiff.mp hz).2
        (Finset.mem_insert_of_mem ((G.mem_neighborFinset u z).mpr h)))
    · by_cases hyX : y ∈ X
      · have hmem := partX_union_eq G X ▸ hyX; simp only [Finset.mem_union] at hmem
        rcases hmem with ((hy0 | hy1) | hy2) | hy3
        · rw [hX0, Finset.mem_singleton] at hy0; exact absurd (hy0 ▸ hzy.symm) hnx₀z
        · rw [hX1, Finset.mem_insert, Finset.mem_singleton] at hy1
          exact hy1.elim (fun h ↦ absurd h hya) (fun h ↦ absurd (h ▸ hzy.symm) hnbz)
        · exact absurd hy2 (hX2 ▸ Finset.notMem_empty y)
        · exact absurd hzy.symm
            (degIn_eq_zero_iff.mp (degIn_partY_eq_zero_of_mem_partX3 hDCC1 hconn hcut hy3) z hz)
      · have hyY : y ∈ Y := Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ y, Finset.mem_insert.not.mpr (not_or.mpr ⟨hyu, hyX⟩)⟩
        rw [hY, Finset.mem_insert, Finset.mem_singleton] at hyY
        exact hyY.resolve_right (fun h ↦ G.loopless.irrefl z (h ▸ hzy))
  subst y
  have hnd : [w, z, a, b, u, x₀].Nodup := nodup_six_of
    ⟨⟨hzw.symm, (ne_of_mem_X_mem_Y haX hw).symm, (ne_of_mem_X_mem_Y hbX hw).symm,
      ne_u_of_mem_Y hw, (ne_of_mem_X_mem_Y hx₀X hw).symm⟩,
     ⟨(ne_of_mem_X_mem_Y haX hz).symm, (ne_of_mem_X_mem_Y hbX hz).symm, ne_u_of_mem_Y hz,
      (ne_of_mem_X_mem_Y hx₀X hz).symm⟩,
     ⟨hab.ne, hua.ne.symm, (ne_of_mem_partX0_mem_partX1 hx₀ ha).symm⟩,
     ⟨hub.ne.symm, (ne_of_mem_partX0_mem_partX1 hx₀ hb).symm⟩, hux₀.ne⟩
  exact hDCC1 (hasDCC1_cycle6 hnd hzy.symm haz.symm hab hub.symm hux₀ hx₀w hab.ne
    (.inl rfl) (.inr (.inl rfl)) haw.symm hbw.symm)

private lemma case321_common_Y_ordered {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h5 : 5 ≤ Fintype.card V) (hDCC1 : ¬ HasDCC1 G)
    (hconn : G.Connected)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H → @SimpleGraph.adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ} {u : V}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hx_max : ∀ v, x v ≤ x u) (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    (hX0s : partX0Star G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u)) = ∅)
    (hX0p : (partX0Prime G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u))).Nonempty)
    {v₁ v₂ w : V} (hv₁ : v₁ ∈ partX1 G (G.neighborFinset u))
    (hv₂ : v₂ ∈ partX1 G (G.neighborFinset u)) (hv₁₂ : G.Adj v₁ v₂)
    (hw : w ∈ Finset.univ \ insert u (G.neighborFinset u)) (hv₁w : G.Adj v₁ w)
    (hv₂w : G.Adj v₂ w)
    (hsub : partXOf G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) v₂ ⊆
      partXOf G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) v₁) :
    False := by
  classical
  set X := G.neighborFinset u; set Y := Finset.univ \ insert u X
  have hv₁X := (mem_partX1_iff.mp hv₁).1; have hv₂X := (mem_partX1_iff.mp hv₂).1
  have hfv₁ := (mem_partX1_of_mem_partX1_adj hv₁ hv₂X hv₁₂).2.1
  have hfv₂ := (mem_partX1_of_mem_partX1_adj hv₁ hv₂X hv₁₂).2.2
  have hw1 : w ∈ partY1 G X Y := mem_partY1_iff.mpr ⟨hw, v₁, hv₁, hv₁w⟩
  have h2leX1 : 2 ≤ (partX1 G X).card := Finset.one_lt_card.mpr ⟨v₁, hv₁, v₂, hv₂, hv₁₂.ne⟩
  have hle6 : (partX0Prime G X Y).card + (partX1 G X).card + 2 * (partX2Center G X).card +
      3 * (partY0 G X Y).card + 2 * (partY0Prime G X Y).card + (partY1 G X Y).card +
      (partY2Prime G X Y).card + (partY2 G X Y).card ≤ 6 :=
    card_partX0Prime_add_parts_le_six hDCC1 hconn h5 hspec hx_pos hx_eig hx_max hcut hX0s
  have hX0p_pos : 1 ≤ (partX0Prime G X Y).card := Finset.card_pos.mpr hX0p
  have contra_other_X1 : ∀ {c : V}, c ∈ partX1 G X → c ≠ v₁ → c ≠ v₂ →
      2 ≤ (partY1 G X Y).card → False := fun {c} hc1 hc_ne1 hc_ne2 h2Y1 ↦ by
    obtain ⟨c', ⟨hc'X, hcc'⟩, _⟩ := existsUnique_adj_of_mem_partX1 hc1
    have hc'1 := (mem_partX1_of_mem_partX1_adj hc1 hc'X hcc').1
    have hc'_ne1 : c' ≠ v₁ := fun h ↦ hc_ne2 (Finset.mem_singleton.mp
      (hfv₁ ▸ Finset.mem_filter.mpr ⟨(mem_partX1_iff.mp hc1).1, h ▸ hcc'.symm⟩))
    have hc'_ne2 : c' ≠ v₂ := fun h ↦ hc_ne1 (Finset.mem_singleton.mp
      (hfv₂ ▸ Finset.mem_filter.mpr ⟨(mem_partX1_iff.mp hc1).1, h ▸ hcc'.symm⟩))
    have hs : ({v₁, v₂, c, c'} : Finset V) ⊆ partX1 G X := fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> assumption
    have hsc : ({v₁, v₂, c, c'} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hv₁₂.ne, hc_ne1.symm, hc'_ne1.symm]),
        Finset.card_insert_of_notMem (by simp [hc_ne2.symm, hc'_ne2.symm]),
        Finset.card_pair hcc'.ne]
    have h4le : 4 ≤ (partX1 G X).card := hsc ▸ Finset.card_le_card hs
    omega
  have hXv1_ne : (partXOf G X Y v₁).Nonempty := by
    by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty] at hmt
    have hXv2_mt : partXOf G X Y v₂ = ∅ := Finset.subset_empty.mp (hmt ▸ hsub)
    have ⟨x₀, hx₀⟩ := hX0p; obtain ⟨c, hc, hx₀c⟩ := mem_partX0Prime_iff.mp hx₀
    rcases Finset.mem_union.mp hc with hc1 | hc2
    · have hc_ne1 : c ≠ v₁ := fun h ↦ Finset.notMem_empty x₀ (hmt ▸ (h ▸ hx₀c))
      have hc_ne2 : c ≠ v₂ := fun h ↦ Finset.notMem_empty x₀ (hXv2_mt ▸ (h ▸ hx₀c))
      obtain ⟨_, w', hw', hcw', _⟩ := mem_partXOf_iff.mp hx₀c
      have hw'1 : w' ∈ partY1 G X Y := mem_partY1_iff.mpr ⟨hw', c, hc1, hcw'⟩
      have hw'w : w' ≠ w := fun h ↦ by
        have hsub0 := filter_adj_sdiff_subset_partX0_of_mem_partX1 hDCC1 hv₁ hv₂ hv₁₂ hw hv₁w
        exact ne_of_mem_partX0_mem_partX1 (hsub0 (Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨(mem_partX1_iff.mp hc1).1, (h ▸ hcw').symm⟩,
           Finset.mem_insert.not.mpr (not_or.mpr ⟨hc_ne1,
             fun e ↦ hc_ne2 (Finset.mem_singleton.mp e)⟩)⟩)) hc1 rfl
      exact contra_other_X1 hc1 hc_ne1 hc_ne2 (Finset.one_lt_card.mpr ⟨w', hw'1, w, hw1, hw'w⟩)
    · obtain ⟨_, w', hw', hcw', _⟩ := mem_partXOf_iff.mp hx₀c
      have := Finset.card_pos.mpr ⟨c, hc2⟩
      have := Finset.card_pos.mpr ⟨w, hw1⟩
      have := Finset.card_pos.mpr ⟨w', mem_partY2Prime_iff.mpr ⟨hw', c, hc2, hcw'⟩⟩
      omega
  obtain ⟨x₀, hx₀⟩ := hXv1_ne; obtain ⟨hx₀0, w₀, hw₀, hv₁w₀, hx₀w₀⟩ := mem_partXOf_iff.mp hx₀
  have hx₀w : G.Adj x₀ w :=
    (eq_of_mem_partX1_common_Y hDCC1 hv₁ hv₂ hv₁₂ hx₀0 hw hv₁w hv₂w hw₀ hv₁w₀ hx₀w₀) ▸ hx₀w₀
  let I := Y.filter (G.Adj v₁) ∩ Y.filter (G.Adj v₂)
  let Ystar := Y.filter (G.Adj v₁) ∪ Y.filter (G.Adj v₂)
  have hI_eq : I = {w} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hw, hv₁w⟩, Finset.mem_filter.mpr ⟨hw, hv₂w⟩⟩,
     fun z hz ↦ by
       by_contra hzw
       obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
       obtain ⟨hzY, hv₁z⟩ := Finset.mem_filter.mp hz1
       have hv₂z := (Finset.mem_filter.mp hz2).2
       have hx₀X := (mem_partX0_iff.mp hx₀0).1
       have huv₁ := (G.mem_neighborFinset u v₁).mp hv₁X
       have huv₂ := (G.mem_neighborFinset u v₂).mp hv₂X
       have hux₀ := (G.mem_neighborFinset u x₀).mp hx₀X
       have hnd : [v₁, z, v₂, u, x₀, w].Nodup := nodup_six_of
         ⟨⟨ne_of_mem_X_mem_Y hv₁X hzY, hv₁₂.ne, huv₁.ne.symm,
           (ne_of_mem_partX0_mem_partX1 hx₀0 hv₁).symm, ne_of_mem_X_mem_Y hv₁X hw⟩,
          ⟨(ne_of_mem_X_mem_Y hv₂X hzY).symm, ne_u_of_mem_Y hzY,
           (ne_of_mem_X_mem_Y hx₀X hzY).symm, hzw⟩,
          ⟨huv₂.ne.symm, (ne_of_mem_partX0_mem_partX1 hx₀0 hv₂).symm, ne_of_mem_X_mem_Y hv₂X hw⟩,
          ⟨hux₀.ne, (ne_u_of_mem_Y hw).symm⟩, ne_of_mem_X_mem_Y hx₀X hw⟩
       exact hDCC1 (hasDCC1_cycle6 hnd hv₁z hv₂z.symm huv₂.symm hux₀ hx₀w hv₁w.symm huv₂.ne.symm
         (.inl rfl) (.inr (.inl rfl)) hv₁₂ huv₁.symm)⟩
  have hYstar_sub : Ystar ⊆ partY1 G X Y := fun z hz ↦ (Finset.mem_union.mp hz).elim
    (fun h ↦ mem_partY1_iff.mpr ⟨(Finset.mem_filter.mp h).1, v₁, hv₁, (Finset.mem_filter.mp h).2⟩)
    (fun h ↦ mem_partY1_iff.mpr ⟨(Finset.mem_filter.mp h).1, v₂, hv₂, (Finset.mem_filter.mp h).2⟩)
  have hYstar_eq : Ystar = {w} := by
    by_contra hne_w
    have hw_star : w ∈ Ystar := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hv₁w⟩)
    have h2Ystar : 2 ≤ Ystar.card := by
      by_contra! hlt
      exact hne_w (Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hw_star, fun z hz ↦ (Finset.card_le_one.mp (by omega)) z hz w hw_star⟩)
    have h2Y1 : 2 ≤ (partY1 G X Y).card := h2Ystar.trans (Finset.card_le_card hYstar_sub)
    have hX2c_e : partX2Center G X = ∅ := Finset.card_eq_zero.mp (by omega)
    have hX2_e : partX2 G X = ∅ := partX2_eq_empty_of_partX2Center_eq_empty hDCC1 hX2c_e
    have hY2_e : partY2 G X Y = ∅ := (partY2_eq_empty_of_partX2_eq_empty hX2_e).1
    have hY2p_e : partY2Prime G X Y = ∅ := (partY2_eq_empty_of_partX2_eq_empty hX2_e).2
    have hY0_e : partY0 G X Y = ∅ := Finset.card_eq_zero.mp (by omega)
    have hY0p_e : partY0Prime G X Y = ∅ := Finset.card_eq_zero.mp (by omega)
    have hX1_card : (partX1 G X).card = 2 := by
      obtain ⟨m, hm⟩ := two_dvd_card_partX1 G X; omega
    have hX1_eq : partX1 G X = {v₁, v₂} := (Finset.eq_of_subset_of_card_le
      (fun y hy ↦ (Finset.mem_insert.mp hy).elim (· ▸ hv₁)
        (fun h ↦ Finset.mem_singleton.mp h ▸ hv₂))
      (by rw [Finset.card_pair hv₁₂.ne, hX1_card])).symm
    have hY_eq : Y = partY1 G X Y := by
      have hU := partY_union_eq G X Y
      rw [hY0_e, hY0p_e, hY2p_e, hY2_e] at hU
      simp only [Finset.empty_union, Finset.union_empty] at hU; exact hU.symm
    have hYstar_eq_Y : Y = Ystar := by
      refine Finset.Subset.antisymm (fun z hz ↦ ?_) (hYstar_sub.trans partY1_subset)
      obtain ⟨_, c, hc1, hcz⟩ := mem_partY1_iff.mp (hY_eq ▸ hz)
      rw [hX1_eq, Finset.mem_insert, Finset.mem_singleton] at hc1
      exact hc1.elim (fun h ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, h ▸ hcz⟩))
        (fun h ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, h ▸ hcz⟩))
    have hX0p_eq_Xv1 : partX0Prime G X Y = partXOf G X Y v₁ := by
      refine Finset.Subset.antisymm (fun z hz ↦ ?_) (fun z hz ↦
        mem_partX0Prime_iff.mpr ⟨v₁, Finset.mem_union_left _ hv₁, hz⟩)
      obtain ⟨c, hc, hzc⟩ := mem_partX0Prime_iff.mp hz
      rcases Finset.mem_union.mp hc with hc1 | hc2
      · rw [hX1_eq, Finset.mem_insert, Finset.mem_singleton] at hc1
        exact hc1.elim (· ▸ hzc) (fun h ↦ hsub (h ▸ hzc))
      · exact absurd hc2 (hX2c_e ▸ Finset.notMem_empty c)
    have hX0_eq : partX0 G X = partX0Prime G X Y := (mem_partX0Prime_eq_partX0 hX0s).symm
    have heX0_le : crossEdgeCount G (partX0Prime G X Y) Y ≤ (partX0Prime G X Y).card := by
      rw [crossEdgeCount_eq_sum_degIn_left]
      refine (Finset.sum_le_sum (g := fun _ ↦ 1) fun y hy ↦ ?_).trans_eq (by simp)
      rw [degIn_apply, Finset.card_le_one]
      have eq_w : ∀ z ∈ Y, G.Adj y z → z = w := fun z hz hyz ↦
        (Finset.mem_union.mp (hYstar_eq_Y ▸ hz)).elim
          (fun h1 ↦ eq_of_mem_partX1_common_Y hDCC1 hv₁ hv₂ hv₁₂
            (partX0Prime_subset_partX0 hy) hw hv₁w hv₂w hz (Finset.mem_filter.mp h1).2 hyz)
          (fun h2 ↦ eq_of_mem_partX1_common_Y hDCC1 hv₂ hv₁ hv₁₂.symm
            (partX0Prime_subset_partX0 hy) hw hv₂w hv₁w hz (Finset.mem_filter.mp h2).2 hyz)
      intro z₁ hz₁ z₂ hz₂
      rw [eq_w z₁ (Finset.mem_filter.mp hz₁).1 (Finset.mem_filter.mp hz₁).2,
        eq_w z₂ (Finset.mem_filter.mp hz₂).1 (Finset.mem_filter.mp hz₂).2]
    have heX1_eq : crossEdgeCount G (partX1 G X) Y = Y.card + 1 := by
      rw [hX1_eq, ← Finset.singleton_union,
        crossEdgeCount_union_left G (Finset.disjoint_singleton_left.mpr (by simp [hv₁₂.ne])),
        crossEdgeCount_eq_sum_degIn_left, crossEdgeCount_eq_sum_degIn_left,
        Finset.sum_singleton, Finset.sum_singleton, degIn_apply, degIn_apply,
        ← Finset.card_union_add_card_inter]
      change Ystar.card + I.card = Y.card + 1
      rw [← hYstar_eq_Y, hI_eq, Finset.card_singleton]
    have heX2_eq : crossEdgeCount G (partX2 G X) Y = 0 := by
      rw [hX2_e, crossEdgeCount_eq_sum_degIn_left]; simp
    have heXY_le : crossEdgeCount G X Y ≤ (partX0Prime G X Y).card + Y.card + 1 := by
      have hsp : crossEdgeCount G X Y = crossEdgeCount G (partX0Prime G X Y) Y +
          crossEdgeCount G (partX1 G X) Y + crossEdgeCount G (partX2 G X) Y :=
        crossEdgeCount_X_Y_eq_of_partX0Star_empty hDCC1 hconn hcut hX0s
      omega
    have hspec_bd : 3 * (Fintype.card V - 3) ≤
        X.card + 2 * inducedEdgeCount G X + crossEdgeCount G X Y :=
      three_mul_sub_three_le_neighborhood_bound h5 hspec hx_eig (hx_pos u) hx_max
    have hn : Fintype.card V = 1 + (partX0Star G X Y).card + (partX0Prime G X Y).card +
        (partX1 G X).card + (partX2 G X).card + (partX3 G X).card + (partY0 G X Y).card +
        (partY0Prime G X Y).card + (partY1 G X Y).card + (partY2Prime G X Y).card +
        (partY2 G X Y).card := card_eq_one_add_parts hDCC1 u
    have hXcard := card_eq_sum_card_partX G X
    have heX : 2 * inducedEdgeCount G X = (partX1 G X).card + 2 * (partX2 G X).card -
        2 * (partX2Center G X).card + 2 * (partX3 G X).card := two_mul_inducedEdgeCount_X hDCC1 u
    have hX2_card : (partX2 G X).card = 0 := by rw [hX2_e, Finset.card_empty]
    have hX2c_card : (partX2Center G X).card = 0 := by rw [hX2c_e, Finset.card_empty]
    have hY_card : Y.card = (partY1 G X Y).card := by conv_lhs => rw [hY_eq]
    have hX0_card : (partX0 G X).card = (partX0Prime G X Y).card := by rw [hX0_eq]
    have hX0s_card : (partX0Star G X Y).card = 0 := by
      dsimp only [X, Y]; rw [hX0s, Finset.card_empty]
    have hY0_card : (partY0 G X Y).card = 0 := by rw [hY0_e, Finset.card_empty]
    have hY0p_card : (partY0Prime G X Y).card = 0 := by rw [hY0p_e, Finset.card_empty]
    have hY2_card : (partY2 G X Y).card = 0 := by rw [hY2_e, Finset.card_empty]
    have hY2p_card : (partY2Prime G X Y).card = 0 := by rw [hY2p_e, Finset.card_empty]
    have h122 : (partX0Prime G X Y).card = 1 ∧ (partY1 G X Y).card = 2 := by omega
    obtain ⟨z, hzm⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hw, hY_card, h122.2]; decide : 0 < (Y.erase w).card)
    obtain ⟨hzw, hzY⟩ := Finset.mem_erase.mp hzm
    have hX0_sing : partX0 G X = {x₀} := (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (hX0_eq ▸ hX0p_eq_Xv1.symm ▸ hx₀))
      (by rw [Finset.card_singleton, hX0_card, h122.1])).symm
    have hY_pair : Y = {w, z} := (Finset.eq_of_subset_of_card_le
      (fun y hy ↦ (Finset.mem_insert.mp hy).elim (· ▸ hw)
        (fun h ↦ Finset.mem_singleton.mp h ▸ hzY))
      (by rw [Finset.card_pair hzw.symm, hY_card, h122.2])).symm
    have hz_star : z ∈ Ystar := hYstar_eq_Y ▸ hzY
    rcases Finset.mem_union.mp hz_star with hz1 | hz2
    · have hnbz : ¬ G.Adj v₂ z := fun h ↦ hzw <| Finset.mem_singleton.mp
        (hI_eq ▸ Finset.mem_inter.mpr ⟨hz1, Finset.mem_filter.mpr ⟨hzY, h⟩⟩)
      exact case321_common_Y_kill_pair_two hDCC1 hconn hcut hv₁ hv₂ hv₁₂ hx₀0 hw hzY hzw
        hv₁w hv₂w (Finset.mem_filter.mp hz1).2 hnbz hx₀w hX2_e hX1_eq hX0_sing hY_pair
    · have hnaz : ¬ G.Adj v₁ z := fun h ↦ hzw <| Finset.mem_singleton.mp
        (hI_eq ▸ Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hzY, h⟩, hz2⟩)
      exact case321_common_Y_kill_pair_two hDCC1 hconn hcut hv₂ hv₁ hv₁₂.symm hx₀0 hw hzY hzw
        hv₂w hv₁w (Finset.mem_filter.mp hz2).2 hnaz hx₀w hX2_e
        (hX1_eq.trans (Finset.pair_comm v₁ v₂)) hX0_sing hY_pair
  -- Now Ystar = {w}
  have hY1_eq : partY1 G X Y = {w} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hw1, fun w' hw' ↦ by
    by_contra hww'
    obtain ⟨hw'Y, c, hc1, hcw'⟩ := mem_partY1_iff.mp hw'
    have hc_not : c ∉ ({v₁, v₂} : Finset V) := fun h ↦ hww' <| Finset.mem_singleton.mp <|
      hYstar_eq ▸ (Finset.mem_insert.mp h).elim
        (fun hc1 ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw'Y, hc1 ▸ hcw'⟩))
        (fun hc2 ↦ Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hw'Y, Finset.mem_singleton.mp hc2 ▸ hcw'⟩))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc_not
    exact contra_other_X1 hc1 hc_not.1 hc_not.2
      (Finset.one_lt_card.mpr ⟨w', hw', w, hw1, hww'⟩)⟩
  have hY1_card : (partY1 G X Y).card = 1 := by rw [hY1_eq, Finset.card_singleton]
  have hY0_e : partY0 G X Y = ∅ := Finset.card_eq_zero.mp (by omega)
  have hY2p_e : partY2Prime G X Y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
    obtain ⟨_, c, hc, _⟩ := mem_partY2Prime_iff.mp hz
    have : 1 ≤ (partX2Center G X).card := Finset.card_pos.mpr ⟨c, hc⟩
    have : 1 ≤ (partY2Prime G X Y).card := Finset.card_pos.mpr ⟨z, hz⟩; omega
  have hY2_e : partY2 G X Y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
    obtain ⟨_, p, hp, _⟩ := mem_partY2_iff.mp hz
    obtain ⟨c, hc, _⟩ := exists_other_pendant_of_mem_partX2PendantTwo
      (isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u) hp
    have : 1 ≤ (partX2Center G X).card := Finset.card_pos.mpr ⟨c, hc⟩
    have : 1 ≤ (partY2 G X Y).card := Finset.card_pos.mpr ⟨z, hz⟩; omega
  have hY0p_e : partY0Prime G X Y = ∅ := by
    by_contra hne
    obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hz_card : 1 ≤ (partY0Prime G X Y).card := Finset.card_pos.mpr ⟨z, hz⟩
    have hX2c_e : partX2Center G X = ∅ := Finset.card_eq_zero.mp (by omega)
    have hX2_e : partX2 G X = ∅ := partX2_eq_empty_of_partX2Center_eq_empty hDCC1 hX2c_e
    have hX0p_card : (partX0Prime G X Y).card = 1 := by omega
    have hY0p_card : (partY0Prime G X Y).card = 1 := by omega
    have hX0p_eq : partX0Prime G X Y = {x₀} := (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr
        (mem_partX0Prime_iff.mpr ⟨v₁, Finset.mem_union_left _ hv₁, hx₀⟩))
      (by rw [Finset.card_singleton, hX0p_card])).symm
    have hY_eq : Y = {w, z} := by
      have hU := partY_union_eq G X Y
      rw [hY0_e, hY2p_e, hY2_e, hY1_eq] at hU
      simp only [Finset.empty_union, Finset.union_empty] at hU
      have hY0p_eq : partY0Prime G X Y = {z} := (Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.mpr hz) (by rw [Finset.card_singleton, hY0p_card])).symm
      rw [hY0p_eq, Finset.union_comm] at hU; exact hU.symm
    obtain ⟨hzY, _⟩ := Finset.mem_sdiff.mp (partY0Prime_subset_sdiff hz)
    have hzw : z ≠ w := fun h ↦ (Finset.mem_sdiff.mp (partY0Prime_subset_sdiff (h ▸ hz))).2
      (Finset.mem_union_left _ (Finset.mem_union_left _ hw1))
    obtain ⟨hdegX, hdeg0p⟩ := degIn_X_eq_one_of_mem_partY0Prime hDCC1 hz
    have hx₀z : G.Adj x₀ z := by
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (degIn_apply G (partX0Prime G X Y) z ▸ hdeg0p)
      obtain ⟨hy0p, hzy⟩ := Finset.mem_filter.mp (hy ▸ Finset.mem_singleton_self y)
      rw [hX0p_eq, Finset.mem_singleton] at hy0p; exact hy0p ▸ hzy.symm
    have hX_adj_z : X.filter (G.Adj z) = {x₀} := by
      rw [degIn_apply] at hdegX
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hdegX
      have hx₀a := Finset.mem_singleton.mp
        (ha ▸ Finset.mem_filter.mpr ⟨(mem_partX0_iff.mp hx₀0).1, hx₀z.symm⟩)
      rwa [← hx₀a] at ha
    have hx₀X := (mem_partX0_iff.mp hx₀0).1
    have hux₀ := (G.mem_neighborFinset u x₀).mp hx₀X
    obtain ⟨y, hyx₀, hzy⟩ := exists_adj_ne_of_not_isCutVertex hconn (hcut x₀ hux₀.ne.symm)
      (ne_of_mem_X_mem_Y hx₀X hzY).symm (ne_u_of_mem_Y hzY) hux₀.ne
    have hyw : y = w := by
      by_cases hyu : y = u
      · exact absurd (hyu ▸ hzy.symm) (fun h ↦ (Finset.mem_sdiff.mp hzY).2
          (Finset.mem_insert_of_mem ((G.mem_neighborFinset u z).mpr h)))
      · by_cases hyX : y ∈ X
        · exact absurd (Finset.mem_singleton.mp (hX_adj_z ▸ Finset.mem_filter.mpr ⟨hyX, hzy⟩))
            hyx₀
        · have hyY : y ∈ Y := Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ y, Finset.mem_insert.not.mpr (not_or.mpr ⟨hyu, hyX⟩)⟩
          rw [hY_eq, Finset.mem_insert, Finset.mem_singleton] at hyY
          exact hyY.resolve_right (fun h ↦ G.loopless.irrefl z (h ▸ hzy))
    subst y
    have huv₁ := (G.mem_neighborFinset u v₁).mp hv₁X
    have huv₂ := (G.mem_neighborFinset u v₂).mp hv₂X
    have hnd : [w, z, x₀, u, v₂, v₁].Nodup := nodup_six_of
      ⟨⟨hzw.symm, (ne_of_mem_X_mem_Y hx₀X hw).symm, ne_u_of_mem_Y hw,
        (ne_of_mem_X_mem_Y hv₂X hw).symm, (ne_of_mem_X_mem_Y hv₁X hw).symm⟩,
       ⟨(ne_of_mem_X_mem_Y hx₀X hzY).symm, ne_u_of_mem_Y hzY,
        (ne_of_mem_X_mem_Y hv₂X hzY).symm, (ne_of_mem_X_mem_Y hv₁X hzY).symm⟩,
       ⟨hux₀.ne.symm, ne_of_mem_partX0_mem_partX1 hx₀0 hv₂, ne_of_mem_partX0_mem_partX1 hx₀0 hv₁⟩,
       ⟨huv₂.ne, huv₁.ne⟩, hv₁₂.ne.symm⟩
    exact hDCC1 (hasDCC1_cycle6 hnd hzy.symm hx₀z.symm hux₀.symm huv₂ hv₁₂.symm hv₁w
      (ne_of_mem_partX0_mem_partX1 hx₀0 hv₂) (.inl rfl) (.inr (.inr rfl)) hx₀w.symm hv₂w.symm)
  -- Now Y = {w}; split G at u into B = {u, w, v₁, v₂} ∪ X₀' (≃g graphF2 k) and A = V \ N_G[w]
  have hY_eq : Y = {w} := by
    have hU := partY_union_eq G X Y
    rw [hY0_e, hY0p_e, hY2p_e, hY2_e, hY1_eq] at hU
    simp only [Finset.empty_union, Finset.union_empty] at hU; exact hU.symm
  have hX0p_adj_w : ∀ y ∈ partX0Prime G X Y, G.Adj y w := fun y hy ↦ by
    obtain ⟨_, w', hw', hyw'⟩ := mem_partX0Prime_iff_adj_partY1_union_partY2Prime.mp hy
    have hw'Y : w' ∈ Y := (Finset.mem_union.mp hw').elim
      (fun h ↦ partY1_subset h) (fun h ↦ partY2Prime_subset h)
    exact (Finset.mem_singleton.mp (hY_eq ▸ hw'Y)) ▸ hyw'
  let X0p := partX0Prime G X Y
  let k := X0p.card
  have hk1 : 1 ≤ k := hX0p_pos
  have hk3 : k ≤ 3 := by change (partX0Prime G X Y).card ≤ 3; omega
  let eX0 : X0p ≃ Fin k := Fintype.equivOfCardEq (by simp [k])
  have huw : u ≠ w := (ne_u_of_mem_Y hw).symm
  have huv₁_ne : u ≠ v₁ := ((G.mem_neighborFinset u v₁).mp hv₁X).ne
  have huv₂_ne : u ≠ v₂ := ((G.mem_neighborFinset u v₂).mp hv₂X).ne
  have hu_notX0 : u ∉ X0p := fun h ↦
    G.notMem_neighborFinset_self u (mem_partX0_iff.mp (partX0Prime_subset_partX0 h)).1
  have hwv₁ : w ≠ v₁ := (ne_of_mem_X_mem_Y hv₁X hw).symm
  have hwv₂ : w ≠ v₂ := (ne_of_mem_X_mem_Y hv₂X hw).symm
  have hw_notX0 : w ∉ X0p := fun h ↦
    ne_of_mem_X_mem_Y (mem_partX0_iff.mp (partX0Prime_subset_partX0 h)).1 hw rfl
  have hv₁_notX0 : v₁ ∉ X0p := fun h ↦
    ne_of_mem_partX0_mem_partX1 (partX0Prime_subset_partX0 h) hv₁ rfl
  have hv₂_notX0 : v₂ ∉ X0p := fun h ↦
    ne_of_mem_partX0_mem_partX1 (partX0Prime_subset_partX0 h) hv₂ rfl
  let B : Set V := {z : V | z = u ∨ z = w ∨ z = v₁ ∨ z = v₂ ∨ z ∈ X0p}
  let A : Set V := {z : V | z = u ∨ (z ≠ w ∧ z ≠ v₁ ∧ z ≠ v₂ ∧ z ∉ X0p)}
  have hAB : A ∪ B = Set.univ := Set.ext fun z ↦ ⟨fun _ ↦ Set.mem_univ z, fun _ ↦ by
    by_cases hzu : z = u
    · exact .inl (.inl hzu)
    · by_cases hzw : z = w
      · exact .inr (.inr (.inl hzw))
      · by_cases hz1 : z = v₁
        · exact .inr (.inr (.inr (.inl hz1)))
        · by_cases hz2 : z = v₂
          · exact .inr (.inr (.inr (.inr (.inl hz2))))
          · by_cases hz0 : z ∈ X0p
            · exact .inr (.inr (.inr (.inr (.inr hz0))))
            · exact .inl (.inr ⟨hzw, hz1, hz2, hz0⟩)⟩
  have hinter : A ∩ B = {u} := Set.ext fun z ↦
    ⟨fun ⟨hzA, hzB⟩ ↦ hzA.elim id fun ⟨h1, h2, h3, h4⟩ ↦ hzB.elim id fun hB ↦ by tauto,
     fun h ↦ h ▸ ⟨.inl rfl, .inl rfl⟩⟩
  have hA_memX : ∀ {z : V}, z ∈ A → z ≠ u → z ∈ X ∧ z ≠ v₁ ∧ z ≠ v₂ ∧ z ∉ partX0 G X :=
    fun {z} hzA hzu ↦ by
      obtain ⟨hzw, hz1, hz2, hz0⟩ := hzA.resolve_left hzu
      have hzX : z ∈ X := by_contra fun hnX ↦ hzw <| Finset.mem_singleton.mp <|
        hY_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, Finset.mem_insert.not.mpr
          (not_or.mpr ⟨hzu, hnX⟩)⟩
      exact ⟨hzX, hz1, hz2, fun h0 ↦ hz0 (by
        dsimp only [X0p]; change z ∈ partX0 G X at h0
        rwa [← mem_partX0Prime_eq_partX0 hX0s] at h0)⟩
  have hsep : ∀ ⦃a b : V⦄, G.Adj a b → (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B) := by
    have no_cross : ∀ {x y : V}, x ∈ B → x ≠ u → y ∈ A → y ≠ u → ¬ G.Adj x y :=
      fun {x y} hxB hxu hyA hyu hxy ↦ by
        obtain ⟨hyX, hy1, hy2, hy0⟩ := hA_memX hyA hyu
        rcases hxB.resolve_left hxu with rfl | rfl | rfl | hx0
        · exact hy0 (filter_adj_sdiff_subset_partX0_of_mem_partX1 hDCC1 hv₁ hv₂ hv₁₂ hw hv₁w
            (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hyX, hxy⟩, Finset.mem_insert.not.mpr
              (not_or.mpr ⟨hy1, fun h ↦ hy2 (Finset.mem_singleton.mp h)⟩)⟩))
        · exact hy2 (Finset.mem_singleton.mp (hfv₁ ▸ Finset.mem_filter.mpr ⟨hyX, hxy⟩))
        · exact hy1 (Finset.mem_singleton.mp (hfv₂ ▸ Finset.mem_filter.mpr ⟨hyX, hxy⟩))
        · exact degIn_eq_zero_iff.mp
            (mem_partX0_iff.mp (partX0Prime_subset_partX0 hx0)).2 y hyX hxy
    intro a b hab
    have ha_cov : a ∈ A ∨ a ∈ B := (Set.mem_union a A B).mp (hAB.symm ▸ Set.mem_univ a)
    have hb_cov : b ∈ A ∨ b ∈ B := (Set.mem_union b A B).mp (hAB.symm ▸ Set.mem_univ b)
    rcases ha_cov with haA | haB <;> rcases hb_cov with hbA | hbB
    · exact .inl ⟨haA, hbA⟩
    · by_cases hau : a = u
      · exact .inr ⟨hau ▸ .inl rfl, hbB⟩
      · by_cases hbu : b = u
        · exact .inl ⟨haA, hbu ▸ .inl rfl⟩
        · exact absurd hab.symm (no_cross hbB hbu haA hau)
    · by_cases hbu : b = u
      · exact .inr ⟨haB, hbu ▸ .inl rfl⟩
      · by_cases hau : a = u
        · exact .inl ⟨hau ▸ .inl rfl, hbA⟩
        · exact absurd hab (no_cross haB hau hbA hbu)
    · exact .inr ⟨haB, hbB⟩
  let gVal : ℕ → V
    | 0 => u | 1 => w | 2 => v₁ | 3 => v₂
    | m + 4 => if hm : m < k then (eX0.symm ⟨m, hm⟩).1 else u
  have hgVal_mem : ∀ n, n < 4 + k → gVal n ∈ B := fun n hn ↦ by
    rcases n with _ | _ | _ | _ | m <;> dsimp [gVal]
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl rfl)))
    · have hm : m < k := by omega
      simp only [hm, ↓reduceDIte]; exact .inr (.inr (.inr (.inr (eX0.symm ⟨m, hm⟩).2)))
  let g : Fin (4 + k) → B := fun i ↦ ⟨gVal i.1, hgVal_mem i.1 i.2⟩
  let invB : B → Fin (4 + k) := fun ⟨z, hz⟩ ↦
    if h0 : z = u then ⟨0, by omega⟩
    else if h1 : z = w then ⟨1, by omega⟩
    else if h2 : z = v₁ then ⟨2, by omega⟩
    else if h3 : z = v₂ then ⟨3, by omega⟩
    else ⟨(eX0 ⟨z, by
      rcases hz with h | h | h | h | h
      exacts [absurd h h0, absurd h h1, absurd h h2, absurd h h3, h]⟩).1 + 4, by omega⟩
  have hleft : Function.LeftInverse invB g := by
    rintro ⟨_ | _ | _ | _ | m, hm⟩ <;> apply Fin.ext <;> dsimp [g, gVal, invB]
    · simp
    · simp [huw.symm]
    · simp [huv₁_ne.symm, hwv₁.symm]
    · simp [huv₂_ne.symm, hwv₂.symm, hv₁₂.ne.symm]
    · have hm' : m < k := by omega
      have hmem := (eX0.symm ⟨m, hm'⟩).2
      have hne0 : (eX0.symm ⟨m, hm'⟩).1 ≠ u := fun h ↦ hu_notX0 (h ▸ hmem)
      have hne1 : (eX0.symm ⟨m, hm'⟩).1 ≠ w := fun h ↦ hw_notX0 (h ▸ hmem)
      have hne2 : (eX0.symm ⟨m, hm'⟩).1 ≠ v₁ := fun h ↦ hv₁_notX0 (h ▸ hmem)
      have hne3 : (eX0.symm ⟨m, hm'⟩).1 ≠ v₂ := fun h ↦ hv₂_notX0 (h ▸ hmem)
      simp [hm', hne0, hne1, hne2, hne3]
  have hright : Function.RightInverse invB g := fun ⟨z, hz⟩ ↦ Subtype.ext <| by
    dsimp [invB, g, gVal]; split_ifs with h0 h1 h2 h3
    · exact h0.symm
    · exact h1.symm
    · exact h2.symm
    · exact h3.symm
    · simp
  have hnot_uw : ¬ G.Adj u w := fun h ↦ (Finset.mem_sdiff.mp hw).2
    (Finset.mem_insert_of_mem ((G.mem_neighborFinset u w).mpr h))
  have hX0_adj_u : ∀ y ∈ X0p, G.Adj u y := fun y hy ↦
    (G.mem_neighborFinset u y).mp (mem_partX0_iff.mp (partX0Prime_subset_partX0 hy)).1
  have hX0_not_v1 : ∀ y ∈ X0p, ¬ G.Adj v₁ y := fun y hy h ↦
    degIn_eq_zero_iff.mp (mem_partX0_iff.mp (partX0Prime_subset_partX0 hy)).2 v₁ hv₁X h.symm
  have hX0_not_v2 : ∀ y ∈ X0p, ¬ G.Adj v₂ y := fun y hy h ↦
    degIn_eq_zero_iff.mp (mem_partX0_iff.mp (partX0Prime_subset_partX0 hy)).2 v₂ hv₂X h.symm
  have hX0_not_X0 : ∀ y₁ ∈ X0p, ∀ y₂ ∈ X0p, ¬ G.Adj y₁ y₂ := fun y₁ hy₁ y₂ hy₂ h ↦
    degIn_eq_zero_iff.mp (mem_partX0_iff.mp (partX0Prime_subset_partX0 hy₁)).2 y₂
      (mem_partX0_iff.mp (partX0Prime_subset_partX0 hy₂)).1 h
  have huv₁ := (G.mem_neighborFinset u v₁).mp hv₁X
  have huv₂ := (G.mem_neighborFinset u v₂).mp hv₂X
  have hadj_le : ∀ {a b : Fin (4 + k)}, a.1 ≤ b.1 →
      (G.Adj (g a).1 (g b).1 ↔ (graphF2 k).Adj a b) := by
    rintro ⟨_ | _ | _ | _ | a', ha⟩ ⟨_ | _ | _ | _ | b', hb⟩ hle <;>
      dsimp only [g, gVal] <;> simp only [graphF2_adj] at hle ⊢
    all_goals try exact absurd hle (by omega)
    · exact iff_of_false (G.loopless.irrefl _) (by omega)
    · exact iff_of_false hnot_uw (by omega)
    · exact iff_of_true huv₁ (by omega)
    · exact iff_of_true huv₂ (by omega)
    · have hb' : b' < k := (by omega); simp only [hb', ↓reduceDIte]
      exact iff_of_true (hX0_adj_u _ (eX0.symm ⟨b', hb'⟩).2) (by omega)
    · exact iff_of_false (G.loopless.irrefl _) (by omega)
    · exact iff_of_true hv₁w.symm (by omega)
    · exact iff_of_true hv₂w.symm (by omega)
    · have hb' : b' < k := (by omega); simp only [hb', ↓reduceDIte]
      exact iff_of_true (hX0p_adj_w _ (eX0.symm ⟨b', hb'⟩).2).symm (by omega)
    · exact iff_of_false (G.loopless.irrefl _) (by omega)
    · exact iff_of_true hv₁₂ (by simp)
    · have hb' : b' < k := (by omega); simp only [hb', ↓reduceDIte]
      exact iff_of_false (hX0_not_v1 _ (eX0.symm ⟨b', hb'⟩).2) (by omega)
    · exact iff_of_false (G.loopless.irrefl _) (by omega)
    · have hb' : b' < k := (by omega); simp only [hb', ↓reduceDIte]
      exact iff_of_false (hX0_not_v2 _ (eX0.symm ⟨b', hb'⟩).2) (by omega)
    · have ha' : a' < k := (by omega); have hb' : b' < k := (by omega)
      simp only [ha', hb', ↓reduceDIte]
      exact iff_of_false (hX0_not_X0 _ (eX0.symm ⟨a', ha'⟩).2 _ (eX0.symm ⟨b', hb'⟩).2)
        (by omega)
  let eF2 : graphF2 k ≃g G.induce B :=
    { toFun := g, invFun := invB, left_inv := hleft, right_inv := hright
      map_rel_iff' := fun {a b} ↦ by
        change G.Adj (g a).1 (g b).1 ↔ (graphF2 k).Adj a b
        exact if h : a.1 ≤ b.1 then hadj_le h
          else (G.adj_comm _ _).trans ((hadj_le (by omega)).trans ((graphF2 k).adj_comm b a)) }
  let eB : G.induce B ≃g graphF2 k := eF2.symm
  have heB_u : eB ⟨u, .inl rfl⟩ = 0 := hleft ⟨0, by omega⟩
  by_cases hB_all : ∀ z : V, z ∈ B
  · let eG : G ≃g graphF2 k :=
      { toFun := fun z ↦ eB ⟨z, hB_all z⟩, invFun := fun i ↦ (eB.symm i).1
        left_inv := fun z ↦ by simp, right_inv := fun i ↦ by simp
        map_rel_iff' := fun {a b} ↦ eB.map_rel_iff (a := ⟨a, hB_all a⟩) (b := ⟨b, hB_all b⟩) }
    exact false_of_lt_adjSpectralRadius_of_card_eq hmax
      (by rw [card_graphK11_vertex (by omega), Fintype.card_congr eG.toEquiv, Fintype.card_fin])
      (not_hasDCC1_graphK11 (4 + k))
      (eG.adjSpectralRadius_eq ▸ adjSpectralRadius_graphF2_lt_graphK11 hk1 hk3)
  · push Not at hB_all; obtain ⟨z₀, hz₀B⟩ := hB_all
    have _ : Nonempty A := ⟨⟨u, .inl rfl⟩⟩
    have hz₀A : z₀ ∈ A :=
      ((Set.mem_union z₀ A B).mp (hAB.symm ▸ Set.mem_univ z₀)).resolve_right hz₀B
    have hz₀u : z₀ ≠ u := fun h ↦ hz₀B (h ▸ .inl rfl)
    have hA_not : ¬ HasDCC1 (G.induce A) := fun h ↦ hDCC1 (h.of_embedding (.induce A))
    have hA_conn : (G.induce A).Connected := by
      have hr : ∀ a : A, (G.induce A).Reachable ⟨u, .inl rfl⟩ a := fun ⟨a, ha⟩ ↦
        if hau : a = u then by subst hau; rfl
        else Adj.reachable ((G.mem_neighborFinset u a).mp (hA_memX ha hau).1)
      exact ⟨fun a b ↦ (hr a).symm.trans (hr b)⟩
    have hA_deg : 1 ≤ (G.induce A).degree ⟨u, .inl rfl⟩ := by
      rw [← card_neighborFinset_eq_degree, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
      exact ⟨⟨z₀, hz₀A⟩, ((G.induce A).mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset u z₀).mp (hA_memX hz₀A hz₀u).1)⟩
    have e_coal : G ≃g coalesce (G.induce A) (graphF2 k) ⟨u, .inl rfl⟩ 0 :=
      (iso_coalesce_of_subsingleton_inter hAB hinter hsep).trans
        (iso_coalesce_congr Iso.refl eB (by rfl) heB_u)
    exact false_of_lt_adjSpectralRadius_of_card_eq hmax
      (by rw [card_coalesce_vertex, card_graphK11_vertex (by omega),
            Fintype.card_congr e_coal.toEquiv, card_coalesce_vertex, Fintype.card_fin])
      ((hasDCC1_coalesce_iff _ _ _ _).not.mpr
        (not_or.mpr ⟨hA_not, not_hasDCC1_graphK11 (4 + k)⟩))
      (e_coal.adjSpectralRadius_eq ▸
        adjSpectralRadius_coalesce_graphF2_lt_graphK11 hA_conn hA_deg hk1 hk3)

/-- Section 4 Case 3.2.1(A): eliminates the branch where some adjacent pair in `partX1 G X` has
a common neighbor in `Y`. -/
theorem case321_common_Y {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h5 : 5 ≤ Fintype.card V) (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H → @SimpleGraph.adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ} {u : V}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hx_max : ∀ v, x v ≤ x u) (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    (hX0s : partX0Star G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u)) = ∅)
    (hX0p : (partX0Prime G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u))).Nonempty)
    (hcom : ∃ v₁ ∈ partX1 G (G.neighborFinset u), ∃ v₂ ∈ partX1 G (G.neighborFinset u),
      G.Adj v₁ v₂ ∧ ¬ Disjoint ((Finset.univ \ insert u (G.neighborFinset u)).filter (G.Adj v₁))
        ((Finset.univ \ insert u (G.neighborFinset u)).filter (G.Adj v₂))) : False := by
  obtain ⟨v₁, hv₁, v₂, hv₂, hv₁₂, hndisj⟩ := hcom
  obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp hndisj
  obtain ⟨hwY, hv₁w⟩ := Finset.mem_filter.mp hw1
  have hv₂w := (Finset.mem_filter.mp hw2).2
  rcases partXOf_subset_or_subset_of_mem_partX1 hDCC1 hv₁ hv₂ hv₁₂ with hsub | hsub
  · exact case321_common_Y_ordered h5 hDCC1 hconn hmax hspec hx_pos hx_eig hx_max hcut hX0s hX0p
      hv₂ hv₁ hv₁₂.symm hwY hv₂w hv₁w hsub
  · exact case321_common_Y_ordered h5 hDCC1 hconn hmax hspec hx_pos hx_eig hx_max hcut hX0s hX0p
      hv₁ hv₂ hv₁₂ hwY hv₁w hv₂w hsub

end Case321CommonY

/-! ### 3. Case 3.2.1(B): Disjoint `Y`-Neighborhoods for Every Adjacent `X₁`-Pair -/

section Case321DisjointY

private lemma case321_disjoint_y1_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H → @SimpleGraph.adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius)
    {u v₁ v₂ w : V} (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    (hv₁ : v₁ ∈ partX1 G (G.neighborFinset u)) (hv₂ : v₂ ∈ partX1 G (G.neighborFinset u))
    (hv₁₂ : G.Adj v₁ v₂) (hw : w ∈ Finset.univ \ insert u (G.neighborFinset u))
    (hnv₂w : ¬ G.Adj v₂ w) (hX1 : partX1 G (G.neighborFinset u) = {v₁, v₂})
    (hX2 : partX2 G (G.neighborFinset u) = ∅)
    (hX0p_eq : partX0Prime G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u)) = partX0 G (G.neighborFinset u))
    (hX0p_le : (partX0Prime G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u))).card ≤ 2)
    (hY : Finset.univ \ insert u (G.neighborFinset u) = {w}) : False := by
  classical
  set X := G.neighborFinset u; set Y := Finset.univ \ insert u X
  have hv₁X := (mem_partX1_iff.mp hv₁).1; have hv₂X := (mem_partX1_iff.mp hv₂).1
  let G' : SimpleGraph V := G ⊔ SimpleGraph.edge v₂ w
  have hv₂w_ne : v₂ ≠ w := ne_of_mem_X_mem_Y hv₂X hw
  have hlt : G.adjSpectralRadius < G'.adjSpectralRadius :=
    adjSpectralRadius_lt_add_edge hv₂w_ne hnv₂w (hconn.mono le_sup_left)
  let A : Set V := {z : V | z = u ∨ z ∈ partX3 G X}
  let B : Set V := {z : V | z ∉ partX3 G X}
  have hv₂_not3 : v₂ ∉ partX3 G X := fun h ↦ ne_of_mem_partX1_mem_partX3 hv₂ h rfl
  have hv₁_not3 : v₁ ∉ partX3 G X := fun h ↦ ne_of_mem_partX1_mem_partX3 hv₁ h rfl
  have hw_not3 : w ∉ partX3 G X := fun h ↦ ne_of_mem_X_mem_Y (mem_partX3_iff.mp h).1 hw rfl
  have hinter : (A ∩ B).Subsingleton := fun a ⟨haA, haB⟩ b ⟨hbA, hbB⟩ ↦
    (haA.resolve_right haB).trans (hbA.resolve_right hbB).symm
  have hsep : ∀ ⦃a b : V⦄, G'.Adj a b → (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B) := fun a b hab ↦ by
    rcases hab with hG | hedge
    · by_cases ha3 : a ∈ partX3 G X
      · exact .inl ⟨.inr ha3, adj_mem_insert_partX3_of_mem_partX3 hDCC1 hconn hcut ha3 hG⟩
      · by_cases hb3 : b ∈ partX3 G X
        · exact .inl ⟨adj_mem_insert_partX3_of_mem_partX3 hDCC1 hconn hcut hb3 hG.symm, .inr hb3⟩
        · exact .inr ⟨ha3, hb3⟩
    · rcases ((SimpleGraph.edge_adj v₂ w a b).mp hedge).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inr ⟨hv₂_not3, hw_not3⟩, .inr ⟨hw_not3, hv₂_not3⟩]
  have hA_not : ¬ HasDCC1 (G'.induce A) := fun h ↦ by
    have hv₂A : v₂ ∉ A := fun hA ↦ hA.elim ((G.mem_neighborFinset u v₂).mp hv₂X).ne.symm hv₂_not3
    have hwA : w ∉ A := fun hA ↦ hA.elim (ne_u_of_mem_Y hw) hw_not3
    let isoA : G'.induce A ≃g G.induce A :=
      { toEquiv := Equiv.refl A
        map_rel_iff' := fun {a b} ↦ ⟨Or.inl, fun hab ↦ by
          rw [induce_adj] at hab
          change G.Adj a.1 b.1 ∨ (SimpleGraph.edge v₂ w).Adj a.1 b.1 at hab
          rcases hab with hG | hedge
          · exact hG
          · rcases ((SimpleGraph.edge_adj v₂ w a.1 b.1).mp hedge).1 with ⟨h1, _⟩ | ⟨h1, _⟩
            exacts [absurd (h1 ▸ a.2) hv₂A, absurd (h1 ▸ a.2) hwA]⟩ }
    exact hDCC1 (HasDCC1.of_embedding (.induce A) ((Iso.hasDCC1_iff isoA).mp h))
  have hB_not : ¬ HasDCC1 (G'.induce B) := fun h ↦ by
    obtain ⟨_, c, hc'⟩ := hasDCC1_iff.mp h
    obtain ⟨z, hc⟩ := isDCC1_iff.mp hc'
    have hcyc := (isDCC1At_iff.mp hc).1
    obtain ⟨s, hs4, hs⟩ := (isDCC1At_iff_exists_finset_four_neighbors hcyc hc.mem_support).mp hc
    have hcov : ∀ y ∈ B, y = u ∨ y = w ∨ y = v₁ ∨ y = v₂ ∨ y ∈ partX0 G X := fun y hyB ↦ by
      by_cases hyu : y = u
      · exact .inl hyu
      · by_cases hyX : y ∈ X
        · have hm := partX_union_eq G X ▸ hyX; simp only [Finset.mem_union] at hm
          rcases hm with ((hy0 | hy1) | hy2) | hy3
          · exact .inr (.inr (.inr (.inr hy0)))
          · rw [hX1, Finset.mem_insert, Finset.mem_singleton] at hy1
            exact hy1.elim (fun h1 ↦ .inr (.inr (.inl h1)))
              (fun h2 ↦ .inr (.inr (.inr (.inl h2))))
          · exact absurd hy2 (hX2 ▸ Finset.notMem_empty y)
          · exact absurd hy3 hyB
        · have hyY : y ∈ Y := Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ y, Finset.mem_insert.not.mpr (not_or.mpr ⟨hyu, hyX⟩)⟩
          exact .inr (.inl (Finset.mem_singleton.mp (hY ▸ hyY)))
    have hG'_adj :
        ∀ a b : V, G'.Adj a b → G.Adj a b ∨ (a = v₂ ∧ b = w) ∨ (a = w ∧ b = v₂) :=
      fun a b hab ↦
        hab.elim Or.inl fun hedge ↦ Or.inr ((SimpleGraph.edge_adj v₂ w a b).mp hedge).1
    have hadj_x0 : ∀ a ∈ partX0 G X, ∀ y ∈ B, G'.Adj a y → y = u ∨ y = w := fun a ha y hy hay ↦ by
      have hGay : G.Adj a y := (hG'_adj a y hay).elim id fun he ↦ he.elim
        (fun h1 ↦ absurd h1.1 (ne_of_mem_partX0_mem_partX1 ha hv₂))
        (fun h2 ↦ absurd h2.1 (ne_of_mem_X_mem_Y (mem_partX0_iff.mp ha).1 hw))
      rcases hcov y hy with hyu | hyw | hy1 | hy2 | hy0
      exacts [.inl hyu, .inr hyw,
        absurd (hy1 ▸ hGay) (degIn_eq_zero_iff.mp (mem_partX0_iff.mp ha).2 v₁ hv₁X),
        absurd (hy2 ▸ hGay) (degIn_eq_zero_iff.mp (mem_partX0_iff.mp ha).2 v₂ hv₂X),
        absurd hGay (degIn_eq_zero_iff.mp (mem_partX0_iff.mp ha).2 y (mem_partX0_iff.mp hy0).1)]
    have hadj_v1 : ∀ y ∈ B, G'.Adj v₁ y → y = u ∨ y = w ∨ y = v₂ := fun y hy h1y ↦ by
      have hG1y : G.Adj v₁ y := (hG'_adj v₁ y h1y).elim id fun he ↦ he.elim
        (fun h1 ↦ absurd h1.1 hv₁₂.ne) (fun h2 ↦ absurd h2.1 (ne_of_mem_X_mem_Y hv₁X hw))
      rcases hcov y hy with hyu | hyw | hy1 | hy2 | hy0
      exacts [.inl hyu, .inr (.inl hyw), absurd (hy1 ▸ hG1y) (G.loopless.irrefl v₁),
        .inr (.inr hy2),
        absurd hG1y.symm (degIn_eq_zero_iff.mp (mem_partX0_iff.mp hy0).2 v₁ hv₁X)]
    have hadj_v2 : ∀ y ∈ B, G'.Adj v₂ y → y = u ∨ y = w ∨ y = v₁ := fun y hy h2y ↦ by
      rcases hG'_adj v₂ y h2y with hG2y | ⟨_, hyw⟩ | ⟨h2w, _⟩
      · rcases hcov y hy with hyu | hyw | hy1 | hy2 | hy0
        exacts [.inl hyu, .inr (.inl hyw), .inr (.inr hy1),
          absurd (hy2 ▸ hG2y) (G.loopless.irrefl v₂),
          absurd hG2y.symm (degIn_eq_zero_iff.mp (mem_partX0_iff.mp hy0).2 v₂ hv₂X)]
      · exact .inr (.inl hyw)
      · exact absurd h2w hv₂w_ne
    have hnot_uw : ¬ G'.Adj u w := fun h ↦ by
      rcases hG'_adj u w h with hGuw | ⟨hu2, _⟩ | ⟨huw, _⟩
      · exact (Finset.mem_sdiff.mp hw).2
          (Finset.mem_insert_of_mem ((G.mem_neighborFinset u w).mpr hGuw))
      · exact ((G.mem_neighborFinset u v₂).mp hv₂X).ne hu2
      · exact ne_u_of_mem_Y hw huw.symm
    have hz_uw : z.1 = u ∨ z.1 = w := by
      by_contra hnot; rw [not_or] at hnot
      let t : Finset V :=
        if z.1 = v₁ then {u, w, v₂} else if z.1 = v₂ then {u, w, v₁} else {u, w}
      have ht_le : t.card ≤ 3 := by
        dsimp only [t]; split_ifs
        · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
        · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
        · exact Finset.card_le_two.trans (by omega)
      have himg : s.image Subtype.val ⊆ t := fun yv hy ↦ by
        obtain ⟨y, hy_s, rfl⟩ := Finset.mem_image.mp hy
        have hadj : G'.Adj z.1 y.1 := (hs y hy_s).2
        dsimp only [t]
        rcases hcov z.1 z.2 with hzu | hzw | hz1 | hz2 | hz0
        · exact absurd hzu hnot.1
        · exact absurd hzw hnot.2
        · rw [hz1] at hadj; simp only [hz1, ↓reduceIte]
          rcases hadj_v1 y.1 y.2 hadj with hy' | hy' | hy' <;> simp [hy']
        · rw [hz2] at hadj; simp only [hz2, hv₁₂.ne.symm, ↓reduceIte]
          rcases hadj_v2 y.1 y.2 hadj with hy' | hy' | hy' <;> simp [hy']
        · simp only [ne_of_mem_partX0_mem_partX1 hz0 hv₁,
            ne_of_mem_partX0_mem_partX1 hz0 hv₂, ↓reduceIte]
          rcases hadj_x0 z.1 hz0 y.1 y.2 hadj with hy' | hy' <;> simp [hy']
      have hsc : s.card ≤ t.card := by
        rw [← Finset.card_image_of_injective s Subtype.val_injective]
        exact Finset.card_le_card himg
      omega
    have himg_sub : s.image Subtype.val ⊆ insert v₁ (insert v₂ (partX0 G X)) := fun yv hy ↦ by
      obtain ⟨y, hy_s, rfl⟩ := Finset.mem_image.mp hy
      have hadj : G'.Adj z.1 y.1 := (hs y hy_s).2
      have hnyu : y.1 ≠ u := fun hyu ↦ hz_uw.elim
        (fun hzu ↦ G'.loopless.irrefl u (by rw [hzu, hyu] at hadj; exact hadj))
        (fun hzw ↦ hnot_uw (by rw [hzw, hyu] at hadj; exact hadj.symm))
      have hnyw : y.1 ≠ w := fun hyw ↦ hz_uw.elim
        (fun hzu ↦ hnot_uw (by rw [hzu, hyw] at hadj; exact hadj))
        (fun hzw ↦ G'.loopless.irrefl w (by rw [hzw, hyw] at hadj; exact hadj))
      rcases hcov y.1 y.2 with hyu | hyw | hy1 | hy2 | hy0
      exacts [absurd hyu hnyu, absurd hyw hnyw, hy1 ▸ Finset.mem_insert_self _ _,
        hy2 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy0)]
    have hX0_card : (partX0 G X).card = 2 := by
      have hsc : s.card ≤ (insert v₁ (insert v₂ (partX0 G X))).card := by
        rw [← Finset.card_image_of_injective s Subtype.val_injective]
        exact Finset.card_le_card himg_sub
      have hle1 := Finset.card_insert_le v₁ (insert v₂ (partX0 G X))
      have hle2 := Finset.card_insert_le v₂ (partX0 G X)
      have hle3 : (partX0 G X).card ≤ 2 := by rw [← hX0p_eq]; exact hX0p_le
      omega
    have himg_eq : s.image Subtype.val = insert v₁ (insert v₂ (partX0 G X)) :=
      Finset.eq_of_subset_of_card_le himg_sub <| by
        have hsc : s.card = (s.image Subtype.val).card :=
          (Finset.card_image_of_injective s Subtype.val_injective).symm
        have hle1 := Finset.card_insert_le v₁ (insert v₂ (partX0 G X))
        have hle2 := Finset.card_insert_le v₂ (partX0 G X)
        omega
    obtain ⟨x₁, x₂, hx₁₂, hx₀_eq⟩ := Finset.card_eq_two.mp hX0_card
    have hx₁0 : x₁ ∈ partX0 G X := hx₀_eq ▸ Finset.mem_insert_self _ _
    have hx₂0 : x₂ ∈ partX0 G X := hx₀_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have huB : u ∈ B := fun h3 ↦ G.notMem_neighborFinset_self u (mem_partX3_iff.mp h3).1
    have hwB : w ∈ B := hw_not3; have hv₁B : v₁ ∈ B := hv₁_not3
    have hx₁B : x₁ ∈ B := fun h3 ↦ ne_of_mem_partX0_mem_partX3 hx₁0 h3 rfl
    have hx₂B : x₂ ∈ B := fun h3 ↦ ne_of_mem_partX0_mem_partX3 hx₂0 h3 rfl
    have hmem_c : ∀ {a : V} (haB : a ∈ B), a ∈ insert v₁ (insert v₂ (partX0 G X)) →
        (⟨a, haB⟩ : B) ∈ c.support := fun {a} haB ha_in ↦ by
      obtain ⟨y, hy_s, hy_eq⟩ := Finset.mem_image.mp (himg_eq ▸ ha_in)
      exact (Subtype.ext hy_eq : y = ⟨a, haB⟩) ▸ (hs y hy_s).1
    have hx₁_edges : ∀ {a : V} (ha0 : a ∈ partX0 G X) (haB : a ∈ B),
        s(⟨u, huB⟩, ⟨a, haB⟩) ∈ c.edges ∧ s(⟨w, hwB⟩, ⟨a, haB⟩) ∈ c.edges ∧
        ⟨u, huB⟩ ∈ c.support ∧ ⟨w, hwB⟩ ∈ c.support := fun {a} ha0 haB ↦ by
      have ha_sup := hmem_c haB (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha0))
      obtain ⟨p₁, p₂, hp12, hp1s, hp2s, ha1, ha2, hedge⟩ := exists_two_cycle_neighbors hcyc ha_sup
      have hp1_uw := hadj_x0 _ ha0 p₁.1 p₁.2 ha1
      have hp2_uw := hadj_x0 _ ha0 p₂.1 p₂.2 ha2
      have hne12 : p₁.1 ≠ p₂.1 := Subtype.val_injective.ne hp12
      rcases hp1_uw with h1 | h1 <;> rcases hp2_uw with h2 | h2
      · exact absurd (h1.trans h2.symm) hne12
      · have hp1e : p₁ = ⟨u, huB⟩ := Subtype.ext h1
        have hp2e : p₂ = ⟨w, hwB⟩ := Subtype.ext h2
        exact ⟨by rw [← hp1e, Sym2.eq_swap]; exact (hedge p₁).mpr (.inl rfl),
          by rw [← hp2e, Sym2.eq_swap]; exact (hedge p₂).mpr (.inr rfl),
          hp1e ▸ hp1s, hp2e ▸ hp2s⟩
      · have hp1e : p₁ = ⟨w, hwB⟩ := Subtype.ext h1
        have hp2e : p₂ = ⟨u, huB⟩ := Subtype.ext h2
        exact ⟨by rw [← hp2e, Sym2.eq_swap]; exact (hedge p₂).mpr (.inr rfl),
          by rw [← hp1e, Sym2.eq_swap]; exact (hedge p₁).mpr (.inl rfl),
          hp2e ▸ hp2s, hp1e ▸ hp1s⟩
      · exact absurd (h1.trans h2.symm) hne12
    obtain ⟨hux₁_e, hwx₁_e, hu_sup, hw_sup⟩ := hx₁_edges hx₁0 hx₁B
    obtain ⟨hux₂_e, hwx₂_e, _, _⟩ := hx₁_edges hx₂0 hx₂B
    have hv₁_sup := hmem_c hv₁B (Finset.mem_insert_self _ _)
    obtain ⟨q₁, q₂, hq12, _, _, hq1a, hq2a, hq_edge⟩ := exists_two_cycle_neighbors hcyc hv₁_sup
    have hq1_in := hadj_v1 q₁.1 q₁.2 hq1a
    have hq2_in := hadj_v1 q₂.1 q₂.2 hq2a
    have hne_q12 : q₁.1 ≠ q₂.1 := Subtype.val_injective.ne hq12
    have hkill_three : ∀ {hub : B} (hhub : hub ∈ c.support),
        s(hub, ⟨x₁, hx₁B⟩) ∈ c.edges → s(hub, ⟨x₂, hx₂B⟩) ∈ c.edges →
        s(hub, ⟨v₁, hv₁B⟩) ∈ c.edges → False := fun hhub he1 he2 he3 ↦ by
      obtain ⟨r₁, r₂, _, _, _, _, _, hr_edge⟩ := exists_two_cycle_neighbors hcyc hhub
      have h1 := (hr_edge ⟨x₁, hx₁B⟩).mp he1
      have h2 := (hr_edge ⟨x₂, hx₂B⟩).mp he2
      have h3 := (hr_edge ⟨v₁, hv₁B⟩).mp he3
      have hne1v : x₁ ≠ v₁ := ne_of_mem_partX0_mem_partX1 hx₁0 hv₁
      have hne2v : x₂ ≠ v₁ := ne_of_mem_partX0_mem_partX1 hx₂0 hv₁
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
      all_goals first
        | exact hx₁₂ (Subtype.mk.inj (h1.trans h2.symm))
        | exact hne1v (Subtype.mk.inj (h1.trans h3.symm))
        | exact hne2v (Subtype.mk.inj (h2.trans h3.symm))
    rcases hq1_in with h1 | h1 | h1
    · exact hkill_three hu_sup hux₁_e hux₂_e
        (by rw [Sym2.eq_swap]; exact (hq_edge ⟨u, huB⟩).mpr (.inl (Subtype.ext h1.symm)))
    · exact hkill_three hw_sup hwx₁_e hwx₂_e
        (by rw [Sym2.eq_swap]; exact (hq_edge ⟨w, hwB⟩).mpr (.inl (Subtype.ext h1.symm)))
    · rcases hq2_in with h2 | h2 | h2
      · exact hkill_three hu_sup hux₁_e hux₂_e
          (by rw [Sym2.eq_swap]; exact (hq_edge ⟨u, huB⟩).mpr (.inr (Subtype.ext h2.symm)))
      · exact hkill_three hw_sup hwx₁_e hwx₂_e
          (by rw [Sym2.eq_swap]; exact (hq_edge ⟨w, hwB⟩).mpr (.inr (Subtype.ext h2.symm)))
      · exact absurd (h1.trans h2.symm) hne_q12
  have hG'_notDCC1 : ¬ HasDCC1 G' := by
    rw [hasDCC1_iff_of_subsingleton_inter hinter hsep]; exact not_or.mpr ⟨hA_not, hB_not⟩
  exact absurd (@hmax G' _ hG'_notDCC1) (not_le_of_gt hlt)

private lemma case321_disjoint_y1_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h5 : 5 ≤ Fintype.card V) (hDCC1 : ¬ HasDCC1 G)
    (hconn : G.Connected)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H → @SimpleGraph.adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ} {u : V}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hx_max : ∀ v, x v ≤ x u) (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    (hX0s : partX0Star G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u)) = ∅)
    {v₁ v₂ x₁ w₁ w₂ : V} (hv₁ : v₁ ∈ partX1 G (G.neighborFinset u))
    (hv₂ : v₂ ∈ partX1 G (G.neighborFinset u)) (hv₁₂ : G.Adj v₁ v₂)
    (hx₁ : partX0Prime G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u)) = {x₁})
    (hX1 : partX1 G (G.neighborFinset u) = {v₁, v₂})
    (hX2 : partX2 G (G.neighborFinset u) = ∅) (hX2c : partX2Center G (G.neighborFinset u) = ∅)
    (hw₁₂ : w₁ ≠ w₂) (hY : Finset.univ \ insert u (G.neighborFinset u) = {w₁, w₂})
    (hdisj : Disjoint ((Finset.univ \ insert u (G.neighborFinset u)).filter (G.Adj v₁))
      ((Finset.univ \ insert u (G.neighborFinset u)).filter (G.Adj v₂)))
    (hY1_eq : partY1 G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) =
      Finset.univ \ insert u (G.neighborFinset u)) : False := by
  classical
  set X := G.neighborFinset u; set Y := Finset.univ \ insert u X
  have hv₁X := (mem_partX1_iff.mp hv₁).1; have hv₂X := (mem_partX1_iff.mp hv₂).1
  have hx₁0p : x₁ ∈ partX0Prime G X Y := hx₁ ▸ Finset.mem_singleton_self x₁
  have hx₁0 : x₁ ∈ partX0 G X := partX0Prime_subset_partX0 hx₁0p
  have hx₁X := (mem_partX0_iff.mp hx₁0).1
  have hw₁Y : w₁ ∈ Y := hY ▸ Finset.mem_insert_self _ _
  have hw₂Y : w₂ ∈ Y := hY ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hdisj_pair : ∀ w ∈ Y, (G.Adj v₁ w ∨ G.Adj v₂ w) ∧ ¬ (G.Adj v₁ w ∧ G.Adj v₂ w) := by
    intro w hw
    obtain ⟨_, a, ha1, haw⟩ := mem_partY1_iff.mp (hY1_eq.symm ▸ hw)
    rw [hX1, Finset.mem_insert, Finset.mem_singleton] at ha1
    refine ⟨ha1.elim (fun h ↦ .inl (h ▸ haw)) (fun h ↦ .inr (h ▸ haw)), fun ⟨h1, h2⟩ ↦
      Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨hw, h1⟩)
        (Finset.mem_filter.mpr ⟨hw, h2⟩)⟩
  have heX1 : crossEdgeCount G (partX1 G X) Y = 2 := by
    rw [crossEdgeCount_eq_sum_degIn_right, hY, Finset.sum_pair hw₁₂, degIn_apply, degIn_apply,
      hX1]
    have hdeg1 : ∀ w ∈ Y, ({v₁, v₂} : Finset V).filter (G.Adj w) =
        if G.Adj v₁ w then {v₁} else {v₂} := fun w hw ↦ by
      obtain ⟨hor, hnot⟩ := hdisj_pair w hw
      by_cases h1 : G.Adj v₁ w
      · simp only [h1, ↓reduceIte]
        exact Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, h1.symm⟩, fun z hz ↦
            (Finset.mem_insert.mp (Finset.mem_filter.mp hz).1).elim id fun h2 ↦
              absurd ⟨h1, Finset.mem_singleton.mp h2 ▸ (Finset.mem_filter.mp hz).2.symm⟩ hnot⟩
      · simp only [h1, ↓reduceIte]
        exact Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            (hor.resolve_left h1).symm⟩, fun z hz ↦
            (Finset.mem_insert.mp (Finset.mem_filter.mp hz).1).elim
              (fun h ↦ absurd (h ▸ (Finset.mem_filter.mp hz).2.symm) h1) Finset.mem_singleton.mp⟩
    rw [hdeg1 w₁ hw₁Y, hdeg1 w₂ hw₂Y]; split_ifs <;> simp
  have heX2 : crossEdgeCount G (partX2 G X) Y = 0 := by
    rw [hX2, crossEdgeCount_eq_sum_degIn_left]; simp
  have hspec_bd : 3 * (Fintype.card V - 3) ≤
      X.card + 2 * inducedEdgeCount G X + crossEdgeCount G X Y :=
    three_mul_sub_three_le_neighborhood_bound h5 hspec hx_eig (hx_pos u) hx_max
  have hn : Fintype.card V = 1 + (partX0Star G X Y).card + (partX0Prime G X Y).card +
      (partX1 G X).card + (partX2 G X).card + (partX3 G X).card + (partY0 G X Y).card +
      (partY0Prime G X Y).card + (partY1 G X Y).card + (partY2Prime G X Y).card +
      (partY2 G X Y).card := card_eq_one_add_parts hDCC1 u
  have hXcard := card_eq_sum_card_partX G X
  have heX : 2 * inducedEdgeCount G X = (partX1 G X).card + 2 * (partX2 G X).card -
      2 * (partX2Center G X).card + 2 * (partX3 G X).card := two_mul_inducedEdgeCount_X hDCC1 u
  have heXY : crossEdgeCount G X Y = crossEdgeCount G (partX0Prime G X Y) Y +
      crossEdgeCount G (partX1 G X) Y + crossEdgeCount G (partX2 G X) Y :=
    crossEdgeCount_X_Y_eq_of_partX0Star_empty hDCC1 hconn hcut hX0s
  have hX0_eq : partX0 G X = {x₁} := (mem_partX0Prime_eq_partX0 hX0s).symm.trans hx₁
  have hX0s_c : (partX0Star G X Y).card = 0 := by dsimp only [X, Y]; rw [hX0s, Finset.card_empty]
  have hX0p_c : (partX0Prime G X Y).card = 1 := by
    dsimp only [X, Y]; rw [hx₁, Finset.card_singleton]
  have hX0_c : (partX0 G X).card = 1 := by rw [hX0_eq, Finset.card_singleton]
  have hX1_c : (partX1 G X).card = 2 := by rw [hX1, Finset.card_pair hv₁₂.ne]
  have hX2_c : (partX2 G X).card = 0 := by rw [hX2, Finset.card_empty]
  have hX2c_c : (partX2Center G X).card = 0 := by rw [hX2c, Finset.card_empty]
  have hY_c : Y.card = 2 := by rw [hY, Finset.card_pair hw₁₂]
  have hYc : Y.card = (partY0 G X Y).card + (partY0Prime G X Y).card + (partY1 G X Y).card +
      (partY2Prime G X Y).card + (partY2 G X Y).card := card_partY_eq hDCC1 u
  have hY1_c : (partY1 G X Y).card = 2 := by dsimp only [X, Y]; rw [hY1_eq, hY_c]
  have h4le : 4 ≤ crossEdgeCount G X Y := by omega
  have heX0p : crossEdgeCount G (partX0Prime G X Y) Y = (Y.filter (G.Adj x₁)).card := by
    rw [hx₁, crossEdgeCount_eq_sum_degIn_left, Finset.sum_singleton, degIn_apply]
  have hx₁w_card : 2 ≤ (({w₁, w₂} : Finset V).filter (G.Adj x₁)).card := by
    rw [← hY, ← heX0p]; omega
  have hx₁w₁ : G.Adj x₁ w₁ := by
    by_contra h
    have hsub : ({w₁, w₂} : Finset V).filter (G.Adj x₁) ⊆ {w₂} := fun z hz ↦
      (Finset.mem_insert.mp (Finset.mem_filter.mp hz).1).elim
        (fun e ↦ absurd (e ▸ (Finset.mem_filter.mp hz).2) h) id
    have := (Finset.card_le_card hsub).trans (by simp : ({w₂} : Finset V).card ≤ 1); omega
  have hx₁w₂ : G.Adj x₁ w₂ := by
    by_contra h
    have hsub : ({w₁, w₂} : Finset V).filter (G.Adj x₁) ⊆ {w₁} := fun z hz ↦
      (Finset.mem_insert.mp (Finset.mem_filter.mp hz).1).elim
        (fun e ↦ e ▸ Finset.mem_singleton_self _)
        (fun e ↦ absurd (Finset.mem_singleton.mp e ▸ (Finset.mem_filter.mp hz).2) h)
    have := (Finset.card_le_card hsub).trans (by simp : ({w₁} : Finset V).card ≤ 1); omega
  have kill_H : ∀ {a₁ a₂ z₁ z₂ : V} {H : SimpleGraph (Fin 6)} [DecidableRel H.Adj],
      a₁ ∈ partX1 G X → a₂ ∈ partX1 G X → G.Adj a₁ a₂ → z₁ ∈ Y → z₂ ∈ Y → z₁ ≠ z₂ →
      (∀ z ∈ partX1 G X, z = a₁ ∨ z = a₂) →
      (G.Adj a₁ z₁ ↔ H.Adj 1 4) → (G.Adj a₁ z₂ ↔ H.Adj 1 5) →
      (G.Adj a₂ z₁ ↔ H.Adj 2 4) → (G.Adj a₂ z₂ ↔ H.Adj 2 5) →
      (G.Adj x₁ z₁ ↔ H.Adj 3 4) → (G.Adj x₁ z₂ ↔ H.Adj 3 5) →
      (G.Adj z₁ z₂ ↔ H.Adj 4 5) →
      H.Adj 0 1 ∧ H.Adj 0 2 ∧ H.Adj 0 3 ∧ ¬ H.Adj 0 4 ∧ ¬ H.Adj 0 5 ∧
      H.Adj 1 2 ∧ ¬ H.Adj 1 3 ∧ ¬ H.Adj 2 3 →
      H.adjSpectralRadius < (graphK11 6).adjSpectralRadius →
      (∀ r : ℕ, 1 ≤ r →
        (coalesce (windmillGraph r) H (Sum.inl ()) 0).adjSpectralRadius <
          (coalesce (windmillGraph r) (graphK11 6)
            (Sum.inl ()) ⟨0, ⟨0, by simp⟩⟩).adjSpectralRadius) → False := by
    intro a₁ a₂ z₁ z₂ H _ ha₁ ha₂ ha₁₂ hz₁ hz₂ hz₁₂ ha_cov h14 h15 h24 h25 h34 h35 h45 hH
      hlt_b hlt_c
    have ha₁X := (mem_partX1_iff.mp ha₁).1; have ha₂X := (mem_partX1_iff.mp ha₂).1
    have hua₁ := (G.mem_neighborFinset u a₁).mp ha₁X
    have hua₂ := (G.mem_neighborFinset u a₂).mp ha₂X
    have hux₁ := (G.mem_neighborFinset u x₁).mp hx₁X
    have hnd : [u, a₁, a₂, x₁, z₁, z₂].Nodup := nodup_six_of
      ⟨⟨hua₁.ne, hua₂.ne, hux₁.ne, (ne_u_of_mem_Y hz₁).symm, (ne_u_of_mem_Y hz₂).symm⟩,
       ⟨ha₁₂.ne, (ne_of_mem_partX0_mem_partX1 hx₁0 ha₁).symm, ne_of_mem_X_mem_Y ha₁X hz₁,
        ne_of_mem_X_mem_Y ha₁X hz₂⟩,
       ⟨(ne_of_mem_partX0_mem_partX1 hx₁0 ha₂).symm, ne_of_mem_X_mem_Y ha₂X hz₁,
        ne_of_mem_X_mem_Y ha₂X hz₂⟩,
       ⟨ne_of_mem_X_mem_Y hx₁X hz₁, ne_of_mem_X_mem_Y hx₁X hz₂⟩, hz₁₂⟩
    have hnot3 : ∀ z ∈ ({u, a₁, a₂, x₁, z₁, z₂} : Finset V), z ∉ partX3 G X := by
      intro z hz h3; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [G.notMem_neighborFinset_self _ (mem_partX3_iff.mp h3).1,
        ne_of_mem_partX1_mem_partX3 ha₁ h3 rfl, ne_of_mem_partX1_mem_partX3 ha₂ h3 rfl,
        ne_of_mem_partX0_mem_partX3 hx₁0 h3 rfl,
        ne_of_mem_X_mem_Y (mem_partX3_iff.mp h3).1 hz₁ rfl,
        ne_of_mem_X_mem_Y (mem_partX3_iff.mp h3).1 hz₂ rfl]
    have hcov : ∀ z, z ∉ partX3 G X →
        z = u ∨ z = a₁ ∨ z = a₂ ∨ z = x₁ ∨ z = z₁ ∨ z = z₂ := fun z hz3 ↦ by
      by_cases hzu : z = u
      · exact .inl hzu
      · by_cases hzX : z ∈ X
        · have hm := partX_union_eq G X ▸ hzX; simp only [Finset.mem_union] at hm
          rcases hm with ((hz0 | hz1) | hz2) | hz3'
          · exact .inr (.inr (.inr (.inl (Finset.mem_singleton.mp (hX0_eq ▸ hz0)))))
          · rcases ha_cov z hz1 with hz' | hz'
            · exact .inr (.inl hz')
            · exact .inr (.inr (.inl hz'))
          · exact absurd hz2 (hX2 ▸ Finset.notMem_empty z)
          · exact absurd hz3' hz3
        · have hzY : z ∈ Y := Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ z, Finset.mem_insert.not.mpr (not_or.mpr ⟨hzu, hzX⟩)⟩
          have hYp : Y = {z₁, z₂} := (Finset.eq_of_subset_of_card_le
            (fun y hy ↦ (Finset.mem_insert.mp hy).elim (· ▸ hz₁)
              (fun h ↦ Finset.mem_singleton.mp h ▸ hz₂))
            (by rw [Finset.card_pair hz₁₂, hY_c])).symm
          rw [hYp, Finset.mem_insert, Finset.mem_singleton] at hzY
          exact hzY.elim (fun h ↦ .inr (.inr (.inr (.inr (.inl h)))))
            (fun h ↦ .inr (.inr (.inr (.inr (.inr h)))))
    have hnu1 : ¬ G.Adj u z₁ := fun h ↦ (Finset.mem_sdiff.mp hz₁).2
      (Finset.mem_insert_of_mem ((G.mem_neighborFinset u z₁).mpr h))
    have hnu2 : ¬ G.Adj u z₂ := fun h ↦ (Finset.mem_sdiff.mp hz₂).2
      (Finset.mem_insert_of_mem ((G.mem_neighborFinset u z₂).mpr h))
    have hna1x : ¬ G.Adj a₁ x₁ :=
      degIn_eq_zero_iff.mp (mem_partX0_iff.mp hx₁0).2 a₁ ha₁X ∘ SimpleGraph.adj_symm G
    have hna2x : ¬ G.Adj a₂ x₁ :=
      degIn_eq_zero_iff.mp (mem_partX0_iff.mp hx₁0).2 a₂ ha₂X ∘ SimpleGraph.adj_symm G
    let f6 : Fin 6 → V | 0 => u | 1 => a₁ | 2 => a₂ | 3 => x₁ | 4 => z₁ | 5 => z₂
    exact fin6_kill_not_partX3 hDCC1 hconn hmax hcut hnd hnot3 hcov
      (fun a b ↦ iff_fin6_of_lt G H f6 (iff_of_true hua₁ hH.1) (iff_of_true hua₂ hH.2.1)
        (iff_of_true hux₁ hH.2.2.1) (iff_of_false hnu1 hH.2.2.2.1)
        (iff_of_false hnu2 hH.2.2.2.2.1) (iff_of_true ha₁₂ hH.2.2.2.2.2.1)
        (iff_of_false hna1x hH.2.2.2.2.2.2.1) h14 h15
        (iff_of_false hna2x hH.2.2.2.2.2.2.2) h24 h25 h34 h35 h45 a b)
      hlt_b hlt_c
  have kill_same : ∀ {a₁ a₂ z₁ z₂ : V}, a₁ ∈ partX1 G X → a₂ ∈ partX1 G X → G.Adj a₁ a₂ →
      z₁ ∈ Y → z₂ ∈ Y → z₁ ≠ z₂ → G.Adj a₁ z₁ → ¬ G.Adj a₂ z₁ → G.Adj a₁ z₂ → ¬ G.Adj a₂ z₂ →
      G.Adj x₁ z₁ → G.Adj x₁ z₂ → (∀ z ∈ partX1 G X, z = a₁ ∨ z = a₂) → False := by
    intro a₁ a₂ z₁ z₂ ha₁ ha₂ ha₁₂ hz₁ hz₂ hz₁₂ ha₁z₁ hna₂z₁ ha₁z₂ hna₂z₂ hx₁z₁ hx₁z₂ ha_cov
    have ha₁X := (mem_partX1_iff.mp ha₁).1; have ha₂X := (mem_partX1_iff.mp ha₂).1
    have hua₁ := (G.mem_neighborFinset u a₁).mp ha₁X
    have hua₂ := (G.mem_neighborFinset u a₂).mp ha₂X
    have hux₁ := (G.mem_neighborFinset u x₁).mp hx₁X
    have hnz₁₂ : ¬ G.Adj z₁ z₂ := fun hzz ↦ by
      have hnd : [a₁, z₁, z₂, x₁, u, a₂].Nodup := nodup_six_of
        ⟨⟨ne_of_mem_X_mem_Y ha₁X hz₁, ne_of_mem_X_mem_Y ha₁X hz₂,
          (ne_of_mem_partX0_mem_partX1 hx₁0 ha₁).symm, hua₁.ne.symm, ha₁₂.ne⟩,
         ⟨hz₁₂, (ne_of_mem_X_mem_Y hx₁X hz₁).symm, ne_u_of_mem_Y hz₁,
          (ne_of_mem_X_mem_Y ha₂X hz₁).symm⟩,
         ⟨(ne_of_mem_X_mem_Y hx₁X hz₂).symm, ne_u_of_mem_Y hz₂,
          (ne_of_mem_X_mem_Y ha₂X hz₂).symm⟩,
         ⟨hux₁.ne.symm, ne_of_mem_partX0_mem_partX1 hx₁0 ha₂⟩, hua₂.ne⟩
      exact hDCC1 (hasDCC1_cycle6 hnd ha₁z₁ hzz hx₁z₂.symm hux₁.symm hua₂ ha₁₂.symm
        (ne_u_of_mem_Y hz₂) (.inl rfl) (.inr (.inr rfl)) ha₁z₂ hua₁.symm)
    exact kill_H (H := graphH321) ha₁ ha₂ ha₁₂ hz₁ hz₂ hz₁₂ ha_cov
      (iff_of_true ha₁z₁ (by decide)) (iff_of_true ha₁z₂ (by decide))
      (iff_of_false hna₂z₁ (by decide)) (iff_of_false hna₂z₂ (by decide))
      (iff_of_true hx₁z₁ (by decide)) (iff_of_true hx₁z₂ (by decide))
      (iff_of_false hnz₁₂ (by decide)) (by decide) adjSpectralRadius_graphH321_lt_graphK11
      (fun _ hr ↦ adjSpectralRadius_coalesce_graphH321_lt_graphK11 (connected_windmillGraph _)
        (one_le_degree_windmill_apex hr))
  have kill_diff : ∀ {z₁ z₂ : V}, z₁ ∈ Y → z₂ ∈ Y → z₁ ≠ z₂ → G.Adj v₁ z₁ → ¬ G.Adj v₂ z₁ →
      ¬ G.Adj v₁ z₂ → G.Adj v₂ z₂ → G.Adj x₁ z₁ → G.Adj x₁ z₂ → False := by
    intro z₁ z₂ hz₁ hz₂ hz₁₂ hv₁z₁ hnv₂z₁ hnv₁z₂ hv₂z₂ hx₁z₁ hx₁z₂
    have hX1c : ∀ z ∈ partX1 G X, z = v₁ ∨ z = v₂ := fun z hz ↦ by
      rw [hX1, Finset.mem_insert, Finset.mem_singleton] at hz; exact hz
    by_cases hz₁₂_adj : G.Adj z₁ z₂
    · exact kill_H (H := graphH321B1) hv₁ hv₂ hv₁₂ hz₁ hz₂ hz₁₂ hX1c
        (iff_of_true hv₁z₁ (by decide)) (iff_of_false hnv₁z₂ (by decide))
        (iff_of_false hnv₂z₁ (by decide)) (iff_of_true hv₂z₂ (by decide))
        (iff_of_true hx₁z₁ (by decide)) (iff_of_true hx₁z₂ (by decide))
        (iff_of_true hz₁₂_adj (by decide)) (by decide) adjSpectralRadius_graphH321B1_lt_graphK11
        (fun _ hr ↦ adjSpectralRadius_coalesce_graphH321B1_lt_graphK11 (connected_windmillGraph _)
          (one_le_degree_windmill_apex hr))
    · exact kill_H (H := graphH321B0) hv₁ hv₂ hv₁₂ hz₁ hz₂ hz₁₂ hX1c
        (iff_of_true hv₁z₁ (by decide)) (iff_of_false hnv₁z₂ (by decide))
        (iff_of_false hnv₂z₁ (by decide)) (iff_of_true hv₂z₂ (by decide))
        (iff_of_true hx₁z₁ (by decide)) (iff_of_true hx₁z₂ (by decide))
        (iff_of_false hz₁₂_adj (by decide)) (by decide) adjSpectralRadius_graphH321B0_lt_graphK11
        (fun _ hr ↦ adjSpectralRadius_coalesce_graphH321B0_lt_graphK11 (connected_windmillGraph _)
          (one_le_degree_windmill_apex hr))
  obtain ⟨hor1, hnot1⟩ := hdisj_pair w₁ hw₁Y
  obtain ⟨hor2, hnot2⟩ := hdisj_pair w₂ hw₂Y
  by_cases h11 : G.Adj v₁ w₁ <;> by_cases h12 : G.Adj v₁ w₂
  · exact kill_same hv₁ hv₂ hv₁₂ hw₁Y hw₂Y hw₁₂ h11 (fun h ↦ hnot1 ⟨h11, h⟩)
      h12 (fun h ↦ hnot2 ⟨h12, h⟩) hx₁w₁ hx₁w₂
      fun z hz ↦ by rw [hX1, Finset.mem_insert, Finset.mem_singleton] at hz; exact hz
  · exact kill_diff hw₁Y hw₂Y hw₁₂ h11 (fun h ↦ hnot1 ⟨h11, h⟩) h12
      (hor2.resolve_left h12) hx₁w₁ hx₁w₂
  · exact kill_diff hw₂Y hw₁Y hw₁₂.symm h12 (fun h ↦ hnot2 ⟨h12, h⟩) h11
      (hor1.resolve_left h11) hx₁w₂ hx₁w₁
  · exact kill_same hv₂ hv₁ hv₁₂.symm hw₁Y hw₂Y hw₁₂ (hor1.resolve_left h11) h11
      (hor2.resolve_left h12) h12 hx₁w₁ hx₁w₂
      fun z hz ↦ by rw [hX1, Finset.mem_insert, Finset.mem_singleton] at hz; exact hz.symm

/-- Section 4 Case 3.2.1(B): eliminates the branch where `(partY1 G X Y).Nonempty` and every
adjacent pair in `partX1 G X` has disjoint `Y`-neighborhoods. -/
theorem case321_disjoint_Y {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h5 : 5 ≤ Fintype.card V) (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H → @SimpleGraph.adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ} {u : V}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hx_max : ∀ v, x v ≤ x u) (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    (hX0s : partX0Star G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u)) = ∅)
    (hX0p : (partX0Prime G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u))).Nonempty)
    {w₀ : V} (hw₀ : w₀ ∈ partY1 G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u)))
    (hdisj : ∀ v₁ ∈ partX1 G (G.neighborFinset u), ∀ v₂ ∈ partX1 G (G.neighborFinset u),
      G.Adj v₁ v₂ → Disjoint ((Finset.univ \ insert u (G.neighborFinset u)).filter (G.Adj v₁))
        ((Finset.univ \ insert u (G.neighborFinset u)).filter (G.Adj v₂))) : False := by
  classical
  set X := G.neighborFinset u; set Y := Finset.univ \ insert u X
  have hslack : (partX0Prime G X Y).card + (partX1 G X).card + 2 * (partX2Center G X).card +
      3 * (partY0 G X Y).card + 2 * (partY0Prime G X Y).card + (partY1 G X Y).card +
      (partY2Prime G X Y).card + (partY2 G X Y).card ≤ 5 :=
    part_eq1_slack_of_partX0Prime_nonempty hDCC1 hconn h5 hspec hx_eig (hx_pos u)
      hx_max hcut hX0s hX0p (Or.inr hdisj)
  obtain ⟨_, a₀, ha₀, _⟩ := mem_partY1_iff.mp hw₀
  obtain ⟨b₀, ⟨hb₀X, ha₀b₀⟩, _⟩ := existsUnique_adj_of_mem_partX1 ha₀
  have hb₀1 := (mem_partX1_of_mem_partX1_adj ha₀ hb₀X ha₀b₀).1
  have h2leX1 : 2 ≤ (partX1 G X).card := Finset.one_lt_card.mpr ⟨a₀, ha₀, b₀, hb₀1, ha₀b₀.ne⟩
  have h1leY1 : 1 ≤ (partY1 G X Y).card := Finset.card_pos.mpr ⟨w₀, hw₀⟩
  have h1leX0p : 1 ≤ (partX0Prime G X Y).card := Finset.card_pos.mpr hX0p
  have hX2c_e : partX2Center G X = ∅ := Finset.card_eq_zero.mp (by omega)
  have hX2_e : partX2 G X = ∅ := partX2_eq_empty_of_partX2Center_eq_empty hDCC1 hX2c_e
  have hY0_e : partY0 G X Y = ∅ := Finset.card_eq_zero.mp (by omega)
  have hY0p_e : partY0Prime G X Y = ∅ := Finset.card_eq_zero.mp (by omega)
  have hY2_e : partY2 G X Y = ∅ := (partY2_eq_empty_of_partX2_eq_empty hX2_e).1
  have hY2p_e : partY2Prime G X Y = ∅ := (partY2_eq_empty_of_partX2_eq_empty hX2_e).2
  have hY1_eq_Y : partY1 G X Y = Y := by
    have hU := partY_union_eq G X Y
    rw [hY0_e, hY0p_e, hY2p_e, hY2_e] at hU
    simp only [Finset.empty_union, Finset.union_empty] at hU; exact hU
  have hX1_c : (partX1 G X).card = 2 := by
    obtain ⟨m, hm⟩ := two_dvd_card_partX1 G X; omega
  have hX1_eq : partX1 G X = {a₀, b₀} := (Finset.eq_of_subset_of_card_le
    (fun z hz ↦ (Finset.mem_insert.mp hz).elim (· ▸ ha₀)
      (fun h ↦ Finset.mem_singleton.mp h ▸ hb₀1))
    (by rw [Finset.card_pair ha₀b₀.ne, hX1_c])).symm
  have hX0p_eq : partX0Prime G X Y = partX0 G X := mem_partX0Prime_eq_partX0 hX0s
  rcases eq_or_lt_of_le h1leY1 with hY1_eq1 | hY1_gt1
  · obtain ⟨w, hw_sing⟩ := Finset.card_eq_one.mp hY1_eq1.symm
    have hw1 : w ∈ partY1 G X Y := hw_sing ▸ Finset.mem_singleton_self w
    obtain ⟨hwY, c, hc1, hcw⟩ := mem_partY1_iff.mp hw1
    have hY_sing : Y = {w} := hY1_eq_Y.symm.trans hw_sing
    have hX0p_le2 : (partX0Prime G X Y).card ≤ 2 := by omega
    rw [hX1_eq, Finset.mem_insert, Finset.mem_singleton] at hc1
    rcases hc1 with hc_eq | hc_eq
    · have haw : G.Adj a₀ w := hc_eq ▸ hcw
      have hnb : ¬ G.Adj b₀ w := fun h ↦ Finset.disjoint_left.mp (hdisj a₀ ha₀ b₀ hb₀1 ha₀b₀)
        (Finset.mem_filter.mpr ⟨hwY, haw⟩) (Finset.mem_filter.mpr ⟨hwY, h⟩)
      exact case321_disjoint_y1_eq_one hDCC1 hconn hmax hcut ha₀ hb₀1 ha₀b₀ hwY hnb hX1_eq
        hX2_e hX0p_eq hX0p_le2 hY_sing
    · have hbw : G.Adj b₀ w := hc_eq ▸ hcw
      have hna : ¬ G.Adj a₀ w := fun h ↦ Finset.disjoint_left.mp (hdisj a₀ ha₀ b₀ hb₀1 ha₀b₀)
        (Finset.mem_filter.mpr ⟨hwY, h⟩) (Finset.mem_filter.mpr ⟨hwY, hbw⟩)
      exact case321_disjoint_y1_eq_one hDCC1 hconn hmax hcut hb₀1 ha₀ ha₀b₀.symm hwY hna
        (hX1_eq.trans (Finset.pair_comm a₀ b₀)) hX2_e hX0p_eq hX0p_le2 hY_sing
  · have hX0p_1 : (partX0Prime G X Y).card = 1 := by omega
    have hY1_2 : (partY1 G X Y).card = 2 := by omega
    obtain ⟨x₁, hx₁_sing⟩ := Finset.card_eq_one.mp hX0p_1
    have hY_2 : Y.card = 2 := by rw [← hY1_eq_Y, hY1_2]
    obtain ⟨w₁, w₂, hw₁₂, hY_pair⟩ := Finset.card_eq_two.mp hY_2
    exact case321_disjoint_y1_eq_two h5 hDCC1 hconn hmax hspec hx_pos hx_eig hx_max hcut hX0s
      ha₀ hb₀1 ha₀b₀ hx₁_sing hX1_eq hX2_e hX2c_e hw₁₂ hY_pair (hdisj a₀ ha₀ b₀ hb₀1 ha₀b₀)
      hY1_eq_Y

end Case321DisjointY

end Papers.arxiv_2406_17820

end
