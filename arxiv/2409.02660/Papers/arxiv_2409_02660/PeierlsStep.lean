module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natalia Cardona-Tobón, Anja Sturm, Jan M. Swart, "A min-max random game on a graph that is not a
tree", arXiv:2409.02660v1, https://arxiv.org/abs/2409.02660v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2409_02660.ToomPresence

import Mathlib.Data.Fintype.BigOperators

/-!
# Step Counts and Outcome Cardinality of Toom Cycles (Lemma `L:step`)

Formalizes the step-pair structure, balance equations, and outcome-visit cardinality of Toom cycles
from Section 2.5 of Cardona-Tobón–Sturm–Swart (`arXiv:2409.02660`, `minmax.tex` L1118–1146, L1164,
L1195):

1. **Step counts and general outcome-visit cardinality** (`ToomCycle.stepCount`,
   `ToomCycle.sum_stepCount`, `ToomCycle.card_boundarySet_eq_stepCount_ld_add_one`): on every
   finite acyclic game-graph, a Toom cycle visits `stepCount .ld + 1` distinct boundary outcomes.
2. **Alice-starts step counts (`ltimes`, Lemma `L:step`)** (`toomCycle_ltimes_pair`,
   `toomCycle_ltimes_edge`, `toomCycle_step_counts_ltimes`, `toomCycle_step_counts_gameAb`,
   `toomCycle_step_counts_gameab`): on $G_{2n}(D_1 \ltimes \mathbb{N}^2)$ ($n \ge 1$), every Toom
   cycle decomposes into consecutive pairs `(su, ru)`, `(ld, lu)`, `(rd, sd)`, has equal counts
   $m \ge n$ of all six step types, and visits $m + 1$ distinct outcomes.
3. **Bob-starts step counts (`rtimes`)** (`toomCycle_rtimes_pair`, `toomCycle_rtimes_edge`,
   `toomCycle_step_counts_rtimes`): on $G'_{2n}(D_1 \rtimes \mathbb{N}^2)$ ($n \ge 1$), every Toom
   cycle decomposes into consecutive pairs `(ru, su)`, `(lu, su)`, `(sd, rd/ld)`, has $m \ge n$
   steps of each of `ru`, `rd`, `lu`, `ld`, $2m$ steps of each of `su`, `sd`, and visits $m + 1$
   distinct outcomes.

## Main declarations

- `Papers.arxiv_2409_02660.ToomCycle.stepCount`,
  `Papers.arxiv_2409_02660.ToomCycle.sum_stepCount`,
  `Papers.arxiv_2409_02660.ToomCycle.card_boundarySet_eq_stepCount_ld_add_one`
- `Papers.arxiv_2409_02660.toomCycle_step_counts_ltimes`,
  `Papers.arxiv_2409_02660.toomCycle_step_counts_gameAb`,
  `Papers.arxiv_2409_02660.toomCycle_step_counts_gameab` (Lemma `L:step`)
- `Papers.arxiv_2409_02660.toomCycle_step_counts_rtimes`

## Source correspondence

- `minmax.tex` §2.5 (`\label{L:step}`, `\eqref{steppair}`,
  `\eqref{paireq}`, `\eqref{updo}`, `\eqref{lr}`, L1118–1146, L1164, L1195).

## Formalization Notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2409_02660

/-! ### Step Counts, Edge Inversion, and Boundary-Visit Cardinality -/

section StepCounts

namespace ToomCycle

/-- Number of edges of step type `s` along a Toom cycle `ψ` (`minmax.tex` L1129). -/
def stepCount {V : Type*} (G : GameGraph V) (bobCoord : V → ℕ × ℕ)
    (ψ : ToomCycle G bobCoord) (s : ToomStep) : ℕ :=
  ((Finset.range ψ.length).filter (fun k ↦ walkStep G bobCoord ψ.vertices k = s)).card

lemma stepCount_def {V : Type*} (G : GameGraph V) (bobCoord : V → ℕ × ℕ)
    (ψ : ToomCycle G bobCoord) (s : ToomStep) :
    ψ.stepCount G bobCoord s =
      ((Finset.range ψ.length).filter (fun k ↦ walkStep G bobCoord ψ.vertices k = s)).card := by
  rfl

/-- The six step counts partition the total walk length `ψ.length`. -/
lemma sum_stepCount {V : Type*} (G : GameGraph V) (bobCoord : V → ℕ × ℕ)
    (ψ : ToomCycle G bobCoord) :
    ∑ s : ToomStep, ψ.stepCount G bobCoord s = ψ.length := by
  simp only [stepCount_def]
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun k ↦ walkStep G bobCoord ψ.vertices k)
    (s := Finset.range ψ.length) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  simpa using h.symm

end ToomCycle

private lemma univ_toomStep_sum {M : Type*} [AddCommMonoid M] (f : ToomStep → M) :
    ∑ s : ToomStep, f s = f .su + f .sd + f .ru + f .rd + f .lu + f .ld := by
  have hUniv : (Finset.univ : Finset ToomStep) = {.su, .sd, .ru, .rd, .lu, .ld} := by
    ext s; cases s <;> simp
  rw [hUniv]
  simp [add_assoc]

/-- Expansion of `ToomCycle.sum_stepCount` into the six explicit `ToomStep` constructors. -/
lemma ToomCycle.sum_stepCount_explicit {V : Type*} (G : GameGraph V) (bc : V → ℕ × ℕ)
    (ψ : ToomCycle G bc) :
    ψ.stepCount G bc .su + ψ.stepCount G bc .sd + ψ.stepCount G bc .ru +
      ψ.stepCount G bc .rd + ψ.stepCount G bc .lu + ψ.stepCount G bc .ld = ψ.length := by
  rw [← univ_toomStep_sum, ψ.sum_stepCount G bc]

private lemma sum_walkStep_weight {V : Type*} (G : GameGraph V) (bc : V → ℕ × ℕ)
    (ψ : ToomCycle G bc) (w : ToomStep → ℤ) :
    ∑ k ∈ Finset.range ψ.length, w (walkStep G bc ψ.vertices k) =
      ∑ s : ToomStep, (ψ.stepCount G bc s : ℤ) * w s := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun k ↦ walkStep G bc ψ.vertices k)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hConst : ∑ k ∈ (Finset.range ψ.length).filter (fun k ↦ walkStep G bc ψ.vertices k = s),
      w (walkStep G bc ψ.vertices k) =
      ∑ _k ∈ (Finset.range ψ.length).filter (fun k ↦ walkStep G bc ψ.vertices k = s), w s :=
    Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
  rw [hConst, Finset.sum_const, nsmul_eq_mul, ← ToomCycle.stepCount_def]

private lemma toomStepOfEdge_walkStep_eq {V : Type*} {G : GameGraph V} {bc : V → ℕ × ℕ}
    {ψ : List V} (hψ : IsWeakToomCycle G bc ψ) {k : ℕ} (hk : k + 1 < ψ.length) :
    toomStepOfEdge G bc ψ[k] ψ[k + 1] = some (walkStep G bc ψ k) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hψ.step_valid k hk)
  rw [walkStep_eq_of_toomStepOfEdge G bc hk hs, hs]

private def edgeStepSpec {V : Type*} (G : GameGraph V) (bc : V → ℕ × ℕ) (u v : V) :
    ToomStep → Prop
  | .su => G.graph.Adj u v ∧ G.turn u = .alice
  | .ru => G.graph.Adj u v ∧ G.turn u = .bob ∧ bc v = gridStep (bc u) 0
  | .lu => G.graph.Adj u v ∧ G.turn u = .bob ∧ bc v ≠ gridStep (bc u) 0
  | .sd => G.graph.Adj v u ∧ G.turn v = .alice
  | .ld => G.graph.Adj v u ∧ G.turn v = .bob ∧ bc u = gridStep (bc v) 0
  | .rd => G.graph.Adj v u ∧ G.turn v = .bob ∧ bc u ≠ gridStep (bc v) 0

private lemma toomStepOfEdge_cases {V : Type*} {G : GameGraph V} [IsGameGraph G]
    {bc : V → ℕ × ℕ} {u v : V} {s : ToomStep}
    (hs : toomStepOfEdge G bc u v = some s) :
    edgeStepSpec G bc u v s := by
  cases hUp : s.isUp
  · have hDown : s.isDown = true := (ToomStep.not_isUp_iff_isDown s).mp hUp
    have hadj : G.graph.Adj v u := ((isUp_iff_adj_of_toomStepOfEdge hs).2.mp hDown).2
    by_cases ht : G.turn v = .alice
    · have hEq := hs.symm.trans (toomStepOfEdge_of_rev_alice hadj ht)
      injection hEq with hEq'; subst hEq'; exact ⟨hadj, ht⟩
    · have htb : G.turn v = .bob := by cases h : G.turn v <;> simp_all
      by_cases hb : bc u = gridStep (bc v) 0
      · have hEq := hs.symm.trans (toomStepOfEdge_of_rev_bob_zero hadj htb hb)
        injection hEq with hEq'; subst hEq'; exact ⟨hadj, htb, hb⟩
      · have hEq := hs.symm.trans (toomStepOfEdge_of_rev_bob_one hadj htb hb)
        injection hEq with hEq'; subst hEq'; exact ⟨hadj, htb, hb⟩
  · have hadj : G.graph.Adj u v := (isUp_iff_adj_of_toomStepOfEdge hs).1.mp hUp
    by_cases ht : G.turn u = .alice
    · have hEq := hs.symm.trans (toomStepOfEdge_of_adj_alice hadj ht)
      injection hEq with hEq'; subst hEq'; exact ⟨hadj, ht⟩
    · have htb : G.turn u = .bob := by cases h : G.turn u <;> simp_all
      by_cases hb : bc v = gridStep (bc u) 0
      · have hEq := hs.symm.trans (toomStepOfEdge_of_adj_bob_zero hadj htb hb)
        injection hEq with hEq'; subst hEq'; exact ⟨hadj, htb, hb⟩
      · have hEq := hs.symm.trans (toomStepOfEdge_of_adj_bob_one hadj htb hb)
        injection hEq with hEq'; subst hEq'; exact ⟨hadj, htb, hb⟩

/-- On every finite acyclic game-graph, a Toom cycle visits `stepCount .ld + 1` distinct boundary
outcomes (`minmax.tex` L1145). -/
theorem ToomCycle.card_boundarySet_eq_stepCount_ld_add_one {V : Type*} (G : GameGraph V)
    [IsGameGraph G] (bc : V → ℕ × ℕ) (ψ : ToomCycle G bc) :
    (ψ.boundarySet G bc).card = ψ.stepCount G bc .ld + 1 := by
  have hLen := ψ.isToomCycle.len_ge
  have hL : ψ.length = ψ.vertices.length - 1 := ψ.length_def
  have hl2 : 2 ≤ ψ.length := by omega
  let u : ℕ → Bool := fun k ↦ (walkStep G bc ψ.vertices k).isUp
  let peaks := (Finset.Ioo 0 ψ.length).filter fun k ↦ u (k - 1) = true ∧ u k = false
  let valleys := (Finset.Ioo 0 ψ.length).filter fun k ↦ u (k - 1) = false ∧ u k = true
  have hNoneIff : ∀ k ∈ Finset.Ioo 0 ψ.length,
      visitKindAt G bc ψ.vertices k = none ↔ u (k - 1) = true ∧ u k = false := by
    intro k hk
    have hk0 : 0 < k := (Finset.mem_Ioo.mp hk).1
    have hkLt : k + 1 < ψ.vertices.length := by have := (Finset.mem_Ioo.mp hk).2; omega
    rw [visitKindAt_interior_eq_none_iff G bc hk0 hkLt, ToomStep.isDown_eq_not_isUp]
    dsimp only [u]
    cases (walkStep G bc ψ.vertices k).isUp <;> simp
  have hBndCard : (ψ.boundarySet G bc).card = peaks.card := by
    symm
    refine Finset.card_bij
      (fun k hk ↦ ⟨ψ.vertices[k]'(by have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hk).1).2
                                     omega), ?_⟩)
      (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ hEq ↦ ?_) (fun v hv ↦ ?_)
    · have hkIoo := (Finset.mem_filter.mp hk).1
      have hNone := (hNoneIff k hkIoo).mpr (Finset.mem_filter.mp hk).2
      exact ((ψ.isToomCycle.visitKindAt_eq_none_iff_mem_boundary
        (by have := (Finset.mem_Ioo.mp hkIoo).2; omega)).mp hNone).2.2
    · obtain ⟨hkIoo, _⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk0, hkLt⟩ := Finset.mem_Ioo.mp hkIoo
      exact (ToomCycle.mem_boundarySet_iff G bc ψ).mpr ⟨k, by omega, hk0, by omega, rfl⟩
    · obtain ⟨hk1, hp1⟩ := Finset.mem_filter.mp hk₁
      obtain ⟨hk2, hp2⟩ := Finset.mem_filter.mp hk₂
      obtain ⟨hk10, hk1Lt⟩ := Finset.mem_Ioo.mp hk1
      obtain ⟨hk20, hk2Lt⟩ := Finset.mem_Ioo.mp hk2
      exact ψ.isToomCycle.peak_inj hk10 (by omega) hk20 (by omega)
        ((hNoneIff k₁ hk1).mpr hp1) ((hNoneIff k₂ hk2).mpr hp2) (congrArg Subtype.val hEq)
    · obtain ⟨k, hkV, hk0, hkLast, hkEq⟩ := (ToomCycle.mem_boundarySet_iff G bc ψ).mp hv
      have hkIoo : k ∈ Finset.Ioo 0 ψ.length := Finset.mem_Ioo.mpr ⟨hk0, by omega⟩
      have hNone : visitKindAt G bc ψ.vertices k = none :=
        (ψ.isToomCycle.visitKindAt_eq_none_iff_mem_boundary hkV).mpr
          ⟨hk0, hkLast, hkEq ▸ v.2⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨hkIoo, (hNoneIff k hkIoo).mp hNone⟩, Subtype.ext hkEq⟩
  have hu0 : u 0 = true := by
    rcases ψ.isToomCycle.first_step with h | h <;> simp [u, h]
  have huLast : u (ψ.length - 1) = false := by
    have hIdx : ψ.vertices.length - 2 = ψ.length - 1 := by omega
    rcases ψ.isToomCycle.last_step with h | h <;> rw [hIdx] at h <;> simp [u, h]
  let ind : Bool → ℤ := fun b ↦ if b then 1 else 0
  have hTel : ∑ i ∈ Finset.range (ψ.length - 1), (ind (u (i + 1)) - ind (u i)) = -1 := by
    rw [Finset.sum_range_sub (fun i ↦ ind (u i)) (ψ.length - 1)]
    simp [ind, hu0, huLast]
  have hDiffEq : ∑ i ∈ Finset.range (ψ.length - 1), (ind (u (i + 1)) - ind (u i)) =
      (valleys.card : ℤ) - (peaks.card : ℤ) := by
    have hInj : Function.Injective (fun i : ℕ ↦ i + 1) := fun a b h ↦ Nat.succ.inj h
    have hMap : Finset.Ioo 0 ψ.length =
        (Finset.range (ψ.length - 1)).map ⟨(· + 1), hInj⟩ := by
      ext k
      simp only [Finset.mem_Ioo, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, by omega, by omega⟩,
        by rintro ⟨i, hi, rfl⟩; omega⟩
    have h1 : (valleys.card : ℤ) =
        ∑ i ∈ Finset.range (ψ.length - 1), if u i = false ∧ u (i + 1) = true then 1 else 0 := by
      simp only [valleys, hMap, Finset.filter_map, Function.comp_def,
        Function.Embedding.coeFn_mk, Nat.add_sub_cancel, Finset.card_map, Finset.card_filter]
      push_cast; rfl
    have h2 : (peaks.card : ℤ) =
        ∑ i ∈ Finset.range (ψ.length - 1), if u i = true ∧ u (i + 1) = false then 1 else 0 := by
      simp only [peaks, hMap, Finset.filter_map, Function.comp_def,
        Function.Embedding.coeFn_mk, Nat.add_sub_cancel, Finset.card_map, Finset.card_filter]
      push_cast; rfl
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases u i <;> cases u (i + 1) <;> simp [ind]
  have hPeakValley : peaks.card = valleys.card + 1 := by omega
  have hValleysLd : valleys.card = ψ.stepCount G bc .ld := by
    rw [ToomCycle.stepCount_def]
    refine Finset.card_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ hEq ↦ ?_) (fun i hi ↦ ?_)
    · obtain ⟨hkIoo, hkF, hkT⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk0, hkLt⟩ := Finset.mem_Ioo.mp hkIoo
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      have hNotNone : visitKindAt G bc ψ.vertices k ≠ none := fun hN ↦ by
        have := (hNoneIff k hkIoo).mp hN; simp [hkF] at this
      have hNotB : ψ.vertices[k]'(by omega) ∉ G.boundary := fun hB ↦
        hNotNone ((ψ.isToomCycle.visitKindAt_eq_none_iff_mem_boundary (by omega)).mpr
          ⟨hk0, by omega, hB⟩)
      have hInt : ψ.vertices[k]'(by omega) ∈ G.interior :=
        (G.not_mem_boundary_iff_mem_interior).mp hNotB
      have hRule := (ψ.isToomCycle.rules k hk0 (by omega)).1 hInt
      rw [ToomStep.ruleInterior_eq_true_iff] at hRule
      rcases hRule with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · simp [u, h1] at hkF
      · simp [u, h1] at hkF
      · simp [u, h1] at hkF
      · simp [u, h2] at hkT
      · simp [u, h2] at hkT
      · simp [u, h2] at hkT
      · exact h1
    · have hk1 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hk₁).1).1
      have hk2 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hk₂).1).1
      omega
    · obtain ⟨hiR, hiLd⟩ := Finset.mem_filter.mp hi
      have hiLt : i < ψ.length := Finset.mem_range.mp hiR
      have hiNeLast : i ≠ ψ.length - 1 := fun hEq ↦ by
        have hIdx : ψ.vertices.length - 2 = i := by omega
        rcases ψ.isToomCycle.last_step with h | h <;> rw [hIdx, hiLd] at h <;> cases h
      have hkIoo : i + 1 ∈ Finset.Ioo 0 ψ.length := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
      have hNotNone : visitKindAt G bc ψ.vertices (i + 1) ≠ none := fun hN ↦ by
        have hUp := ((hNoneIff (i + 1) hkIoo).mp hN).1
        simp [u, hiLd] at hUp
      have hNotB : ψ.vertices[i + 1]'(by omega) ∉ G.boundary := fun hB ↦
        hNotNone ((ψ.isToomCycle.visitKindAt_eq_none_iff_mem_boundary (by omega)).mpr
          ⟨by omega, by omega, hB⟩)
      have hInt : ψ.vertices[i + 1]'(by omega) ∈ G.interior :=
        (G.not_mem_boundary_iff_mem_interior).mp hNotB
      have hRule := (ψ.isToomCycle.rules (i + 1) (by omega) (by omega)).1 hInt
      rw [Nat.add_sub_cancel, hiLd, ToomStep.ruleInterior_eq_true_iff] at hRule
      have hNextLu : walkStep G bc ψ.vertices (i + 1) = .lu := by
        rcases hRule with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;>
          first | cases h | exact h
      exact ⟨i + 1, Finset.mem_filter.mpr ⟨hkIoo, by simp [u, hiLd], by simp [u, hNextLu]⟩,
        Nat.add_sub_cancel i 1⟩
  omega

end StepCounts

/-! ### Lemma `L:step` (`ltimes`) and Bob-Starts Step Counts (`rtimes`) -/

section SemidirectStepCounts

private lemma gridGraph_adj_ne_zero_eq_one {p q : ℕ × ℕ}
    (hadj : gridGraph.graph.Adj p q) (hne : q ≠ gridStep p 0) :
    q = gridStep p 1 := by
  obtain ⟨c, rfl⟩ := gridGraph_adj_iff_exists_gridStep.mp hadj
  fin_cases c
  · exact absurd rfl hne
  · rfl

private def ltimesEdgeSpec {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁] {m : ℕ}
    (u v : (D₁.ltimes gridGraph).LeDepth m) : ToomStep → Prop
  | .su => (D₁.ltimes gridGraph).depth u.1 % 2 = 0 ∧ D₁.graph.Adj u.1.1.1 v.1.1.1 ∧
      v.1.1.2 = u.1.1.2
  | .sd => (D₁.ltimes gridGraph).depth v.1 % 2 = 0 ∧ D₁.graph.Adj v.1.1.1 u.1.1.1 ∧
      v.1.1.2 = u.1.1.2
  | .ru => (D₁.ltimes gridGraph).depth u.1 % 2 = 1 ∧ v.1.1.1 = u.1.1.1 ∧
      v.1.1.2 = gridStep u.1.1.2 0
  | .lu => (D₁.ltimes gridGraph).depth u.1 % 2 = 1 ∧ v.1.1.1 = u.1.1.1 ∧
      v.1.1.2 = gridStep u.1.1.2 1
  | .ld => (D₁.ltimes gridGraph).depth v.1 % 2 = 1 ∧ v.1.1.1 = u.1.1.1 ∧
      u.1.1.2 = gridStep v.1.1.2 0
  | .rd => (D₁.ltimes gridGraph).depth v.1 % 2 = 1 ∧ v.1.1.1 = u.1.1.1 ∧
      u.1.1.2 = gridStep v.1.1.2 1

private lemma ltimes_edge_props {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁]
    {m : ℕ} {u v : (D₁.ltimes gridGraph).LeDepth m} {s : ToomStep}
    (hs : toomStepOfEdge ((D₁.ltimes gridGraph).truncateGraph m) (bobCoordLtimes D₁ m) u v =
      some s) :
    (((D₁.ltimes gridGraph).depth v.1 : ℤ) - ((D₁.ltimes gridGraph).depth u.1 : ℤ) =
      s.depthDelta) ∧ ltimesEdgeSpec D₁ u v s := by
  have hStep := toomStepOfEdge_cases hs
  cases s
  · obtain ⟨hadj, ht⟩ := hStep
    have hd := (DecisionGraph.instIsDecisionGraphLtimes D₁ gridGraph).depth_adj hadj
    rw [DecisionGraph.truncateGraph_turn] at ht
    have hPar : (D₁.ltimes gridGraph).depth u.1 % 2 = 0 := by split_ifs at ht with h; exact h
    rcases (DecisionGraph.ltimes_adj D₁ gridGraph u.1 v.1).mp hadj with
      ⟨_, ha, hb⟩ | ⟨hS, _, _⟩
    · exact ⟨by rw [hd, ToomStep.depthDelta_su]; push_cast; ring, hPar, ha, hb.symm⟩
    · exfalso; rw [DecisionGraph.ltimes_depth] at hPar; omega
  · obtain ⟨hadj, ht⟩ := hStep
    have hd := (DecisionGraph.instIsDecisionGraphLtimes D₁ gridGraph).depth_adj hadj
    rw [DecisionGraph.truncateGraph_turn] at ht
    have hPar : (D₁.ltimes gridGraph).depth v.1 % 2 = 0 := by split_ifs at ht with h; exact h
    rcases (DecisionGraph.ltimes_adj D₁ gridGraph v.1 u.1).mp hadj with
      ⟨_, ha, hb⟩ | ⟨hS, _, _⟩
    · exact ⟨by rw [hd, ToomStep.depthDelta_sd]; push_cast; ring, hPar, ha, hb⟩
    · exfalso; rw [DecisionGraph.ltimes_depth] at hPar; omega
  · obtain ⟨hadj, ht, hb0⟩ := hStep
    have hd := (DecisionGraph.instIsDecisionGraphLtimes D₁ gridGraph).depth_adj hadj
    rw [DecisionGraph.truncateGraph_turn] at ht
    have hPar : (D₁.ltimes gridGraph).depth u.1 % 2 = 1 := by split_ifs at ht with h; omega
    rcases (DecisionGraph.ltimes_adj D₁ gridGraph u.1 v.1).mp hadj with
      ⟨hE, _, _⟩ | ⟨_, ha, _⟩
    · exfalso; rw [DecisionGraph.ltimes_depth] at hPar; omega
    · exact ⟨by rw [hd, ToomStep.depthDelta_ru]; push_cast; ring, hPar, ha.symm, hb0⟩
  · obtain ⟨hadj, ht, hb1⟩ := hStep
    have hd := (DecisionGraph.instIsDecisionGraphLtimes D₁ gridGraph).depth_adj hadj
    rw [DecisionGraph.truncateGraph_turn] at ht
    have hPar : (D₁.ltimes gridGraph).depth v.1 % 2 = 1 := by split_ifs at ht with h; omega
    rcases (DecisionGraph.ltimes_adj D₁ gridGraph v.1 u.1).mp hadj with
      ⟨hE, _, _⟩ | ⟨_, ha, hbg⟩
    · exfalso; rw [DecisionGraph.ltimes_depth] at hPar; omega
    · exact ⟨by rw [hd, ToomStep.depthDelta_rd]; push_cast; ring, hPar, ha,
        gridGraph_adj_ne_zero_eq_one hbg hb1⟩
  · obtain ⟨hadj, ht, hb1⟩ := hStep
    have hd := (DecisionGraph.instIsDecisionGraphLtimes D₁ gridGraph).depth_adj hadj
    rw [DecisionGraph.truncateGraph_turn] at ht
    have hPar : (D₁.ltimes gridGraph).depth u.1 % 2 = 1 := by split_ifs at ht with h; omega
    rcases (DecisionGraph.ltimes_adj D₁ gridGraph u.1 v.1).mp hadj with
      ⟨hE, _, _⟩ | ⟨_, ha, hbg⟩
    · exfalso; rw [DecisionGraph.ltimes_depth] at hPar; omega
    · exact ⟨by rw [hd, ToomStep.depthDelta_lu]; push_cast; ring, hPar, ha.symm,
        gridGraph_adj_ne_zero_eq_one hbg hb1⟩
  · obtain ⟨hadj, ht, hb0⟩ := hStep
    have hd := (DecisionGraph.instIsDecisionGraphLtimes D₁ gridGraph).depth_adj hadj
    rw [DecisionGraph.truncateGraph_turn] at ht
    have hPar : (D₁.ltimes gridGraph).depth v.1 % 2 = 1 := by split_ifs at ht with h; omega
    rcases (DecisionGraph.ltimes_adj D₁ gridGraph v.1 u.1).mp hadj with
      ⟨hE, _, _⟩ | ⟨_, ha, _⟩
    · exfalso; rw [DecisionGraph.ltimes_depth] at hPar; omega
    · exact ⟨by rw [hd, ToomStep.depthDelta_ld]; push_cast; ring, hPar, ha, hb0⟩

private def rtimesEdgeSpec {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁] {m : ℕ}
    (u v : (D₁.rtimes gridGraph).LeDepth m) : ToomStep → Prop
  | .su => (D₁.rtimes gridGraph).depth u.1 % 2 = 1 ∧ D₁.graph.Adj u.1.1.1 v.1.1.1 ∧
      v.1.1.2 = u.1.1.2
  | .sd => (D₁.rtimes gridGraph).depth v.1 % 2 = 1 ∧ D₁.graph.Adj v.1.1.1 u.1.1.1 ∧
      v.1.1.2 = u.1.1.2
  | .ru => (D₁.rtimes gridGraph).depth u.1 % 2 = 0 ∧ v.1.1.1 = u.1.1.1 ∧
      v.1.1.2 = gridStep u.1.1.2 0
  | .lu => (D₁.rtimes gridGraph).depth u.1 % 2 = 0 ∧ v.1.1.1 = u.1.1.1 ∧
      v.1.1.2 = gridStep u.1.1.2 1
  | .ld => (D₁.rtimes gridGraph).depth v.1 % 2 = 0 ∧ v.1.1.1 = u.1.1.1 ∧
      u.1.1.2 = gridStep v.1.1.2 0
  | .rd => (D₁.rtimes gridGraph).depth v.1 % 2 = 0 ∧ v.1.1.1 = u.1.1.1 ∧
      u.1.1.2 = gridStep v.1.1.2 1

private lemma rtimes_edge_props {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁]
    {m : ℕ} {u v : (D₁.rtimes gridGraph).LeDepth m} {s : ToomStep}
    (hs : toomStepOfEdge ((D₁.rtimes gridGraph).truncateGraph' m) (bobCoordRtimes D₁ m) u v =
      some s) :
    (((D₁.rtimes gridGraph).depth v.1 : ℤ) - ((D₁.rtimes gridGraph).depth u.1 : ℤ) =
      s.depthDelta) ∧ rtimesEdgeSpec D₁ u v s := by
  have hStep := toomStepOfEdge_cases hs
  cases s
  · obtain ⟨hadj, ht⟩ := hStep
    have hd := (DecisionGraph.instIsDecisionGraphRtimes D₁ gridGraph).depth_adj hadj
    rw [DecisionGraph.truncateGraph'_turn] at ht
    have hPar : (D₁.rtimes gridGraph).depth u.1 % 2 = 1 := by split_ifs at ht with h; omega
    rcases (DecisionGraph.rtimes_adj D₁ gridGraph u.1 v.1).mp hadj with
      ⟨hE, _, _⟩ | ⟨_, ha, hb⟩
    · exfalso; rw [DecisionGraph.rtimes_depth] at hPar; omega
    · exact ⟨by rw [hd, ToomStep.depthDelta_su]; push_cast; ring, hPar, ha, hb.symm⟩
  · obtain ⟨hadj, ht⟩ := hStep
    have hd := (DecisionGraph.instIsDecisionGraphRtimes D₁ gridGraph).depth_adj hadj
    rw [DecisionGraph.truncateGraph'_turn] at ht
    have hPar : (D₁.rtimes gridGraph).depth v.1 % 2 = 1 := by split_ifs at ht with h; omega
    rcases (DecisionGraph.rtimes_adj D₁ gridGraph v.1 u.1).mp hadj with
      ⟨hE, _, _⟩ | ⟨_, ha, hb⟩
    · exfalso; rw [DecisionGraph.rtimes_depth] at hPar; omega
    · exact ⟨by rw [hd, ToomStep.depthDelta_sd]; push_cast; ring, hPar, ha, hb⟩
  · obtain ⟨hadj, ht, hb0⟩ := hStep
    have hd := (DecisionGraph.instIsDecisionGraphRtimes D₁ gridGraph).depth_adj hadj
    rw [DecisionGraph.truncateGraph'_turn] at ht
    have hPar : (D₁.rtimes gridGraph).depth u.1 % 2 = 0 := by split_ifs at ht with h; exact h
    rcases (DecisionGraph.rtimes_adj D₁ gridGraph u.1 v.1).mp hadj with
      ⟨_, ha, _⟩ | ⟨hS, _, _⟩
    · exact ⟨by rw [hd, ToomStep.depthDelta_ru]; push_cast; ring, hPar, ha.symm, hb0⟩
    · exfalso; rw [DecisionGraph.rtimes_depth] at hPar; omega
  · obtain ⟨hadj, ht, hb1⟩ := hStep
    have hd := (DecisionGraph.instIsDecisionGraphRtimes D₁ gridGraph).depth_adj hadj
    rw [DecisionGraph.truncateGraph'_turn] at ht
    have hPar : (D₁.rtimes gridGraph).depth v.1 % 2 = 0 := by split_ifs at ht with h; exact h
    rcases (DecisionGraph.rtimes_adj D₁ gridGraph v.1 u.1).mp hadj with
      ⟨_, ha, hbg⟩ | ⟨hS, _, _⟩
    · exact ⟨by rw [hd, ToomStep.depthDelta_rd]; push_cast; ring, hPar, ha,
        gridGraph_adj_ne_zero_eq_one hbg hb1⟩
    · exfalso; rw [DecisionGraph.rtimes_depth] at hPar; omega
  · obtain ⟨hadj, ht, hb1⟩ := hStep
    have hd := (DecisionGraph.instIsDecisionGraphRtimes D₁ gridGraph).depth_adj hadj
    rw [DecisionGraph.truncateGraph'_turn] at ht
    have hPar : (D₁.rtimes gridGraph).depth u.1 % 2 = 0 := by split_ifs at ht with h; exact h
    rcases (DecisionGraph.rtimes_adj D₁ gridGraph u.1 v.1).mp hadj with
      ⟨_, ha, hbg⟩ | ⟨hS, _, _⟩
    · exact ⟨by rw [hd, ToomStep.depthDelta_lu]; push_cast; ring, hPar, ha.symm,
        gridGraph_adj_ne_zero_eq_one hbg hb1⟩
    · exfalso; rw [DecisionGraph.rtimes_depth] at hPar; omega
  · obtain ⟨hadj, ht, hb0⟩ := hStep
    have hd := (DecisionGraph.instIsDecisionGraphRtimes D₁ gridGraph).depth_adj hadj
    rw [DecisionGraph.truncateGraph'_turn] at ht
    have hPar : (D₁.rtimes gridGraph).depth v.1 % 2 = 0 := by split_ifs at ht with h; exact h
    rcases (DecisionGraph.rtimes_adj D₁ gridGraph v.1 u.1).mp hadj with
      ⟨_, ha, _⟩ | ⟨hS, _, _⟩
    · exact ⟨by rw [hd, ToomStep.depthDelta_ld]; push_cast; ring, hPar, ha, hb0⟩
    · exfalso; rw [DecisionGraph.rtimes_depth] at hPar; omega

/-- Coordinate action of each oriented step along a Toom cycle in $G_m(D_1 \ltimes \mathbb{N}^2)$.
-/
lemma toomCycle_ltimes_edge {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁]
    {m : ℕ} (ψ : ToomCycle ((D₁.ltimes gridGraph).truncateGraph m) (bobCoordLtimes D₁ m))
    {k : ℕ} (hk : k + 1 < ψ.vertices.length) :
    let u := ψ.vertices[k]
    let v := ψ.vertices[k + 1]
    let s := walkStep ((D₁.ltimes gridGraph).truncateGraph m) (bobCoordLtimes D₁ m) ψ.vertices k
    (s = .su → D₁.graph.Adj u.1.1.1 v.1.1.1 ∧ v.1.1.2 = u.1.1.2) ∧
    (s = .sd → D₁.graph.Adj v.1.1.1 u.1.1.1 ∧ v.1.1.2 = u.1.1.2) ∧
    (s = .ru → v.1.1.1 = u.1.1.1 ∧ v.1.1.2 = gridStep u.1.1.2 0) ∧
    (s = .lu → v.1.1.1 = u.1.1.1 ∧ v.1.1.2 = gridStep u.1.1.2 1) ∧
    (s = .ld → v.1.1.1 = u.1.1.1 ∧ u.1.1.2 = gridStep v.1.1.2 0) ∧
    (s = .rd → v.1.1.1 = u.1.1.1 ∧ u.1.1.2 = gridStep v.1.1.2 1) := by
  have hp := (ltimes_edge_props D₁ (toomStepOfEdge_walkStep_eq ψ.isToomCycle.toIsWeakToomCycle
    hk)).2
  dsimp only
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    (rw [h] at hp; exact hp.2)

/-- Coordinate action of each oriented step along a Toom cycle in
$G'_m(D_1 \rtimes \mathbb{N}^2)$. -/
lemma toomCycle_rtimes_edge {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁]
    {m : ℕ} (ψ : ToomCycle ((D₁.rtimes gridGraph).truncateGraph' m) (bobCoordRtimes D₁ m))
    {k : ℕ} (hk : k + 1 < ψ.vertices.length) :
    let u := ψ.vertices[k]
    let v := ψ.vertices[k + 1]
    let s := walkStep ((D₁.rtimes gridGraph).truncateGraph' m) (bobCoordRtimes D₁ m) ψ.vertices k
    (s = .su → D₁.graph.Adj u.1.1.1 v.1.1.1 ∧ v.1.1.2 = u.1.1.2) ∧
    (s = .sd → D₁.graph.Adj v.1.1.1 u.1.1.1 ∧ v.1.1.2 = u.1.1.2) ∧
    (s = .ru → v.1.1.1 = u.1.1.1 ∧ v.1.1.2 = gridStep u.1.1.2 0) ∧
    (s = .lu → v.1.1.1 = u.1.1.1 ∧ v.1.1.2 = gridStep u.1.1.2 1) ∧
    (s = .ld → v.1.1.1 = u.1.1.1 ∧ u.1.1.2 = gridStep v.1.1.2 0) ∧
    (s = .rd → v.1.1.1 = u.1.1.1 ∧ u.1.1.2 = gridStep v.1.1.2 1) := by
  have hp := (rtimes_edge_props D₁ (toomStepOfEdge_walkStep_eq ψ.isToomCycle.toIsWeakToomCycle
    hk)).2
  dsimp only
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    (rw [h] at hp; exact hp.2)

private lemma walk_depth_parity_and_even_len {V : Type*} {G : GameGraph V} {bc : V → ℕ × ℕ}
    (ψ : ToomCycle G bc) (depth : V → ℕ)
    (hRoot : depth G.root = 0)
    (hStep : ∀ k (hk : k + 1 < ψ.vertices.length),
      (depth ψ.vertices[k + 1] : ℤ) - (depth ψ.vertices[k] : ℤ) =
        (walkStep G bc ψ.vertices k).depthDelta) :
    (∀ k (hk : k < ψ.vertices.length), depth ψ.vertices[k] % 2 = k % 2) ∧
      ψ.length % 2 = 0 ∧
      ψ.stepCount G bc .su + ψ.stepCount G bc .lu + ψ.stepCount G bc .ru =
        ψ.stepCount G bc .sd + ψ.stepCount G bc .ld + ψ.stepCount G bc .rd := by
  have hLen := ψ.isToomCycle.len_ge
  have hL := ψ.length_def
  have hPar : ∀ k (hk : k < ψ.vertices.length), depth ψ.vertices[k] % 2 = k % 2 := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [ψ.isToomCycle.head_eq hk, hRoot]
    | succ i ih =>
      intro hk
      have hi := ih (Nat.lt_of_succ_lt hk)
      have hd := hStep i hk
      cases hws : walkStep G bc ψ.vertices i <;> rw [hws] at hd <;>
        simp only [ToomStep.depthDelta_su, ToomStep.depthDelta_sd, ToomStep.depthDelta_ru,
          ToomStep.depthDelta_rd, ToomStep.depthDelta_lu, ToomStep.depthDelta_ld] at hd <;> omega
  have hLastIdx : ψ.length < ψ.vertices.length := by omega
  have hEven : ψ.length % 2 = 0 := by
    have hp := hPar ψ.length hLastIdx
    have hEq : ψ.vertices[ψ.length] = G.root := by
      simpa [hL] using ψ.isToomCycle.last_eq (by omega)
    rw [hEq, hRoot] at hp
    omega
  have hTel : ∑ k ∈ Finset.range ψ.length, (walkStep G bc ψ.vertices k).depthDelta = 0 := by
    let f : ℕ → ℤ := fun k ↦ if hk : k < ψ.vertices.length then (depth ψ.vertices[k] : ℤ) else 0
    have hEq : ∀ k ∈ Finset.range ψ.length,
        (walkStep G bc ψ.vertices k).depthDelta = f (k + 1) - f k := by
      intro k hk
      have hkLt : k + 1 < ψ.vertices.length := by have := Finset.mem_range.mp hk; omega
      simp [f, hkLt, Nat.lt_of_succ_lt hkLt, hStep k hkLt]
    rw [Finset.sum_congr rfl hEq, Finset.sum_range_sub f ψ.length]
    have h0 : f 0 = 0 := by
      simp [f, show 0 < ψ.vertices.length by omega, ψ.isToomCycle.head_eq, hRoot]
    have hl : f ψ.length = 0 := by
      have hEqR : ψ.vertices[ψ.length] = G.root := by
        simpa [hL] using ψ.isToomCycle.last_eq (by omega)
      simp [f, hLastIdx, hEqR, hRoot]
    omega
  rw [sum_walkStep_weight, univ_toomStep_sum] at hTel
  simp only [ToomStep.depthDelta_su, ToomStep.depthDelta_sd, ToomStep.depthDelta_ru,
    ToomStep.depthDelta_rd, ToomStep.depthDelta_lu, ToomStep.depthDelta_ld] at hTel
  exact ⟨hPar, hEven, by omega⟩

private def bobCoordStepSpec {V : Type*} (bc : V → ℕ × ℕ) (u v : V) : ToomStep → Prop
  | .su | .sd => bc v = bc u
  | .ru => bc v = gridStep (bc u) 0
  | .lu => bc v = gridStep (bc u) 1
  | .ld => bc u = gridStep (bc v) 0
  | .rd => bc u = gridStep (bc v) 1

private lemma walk_bobCoord_balance {V : Type*} {G : GameGraph V} {bc : V → ℕ × ℕ}
    (ψ : ToomCycle G bc) (hRoot : bc G.root = (0, 0))
    (hStep : ∀ k (hk : k + 1 < ψ.vertices.length),
      bobCoordStepSpec bc ψ.vertices[k] ψ.vertices[k + 1] (walkStep G bc ψ.vertices k)) :
    ψ.stepCount G bc .ru = ψ.stepCount G bc .ld ∧
      ψ.stepCount G bc .lu = ψ.stepCount G bc .rd ∧
      ψ.stepCount G bc .lu + ψ.stepCount G bc .ld =
        ψ.stepCount G bc .ru + ψ.stepCount G bc .rd := by
  have hLen := ψ.isToomCycle.len_ge
  have hL := ψ.length_def
  have hLastIdx : ψ.length < ψ.vertices.length := by omega
  let w₁ : ToomStep → ℤ := fun | .ru => 1 | .ld => -1 | _ => 0
  let w₂ : ToomStep → ℤ := fun | .lu => 1 | .rd => -1 | _ => 0
  have hTel₁ : ∑ k ∈ Finset.range ψ.length, w₁ (walkStep G bc ψ.vertices k) = 0 := by
    let f : ℕ → ℤ := fun k ↦ if hk : k < ψ.vertices.length then (bc ψ.vertices[k]).1 else 0
    have hEq : ∀ k ∈ Finset.range ψ.length,
        w₁ (walkStep G bc ψ.vertices k) = f (k + 1) - f k := by
      intro k hk
      have hkLt : k + 1 < ψ.vertices.length := by have := Finset.mem_range.mp hk; omega
      have hs := hStep k hkLt
      simp only [f, hkLt, Nat.lt_of_succ_lt hkLt, ↓reduceDIte]
      cases hws : walkStep G bc ψ.vertices k <;> rw [hws] at hs <;> dsimp only [w₁,
        bobCoordStepSpec] at hs ⊢
      · rw [hs]; ring
      · rw [hs]; ring
      · rcases hbc : bc ψ.vertices[k] with ⟨i, j⟩
        rw [hs, hbc, gridStep_zero]; push_cast; ring
      · rcases hbc : bc ψ.vertices[k + 1] with ⟨i, j⟩
        rw [hs, hbc, gridStep_one]; push_cast; ring
      · rcases hbc : bc ψ.vertices[k] with ⟨i, j⟩
        rw [hs, hbc, gridStep_one]; push_cast; ring
      · rcases hbc : bc ψ.vertices[k + 1] with ⟨i, j⟩
        rw [hs, hbc, gridStep_zero]; push_cast; ring
    rw [Finset.sum_congr rfl hEq, Finset.sum_range_sub f ψ.length]
    have h0 : f 0 = 0 := by
      simp [f, show 0 < ψ.vertices.length by omega, ψ.isToomCycle.head_eq, hRoot]
    have hl : f ψ.length = 0 := by
      have hEqR : ψ.vertices[ψ.length] = G.root := by
        simpa [hL] using ψ.isToomCycle.last_eq (by omega)
      simp [f, hLastIdx, hEqR, hRoot]
    omega
  have hTel₂ : ∑ k ∈ Finset.range ψ.length, w₂ (walkStep G bc ψ.vertices k) = 0 := by
    let f : ℕ → ℤ := fun k ↦ if hk : k < ψ.vertices.length then (bc ψ.vertices[k]).2 else 0
    have hEq : ∀ k ∈ Finset.range ψ.length,
        w₂ (walkStep G bc ψ.vertices k) = f (k + 1) - f k := by
      intro k hk
      have hkLt : k + 1 < ψ.vertices.length := by have := Finset.mem_range.mp hk; omega
      have hs := hStep k hkLt
      simp only [f, hkLt, Nat.lt_of_succ_lt hkLt, ↓reduceDIte]
      cases hws : walkStep G bc ψ.vertices k <;> rw [hws] at hs <;> dsimp only [w₂,
        bobCoordStepSpec] at hs ⊢
      · rw [hs]; ring
      · rw [hs]; ring
      · rcases hbc : bc ψ.vertices[k] with ⟨i, j⟩
        rw [hs, hbc, gridStep_zero]; push_cast; ring
      · rcases hbc : bc ψ.vertices[k + 1] with ⟨i, j⟩
        rw [hs, hbc, gridStep_one]; push_cast; ring
      · rcases hbc : bc ψ.vertices[k] with ⟨i, j⟩
        rw [hs, hbc, gridStep_one]; push_cast; ring
      · rcases hbc : bc ψ.vertices[k + 1] with ⟨i, j⟩
        rw [hs, hbc, gridStep_zero]; push_cast; ring
    rw [Finset.sum_congr rfl hEq, Finset.sum_range_sub f ψ.length]
    have h0 : f 0 = 0 := by
      simp [f, show 0 < ψ.vertices.length by omega, ψ.isToomCycle.head_eq, hRoot]
    have hl : f ψ.length = 0 := by
      have hEqR : ψ.vertices[ψ.length] = G.root := by
        simpa [hL] using ψ.isToomCycle.last_eq (by omega)
      simp [f, hLastIdx, hEqR, hRoot]
    omega
  rw [sum_walkStep_weight, univ_toomStep_sum] at hTel₁ hTel₂
  simp only [w₁, w₂] at hTel₁ hTel₂
  omega

private lemma ltimes_pair_rules_aux {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁]
    {n : ℕ} {G : GameGraph ((D₁.ltimes gridGraph).LeDepth (2 * n))}
    {bc : (D₁.ltimes gridGraph).LeDepth (2 * n) → ℕ × ℕ}
    (hG : G = (D₁.ltimes gridGraph).truncateGraph (2 * n))
    (hbc : bc = bobCoordLtimes D₁ (2 * n))
    (ψ : ToomCycle G bc) :
    ∀ j, 2 * j + 1 < ψ.length →
      (walkStep G bc ψ.vertices (2 * j) = .su ∧ walkStep G bc ψ.vertices (2 * j + 1) = .ru) ∨
      (walkStep G bc ψ.vertices (2 * j) = .ld ∧ walkStep G bc ψ.vertices (2 * j + 1) = .lu) ∨
      (walkStep G bc ψ.vertices (2 * j) = .rd ∧ walkStep G bc ψ.vertices (2 * j + 1) = .sd) := by
  subst hG hbc
  have hLen := ψ.isToomCycle.len_ge
  have hL := ψ.length_def
  have hParData := walk_depth_parity_and_even_len ψ
    (fun v ↦ (D₁.ltimes gridGraph).depth v.1)
    (DecisionGraph.instIsDecisionGraphLtimes D₁ gridGraph).depth_root
    (fun k hk ↦ (ltimes_edge_props D₁ (toomStepOfEdge_walkStep_eq ψ.isToomCycle.toIsWeakToomCycle
      hk)).1)
  intro j hj
  have h2jV : 2 * j + 1 < ψ.vertices.length := by omega
  have h2j1V : (2 * j + 1) + 1 < ψ.vertices.length := by omega
  have hEvenPar : (D₁.ltimes gridGraph).depth ψ.vertices[2 * j].1 % 2 = 0 := by
    rw [hParData.1 (2 * j) (by omega)]; omega
  have hOddPar : (D₁.ltimes gridGraph).depth ψ.vertices[2 * j + 1].1 % 2 = 1 := by
    rw [hParData.1 (2 * j + 1) h2jV]; omega
  have hOddInt : ψ.vertices[2 * j + 1] ∈
      ((D₁.ltimes gridGraph).truncateGraph (2 * n)).interior := by
    rw [← GameGraph.not_mem_boundary_iff_mem_interior,
      (D₁.ltimes gridGraph).mem_boundary_truncateGraph_iff]
    omega
  have hs0 := (ltimes_edge_props D₁ (toomStepOfEdge_walkStep_eq ψ.isToomCycle.toIsWeakToomCycle
    h2jV)).2
  have hRule := (ψ.isToomCycle.rules (2 * j + 1) (by omega) h2j1V).1 hOddInt
  rw [Nat.add_sub_cancel, ToomStep.ruleInterior_eq_true_iff] at hRule
  cases hws0 :
      walkStep ((D₁.ltimes gridGraph).truncateGraph (2 * n)) (bobCoordLtimes D₁ (2 * n))
        ψ.vertices (2 * j) <;>
    rw [hws0] at hs0 hRule <;> dsimp only [ltimesEdgeSpec] at hs0
  · rcases hRule with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      first | cases h | exact Or.inl ⟨rfl, h⟩
  · exfalso; omega
  · exfalso; omega
  · rcases hRule with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;>
      first | cases h | exact Or.inr (Or.inr ⟨rfl, h⟩)
  · exfalso; omega
  · rcases hRule with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;>
      first | cases h | exact Or.inr (Or.inl ⟨rfl, h⟩)

/-- Consecutive step-pair classification `\eqref{steppair}` (`minmax.tex` L1124–1128) on
$G_{2n}(D_1 \ltimes \mathbb{N}^2)$: every even-indexed pair `(2j, 2j + 1)` is `(su, ru)`,
`(ld, lu)`, or `(rd, sd)`, and the odd-indexed midpoint vertex lies in `G.interior`. -/
lemma toomCycle_ltimes_pair {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁]
    {n : ℕ} (ψ : ToomCycle ((D₁.ltimes gridGraph).truncateGraph (2 * n))
      (bobCoordLtimes D₁ (2 * n)))
    {j : ℕ} (hj : 2 * j + 1 < ψ.length) :
    let G := (D₁.ltimes gridGraph).truncateGraph (2 * n)
    let bc := bobCoordLtimes D₁ (2 * n)
    ψ.vertices[2 * j + 1]'(by have := ψ.length_def; omega) ∈ G.interior ∧
      ((walkStep G bc ψ.vertices (2 * j) = .su ∧ walkStep G bc ψ.vertices (2 * j + 1) = .ru) ∨
       (walkStep G bc ψ.vertices (2 * j) = .ld ∧ walkStep G bc ψ.vertices (2 * j + 1) = .lu) ∨
       (walkStep G bc ψ.vertices (2 * j) = .rd ∧ walkStep G bc ψ.vertices (2 * j + 1) = .sd)) := by
  have hParData := walk_depth_parity_and_even_len ψ
    (fun v ↦ (D₁.ltimes gridGraph).depth v.1)
    (DecisionGraph.instIsDecisionGraphLtimes D₁ gridGraph).depth_root
    (fun k hk ↦ (ltimes_edge_props D₁ (toomStepOfEdge_walkStep_eq ψ.isToomCycle.toIsWeakToomCycle
      hk)).1)
  refine ⟨?_, ltimes_pair_rules_aux D₁ rfl rfl ψ j hj⟩
  rw [← GameGraph.not_mem_boundary_iff_mem_interior,
    (D₁.ltimes gridGraph).mem_boundary_truncateGraph_iff]
  have hOdd := hParData.1 (2 * j + 1) (by have := ψ.length_def; omega)
  omega

private lemma ltimes_counts_aux {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁]
    {n : ℕ} {G : GameGraph ((D₁.ltimes gridGraph).LeDepth (2 * n))} [IsGameGraph G]
    {bc : (D₁.ltimes gridGraph).LeDepth (2 * n) → ℕ × ℕ}
    (hG : G = (D₁.ltimes gridGraph).truncateGraph (2 * n))
    (hbc : bc = bobCoordLtimes D₁ (2 * n))
    (ψ : ToomCycle G bc) :
    ∃ m : ℕ, n ≤ m ∧ (∀ s : ToomStep, ψ.stepCount G bc s = m) ∧
      (ψ.boundarySet G bc).card = m + 1 := by
  have hLen := ψ.isToomCycle.len_ge
  have hL := ψ.length_def
  have hRootDepth : (D₁.ltimes gridGraph).depth G.root.1 = 0 := by
    subst hG; exact (DecisionGraph.instIsDecisionGraphLtimes D₁ gridGraph).depth_root
  have hEdgeDepth : ∀ k (hk : k + 1 < ψ.vertices.length),
      ((D₁.ltimes gridGraph).depth ψ.vertices[k + 1].1 : ℤ) -
        ((D₁.ltimes gridGraph).depth ψ.vertices[k].1 : ℤ) =
        (walkStep G bc ψ.vertices k).depthDelta := by
    subst hG hbc
    intro k hk
    exact (ltimes_edge_props D₁ (toomStepOfEdge_walkStep_eq ψ.isToomCycle.toIsWeakToomCycle hk)).1
  have hParData := walk_depth_parity_and_even_len ψ
    (fun v ↦ (D₁.ltimes gridGraph).depth v.1) hRootDepth hEdgeDepth
  have hBobBal : ψ.stepCount G bc .ru = ψ.stepCount G bc .ld ∧
      ψ.stepCount G bc .lu = ψ.stepCount G bc .rd ∧
      ψ.stepCount G bc .lu + ψ.stepCount G bc .ld =
        ψ.stepCount G bc .ru + ψ.stepCount G bc .rd := by
    refine walk_bobCoord_balance ψ (by subst hG hbc; rfl) fun k hk ↦ ?_
    subst hG hbc
    have hp := (ltimes_edge_props D₁ (toomStepOfEdge_walkStep_eq ψ.isToomCycle.toIsWeakToomCycle
      hk)).2
    cases hws :
        walkStep ((D₁.ltimes gridGraph).truncateGraph (2 * n)) (bobCoordLtimes D₁ (2 * n))
          ψ.vertices k <;>
      rw [hws] at hp <;> exact hp.2.2
  have hPairs := ltimes_pair_rules_aux D₁ hG hbc ψ
  have hParityClass : ∀ k < ψ.length,
      (k % 2 = 0 → walkStep G bc ψ.vertices k ∈ ({.su, .ld, .rd} : Set ToomStep)) ∧
      (k % 2 = 1 → walkStep G bc ψ.vertices k ∈ ({.ru, .lu, .sd} : Set ToomStep)) := by
    intro k hk
    have hEvenLen := hParData.2.1
    constructor
    · intro hE
      have hkj : k = 2 * (k / 2) := by omega
      rcases hPairs (k / 2) (by omega) with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rw [hkj, h1] <;> simp
    · intro hO
      have hkj : k = 2 * (k / 2) + 1 := by omega
      rcases hPairs (k / 2) (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        rw [hkj, h2] <;> simp
  have hPairBij : ∀ s₁ s₂ : ToomStep,
      (∀ j, 2 * j + 1 < ψ.length →
        (walkStep G bc ψ.vertices (2 * j) = s₁ ↔
          walkStep G bc ψ.vertices (2 * j + 1) = s₂)) →
      (∀ k < ψ.length, walkStep G bc ψ.vertices k = s₁ → k % 2 = 0) →
      (∀ k < ψ.length, walkStep G bc ψ.vertices k = s₂ → k % 2 = 1) →
      ψ.stepCount G bc s₁ = ψ.stepCount G bc s₂ := by
    intro s₁ s₂ hIff hEven hOdd
    have hEvenLen := hParData.2.1
    simp only [ToomCycle.stepCount_def]
    refine Finset.card_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega) (fun k' hk' ↦ ?_)
    · obtain ⟨hkR, hkS⟩ := Finset.mem_filter.mp hk
      have hkLt := Finset.mem_range.mp hkR
      have hkE := hEven k hkLt hkS
      have hkj : k = 2 * (k / 2) := by omega
      have hkj1 : k + 1 = 2 * (k / 2) + 1 := by omega
      rw [hkj] at hkS
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by rw [hkj1]; exact (hIff (k / 2) (by omega)).mp hkS⟩
    · obtain ⟨hk'R, hk'S⟩ := Finset.mem_filter.mp hk'
      have hk'Lt := Finset.mem_range.mp hk'R
      have hk'O := hOdd k' hk'Lt hk'S
      have hk'j : k' = 2 * (k' / 2) + 1 := by omega
      rw [hk'j] at hk'S
      exact ⟨2 * (k' / 2), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        (hIff (k' / 2) (by omega)).mpr hk'S⟩, by omega⟩
  have hSuRu : ψ.stepCount G bc .su = ψ.stepCount G bc .ru :=
    hPairBij .su .ru
      (fun j hj ↦ by rcases hPairs j hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2])
      (fun k hk hs ↦ by by_contra h; have := (hParityClass k hk).2 (by omega); simp [hs] at this)
      (fun k hk hs ↦ by by_contra h; have := (hParityClass k hk).1 (by omega); simp [hs] at this)
  have hLdLu : ψ.stepCount G bc .ld = ψ.stepCount G bc .lu :=
    hPairBij .ld .lu
      (fun j hj ↦ by rcases hPairs j hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2])
      (fun k hk hs ↦ by by_contra h; have := (hParityClass k hk).2 (by omega); simp [hs] at this)
      (fun k hk hs ↦ by by_contra h; have := (hParityClass k hk).1 (by omega); simp [hs] at this)
  have hRdSd : ψ.stepCount G bc .rd = ψ.stepCount G bc .sd :=
    hPairBij .rd .sd
      (fun j hj ↦ by rcases hPairs j hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2])
      (fun k hk hs ↦ by by_contra h; have := (hParityClass k hk).2 (by omega); simp [hs] at this)
      (fun k hk hs ↦ by by_contra h; have := (hParityClass k hk).1 (by omega); simp [hs] at this)
  have hAllEq : ∀ s : ToomStep, ψ.stepCount G bc s = ψ.stepCount G bc .su := by
    have := hParData.2.2; have := hBobBal.1; have := hBobBal.2.1
    intro s; cases s <;> omega
  have hCard := ψ.card_boundarySet_eq_stepCount_ld_add_one G bc
  rw [hAllEq .ld] at hCard
  have hMemBndIff : ∀ v : (D₁.ltimes gridGraph).LeDepth (2 * n),
      v ∈ G.boundary ↔ (D₁.ltimes gridGraph).depth v.1 = 2 * n := by
    subst hG; exact (D₁.ltimes gridGraph).mem_boundary_truncateGraph_iff (2 * n)
  have hInit : ∀ d ≤ n, ∃ h2d : 2 * d ≤ ψ.length,
      (∀ r < d, walkStep G bc ψ.vertices (2 * r) = .su ∧
        walkStep G bc ψ.vertices (2 * r + 1) = .ru) ∧
      (D₁.ltimes gridGraph).depth (ψ.vertices[2 * d]'(by omega)).1 = 2 * d := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨by omega, fun _ hr ↦ absurd hr (Nat.not_lt_zero _), ?_⟩
      rw [ψ.isToomCycle.head_eq (by omega), hRootDepth]
    | succ d ih =>
      intro hdSucc
      obtain ⟨h2d, hPrev, hDepth2d⟩ := ih (by omega)
      have hEvenLen := hParData.2.1
      have hNeLen : 2 * d ≠ ψ.length := fun hEq ↦ by
        by_cases hd0 : d = 0
        · omega
        · have hLastRoot : ψ.vertices[ψ.length]'(by omega) = G.root := by
            simpa [hL] using ψ.isToomCycle.last_eq (by omega)
          have hEqV : ψ.vertices[2 * d]'(by omega) = ψ.vertices[ψ.length]'(by omega) := by
            congr 1
          have hZero : (D₁.ltimes gridGraph).depth (ψ.vertices[2 * d]'(by omega)).1 = 0 := by
            rw [hEqV, hLastRoot, hRootDepth]
          omega
      have h2d2 : 2 * (d + 1) ≤ ψ.length := by omega
      have h2dSu : walkStep G bc ψ.vertices (2 * d) = .su := by
        by_cases hd0 : d = 0
        · subst hd0
          rcases ψ.isToomCycle.first_step with h0 | h0
          · exact h0
          · exfalso; have hM := (hParityClass 0 (by omega)).1 rfl; rw [h0] at hM; simp at hM
        · have hInt : ψ.vertices[2 * d]'(by omega) ∈ G.interior := by
            rw [← G.not_mem_boundary_iff_mem_interior, hMemBndIff]
            omega
          have hPrevRu : walkStep G bc ψ.vertices (2 * d - 1) = .ru := by
            have := (hPrev (d - 1) (by omega)).2
            simpa [show 2 * (d - 1) + 1 = 2 * d - 1 by omega] using this
          have hRule := (ψ.isToomCycle.rules (2 * d) (by omega) (by omega)).1 hInt
          rw [hPrevRu, ToomStep.ruleInterior_eq_true_iff] at hRule
          rcases hRule with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
            first | cases h | exact h
      have h2d1Ru : walkStep G bc ψ.vertices (2 * d + 1) = .ru := by
        rcases hPairs d (by omega) with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h2
        · rw [h2dSu] at h1; cases h1
        · rw [h2dSu] at h1; cases h1
      have hs0 := hEdgeDepth (2 * d) (by omega)
      have hs1 := hEdgeDepth (2 * d + 1) (by omega)
      rw [h2dSu, ToomStep.depthDelta_su] at hs0
      rw [h2d1Ru, ToomStep.depthDelta_ru] at hs1
      have hIdxEq : (D₁.ltimes gridGraph).depth (ψ.vertices[2 * (d + 1)]'(by omega)).1 =
          (D₁.ltimes gridGraph).depth (ψ.vertices[2 * d + 1 + 1]'(by omega)).1 := by
        congr 2
      refine ⟨h2d2, fun r hr ↦ ?_, by omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hLt | rfl
      · exact hPrev r hLt
      · exact ⟨h2dSu, h2d1Ru⟩
  obtain ⟨h2n, hInitSteps, _⟩ := hInit n le_rfl
  have hMulInj : Function.Injective (fun r : ℕ ↦ 2 * r) := by intro r₁ r₂ h; dsimp at h; omega
  have hNLeM : n ≤ ψ.stepCount G bc .su := by
    have hSub : (Finset.range n).map ⟨(2 * ·), hMulInj⟩ ⊆
        (Finset.range ψ.length).filter (fun k ↦ walkStep G bc ψ.vertices k = .su) := by
      intro k hk
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hk
      have hrLt := Finset.mem_range.mp hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp; omega), (hInitSteps r hrLt).1⟩
    simpa [ToomCycle.stepCount_def] using Finset.card_le_card hSub
  exact ⟨ψ.stepCount G bc .su, hNLeM, hAllEq, hCard⟩

/-- **Lemma `L:step`** (`minmax.tex` L1118–1120, together with $m \ge n$ from `P:APei` L1164):
for every $n \ge 1$ and every Toom cycle $\psi$ in $G_{2n}(D_1 \ltimes \mathbb{N}^2)$, there
exists $m \ge n$ (hence $m \ge 1$) such that all six step counts (`su`, `sd`, `lu`, `ld`, `ru`,
`rd`) equal $m$ and $\psi$ visits precisely $m + 1$ distinct boundary outcomes. -/
theorem toomCycle_step_counts_ltimes {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁]
    {n : ℕ} (hn : 1 ≤ n)
    (ψ : ToomCycle ((D₁.ltimes gridGraph).truncateGraph (2 * n))
      (bobCoordLtimes D₁ (2 * n))) :
    ∃ m : ℕ, n ≤ m ∧
      (∀ s : ToomStep,
        ψ.stepCount ((D₁.ltimes gridGraph).truncateGraph (2 * n))
          (bobCoordLtimes D₁ (2 * n)) s = m) ∧
      (ψ.boundarySet ((D₁.ltimes gridGraph).truncateGraph (2 * n))
        (bobCoordLtimes D₁ (2 * n))).card = m + 1 := by
  rcases n with _ | n'
  · exact absurd hn (by decide)
  · exact ltimes_counts_aux D₁ rfl rfl ψ

/-- **Lemma `L:step`** specialized to `gameAb n` ($G_{2n}(\mathbb{T} \ltimes \mathbb{N}^2)$). -/
theorem toomCycle_step_counts_gameAb {n : ℕ} (hn : 1 ≤ n)
    (ψ : ToomCycle (gameAb n) (bobCoordLtimes binTreeGraph (2 * n))) :
    ∃ m : ℕ, 1 ≤ m ∧ n ≤ m ∧
      (∀ s : ToomStep, ψ.stepCount (gameAb n) (bobCoordLtimes binTreeGraph (2 * n)) s = m) ∧
      (ψ.boundarySet (gameAb n) (bobCoordLtimes binTreeGraph (2 * n))).card = m + 1 := by
  obtain ⟨m, hnm, hEq, hCard⟩ := toomCycle_step_counts_ltimes binTreeGraph hn ψ
  exact ⟨m, hn.trans hnm, hnm, hEq, hCard⟩

/-- **Lemma `L:step`** specialized to `gameab n` ($G_{2n}(\mathbb{N}^2 \ltimes \mathbb{N}^2)$). -/
theorem toomCycle_step_counts_gameab {n : ℕ} (hn : 1 ≤ n)
    (ψ : ToomCycle (gameab n) (bobCoordLtimes gridGraph (2 * n))) :
    ∃ m : ℕ, 1 ≤ m ∧ n ≤ m ∧
      (∀ s : ToomStep, ψ.stepCount (gameab n) (bobCoordLtimes gridGraph (2 * n)) s = m) ∧
      (ψ.boundarySet (gameab n) (bobCoordLtimes gridGraph (2 * n))).card = m + 1 := by
  obtain ⟨m, hnm, hEq, hCard⟩ := toomCycle_step_counts_ltimes gridGraph hn ψ
  exact ⟨m, hn.trans hnm, hnm, hEq, hCard⟩

private lemma rtimes_pair_rules_aux {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁]
    {n : ℕ} {G : GameGraph ((D₁.rtimes gridGraph).LeDepth (2 * n))}
    {bc : (D₁.rtimes gridGraph).LeDepth (2 * n) → ℕ × ℕ}
    (hG : G = (D₁.rtimes gridGraph).truncateGraph' (2 * n))
    (hbc : bc = bobCoordRtimes D₁ (2 * n))
    (ψ : ToomCycle G bc) :
    ∀ j, 2 * j + 1 < ψ.length →
      (walkStep G bc ψ.vertices (2 * j) = .ru ∧ walkStep G bc ψ.vertices (2 * j + 1) = .su) ∨
      (walkStep G bc ψ.vertices (2 * j) = .lu ∧ walkStep G bc ψ.vertices (2 * j + 1) = .su) ∨
      (walkStep G bc ψ.vertices (2 * j) = .sd ∧
        (walkStep G bc ψ.vertices (2 * j + 1) = .rd ∨
          walkStep G bc ψ.vertices (2 * j + 1) = .ld)) := by
  subst hG hbc
  have hLen := ψ.isToomCycle.len_ge
  have hL := ψ.length_def
  have hParData := walk_depth_parity_and_even_len ψ
    (fun v ↦ (D₁.rtimes gridGraph).depth v.1)
    (DecisionGraph.instIsDecisionGraphRtimes D₁ gridGraph).depth_root
    (fun k hk ↦ (rtimes_edge_props D₁ (toomStepOfEdge_walkStep_eq ψ.isToomCycle.toIsWeakToomCycle
      hk)).1)
  intro j hj
  have h2jV : 2 * j + 1 < ψ.vertices.length := by omega
  have h2j1V : (2 * j + 1) + 1 < ψ.vertices.length := by omega
  have hEvenPar : (D₁.rtimes gridGraph).depth ψ.vertices[2 * j].1 % 2 = 0 := by
    rw [hParData.1 (2 * j) (by omega)]; omega
  have hOddPar : (D₁.rtimes gridGraph).depth ψ.vertices[2 * j + 1].1 % 2 = 1 := by
    rw [hParData.1 (2 * j + 1) h2jV]; omega
  have hOddInt : ψ.vertices[2 * j + 1] ∈
      ((D₁.rtimes gridGraph).truncateGraph' (2 * n)).interior := by
    rw [← GameGraph.not_mem_boundary_iff_mem_interior,
      (D₁.rtimes gridGraph).mem_boundary_truncateGraph'_iff]
    omega
  have hs0 := (rtimes_edge_props D₁ (toomStepOfEdge_walkStep_eq ψ.isToomCycle.toIsWeakToomCycle
    h2jV)).2
  have hRule := (ψ.isToomCycle.rules (2 * j + 1) (by omega) h2j1V).1 hOddInt
  rw [Nat.add_sub_cancel, ToomStep.ruleInterior_eq_true_iff] at hRule
  cases hws0 :
      walkStep ((D₁.rtimes gridGraph).truncateGraph' (2 * n)) (bobCoordRtimes D₁ (2 * n))
        ψ.vertices (2 * j) <;>
    rw [hws0] at hs0 hRule <;> dsimp only [rtimesEdgeSpec] at hs0
  · exfalso; omega
  · rcases hRule with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      first | cases h | exact Or.inr (Or.inr ⟨rfl, Or.inl h⟩) |
        exact Or.inr (Or.inr ⟨rfl, Or.inr h⟩)
  · rcases hRule with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      first | cases h | exact Or.inl ⟨rfl, h⟩
  · exfalso; omega
  · rcases hRule with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      first | cases h | exact Or.inr (Or.inl ⟨rfl, h⟩)
  · exfalso; omega

/-- Consecutive step-pair classification on $G'_{2n}(D_1 \rtimes \mathbb{N}^2)$: every
even-indexed pair `(2j, 2j + 1)` is `(ru, su)`, `(lu, su)`, or `(sd, rd/ld)`, and the odd-indexed
midpoint vertex lies in `G'.interior`. -/
lemma toomCycle_rtimes_pair {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁]
    {n : ℕ} (ψ : ToomCycle ((D₁.rtimes gridGraph).truncateGraph' (2 * n))
      (bobCoordRtimes D₁ (2 * n)))
    {j : ℕ} (hj : 2 * j + 1 < ψ.length) :
    let G := (D₁.rtimes gridGraph).truncateGraph' (2 * n)
    let bc := bobCoordRtimes D₁ (2 * n)
    ψ.vertices[2 * j + 1]'(by have := ψ.length_def; omega) ∈ G.interior ∧
      ((walkStep G bc ψ.vertices (2 * j) = .ru ∧ walkStep G bc ψ.vertices (2 * j + 1) = .su) ∨
       (walkStep G bc ψ.vertices (2 * j) = .lu ∧ walkStep G bc ψ.vertices (2 * j + 1) = .su) ∨
       (walkStep G bc ψ.vertices (2 * j) = .sd ∧
         (walkStep G bc ψ.vertices (2 * j + 1) = .rd ∨
          walkStep G bc ψ.vertices (2 * j + 1) = .ld))) := by
  have hParData := walk_depth_parity_and_even_len ψ
    (fun v ↦ (D₁.rtimes gridGraph).depth v.1)
    (DecisionGraph.instIsDecisionGraphRtimes D₁ gridGraph).depth_root
    (fun k hk ↦ (rtimes_edge_props D₁ (toomStepOfEdge_walkStep_eq ψ.isToomCycle.toIsWeakToomCycle
      hk)).1)
  refine ⟨?_, rtimes_pair_rules_aux D₁ rfl rfl ψ j hj⟩
  rw [← GameGraph.not_mem_boundary_iff_mem_interior,
    (D₁.rtimes gridGraph).mem_boundary_truncateGraph'_iff]
  have hOdd := hParData.1 (2 * j + 1) (by have := ψ.length_def; omega)
  omega

private lemma rtimes_counts_aux {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁]
    {n : ℕ} {G : GameGraph ((D₁.rtimes gridGraph).LeDepth (2 * n))} [IsGameGraph G]
    {bc : (D₁.rtimes gridGraph).LeDepth (2 * n) → ℕ × ℕ}
    (hG : G = (D₁.rtimes gridGraph).truncateGraph' (2 * n))
    (hbc : bc = bobCoordRtimes D₁ (2 * n))
    (ψ : ToomCycle G bc) :
    ∃ m : ℕ, n ≤ m ∧
      ψ.stepCount G bc .ru = m ∧ ψ.stepCount G bc .rd = m ∧
      ψ.stepCount G bc .lu = m ∧ ψ.stepCount G bc .ld = m ∧
      ψ.stepCount G bc .su = 2 * m ∧ ψ.stepCount G bc .sd = 2 * m ∧
      (ψ.boundarySet G bc).card = m + 1 := by
  have hLen := ψ.isToomCycle.len_ge
  have hL := ψ.length_def
  have hRootDepth : (D₁.rtimes gridGraph).depth G.root.1 = 0 := by
    subst hG; exact (DecisionGraph.instIsDecisionGraphRtimes D₁ gridGraph).depth_root
  have hEdgeDepth : ∀ k (hk : k + 1 < ψ.vertices.length),
      ((D₁.rtimes gridGraph).depth ψ.vertices[k + 1].1 : ℤ) -
        ((D₁.rtimes gridGraph).depth ψ.vertices[k].1 : ℤ) =
        (walkStep G bc ψ.vertices k).depthDelta := by
    subst hG hbc
    intro k hk
    exact (rtimes_edge_props D₁ (toomStepOfEdge_walkStep_eq ψ.isToomCycle.toIsWeakToomCycle hk)).1
  have hParData := walk_depth_parity_and_even_len ψ
    (fun v ↦ (D₁.rtimes gridGraph).depth v.1) hRootDepth hEdgeDepth
  have hBobBal : ψ.stepCount G bc .ru = ψ.stepCount G bc .ld ∧
      ψ.stepCount G bc .lu = ψ.stepCount G bc .rd ∧
      ψ.stepCount G bc .lu + ψ.stepCount G bc .ld =
        ψ.stepCount G bc .ru + ψ.stepCount G bc .rd := by
    refine walk_bobCoord_balance ψ (by subst hG hbc; rfl) fun k hk ↦ ?_
    subst hG hbc
    have hp := (rtimes_edge_props D₁ (toomStepOfEdge_walkStep_eq ψ.isToomCycle.toIsWeakToomCycle
      hk)).2
    cases hws :
        walkStep ((D₁.rtimes gridGraph).truncateGraph' (2 * n)) (bobCoordRtimes D₁ (2 * n))
          ψ.vertices k <;>
      rw [hws] at hp <;> exact hp.2.2
  have hPairs := rtimes_pair_rules_aux D₁ hG hbc ψ
  have hParityClass : ∀ k < ψ.length,
      (k % 2 = 0 → walkStep G bc ψ.vertices k ∈ ({.ru, .lu, .sd} : Set ToomStep)) ∧
      (k % 2 = 1 → walkStep G bc ψ.vertices k ∈ ({.su, .rd, .ld} : Set ToomStep)) := by
    intro k hk
    have hEvenLen := hParData.2.1
    constructor
    · intro hE
      have hkj : k = 2 * (k / 2) := by omega
      rcases hPairs (k / 2) (by omega) with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rw [hkj, h1] <;> simp
    · intro hO
      have hkj : k = 2 * (k / 2) + 1 := by omega
      rcases hPairs (k / 2) (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2 | h2⟩ <;>
        rw [hkj, h2] <;> simp
  have hSuEq : ψ.stepCount G bc .su = ψ.stepCount G bc .ru + ψ.stepCount G bc .lu := by
    have hEvenLen := hParData.2.1
    have hDisj : Disjoint
        ((Finset.range ψ.length).filter fun k ↦ walkStep G bc ψ.vertices k = .ru)
        ((Finset.range ψ.length).filter fun k ↦ walkStep G bc ψ.vertices k = .lu) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by rw [h1] at h2; cases h2
    rw [ToomCycle.stepCount_def, ToomCycle.stepCount_def, ToomCycle.stepCount_def,
      ← Finset.card_union_of_disjoint hDisj]
    symm
    refine Finset.card_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega) (fun k' hk' ↦ ?_)
    · have hkU : k < ψ.length ∧ (walkStep G bc ψ.vertices k = .ru ∨
          walkStep G bc ψ.vertices k = .lu) := by
        rcases Finset.mem_union.mp hk with h | h <;> obtain ⟨hr, hs⟩ := Finset.mem_filter.mp h
        · exact ⟨Finset.mem_range.mp hr, Or.inl hs⟩
        · exact ⟨Finset.mem_range.mp hr, Or.inr hs⟩
      have hkE : k % 2 = 0 := by
        by_contra hO
        have hM := (hParityClass k hkU.1).2 (by omega)
        rcases hkU.2 with hs | hs <;> simp [hs] at hM
      have hkj : k = 2 * (k / 2) := by omega
      have hkj1 : k + 1 = 2 * (k / 2) + 1 := by omega
      rcases hPairs (k / 2) (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rwa [hkj1]⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rwa [hkj1]⟩
      · exfalso; rw [hkj, h1] at hkU; rcases hkU.2 with h | h <;> cases h
    · obtain ⟨hk'R, hk'Su⟩ := Finset.mem_filter.mp hk'
      have hk'Lt := Finset.mem_range.mp hk'R
      have hk'O : k' % 2 = 1 := by
        by_contra hE
        have hM := (hParityClass k' hk'Lt).1 (by omega)
        simp [hk'Su] at hM
      have hk'j : k' = 2 * (k' / 2) + 1 := by omega
      refine ⟨2 * (k' / 2), ?_, by omega⟩
      rcases hPairs (k' / 2) (by omega) with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2 | h2⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1⟩)
      · rw [hk'j, h2] at hk'Su; cases hk'Su
      · rw [hk'j, h2] at hk'Su; cases hk'Su
  have hLdLu : ψ.stepCount G bc .ld = ψ.stepCount G bc .lu := by
    rw [ToomCycle.stepCount_def, ToomCycle.stepCount_def]
    refine Finset.card_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega) (fun k' hk' ↦ ?_)
    · obtain ⟨hkR, hkLd⟩ := Finset.mem_filter.mp hk
      have hkLt := Finset.mem_range.mp hkR
      have hkNeLast : k ≠ ψ.length - 1 := fun hEq ↦ by
        have hIdx : ψ.vertices.length - 2 = k := by omega
        rcases ψ.isToomCycle.last_step with h | h <;> rw [hIdx, hkLd] at h <;> cases h
      have hNotB : ψ.vertices[k + 1]'(by omega) ∉ G.boundary := fun hB ↦ by
        have hNone := (ψ.isToomCycle.visitKindAt_eq_none_iff_mem_boundary (by omega)).mpr
          ⟨by omega, by omega, hB⟩
        have hUp := ((visitKindAt_interior_eq_none_iff G bc (by omega) (by omega)).mp hNone).1
        simp [hkLd] at hUp
      have hInt : ψ.vertices[k + 1]'(by omega) ∈ G.interior :=
        (G.not_mem_boundary_iff_mem_interior).mp hNotB
      have hRule := (ψ.isToomCycle.rules (k + 1) (by omega) (by omega)).1 hInt
      rw [Nat.add_sub_cancel, hkLd, ToomStep.ruleInterior_eq_true_iff] at hRule
      have hLu : walkStep G bc ψ.vertices (k + 1) = .lu := by
        rcases hRule with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;>
          first | cases h | exact h
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hLu⟩
    · obtain ⟨hk'R, hk'Lu⟩ := Finset.mem_filter.mp hk'
      have hk'Lt := Finset.mem_range.mp hk'R
      have hk'Pos : 0 < k' := by
        by_contra h0
        have hk0 : k' = 0 := by omega
        subst hk0
        rcases ψ.isToomCycle.first_step with h | h <;> rw [hk'Lu] at h <;> cases h
      have hNotB : ψ.vertices[k']'(by omega) ∉ G.boundary := fun hB ↦ by
        have hNone := (ψ.isToomCycle.visitKindAt_eq_none_iff_mem_boundary (by omega)).mpr
          ⟨hk'Pos, by omega, hB⟩
        have hDown := ((visitKindAt_interior_eq_none_iff G bc hk'Pos (by omega)).mp hNone).2
        simp [hk'Lu] at hDown
      have hInt : ψ.vertices[k']'(by omega) ∈ G.interior :=
        (G.not_mem_boundary_iff_mem_interior).mp hNotB
      have hRule := (ψ.isToomCycle.rules k' hk'Pos (by omega)).1 hInt
      rw [hk'Lu, ToomStep.ruleInterior_eq_true_iff] at hRule
      have hPrevLd : walkStep G bc ψ.vertices (k' - 1) = .ld := by
        rcases hRule with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;>
          first | cases h | exact h
      exact ⟨k' - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hPrevLd⟩, by omega⟩
  have hCard := ψ.card_boundarySet_eq_stepCount_ld_add_one G bc
  have hMemBndIff : ∀ v : (D₁.rtimes gridGraph).LeDepth (2 * n),
      v ∈ G.boundary ↔ (D₁.rtimes gridGraph).depth v.1 = 2 * n := by
    subst hG; exact (D₁.rtimes gridGraph).mem_boundary_truncateGraph'_iff (2 * n)
  have hInit : ∀ d ≤ n, ∃ h2d : 2 * d ≤ ψ.length,
      (∀ r < d, walkStep G bc ψ.vertices (2 * r) = .ru ∧
        walkStep G bc ψ.vertices (2 * r + 1) = .su) ∧
      (D₁.rtimes gridGraph).depth (ψ.vertices[2 * d]'(by omega)).1 = 2 * d := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨by omega, fun _ hr ↦ absurd hr (Nat.not_lt_zero _), ?_⟩
      rw [ψ.isToomCycle.head_eq (by omega), hRootDepth]
    | succ d ih =>
      intro hdSucc
      obtain ⟨h2d, hPrev, hDepth2d⟩ := ih (by omega)
      have hEvenLen := hParData.2.1
      have hNeLen : 2 * d ≠ ψ.length := fun hEq ↦ by
        by_cases hd0 : d = 0
        · omega
        · have hLastRoot : ψ.vertices[ψ.length]'(by omega) = G.root := by
            simpa [hL] using ψ.isToomCycle.last_eq (by omega)
          have hEqV : ψ.vertices[2 * d]'(by omega) = ψ.vertices[ψ.length]'(by omega) := by
            congr 1
          have hZero : (D₁.rtimes gridGraph).depth (ψ.vertices[2 * d]'(by omega)).1 = 0 := by
            rw [hEqV, hLastRoot, hRootDepth]
          omega
      have h2d2 : 2 * (d + 1) ≤ ψ.length := by omega
      have h2dRu : walkStep G bc ψ.vertices (2 * d) = .ru := by
        by_cases hd0 : d = 0
        · subst hd0
          rcases ψ.isToomCycle.first_step with h0 | h0
          · exfalso; have hM := (hParityClass 0 (by omega)).1 rfl; rw [h0] at hM; simp at hM
          · exact h0
        · have hInt : ψ.vertices[2 * d]'(by omega) ∈ G.interior := by
            rw [← G.not_mem_boundary_iff_mem_interior, hMemBndIff]
            omega
          have hPrevSu : walkStep G bc ψ.vertices (2 * d - 1) = .su := by
            have := (hPrev (d - 1) (by omega)).2
            simpa [show 2 * (d - 1) + 1 = 2 * d - 1 by omega] using this
          have hRule := (ψ.isToomCycle.rules (2 * d) (by omega) (by omega)).1 hInt
          rw [hPrevSu, ToomStep.ruleInterior_eq_true_iff] at hRule
          rcases hRule with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
            first | cases h | exact h
      have h2d1Su : walkStep G bc ψ.vertices (2 * d + 1) = .su := by
        rcases hPairs d (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exact h2
        · rw [h2dRu] at h1; cases h1
      have hs0 := hEdgeDepth (2 * d) (by omega)
      have hs1 := hEdgeDepth (2 * d + 1) (by omega)
      rw [h2dRu, ToomStep.depthDelta_ru] at hs0
      rw [h2d1Su, ToomStep.depthDelta_su] at hs1
      have hIdxEq : (D₁.rtimes gridGraph).depth (ψ.vertices[2 * (d + 1)]'(by omega)).1 =
          (D₁.rtimes gridGraph).depth (ψ.vertices[2 * d + 1 + 1]'(by omega)).1 := by
        congr 2
      refine ⟨h2d2, fun r hr ↦ ?_, by omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hLt | rfl
      · exact hPrev r hLt
      · exact ⟨h2dRu, h2d1Su⟩
  obtain ⟨h2n, hInitSteps, _⟩ := hInit n le_rfl
  have hMulInj : Function.Injective (fun r : ℕ ↦ 2 * r) := by intro r₁ r₂ h; dsimp at h; omega
  have hNLeM : n ≤ ψ.stepCount G bc .ru := by
    have hSub : (Finset.range n).map ⟨(2 * ·), hMulInj⟩ ⊆
        (Finset.range ψ.length).filter (fun k ↦ walkStep G bc ψ.vertices k = .ru) := by
      intro k hk
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hk
      have hrLt := Finset.mem_range.mp hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp; omega), (hInitSteps r hrLt).1⟩
    simpa [ToomCycle.stepCount_def] using Finset.card_le_card hSub
  refine ⟨ψ.stepCount G bc .ru, hNLeM, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hBobBal.1; have := hBobBal.2.1; omega
  · have := hBobBal.1; omega
  · exact hBobBal.1.symm
  · have := hBobBal.1; omega
  · have := hParData.2.2; have := hBobBal.1; have := hBobBal.2.1; omega
  · have := hBobBal.1; omega

/-- **Bob-starts analogue of Lemma `L:step`** (`minmax.tex` L1195): for every $n \ge 1$ and every
Toom cycle $\psi$ in $G'_{2n}(D_1 \rtimes \mathbb{N}^2)$, there exists $m \ge n$ such that
`ru`, `rd`, `lu`, `ld` each occur $m$ times, `su` and `sd` each occur $2m$ times (total length
$8m$), and $\psi$ visits precisely $m + 1$ distinct boundary outcomes. -/
theorem toomCycle_step_counts_rtimes {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁]
    {n : ℕ} (hn : 1 ≤ n)
    (ψ : ToomCycle ((D₁.rtimes gridGraph).truncateGraph' (2 * n))
      (bobCoordRtimes D₁ (2 * n))) :
    ∃ m : ℕ, n ≤ m ∧
      ψ.stepCount ((D₁.rtimes gridGraph).truncateGraph' (2 * n))
        (bobCoordRtimes D₁ (2 * n)) .ru = m ∧
      ψ.stepCount ((D₁.rtimes gridGraph).truncateGraph' (2 * n))
        (bobCoordRtimes D₁ (2 * n)) .rd = m ∧
      ψ.stepCount ((D₁.rtimes gridGraph).truncateGraph' (2 * n))
        (bobCoordRtimes D₁ (2 * n)) .lu = m ∧
      ψ.stepCount ((D₁.rtimes gridGraph).truncateGraph' (2 * n))
        (bobCoordRtimes D₁ (2 * n)) .ld = m ∧
      ψ.stepCount ((D₁.rtimes gridGraph).truncateGraph' (2 * n))
        (bobCoordRtimes D₁ (2 * n)) .su = 2 * m ∧
      ψ.stepCount ((D₁.rtimes gridGraph).truncateGraph' (2 * n))
        (bobCoordRtimes D₁ (2 * n)) .sd = 2 * m ∧
      (ψ.boundarySet ((D₁.rtimes gridGraph).truncateGraph' (2 * n))
        (bobCoordRtimes D₁ (2 * n))).card = m + 1 := by
  rcases n with _ | n'
  · exact absurd hn (by decide)
  · exact rtimes_counts_aux D₁ rfl rfl ψ

end SemidirectStepCounts

end Papers.arxiv_2409_02660
