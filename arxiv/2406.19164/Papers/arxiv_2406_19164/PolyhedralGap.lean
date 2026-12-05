module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Bökler, Markus Chimani, Henning
   Jasper, Mirko H. Wagner, "Exact Minimum Weight Spanners via Column Generation",
   arXiv:2406.19164 (v1), https://arxiv.org/abs/2406.19164v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19164.SubdividedK5

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict Polyhedral Separation Between `(AB)` and `(PB)` on Subdivided `K_5`

Complete formalization of the strict LP-relaxation separation between the arc-based formulation
`(AB)` (even with both unreachable and mandatory variable fixing) and the path-based formulation
`(PB)` on `subdividedK5` at stretch factor `α = 5` and unit weights `w ≡ 1`, under standard Lean
axioms:

1. **Primal `(PB)` lower bound `> 5`** (`subdividedK5_pb_deg2_incident_ge_one`,
   `subdividedK5_pb_chord02_unique_cycle_path`, `subdividedK5_pb_gt_five_primal`): the paper's
   degree-2 and unique-cycle-path contradiction proving `5 < pbObjective`.
2. **Sharp `(PB)` dual certificate `35 / 6`** (`subdividedK5_pb_ge_35_div_6`): an explicit
   `D_5`-invariant dual solution `(σ, π)` showing `35 / 6 ≤ pbObjective` for every fractional
   `(PB)` solution on any terminal set `K ⊇ adjTerminalPairs subdividedK5`.
3. **Repaired `D_5`-symmetric `(AB)` flow achieving `45 / 8`** (`xRep`, `xRep_pbObjective`,
   `subdividedK5_ab_repaired_feasible`): replaces the infeasible `x_chord = 0` assignment of the
   source proof with `xRep = 1 / 2` on `cEdges` and `xRep = 1 / 8` on `chordEdges`, verified
   feasible for `(AB)` with both `IsABUnreachableFixed` and `IsABMandatoryFixed` over any
   terminal set `K ⊆ allTerminalPairs (Fin 10)`.
4. **Headline separation** (`subdividedK5_ab_lp_lt_pb_lp`, `ab_lp_strictly_weaker_than_pb_lp`):
   establishes `sInf S_AB ≤ 45 / 8 < 35 / 6 ≤ sInf S_PB` on `subdividedK5` for both `K = E` and
   `K = \binom{V}{2}`.

## Source correspondence

Formalizes Section 4, Theorem 1 (lines 408–420) of `paper.tex`
(`arXiv:2406.19164v1`).

## Formalization Notes

In `paper.tex` (`arXiv:2406.19164v1`, lines 413–414), the proof of
Theorem 1 sets `x_e = 0` on `E \ C` (total weight `5`), which is infeasible for `(AB)` under
unreachable variable fixing; here we retain the primal proof of `(PB) > 5` and prove the repaired
separation `45 / 8 < 35 / 6` via `xRep`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_19164

open SimpleGraph

/-! ### Common graph-walk helpers and primal `(PB)` lower bound `> 5` -/

section PrimalBound

private lemma walk_const_one_weight {V₀ : Type*} {G : SimpleGraph V₀} :
    ∀ {a b : V₀} (p : G.Walk a b), p.weight (fun _ _ ↦ (1 : ℝ)) = (p.length : ℝ)
  | _, _, .nil => by simp
  | _, _, .cons _ q => by simp [Walk.weight_cons, walk_const_one_weight q]; ring

private lemma walk_edges_map {V₀ : Type*} {G H : SimpleGraph V₀} (f : G →g H) :
    ∀ {a b : V₀} (p : G.Walk a b), (p.map f).edges = p.edges.map (Sym2.map f)
  | _, _, .nil => rfl
  | _, _, .cons _ q => by simp [Walk.map_cons, Walk.edges_cons, walk_edges_map f q]

private lemma isPath_eq_nil_self {V₀ : Type*} {G : SimpleGraph V₀} {u : V₀}
    {p : G.Walk u u} (hp : p.IsPath) : p = Walk.nil := by
  cases p with
  | nil => rfl
  | cons _ q =>
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact absurd q.end_mem_support hnd.1

private lemma sum_pbObjective_const_one {V₀ : Type*} [Fintype V₀] (G : SimpleGraph V₀)
    [DecidableRel G.Adj] (x : Sym2 V₀ → ℝ) :
    pbObjective G (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) x = ∑ e ∈ G.edgeFinset, x e := by
  rw [pbObjective_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ a b => simp

private lemma adj_rot_zero_five (r : Fin 5) :
    subdividedK5.Adj (subK5RotPow r.val 0) (subK5RotPow r.val 5) :=
  (subK5RotPow r.val).map_rel_iff.mpr (by decide)

private lemma adj_rot_five_one (r : Fin 5) :
    subdividedK5.Adj (subK5RotPow r.val 5) (subK5RotPow r.val 1) :=
  (subK5RotPow r.val).map_rel_iff.mpr (by decide)

private lemma deg2_neighbor_cases (r : Fin 5) (z : Fin 10)
    (hz : subdividedK5.Adj (subK5RotPow r.val 5) z) :
    z = subK5RotPow r.val 0 ∨ z = subK5RotPow r.val 1 := by
  rw [subdividedK5_adj, subK5RotPow_apply] at hz
  simp only [subK5RotPow_apply]
  revert r z hz
  decide

private lemma deg2_last_edge_cases (r : Fin 5) {a : Fin 10}
    (p : subdividedK5.Walk a (subK5RotPow r.val 5)) (hne : subK5RotPow r.val 5 ≠ a) :
    s(subK5RotPow r.val 0, subK5RotPow r.val 5) ∈ p.edges.toFinset ∨
      s(subK5RotPow r.val 5, subK5RotPow r.val 1) ∈ p.edges.toFinset := by
  cases hrev : p.reverse with
  | nil => exact absurd (p.reverse.eq_of_length_eq_zero (by rw [hrev]; rfl)).symm hne
  | @cons _ z _ huz q =>
    have hmem : s(subK5RotPow r.val 5, z) ∈ p.edges.toFinset := by
      rw [List.mem_toFinset, ← List.mem_reverse, ← Walk.edges_reverse, hrev]
      simp
    rcases deg2_neighbor_cases r z huz with rfl | rfl
    · exact Or.inl (by simpa [Sym2.eq_swap] using hmem)
    · exact Or.inr hmem

/-- **Degree-2 incident edge sum bound**: in any fractional `(PB)` solution on `subdividedK5` with
unit weights, stretch factor `α = 5`, and terminal set `K ⊇ adjTerminalPairs subdividedK5`, the
two cycle edges incident to each degree-2 vertex sum to at least `1`. -/
theorem subdividedK5_pb_deg2_incident_ge_one {K : Finset (Sym2 (Fin 10))}
    (hEK : adjTerminalPairs subdividedK5 ⊆ K)
    {x : Sym2 (Fin 10) → ℝ} {y : Sym2 (Fin 10) → Finset (Sym2 (Fin 10)) → ℝ}
    (hpb : IsPBFractionalFeasible subdividedK5 (fun _ _ ↦ (1 : ℝ)) 5 K x y) (r : Fin 5) :
    1 ≤ x s(subK5RotPow r.val 0, subK5RotPow r.val 5) +
      x s(subK5RotPow r.val 5, subK5RotPow r.val 1) := by
  let w₁ : Fin 10 → Fin 10 → ℝ := fun _ _ ↦ 1
  let a : Fin 10 := subK5RotPow r.val 0
  let u : Fin 10 := subK5RotPow r.val 5
  let b : Fin 10 := subK5RotPow r.val 1
  let k : Sym2 (Fin 10) := s(a, u)
  have hau_adj : subdividedK5.Adj a u := adj_rot_zero_five r
  have hub_adj : subdividedK5.Adj u b := adj_rot_five_one r
  have hk_mem : k ∈ K := hEK ((mem_adjTerminalPairs subdividedK5 k).mpr
    (mem_edgeFinset.mpr hau_adj))
  have hau_mem : s(a, u) ∈ subdividedK5.edgeFinset := mem_edgeFinset.mpr hau_adj
  have hub_mem : s(u, b) ∈ subdividedK5.edgeFinset := mem_edgeFinset.mpr hub_adj
  have hcover : ∀ P ∈ pbPairPaths subdividedK5 w₁ 5 k, s(a, u) ∈ P ∨ s(u, b) ∈ P := by
    intro P hP
    rw [pbPairPaths_mk subdividedK5 (fun _ _ ↦ rfl) 5 a u, mem_pbPaths_iff] at hP
    obtain ⟨p, _, rfl⟩ := hP
    exact deg2_last_edge_cases r p.val (subdividedK5.ne_of_adj hau_adj.symm)
  let F₁ : Finset (Finset (Sym2 (Fin 10))) :=
    (pbPairPaths subdividedK5 w₁ 5 k).filter (fun P ↦ s(a, u) ∈ P)
  let F₂ : Finset (Finset (Sym2 (Fin 10))) :=
    (pbPairPaths subdividedK5 w₁ 5 k).filter (fun P ↦ s(u, b) ∈ P)
  have hsub : pbPairPaths subdividedK5 w₁ 5 k ⊆ F₁ ∪ F₂ := by
    intro P hP
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hcover P hP with h1 | h2
    · exact Or.inl ⟨hP, h1⟩
    · exact Or.inr ⟨hP, h2⟩
  have hle_union :
      ∑ P ∈ pbPairPaths subdividedK5 w₁ 5 k, y k P ≤ ∑ P ∈ F₁ ∪ F₂, y k P :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun P hP _ ↦ by
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hP
      rcases hP with ⟨hP', _⟩ | ⟨hP', _⟩ <;> exact (hpb.2.1 k hk_mem P hP').1
  have hunion_le : ∑ P ∈ F₁ ∪ F₂, y k P ≤ ∑ P ∈ F₁, y k P + ∑ P ∈ F₂, y k P := by
    have hnonneg : 0 ≤ ∑ P ∈ F₁ ∩ F₂, y k P := Finset.sum_nonneg fun P hP ↦
      (hpb.2.1 k hk_mem P (Finset.mem_filter.mp (Finset.mem_inter.mp hP).1).1).1
    linarith [Finset.sum_union_inter (s₁ := F₁) (s₂ := F₂) (f := fun P ↦ y k P)]
  have h1 : 1 ≤ ∑ P ∈ pbPairPaths subdividedK5 w₁ 5 k, y k P := hpb.2.2.1 k hk_mem
  have hx1 : ∑ P ∈ F₁, y k P ≤ x s(a, u) := hpb.2.2.2 k hk_mem s(a, u) hau_mem
  have hx2 : ∑ P ∈ F₂, y k P ≤ x s(u, b) := hpb.2.2.2 k hk_mem s(u, b) hub_mem
  linarith

private def cNbPair : Fin 10 → Fin 10 × Fin 10
  | 0 => (5, 9) | 5 => (0, 1) | 1 => (5, 6) | 6 => (1, 2) | 2 => (6, 7)
  | 7 => (2, 3) | 3 => (7, 8) | 8 => (3, 4) | 4 => (8, 9) | 9 => (4, 0)

private lemma mem_cEdges_iff_nb (u v : Fin 10) :
    s(u, v) ∈ cEdges ↔ v = (cNbPair u).1 ∨ v = (cNbPair u).2 := by
  revert u v
  decide

private lemma cEdges_step_other {u prev v : Fin 10} (hc : s(u, v) ∈ cEdges) (hne : v ≠ prev)
    (hprev : prev = (cNbPair u).1 ∨ prev = (cNbPair u).2) :
    v = if prev = (cNbPair u).1 then (cNbPair u).2 else (cNbPair u).1 := by
  rw [mem_cEdges_iff_nb] at hc
  split_ifs with h
  · subst h
    exact hc.resolve_left hne
  · have hp : prev = (cNbPair u).2 := hprev.resolve_left h
    subst hp
    exact hc.resolve_right hne

private lemma walk_step_mem_cEdges {a b c : Fin 10} {hadj : subdividedK5.Adj a b}
    {q : subdividedK5.Walk b c} (hc : (Walk.cons hadj q).edges.toFinset ⊆ cEdges) :
    s(a, b) ∈ cEdges ∧ q.edges.toFinset ⊆ cEdges := by
  refine ⟨hc (by simp), fun e he ↦ hc ?_⟩
  simp only [Walk.edges_cons, List.toFinset_cons, Finset.mem_insert]
  exact Or.inr he

private lemma path_cons_not_mem {V₀ : Type*} {G : SimpleGraph V₀} {a b c : V₀}
    {hadj : G.Adj a b} {q : G.Walk b c} (hp : (Walk.cons hadj q).IsPath) :
    a ∉ q.support := by
  have hnd := hp.support_nodup
  rw [Walk.support_cons, List.nodup_cons] at hnd
  exact hnd.1

private lemma mem_cons_support_snd {V₀ : Type*} {G : SimpleGraph V₀} {a b c : V₀}
    {h : G.Adj a b} {q : G.Walk b c} : b ∈ (Walk.cons h q).support := by
  simp

private lemma eq_nil_of_path_to_start {V₀ : Type*} {G : SimpleGraph V₀} {a : V₀}
    {q : G.Walk a a} (hq : q.IsPath) : q = Walk.nil := isPath_eq_nil_self hq

/-- **Unique cycle path for chord `{0, 2}`**: the unique stretch-`5` simple path in
`subdividedK5` between `0` and `2` using only edges of the subdivided 10-cycle `cEdges` is the
4-edge path `0–5–1–6–2`. -/
theorem subdividedK5_pb_chord02_unique_cycle_path {P : Finset (Sym2 (Fin 10))}
    (hP : P ∈ pbPairPaths subdividedK5 (fun _ _ ↦ (1 : ℝ)) 5 s(0, 2))
    (hC : P ⊆ cEdges) :
    P = {s(0, 5), s(5, 1), s(1, 6), s(6, 2)} := by
  rw [pbPairPaths_mk subdividedK5 (fun _ _ ↦ rfl) 5 0 2, mem_pbPaths_iff] at hP
  obtain ⟨⟨p, hp_path⟩, hp_wt, rfl⟩ := hP
  have hd02 : subdividedK5.weightedDist (fun _ _ ↦ (1 : ℝ)) 0 2 = 1 := by
    rw [subdividedK5_weightedDist_eq]
    have h02 : subdividedK5Dist 0 2 = 1 := by decide
    simp [h02]
  rw [walk_const_one_weight, hd02, mul_one] at hp_wt
  have hp_len : p.length ≤ 5 := by exact_mod_cast hp_wt
  cases p with
  | @cons _ v₁ _ h01 q₁ =>
    have hp₁ := hp_path.of_cons
    have hv₁ := walk_step_mem_cEdges hC
    have h0_not : (0 : Fin 10) ∉ q₁.support := path_cons_not_mem hp_path
    have hv₁_cases : v₁ = 5 ∨ v₁ = 9 := (mem_cEdges_iff_nb 0 v₁).mp hv₁.1
    rcases hv₁_cases with rfl | rfl
    · cases q₁ with
      | @cons _ v₂ _ h52 q₂ =>
        have hp₂ := hp₁.of_cons
        have hv₂ := walk_step_mem_cEdges hv₁.2
        have hv₂_eq : v₂ = 1 := cEdges_step_other hv₂.1
          (fun h ↦ by subst h; exact h0_not mem_cons_support_snd)
          (Or.inl rfl)
        subst hv₂_eq
        have h5_not : (5 : Fin 10) ∉ q₂.support := path_cons_not_mem hp₁
        cases q₂ with
        | @cons _ v₃ _ h13 q₃ =>
          have hp₃ := hp₂.of_cons
          have hv₃ := walk_step_mem_cEdges hv₂.2
          have hv₃_eq : v₃ = 6 := cEdges_step_other hv₃.1
            (fun h ↦ by subst h; exact h5_not mem_cons_support_snd)
            (Or.inl rfl)
          subst hv₃_eq
          have h1_not : (1 : Fin 10) ∉ q₃.support := path_cons_not_mem hp₂
          cases q₃ with
          | @cons _ v₄ _ h64 q₄ =>
            have hp₄ := hp₃.of_cons
            have hv₄ := walk_step_mem_cEdges hv₃.2
            have hv₄_eq : v₄ = 2 := cEdges_step_other hv₄.1
              (fun h ↦ by subst h; exact h1_not mem_cons_support_snd)
              (Or.inl rfl)
            subst hv₄_eq
            have hnil := eq_nil_of_path_to_start hp₄
            subst hnil
            simp [Finset.insert_comm]
    · cases q₁ with
      | @cons _ v₂ _ h92 q₂ =>
        have hp₂ := hp₁.of_cons
        have hv₂ := walk_step_mem_cEdges hv₁.2
        have hv₂_eq : v₂ = 4 := cEdges_step_other hv₂.1
          (fun h ↦ by subst h; exact h0_not mem_cons_support_snd)
          (Or.inr rfl)
        subst hv₂_eq
        have h9_not : (9 : Fin 10) ∉ q₂.support := path_cons_not_mem hp₁
        cases q₂ with
        | @cons _ v₃ _ h43 q₃ =>
          have hp₃ := hp₂.of_cons
          have hv₃ := walk_step_mem_cEdges hv₂.2
          have hv₃_eq : v₃ = 8 := cEdges_step_other hv₃.1
            (fun h ↦ by subst h; exact h9_not mem_cons_support_snd)
            (Or.inr rfl)
          subst hv₃_eq
          have h4_not : (4 : Fin 10) ∉ q₃.support := path_cons_not_mem hp₂
          cases q₃ with
          | @cons _ v₄ _ h84 q₄ =>
            have hp₄ := hp₃.of_cons
            have hv₄ := walk_step_mem_cEdges hv₃.2
            have hv₄_eq : v₄ = 3 := cEdges_step_other hv₄.1
              (fun h ↦ by subst h; exact h4_not mem_cons_support_snd)
              (Or.inr rfl)
            subst hv₄_eq
            have h8_not : (8 : Fin 10) ∉ q₄.support := path_cons_not_mem hp₃
            cases q₄ with
            | @cons _ v₅ _ h35 q₅ =>
              have hv₅ := walk_step_mem_cEdges hv₄.2
              have hv₅_eq : v₅ = 7 := cEdges_step_other hv₅.1
                (fun h ↦ by subst h; exact h8_not mem_cons_support_snd)
                (Or.inr rfl)
              subst hv₅_eq
              have hq₅_len : q₅.length = 0 := by simp [Walk.length_cons] at hp_len; omega
              have h72 : (7 : Fin 10) = 2 := q₅.eq_of_length_eq_zero hq₅_len
              contradiction

private lemma cEdges_sum_eq_rot_pairs (x : Sym2 (Fin 10) → ℝ) :
    ∑ e ∈ cEdges, x e =
      ∑ r : Fin 5, (x s(subK5RotPow r.val 0, subK5RotPow r.val 5) +
        x s(subK5RotPow r.val 5, subK5RotPow r.val 1)) := by
  simp only [subK5RotPow_apply]
  have h1 : (subK5RotFun^[0]) 0 = 0 := by decide
  have h2 : (subK5RotFun^[0]) 5 = 5 := by decide
  have h3 : (subK5RotFun^[0]) 1 = 1 := by decide
  have h4 : (subK5RotFun^[1]) 0 = 1 := by decide
  have h5 : (subK5RotFun^[1]) 5 = 6 := by decide
  have h6 : (subK5RotFun^[1]) 1 = 2 := by decide
  have h7 : (subK5RotFun^[2]) 0 = 2 := by decide
  have h8 : (subK5RotFun^[2]) 5 = 7 := by decide
  have h9 : (subK5RotFun^[2]) 1 = 3 := by decide
  have h10 : (subK5RotFun^[3]) 0 = 3 := by decide
  have h11 : (subK5RotFun^[3]) 5 = 8 := by decide
  have h12 : (subK5RotFun^[3]) 1 = 4 := by decide
  have h13 : (subK5RotFun^[4]) 0 = 4 := by decide
  have h14 : (subK5RotFun^[4]) 5 = 9 := by decide
  have h15 : (subK5RotFun^[4]) 1 = 0 := by decide
  rw [Fin.sum_univ_five]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13, h14, h15]
  rw [cEdges_def]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  have hswap : s((9 : Fin 10), (0 : Fin 10)) = s(0, 9) := Sym2.eq_swap
  rw [hswap]
  ring

/-- **Primal strict bound `5 < pbObjective`**: every fractional `(PB)` solution on `subdividedK5`
with unit weights, stretch factor `α = 5`, and terminal set `K ⊇ adjTerminalPairs subdividedK5`
has objective value strictly greater than `5`. -/
theorem subdividedK5_pb_gt_five_primal {K : Finset (Sym2 (Fin 10))}
    (hEK : adjTerminalPairs subdividedK5 ⊆ K)
    {x : Sym2 (Fin 10) → ℝ} {y : Sym2 (Fin 10) → Finset (Sym2 (Fin 10)) → ℝ}
    (hpb : IsPBFractionalFeasible subdividedK5 (fun _ _ ↦ (1 : ℝ)) 5 K x y) :
    5 < pbObjective subdividedK5 (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) x := by
  by_contra hle
  push Not at hle
  let w₁ : Fin 10 → Fin 10 → ℝ := fun _ _ ↦ 1
  have hobj_split :
      pbObjective subdividedK5 w₁ (fun _ _ ↦ rfl) x =
        ∑ e ∈ cEdges, x e + ∑ e ∈ chordEdges, x e := by
    rw [sum_pbObjective_const_one, subdividedK5_edgeFinset_eq,
      Finset.sum_union disjoint_cEdges_chordEdges]
  have hpair_ge : ∀ r : Fin 5,
      1 ≤ x s(subK5RotPow r.val 0, subK5RotPow r.val 5) +
        x s(subK5RotPow r.val 5, subK5RotPow r.val 1) :=
    fun r ↦ subdividedK5_pb_deg2_incident_ge_one hEK hpb r
  have hC_ge : 5 ≤ ∑ e ∈ cEdges, x e := by
    rw [cEdges_sum_eq_rot_pairs]
    calc (5 : ℝ) = ∑ _ : Fin 5, (1 : ℝ) := by simp
      _ ≤ ∑ r : Fin 5, (x s(subK5RotPow r.val 0, subK5RotPow r.val 5) +
            x s(subK5RotPow r.val 5, subK5RotPow r.val 1)) :=
          Finset.sum_le_sum fun r _ ↦ hpair_ge r
  have hch_nonneg : ∀ e ∈ chordEdges, 0 ≤ x e := fun e he ↦
    (hpb.1 e (subdividedK5_edgeFinset_eq ▸ Finset.mem_union_right cEdges he)).1
  have hch_sum_nonneg : 0 ≤ ∑ e ∈ chordEdges, x e := Finset.sum_nonneg hch_nonneg
  have hch_sum_zero : ∑ e ∈ chordEdges, x e = 0 := by linarith
  have hch_zero : ∀ e ∈ chordEdges, x e = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hch_nonneg).mp hch_sum_zero
  have hC_eq : ∑ e ∈ cEdges, x e = 5 := by linarith
  have h05_sum_eq : x s(0, 5) + x s(5, 1) = 1 := by
    have hrest :
        ∑ r ∈ (Finset.univ : Finset (Fin 5)).erase 0, (1 : ℝ) ≤
          ∑ r ∈ (Finset.univ : Finset (Fin 5)).erase 0,
            (x s(subK5RotPow r.val 0, subK5RotPow r.val 5) +
              x s(subK5RotPow r.val 5, subK5RotPow r.val 1)) :=
      Finset.sum_le_sum fun r _ ↦ hpair_ge r
    have hcard : ((Finset.univ : Finset (Fin 5)).erase 0).card = 4 := by decide
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one] at hrest
    norm_cast at hrest
    rw [cEdges_sum_eq_rot_pairs,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 5))] at hC_eq
    have h0_eq0 : subK5RotPow (0 : Fin 5).val 0 = 0 := by simp [subK5RotPow_apply]
    have h0_eq5 : subK5RotPow (0 : Fin 5).val 5 = 5 := by simp [subK5RotPow_apply]
    have h0_eq1 : subK5RotPow (0 : Fin 5).val 1 = 1 := by simp [subK5RotPow_apply]
    rw [h0_eq0, h0_eq5, h0_eq1] at hC_eq
    have hp0 := hpair_ge 0
    rw [h0_eq0, h0_eq5, h0_eq1] at hp0
    linarith [hrest, hC_eq, hp0]
  let k : Sym2 (Fin 10) := s(0, 2)
  let P₀ : Finset (Sym2 (Fin 10)) := {s(0, 5), s(5, 1), s(1, 6), s(6, 2)}
  have hk_adj : subdividedK5.Adj 0 2 := by decide
  have hk_mem : k ∈ K :=
    hEK ((mem_adjTerminalPairs subdividedK5 k).mpr (mem_edgeFinset.mpr hk_adj))
  have hy_other_zero : ∀ P ∈ pbPairPaths subdividedK5 w₁ 5 k, P ≠ P₀ → y k P = 0 := by
    intro P hP hne
    have hnotC : ¬ P ⊆ cEdges := fun hsub ↦
      hne (subdividedK5_pb_chord02_unique_cycle_path hP hsub)
    rw [Finset.not_subset] at hnotC
    obtain ⟨e, heP, henotC⟩ := hnotC
    have heG : e ∈ subdividedK5.edgeFinset := pbPairPaths_subset_edgeFinset subdividedK5 hP heP
    have heCh : e ∈ chordEdges := by
      rw [subdividedK5_edgeFinset_eq, Finset.mem_union] at heG
      exact heG.resolve_left henotC
    exact pb_branch_zero_edge_forces_path_zero subdividedK5 hpb heG (hch_zero e heCh)
      hk_mem hP heP
  have hP₀_mem : P₀ ∈ pbPairPaths subdividedK5 w₁ 5 k := by
    by_contra hnot
    have h0 : ∑ P ∈ pbPairPaths subdividedK5 w₁ 5 k, y k P = 0 :=
      Finset.sum_eq_zero fun P hP ↦ hy_other_zero P hP (fun h ↦ hnot (h ▸ hP))
    linarith [hpb.2.2.1 k hk_mem]
  have hyP₀_ge : 1 ≤ y k P₀ := by
    have hsum_eq : ∑ P ∈ pbPairPaths subdividedK5 w₁ 5 k, y k P = y k P₀ := by
      rw [Finset.sum_eq_single_of_mem P₀ hP₀_mem]
      intro P hP hne
      exact hy_other_zero P hP hne
    linarith [hpb.2.2.1 k hk_mem]
  have hyP₀_le_05 : y k P₀ ≤ x s(0, 5) := by
    have hs : y k P₀ ≤ ∑ P ∈ (pbPairPaths subdividedK5 w₁ 5 k).filter (fun P ↦ s(0, 5) ∈ P),
        y k P :=
      Finset.single_le_sum (fun Q hQ ↦ (hpb.2.1 k hk_mem Q (Finset.mem_filter.mp hQ).1).1)
        (Finset.mem_filter.mpr ⟨hP₀_mem, by simp [P₀]⟩)
    exact hs.trans (hpb.2.2.2 k hk_mem s(0, 5)
      (subdividedK5_edgeFinset_eq ▸ Finset.mem_union_left chordEdges (by decide)))
  have hyP₀_le_51 : y k P₀ ≤ x s(5, 1) := by
    have hs : y k P₀ ≤ ∑ P ∈ (pbPairPaths subdividedK5 w₁ 5 k).filter (fun P ↦ s(5, 1) ∈ P),
        y k P :=
      Finset.single_le_sum (fun Q hQ ↦ (hpb.2.1 k hk_mem Q (Finset.mem_filter.mp hQ).1).1)
        (Finset.mem_filter.mpr ⟨hP₀_mem, by simp [P₀]⟩)
    exact hs.trans (hpb.2.2.2 k hk_mem s(5, 1)
      (subdividedK5_edgeFinset_eq ▸ Finset.mem_union_left chordEdges (by decide)))
  linarith

end PrimalBound

/-! ### Sharp `(PB)` dual certificate achieving `35 / 6` -/

section DualCertificate

private def subK5D5Fun (refl : Bool) (r : Fin 5) (u : Fin 10) : Fin 10 :=
  if refl then (subK5RotFun^[r.val]) (subK5ReflFun u) else (subK5RotFun^[r.val]) u

private def subK5D5InvFun (refl : Bool) (r : Fin 5) (u : Fin 10) : Fin 10 :=
  if refl then subK5ReflFun ((subK5RotFun^[4 * r.val]) u) else (subK5RotFun^[4 * r.val]) u

private lemma subK5D5_symm_apply (refl : Bool) (r : Fin 5) (u : Fin 10) :
    (subK5D5 refl r).symm u = subK5D5InvFun refl r u := by
  apply (subK5D5 refl r).injective
  rw [RelIso.apply_symm_apply, subK5D5_apply]
  revert refl r u
  decide

private lemma sym2_map_subK5D5_eq (refl : Bool) (r : Fin 5) (e : Sym2 (Fin 10)) :
    Sym2.map (subK5D5 refl r) e = Sym2.map (subK5D5Fun refl r) e := by
  induction e using Sym2.ind with | _ a b => simp [subK5D5_apply, subK5D5Fun]

private lemma sym2_map_subK5D5_symm_eq (refl : Bool) (r : Fin 5) (e : Sym2 (Fin 10)) :
    Sym2.map (subK5D5 refl r).symm e = Sym2.map (subK5D5InvFun refl r) e := by
  induction e using Sym2.ind with | _ a b => simp [subK5D5_symm_apply]

private def piBaseNum (e : Sym2 (Fin 10)) : ℕ :=
  if e = s(0, 5) then 7
  else if e = s(5, 1) then 5
  else if e = s(0, 2) ∨ e = s(0, 3) ∨ e = s(1, 4) then 2
  else 0

private noncomputable def piBase (e : Sym2 (Fin 10)) : ℝ :=
  (piBaseNum e : ℝ) / 12

private lemma piBase_nonneg (e : Sym2 (Fin 10)) : 0 ≤ piBase e := by
  unfold piBase; positivity

private lemma sum_piBaseNum_d5 :
    ∀ e ∈ subdividedK5.edgeFinset,
      ∑ refl : Bool, ∑ r : Fin 5, piBaseNum (Sym2.map (subK5D5InvFun refl r) e) = 12 := by
  decide

private lemma cEdges_exists_d5 :
    ∀ k ∈ cEdges, ∃ refl : Bool, ∃ r : Fin 5, Sym2.map (subK5D5Fun refl r) s(0, 5) = k := by
  decide

private lemma cEdges_unique_d5 :
    ∀ refl₁ refl₂ : Bool, ∀ r₁ r₂ : Fin 5,
      Sym2.map (subK5D5Fun refl₁ r₁) s(0, 5) = Sym2.map (subK5D5Fun refl₂ r₂) s(0, 5) →
        refl₁ = refl₂ ∧ r₁ = r₂ := by
  decide

private lemma chord_4_1_no_common_nb :
    ∀ w : Fin 10, ¬ (subdividedK5Adj 4 w = true ∧ subdividedK5Adj w 1 = true) := by
  decide

private lemma nb_zero_cases (z : Fin 10) (hz : subdividedK5.Adj 0 z) :
    z = 5 ∨ z = 2 ∨ z = 3 ∨ z = 9 := by
  rw [subdividedK5_adj] at hz; revert z hz; decide

private lemma nb_five_cases (z : Fin 10) (hz : subdividedK5.Adj 5 z) :
    z = 0 ∨ z = 1 := by
  rw [subdividedK5_adj] at hz; revert z hz; decide

private lemma nb_nine_cases (z : Fin 10) (hz : subdividedK5.Adj 9 z) :
    z = 0 ∨ z = 4 := by
  rw [subdividedK5_adj] at hz; revert z hz; decide

private lemma walk_last_edge_51 {z : Fin 10} {hadj : subdividedK5.Adj 0 z}
    {q : subdividedK5.Walk z 5} (hp : (Walk.cons hadj q).IsPath) (hz : z ≠ 5) :
    s(5, 1) ∈ (Walk.cons hadj q).edges.toFinset := by
  have hr : (Walk.cons hadj q).reverse.IsPath := hp.reverse
  cases hrev : (Walk.cons hadj q).reverse with
  | @cons _ w _ h5w q' =>
    have hw_cases : w = 0 ∨ w = 1 := nb_five_cases w h5w
    rcases hw_cases with rfl | rfl
    · have hq'_nil : q' = Walk.nil := by
        rw [hrev] at hr
        exact isPath_eq_nil_self hr.of_cons
      have hlen1 : (Walk.cons hadj q).length = 1 := by
        rw [← Walk.length_reverse, hrev, hq'_nil]
        rfl
      have hq_len : q.length = 0 := by
        rw [Walk.length_cons] at hlen1
        exact Nat.succ_inj.mp hlen1
      exact absurd (q.eq_of_length_eq_zero hq_len) hz
    · rw [List.mem_toFinset, ← List.mem_reverse, ← Walk.edges_reverse, hrev]
      simp

private lemma base_path_piBase_ge {P : Finset (Sym2 (Fin 10))}
    (hP : P ∈ pbPairPaths subdividedK5 (fun _ _ ↦ (1 : ℝ)) 5 s(0, 5)) :
    7 / 12 ≤ ∑ e ∈ P, piBase e := by
  rw [pbPairPaths_mk subdividedK5 (fun _ _ ↦ rfl) 5 0 5, mem_pbPaths_iff] at hP
  obtain ⟨⟨p, hp_path⟩, hp_wt, rfl⟩ := hP
  have hd05 : subdividedK5.weightedDist (fun _ _ ↦ (1 : ℝ)) 0 5 = 1 := by
    rw [subdividedK5_weightedDist_eq]
    have h05 : subdividedK5Dist 0 5 = 1 := by decide
    simp [h05]
  rw [walk_const_one_weight, hd05, mul_one] at hp_wt
  have hp_len : p.length ≤ 5 := by exact_mod_cast hp_wt
  cases p with
  | @cons _ z _ h0z q =>
    have h0_not : (0 : Fin 10) ∉ q.support := path_cons_not_mem hp_path
    have hq_path := hp_path.of_cons
    rcases nb_zero_cases z h0z with rfl | rfl | rfl | rfl
    · have hmem : s(0, 5) ∈ (Walk.cons h0z q).edges.toFinset := by simp
      have hle := Finset.single_le_sum (fun e _ ↦ piBase_nonneg e) hmem
      have hval : piBase s(0, 5) = 7 / 12 := by norm_num [piBase, piBaseNum]
      linarith
    · have hs1 : s(0, 2) ∈ (Walk.cons h0z q).edges.toFinset := by simp
      have hs2 : s(5, 1) ∈ (Walk.cons h0z q).edges.toFinset :=
        walk_last_edge_51 hp_path (by decide)
      have hsub : ({s(0, 2), s(5, 1)} : Finset (Sym2 (Fin 10))) ⊆
          (Walk.cons h0z q).edges.toFinset := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ piBase_nonneg e
      rw [Finset.sum_pair (by decide)] at hle
      have hv1 : piBase s(0, 2) = 1 / 6 := by norm_num [piBase, piBaseNum]
      have hv2 : piBase s(5, 1) = 5 / 12 := by norm_num [piBase, piBaseNum]
      linarith
    · have hs1 : s(0, 3) ∈ (Walk.cons h0z q).edges.toFinset := by simp
      have hs2 : s(5, 1) ∈ (Walk.cons h0z q).edges.toFinset :=
        walk_last_edge_51 hp_path (by decide)
      have hsub : ({s(0, 3), s(5, 1)} : Finset (Sym2 (Fin 10))) ⊆
          (Walk.cons h0z q).edges.toFinset := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ piBase_nonneg e
      rw [Finset.sum_pair (by decide)] at hle
      have hv1 : piBase s(0, 3) = 1 / 6 := by norm_num [piBase, piBaseNum]
      have hv2 : piBase s(5, 1) = 5 / 12 := by norm_num [piBase, piBaseNum]
      linarith
    · cases q with
      | @cons _ u _ h9u q₁ =>
        have h9_not : (9 : Fin 10) ∉ q₁.support := path_cons_not_mem hq_path
        have hq₁_path := hq_path.of_cons
        have hu_eq : u = 4 := (nb_nine_cases u h9u).resolve_left
          fun h ↦ by subst h; exact h0_not mem_cons_support_snd
        subst hu_eq
        have h0_not₁ : (0 : Fin 10) ∉ q₁.support := fun h ↦ h0_not (by simp [h])
        cases q₁ with
        | @cons _ x _ h4x q₂ =>
          have h0_not₂ : (0 : Fin 10) ∉ q₂.support := fun h ↦ h0_not₁ (by simp [h])
          cases q₂ with
          | nil => exact absurd h4x (by decide)
          | @cons _ y _ hxy q₃ =>
            have h0_not₃ : (0 : Fin 10) ∉ q₃.support := fun h ↦ h0_not₂ (by simp [h])
            cases q₃ with
            | nil =>
              have hx_eq : x = 1 := (nb_five_cases x hxy.symm).resolve_left
                fun h ↦ by
                  subst h
                  exact h0_not₂ (Walk.start_mem_support (Walk.cons hxy Walk.nil))
              subst hx_eq
              have hs1 : s(1, 4) ∈ (Walk.cons h0z (Walk.cons h9u
                  (Walk.cons h4x (Walk.cons hxy Walk.nil)))).edges.toFinset := by
                simp [Sym2.eq_swap]
              have hs2 : s(5, 1) ∈ (Walk.cons h0z (Walk.cons h9u
                  (Walk.cons h4x (Walk.cons hxy Walk.nil)))).edges.toFinset := by
                simp [Sym2.eq_swap]
              have hsub : ({s(1, 4), s(5, 1)} : Finset (Sym2 (Fin 10))) ⊆
                  (Walk.cons h0z (Walk.cons h9u
                    (Walk.cons h4x (Walk.cons hxy Walk.nil)))).edges.toFinset := by
                intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
                rcases he with rfl | rfl <;> assumption
              have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ piBase_nonneg e
              rw [Finset.sum_pair (by decide)] at hle
              have hv1 : piBase s(1, 4) = 1 / 6 := by norm_num [piBase, piBaseNum]
              have hv2 : piBase s(5, 1) = 5 / 12 := by norm_num [piBase, piBaseNum]
              linarith
            | @cons _ z' _ hyz q₄ =>
              have hq₄_len : q₄.length = 0 := by simp [Walk.length_cons] at hp_len; omega
              have hz'_eq : z' = 5 := q₄.eq_of_length_eq_zero hq₄_len
              subst hz'_eq
              have hy_eq : y = 1 := (nb_five_cases y hyz.symm).resolve_left
                fun h ↦ by subst h; exact h0_not₃ (Walk.start_mem_support (Walk.cons hyz q₄))
              subst hy_eq
              exact absurd ⟨(subdividedK5_adj 4 x).mp h4x, (subdividedK5_adj x 1).mp hxy⟩
                (chord_4_1_no_common_nb x)

private lemma sym2_map_iso_inj (φ : subdividedK5 ≃g subdividedK5) :
    Function.Injective (Sym2.map φ) := by
  intro e₁ e₂ heq
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at heq ⊢
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨φ.injective h1, φ.injective h2⟩
      · exact Or.inr ⟨φ.injective h1, φ.injective h2⟩

private lemma pullback_path_mem_base {refl : Bool} {r : Fin 5} {P : Finset (Sym2 (Fin 10))}
    (hP : P ∈ pbPairPaths subdividedK5 (fun _ _ ↦ (1 : ℝ)) 5
      (Sym2.map (subK5D5 refl r) s(0, 5))) :
    P.image (Sym2.map (subK5D5 refl r).symm) ∈
      pbPairPaths subdividedK5 (fun _ _ ↦ (1 : ℝ)) 5 s(0, 5) := by
  let φ := subK5D5 refl r
  have hkeq : Sym2.map φ s(0, 5) = s(φ 0, φ 5) := Sym2.map_mk _ _ _
  rw [hkeq, pbPairPaths_mk subdividedK5 (fun _ _ ↦ rfl) 5 (φ 0) (φ 5), mem_pbPaths_iff] at hP
  obtain ⟨⟨p, hp_path⟩, hp_wt, rfl⟩ := hP
  let q : subdividedK5.Walk 0 5 :=
    (p.map φ.symm.toHom).copy (φ.symm_apply_apply 0) (φ.symm_apply_apply 5)
  have hq_path : q.IsPath := by
    refine Walk.IsPath.mk' ?_
    rw [Walk.support_copy, Walk.support_map]
    exact hp_path.support_nodup.map φ.symm.injective
  have hadj05 : subdividedK5.Adj 0 5 := by decide
  have hadjφ : subdividedK5.Adj (φ 0) (φ 5) := φ.map_rel_iff.mpr hadj05
  have hd05 : subdividedK5.weightedDist (fun _ _ ↦ (1 : ℝ)) 0 5 = 1 := by
    rw [weightedDist_const_one_eq_dist hadj05.reachable,
      SimpleGraph.dist_eq_one_iff_adj.mpr hadj05, Nat.cast_one]
  have hdφ : subdividedK5.weightedDist (fun _ _ ↦ (1 : ℝ)) (φ 0) (φ 5) = 1 := by
    rw [weightedDist_const_one_eq_dist hadjφ.reachable,
      SimpleGraph.dist_eq_one_iff_adj.mpr hadjφ, Nat.cast_one]
  have hq_wt : q.weight (fun _ _ ↦ (1 : ℝ)) ≤
      5 * subdividedK5.weightedDist (fun _ _ ↦ (1 : ℝ)) 0 5 := by
    rw [walk_const_one_weight, hd05, mul_one]
    rw [walk_const_one_weight, hdφ, mul_one] at hp_wt
    have hqlen : q.length = p.length := by simp [q, Walk.length_copy, Walk.length_map]
    linarith [show (q.length : ℝ) = (p.length : ℝ) by exact_mod_cast hqlen]
  have hq_edges : q.edges.toFinset = p.edges.toFinset.image (Sym2.map φ.symm) := by
    ext e
    simp only [List.mem_toFinset, Finset.mem_image, q, Walk.edges_copy, walk_edges_map,
      List.mem_map]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩
  rw [pbPairPaths_mk subdividedK5 (fun _ _ ↦ rfl) 5 0 5, mem_pbPaths_iff]
  exact ⟨⟨q, hq_path⟩, hq_wt, hq_edges⟩

/-- **Sharp `(PB)` dual lower bound `35 / 6`**: every fractional `(PB)` solution on
`subdividedK5` with unit weights, stretch factor `α = 5`, and terminal set
`K ⊇ adjTerminalPairs subdividedK5` has objective value at least `35 / 6` (witnessed by an
explicit `D_5`-invariant dual solution). -/
theorem subdividedK5_pb_ge_35_div_6 {K : Finset (Sym2 (Fin 10))}
    (hEK : adjTerminalPairs subdividedK5 ⊆ K)
    {x : Sym2 (Fin 10) → ℝ} {y : Sym2 (Fin 10) → Finset (Sym2 (Fin 10)) → ℝ}
    (hpb : IsPBFractionalFeasible subdividedK5 (fun _ _ ↦ (1 : ℝ)) 5 K x y) :
    35 / 6 ≤ pbObjective subdividedK5 (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) x := by
  let w₁ : Fin 10 → Fin 10 → ℝ := fun _ _ ↦ 1
  let σ : Sym2 (Fin 10) → ℝ := fun k ↦ if k ∈ cEdges then 7 / 12 else 0
  let π : Sym2 (Fin 10) → Sym2 (Fin 10) → ℝ := fun k e ↦
    if k ∈ cEdges then
      ∑ refl : Bool, ∑ r : Fin 5,
        (if Sym2.map (subK5D5 refl r) s(0, 5) = k then
          piBase (Sym2.map (subK5D5 refl r).symm e) else 0)
    else 0
  have hC_sub_K : cEdges ⊆ K := fun k hk ↦
    hEK ((mem_adjTerminalPairs subdividedK5 k).mpr
      (subdividedK5_edgeFinset_eq ▸ Finset.mem_union_left chordEdges hk))
  have hdual : IsPBDualFeasible subdividedK5 w₁ (fun _ _ ↦ rfl) 5 K σ π := by
    refine ⟨fun k _ ↦ ?_, fun k _ e _ ↦ ?_, fun e he ↦ ?_, fun k _ P hP ↦ ?_⟩
    · dsimp only [σ]; split_ifs <;> norm_num
    · dsimp only [π]; split_ifs
      · refine Finset.sum_nonneg fun refl _ ↦ Finset.sum_nonneg fun r _ ↦ ?_
        split_ifs
        · exact piBase_nonneg _
        · exact le_rfl
      · exact le_rfl
    · have hsum_c : (∑ k ∈ K, π k e) = ∑ k ∈ cEdges, π k e := by
        rw [← Finset.sum_subset hC_sub_K]
        intro k _ hkC
        dsimp only [π]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hkC
      have hterm_c : ∀ k ∈ cEdges,
          π k e = ∑ refl : Bool, ∑ r : Fin 5,
            if Sym2.map (subK5D5 refl r) s(0, 5) = k then
              piBase (Sym2.map (subK5D5 refl r).symm e) else 0 :=
        fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ absurd hk h
      rw [hsum_c, Finset.sum_congr rfl hterm_c, Finset.sum_comm]
      have hinner1 : ∀ refl : Bool,
          (∑ k ∈ cEdges, ∑ r : Fin 5,
            if Sym2.map (subK5D5 refl r) s(0, 5) = k then
              piBase (Sym2.map (subK5D5 refl r).symm e) else 0) =
          ∑ r : Fin 5, ∑ k ∈ cEdges,
            if Sym2.map (subK5D5 refl r) s(0, 5) = k then
              piBase (Sym2.map (subK5D5 refl r).symm e) else 0 :=
        fun _ ↦ Finset.sum_comm
      rw [Finset.sum_congr rfl fun refl _ ↦ hinner1 refl]
      have hcollapse : ∀ refl : Bool, ∀ r : Fin 5,
          (∑ k ∈ cEdges,
            if Sym2.map (subK5D5 refl r) s(0, 5) = k then
              piBase (Sym2.map (subK5D5 refl r).symm e) else 0) =
          piBase (Sym2.map (subK5D5 refl r).symm e) := by
        intro refl r
        have hmemC : Sym2.map (subK5D5 refl r) s(0, 5) ∈ cEdges :=
          (map_subK5D5_mem_cEdges refl r s(0, 5)).mpr (by decide)
        rw [Finset.sum_eq_single (Sym2.map (subK5D5 refl r) s(0, 5))]
        · simp
        · intro k _ hk_ne; exact ite_eq_right_iff.mpr fun h ↦ absurd h hk_ne.symm
        · intro h; exact absurd hmemC h
      simp_rw [hcollapse, sym2_map_subK5D5_symm_eq, piBase, div_eq_mul_inv, ← Finset.sum_mul,
        ← Nat.cast_sum]
      have h12 := sum_piBaseNum_d5 e he
      rw [h12]
      have hw_e : Sym2.lift ⟨w₁, fun _ _ ↦ rfl⟩ e = 1 := by
        induction e using Sym2.ind with | _ a b => rfl
      rw [hw_e]
      norm_num
    · by_cases hkC : k ∈ cEdges
      · obtain ⟨refl₀, r₀, hr₀⟩ := cEdges_exists_d5 k hkC
        have hr₀' : Sym2.map (subK5D5 refl₀ r₀) s(0, 5) = k := by
          rw [sym2_map_subK5D5_eq]; exact hr₀
        have hπ_val : ∀ e, π k e = piBase (Sym2.map (subK5D5 refl₀ r₀).symm e) := by
          intro e
          dsimp only [π]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hkC h]
          rw [Finset.sum_eq_single refl₀]
          · rw [Finset.sum_eq_single r₀]
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr₀' h]
            · intro r _ hr_ne
              exact ite_eq_right_iff.mpr fun h_eq ↦ by
                rw [sym2_map_subK5D5_eq] at h_eq
                exact absurd ((cEdges_unique_d5 refl₀ refl₀ r r₀ (h_eq.trans hr₀.symm)).2) hr_ne
            · intro h; exact absurd (Finset.mem_univ r₀) h
          · intro refl _ hrefl_ne
            refine Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h_eq ↦ ?_
            rw [sym2_map_subK5D5_eq] at h_eq
            exact absurd ((cEdges_unique_d5 refl refl₀ r r₀ (h_eq.trans hr₀.symm)).1) hrefl_ne
          · intro h; exact absurd (Finset.mem_univ refl₀) h
        have hP' : P.image (Sym2.map (subK5D5 refl₀ r₀).symm) ∈
            pbPairPaths subdividedK5 w₁ 5 s(0, 5) :=
          pullback_path_mem_base (hr₀'.symm ▸ hP)
        have hsum_img : ∑ e ∈ P, π k e =
            ∑ e' ∈ P.image (Sym2.map (subK5D5 refl₀ r₀).symm), piBase e' := by
          rw [Finset.sum_image (fun a _ b _ h ↦ sym2_map_iso_inj (subK5D5 refl₀ r₀).symm h)]
          exact Finset.sum_congr rfl fun e _ ↦ hπ_val e
        dsimp only [σ]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hkC h, hsum_img]
        exact base_path_piBase_ge hP'
      · dsimp only [σ]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkC]
        refine Finset.sum_nonneg fun e _ ↦ ?_
        dsimp only [π]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkC]
  have hobj_dual : pbDualObjective K σ = 35 / 6 := by
    rw [pbDualObjective_def, ← Finset.sum_subset hC_sub_K]
    · have hconst : ∑ k ∈ cEdges, σ k = ∑ _ ∈ cEdges, (7 / 12 : ℝ) :=
        Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ absurd hk h
      rw [hconst, Finset.sum_const, cEdges_card, nsmul_eq_mul]
      norm_num
    · intro k _ hkC
      dsimp only [σ]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hkC
  exact hobj_dual ▸ pb_weak_duality subdividedK5 (fun _ _ ↦ rfl) hpb hdual

end DualCertificate

/-! ### Repaired `D_5`-symmetric `(AB)` flow achieving `45 / 8` -/

section RepairedABFlow

/-- Repaired `D_5`-symmetric edge capacities on `subdividedK5`: `1 / 2` on the 10 cycle edges
`cEdges`, `1 / 8` on the 5 chord edges `chordEdges`, and `0` elsewhere. -/
noncomputable def xRep (e : Sym2 (Fin 10)) : ℝ :=
  if e ∈ cEdges then 1 / 2 else if e ∈ chordEdges then 1 / 8 else 0

/-- Definitional expansion of `xRep`. -/
lemma xRep_def (e : Sym2 (Fin 10)) :
    xRep e = if e ∈ cEdges then 1 / 2 else if e ∈ chordEdges then 1 / 8 else 0 := by
  classical rfl

/-- Evaluation of `xRep` on cycle edges. -/
@[simp]
lemma xRep_of_mem_cEdges {e : Sym2 (Fin 10)} (he : e ∈ cEdges) : xRep e = 1 / 2 := by
  rw [xRep_def, ite_eq_left_iff.mpr fun h ↦ absurd he h]

/-- Evaluation of `xRep` on chord edges. -/
@[simp]
lemma xRep_of_mem_chordEdges {e : Sym2 (Fin 10)} (he : e ∈ chordEdges) : xRep e = 1 / 8 := by
  have hnotC : e ∉ cEdges := Finset.disjoint_right.mp disjoint_cEdges_chordEdges he
  rw [xRep_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnotC,
    ite_eq_left_iff.mpr fun h ↦ absurd he h]

private lemma xRep_bounds (e : Sym2 (Fin 10)) : 0 ≤ xRep e ∧ xRep e ≤ 1 := by
  rw [xRep_def]; split_ifs <;> norm_num

private lemma xRep_d5_invariant (refl : Bool) (r : Fin 5) (a b : Fin 10) :
    xRep s(subK5D5 refl r a, subK5D5 refl r b) = xRep s(a, b) := by
  have hc := map_subK5D5_mem_cEdges refl r s(a, b)
  have hch := map_subK5D5_mem_chordEdges refl r s(a, b)
  simp only [Sym2.map_mk] at hc hch
  by_cases h1 : s(a, b) ∈ cEdges
  · have h1' := hc.mpr h1
    rw [xRep_of_mem_cEdges h1, xRep_of_mem_cEdges h1']
  · have h1' : s(subK5D5 refl r a, subK5D5 refl r b) ∉ cEdges := fun h ↦ h1 (hc.mp h)
    by_cases h2 : s(a, b) ∈ chordEdges
    · have h2' := hch.mpr h2
      rw [xRep_of_mem_chordEdges h2, xRep_of_mem_chordEdges h2']
    · have h2' : s(subK5D5 refl r a, subK5D5 refl r b) ∉ chordEdges := fun h ↦ h2 (hch.mp h)
      rw [xRep_def, xRep_def, ite_eq_right_iff.mpr fun h ↦ absurd h h1',
        ite_eq_right_iff.mpr fun h ↦ absurd h h2',
        ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2]

/-- The objective value of `xRep` on `subdividedK5` with unit weights is `45 / 8`. -/
theorem xRep_pbObjective :
    pbObjective subdividedK5 (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) xRep = 45 / 8 := by
  rw [sum_pbObjective_const_one, subdividedK5_edgeFinset_eq,
    Finset.sum_union disjoint_cEdges_chordEdges]
  have h1 : ∑ e ∈ cEdges, xRep e = ∑ _ ∈ cEdges, (1 / 2 : ℝ) :=
    Finset.sum_congr rfl fun _ he ↦ xRep_of_mem_cEdges he
  have h2 : ∑ e ∈ chordEdges, xRep e = ∑ _ ∈ chordEdges, (1 / 8 : ℝ) :=
    Finset.sum_congr rfl fun _ he ↦ xRep_of_mem_chordEdges he
  rw [h1, h2, Finset.sum_const, Finset.sum_const, cEdges_card, chordEdges_card, nsmul_eq_mul,
    nsmul_eq_mul]
  norm_num

private def isWalkList (u : Fin 10) : List (Fin 10) → Fin 10 → Bool
  | [], v => u == v
  | z :: t, v => subdividedK5Adj u z && isWalkList z t v

private def walkOfList :
    ∀ (u : Fin 10) (t : List (Fin 10)) (v : Fin 10),
      isWalkList u t v = true → subdividedK5.Walk u v
  | u, [], v, h =>
    have huv : u = v := by simpa [isWalkList] using h
    huv ▸ Walk.nil
  | u, z :: t, v, h => by
    simp only [isWalkList, Bool.and_eq_true] at h
    exact Walk.cons ((subdividedK5_adj u z).mpr h.1) (walkOfList z t v h.2)

private lemma walkOfList_support :
    ∀ (u : Fin 10) (t : List (Fin 10)) (v : Fin 10) (h : isWalkList u t v = true),
      (walkOfList u t v h).support = u :: t
  | u, [], v, h => by
    have huv : u = v := by simpa [isWalkList] using h
    subst huv; rfl
  | u, z :: t, v, h => by
    simp only [walkOfList, Walk.support_cons, walkOfList_support z t v _]

private lemma walkOfList_length (u : Fin 10) (t : List (Fin 10)) (v : Fin 10)
    (h : isWalkList u t v = true) :
    (walkOfList u t v h).length = t.length := by
  have hs := congrArg List.length (walkOfList_support u t v h)
  rw [Walk.length_support] at hs
  simp only [List.length_cons] at hs
  omega

private def sym2EdgeInList (e : Sym2 (Fin 10)) : Fin 10 → List (Fin 10) → Bool
  | _, [] => false
  | u, z :: t => decide (s(u, z) = e) || sym2EdgeInList e z t

private lemma mem_walkOfList_edges_iff (e : Sym2 (Fin 10)) :
    ∀ (u : Fin 10) (t : List (Fin 10)) (v : Fin 10) (h : isWalkList u t v = true),
      e ∈ (walkOfList u t v h).edges ↔ sym2EdgeInList e u t = true
  | u, [], v, h => by
    have huv : u = v := by simpa [isWalkList] using h
    subst huv; simp [walkOfList, sym2EdgeInList]
  | u, z :: t, v, h => by
    simp only [walkOfList, Walk.edges_cons, List.mem_cons, sym2EdgeInList, Bool.or_eq_true,
      decide_eq_true_eq]
    rw [mem_walkOfList_edges_iff e z t v _, eq_comm]

private def dirArcInList (i j : Fin 10) : Fin 10 → List (Fin 10) → Bool
  | _, [] => false
  | u, z :: t => (u == i && z == j) || dirArcInList i j z t

private lemma dirEdgeInWalk_walkOfList_iff (i j : Fin 10) :
    ∀ (u : Fin 10) (t : List (Fin 10)) (v : Fin 10) (h : isWalkList u t v = true),
      dirEdgeInWalk i j (walkOfList u t v h) ↔ dirArcInList i j u t = true
  | u, [], v, h => by
    have huv : u = v := by simpa [isWalkList] using h
    subst huv; simp [walkOfList, dirArcInList]
  | u, z :: t, v, h => by
    simp only [walkOfList, dirEdgeInWalk_cons, dirArcInList, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq]
    rw [dirEdgeInWalk_walkOfList_iff i j z t v _]

private def pathOfList (u : Fin 10) (t : List (Fin 10)) (v : Fin 10)
    (hw : isWalkList u t v = true) (hnd : (u :: t).Nodup) : subdividedK5.Path u v :=
  ⟨walkOfList u t v hw, Walk.IsPath.mk' (by rw [walkOfList_support]; exact hnd)⟩

private def xRepNum (e : Sym2 (Fin 10)) : ℕ :=
  if e ∈ cEdges then 4 else if e ∈ chordEdges then 1 else 0

private lemma xRep_eq_num (e : Sym2 (Fin 10)) : xRep e = (xRepNum e : ℝ) / 8 := by
  rw [xRep_def, xRepNum]; split_ifs <;> norm_num

private noncomputable def flowFromListPaths (u v : Fin 10) {m : ℕ} (w : Fin m → ℕ) (denom : ℕ)
    (tails : Fin m → List (Fin 10)) (hw : ∀ t, isWalkList u (tails t) v = true)
    (hnd : ∀ t, (u :: tails t).Nodup) : Fin 10 → Fin 10 → ℝ :=
  fun i j ↦ ∑ t : Fin m, ((w t : ℝ) / denom) *
    walkArcIndicator (pathOfList u (tails t) v (hw t) (hnd t)).val i j

private lemma flowFromListPaths_spec (u v : Fin 10) {m : ℕ} (w : Fin m → ℕ) (denom : ℕ)
    (hdenom : 0 < denom) (tails : Fin m → List (Fin 10))
    (hw : ∀ t, isWalkList u (tails t) v = true) (hnd : ∀ t, (u :: tails t).Nodup)
    (hsum_w : ∑ t : Fin m, w t = denom)
    (hlen : ∑ t : Fin m, w t * (tails t).length ≤ 5 * denom * subdividedK5Dist u v)
    (hcap : ∀ e ∈ subdividedK5.edgeFinset,
      ∑ t : Fin m, (if sym2EdgeInList e u (tails t) then w t else 0) ≤
        (denom * xRepNum e) / 8)
    (harc : ∀ t : Fin m, ∀ i j : Fin 10, dirArcInList i j u (tails t) = true →
      subdividedK5Dist u i + 1 + subdividedK5Dist j v ≤ 5 * subdividedK5Dist u v) :
    let g := flowFromListPaths u v w denom tails hw hnd
    IsABCommodityFlow subdividedK5 (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) 5 xRep u v g ∧
    IsABCommodityUnreachableFixed subdividedK5 (fun _ _ ↦ (1 : ℝ)) 5 u v g := by
  let ps : Fin m → subdividedK5.Path u v := fun t ↦ pathOfList u (tails t) v (hw t) (hnd t)
  let μ : Fin m → ℝ := fun t ↦ (w t : ℝ) / denom
  have hden_pos : (0 : ℝ) < denom := by exact_mod_cast hdenom
  have hμ_nonneg : ∀ t, 0 ≤ μ t := fun t ↦ by positivity
  have hμ_sum : ∑ t : Fin m, μ t = 1 := by
    simp only [μ, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, hsum_w]
    exact mul_inv_cancel₀ hden_pos.ne'
  refine ⟨isABCommodityFlow_convexCombPaths subdividedK5 (fun _ _ ↦ rfl) μ ps hμ_nonneg
      hμ_sum ?_ ?_,
    isABCommodityUnreachableFixed_convexCombPaths μ ps fun t i j hdir ↦ ?_⟩
  · have hsum_len :
        (∑ t : Fin m, μ t * (ps t).val.weight (fun _ _ ↦ (1 : ℝ))) =
          ((∑ t : Fin m, w t * (tails t).length : ℕ) : ℝ) / denom := by
      simp only [μ, ps, pathOfList, walk_const_one_weight, walkOfList_length, div_mul_eq_mul_div,
        Nat.cast_sum, Nat.cast_mul]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hsum_len, subdividedK5_weightedDist_eq, div_le_iff₀ hden_pos]
    have hlen' : ((∑ t : Fin m, w t * (tails t).length : ℕ) : ℝ) ≤
        5 * (denom : ℝ) * (subdividedK5Dist u v : ℝ) := by
      exact_mod_cast hlen
    nlinarith
  · intro e he
    have hfilt :
        (∑ t ∈ Finset.univ.filter (fun t ↦ e ∈ (ps t).val.edges), μ t) =
          ((∑ t : Fin m, if sym2EdgeInList e u (tails t) then w t else 0 : ℕ) : ℝ) / denom := by
      rw [Finset.sum_filter]
      simp only [μ, ps, pathOfList, mem_walkOfList_edges_iff]
      have hite : ∀ t,
          (if sym2EdgeInList e u (tails t) = true then (w t : ℝ) / denom else 0) =
            ((if sym2EdgeInList e u (tails t) = true then w t else 0 : ℕ) : ℝ) *
              (denom : ℝ)⁻¹ :=
        fun t ↦ by split_ifs <;> simp [div_eq_mul_inv]
      simp_rw [hite, ← Finset.sum_mul, ← Nat.cast_sum, div_eq_mul_inv]
    rw [hfilt, xRep_eq_num, div_le_div_iff₀ hden_pos (by norm_num)]
    have hcap' : ((∑ t : Fin m, if sym2EdgeInList e u (tails t) then w t else 0 : ℕ) : ℝ) ≤
        ((denom * xRepNum e / 8 : ℕ) : ℝ) := by exact_mod_cast hcap e he
    have hdiv8 : ((denom * xRepNum e / 8 : ℕ) : ℝ) ≤ (denom : ℝ) * (xRepNum e : ℝ) / 8 := by
      have hnat : (denom * xRepNum e / 8) * 8 ≤ denom * xRepNum e := Nat.div_mul_le_self _ 8
      have hr : (((denom * xRepNum e / 8) * 8 : ℕ) : ℝ) ≤ ((denom * xRepNum e : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hr
      linarith
    linarith
  · rw [subdividedK5_weightedDist_eq, subdividedK5_weightedDist_eq, subdividedK5_weightedDist_eq]
    have hdir' : dirArcInList i j u (tails t) = true :=
      (dirEdgeInWalk_walkOfList_iff i j u (tails t) v (hw t)).mp hdir
    have hnat := harc t i j hdir'
    have hcast : ((subdividedK5Dist u i + 1 + subdividedK5Dist j v : ℕ) : ℝ) ≤
        ((5 * subdividedK5Dist u v : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    exact hcast

private def rep02Tails : Fin 3 → List (Fin 10)
  | 0 => [2]
  | 1 => [5, 1, 6, 2]
  | 2 => [9, 4, 8, 3, 7, 2]

private def rep02Weights : Fin 3 → ℕ
  | 0 => 1 | 1 => 3 | 2 => 4

private lemma rep02_walk_ok : ∀ t : Fin 3, isWalkList 0 (rep02Tails t) 2 = true := by decide
private lemma rep02_nodup : ∀ t : Fin 3, (0 :: rep02Tails t).Nodup := by decide
private lemma rep02_sum_w : ∑ t : Fin 3, rep02Weights t = 8 := by decide
private lemma rep02_len :
    ∑ t : Fin 3, rep02Weights t * (rep02Tails t).length ≤ 5 * 8 * subdividedK5Dist 0 2 := by
  decide
private lemma rep02_cap : ∀ e ∈ subdividedK5.edgeFinset,
    ∑ t : Fin 3, (if sym2EdgeInList e 0 (rep02Tails t) then rep02Weights t else 0) ≤
      (8 * xRepNum e) / 8 := by
  decide
private lemma rep02_arc : ∀ t : Fin 3, ∀ i j : Fin 10,
    dirArcInList i j 0 (rep02Tails t) = true →
      subdividedK5Dist 0 i + 1 + subdividedK5Dist j 2 ≤ 5 * subdividedK5Dist 0 2 := by
  decide

private lemma exists_flow_02 :
    ∃ g, IsABCommodityFlow subdividedK5 (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) 5 xRep 0 2 g ∧
      IsABCommodityUnreachableFixed subdividedK5 (fun _ _ ↦ (1 : ℝ)) 5 0 2 g :=
  ⟨_, flowFromListPaths_spec 0 2 rep02Weights 8 (by omega) rep02Tails rep02_walk_ok rep02_nodup
    rep02_sum_w rep02_len rep02_cap rep02_arc⟩

private def rep05Tails : Fin 5 → List (Fin 10)
  | 0 => [5]
  | 1 => [9, 4, 1, 5]
  | 2 => [9, 4, 2, 6, 1, 5]
  | 3 => [2, 7, 3, 1, 5]
  | 4 => [3, 7, 2, 6, 1, 5]

private def rep05Weights : Fin 5 → ℕ
  | 0 => 4 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1

private lemma rep05_walk_ok : ∀ t : Fin 5, isWalkList 0 (rep05Tails t) 5 = true := by decide
private lemma rep05_nodup : ∀ t : Fin 5, (0 :: rep05Tails t).Nodup := by decide
private lemma rep05_sum_w : ∑ t : Fin 5, rep05Weights t = 8 := by decide
private lemma rep05_len :
    ∑ t : Fin 5, rep05Weights t * (rep05Tails t).length ≤ 5 * 8 * subdividedK5Dist 0 5 := by
  decide
private lemma rep05_cap : ∀ e ∈ subdividedK5.edgeFinset,
    ∑ t : Fin 5, (if sym2EdgeInList e 0 (rep05Tails t) then rep05Weights t else 0) ≤
      (8 * xRepNum e) / 8 := by
  decide
private lemma rep05_arc : ∀ t : Fin 5, ∀ i j : Fin 10,
    dirArcInList i j 0 (rep05Tails t) = true →
      subdividedK5Dist 0 i + 1 + subdividedK5Dist j 5 ≤ 5 * subdividedK5Dist 0 5 := by
  decide

private lemma exists_flow_05 :
    ∃ g, IsABCommodityFlow subdividedK5 (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) 5 xRep 0 5 g ∧
      IsABCommodityUnreachableFixed subdividedK5 (fun _ _ ↦ (1 : ℝ)) 5 0 5 g :=
  ⟨_, flowFromListPaths_spec 0 5 rep05Weights 8 (by omega) rep05Tails rep05_walk_ok rep05_nodup
    rep05_sum_w rep05_len rep05_cap rep05_arc⟩

private def cycOrder : Fin 10 → Fin 10
  | 0 => 0 | 1 => 5 | 2 => 1 | 3 => 6 | 4 => 2
  | 5 => 7 | 6 => 3 | 7 => 8 | 8 => 4 | 9 => 9

private def cycIdx : Fin 10 → Fin 10
  | 0 => 0 | 5 => 1 | 1 => 2 | 6 => 3 | 2 => 4
  | 7 => 5 | 3 => 6 | 8 => 7 | 4 => 8 | 9 => 9

private def cycTailFwdAux (start : Fin 10) : ℕ → List (Fin 10)
  | 0 => []
  | m + 1 =>
    let nxt : Fin 10 := ⟨(start.val + 1) % 10, by omega⟩
    cycOrder nxt :: cycTailFwdAux nxt m

private def cycTailBwdAux (start : Fin 10) : ℕ → List (Fin 10)
  | 0 => []
  | m + 1 =>
    let prv : Fin 10 := ⟨(start.val + 9) % 10, by omega⟩
    cycOrder prv :: cycTailBwdAux prv m

private def nonAdjTails (u v : Fin 10) : Fin 2 → List (Fin 10)
  | 0 => cycTailFwdAux (cycIdx u) (((cycIdx v).val + 10 - (cycIdx u).val) % 10)
  | 1 => cycTailBwdAux (cycIdx u) (((cycIdx u).val + 10 - (cycIdx v).val) % 10)

private lemma nonAdj_walk_ok :
    ∀ u v : Fin 10, u ≠ v → ∀ t : Fin 2, isWalkList u (nonAdjTails u v t) v = true := by
  decide

private lemma nonAdj_nodup :
    ∀ u v : Fin 10, u ≠ v → ∀ t : Fin 2, (u :: nonAdjTails u v t).Nodup := by
  decide

private lemma nonAdj_len_sum :
    ∀ u v : Fin 10, u ≠ v →
      (nonAdjTails u v 0).length + (nonAdjTails u v 1).length = 10 := by
  decide

private lemma nonAdj_cap :
    ∀ u v : Fin 10, u ≠ v → ∀ e ∈ subdividedK5.edgeFinset,
      (if sym2EdgeInList e u (nonAdjTails u v 0) then 1 else 0) +
        (if sym2EdgeInList e u (nonAdjTails u v 1) then 1 else 0) ≤ (2 * xRepNum e) / 8 := by
  decide

private lemma subdividedK5Dist_le_three : ∀ a b : Fin 10, subdividedK5Dist a b ≤ 3 := by decide

private lemma subdividedK5Dist_ge_two_of_nonAdj :
    ∀ u v : Fin 10, u ≠ v → subdividedK5Adj u v = false → 2 ≤ subdividedK5Dist u v := by
  decide

private lemma exists_flow_nonAdj {u v : Fin 10} (hne : u ≠ v) (hnadj : ¬ subdividedK5.Adj u v) :
    ∃ g, IsABCommodityFlow subdividedK5 (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) 5 xRep u v g ∧
      IsABCommodityUnreachableFixed subdividedK5 (fun _ _ ↦ (1 : ℝ)) 5 u v g := by
  have hnadjB : subdividedK5Adj u v = false := by
    rw [subdividedK5_adj, Bool.not_eq_true] at hnadj; exact hnadj
  have hd_ge2 : 2 ≤ subdividedK5Dist u v := subdividedK5Dist_ge_two_of_nonAdj u v hne hnadjB
  refine ⟨_, flowFromListPaths_spec u v (fun _ ↦ 1) 2 (by omega) (nonAdjTails u v)
    (nonAdj_walk_ok u v hne) (nonAdj_nodup u v hne) (by simp) ?_ ?_ ?_⟩
  · have hlen := nonAdj_len_sum u v hne
    simp only [Fin.sum_univ_two, one_mul, hlen]
    omega
  · intro e he
    simpa only [Fin.sum_univ_two] using nonAdj_cap u v hne e he
  · intro _ i j _
    have h1 := subdividedK5Dist_le_three u i
    have h2 := subdividedK5Dist_le_three j v
    omega

private lemma chordEdges_exists_rot :
    ∀ k ∈ chordEdges, ∃ r : Fin 5, Sym2.map (subK5D5Fun false r) s(0, 2) = k := by
  decide

/-- **Repaired `(AB)` feasibility on `subdividedK5`**: for any terminal set
`K ⊆ allTerminalPairs (Fin 10)`, the `D_5`-symmetric capacity assignment `xRep` (with objective
`45 / 8`) admits a fractional `(AB)` flow `f` satisfying both `IsABUnreachableFixed` and
`IsABMandatoryFixed` at stretch factor `α = 5`. -/
theorem subdividedK5_ab_repaired_feasible {K : Finset (Sym2 (Fin 10))}
    (hK : K ⊆ allTerminalPairs (Fin 10)) :
    ∃ f : Sym2 (Fin 10) → Fin 10 → Fin 10 → ℝ,
      IsABFractionalFeasible subdividedK5 (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) 5 K xRep f ∧
      IsABUnreachableFixed subdividedK5 (fun _ _ ↦ (1 : ℝ)) 5 K f ∧
      IsABMandatoryFixed subdividedK5 (fun _ _ ↦ (1 : ℝ)) 5 K xRep f := by
  classical
  let w₁ : Fin 10 → Fin 10 → ℝ := fun _ _ ↦ 1
  let orient : Sym2 (Fin 10) → Fin 10 × Fin 10 := fun k ↦
    if hc : k ∈ cEdges then
      let refl := (cEdges_exists_d5 k hc).choose
      let r := (cEdges_exists_d5 k hc).choose_spec.choose
      (subK5D5 refl r 0, subK5D5 refl r 5)
    else if hch : k ∈ chordEdges then
      let r := (chordEdges_exists_rot k hch).choose
      (subK5D5 false r 0, subK5D5 false r 2)
    else (k.out.1, k.out.2)
  have horient : ∀ k ∈ K, s((orient k).1, (orient k).2) = k := by
    intro k _
    dsimp only [orient]
    split_ifs with hc hch
    · have hspec := (cEdges_exists_d5 k hc).choose_spec.choose_spec
      change Sym2.map (subK5D5 _ _) s(0, 5) = k
      rw [sym2_map_subK5D5_eq]; exact hspec
    · have hspec := (chordEdges_exists_rot k hch).choose_spec
      change Sym2.map (subK5D5 false _) s(0, 2) = k
      rw [sym2_map_subK5D5_eq]; exact hspec
    · exact Quot.out_eq k
  have hAB : ∃ f : Sym2 (Fin 10) → Fin 10 → Fin 10 → ℝ,
      IsABFractionalFeasible subdividedK5 w₁ (fun _ _ ↦ rfl) 5 K xRep f ∧
      IsABUnreachableFixed subdividedK5 w₁ 5 K f := by
    rw [isABFractionalFeasible_orient_iff subdividedK5 (fun _ _ ↦ rfl) orient horient]
    refine ⟨fun e _ ↦ xRep_bounds e, fun k hk ↦ ?_⟩
    dsimp only [orient]
    split_ifs with hc hch
    · obtain ⟨g₀, hg₀, hfix₀⟩ := exists_flow_05
      let refl := (cEdges_exists_d5 k hc).choose
      let r := (cEdges_exists_d5 k hc).choose_spec.choose
      exact ⟨_, hg₀.map_iso (subK5D5 refl r) (fun _ _ ↦ rfl) (xRep_d5_invariant refl r),
        hfix₀.map_iso (subK5D5 refl r) (fun _ _ ↦ rfl)⟩
    · obtain ⟨g₀, hg₀, hfix₀⟩ := exists_flow_02
      let r := (chordEdges_exists_rot k hch).choose
      exact ⟨_, hg₀.map_iso (subK5D5 false r) (fun _ _ ↦ rfl) (xRep_d5_invariant false r),
        hfix₀.map_iso (subK5D5 false r) (fun _ _ ↦ rfl)⟩
    · have hnd : ¬ k.IsDiag := (mem_allTerminalPairs k).mp (hK hk)
      have hne : k.out.1 ≠ k.out.2 := fun heq ↦ by
        apply hnd
        have hq : k = s(k.out.1, k.out.2) := (Quot.out_eq k).symm
        rw [hq, heq]
        exact Sym2.mk_isDiag_iff.mpr rfl
      have hnotE : k ∉ subdividedK5.edgeFinset := by
        rw [subdividedK5_edgeFinset_eq, Finset.mem_union]; tauto
      have hnadj : ¬ subdividedK5.Adj k.out.1 k.out.2 := fun hadj ↦
        hnotE (by rw [← Quot.out_eq k]; exact mem_edgeFinset.mpr hadj)
      exact exists_flow_nonAdj hne hnadj
  obtain ⟨f, hab, hfix⟩ := hAB
  refine ⟨f, hab, hfix, fun k hk i j hmand ↦ ?_⟩
  exact absurd hmand (subdividedK5_no_mandatory_dirs k (hK hk) i j)

end RepairedABFlow

/-! ### Headline separation theorems on `subdividedK5` -/

section Separation

private lemma pb_set_nonempty (K : Finset (Sym2 (Fin 10))) :
    {c : ℝ | ∃ x y,
      IsPBFractionalFeasible subdividedK5 (fun _ _ ↦ (1 : ℝ)) 5 K x y ∧
      pbObjective subdividedK5 (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) x = c}.Nonempty := by
  let w₁ : Fin 10 → Fin 10 → ℝ := fun _ _ ↦ 1
  have hw₁ : subdividedK5.IsPosEdgeWeight w₁ := isPosEdgeWeight_const subdividedK5 zero_lt_one
  obtain ⟨P', x₀, y₀, _, hrmp₀, _⟩ :=
    kSP1Init_feasible subdividedK5 hw₁ (by norm_num : (1 : ℝ) ≤ 5)
      (fun k _ ↦ subdividedK5_preconnected k.out.1 k.out.2)
  exact ⟨pbObjective subdividedK5 w₁ (fun _ _ ↦ rfl) x₀, x₀,
    fun k P ↦ if P ∈ P' k then y₀ k P else 0,
    isPBFractionalFeasible_extendRMPY subdividedK5 hrmp₀.1, rfl⟩

private lemma ab_set_bddBelow (K : Finset (Sym2 (Fin 10))) :
    BddBelow {c : ℝ | ∃ x f,
      IsABFractionalFeasible subdividedK5 (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) 5 K x f ∧
      IsABUnreachableFixed subdividedK5 (fun _ _ ↦ (1 : ℝ)) 5 K f ∧
      IsABMandatoryFixed subdividedK5 (fun _ _ ↦ (1 : ℝ)) 5 K x f ∧
      pbObjective subdividedK5 (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) x = c} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, f, hfeas, _, _, rfl⟩
  rw [sum_pbObjective_const_one]
  exact Finset.sum_nonneg fun e he ↦ (hfeas.1 e he).1

private lemma pb_set_bddBelow (K : Finset (Sym2 (Fin 10))) :
    BddBelow {c : ℝ | ∃ x y,
      IsPBFractionalFeasible subdividedK5 (fun _ _ ↦ (1 : ℝ)) 5 K x y ∧
      pbObjective subdividedK5 (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) x = c} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, y, hfeas, rfl⟩
  rw [sum_pbObjective_const_one]
  exact Finset.sum_nonneg fun e he ↦ (hfeas.1 e he).1

/-- **Headline polyhedral separation on `subdividedK5`**: for any terminal pair set `K` between
`adjTerminalPairs subdividedK5` and `allTerminalPairs (Fin 10)`, the `(AB)` LP relaxation with
both `IsABUnreachableFixed` and `IsABMandatoryFixed` has optimal value at most `45 / 8`, whereas
the `(PB)` LP relaxation has optimal value at least `35 / 6`. -/
theorem subdividedK5_ab_lp_lt_pb_lp {K : Finset (Sym2 (Fin 10))}
    (hEK : adjTerminalPairs subdividedK5 ⊆ K) (hK : K ⊆ allTerminalPairs (Fin 10)) :
    let w₁ : Fin 10 → Fin 10 → ℝ := fun _ _ ↦ 1
    let S_AB : Set ℝ := {c : ℝ | ∃ x f,
      IsABFractionalFeasible subdividedK5 w₁ (fun _ _ ↦ rfl) 5 K x f ∧
      IsABUnreachableFixed subdividedK5 w₁ 5 K f ∧
      IsABMandatoryFixed subdividedK5 w₁ 5 K x f ∧
      pbObjective subdividedK5 w₁ (fun _ _ ↦ rfl) x = c}
    let S_PB : Set ℝ := {c : ℝ | ∃ x y,
      IsPBFractionalFeasible subdividedK5 w₁ 5 K x y ∧
      pbObjective subdividedK5 w₁ (fun _ _ ↦ rfl) x = c}
    S_AB.Nonempty ∧ BddBelow S_AB ∧ S_PB.Nonempty ∧ BddBelow S_PB ∧
      sInf S_AB ≤ 45 / 8 ∧ (45 / 8 : ℝ) < 35 / 6 ∧ 35 / 6 ≤ sInf S_PB ∧
      sInf S_AB < sInf S_PB := by
  dsimp only
  obtain ⟨f, hab, hfix, hmand⟩ := subdividedK5_ab_repaired_feasible hK
  have hAB_ne : {c : ℝ | ∃ x f,
      IsABFractionalFeasible subdividedK5 (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) 5 K x f ∧
      IsABUnreachableFixed subdividedK5 (fun _ _ ↦ (1 : ℝ)) 5 K f ∧
      IsABMandatoryFixed subdividedK5 (fun _ _ ↦ (1 : ℝ)) 5 K x f ∧
      pbObjective subdividedK5 (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) x = c}.Nonempty :=
    ⟨45 / 8, xRep, f, hab, hfix, hmand, xRep_pbObjective⟩
  have hAB_bdd := ab_set_bddBelow K
  have hPB_ne := pb_set_nonempty K
  have hPB_bdd := pb_set_bddBelow K
  have hAB_le : sInf {c : ℝ | ∃ x f,
      IsABFractionalFeasible subdividedK5 (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) 5 K x f ∧
      IsABUnreachableFixed subdividedK5 (fun _ _ ↦ (1 : ℝ)) 5 K f ∧
      IsABMandatoryFixed subdividedK5 (fun _ _ ↦ (1 : ℝ)) 5 K x f ∧
      pbObjective subdividedK5 (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) x = c} ≤ 45 / 8 :=
    csInf_le hAB_bdd ⟨xRep, f, hab, hfix, hmand, xRep_pbObjective⟩
  have hPB_ge : 35 / 6 ≤ sInf {c : ℝ | ∃ x y,
      IsPBFractionalFeasible subdividedK5 (fun _ _ ↦ (1 : ℝ)) 5 K x y ∧
      pbObjective subdividedK5 (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) x = c} :=
    le_csInf hPB_ne fun _ ⟨_, _, hpb, hc⟩ ↦ hc ▸ subdividedK5_pb_ge_35_div_6 hEK hpb
  have hsep : (45 / 8 : ℝ) < 35 / 6 := by norm_num
  exact ⟨hAB_ne, hAB_bdd, hPB_ne, hPB_bdd, hAB_le, hsep, hPB_ge, by linarith⟩

/-- **Strict LP-relaxation separation (`(AB)` strictly weaker than `(PB)`)**: there exist a
finite preconnected unweighted graph `G` on `Fin 10` and a stretch factor `α ≥ 1` such that for
both `K = adjTerminalPairs G` and `K = allTerminalPairs (Fin 10)`, the `(AB)` LP relaxation with
both unreachable and mandatory variable fixing has strictly smaller optimal value than `(PB)`. -/
theorem ab_lp_strictly_weaker_than_pb_lp :
    ∃ (G : SimpleGraph (Fin 10)) (_ : DecidableRel G.Adj) (α : ℝ),
      G.Preconnected ∧ 1 ≤ α ∧
      let w₁ : Fin 10 → Fin 10 → ℝ := fun _ _ ↦ 1
      (sInf {c : ℝ | ∃ x f,
          IsABFractionalFeasible G w₁ (fun _ _ ↦ rfl) α (adjTerminalPairs G) x f ∧
          IsABUnreachableFixed G w₁ α (adjTerminalPairs G) f ∧
          IsABMandatoryFixed G w₁ α (adjTerminalPairs G) x f ∧
          pbObjective G w₁ (fun _ _ ↦ rfl) x = c} <
        sInf {c : ℝ | ∃ x y,
          IsPBFractionalFeasible G w₁ α (adjTerminalPairs G) x y ∧
          pbObjective G w₁ (fun _ _ ↦ rfl) x = c}) ∧
      (sInf {c : ℝ | ∃ x f,
          IsABFractionalFeasible G w₁ (fun _ _ ↦ rfl) α (allTerminalPairs (Fin 10)) x f ∧
          IsABUnreachableFixed G w₁ α (allTerminalPairs (Fin 10)) f ∧
          IsABMandatoryFixed G w₁ α (allTerminalPairs (Fin 10)) x f ∧
          pbObjective G w₁ (fun _ _ ↦ rfl) x = c} <
        sInf {c : ℝ | ∃ x y,
          IsPBFractionalFeasible G w₁ α (allTerminalPairs (Fin 10)) x y ∧
          pbObjective G w₁ (fun _ _ ↦ rfl) x = c}) := by
  refine ⟨subdividedK5, instDecidableAdjSubdividedK5, 5, subdividedK5_preconnected,
    by norm_num, ?_, ?_⟩
  · exact (subdividedK5_ab_lp_lt_pb_lp Finset.Subset.rfl
      (adjTerminalPairs_subset_allTerminalPairs subdividedK5)).2.2.2.2.2.2.2
  · exact (subdividedK5_ab_lp_lt_pb_lp (adjTerminalPairs_subset_allTerminalPairs subdividedK5)
      Finset.Subset.rfl).2.2.2.2.2.2.2

end Separation

end Papers.arxiv_2406_19164
