module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Shokry, Amr Elmasry, Ayman
   Khalafallah, Amr Aly, "Verifying Shortest Paths in Linear Time", arXiv:2412.06121v1,
   https://arxiv.org/abs/2412.06121v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06121.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.SDiff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Correctness, Negative-Cycle Analysis, and Abstract Complexity of `Certify`

Formalization of Section 2.2 (Correctness: Lemmas 1–3, `main.tex:209-260`) and the abstract
operation-count form of Section 2.3 (Complexity: Lemma 1, `main.tex:275-285`) of Shokry,
Elmasry, Khalafallah, and Aly, *Verifying Shortest Paths in Linear Time* (`arXiv:2412.06121v1`,
`main.tex`).

## Main results

* `Papers.arxiv_2412_06121.certify_eq_true_iff_satisfiesConstraints`: Algorithm 1
  (`certify`) accepts a certificate `D` if and only if `D` satisfies Constraints (1)–(4).
* `Papers.arxiv_2412_06121.lemma1_finite_negCycle_violates_relax` and
  `Papers.arxiv_2412_06121.lemma1_negCycleReachable_certify_false`: sharp forms of
  Correctness Lemma 1 (`main.tex:211-218`) for cycles carrying a finite certificate value and
  for negative cycles reachable from `s`.
* `Papers.arxiv_2412_06121.lemma1_literal_unreachable_negCycle_counterexample`,
  `Papers.arxiv_2412_06121.lemma1_literal_reachable_negCycle_offCycle_counterexample`, and
  `Papers.arxiv_2412_06121.equation3_literal_unscoped_counterexample`: concrete `ℝ`-weighted
  counterexamples documenting the unreachable-negative-cycle / infinite-value boundary of
  Lemma 1 and the reachable-vertex scope of Equation (3).
* `Papers.arxiv_2412_06121.lemma2_certify_accept_isShortestDist` and
  `Papers.arxiv_2412_06121.lemma2_certify_accept_eq_dist`: Correctness Lemma 2
  (`main.tex:220-245`).
* `Papers.arxiv_2412_06121.lemma3_certify_reject_exists_ne` and
  `Papers.arxiv_2412_06121.certify_eq_true_iff_isShortestDist`: Correctness Lemma 3
  (`main.tex:248-260`) and exact soundness-and-completeness equivalence, plus
  `Papers.arxiv_2412_06121.certify_eq_true_iff_bellmanFord_eq_some`.
* `Papers.arxiv_2412_06121.complexity_lemma1_steps_le` and
  `Papers.arxiv_2412_06121.complexity_lemma1_fin_steps_le`: abstract `O(n + m)` elementary
  operation-count bound (Complexity Lemma 1, `main.tex:279-285`); the machine-level Word-RAM
  `O(n + m)` instruction bound is proved in `Papers.arxiv_2412_06121.WordRAM`.
* `Papers.arxiv_2412_06121.witness_signed_weights_zero_cycle_unreachable`: unconditional
  non-degenerate 5-vertex `ℝ`-weighted witness with positive, negative, and zero arc weights,
  a zero-weight cycle, and an unreachable vertex.
-/

public section

namespace Papers.arxiv_2412_06121

open Cslib.Algorithms.Lean.BellmanFord

variable {V : Type*} {W : Type*}

/-! ### Relaxation along walks and Lemma 1 (Negative Cycles, `main.tex:211-218`) -/

section NegativeCycles

variable [AddCommMonoid W] [LinearOrder W] [IsOrderedCancelAddMonoid W]

/-- If every arc appearing along a walk `p` from `a` to `b` satisfies the relaxation inequality
`D v ≤ D u + w`, then `D b ≤ D a + walkWeight p`. -/
theorem le_add_walkWeight_of_arc_relax {adj : V → List (V × W)} {D : V → WithTop W}
    {a b : V} (p : Walk adj a b)
    (hrel : ∀ u v w, Walk.HasArc p u v w → D v ≤ D u + w) :
    D b ≤ D a + walkWeight p := by
  induction p using Walk.induction with
  | nil => simp [walkWeight_nil]
  | snoc p h ih =>
    rw [walkWeight_snoc, WithTop.coe_add, ← add_assoc]
    have hlast : D _ ≤ D _ + _ :=
      hrel _ _ _ ((Walk.hasArc_snoc p h).2 (Or.inr ⟨rfl, rfl, rfl⟩))
    have hpref : D _ ≤ D a + walkWeight p :=
      ih (fun u v w ha => hrel u v w ((Walk.hasArc_snoc p h).2 (Or.inl ha)))
    exact hlast.trans (add_le_add hpref le_rfl)

/-- **Correctness Lemma 1 (sharp form for cycles with a finite vertex value, `main.tex:211-218`)**:
if `c` is a negative-weight closed walk containing at least one vertex `x` with `D x ≠ ⊤` (in
particular, whenever `D` is finite-valued on the cycle), then there exists an arc `(u, v, w)`
on `c` violating Equation (2), i.e., `D u + w < D v`. -/
theorem lemma1_finite_negCycle_violates_relax {adj : V → List (V × W)} {D : V → WithTop W}
    {v : V} (c : Walk adj v v) (hneg : walkWeight c < 0)
    (hfin : ∃ x ∈ c.support, D x ≠ ⊤) :
    ∃ u y w, Walk.HasArc c u y w ∧ D u + w < D y := by
  by_contra hno
  push Not at hno
  obtain ⟨x, hx_mem, hx_fin⟩ := hfin
  obtain ⟨c₁, c₂, rfl⟩ := Walk.exists_eq_comp_of_mem_support c hx_mem
  let c' : Walk adj x x := c₂.comp c₁
  have hrel' : ∀ u y w, Walk.HasArc c' u y w → D y ≤ D u + w := by
    intro u y w ha
    rcases (Walk.hasArc_comp c₂ c₁).1 ha with ha₂ | ha₁
    · exact hno u y w ((Walk.hasArc_comp c₁ c₂).2 (Or.inr ha₂))
    · exact hno u y w ((Walk.hasArc_comp c₁ c₂).2 (Or.inl ha₁))
  have hle : D x ≤ D x + walkWeight c' := le_add_walkWeight_of_arc_relax c' hrel'
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hx_fin
  rw [← ha, ← WithTop.coe_add, WithTop.coe_le_coe] at hle
  have hnonneg : 0 ≤ walkWeight c' := (le_add_iff_nonneg_right a).1 hle
  have hw_eq : walkWeight c' = walkWeight (c₁.comp c₂) := by
    simp only [c', walkWeight_comp, add_comm]
  rw [hw_eq] at hnonneg
  exact (not_le.2 hneg) hnonneg

/-- **Correctness Lemma 1 (finite-valued certificates, `main.tex:211-218`)**: if `adj` has any
negative cycle and `D : V → W` assigns finite values to all vertices, then some arc `(u, y, w)`
on the negative cycle violates `D y ≤ D u + w`. -/
theorem lemma1_realValued_negCycle {adj : V → List (V × W)} (D : V → W)
    {v : V} (c : Walk adj v v) (hneg : walkWeight c < 0) :
    ∃ u y w, Walk.HasArc c u y w ∧ (D u : WithTop W) + w < (D y : WithTop W) :=
  lemma1_finite_negCycle_violates_relax (D := fun x => (D x : WithTop W)) c hneg
    ⟨v, Walk.start_mem_support c, WithTop.coe_ne_top⟩

/-- If a negative cycle `c` at `v` is reachable from `s` via a walk `p`, `D s = 0`, and every
arc on `p` satisfies relaxation, then some arc on `c` itself violates relaxation. -/
theorem lemma1_reachable_negCycle_arc_on_cycle {adj : V → List (V × W)} {s v : V}
    {D : V → WithTop W} (hD0 : D s = 0) (p : Walk adj s v) (c : Walk adj v v)
    (hneg : walkWeight c < 0)
    (hp_rel : ∀ u y w, Walk.HasArc p u y w → D y ≤ D u + w) :
    ∃ u y w, Walk.HasArc c u y w ∧ D u + w < D y := by
  have hv_le : D v ≤ ((walkWeight p : W) : WithTop W) := by
    have h := le_add_walkWeight_of_arc_relax p hp_rel
    rwa [hD0, zero_add] at h
  have hv_fin : D v ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hv_le
  exact lemma1_finite_negCycle_violates_relax c hneg ⟨v, Walk.start_mem_support c, hv_fin⟩

/-- **Correctness Lemma 1 (sharp form for reachable negative cycles, `main.tex:211-218`)**:
if a negative cycle is reachable from `s` and `D s = 0`, then some arc reachable from `s`
violates Equation (2). -/
theorem lemma1_negCycleReachable_exists_violated_arc {adj : V → List (V × W)} {s : V}
    {D : V → WithTop W} (hneg : NegCycleReachable adj s) (hD0 : D s = 0) :
    ∃ u y w, Reachable adj s u ∧ (y, w) ∈ adj u ∧ D u + w < D y := by
  obtain ⟨v, ⟨p⟩, c, hc⟩ := hneg
  by_contra hno
  push Not at hno
  have hreach_on : ∀ {a b : V} (q : Walk adj a b), Reachable adj s a →
      ∀ u y w, Walk.HasArc q u y w → D y ≤ D u + w := by
    intro a b q ha u y w hq
    have hu_mem : u ∈ q.support := hq.mem_support.1
    obtain ⟨q₁, _, _⟩ := Walk.exists_eq_comp_of_mem_support q hu_mem
    exact hno u y w (ha.trans (Reachable.of_walk q₁)) hq.mem_adj
  obtain ⟨u, y, w, hcu, hlt⟩ :=
    lemma1_reachable_negCycle_arc_on_cycle hD0 p c hc (hreach_on p (Reachable.refl adj s))
  exact (not_le.2 hlt) (hreach_on c (Reachable.of_walk p) u y w hcu)

/-- If a negative cycle is reachable from `s`, then no certificate `D : V → WithTop W` can
satisfy Constraints (1)–(4) (indeed, Equations (1) and (2) already cannot hold jointly). -/
theorem lemma1_negCycleReachable_not_satisfiesConstraints {adj : V → List (V × W)} {s : V}
    (hneg : NegCycleReachable adj s) (D : V → WithTop W) :
    ¬ SatisfiesConstraints adj s D := by
  intro hsat
  obtain ⟨u, y, w, _, huv, hlt⟩ := lemma1_negCycleReachable_exists_violated_arc hneg hsat.start
  exact (not_le.2 hlt) (hsat.relax u y w huv)

end NegativeCycles

/-! ### Algorithm 1 DFS loop invariant, correctness, and abstract step bound -/

/-- If `s ∈ R` and `R` is closed under tight outgoing arcs, then `R` contains every vertex
tight-reachable from `s`. -/
private theorem tightReachable_mem_of_closed [AddMonoid W] {adj : V → List (V × W)}
    {D : V → WithTop W} {s : V} {R : Finset V} (hs : s ∈ R)
    (hclosed : ∀ u ∈ R, ∀ v w, (v, w) ∈ adj u → D v = D u + w → v ∈ R)
    {v : V} (hv : TightReachable adj D s v) : v ∈ R := by
  obtain ⟨p, hp⟩ := tightReachable_iff_exists_walk.1 hv
  clear hv
  induction p using Walk.induction with
  | nil => exact hs
  | snoc p h ih =>
    obtain ⟨hp', htight⟩ := (isTightWalk_snoc p h).1 hp
    exact hclosed _ (ih hp') _ _ h htight

section DfsAnalysis

variable [DecidableEq V] [AddCommMonoid W] [LinearOrder W]

/-- Loop invariant maintained by `dfsLoop` across iterations of Algorithm 1's `while` loop
(`main.tex:184-196`). -/
private structure DfsInv (adj : V → List (V × W)) (D : V → WithTop W) (s : V)
    (allVerts : Finset V) (fuel : ℕ) (stack : List V) (reachable popped : Finset V) : Prop where
  nodup : stack.Nodup
  stack_sub : ∀ x ∈ stack, x ∈ reachable
  popped_sub : popped ⊆ reachable
  partition : ∀ x ∈ reachable, x ∈ popped ↔ x ∉ stack
  fuel_ok : allVerts.card ≤ popped.card + fuel
  start_mem : s ∈ reachable
  tight_sound : ∀ x ∈ reachable, TightReachable adj D s x
  popped_relax : ∀ u ∈ popped, ∀ v w, (v, w) ∈ adj u → D v ≤ D u + w
  popped_tight_closed : ∀ u ∈ popped, ∀ v w, (v, w) ∈ adj u → D v = D u + w → v ∈ reachable

private theorem dfsLoop_spec (adj : V → List (V × W)) (D : V → WithTop W) (s : V)
    (allVerts : Finset V) (hall : ∀ v : V, v ∈ allVerts) :
    ∀ (fuel : ℕ) (stack : List V) (reachable popped : Finset V) (steps : ℕ),
      DfsInv adj D s allVerts fuel stack reachable popped →
      (dfsLoop adj D fuel stack reachable steps).2 ≤
        steps + ∑ u ∈ allVerts \ popped, (1 + (adj u).length) ∧
      match (dfsLoop adj D fuel stack reachable steps).1 with
      | none => ∃ u v w, TightReachable adj D s u ∧ (v, w) ∈ adj u ∧ D u + w < D v
      | some R =>
        s ∈ R ∧
        (∀ x ∈ R, TightReachable adj D s x) ∧
        (∀ u ∈ R, ∀ v w, (v, w) ∈ adj u → D v ≤ D u + w) ∧
        (∀ u ∈ R, ∀ v w, (v, w) ∈ adj u → D v = D u + w → v ∈ R) := by
  intro fuel
  induction fuel with
  | zero =>
    intro stack reachable popped steps hinv
    cases stack with
    | nil =>
      rw [dfsLoop_nil]
      refine ⟨Nat.le_add_right _ _, hinv.start_mem, hinv.tight_sound, ?_, ?_⟩
      · intro u hu v w huv
        have hup : u ∈ popped := (hinv.partition u hu).2 (by simp)
        exact hinv.popped_relax u hup v w huv
      · intro u hu v w huv htight
        have hup : u ∈ popped := (hinv.partition u hu).2 (by simp)
        exact hinv.popped_tight_closed u hup v w huv htight
    | cons u rest =>
      have hu_reach : u ∈ reachable := hinv.stack_sub u List.mem_cons_self
      have hu_not_pop : u ∉ popped := fun hp =>
        ((hinv.partition u hu_reach).1 hp) List.mem_cons_self
      have hsub : popped ⊂ allVerts :=
        Finset.ssubset_iff_subset_ne.2 ⟨fun x _ => hall x, fun heq => hu_not_pop (heq ▸ hall u)⟩
      have hlt : popped.card < allVerts.card := Finset.card_lt_card hsub
      have hle := hinv.fuel_ok
      omega
  | succ fuel ih =>
    intro stack reachable popped steps hinv
    cases stack with
    | nil =>
      rw [dfsLoop_nil]
      refine ⟨Nat.le_add_right _ _, hinv.start_mem, hinv.tight_sound, ?_, ?_⟩
      · intro u hu v w huv
        have hup : u ∈ popped := (hinv.partition u hu).2 (by simp)
        exact hinv.popped_relax u hup v w huv
      · intro u hu v w huv htight
        have hup : u ∈ popped := (hinv.partition u hu).2 (by simp)
        exact hinv.popped_tight_closed u hup v w huv htight
    | cons u rest =>
      rw [dfsLoop_cons_succ]
      have hu_reach : u ∈ reachable := hinv.stack_sub u List.mem_cons_self
      have hu_not_pop : u ∉ popped := fun hp =>
        ((hinv.partition u hu_reach).1 hp) List.mem_cons_self
      have hu_sdiff : u ∈ allVerts \ popped := Finset.mem_sdiff.2 ⟨hall u, hu_not_pop⟩
      have hsum_split :
          ∑ x ∈ allVerts \ popped, (1 + (adj x).length) =
            (1 + (adj u).length) + ∑ x ∈ allVerts \ insert u popped, (1 + (adj x).length) := by
        have hsdiff_eq : allVerts \ insert u popped = (allVerts \ popped).erase u := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          tauto
        rw [hsdiff_eq, ← Finset.add_sum_erase _ _ hu_sdiff]
      obtain ⟨hscan_steps, hscan⟩ := scanEdges_spec D u (adj u) rest reachable (steps + 1)
      cases hres : scanEdges D u (adj u) rest reachable (steps + 1) with
      | mk ores steps' =>
        rw [hres] at hscan_steps hscan
        dsimp only at hscan_steps hscan ⊢
        cases ores with
        | none =>
          dsimp only at hscan ⊢
          obtain ⟨v, w, huv, hlt⟩ := hscan
          refine ⟨?_, u, v, w, hinv.tight_sound u hu_reach, huv, hlt⟩
          rw [hsum_split]
          omega
        | some p =>
          rcases p with ⟨stack', reachable'⟩
          dsimp only at hscan ⊢
          obtain ⟨hrelax, hsub_r, hmem_r, htight_r, hmem_s, hcard_nd⟩ := hscan
          have hrest_sub : ∀ x ∈ rest, x ∈ reachable :=
            fun x hx => hinv.stack_sub x (List.mem_cons_of_mem u hx)
          have hrest_nd : rest.Nodup := (List.nodup_cons.1 hinv.nodup).2
          have hu_not_rest : u ∉ rest := (List.nodup_cons.1 hinv.nodup).1
          have hnd' : stack'.Nodup := (hcard_nd hrest_sub).2 hrest_nd
          have hinv' : DfsInv adj D s allVerts fuel stack' reachable' (insert u popped) := by
            refine ⟨hnd', ?_, ?_, ?_, ?_, hsub_r hinv.start_mem, ?_, ?_, ?_⟩
            · intro x hx
              rcases (hmem_s x).1 hx with hxrest | ⟨hxr', _⟩
              · exact hsub_r (hrest_sub x hxrest)
              · exact hxr'
            · intro x hx
              rcases Finset.mem_insert.1 hx with rfl | hxp
              · exact hsub_r hu_reach
              · exact hsub_r (hinv.popped_sub hxp)
            · intro x hx
              rw [Finset.mem_insert, hmem_s x]
              by_cases hxr : x ∈ reachable
              · constructor
                · rintro (rfl | hxp)
                  · rintro (hrest | ⟨_, hnot⟩)
                    · exact hu_not_rest hrest
                    · exact hnot hu_reach
                  · rintro (hrest | ⟨_, hnot⟩)
                    · exact ((hinv.partition x hxr).1 hxp) (List.mem_cons_of_mem u hrest)
                    · exact hnot hxr
                · intro hnot
                  by_cases hxu : x = u
                  · exact Or.inl hxu
                  · right
                    refine (hinv.partition x hxr).2 ?_
                    intro hxcons
                    rcases List.mem_cons.1 hxcons with rfl | hxrest
                    · exact hxu rfl
                    · exact hnot (Or.inl hxrest)
              · constructor
                · rintro (rfl | hxp)
                  · exact absurd hu_reach hxr
                  · exact absurd (hinv.popped_sub hxp) hxr
                · intro hnot
                  exact absurd (Or.inr ⟨hx, hxr⟩) hnot
            · rw [Finset.card_insert_of_notMem hu_not_pop]
              have hle := hinv.fuel_ok
              omega
            · intro x hx
              rcases hmem_r x hx with hxr | ⟨w, hux, hteq⟩
              · exact hinv.tight_sound x hxr
              · exact (hinv.tight_sound u hu_reach).snoc hux hteq
            · intro x hx v w hxv
              rcases Finset.mem_insert.1 hx with rfl | hxp
              · exact hrelax v w hxv
              · exact hinv.popped_relax x hxp v w hxv
            · intro x hx v w hxv hteq
              rcases Finset.mem_insert.1 hx with rfl | hxp
              · exact htight_r v w hxv hteq
              · exact hsub_r (hinv.popped_tight_closed x hxp v w hxv hteq)
          obtain ⟨hrec_steps, hrec⟩ := ih stack' reachable' (insert u popped) steps' hinv'
          refine ⟨?_, hrec⟩
          rw [hsum_split]
          omega

/-- Exact characterization of `dfsLoop` started from `([s], {s})` with fuel `vs.length`. -/
private theorem dfsLoop_init_spec {adj : V → List (V × W)} {vs : List V} (hvs : ∀ v, v ∈ vs)
    (s : V) (D : V → WithTop W) :
    (dfsLoop adj D vs.length [s] {s} 1).2 ≤
      1 + vs.toFinset.card + ∑ u ∈ vs.toFinset, (adj u).length ∧
    match (dfsLoop adj D vs.length [s] {s} 1).1 with
    | none => ∃ u v w, TightReachable adj D s u ∧ (v, w) ∈ adj u ∧ D u + w < D v
    | some R =>
      (∀ x, x ∈ R ↔ TightReachable adj D s x) ∧
      (∀ u ∈ R, ∀ v w, (v, w) ∈ adj u → D v ≤ D u + w) := by
  have hall : ∀ v : V, v ∈ vs.toFinset := fun v => List.mem_toFinset.2 (hvs v)
  have hinv0 : DfsInv adj D s vs.toFinset vs.length [s] {s} ∅ := by
    refine ⟨List.nodup_singleton s, ?_, Finset.empty_subset _, ?_, ?_,
      Finset.mem_singleton_self s, ?_, by simp, by simp⟩
    · intro x hx
      rw [List.mem_singleton.1 hx]
      exact Finset.mem_singleton_self s
    · intro x hx
      rw [List.mem_singleton.1 hx]
      simp
    · simp only [Finset.card_empty, Nat.zero_add]
      exact List.toFinset_card_le vs
    · intro x hx
      rw [List.mem_singleton.1 hx]
      exact TightReachable.refl adj D s
  obtain ⟨hsteps, hspec⟩ := dfsLoop_spec adj D s vs.toFinset hall vs.length [s] {s} ∅ 1 hinv0
  have hsum_eq :
      ∑ u ∈ vs.toFinset \ ∅, (1 + (adj u).length) =
        vs.toFinset.card + ∑ u ∈ vs.toFinset, (adj u).length := by
    simp [Finset.sum_add_distrib]
  rw [hsum_eq] at hsteps
  refine ⟨by omega, ?_⟩
  cases hres : (dfsLoop adj D vs.length [s] {s} 1).1 with
  | none =>
    rw [hres] at hspec
    exact hspec
  | some R =>
    rw [hres] at hspec
    obtain ⟨hs, hsound, hrelax, hclosed⟩ := hspec
    refine ⟨fun x => ⟨hsound x, tightReachable_mem_of_closed hs hclosed⟩, hrelax⟩

/-- **Algorithm 1 (`Certify`) ↔ Constraints (1)–(4) (`main.tex:126-206`)**: assuming `vs` lists
every vertex of `V`, Algorithm 1 accepts `D` if and only if `D` satisfies Constraints (1)–(4). -/
theorem certify_eq_true_iff_satisfiesConstraints {adj : V → List (V × W)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) (s : V) (D : V → WithTop W) :
    certify adj vs s D = true ↔ SatisfiesConstraints adj s D := by
  constructor
  · intro hacc
    by_cases hD0 : D s = 0
    · rw [← certifyWithCost_fst, certifyWithCost_of_start_eq_zero hD0] at hacc
      obtain ⟨_, hspec⟩ := dfsLoop_init_spec hvs s D
      cases hres : dfsLoop adj D vs.length [s] {s} 1 with
      | mk ores steps =>
        rw [hres] at hacc hspec
        dsimp only at hacc hspec
        cases ores with
        | none => simp at hacc
        | some R =>
          obtain ⟨hR_iff, hR_relax⟩ := hspec
          have hcheck : ∀ v, v ∉ R → D v = ⊤ := fun v hv =>
            ((checkUnreachable_spec D R vs steps).1.1 hacc) v (hvs v) hv
          have hR_finite : ∀ u ∈ R, D u ≠ ⊤ := by
            intro u hu
            obtain ⟨p, _, hp⟩ := tightReachable_iff.1 ((hR_iff u).1 hu)
            rw [hp.eq_add_walkWeight, hD0, zero_add]
            exact WithTop.coe_ne_top
          have hR_edge_closed : ∀ u ∈ R, ∀ v w, (v, w) ∈ adj u → v ∈ R := by
            intro u hu v w huv
            by_contra hv_not
            have hle : D v ≤ D u + w := hR_relax u hu v w huv
            rw [hcheck v hv_not] at hle
            have hsum_ne_top : D u + (w : WithTop W) ≠ ⊤ :=
              WithTop.add_ne_top.2 ⟨hR_finite u hu, WithTop.coe_ne_top⟩
            exact hsum_ne_top (top_le_iff.1 hle)
          have hR_eq_reach : ∀ v, v ∈ R ↔ Reachable adj s v := by
            intro v
            constructor
            · intro hv
              exact ((hR_iff v).1 hv).reachable
            · intro hreach
              obtain ⟨p⟩ := reachable_iff_nonempty_walk.1 hreach
              clear hreach
              induction p using Walk.induction with
              | nil => exact (hR_iff s).2 (TightReachable.refl adj D s)
              | snoc p huv ih => exact hR_edge_closed _ ih _ _ huv
          refine ⟨hD0, ?_, ?_, ?_⟩
          · intro u v w huv
            by_cases hu : u ∈ R
            · exact hR_relax u hu v w huv
            · rw [hcheck u hu, WithTop.top_add]
              exact le_top
          · intro v hreach
            exact (hR_iff v).1 ((hR_eq_reach v).2 hreach)
          · intro v hnot
            exact hcheck v (mt (hR_eq_reach v).1 hnot)
    · rw [certify_eq_false_of_start_ne_zero hD0] at hacc
      simp at hacc
  · intro hsat
    rw [← certifyWithCost_fst, certifyWithCost_of_start_eq_zero hsat.start]
    obtain ⟨_, hspec⟩ := dfsLoop_init_spec hvs s D
    cases hres : dfsLoop adj D vs.length [s] {s} 1 with
    | mk ores steps =>
      rw [hres] at hspec
      dsimp only at hspec ⊢
      cases ores with
      | none =>
        obtain ⟨u, v, w, _, huv, hlt⟩ := hspec
        exact absurd (hsat.relax u v w huv) (not_le.2 hlt)
      | some R =>
        obtain ⟨hR_iff, _⟩ := hspec
        refine (checkUnreachable_spec D R vs steps).1.2 ?_
        intro v _ hv_not
        have hnot_reach : ¬ Reachable adj s v := fun hr =>
          hv_not ((hR_iff v).2 (hsat.tight_reach v hr))
        exact hsat.unreachable_top v hnot_reach

/-- **Complexity Lemma 1 (abstract operation count, `main.tex:279-285`)**: Algorithm 1 performs
at most `1 + |vs| + |V| + ∑_{u ∈ V} outdeg(u)` elementary operations (initial source check,
stack pops, arc scans, and final vertex checks). -/
theorem complexity_lemma1_steps_le {adj : V → List (V × W)} {vs : List V} (hvs : ∀ v, v ∈ vs)
    (s : V) (D : V → WithTop W) :
    certifySteps adj vs s D ≤
      1 + vs.length + vs.toFinset.card + ∑ u ∈ vs.toFinset, (adj u).length := by
  by_cases hD0 : D s = 0
  · rw [← certifyWithCost_snd, certifyWithCost_of_start_eq_zero hD0]
    obtain ⟨hsteps, _⟩ := dfsLoop_init_spec hvs s D
    cases hres : dfsLoop adj D vs.length [s] {s} 1 with
    | mk ores steps =>
      rw [hres] at hsteps
      dsimp only at hsteps ⊢
      cases ores with
      | none =>
        dsimp only
        omega
      | some R =>
        dsimp only
        have hchk := (checkUnreachable_spec D R vs steps).2
        omega
  · rw [certifySteps_of_start_ne_zero hD0]
    omega

/-- **Complexity Lemma 1 (abstract operation count on `Fin n`, `main.tex:279-285`)**: for an
`n`-vertex graph with `m = ∑ u, (adj u).length` arcs, Algorithm 1 performs at most
`2 * n + m + 1` elementary operations. -/
theorem complexity_lemma1_fin_steps_le {n : ℕ} (adj : Fin n → List (Fin n × W))
    (s : Fin n) (D : Fin n → WithTop W) :
    certifySteps adj (List.finRange n) s D ≤ 2 * n + (∑ u : Fin n, (adj u).length) + 1 := by
  have h := complexity_lemma1_steps_le (adj := adj) (vs := List.finRange n) List.mem_finRange s D
  have htoFinset : (List.finRange n).toFinset = Finset.univ := by
    ext x
    simp
  rw [htoFinset, List.length_finRange, Finset.card_univ, Fintype.card_fin] at h
  omega

end DfsAnalysis

/-! ### Lemma 2 (Soundness) and Lemma 3 (Completeness / Rejection, `main.tex:220-260`) -/

section CorrectnessLemmas

variable [AddCommMonoid W] [LinearOrder W] [IsOrderedCancelAddMonoid W]

/-- First half of Lemma 2's proof (`main.tex:225-232`): under Equations (1)–(2), `D v` is a
lower bound on the weight of every walk from `s` to `v`. -/
theorem satisfiesConstraints_le_walkWeight {adj : V → List (V × W)} {s : V} {D : V → WithTop W}
    (hsat : SatisfiesConstraints adj s D) {v : V} (p : Walk adj s v) :
    D v ≤ ((walkWeight p : W) : WithTop W) := by
  have h := le_add_walkWeight_of_arc_relax p (fun u y w ha => hsat.relax u y w ha.mem_adj)
  rwa [hsat.start, zero_add] at h

omit [IsOrderedCancelAddMonoid W] in
/-- Second half of Lemma 2's proof (`main.tex:234-242`): under Equations (1) and (3), every
vertex `v` reachable from `s` admits a walk from `s` of total weight equal to `D v`. -/
theorem satisfiesConstraints_exists_walk_eq {adj : V → List (V × W)} {s : V} {D : V → WithTop W}
    (hsat : SatisfiesConstraints adj s D) {v : V} (hreach : Reachable adj s v) :
    ∃ p : Walk adj s v, D v = ((walkWeight p : W) : WithTop W) := by
  obtain ⟨p, _, hp⟩ := tightReachable_iff.1 (hsat.tight_reach v hreach)
  refine ⟨p, ?_⟩
  rw [hp.eq_add_walkWeight, hsat.start, zero_add]

/-- Every certificate satisfying Constraints (1)–(4) certifies that no negative cycle is
reachable from `s` and matches the exact shortest-path weight `IsShortestDist` at every vertex. -/
theorem satisfiesConstraints_implies_isShortestDist {adj : V → List (V × W)} {s : V}
    {D : V → WithTop W} (hsat : SatisfiesConstraints adj s D) :
    ¬ NegCycleReachable adj s ∧ ∀ v, IsShortestDist adj s v (D v) := by
  refine ⟨fun hneg => lemma1_negCycleReachable_not_satisfiesConstraints hneg D hsat, fun v => ?_⟩
  refine ⟨?_, ?_⟩
  · by_cases hreach : Reachable adj s v
    · obtain ⟨p, hp⟩ := satisfiesConstraints_exists_walk_eq hsat hreach
      exact Or.inr ⟨p, hp.symm⟩
    · exact Or.inl (hsat.unreachable_top v hreach)
  · rintro x (rfl | ⟨p, rfl⟩)
    · exact le_top
    · exact satisfiesConstraints_le_walkWeight hsat p

/-- If a shortest-path distance function `d` exists at every vertex, then no negative cycle is
reachable from `s`. -/
theorem isShortestDist_implies_not_negCycleReachable {adj : V → List (V × W)} {s : V}
    {d : V → WithTop W} (hd : ∀ v, IsShortestDist adj s v (d v)) :
    ¬ NegCycleReachable adj s := by
  rintro ⟨v, ⟨p⟩, c, hc⟩
  have hle_p : d v ≤ ((walkWeight p : W) : WithTop W) := (hd v).2 (Or.inr ⟨p, rfl⟩)
  have hv_fin : d v ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle_p
  rcases (hd v).1 with htop | ⟨q, hq⟩
  · exact hv_fin htop
  · have hqc_le : d v ≤ ((walkWeight (q.comp c) : W) : WithTop W) :=
      (hd v).2 (Or.inr ⟨q.comp c, rfl⟩)
    dsimp only at hq
    rw [← hq, walkWeight_comp, WithTop.coe_le_coe] at hqc_le
    exact (not_le.2 hc) ((le_add_iff_nonneg_right (walkWeight q)).1 hqc_le)

/-- Along any walk from `s` to `v` whose weight equals the shortest-path distance `d v`, every
arc is tight (`d y = d x + w`). -/
theorem isTightWalk_of_walkWeight_eq_shortestDist {adj : V → List (V × W)} {s : V}
    {d : V → WithTop W} (hd : ∀ v, IsShortestDist adj s v (d v))
    {v : V} (p : Walk adj s v) (hp : d v = ((walkWeight p : W) : WithTop W)) :
    IsTightWalk adj d p := by
  induction p using Walk.induction with
  | nil => exact isTightWalk_nil adj d s
  | @snoc x y w p h ih =>
    have hx_le : d x ≤ ((walkWeight p : W) : WithTop W) := (hd x).2 (Or.inr ⟨p, rfl⟩)
    have hx_fin : d x ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hx_le
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hx_fin
    have hxy_le : d y ≤ d x + w := by
      rcases (hd x).1 with htop | ⟨q, hq⟩
      · exact absurd htop hx_fin
      · have hqw : d y ≤ ((walkWeight (q.snoc h) : W) : WithTop W) :=
          (hd y).2 (Or.inr ⟨q.snoc h, rfl⟩)
        dsimp only at hq
        rwa [walkWeight_snoc, WithTop.coe_add, hq] at hqw
    have hchain1 : (((walkWeight p : W) : WithTop W) + w) ≤ ((a : WithTop W) + w) := by
      calc (((walkWeight p : W) : WithTop W) + w)
          = ((walkWeight (p.snoc h) : W) : WithTop W) := by rw [walkWeight_snoc, WithTop.coe_add]
        _ = d y := hp.symm
        _ ≤ d x + w := hxy_le
        _ = ((a : WithTop W) + w) := by rw [← ha]
    have hchain2 : (a : WithTop W) ≤ ((walkWeight p : W) : WithTop W) := by rwa [ha]
    rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at hchain1
    rw [WithTop.coe_le_coe] at hchain2
    have ha_eq : a = walkWeight p := le_antisymm hchain2 (le_of_add_le_add_right hchain1)
    have hdx_eq : d x = ((walkWeight p : W) : WithTop W) := by rw [← ha, ha_eq]
    have hdy_eq : d y = d x + w := by
      rw [hp, walkWeight_snoc, WithTop.coe_add, hdx_eq]
    exact (isTightWalk_snoc p h).2 ⟨ih hdx_eq, hdy_eq⟩

/-- Every shortest-path distance function satisfies Constraints (1)–(4). -/
theorem isShortestDist_implies_satisfiesConstraints {adj : V → List (V × W)} {s : V}
    {d : V → WithTop W} (hd : ∀ v, IsShortestDist adj s v (d v)) :
    SatisfiesConstraints adj s d := by
  have hneg : ¬ NegCycleReachable adj s := isShortestDist_implies_not_negCycleReachable hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hle : d s ≤ 0 := by
      simpa only [walkWeight_nil, WithTop.coe_zero] using
        (hd s).2 (Or.inr ⟨(Quiver.Path.nil : Walk adj s s), rfl⟩)
    rcases (hd s).1 with htop | ⟨c, hc⟩
    · exact absurd (htop ▸ hle) (by simp)
    · have hnonneg : 0 ≤ walkWeight c :=
        not_lt.1 fun hlt => hneg ⟨s, ⟨Quiver.Path.nil⟩, c, hlt⟩
      dsimp only at hc
      exact le_antisymm hle (by rw [← hc]; exact WithTop.coe_le_coe.2 hnonneg)
  · intro u v w huv
    by_cases hu : d u = ⊤
    · rw [hu, WithTop.top_add]
      exact le_top
    · rcases (hd u).1 with htop | ⟨p, hp⟩
      · exact absurd htop hu
      · have hle : d v ≤ ((walkWeight (p.snoc huv) : W) : WithTop W) :=
          (hd v).2 (Or.inr ⟨p.snoc huv, rfl⟩)
        dsimp only at hp
        rwa [walkWeight_snoc, WithTop.coe_add, hp] at hle
  · intro v hreach
    obtain ⟨p⟩ := reachable_iff_nonempty_walk.1 hreach
    have hv_fin : d v ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top ((hd v).2 (Or.inr ⟨p, rfl⟩))
    rcases (hd v).1 with htop | ⟨q, hq⟩
    · exact absurd htop hv_fin
    · dsimp only at hq
      exact tightReachable_iff_exists_walk.2
        ⟨q, isTightWalk_of_walkWeight_eq_shortestDist hd q hq.symm⟩
  · intro v hnot
    rcases (hd v).1 with htop | ⟨p, _⟩
    · exact htop
    · exact absurd (Reachable.of_walk p) hnot

/-- Exact equivalence between Constraints (1)–(4) and the shortest-path property. -/
theorem satisfiesConstraints_iff_isShortestDist {adj : V → List (V × W)} {s : V}
    {D : V → WithTop W} :
    SatisfiesConstraints adj s D ↔ ∀ v, IsShortestDist adj s v (D v) :=
  ⟨fun h => (satisfiesConstraints_implies_isShortestDist h).2,
    isShortestDist_implies_satisfiesConstraints⟩

variable [DecidableEq V]

/-- **Correctness Lemma 1 (algorithmic rejection under reachable negative cycles,
`main.tex:211-218`)**: if a negative cycle is reachable from `s`, Algorithm 1 rejects every
certificate `D`. -/
theorem lemma1_negCycleReachable_certify_false {adj : V → List (V × W)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) {s : V} (hneg : NegCycleReachable adj s) (D : V → WithTop W) :
    certify adj vs s D = false := by
  cases h : certify adj vs s D with
  | false => rfl
  | true =>
    exact absurd ((certify_eq_true_iff_satisfiesConstraints hvs s D).1 h)
      (lemma1_negCycleReachable_not_satisfiesConstraints hneg D)

/-- **Correctness Lemma 2 (`main.tex:220-245`)**: if Algorithm 1 accepts the certificate `D`, then
no negative cycle is reachable from `s` and `D v` is the true shortest-path distance from `s` to
`v` for every vertex `v`. -/
theorem lemma2_certify_accept_isShortestDist {adj : V → List (V × W)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) {s : V} {D : V → WithTop W}
    (hacc : certify adj vs s D = true) :
    ¬ NegCycleReachable adj s ∧ ∀ v, IsShortestDist adj s v (D v) :=
  satisfiesConstraints_implies_isShortestDist
    ((certify_eq_true_iff_satisfiesConstraints hvs s D).1 hacc)

/-- **Correctness Lemma 2 (equality with true shortest-path distances, `main.tex:220-222`)**: if
Algorithm 1 accepts `D` and `d` gives the true shortest-path distances from `s`, then
`D v = d v` for every vertex `v`. -/
theorem lemma2_certify_accept_eq_dist {adj : V → List (V × W)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) {s : V} {D d : V → WithTop W}
    (hd : ∀ v, IsShortestDist adj s v (d v))
    (hacc : certify adj vs s D = true) (v : V) :
    D v = d v :=
  ((lemma2_certify_accept_isShortestDist hvs hacc).2 v).unique (hd v)

/-- **Correctness Lemma 3 (`main.tex:248-260`)**: if `d` gives the true shortest-path distances
from `s` and Algorithm 1 rejects `D`, then there exists a vertex `v` where `D v ≠ d v`. -/
theorem lemma3_certify_reject_exists_ne {adj : V → List (V × W)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) {s : V} {D d : V → WithTop W}
    (hd : ∀ v, IsShortestDist adj s v (d v))
    (hrej : certify adj vs s D = false) :
    ∃ v, D v ≠ d v := by
  by_contra hno
  push Not at hno
  have heq : D = d := funext hno
  have hacc : certify adj vs s D = true :=
    (certify_eq_true_iff_satisfiesConstraints hvs s D).2
      (heq ▸ isShortestDist_implies_satisfiesConstraints hd)
  rw [hacc] at hrej
  exact Bool.false_ne_true hrej.symm

/-- **Combined Soundness and Completeness (Lemmas 2–3)**: Algorithm 1 accepts `D` if and only if
`D v` is the true shortest-path weight from `s` to `v` for every vertex `v`. -/
theorem certify_eq_true_iff_isShortestDist {adj : V → List (V × W)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) (s : V) (D : V → WithTop W) :
    certify adj vs s D = true ↔ ∀ v, IsShortestDist adj s v (D v) :=
  (certify_eq_true_iff_satisfiesConstraints hvs s D).trans
    satisfiesConstraints_iff_isShortestDist

/-- **Connection to Bellman–Ford (`Cslib.Algorithms.Lean.BellmanFord.bellmanFord`)**:
Algorithm 1 accepts `D` if and only if Bellman–Ford succeeds with distance function `D`. -/
theorem certify_eq_true_iff_bellmanFord_eq_some {adj : V → List (V × W)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) (s : V) (D : V → WithTop W) :
    certify adj vs s D = true ↔ bellmanFord adj vs s = some D := by
  rw [certify_eq_true_iff_isShortestDist hvs s D]
  constructor
  · intro hD
    have hneg : ¬ NegCycleReachable adj s := isShortestDist_implies_not_negCycleReachable hD
    rw [bellmanFord_eq_some hvs hneg, Option.some.injEq]
    funext v
    have hbf : IsShortestDist adj s v (distances adj vs s v) :=
      isShortestDist_of_bellmanFord_eq_some hvs (bellmanFord_eq_some hvs hneg) v
    exact hbf.unique (hD v)
  · intro hbf v
    exact isShortestDist_of_bellmanFord_eq_some hvs hbf v

end CorrectnessLemmas

/-! ### Formalization-Note Counterexamples and Non-Degenerate Witnesses -/

section CounterexamplesAndWitnesses

/-- Adjacency lists for the 3-vertex `ℝ`-weighted counterexample to the literal global statement
of Lemma 1 (`main.tex:211-214`): source `0` is isolated while `1 ↔ 2` forms an unreachable
negative cycle `1 → 2 → 1` of weight `1 + (-2) = -1`. -/
def unreachableNegCycleAdj : Fin 3 → List (Fin 3 × ℝ)
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [(⟨2, by decide⟩, 1)]
  | ⟨2, _⟩ => [(⟨1, by decide⟩, -2)]

/-- Certificate for `unreachableNegCycleAdj`: `D[0] = 0`, `D[1] = ∞`, `D[2] = ∞`. -/
def unreachableNegCycleCert : Fin 3 → WithTop ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => ⊤
  | ⟨2, _⟩ => ⊤

/-- **Counterexample to the literal global statement of Lemma 1 (`main.tex:211-214`)**:
`unreachableNegCycleAdj` has a negative cycle `1 → 2 → 1` of weight `-1 < 0`, yet under
`unreachableNegCycleCert` (`D[0] = 0, D[1] = D[2] = ∞`) no arc satisfies `D[v] > D[u] + l(u, v)`,
all constraints (1)–(4) hold, and Algorithm 1 accepts the certificate (`certify = true`). -/
theorem lemma1_literal_unreachable_negCycle_counterexample :
    HasNegativeCycle unreachableNegCycleAdj ∧
    (∀ u v w, (v, w) ∈ unreachableNegCycleAdj u →
      unreachableNegCycleCert v ≤ unreachableNegCycleCert u + w) ∧
    SatisfiesConstraints unreachableNegCycleAdj 0 unreachableNegCycleCert ∧
    certify unreachableNegCycleAdj (List.finRange 3) 0 unreachableNegCycleCert = true := by
  have h12 : ((2 : Fin 3), (1 : ℝ)) ∈ unreachableNegCycleAdj 1 := by
    simp [unreachableNegCycleAdj]
  have h21 : ((1 : Fin 3), (-2 : ℝ)) ∈ unreachableNegCycleAdj 2 := by
    simp [unreachableNegCycleAdj]
  have hcyc : HasNegativeCycle unreachableNegCycleAdj := by
    rw [hasNegativeCycle_iff]
    refine ⟨1,
      Walk.snoc (Walk.snoc (Quiver.Path.nil : Walk unreachableNegCycleAdj 1 1) h12) h21, ?_⟩
    simp only [walkWeight_snoc, walkWeight_nil]
    norm_num
  have hrel : ∀ u v w, (v, w) ∈ unreachableNegCycleAdj u →
      unreachableNegCycleCert v ≤ unreachableNegCycleCert u + w := by
    intro u v w huv
    fin_cases u
    · simp only [unreachableNegCycleAdj, List.not_mem_nil] at huv
    · simp only [unreachableNegCycleAdj, List.mem_singleton, Prod.mk.injEq] at huv
      rcases huv with ⟨rfl, rfl⟩
      simp [unreachableNegCycleCert]
    · simp only [unreachableNegCycleAdj, List.mem_singleton, Prod.mk.injEq] at huv
      rcases huv with ⟨rfl, rfl⟩
      simp [unreachableNegCycleCert]
  have hreach_iff : ∀ v : Fin 3, Reachable unreachableNegCycleAdj 0 v ↔ v = 0 := by
    intro v
    constructor
    · intro hr
      obtain ⟨p⟩ := reachable_iff_nonempty_walk.1 hr
      clear hr
      induction p using Walk.induction with
      | nil => rfl
      | snoc p h ih =>
        rw [ih] at h
        simp [unreachableNegCycleAdj] at h
    · rintro rfl
      exact Reachable.refl _ _
  have hsat : SatisfiesConstraints unreachableNegCycleAdj 0 unreachableNegCycleCert := by
    refine ⟨rfl, hrel, ?_, ?_⟩
    · intro v hr
      rw [(hreach_iff v).1 hr]
      exact TightReachable.refl _ _ _
    · intro v hnr
      have hv0 : v ≠ 0 := fun h => hnr ((hreach_iff v).2 h)
      fin_cases v
      · exact absurd rfl hv0
      · rfl
      · rfl
  exact ⟨hcyc, hrel, hsat,
    (certify_eq_true_iff_satisfiesConstraints List.mem_finRange 0 unreachableNegCycleCert).2 hsat⟩

/-- Adjacency lists for a 3-vertex `ℝ`-weighted graph with a reachable negative cycle
`0 → 1 ↔ 2` (`0 → 1` weight `1`, `1 → 2` weight `1`, `2 → 1` weight `-2`). -/
def reachableNegCycleAdj : Fin 3 → List (Fin 3 × ℝ)
  | ⟨0, _⟩ => [(⟨1, by decide⟩, 1)]
  | ⟨1, _⟩ => [(⟨2, by decide⟩, 1)]
  | ⟨2, _⟩ => [(⟨1, by decide⟩, -2)]

/-- **Counterexample to locating the violated arc on the cycle without finiteness
(`main.tex:211-214`)**: in `reachableNegCycleAdj`, the negative cycle `1 → 2 → 1` is reachable
from `0`, yet for `D = (0, ∞, ∞)` no arc on the cycle violates Equation (2) (the violation occurs
instead on the incoming arc `(0, 1, 1)`), and Algorithm 1 rejects every certificate `D`. -/
theorem lemma1_literal_reachable_negCycle_offCycle_counterexample :
    NegCycleReachable reachableNegCycleAdj 0 ∧
    unreachableNegCycleCert 0 = 0 ∧
    Reachable reachableNegCycleAdj 0 1 ∧
    (∃ c : Walk reachableNegCycleAdj 1 1, walkWeight c < 0 ∧
      ∀ u v w, Walk.HasArc c u v w →
        unreachableNegCycleCert v ≤ unreachableNegCycleCert u + w) ∧
    (∀ D : Fin 3 → WithTop ℝ, certify reachableNegCycleAdj (List.finRange 3) 0 D = false) := by
  have h01 : ((1 : Fin 3), (1 : ℝ)) ∈ reachableNegCycleAdj 0 := by simp [reachableNegCycleAdj]
  have h12 : ((2 : Fin 3), (1 : ℝ)) ∈ reachableNegCycleAdj 1 := by simp [reachableNegCycleAdj]
  have h21 : ((1 : Fin 3), (-2 : ℝ)) ∈ reachableNegCycleAdj 2 := by simp [reachableNegCycleAdj]
  let c₁ : Walk reachableNegCycleAdj 1 2 :=
    Walk.snoc (Quiver.Path.nil : Walk reachableNegCycleAdj 1 1) h12
  let c : Walk reachableNegCycleAdj 1 1 := Walk.snoc c₁ h21
  have hc_neg : walkWeight c < 0 := by
    simp only [c, c₁, walkWeight_snoc, walkWeight_nil]
    norm_num
  have hp01 : Reachable reachableNegCycleAdj 0 1 :=
    Reachable.of_walk (Walk.snoc (Quiver.Path.nil : Walk reachableNegCycleAdj 0 0) h01)
  have hneg_reach : NegCycleReachable reachableNegCycleAdj 0 :=
    ⟨1, ⟨Walk.snoc (Quiver.Path.nil : Walk reachableNegCycleAdj 0 0) h01⟩, c, hc_neg⟩
  refine ⟨hneg_reach, rfl, hp01, ⟨c, hc_neg, ?_⟩, fun D =>
    lemma1_negCycleReachable_certify_false List.mem_finRange hneg_reach D⟩
  intro u v w ha
  rcases (Walk.hasArc_snoc c₁ h21).1 ha with ha1 | ⟨rfl, rfl, rfl⟩
  · rcases (Walk.hasArc_snoc (Quiver.Path.nil : Walk reachableNegCycleAdj 1 1) h12).1 ha1 with
      ha0 | ⟨rfl, rfl, rfl⟩
    · exact False.elim ((Walk.hasArc_nil).1 ha0)
    · simp [unreachableNegCycleCert]
  · simp [unreachableNegCycleCert]

/-- **Clarification witness for Equation (3) (`main.tex:156-159`)**:
on the 2-vertex edgeless `ℝ`-weighted graph with source `0` and unreachable vertex `1`, the
true shortest-path distance `D = (0, ∞)` satisfies `SatisfiesConstraints`, `IsShortestDist`,
and `certify = true`, yet cannot satisfy `LiteralReachabilityConstraint` because vertex `1` is
not reachable from `0`. -/
theorem equation3_literal_unscoped_counterexample :
    let adj : Fin 2 → List (Fin 2 × ℝ) := fun _ => []
    let D : Fin 2 → WithTop ℝ := fun v => if v = 0 then 0 else ⊤
    SatisfiesConstraints adj 0 D ∧
    (∀ v, IsShortestDist adj 0 v (D v)) ∧
    certify adj (List.finRange 2) 0 D = true ∧
    ¬ LiteralReachabilityConstraint adj 0 D := by
  intro adj D
  have hreach_iff : ∀ v : Fin 2, Reachable adj 0 v ↔ v = 0 := by
    intro v
    constructor
    · intro hr
      obtain ⟨p⟩ := reachable_iff_nonempty_walk.1 hr
      induction p using Walk.induction with
      | nil => rfl
      | snoc _ h _ => simp [adj] at h
    · rintro rfl
      exact Reachable.refl _ _
  have hsat : SatisfiesConstraints adj 0 D := by
    refine ⟨by simp [D], by simp [adj], ?_, ?_⟩
    · intro v hr
      rw [(hreach_iff v).1 hr]
      exact TightReachable.refl _ _ _
    · intro v hnr
      have hv0 : v ≠ 0 := fun h => hnr ((hreach_iff v).2 h)
      simp [D, hv0]
  refine ⟨hsat, (satisfiesConstraints_implies_isShortestDist hsat).2,
    (certify_eq_true_iff_satisfiesConstraints List.mem_finRange 0 D).2 hsat, ?_⟩
  intro hlit
  have h1 : Reachable adj 0 1 := (literalReachabilityConstraint_iff.1 hlit 1).reachable
  have h01 : (1 : Fin 2) = 0 := (hreach_iff 1).1 h1
  exact (by decide : (1 : Fin 2) ≠ 0) h01

/-- Non-degenerate 5-vertex `ℝ`-weighted graph with positive (`3`, `1`), negative (`-5`), and
zero (`0`, `0`) arc weights, a zero-weight cycle `2 ↔ 3`, and an unreachable vertex `4`. -/
def witnessGraphAdj : Fin 5 → List (Fin 5 × ℝ)
  | ⟨0, _⟩ => [(⟨1, by decide⟩, 3), (⟨2, by decide⟩, 1)]
  | ⟨1, _⟩ => [(⟨2, by decide⟩, -5)]
  | ⟨2, _⟩ => [(⟨3, by decide⟩, 0)]
  | ⟨3, _⟩ => [(⟨2, by decide⟩, 0)]
  | ⟨4, _⟩ => []

/-- True shortest-path distances from `0` in `witnessGraphAdj`:
`d[0] = 0`, `d[1] = 3`, `d[2] = -2`, `d[3] = -2`, `d[4] = ∞`. -/
def witnessTrueDist : Fin 5 → WithTop ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => (3 : ℝ)
  | ⟨2, _⟩ => (-2 : ℝ)
  | ⟨3, _⟩ => (-2 : ℝ)
  | ⟨4, _⟩ => ⊤

/-- Incorrect certificate on `witnessGraphAdj` obtained by perturbing `D[2]` to `1`. -/
def witnessWrongCert : Fin 5 → WithTop ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => (3 : ℝ)
  | ⟨2, _⟩ => (1 : ℝ)
  | ⟨3, _⟩ => (-2 : ℝ)
  | ⟨4, _⟩ => ⊤

/-- **Unconditional non-degenerate intended-domain witness**: `witnessGraphAdj` has positive,
negative, and zero arc weights, a zero-weight cycle `2 ↔ 3`, and an unreachable vertex `4`;
Algorithm 1 accepts `witnessTrueDist` (`IsShortestDist` holds at every vertex) within
`2 * 5 + 5 + 1 = 16` elementary steps and rejects `witnessWrongCert` (which differs from
`witnessTrueDist` at vertex `2`). -/
theorem witness_signed_weights_zero_cycle_unreachable :
    ¬ NegCycleReachable witnessGraphAdj 0 ∧
    (∀ v, IsShortestDist witnessGraphAdj 0 v (witnessTrueDist v)) ∧
    SatisfiesConstraints witnessGraphAdj 0 witnessTrueDist ∧
    certify witnessGraphAdj (List.finRange 5) 0 witnessTrueDist = true ∧
    certifySteps witnessGraphAdj (List.finRange 5) 0 witnessTrueDist ≤ 16 ∧
    certify witnessGraphAdj (List.finRange 5) 0 witnessWrongCert = false ∧
    witnessWrongCert 2 ≠ witnessTrueDist 2 := by
  have h01 : ((1 : Fin 5), (3 : ℝ)) ∈ witnessGraphAdj 0 := by simp [witnessGraphAdj]
  have h12 : ((2 : Fin 5), (-5 : ℝ)) ∈ witnessGraphAdj 1 := by simp [witnessGraphAdj]
  have h23 : ((3 : Fin 5), (0 : ℝ)) ∈ witnessGraphAdj 2 := by simp [witnessGraphAdj]
  have hrel : ∀ u v w, (v, w) ∈ witnessGraphAdj u →
      witnessTrueDist v ≤ witnessTrueDist u + w := by
    intro u v w huv
    fin_cases u
    · simp only [witnessGraphAdj, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [witnessTrueDist]
      · simp only [witnessTrueDist, zero_add, WithTop.coe_le_coe]; norm_num
    · simp only [witnessGraphAdj, List.mem_singleton, Prod.mk.injEq] at huv
      rcases huv with ⟨rfl, rfl⟩
      simp only [witnessTrueDist, ← WithTop.coe_add, WithTop.coe_le_coe]; norm_num
    · simp only [witnessGraphAdj, List.mem_singleton, Prod.mk.injEq] at huv
      rcases huv with ⟨rfl, rfl⟩
      simp [witnessTrueDist]
    · simp only [witnessGraphAdj, List.mem_singleton, Prod.mk.injEq] at huv
      rcases huv with ⟨rfl, rfl⟩
      simp [witnessTrueDist]
    · simp only [witnessGraphAdj, List.not_mem_nil] at huv
  have hnot4 : ¬ Reachable witnessGraphAdj 0 4 := by
    intro hr
    obtain ⟨p⟩ := reachable_iff_nonempty_walk.1 hr
    have hinv : ∀ {v : Fin 5}, Walk witnessGraphAdj 0 v → v ≠ 4 := by
      intro v q
      induction q using Walk.induction with
      | nil => decide
      | @snoc u _ _ q h _ =>
        intro h4
        subst h4
        fin_cases u <;> simp [witnessGraphAdj] at h
    exact hinv p rfl
  have ht0 : TightReachable witnessGraphAdj witnessTrueDist 0 0 :=
    TightReachable.refl _ _ _
  have ht1 : TightReachable witnessGraphAdj witnessTrueDist 0 1 :=
    ht0.snoc h01 (by simp [witnessTrueDist])
  have ht2 : TightReachable witnessGraphAdj witnessTrueDist 0 2 :=
    ht1.snoc h12 (by simp only [witnessTrueDist, ← WithTop.coe_add, WithTop.coe_eq_coe]; norm_num)
  have ht3 : TightReachable witnessGraphAdj witnessTrueDist 0 3 :=
    ht2.snoc h23 (by simp [witnessTrueDist])
  have hsat : SatisfiesConstraints witnessGraphAdj 0 witnessTrueDist := by
    refine ⟨rfl, hrel, ?_, ?_⟩
    · intro v hr
      fin_cases v
      · exact ht0
      · exact ht1
      · exact ht2
      · exact ht3
      · exact absurd hr hnot4
    · intro v hnr
      fin_cases v
      · exact absurd ht0.reachable hnr
      · exact absurd ht1.reachable hnr
      · exact absurd ht2.reachable hnr
      · exact absurd ht3.reachable hnr
      · rfl
  have ⟨hno_neg, hdist⟩ := satisfiesConstraints_implies_isShortestDist hsat
  have hacc : certify witnessGraphAdj (List.finRange 5) 0 witnessTrueDist = true :=
    (certify_eq_true_iff_satisfiesConstraints List.mem_finRange 0 witnessTrueDist).2 hsat
  have hsteps : certifySteps witnessGraphAdj (List.finRange 5) 0 witnessTrueDist ≤ 16 := by
    have hb := complexity_lemma1_fin_steps_le witnessGraphAdj 0 witnessTrueDist
    have hsum : (∑ u : Fin 5, (witnessGraphAdj u).length) = 5 := by
      simp [Fin.sum_univ_five, witnessGraphAdj]
    omega
  have hne : witnessWrongCert 2 ≠ witnessTrueDist 2 := by
    simp only [witnessWrongCert, witnessTrueDist, ne_eq, WithTop.coe_eq_coe]
    norm_num
  have hrej : certify witnessGraphAdj (List.finRange 5) 0 witnessWrongCert = false := by
    cases hc : certify witnessGraphAdj (List.finRange 5) 0 witnessWrongCert with
    | false => rfl
    | true =>
      exact absurd (lemma2_certify_accept_eq_dist List.mem_finRange hdist hc 2) hne
  exact ⟨hno_neg, hdist, hsat, hacc, hsteps, hrej, hne⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2412_06121
