module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Fonseca Faraj, Ernestine Großmann,
   Felix Joos, Thomas Möller, Christian Schulz, "Engineering Weighted Connectivity Augmentation
   Algorithms", arXiv:2402.07753, https://arxiv.org/abs/2402.07753. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07753.LocalSearch

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 4 Complexity Analysis and `C_5` Counterexample for `LS(k)`

This module completes the formalization of Theorem 4 (`thm:ls`,
`main.tex`, lines 557–566) of Faraj, Großmann, Joos, Möller, and
Schulz, *Engineering Weighted Connectivity Augmentation Algorithms* (`arXiv:2402.07753`):

- General cycle-graph cactus theorem `cycleGraph_isCactus` and `cycleGraph_isCycleEdge` (`n ≥ 3`).
- Compiling counterexample `ls_recomputations_exceed_card_verts` on `C_5` (`|V_c| = 5`,
  `k_conn = 2`) with distinct positive weights and exact `t = 2` disjoint MST reduction
  (`c5_reduceLinkSet_eq`), proving that every tie-breaking execution of `LS(3)` performs
  `6 > 5 = |V_c|` re-computations of `X` (disproving the claim *"at most `|V_c|` re-computations
  of the set `X`"* at `main.tex:564`).
- Sharp asymptotic complexity bounds via `Cslib.CostIsBigO`:
  - `ls_general_costIsBigO`: `O((R + 1) · |V_c| · (|V_c|^(⌊k/2⌋) · Δ² + |V_c|^(⌈k/2⌉)))`,
  - `ls_boundedSwaps_costIsBigO`: exact Theorem 4 bound whenever `R ≤ cR · |V_c|`,
  - `ls_unitCost_costIsBigO`, `ls3_unitCost_costIsBigO`, `ls5_unitCost_costIsBigO`:
    unconditional Theorem 4 and its `LS(3)` / `LS(5)` corollaries (`main.tex:559`) under uniform
    positive link weights (matching Figure 2, `main.tex:461`).
-/

namespace Papers.arxiv_2402_07753

open Cslib.WeightedCut Cslib.Algorithms.Lean.MaxFlow

public section

/-! ### Cycle Graph Cactus Lemma (shared by `C_5` counterexample and Figure 2 `C_8`) -/

section CycleGraphCactus

/-- The `n`-vertex cycle graph `C_n` on `Fin n` (`n ≥ 3`). -/
@[expose] def cycleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, Or.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Decidability of adjacency in `cycleGraph n`. -/
instance instDecidableRelCycleGraph (n : ℕ) : DecidableRel (cycleGraph n).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

/-- `cycleGraph n` is connected for `n ≥ 1`. -/
theorem cycleGraph_connected {n : ℕ} (hn : 1 ≤ n) : (cycleGraph n).Connected := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  have hreach0 : ∀ (m : ℕ) (hm : m < n), (cycleGraph n).Reachable ⟨0, by omega⟩ ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      intro hm
      have hadj : (cycleGraph n).Adj ⟨m, by omega⟩ ⟨m + 1, hm⟩ :=
        ⟨fun h => by simp [Fin.ext_iff] at h, Or.inl (Nat.mod_eq_of_lt hm)⟩
      exact (ih (by omega)).trans hadj.reachable
  exact (hreach0 u.val u.isLt).symm.trans (hreach0 v.val v.isLt)

/-- Every vertex in `cycleGraph n` (`n ≥ 3`) has degree at most `2`. -/
theorem cycleGraph_degree_le_two {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (cycleGraph n).degree v ≤ 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let nxt : Fin n := ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let prv : Fin n := ⟨(v.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  have hsub : (cycleGraph n).neighborFinset v ⊆ {nxt, prv} := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, nxt, prv]
    rcases hw.2 with h1 | h2
    · left; exact h1.symm
    · right
      have hv := v.isLt
      have hw' := w.isLt
      by_cases hw1 : w.val + 1 < n
      · rw [Nat.mod_eq_of_lt hw1] at h2
        have : v.val + n - 1 = w.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hw']
      · have hwn : w.val + 1 = n := by omega
        rw [hwn, Nat.mod_self] at h2
        have : v.val + n - 1 = w.val := by omega
        rw [this, Nat.mod_eq_of_lt hw']
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Any cycle in `cycleGraph n` (`n ≥ 3`) traverses every edge of `cycleGraph n`. -/
theorem cycleGraph_cycle_edges_eq {n : ℕ} (hn : 3 ≤ n) {v : Fin n}
    {c : (cycleGraph n).Walk v v} (hc : c.IsCycle) :
    c.edges.toFinset = (cycleGraph n).edgeFinset := by
  have hclosed : ∀ x y : Fin n, x ∈ c.support → (cycleGraph n).Adj x y →
      s(x, y) ∈ c.edges ∧ y ∈ c.support := by
    intro x y hx hxy
    let c' := c.rotate x hx
    have hc' : c'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hx).mpr hc
    have hne : ¬ c'.Nil := hc'.not_nil
    let a := c'.snd
    let b := c'.penultimate
    have ha_adj : (cycleGraph n).Adj x a := c'.adj_snd hne
    have hb_adj : (cycleGraph n).Adj x b := by
      have hrev := c'.reverse.adj_snd hc'.reverse.not_nil
      simpa [SimpleGraph.Walk.snd_reverse] using hrev
    have hab_ne : a ≠ b := by
      intro hab
      have hlen : 3 ≤ c'.length := hc'.three_le_length
      have hnd_e : c'.edges.Nodup := hc'.edges_nodup
      cases hce : c' with
      | nil => exact absurd hce hc'.ne_nil
      | @cons _ v1 _ h1 p1 =>
        have ha_eq : a = v1 := by simp [a, hce]
        rw [hce, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd_e
        have hlen_p1 : 2 ≤ p1.length := by
          rw [hce, SimpleGraph.Walk.length_cons] at hlen
          omega
        have hp1_ne : p1.edges ≠ [] := by
          intro h
          have hl := p1.length_edges
          rw [h, List.length_nil] at hl
          omega
        have hrev_head : s(x, b) ∈ p1.edges := by
          have hrev_eq : c'.reverse.edges = p1.edges.reverse ++ [s(x, a)] := by
            rw [SimpleGraph.Walk.edges_reverse, hce, SimpleGraph.Walk.edges_cons, List.reverse_cons]
            simp [a, hce]
          have hpen : b = c'.reverse.snd := (SimpleGraph.Walk.snd_reverse c').symm
          have hrev_cons : ∃ tl, c'.reverse.edges = s(x, b) :: tl := by
            rw [hpen]
            cases hr : c'.reverse with
            | nil => exact absurd hr hc'.reverse.ne_nil
            | cons _ p2 => exact ⟨p2.edges, by simp⟩
          rcases hrev_cons with ⟨tl, htl⟩
          cases hpr : p1.edges.reverse with
          | nil =>
            have : p1.edges = [] := List.reverse_eq_nil_iff.mp hpr
            exact absurd this hp1_ne
          | cons e0 es0 =>
            rw [hpr, List.cons_append] at hrev_eq
            rw [htl] at hrev_eq
            have he0 : s(x, b) = e0 := (List.cons.inj hrev_eq).1
            have : e0 ∈ p1.edges.reverse := by rw [hpr]; exact List.mem_cons_self
            rw [List.mem_reverse] at this
            rwa [he0]
        have : s(x, a) ∈ p1.edges := hab ▸ hrev_head
        rw [ha_eq] at this
        exact hnd_e.1 this
    have hsub2 : ({a, b} : Finset (Fin n)) ⊆ (cycleGraph n).neighborFinset x := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact ha_adj
      · exact hb_adj
    have hcard_eq : ({a, b} : Finset (Fin n)).card = ((cycleGraph n).neighborFinset x).card := by
      have h2 := Finset.card_pair hab_ne
      have hle := Finset.card_le_card hsub2
      have hdeg := cycleGraph_degree_le_two hn x
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
      omega
    have heq_nbrs : (cycleGraph n).neighborFinset x = {a, b} :=
      (Finset.eq_of_subset_of_card_le hsub2 hcard_eq.ge).symm
    have hy_in : y ∈ ({a, b} : Finset (Fin n)) := by
      rw [← heq_nbrs, SimpleGraph.mem_neighborFinset]
      exact hxy
    have ha_edge : s(x, a) ∈ c'.edges := by
      change s(x, c'.snd) ∈ c'.edges
      cases hc'eq : c' with
      | nil => exact absurd hc'eq hc'.ne_nil
      | cons _ _ => simp
    have hb_edge : s(x, b) ∈ c'.edges := by
      change s(x, c'.penultimate) ∈ c'.edges
      rw [← SimpleGraph.Walk.snd_reverse]
      have hr : s(x, c'.reverse.snd) ∈ c'.reverse.edges := by
        cases h : c'.reverse with
        | nil => exact absurd h hc'.reverse.ne_nil
        | cons _ _ => simp
      simpa [SimpleGraph.Walk.edges_reverse] using hr
    have hrot_mem : ∀ e, e ∈ c'.edges ↔ e ∈ c.edges :=
      fun _ => (SimpleGraph.Walk.rotate_edges c x hx).mem_iff
    have hy_edge : s(x, y) ∈ c.edges := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
      rcases hy_in with rfl | rfl
      · exact (hrot_mem _).mp ha_edge
      · exact (hrot_mem _).mp hb_edge
    exact ⟨hy_edge, c.snd_mem_support_of_mem_edges hy_edge⟩
  have hall_verts : ∀ w : Fin n, w ∈ c.support := by
    intro w
    obtain ⟨p⟩ := (cycleGraph_connected (by omega)) v w
    have hwalk : ∀ {a b : Fin n} (q : (cycleGraph n).Walk a b),
        a ∈ c.support → b ∈ c.support := by
      intro a b q
      induction q with
      | nil => exact id
      | cons hxy _ ih => intro ha; exact ih (hclosed _ _ ha hxy).2
    exact hwalk p c.start_mem_support
  ext e
  simp only [List.mem_toFinset, SimpleGraph.mem_edgeFinset]
  constructor
  · exact fun he => c.edges_subset_edgeSet he
  · intro he
    induction e using Sym2.ind with
    | _ x y => exact (hclosed x y (hall_verts x) he).1

/-- Every `n`-cycle (`n ≥ 3`) is a cactus graph. -/
theorem cycleGraph_isCactus {n : ℕ} (hn : 3 ≤ n) : IsCactus (cycleGraph n) where
  connected := cycleGraph_connected (by omega)
  cycles_inter_subsingleton := fun _ _ p q hp hq hne => by
    exfalso
    apply hne
    ext e
    have hp' := cycleGraph_cycle_edges_eq hn hp
    have hq' := cycleGraph_cycle_edges_eq hn hq
    have h1 : e ∈ p.edgeSet ↔ e ∈ p.edges.toFinset := by
      simp [SimpleGraph.Walk.edgeSet]
    have h2 : e ∈ q.edgeSet ↔ e ∈ q.edges.toFinset := by
      simp [SimpleGraph.Walk.edgeSet]
    rw [h1, h2, hp', hq']

private theorem cycleGraph_adj_succ {n m : ℕ} (hm : m + 1 < n) :
    (cycleGraph n).Adj ⟨m, by omega⟩ ⟨m + 1, hm⟩ :=
  ⟨fun h => by simp [Fin.ext_iff] at h, Or.inl (Nat.mod_eq_of_lt hm)⟩

private def cycleWalk {n : ℕ} (hn : 3 ≤ n) :
    ∀ (m : ℕ) (_hm : m < n), (cycleGraph n).Walk ⟨0, by omega⟩ ⟨m, by omega⟩
  | 0, _ => SimpleGraph.Walk.nil
  | m + 1, hm =>
    (cycleWalk hn m (by omega)).concat (cycleGraph_adj_succ hm)

private theorem cycleWalk_support_le {n : ℕ} (hn : 3 ≤ n) :
    ∀ (m : ℕ) (hm : m < n) (x : Fin n), x ∈ (cycleWalk hn m hm).support → x.val ≤ m := by
  intro m
  induction m with
  | zero =>
    intro hm x hx
    simp only [cycleWalk, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact le_rfl
  | succ m ih =>
    intro hm x hx
    unfold cycleWalk at hx
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx
    rcases hx with h1 | rfl
    · exact (ih (by omega) x h1).trans (Nat.le_succ _)
    · exact le_rfl

private theorem cycleWalk_isPath {n : ℕ} (hn : 3 ≤ n) :
    ∀ (m : ℕ) (hm : m < n), (cycleWalk hn m hm).IsPath := by
  intro m
  induction m with
  | zero => intro _; exact SimpleGraph.Walk.IsPath.nil
  | succ m ih =>
    intro hm
    have hnot : (⟨m + 1, hm⟩ : Fin n) ∉ (cycleWalk hn m (by omega)).support := fun hmem => by
      have h := cycleWalk_support_le hn m (by omega) _ hmem
      dsimp only at h
      omega
    have hih := ih (by omega)
    rw [SimpleGraph.Walk.isPath_def]
    unfold cycleWalk
    rw [SimpleGraph.Walk.support_concat]
    exact List.nodup_append.mpr ⟨hih.support_nodup, List.nodup_singleton _,
      fun a ha b hb => by rw [List.mem_singleton.mp hb]; exact fun h => hnot (h ▸ ha)⟩

private theorem cycleWalk_edges_diff {n : ℕ} (hn : 3 ≤ n) :
    ∀ (m : ℕ) (hm : m < n) (a b : Fin n),
      s(a, b) ∈ (cycleWalk hn m hm).edges → a.val + 1 = b.val ∨ b.val + 1 = a.val := by
  intro m
  induction m with
  | zero => intro _ _ _ h; simp [cycleWalk] at h
  | succ m ih =>
    intro hm a b hab
    unfold cycleWalk at hab
    rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hab
    rcases hab with h1 | h2
    · exact ih (by omega) a b h1
    · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Every edge of `cycleGraph n` (`n ≥ 3`) is a cycle edge. -/
theorem cycleGraph_isCycleEdge {n : ℕ} (hn : 3 ≤ n) {e : Sym2 (Fin n)}
    (he : e ∈ (cycleGraph n).edgeSet) : IsCycleEdge (cycleGraph n) e := by
  let p := cycleWalk hn (n - 1) (by omega)
  have hp : p.IsPath := cycleWalk_isPath hn (n - 1) (by omega)
  have hclose : (cycleGraph n).Adj ⟨n - 1, by omega⟩ ⟨0, by omega⟩ := by
    refine ⟨fun h => by simp [Fin.ext_iff] at h; omega, Or.inl ?_⟩
    have : n - 1 + 1 = n := by omega
    rw [this, Nat.mod_self]
  let c : (cycleGraph n).Walk ⟨0, by omega⟩ ⟨0, by omega⟩ :=
    SimpleGraph.Walk.cons hclose.symm p.reverse
  have hnot_edge : s(⟨0, by omega⟩, ⟨n - 1, by omega⟩) ∉ p.reverse.edges := by
    rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
    intro hmem
    have hdiff := cycleWalk_edges_diff hn (n - 1) (by omega) _ _ hmem
    dsimp only at hdiff
    omega
  have hc : c.IsCycle := SimpleGraph.Path.cons_isCycle ⟨p.reverse, hp.reverse⟩ hclose.symm hnot_edge
  have he_in : e ∈ c.edges := by
    rw [← List.mem_toFinset, cycleGraph_cycle_edges_eq hn hc, SimpleGraph.mem_edgeFinset]
    exact he
  exact (isCycleEdge_iff_exists_cycle (cycleGraph n) e).mpr ⟨⟨0, by omega⟩, c, hc, he_in⟩

end CycleGraphCactus

/-! ### Compiling Counterexample to the `≤ |V_c|` Re-Computation Claim (`main.tex:564`) -/

section CounterexampleC5

/-- The 5-vertex cycle cactus `C_5` (`|V_c| = 5`, `k_conn = 2`). -/
abbrev c5Cactus : SimpleGraph (Fin 5) := cycleGraph 5

/-- Complete link set `K_5` (all 10 non-diagonal pairs on `Fin 5`). -/
@[expose] def c5AllLinks : Finset (Sym2 (Fin 5)) :=
  (Finset.univ : Finset (Sym2 (Fin 5))).filter fun e => ¬ e.IsDiag

/-- Distinct positive integer link costs on `K_5` witnessing `6 > 5 = |V_c|` swaps in `LS(3)`. -/
@[expose] def c5CostNat : Sym2 (Fin 5) → ℕ :=
  Sym2.lift ⟨fun i j =>
    match min i.val j.val, max i.val j.val with
    | 0, 1 => 182
    | 0, 2 => 65
    | 0, 3 => 45
    | 0, 4 => 69
    | 1, 2 => 34
    | 1, 3 => 53
    | 1, 4 => 143
    | 2, 3 => 167
    | 2, 4 => 58
    | 3, 4 => 152
    | _, _ => 0,
    fun i j => by simp only [Nat.min_comm, Nat.max_comm]⟩

/-- Real-valued cost function on `K_5` lifted from `c5CostNat`. -/
def c5Cost (e : Sym2 (Fin 5)) : ℝ := (c5CostNat e : ℝ)

/-- First unique minimum spanning tree `T₁` of `(K_5, c5Cost)`. -/
@[expose] def c5MST1 : Finset (Sym2 (Fin 5)) := {s(0, 3), s(1, 2), s(1, 3), s(2, 4)}

/-- Second unique disjoint minimum spanning tree `T₂` of `(K_5 \ T₁, c5Cost)`. -/
@[expose] def c5MST2 : Finset (Sym2 (Fin 5)) := {s(0, 2), s(0, 4), s(1, 4), s(3, 4)}

/-- Reduced link set `L' = T₁ ∪ T₂` (exact `t = 2` disjoint MSTs from `main.tex:451`). -/
@[expose] def c5ReducedLinks : Finset (Sym2 (Fin 5)) := c5MST1 ∪ c5MST2

/-- Inclusion-minimal valid initial augmentation `S₀` of minimum cardinality `3` on `C_5`. -/
@[expose] def c5InitSol : Finset (Sym2 (Fin 5)) := {s(0, 2), s(1, 4), s(3, 4)}

/-- The 10 rooted minimum cuts of `C_5` not containing vertex `0`. -/
private def c5RootedMinCutsList : List (Finset (Fin 5)) :=
  [{1}, {2}, {3}, {4}, {1, 2}, {2, 3}, {3, 4}, {1, 2, 3}, {2, 3, 4}, {1, 2, 3, 4}]

/-- `c5Cactus` is a cactus graph. -/
theorem c5Cactus_isCactus : IsCactus c5Cactus := cycleGraph_isCactus (by omega)

/-- On `C_5` with `k_conn = 2`, every cactus edge has doubled weight `2`. -/
private theorem cactusWeightDoubled_c5 (u v : Fin 5) :
    cactusWeightDoubled c5Cactus 2 u v = if c5Cactus.Adj u v then 2 else 0 := by
  by_cases h : c5Cactus.Adj u v
  · simp only [h, ↓reduceIte]
    have hnb : ¬ c5Cactus.IsBridge s(u, v) := by
      obtain ⟨w, p, hp, hmem⟩ :=
        (isCycleEdge_iff_exists_cycle c5Cactus s(u, v)).mp
          (cycleGraph_isCycleEdge (n := 5) (by omega) h)
      intro hb
      exact (SimpleGraph.isBridge_iff_forall_cycle_notMem h).mp hb p hp hmem
    exact cactusWeightDoubled_of_not_bridge h hnb
  · simp only [h, ↓reduceIte]
    exact cactusWeightDoubled_eq_zero_of_not_adj h

/-- Computable cut weight of `C_5` (doubled, `k_conn = 2`). -/
private def c5CutWeight (A : Finset (Fin 5)) : ℕ :=
  ∑ u ∈ A, ∑ v ∈ Finset.univ \ A, if c5Cactus.Adj u v then 2 else 0

private theorem cutWeight_c5_eq (A : Finset (Fin 5)) :
    cutWeight (cactusWeightDoubled c5Cactus 2) A = c5CutWeight A := by
  unfold cutWeight c5CutWeight
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  exact cactusWeightDoubled_c5 u v

/-- Computable cut-crossing predicate for `Fin 5` (avoids opaque `instDecidableLinkCoversCut`). -/
private def c5LinkCoversCutBool (A : Finset (Fin 5)) : Sym2 (Fin 5) → Bool :=
  Sym2.lift ⟨fun u v => decide ((u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A)),
    fun u v => by simp [or_comm]⟩

private theorem c5LinkCoversCutBool_eq_true (A : Finset (Fin 5)) (l : Sym2 (Fin 5)) :
    c5LinkCoversCutBool A l = true ↔ LinkCoversCut A l := by
  induction l using Sym2.ind with
  | _ u v =>
    rw [linkCoversCut_mk_iff]
    simp [c5LinkCoversCutBool, and_comm]

/-- Computable validity check on `C_5`: `S ⊆ c5AllLinks` and `S` covers all 10 rooted minimum
cuts of `C_5`. -/
private def c5IsValidBool (S : Finset (Sym2 (Fin 5))) : Bool :=
  decide (S ⊆ c5AllLinks ∧ ∀ A ∈ c5RootedMinCutsList, ∃ l ∈ S, c5LinkCoversCutBool A l = true)

private theorem c5_isValidWCAP_iff (S : Finset (Sym2 (Fin 5))) :
    IsValidWCAP (cactusWeightDoubled c5Cactus 2) c5AllLinks S 2 ↔ c5IsValidBool S = true := by
  have hmin : minCut (cactusWeightDoubled c5Cactus 2) = 4 := by
    simpa using minCut_cactusWeightDoubled c5Cactus_isCactus
      (by decide : 2 ≤ Fintype.card (Fin 5)) 2
  have hcuts : ∀ A : Finset (Fin 5),
      A ∈ rootedMinCuts (cactusWeightDoubled c5Cactus 2) (0 : Fin 5) ↔
        A ∈ c5RootedMinCutsList := by
    intro A
    rw [mem_rootedMinCuts_iff, mem_minCuts_iff, hmin, cutWeight_c5_eq]
    change ((A.Nonempty ∧ A ≠ Finset.univ) ∧ c5CutWeight A = 4) ∧ (0 : Fin 5) ∉ A ↔ _
    revert A
    decide
  unfold c5IsValidBool
  rw [decide_eq_true_eq]
  simp_rw [c5LinkCoversCutBool_eq_true]
  constructor
  · intro hS
    refine ⟨hS.subset, fun A hA => ?_⟩
    have hcov := (isValidWCAP_iff_coversAllMinCuts (by decide : 2 ≤ Fintype.card (Fin 5))
      (cactusWeightDoubled c5Cactus 2) hS.subset hS.no_diag (by omega)).mp hS
    rw [coversAllMinCuts_iff_rooted (isMultigraph_cactusWeightDoubled c5Cactus 2) (0 : Fin 5) S]
      at hcov
    exact hcov A ((hcuts A).mpr hA)
  · rintro ⟨hsub, hcov⟩
    have hnd : ∀ l ∈ S, ¬ l.IsDiag := fun l hl => by
      have := hsub hl
      simp only [c5AllLinks, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    rw [isValidWCAP_iff_coversAllMinCuts (by decide : 2 ≤ Fintype.card (Fin 5))
      (cactusWeightDoubled c5Cactus 2) hsub hnd (by omega),
      coversAllMinCuts_iff_rooted (isMultigraph_cactusWeightDoubled c5Cactus 2) (0 : Fin 5) S]
    intro A hA
    exact hcov A ((hcuts A).mp hA)

/-- Uniqueness of minimum-weight `k`-element subset when `T` separates weights strictly below
`U \ T`. -/
private theorem eq_of_card_eq_of_sum_le_of_sep {α : Type*} [DecidableEq α]
    {U T E : Finset α} {w : α → ℕ} {m : ℕ}
    (hEU : E ⊆ U) (hcard : E.card = T.card) (hsum : ∑ e ∈ E, w e ≤ ∑ e ∈ T, w e)
    (hT_le : ∀ e ∈ T, w e ≤ m) (hOut_gt : ∀ e ∈ U \ T, m + 1 ≤ w e) :
    E = T := by
  have hcard_diff : (E \ T).card = (T \ E).card := by
    have h1 := Finset.card_sdiff_add_card_inter E T
    have h2 := Finset.card_sdiff_add_card_inter T E
    rw [Finset.inter_comm] at h2
    omega
  have hsum_diff : ∑ e ∈ E \ T, w e ≤ ∑ e ∈ T \ E, w e := by
    have h1 : ∑ e ∈ E \ T, w e + ∑ e ∈ E ∩ T, w e = ∑ e ∈ E, w e := by
      have h := Finset.sum_sdiff (s₁ := E ∩ T) (s₂ := E) (f := w) Finset.inter_subset_left
      rwa [Finset.sdiff_inter_self_left] at h
    have h2 : ∑ e ∈ T \ E, w e + ∑ e ∈ T ∩ E, w e = ∑ e ∈ T, w e := by
      have h := Finset.sum_sdiff (s₁ := T ∩ E) (s₂ := T) (f := w) Finset.inter_subset_left
      rwa [Finset.sdiff_inter_self_left] at h
    rw [Finset.inter_comm] at h2
    omega
  have hlo : (m + 1) * (E \ T).card ≤ ∑ e ∈ E \ T, w e := by
    calc
      (m + 1) * (E \ T).card = ∑ _e ∈ E \ T, (m + 1) := by simp [Nat.mul_comm]
      _ ≤ ∑ e ∈ E \ T, w e := Finset.sum_le_sum fun e he => by
            rw [Finset.mem_sdiff] at he
            exact hOut_gt e (Finset.mem_sdiff.mpr ⟨hEU he.1, he.2⟩)
  have hhi : ∑ e ∈ T \ E, w e ≤ m * (T \ E).card := by
    calc
      ∑ e ∈ T \ E, w e ≤ ∑ _e ∈ T \ E, m :=
            Finset.sum_le_sum fun e he => hT_le e (Finset.mem_sdiff.mp he).1
      _ = m * (T \ E).card := by simp [Nat.mul_comm]
  have hzero : (E \ T).card = 0 := by
    rw [hcard_diff] at hlo
    have : (m + 1) * (T \ E).card = m * (T \ E).card + (T \ E).card := by ring
    omega
  have hsub : E ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hzero)
  exact Finset.eq_of_subset_of_card_le hsub hcard.ge

/-- `c5MST1` is the unique minimum spanning tree of `K_5` under `c5Cost`, and `c5MST2` is the
unique minimum spanning tree of `K_5 \ c5MST1` under `c5Cost`, so `c5ReducedLinks = T₁ ∪ T₂`
matches the exact `t = 2` link-set reduction of `main.tex:451`. -/
theorem c5_reduceLinkSet_eq :
    reduceLinkSet 2 c5AllLinks c5Cost = c5ReducedLinks := by
  classical
  have h1 : (Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
      (Cslib.Algorithms.Lean.Kruskal.kruskalGraph (linkSimpleGraph c5AllLinks) c5Cost)).edgeFinset =
      c5MST1 := by
    set F1 := Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
      (Cslib.Algorithms.Lean.Kruskal.kruskalGraph (linkSimpleGraph c5AllLinks) c5Cost)
    have hmax := Cslib.Algorithms.Lean.Kruskal.kruskalGraph_maximal_isAcyclic
      (linkSimpleGraph c5AllLinks) c5Cost
    have hF1_sub : F1.edgeFinset ⊆ c5AllLinks := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v => exact ((linkSimpleGraph_adj c5AllLinks u v).mp (hmax.1.1 he)).1
    have hT1_conn : (linkSimpleGraph c5MST1).Connected := by
      refine ⟨fun u v => ?_⟩
      have hr : ∀ x : Fin 5, (linkSimpleGraph c5MST1).Reachable 3 x := by
        intro x; fin_cases x
        · exact ((linkSimpleGraph_adj c5MST1 3 0).mpr (by decide)).reachable
        · exact ((linkSimpleGraph_adj c5MST1 3 1).mpr (by decide)).reachable
        · exact (((linkSimpleGraph_adj c5MST1 3 1).mpr (by decide)).reachable).trans
            (((linkSimpleGraph_adj c5MST1 1 2).mpr (by decide)).reachable)
        · exact SimpleGraph.Reachable.refl 3
        · exact (((linkSimpleGraph_adj c5MST1 3 1).mpr (by decide)).reachable).trans
            ((((linkSimpleGraph_adj c5MST1 1 2).mpr (by decide)).reachable).trans
              (((linkSimpleGraph_adj c5MST1 2 4).mpr (by decide)).reachable))
      exact (hr u).symm.trans (hr v)
    have hT1_le : linkSimpleGraph c5MST1 ≤ linkSimpleGraph c5AllLinks := fun u v huv => by
      rw [linkSimpleGraph_adj] at huv ⊢
      exact ⟨by revert u v huv; decide, huv.2⟩
    have hreach_eq : F1.Reachable = (linkSimpleGraph c5AllLinks).Reachable :=
      (SimpleGraph.maximal_isAcyclic_iff_reachable_eq hmax.1.1 hmax.1.2).mp hmax
    have hF1_card : F1.edgeFinset.card = c5MST1.card := by
      have hG_conn : (linkSimpleGraph c5AllLinks).Connected := hT1_conn.mono hT1_le
      have hF1_conn : F1.Connected := ⟨fun u v => by rw [hreach_eq]; exact hG_conn u v⟩
      have h := (⟨hF1_conn, hmax.1.2⟩ : F1.IsTree).card_edgeFinset
      have h4 : c5MST1.card = 4 := by decide
      simp at h
      omega
    have hT1_edge : (linkSimpleGraph c5MST1).edgeFinset = c5MST1 := by
      ext e; rw [SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ u v => rw [SimpleGraph.mem_edgeSet, linkSimpleGraph_adj]; revert u v; decide
    have hT1_max : Maximal (fun H => H ≤ linkSimpleGraph c5AllLinks ∧ H.IsAcyclic)
        (linkSimpleGraph c5MST1) := by
      have hcard : Nat.card ↑(linkSimpleGraph c5MST1).edgeSet + 1 = Nat.card (Fin 5) := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Set.toFinset_card]
        change (linkSimpleGraph c5MST1).edgeFinset.card + 1 = Fintype.card (Fin 5)
        rw [hT1_edge]; decide
      have htree : (linkSimpleGraph c5MST1).IsTree :=
        SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hT1_conn, hcard⟩
      exact (SimpleGraph.maximal_isAcyclic_iff_reachable_eq hT1_le htree.isAcyclic).mpr
        (funext fun u => funext fun v =>
          propext ⟨fun h => h.mono hT1_le, fun _ => hT1_conn u v⟩)
    have hcost_le : ∑ e ∈ F1.edgeFinset, c5Cost e ≤ ∑ e ∈ c5MST1, c5Cost e := by
      have hle := Cslib.Algorithms.Lean.Kruskal.sum_edgeFinset_kruskalGraph_le_of_maximal_isAcyclic
        (linkSimpleGraph c5AllLinks) c5Cost (linkSimpleGraph c5MST1) hT1_max
      simpa [F1, hT1_edge] using hle
    have hcost_nat : ∑ e ∈ F1.edgeFinset, c5CostNat e ≤ ∑ e ∈ c5MST1, c5CostNat e := by
      have : ((∑ e ∈ F1.edgeFinset, c5CostNat e : ℕ) : ℝ) ≤
          ((∑ e ∈ c5MST1, c5CostNat e : ℕ) : ℝ) := by
        simpa [c5Cost] using hcost_le
      exact_mod_cast this
    exact eq_of_card_eq_of_sum_le_of_sep (m := 58) hF1_sub hF1_card hcost_nat
      (by decide) (by decide)
  have h2 : (Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
      (Cslib.Algorithms.Lean.Kruskal.kruskalGraph
        (linkSimpleGraph (c5AllLinks \ c5MST1)) c5Cost)).edgeFinset = c5MST2 := by
    set L2 := c5AllLinks \ c5MST1
    set F2 := Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
      (Cslib.Algorithms.Lean.Kruskal.kruskalGraph (linkSimpleGraph L2) c5Cost)
    have hmax := Cslib.Algorithms.Lean.Kruskal.kruskalGraph_maximal_isAcyclic
      (linkSimpleGraph L2) c5Cost
    have hF2_sub : F2.edgeFinset ⊆ L2 := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v => exact ((linkSimpleGraph_adj L2 u v).mp (hmax.1.1 he)).1
    have hT2_conn : (linkSimpleGraph c5MST2).Connected := by
      refine ⟨fun u v => ?_⟩
      have hr : ∀ x : Fin 5, (linkSimpleGraph c5MST2).Reachable 4 x := by
        intro x; fin_cases x
        · exact ((linkSimpleGraph_adj c5MST2 4 0).mpr (by decide)).reachable
        · exact ((linkSimpleGraph_adj c5MST2 4 1).mpr (by decide)).reachable
        · exact (((linkSimpleGraph_adj c5MST2 4 0).mpr (by decide)).reachable).trans
            (((linkSimpleGraph_adj c5MST2 0 2).mpr (by decide)).reachable)
        · exact ((linkSimpleGraph_adj c5MST2 4 3).mpr (by decide)).reachable
        · exact SimpleGraph.Reachable.refl 4
      exact (hr u).symm.trans (hr v)
    have hT2_le : linkSimpleGraph c5MST2 ≤ linkSimpleGraph L2 := fun u v huv => by
      rw [linkSimpleGraph_adj] at huv ⊢
      exact ⟨by revert u v huv; decide, huv.2⟩
    have hreach_eq : F2.Reachable = (linkSimpleGraph L2).Reachable :=
      (SimpleGraph.maximal_isAcyclic_iff_reachable_eq hmax.1.1 hmax.1.2).mp hmax
    have hF2_card : F2.edgeFinset.card = c5MST2.card := by
      have hG2_conn : (linkSimpleGraph L2).Connected := hT2_conn.mono hT2_le
      have hF2_conn : F2.Connected := ⟨fun u v => by rw [hreach_eq]; exact hG2_conn u v⟩
      have h := (⟨hF2_conn, hmax.1.2⟩ : F2.IsTree).card_edgeFinset
      have h4 : c5MST2.card = 4 := by decide
      simp at h
      omega
    have hT2_edge : (linkSimpleGraph c5MST2).edgeFinset = c5MST2 := by
      ext e; rw [SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ u v => rw [SimpleGraph.mem_edgeSet, linkSimpleGraph_adj]; revert u v; decide
    have hT2_max : Maximal (fun H => H ≤ linkSimpleGraph L2 ∧ H.IsAcyclic)
        (linkSimpleGraph c5MST2) := by
      have hcard : Nat.card ↑(linkSimpleGraph c5MST2).edgeSet + 1 = Nat.card (Fin 5) := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Set.toFinset_card]
        change (linkSimpleGraph c5MST2).edgeFinset.card + 1 = Fintype.card (Fin 5)
        rw [hT2_edge]; decide
      have htree : (linkSimpleGraph c5MST2).IsTree :=
        SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hT2_conn, hcard⟩
      exact (SimpleGraph.maximal_isAcyclic_iff_reachable_eq hT2_le htree.isAcyclic).mpr
        (funext fun u => funext fun v =>
          propext ⟨fun h => h.mono hT2_le, fun _ => hT2_conn u v⟩)
    have hcost_le : ∑ e ∈ F2.edgeFinset, c5Cost e ≤ ∑ e ∈ c5MST2, c5Cost e := by
      have hle := Cslib.Algorithms.Lean.Kruskal.sum_edgeFinset_kruskalGraph_le_of_maximal_isAcyclic
        (linkSimpleGraph L2) c5Cost (linkSimpleGraph c5MST2) hT2_max
      simpa [F2, hT2_edge] using hle
    have hcost_nat : ∑ e ∈ F2.edgeFinset, c5CostNat e ≤ ∑ e ∈ c5MST2, c5CostNat e := by
      have : ((∑ e ∈ F2.edgeFinset, c5CostNat e : ℕ) : ℝ) ≤
          ((∑ e ∈ c5MST2, c5CostNat e : ℕ) : ℝ) := by
        simpa [c5Cost] using hcost_le
      exact_mod_cast this
    exact eq_of_card_eq_of_sum_le_of_sep (m := 152) hF2_sub hF2_card hcost_nat
      (by decide) (by decide)
  rw [reduceLinkSet_succ, h1, reduceLinkSet_succ, h2, reduceLinkSet_zero, Finset.union_empty]
  rfl

/-- `c5InitSol` is a valid, inclusion-minimal augmentation of `C_5` of minimum cardinality `3`. -/
theorem c5InitSol_valid_and_minimal :
    IsValidWCAP (cactusWeightDoubled c5Cactus 2) c5AllLinks c5InitSol 2 ∧
    c5InitSol.card = 3 ∧
    ∀ l ∈ c5InitSol, ¬ IsValidWCAP (cactusWeightDoubled c5Cactus 2) c5AllLinks
      (c5InitSol.erase l) 2 := by
  refine ⟨(c5_isValidWCAP_iff c5InitSol).mpr (by decide), by decide, ?_⟩
  intro l hl
  rw [c5_isValidWCAP_iff]
  revert l hl
  decide

/-- Computable list of all vertices of `Fin 5`. -/
private def fin5List : List (Fin 5) := [0, 1, 2, 3, 4]

/-- Computable enumerator of all simple alternating paths of length `ℓ ∈ {1, 2, 3}` on `Fin 5`
using edges from `c5ReducedLinks` and `S` (zero `Finset.toList` dependency). -/
private def c5AltPathsLen (S : Finset (Sym2 (Fin 5))) : Bool → ℕ → List (List (Fin 5))
  | _, 0 => fin5List.map fun v => [v]
  | b, ℓ + 1 =>
    (c5AltPathsLen S (!b) ℓ).flatMap fun rest =>
      match rest with
      | [] => []
      | w :: _ =>
        (fin5List.filter fun v =>
          decide (v ∉ rest ∧ s(v, w) ∈ (if b then S else c5ReducedLinks \ S))).map
            fun v => v :: rest

private theorem mem_c5AltPathsLen (S : Finset (Sym2 (Fin 5))) :
    ∀ (ℓ : ℕ) (b : Bool) (p : List (Fin 5)),
      p.Nodup → p.length = ℓ + 1 → IsAltEdgeSeq c5ReducedLinks S b (pathEdges p) →
        p ∈ c5AltPathsLen S b ℓ := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro b p _ hlen _
    match p, hlen with
    | [v], _ =>
      simp only [c5AltPathsLen, List.mem_map]
      exact ⟨v, by fin_cases v <;> decide, rfl⟩
  | succ ℓ ih =>
    intro b p hnd hlen halt
    match p, hlen with
    | v :: w :: tl, hlen =>
      rw [List.nodup_cons] at hnd
      rw [pathEdges_cons_cons, isAltEdgeSeq_cons] at halt
      simp only [c5AltPathsLen, List.mem_flatMap]
      refine ⟨w :: tl, ih (!b) (w :: tl) hnd.2 (by simpa using hlen) halt.2, ?_⟩
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨v, ⟨by fin_cases v <;> decide, hnd.1, halt.1⟩, rfl⟩

private def c5AllAltPathsList (S : Finset (Sym2 (Fin 5))) : List (List (Fin 5)) :=
  c5AltPathsLen S true 1 ++ c5AltPathsLen S true 2 ++ c5AltPathsLen S true 3 ++
    c5AltPathsLen S false 2 ++ c5AltPathsLen S false 3

private theorem mem_c5AllAltPathsList_of_alt {S : Finset (Sym2 (Fin 5))} {p : List (Fin 5)}
    (hp : IsAlternatingPath c5ReducedLinks S 3 p) (hout : (swapOut S p).Nonempty) :
    p ∈ c5AllAltPathsList S := by
  have hpe := pathEdges_length p
  have hlen1 := hp.len_pos
  have hlen3 := hp.len_le
  have hplen : p.length = 2 ∨ p.length = 3 ∨ p.length = 4 := by omega
  obtain ⟨b, hb⟩ := hp.alt
  unfold c5AllAltPathsList
  simp only [List.mem_append]
  rcases hplen with h2 | h3 | h4
  · cases b with
    | true =>
      exact Or.inl (Or.inl (Or.inl (Or.inl (mem_c5AltPathsLen S 1 true p hp.nodup h2 hb))))
    | false =>
      exfalso
      match p, h2 with
      | [u, v], _ =>
        rw [pathEdges_cons_cons, pathEdges_singleton, isAltEdgeSeq_cons] at hb
        simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_sdiff] at hb
        obtain ⟨e, he⟩ := hout
        rw [mem_swapOut_iff, pathEdges_cons_cons, pathEdges_singleton] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        exact hb.1.2 (he.1 ▸ he.2)
  · cases b with
    | true =>
      exact Or.inl (Or.inl (Or.inl (Or.inr (mem_c5AltPathsLen S 2 true p hp.nodup h3 hb))))
    | false =>
      exact Or.inl (Or.inr (mem_c5AltPathsLen S 2 false p hp.nodup h3 hb))
  · cases b with
    | true =>
      exact Or.inl (Or.inl (Or.inr (mem_c5AltPathsLen S 3 true p hp.nodup h4 hb)))
    | false =>
      exact Or.inr (mem_c5AltPathsLen S 3 false p hp.nodup h4 hb)

/-- Helper: computable check that `(Lin, Lout)` is a valid improving swap on `C_5`. -/
private def c5ValidSwapBool (S Lin Lout : Finset (Sym2 (Fin 5))) : Bool :=
  decide (∑ e ∈ Lin, c5CostNat e < ∑ e ∈ Lout, c5CostNat e) &&
    c5IsValidBool (applySwap S Lin Lout)

private theorem c5ValidSwapBool_of_cand {S Lin Lout : Finset (Sym2 (Fin 5))}
    (hc : IsSwapCandidate c5Cactus 2 c5ReducedLinks S c5Cost 3 Lin Lout)
    (hv : IsValidWCAP (cactusWeightDoubled c5Cactus 2) c5AllLinks (applySwap S Lin Lout) 2) :
    c5ValidSwapBool S Lin Lout = true := by
  unfold c5ValidSwapBool
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, (c5_isValidWCAP_iff _).mp hv⟩
  have h := (isImprovingSwap_iff c5Cost Lin Lout).mp hc.improving
  rw [setCost_eq_sum, setCost_eq_sum] at h
  have hlt : ((∑ e ∈ Lin, c5CostNat e : ℕ) : ℝ) < ((∑ e ∈ Lout, c5CostNat e : ℕ) : ℝ) := by
    simpa [c5Cost] using h
  exact_mod_cast hlt

/-- Computable check that `p` is an alternating simple path of length `1 ≤ ℓ ≤ 3` on `C_5`. -/
private def c5IsAltPathBool (S : Finset (Sym2 (Fin 5))) (p : List (Fin 5)) : Bool :=
  p ∈ c5AllAltPathsList S

private theorem isAlternatingPath_of_mem_c5AltPathsLen {S : Finset (Sym2 (Fin 5))} :
    ∀ (ℓ : ℕ) (b : Bool) (p : List (Fin 5)),
      p ∈ c5AltPathsLen S b ℓ →
        p.Nodup ∧ p.length = ℓ + 1 ∧ IsAltEdgeSeq c5ReducedLinks S b (pathEdges p) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro b p hp
    simp only [c5AltPathsLen, List.mem_map] at hp
    rcases hp with ⟨v, _, rfl⟩
    exact ⟨List.nodup_singleton v, rfl, isAltEdgeSeq_nil c5ReducedLinks S b⟩
  | succ ℓ ih =>
    intro b p hp
    simp only [c5AltPathsLen, List.mem_flatMap] at hp
    rcases hp with ⟨rest, hrest, hstep⟩
    obtain ⟨hnd, hlen, halt⟩ := ih (!b) rest hrest
    cases rest with
    | nil => simp at hstep
    | cons w tl =>
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hstep
      rcases hstep with ⟨v, ⟨_, hv_not, hvw⟩, rfl⟩
      exact ⟨List.nodup_cons.mpr ⟨hv_not, hnd⟩, by simp [hlen],
        (isAltEdgeSeq_cons _ _ _ _ _).mpr ⟨hvw, halt⟩⟩

private theorem isAlternatingPath_of_mem_c5AllAltPathsList {S : Finset (Sym2 (Fin 5))}
    {p : List (Fin 5)} (hp : p ∈ c5AllAltPathsList S) :
    IsAlternatingPath c5ReducedLinks S 3 p := by
  unfold c5AllAltPathsList at hp
  simp only [List.mem_append] at hp
  rcases hp with (((h1 | h2) | h3) | h4) | h5
  · obtain ⟨hnd, hlen, halt⟩ := isAlternatingPath_of_mem_c5AltPathsLen 1 true p h1
    exact ⟨hnd, by rw [pathEdges_length, hlen], by rw [pathEdges_length, hlen]; omega, ⟨true, halt⟩⟩
  · obtain ⟨hnd, hlen, halt⟩ := isAlternatingPath_of_mem_c5AltPathsLen 2 true p h2
    exact ⟨hnd, by rw [pathEdges_length, hlen]; omega, by rw [pathEdges_length, hlen]; omega,
      ⟨true, halt⟩⟩
  · obtain ⟨hnd, hlen, halt⟩ := isAlternatingPath_of_mem_c5AltPathsLen 3 true p h3
    exact ⟨hnd, by rw [pathEdges_length, hlen]; omega, by rw [pathEdges_length, hlen],
      ⟨true, halt⟩⟩
  · obtain ⟨hnd, hlen, halt⟩ := isAlternatingPath_of_mem_c5AltPathsLen 2 false p h4
    exact ⟨hnd, by rw [pathEdges_length, hlen]; omega, by rw [pathEdges_length, hlen]; omega,
      ⟨false, halt⟩⟩
  · obtain ⟨hnd, hlen, halt⟩ := isAlternatingPath_of_mem_c5AltPathsLen 3 false p h5
    exact ⟨hnd, by rw [pathEdges_length, hlen]; omega, by rw [pathEdges_length, hlen],
      ⟨false, halt⟩⟩

/-- Computable strict-uniqueness verifier for one `LS(3)` step on `C_5`. -/
private def c5StepUniqueBool (S : Finset (Sym2 (Fin 5))) (p : List (Fin 5)) : Bool :=
  let Lin := swapIn S p
  let Lout := swapOut S p
  c5IsAltPathBool S p && c5ValidSwapBool S Lin Lout &&
  (c5AllAltPathsList S).all fun q =>
    let qIn := swapIn S q
    let qOut := swapOut S q
    if c5ValidSwapBool S qIn qOut then
      decide ((qIn = Lin ∧ qOut = Lout) ∨
        ∑ e ∈ Lin, c5CostNat e + ∑ e ∈ qOut, c5CostNat e <
          ∑ e ∈ qIn, c5CostNat e + ∑ e ∈ Lout, c5CostNat e)
    else true

private theorem c5_unique_best_step {S : Finset (Sym2 (Fin 5))} {p : List (Fin 5)}
    (hchk : c5StepUniqueBool S p = true) :
    let Lin := swapIn S p
    let Lout := swapOut S p
    IsBestValidSwap c5Cactus 2 c5AllLinks c5ReducedLinks S c5Cost 3 Lin Lout ∧
    ∀ Lin' Lout',
      IsBestValidSwap c5Cactus 2 c5AllLinks c5ReducedLinks S c5Cost 3 Lin' Lout' →
      Lin' = Lin ∧ Lout' = Lout := by
  have hcost_nn : ∀ l ∈ c5ReducedLinks, 0 ≤ c5Cost l := fun l _ => Nat.cast_nonneg _
  dsimp only [c5StepUniqueBool] at hchk
  rw [Bool.and_eq_true, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hp_alt_b, hp_val_bool⟩, hall_bool⟩
  set Lin := swapIn S p
  set Lout := swapOut S p
  have hp_mem : p ∈ c5AllAltPathsList S := by
    simpa [c5IsAltPathBool] using hp_alt_b
  have hp_alt : IsAlternatingPath c5ReducedLinks S 3 p :=
    isAlternatingPath_of_mem_c5AllAltPathsList hp_mem
  have hp_val_and : ∑ e ∈ Lin, c5CostNat e < ∑ e ∈ Lout, c5CostNat e ∧
      c5IsValidBool (applySwap S Lin Lout) = true := by
    unfold c5ValidSwapBool at hp_val_bool
    rw [Bool.and_eq_true, decide_eq_true_eq] at hp_val_bool
    exact hp_val_bool
  have hp_wcap : IsValidWCAP (cactusWeightDoubled c5Cactus 2) c5AllLinks
      (applySwap S Lin Lout) 2 := (c5_isValidWCAP_iff _).mpr hp_val_and.2
  have hp_imp : IsImprovingSwap c5Cost Lin Lout := by
    rw [isImprovingSwap_iff, setCost_eq_sum, setCost_eq_sum]
    have hlt : ((∑ e ∈ Lin, c5CostNat e : ℕ) : ℝ) < ((∑ e ∈ Lout, c5CostNat e : ℕ) : ℝ) := by
      exact_mod_cast hp_val_and.1
    simpa [c5Cost] using hlt
  have hp_nt : IsNonTrivialSwap c5Cactus 2 S Lin Lout :=
    isNonTrivialSwap_of_isValidWCAP (by decide : 2 ≤ Fintype.card (Fin 5))
      c5Cactus_isCactus 2 hp_wcap
  have hp_cand : IsSwapCandidate c5Cactus 2 c5ReducedLinks S c5Cost 3 Lin Lout :=
    ⟨⟨p, hp_alt, rfl, rfl⟩, hp_imp, hp_nt⟩
  have hstrict_other : ∀ Lin' Lout',
      IsSwapCandidate c5Cactus 2 c5ReducedLinks S c5Cost 3 Lin' Lout' →
      IsValidWCAP (cactusWeightDoubled c5Cactus 2) c5AllLinks (applySwap S Lin' Lout') 2 →
      (Lin' = Lin ∧ Lout' = Lout) ∨
        swapCostDiff c5Cost Lin Lout < swapCostDiff c5Cost Lin' Lout' := by
    intro Lin' Lout' hc' hv'
    have hout_ne := hc'.out_nonempty hcost_nn
    obtain ⟨q, hq_alt, rfl, rfl⟩ := hc'.exists_path
    have hq_mem : q ∈ c5AllAltPathsList S := mem_c5AllAltPathsList_of_alt hq_alt hout_ne
    have hq_bool : c5ValidSwapBool S (swapIn S q) (swapOut S q) = true :=
      c5ValidSwapBool_of_cand hc' hv'
    have hq_all := List.all_eq_true.mp hall_bool q hq_mem
    simp only [hq_bool, ↓reduceIte, decide_eq_true_eq] at hq_all
    rcases hq_all with ⟨h1, h2⟩ | hlt_nat
    · exact Or.inl ⟨h1, h2⟩
    · right
      rw [swapCostDiff_eq, swapCostDiff_eq, setCost_eq_sum, setCost_eq_sum,
        setCost_eq_sum, setCost_eq_sum]
      have hlt_r : ((∑ e ∈ Lin, c5CostNat e + ∑ e ∈ swapOut S q, c5CostNat e : ℕ) : ℝ) <
          ((∑ e ∈ swapIn S q, c5CostNat e + ∑ e ∈ Lout, c5CostNat e : ℕ) : ℝ) := by
        exact_mod_cast hlt_nat
      simp only [Nat.cast_add, Nat.cast_sum] at hlt_r
      simp only [c5Cost]
      linarith
  have hbest : IsBestValidSwap c5Cactus 2 c5AllLinks c5ReducedLinks S c5Cost 3 Lin Lout := by
    refine ⟨hp_cand, hp_wcap, fun a b hab hvab => ?_⟩
    rcases hstrict_other a b hab hvab with ⟨rfl, rfl⟩ | hlt
    · exact le_rfl
    · exact hlt.le
  refine ⟨hbest, fun a b hb' => ?_⟩
  rcases hstrict_other a b hb'.cand hb'.valid with h | hlt
  · exact h
  · have hle := hb'.minimal Lin Lout hp_cand hp_wcap
    linarith

private def c5NoValidSwapBool (S : Finset (Sym2 (Fin 5))) : Bool :=
  (c5AllAltPathsList S).all fun q =>
    !c5ValidSwapBool S (swapIn S q) (swapOut S q)

private theorem c5_no_valid_swap {S : Finset (Sym2 (Fin 5))}
    (hchk : c5NoValidSwapBool S = true) :
    ∀ Lin Lout, IsSwapCandidate c5Cactus 2 c5ReducedLinks S c5Cost 3 Lin Lout →
      ¬ IsValidWCAP (cactusWeightDoubled c5Cactus 2) c5AllLinks (applySwap S Lin Lout) 2 := by
  have hcost_nn : ∀ l ∈ c5ReducedLinks, 0 ≤ c5Cost l := fun l _ => Nat.cast_nonneg _
  intro Lin Lout hc hv
  have hout_ne := hc.out_nonempty hcost_nn
  obtain ⟨q, hq_alt, rfl, rfl⟩ := hc.exists_path
  have hq_mem : q ∈ c5AllAltPathsList S := mem_c5AllAltPathsList_of_alt hq_alt hout_ne
  have h1 := c5ValidSwapBool_of_cand hc hv
  have h2 := List.all_eq_true.mp hchk q hq_mem
  simp [h1] at h2

private theorem lsExecution_step_unique {S S' Sfinal : Finset (Sym2 (Fin 5))} {r : ℕ}
    {Lin Lout : Finset (Sym2 (Fin 5))}
    (hbest : IsBestValidSwap c5Cactus 2 c5AllLinks c5ReducedLinks S c5Cost 3 Lin Lout)
    (huniq : ∀ a b, IsBestValidSwap c5Cactus 2 c5AllLinks c5ReducedLinks S c5Cost 3 a b →
      a = Lin ∧ b = Lout)
    (hS' : S' = applySwap S Lin Lout)
    (hexec : LSExecution c5Cactus 2 c5AllLinks c5ReducedLinks c5Cost 3 S Sfinal r) :
    ∃ r', r = r' + 1 ∧ LSExecution c5Cactus 2 c5AllLinks c5ReducedLinks c5Cost 3 S' Sfinal r' := by
  cases hexec with
  | stop hnone => exact absurd hbest.valid (hnone Lin Lout hbest.cand)
  | @step _ _ a b r' hb' hrest =>
    obtain ⟨rfl, rfl⟩ := huniq a b hb'
    exact ⟨r', rfl, hS' ▸ hrest⟩

/-- **Compiling counterexample to the `≤ |V_c|` re-computation claim (`main.tex:564`)**:
On the 5-vertex cycle cactus `C_5` (`|V_c| = 5`, `k_conn = 2`) with distinct positive link costs
`c5Cost`, exact `t = 2` MST reduction `L' = T₁ ∪ T₂ = c5ReducedLinks`, and inclusion-minimal valid
initial augmentation `S₀ = c5InitSol` (`|S₀| = 3`), **every** execution of Algorithm 3 (`LS(3)`)
performs **6 > 5 = `|V_c|`** re-computations of `X` (improving swaps), and in particular
`(lsRun ...).2.1 = 6 > Fintype.card (Fin 5)`. -/
theorem ls_recomputations_exceed_card_verts :
    let out := lsRun c5Cactus 2 c5ReducedLinks c5Cost 3 c5InitSol
    out.2.1 = 6 ∧ Fintype.card (Fin 5) < out.2.1 ∧
    ∀ Sfinal R,
      LSExecution c5Cactus 2 c5AllLinks c5ReducedLinks c5Cost 3 c5InitSol Sfinal R →
      R = 6 ∧ Fintype.card (Fin 5) < R := by
  let S0 : Finset (Sym2 (Fin 5)) := c5InitSol
  let p1 : List (Fin 5) := [0, 3, 4]
  let S1 : Finset (Sym2 (Fin 5)) := applySwap S0 (swapIn S0 p1) (swapOut S0 p1)
  let p2 : List (Fin 5) := [0, 4, 1, 2]
  let S2 : Finset (Sym2 (Fin 5)) := applySwap S1 (swapIn S1 p2) (swapOut S1 p2)
  let p3 : List (Fin 5) := [0, 3, 1, 2]
  let S3 : Finset (Sym2 (Fin 5)) := applySwap S2 (swapIn S2 p3) (swapOut S2 p3)
  let p4 : List (Fin 5) := [0, 4, 2]
  let S4 : Finset (Sym2 (Fin 5)) := applySwap S3 (swapIn S3 p4) (swapOut S3 p4)
  let p5 : List (Fin 5) := [2, 0, 3]
  let S5 : Finset (Sym2 (Fin 5)) := applySwap S4 (swapIn S4 p5) (swapOut S4 p5)
  let p6 : List (Fin 5) := [2, 1, 3]
  let S6 : Finset (Sym2 (Fin 5)) := applySwap S5 (swapIn S5 p6) (swapOut S5 p6)
  obtain ⟨hb1, hu1⟩ := c5_unique_best_step (S := S0) (p := p1) (by decide)
  obtain ⟨hb2, hu2⟩ := c5_unique_best_step (S := S1) (p := p2) (by decide)
  obtain ⟨hb3, hu3⟩ := c5_unique_best_step (S := S2) (p := p3) (by decide)
  obtain ⟨hb4, hu4⟩ := c5_unique_best_step (S := S3) (p := p4) (by decide)
  obtain ⟨hb5, hu5⟩ := c5_unique_best_step (S := S4) (p := p5) (by decide)
  obtain ⟨hb6, hu6⟩ := c5_unique_best_step (S := S5) (p := p6) (by decide)
  have hstop : ∀ Lin Lout, IsSwapCandidate c5Cactus 2 c5ReducedLinks S6 c5Cost 3 Lin Lout →
      ¬ IsValidWCAP (cactusWeightDoubled c5Cactus 2) c5AllLinks (applySwap S6 Lin Lout) 2 :=
    c5_no_valid_swap (S := S6) (by decide)
  have hall : ∀ Sfinal R,
      LSExecution c5Cactus 2 c5AllLinks c5ReducedLinks c5Cost 3 c5InitSol Sfinal R →
      R = 6 ∧ Fintype.card (Fin 5) < R := by
    intro Sfinal R hex0
    obtain ⟨r1, rfl, hex1⟩ := lsExecution_step_unique hb1 hu1 rfl hex0
    obtain ⟨r2, rfl, hex2⟩ := lsExecution_step_unique hb2 hu2 rfl hex1
    obtain ⟨r3, rfl, hex3⟩ := lsExecution_step_unique hb3 hu3 rfl hex2
    obtain ⟨r4, rfl, hex4⟩ := lsExecution_step_unique hb4 hu4 rfl hex3
    obtain ⟨r5, rfl, hex5⟩ := lsExecution_step_unique hb5 hu5 rfl hex4
    obtain ⟨r6, rfl, hex6⟩ := lsExecution_step_unique hb6 hu6 rfl hex5
    cases hex6 with
    | stop _ => exact ⟨rfl, by decide⟩
    | step hb7 _ => exact absurd hb7.valid (hstop _ _ hb7.cand)
  have hspec := lsRun_spec (by decide : 2 ≤ Fintype.card (Fin 5)) c5Cactus_isCactus (k_conn := 2)
    (by omega) (Lc := c5AllLinks) (L' := c5ReducedLinks) (S₀ := c5InitSol) (cost := c5Cost)
    (k := 3) (cB := 2) (fun _ _ => Nat.cast_nonneg _) (by decide)
    (fun l hl => by revert l hl; decide) (by omega) (by decide) c5InitSol_valid_and_minimal.1
  obtain ⟨hR6, hRgt⟩ := hall _ _ hspec.2.2.2.1
  exact ⟨hR6, hRgt, hall⟩

end CounterexampleC5

/-! ### Theorem 4 (`thm:ls`) Asymptotic Complexity (`Cslib.CostIsBigO`) -/

section Theorem4Asymptotics

/-- Bundled instance of Algorithm 3 (`LS(k)`) for asymptotic `Cslib.CostIsBigO` reporting with
fixed swap-depth `k`, link-budget multiplier `cB` (e.g. `cB = t + 1` for `t` disjoint MSFs plus
an initial spanning-forest solution), and arbitrary nonnegative weights. -/
structure LSInstance (k cB : ℕ) where
  /-- Number of cactus vertices `n = |V_c|`. -/
  n : ℕ
  /-- Non-trivial cactus (`2 ≤ n`). -/
  hn : 2 ≤ n
  /-- The cactus graph `C` on `Fin n`. -/
  C : SimpleGraph (Fin n)
  /-- Decidability of adjacency in `C`. -/
  decC : DecidableRel C.Adj
  /-- Proof that `C` is a cactus. -/
  hC : IsCactus C
  /-- Edge connectivity `k_conn > 0`. -/
  k_conn : ℕ
  /-- Positivity of `k_conn`. -/
  hk : 0 < k_conn
  /-- Full cactus link set `Lc`. -/
  Lc : Finset (Sym2 (Fin n))
  /-- Reduced link pool `L' ⊆ Lc`. -/
  L' : Finset (Sym2 (Fin n))
  /-- Inclusion `L' ⊆ Lc`. -/
  hL'_sub : L' ⊆ Lc
  /-- No self-loops in `L'`. -/
  hL'_nd : ∀ l ∈ L', ¬ l.IsDiag
  /-- Nonnegative link costs. -/
  cost : Sym2 (Fin n) → ℝ
  /-- Nonnegativity of link costs on `L'`. -/
  hcost : ∀ l ∈ L', 0 ≤ cost l
  /-- Initial valid augmentation `S₀`. -/
  S₀ : Finset (Sym2 (Fin n))
  /-- Validity of `S₀`. -/
  hS₀ : IsValidWCAP (cactusWeightDoubled C k_conn) Lc S₀ 2
  /-- Linear link budget `|L' ∪ S₀| ≤ cB · n`. -/
  hU_le : (L' ∪ S₀).card ≤ cB * n

/-- Total validity-check elementary steps executed by `lsRun` on an `LSInstance`. -/
noncomputable def lsInstanceSteps {k cB : ℕ} (I : LSInstance k cB) : ℕ :=
  let _ := I.decC
  (lsRun I.C I.k_conn I.L' I.cost k I.S₀).2.2

/-- Number of improving swaps (re-computations of `X`) executed by `lsRun` on an `LSInstance`. -/
noncomputable def lsInstanceSwaps {k cB : ℕ} (I : LSInstance k cB) : ℕ :=
  let _ := I.decC
  (lsRun I.C I.k_conn I.L' I.cost k I.S₀).2.1

/-- Reference quantity `|V_c|^(⌊k/2⌋) · Δ² + |V_c|^(⌈k/2⌉)` from Theorem 4 (`main.tex:561`). -/
def lsCandidateScale {k cB : ℕ} (I : LSInstance k cB) : ℕ :=
  I.n ^ (k / 2) * maxLinkDegree (I.L' ∪ I.S₀) ^ 2 + I.n ^ ((k + 1) / 2)

private theorem lsInstanceSteps_le {k cB : ℕ} (hcB : 1 ≤ cB) (I : LSInstance k cB) :
    lsInstanceSteps I ≤
      ((2 * k * (2 * cB) ^ ((k + 1) / 2)) * (k * (14 + 2 * (cB + k)))) *
        ((lsInstanceSwaps I + 1) * I.n * lsCandidateScale I) := by
  let _ := I.decC
  have hspec := lsRun_spec (k := k) (by simpa using I.hn) I.hC I.hk I.hcost I.hL'_sub I.hL'_nd hcB
    (by simpa using I.hU_le) I.hS₀
  have h1 := hspec.2.2.2.2
  have hcard_n : Fintype.card (Fin I.n) = I.n := Fintype.card_fin I.n
  rw [hcard_n] at h1
  have hkn : k ≤ k * I.n := Nat.le_mul_of_pos_right k (by have := I.hn; omega)
  have hlin : 14 * I.n + 2 * (cB * I.n + k) ≤ (14 + 2 * (cB + k)) * I.n := by
    have : (14 + 2 * (cB + k)) * I.n = 14 * I.n + 2 * (cB * I.n + k * I.n) := by ring
    omega
  have h2 :
      (lsInstanceSwaps I + 1) *
        ((2 * k * (2 * cB) ^ ((k + 1) / 2)) * lsCandidateScale I) *
        (k * (14 * I.n + 2 * (cB * I.n + k))) ≤
      (lsInstanceSwaps I + 1) *
        ((2 * k * (2 * cB) ^ ((k + 1) / 2)) * lsCandidateScale I) *
        (k * ((14 + 2 * (cB + k)) * I.n)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlin)
  have h3 :
      (lsInstanceSwaps I + 1) *
        ((2 * k * (2 * cB) ^ ((k + 1) / 2)) * lsCandidateScale I) *
        (k * ((14 + 2 * (cB + k)) * I.n)) =
      ((2 * k * (2 * cB) ^ ((k + 1) / 2)) * (k * (14 + 2 * (cB + k)))) *
        ((lsInstanceSwaps I + 1) * I.n * lsCandidateScale I) := by ring
  exact h1.trans (h2.trans h3.le)

/-- **Theorem 4 general parameterized complexity (`thm:ls`, sharp repair for arbitrary weights)**:
for fixed `k ≥ 1` and linear link budget `cB ≥ 1`, the total validity-check cost of `LS(k)` with
`R = lsInstanceSwaps I` re-computations of `X` is
`O((R + 1) · |V_c| · (|V_c|^(⌊k/2⌋) · Δ² + |V_c|^(⌈k/2⌉)))`. -/
theorem ls_general_costIsBigO {k cB : ℕ} (hcB : 1 ≤ cB) :
    Cslib.CostIsBigO Filter.atTop (fun m : ℕ => (m : ℝ))
      (fun I : LSInstance k cB => (lsInstanceSwaps I + 1) * I.n * lsCandidateScale I)
      lsInstanceSteps := by
  refine Cslib.CostIsBigO.of_le_add_mul 0
    ((2 * k * (2 * cB) ^ ((k + 1) / 2)) * (k * (14 + 2 * (cB + k)))) fun I => ?_
  simpa only [Nat.zero_add] using lsInstanceSteps_le hcB I

/-- **Theorem 4 parameterized complexity under `R ≤ cR · |V_c|` swaps (`main.tex:561`)**:
whenever the number of re-computations satisfies `R ≤ cR · |V_c|`, `LS(k)` runs in exact
Theorem 4 complexity `O(|V_c|² · (|V_c|^(⌊k/2⌋) · Δ² + |V_c|^(⌈k/2⌉)))`. -/
theorem ls_boundedSwaps_costIsBigO {k cB cR : ℕ} (hcB : 1 ≤ cB) :
    Cslib.CostIsBigO Filter.atTop (fun m : ℕ => (m : ℝ))
      (fun I : {I : LSInstance k cB // lsInstanceSwaps I ≤ cR * I.n} =>
        I.1.n ^ 2 * lsCandidateScale I.1)
      (fun I : {I : LSInstance k cB // lsInstanceSwaps I ≤ cR * I.n} => lsInstanceSteps I.1) := by
  refine Cslib.CostIsBigO.of_le_add_mul 0
    (((2 * k * (2 * cB) ^ ((k + 1) / 2)) * (k * (14 + 2 * (cB + k)))) * (cR + 1)) fun ⟨I, hR⟩ => ?_
  have hbase := lsInstanceSteps_le hcB I
  have hR' : lsInstanceSwaps I + 1 ≤ (cR + 1) * I.n := by
    have : (cR + 1) * I.n = cR * I.n + I.n := by ring
    have := I.hn
    omega
  have hmul : (lsInstanceSwaps I + 1) * I.n * lsCandidateScale I ≤
      (cR + 1) * (I.n ^ 2 * lsCandidateScale I) := by
    have h1 := Nat.mul_le_mul_right (I.n * lsCandidateScale I) hR'
    calc
      (lsInstanceSwaps I + 1) * I.n * lsCandidateScale I
          = (lsInstanceSwaps I + 1) * (I.n * lsCandidateScale I) := by ring
      _ ≤ ((cR + 1) * I.n) * (I.n * lsCandidateScale I) := h1
      _ = (cR + 1) * (I.n ^ 2 * lsCandidateScale I) := by ring
  calc
    lsInstanceSteps I
        ≤ ((2 * k * (2 * cB) ^ ((k + 1) / 2)) * (k * (14 + 2 * (cB + k)))) *
            ((lsInstanceSwaps I + 1) * I.n * lsCandidateScale I) := hbase
    _ ≤ ((2 * k * (2 * cB) ^ ((k + 1) / 2)) * (k * (14 + 2 * (cB + k)))) *
            ((cR + 1) * (I.n ^ 2 * lsCandidateScale I)) :=
          Nat.mul_le_mul_left _ hmul
    _ = 0 + (((2 * k * (2 * cB) ^ ((k + 1) / 2)) * (k * (14 + 2 * (cB + k)))) * (cR + 1)) *
          (I.n ^ 2 * lsCandidateScale I) := by ring

/-- Uniform positive-cost `LS(k)` instance (as in Figure 2, `main.tex:461`: *"All links have
weight 1"*), where `|S₀| ≤ |V_c|` (e.g. from `MSTConnect` or `GWC`). -/
structure UnitCostLSInstance (k cB : ℕ) extends LSInstance k cB where
  /-- Common positive link weight `c₀ > 0`. -/
  c₀ : ℝ
  /-- Positivity of `c₀`. -/
  hc₀ : 0 < c₀
  /-- Every link in `L' ∪ S₀` has cost `c₀`. -/
  huniform : ∀ l ∈ L' ∪ S₀, cost l = c₀
  /-- Initial solution size `|S₀| ≤ |V_c|`. -/
  hS₀_card : S₀.card ≤ n

private theorem unitCost_steps_le {k cB : ℕ} (hcB : 1 ≤ cB) (I : UnitCostLSInstance k cB) :
    lsInstanceSteps I.toLSInstance ≤
      0 + (((2 * k * (2 * cB) ^ ((k + 1) / 2)) * (k * (14 + 2 * (cB + k)))) * 2) *
        (I.n ^ 2 * lsCandidateScale I.toLSInstance) := by
  let _ := I.decC
  have hspec := lsRun_spec (k := k) (by simpa using I.hn) I.hC I.hk I.hcost I.hL'_sub I.hL'_nd hcB
    (by simpa using I.hU_le) I.hS₀
  have hR : lsInstanceSwaps I.toLSInstance ≤ I.n :=
    (lsExecution_unitCost_swaps_le I.hc₀ I.huniform Finset.subset_union_right
      hspec.2.2.2.1).trans I.hS₀_card
  have hbase := lsInstanceSteps_le hcB I.toLSInstance
  have hR' : lsInstanceSwaps I.toLSInstance + 1 ≤ 2 * I.n := by have := I.hn; omega
  have hmul : (lsInstanceSwaps I.toLSInstance + 1) * I.n * lsCandidateScale I.toLSInstance ≤
      2 * (I.n ^ 2 * lsCandidateScale I.toLSInstance) := by
    have h1 := Nat.mul_le_mul_right (I.n * lsCandidateScale I.toLSInstance) hR'
    calc
      (lsInstanceSwaps I.toLSInstance + 1) * I.n * lsCandidateScale I.toLSInstance
          = (lsInstanceSwaps I.toLSInstance + 1) * (I.n * lsCandidateScale I.toLSInstance) := by
            ring
      _ ≤ (2 * I.n) * (I.n * lsCandidateScale I.toLSInstance) := h1
      _ = 2 * (I.n ^ 2 * lsCandidateScale I.toLSInstance) := by ring
  calc
    lsInstanceSteps I.toLSInstance
        ≤ ((2 * k * (2 * cB) ^ ((k + 1) / 2)) * (k * (14 + 2 * (cB + k)))) *
            ((lsInstanceSwaps I.toLSInstance + 1) * I.n * lsCandidateScale I.toLSInstance) := hbase
    _ ≤ ((2 * k * (2 * cB) ^ ((k + 1) / 2)) * (k * (14 + 2 * (cB + k)))) *
            (2 * (I.n ^ 2 * lsCandidateScale I.toLSInstance)) :=
          Nat.mul_le_mul_left _ hmul
    _ = 0 + (((2 * k * (2 * cB) ^ ((k + 1) / 2)) * (k * (14 + 2 * (cB + k)))) * 2) *
          (I.n ^ 2 * lsCandidateScale I.toLSInstance) := by ring

/-- **Theorem 4 (`thm:ls`, unconditional for uniform positive weights)**: when all link weights are
equal (`c₀ > 0`) and `|S₀| ≤ |V_c|`, `LS(k)` performs at most `|V_c|` re-computations of `X`
unconditionally, achieving exact complexity
`O(|V_c|² · (|V_c|^(⌊k/2⌋) · Δ² + |V_c|^(⌈k/2⌉)))`. -/
theorem ls_unitCost_costIsBigO {k cB : ℕ} (hcB : 1 ≤ cB) :
    Cslib.CostIsBigO Filter.atTop (fun m : ℕ => (m : ℝ))
      (fun I : UnitCostLSInstance k cB => I.n ^ 2 * lsCandidateScale I.toLSInstance)
      (fun I : UnitCostLSInstance k cB => lsInstanceSteps I.toLSInstance) :=
  Cslib.CostIsBigO.of_le_add_mul 0
    (((2 * k * (2 * cB) ^ ((k + 1) / 2)) * (k * (14 + 2 * (cB + k)))) * 2)
    (unitCost_steps_le hcB)

/-- **Corollary (`main.tex:559`)**: for uniform positive weights and linear link budget, `LS(3)`
runs in `O(|V_c|³ · Δ² + |V_c|⁴)`. -/
theorem ls3_unitCost_costIsBigO {cB : ℕ} (hcB : 1 ≤ cB) :
    Cslib.CostIsBigO Filter.atTop (fun m : ℕ => (m : ℝ))
      (fun I : UnitCostLSInstance 3 cB =>
        I.n ^ 3 * maxLinkDegree (I.L' ∪ I.S₀) ^ 2 + I.n ^ 4)
      (fun I : UnitCostLSInstance 3 cB => lsInstanceSteps I.toLSInstance) := by
  refine Cslib.CostIsBigO.of_le_add_mul 0
    (((2 * 3 * (2 * cB) ^ ((3 + 1) / 2)) * (3 * (14 + 2 * (cB + 3)))) * 2) fun I => ?_
  have heq : I.n ^ 2 * lsCandidateScale I.toLSInstance =
      I.n ^ 3 * maxLinkDegree (I.L' ∪ I.S₀) ^ 2 + I.n ^ 4 := by
    unfold lsCandidateScale
    ring
  simpa [heq] using unitCost_steps_le (k := 3) hcB I

/-- **Corollary (`main.tex:559`)**: for uniform positive weights and linear link budget, `LS(5)`
runs in `O(|V_c|⁴ · Δ² + |V_c|⁵)`. -/
theorem ls5_unitCost_costIsBigO {cB : ℕ} (hcB : 1 ≤ cB) :
    Cslib.CostIsBigO Filter.atTop (fun m : ℕ => (m : ℝ))
      (fun I : UnitCostLSInstance 5 cB =>
        I.n ^ 4 * maxLinkDegree (I.L' ∪ I.S₀) ^ 2 + I.n ^ 5)
      (fun I : UnitCostLSInstance 5 cB => lsInstanceSteps I.toLSInstance) := by
  refine Cslib.CostIsBigO.of_le_add_mul 0
    (((2 * 5 * (2 * cB) ^ ((5 + 1) / 2)) * (5 * (14 + 2 * (cB + 5)))) * 2) fun I => ?_
  have heq : I.n ^ 2 * lsCandidateScale I.toLSInstance =
      I.n ^ 4 * maxLinkDegree (I.L' ∪ I.S₀) ^ 2 + I.n ^ 5 := by
    unfold lsCandidateScale
    ring
  simpa [heq] using unitCost_steps_le (k := 5) hcB I

end Theorem4Asymptotics

end

end Papers.arxiv_2402_07753
