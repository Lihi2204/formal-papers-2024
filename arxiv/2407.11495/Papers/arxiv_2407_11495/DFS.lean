module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurício Collares, Sahar Diskin, Joshua
   Erde, Michael Krivelevich, "Long Cycles in Percolated Expanders", arXiv:2407.11495,
   https://arxiv.org/abs/2407.11495, DOI: https://doi.org/10.37236/13219. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_11495.Defs

/-!
# Tape-Driven Depth-First Search and Deferred-Decisions Bijection

This module formalizes the Depth-First Search (DFS) exploration algorithm on an arbitrary finite
host graph `G : SimpleGraph (Fin n)` with a deferred-decisions Bernoulli query tape, proves its
structural invariants (P1) and (P2) together with termination and step bounds, and establishes the
measure-preserving bijection between the product Bernoulli tape measure and `G.bondMeasure p`,
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_11495.GraphDFSState`, `Papers.arxiv_2407_11495.dfsInit`,
  `Papers.arxiv_2407_11495.dfsStep`, `Papers.arxiv_2407_11495.dfsRun`: state, atomic step,
  and iterated execution of the tape-driven DFS exploration on `G : SimpleGraph (Fin n)`.
- `Papers.arxiv_2407_11495.dfsRun_partition`, `Papers.arxiv_2407_11495.dfsRun_card_partition`,
  `Papers.arxiv_2407_11495.dfsRun_queryLog_nodup`,
  `Papers.arxiv_2407_11495.dfsRun_posQueries_le_visitedCard`,
  `Papers.arxiv_2407_11495.dfsRun_terminal`: vertex-partition, positive-query, and termination
  invariants.
- `Papers.arxiv_2407_11495.dfsTapeEquiv`,
  `Papers.arxiv_2407_11495.map_dfsTapeEquiv_bernoulliHomMeasure`: deferred-decisions bijection
  `(Fin (Fintype.card G.edgeSet) → Bool) ≃ (G.edgeSet → Bool)` pushing `bernoulliHomMeasure`
  forward to `G.bondMeasure p`.
- `Papers.arxiv_2407_11495.dfsRun_active_exists_isPath` (**P1**): at every step, the active stack
  spans a simple path in `G.bondOpenGraph (dfsTapeEquiv G tape)`.
- `Papers.arxiv_2407_11495.dfsRun_not_adj_processed_unvisited`,
  `Papers.arxiv_2407_11495.dfsRun_edgeCountBetween_processed_unvisited_le_queryLog` (**P2**):
  at every step, every `G`-edge between `processed` and `unvisited` has been queried negatively.

## Source correspondence

Corresponds to `Long_cyles_in_expanders.tex` (`arXiv:2407.11495`),
Section 2.2:
- DFS state `(W, A, U)` and transition rule: `GraphDFSState`, `dfsInit`, `dfsStep`, `dfsRun`.
- Property (P1): `dfsRun_active_exists_isPath`,
  `dfsRun_active_length_le_of_not_hasPathOfLength`.
- Property (P2): `dfsRun_not_adj_processed_unvisited`,
  `dfsRun_mem_queryLog_of_adj_processed_unvisited`,
  `dfsRun_edgeCountBetween_processed_unvisited_le_queryLog`.
- Principle of deferred decisions: `dfsTapeEquiv`, `map_dfsTapeEquiv_bernoulliHomMeasure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_11495

open SimpleGraph MeasureTheory ProbabilityTheory unitInterval
open scoped Finset ENNReal unitInterval

section StateAndStep

/-- Instantaneous state of the DFS exploration on a host graph `G : SimpleGraph (Fin n)`,
maintaining the processed set `W` (`processed`), active stack `A` (`active`, with the most
recently added vertex at the head), unvisited set `U` (`unvisited`), and chronological list of
queried host-graph edges (`queryLog`). -/
structure GraphDFSState {n : ℕ} (G : SimpleGraph (Fin n)) where
  /-- Set `W` of completely processed vertices. -/
  processed : Finset (Fin n)
  /-- Stack `A` of active vertices, with the top of the stack at the head. -/
  active : List (Fin n)
  /-- Set `U` of unvisited vertices. -/
  unvisited : Finset (Fin n)
  /-- Chronological duplicate-free list of queried edges of `G`. -/
  queryLog : List G.edgeSet

/-- Number of visited vertices `|W| + |A|` in a DFS state. -/
def GraphDFSState.visitedCard {n : ℕ} {G : SimpleGraph (Fin n)} (st : GraphDFSState G) : ℕ :=
  st.processed.card + st.active.length

/-- Definitional unfolding of `GraphDFSState.visitedCard`. -/
theorem GraphDFSState.visitedCard_def {n : ℕ} {G : SimpleGraph (Fin n)} (st : GraphDFSState G) :
    st.visitedCard = st.processed.card + st.active.length := by rfl

/-- Canonical duplicate-free list of all edges of `G : SimpleGraph (Fin n)`. -/
noncomputable def dfsAllEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List G.edgeSet :=
  (Finset.univ : Finset G.edgeSet).toList

/-- Definitional unfolding of `dfsAllEdges`. -/
theorem dfsAllEdges_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    dfsAllEdges G = (Finset.univ : Finset G.edgeSet).toList := by rfl

/-- Every edge of `G` belongs to `dfsAllEdges G`. -/
@[simp]
theorem mem_dfsAllEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : G.edgeSet) :
    e ∈ dfsAllEdges G :=
  Finset.mem_toList.mpr (Finset.mem_univ e)

/-- `dfsAllEdges G` is duplicate-free. -/
theorem dfsAllEdges_nodup {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (dfsAllEdges G).Nodup :=
  Finset.nodup_toList _

/-- Initial DFS state on `G`: `W = ∅`, `A = []`, `U = Finset.univ`, empty `queryLog`. -/
def dfsInit {n : ℕ} (G : SimpleGraph (Fin n)) : GraphDFSState G := ⟨∅, [], Finset.univ, []⟩

/-- Definitional unfolding of `dfsInit`. -/
theorem dfsInit_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    dfsInit G = ⟨∅, [], Finset.univ, []⟩ := by rfl

@[simp] theorem dfsInit_processed {n : ℕ} (G : SimpleGraph (Fin n)) :
    (dfsInit G).processed = ∅ := by rfl
@[simp] theorem dfsInit_active {n : ℕ} (G : SimpleGraph (Fin n)) :
    (dfsInit G).active = [] := by rfl
@[simp] theorem dfsInit_unvisited {n : ℕ} (G : SimpleGraph (Fin n)) :
    (dfsInit G).unvisited = Finset.univ := by rfl
@[simp] theorem dfsInit_queryLog {n : ℕ} (G : SimpleGraph (Fin n)) :
    (dfsInit G).queryLog = [] := by rfl
@[simp] theorem dfsInit_visitedCard {n : ℕ} (G : SimpleGraph (Fin n)) :
    (dfsInit G).visitedCard = 0 := by rfl

/-- Single atomic step of the tape-driven DFS exploration on `G : SimpleGraph (Fin n)`. While
`unvisited` is nonempty, it queries unqueried `G`-edges from the top of `active` to `unvisited` in
vertex order; once `unvisited` is empty, it queries remaining edges in `dfsAllEdges G` order. -/
noncomputable def dfsStep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (bit : ℕ → Bool) (st : GraphDFSState G) : GraphDFSState G :=
  if hU : st.unvisited.Nonempty then
    match st.active with
    | [] =>
      let v := st.unvisited.min' hU
      ⟨st.processed, [v], st.unvisited.erase v, st.queryLog⟩
    | a :: rest =>
      let cand := st.unvisited.filter (fun u ↦
        ∃ h : G.Adj a u, (⟨s(a, u), G.mem_edgeSet.mpr h⟩ : G.edgeSet) ∉ st.queryLog)
      if hC : cand.Nonempty then
        let u₀ := cand.min' hC
        have hadj : G.Adj a u₀ := (Finset.mem_filter.mp (Finset.min'_mem cand hC)).2.1
        let e : G.edgeSet := ⟨s(a, u₀), G.mem_edgeSet.mpr hadj⟩
        if bit st.queryLog.length then
          ⟨st.processed, u₀ :: a :: rest, st.unvisited.erase u₀, st.queryLog ++ [e]⟩
        else
          ⟨st.processed, a :: rest, st.unvisited, st.queryLog ++ [e]⟩
      else
        ⟨insert a st.processed, rest, st.unvisited, st.queryLog⟩
  else
    match (dfsAllEdges G).find? (fun e ↦ decide (e ∉ st.queryLog)) with
    | some e => ⟨st.processed, st.active, st.unvisited, st.queryLog ++ [e]⟩
    | none => st

/-- State of the tape-driven DFS exploration on `G` after `t` atomic steps. -/
noncomputable def dfsRun {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (bit : ℕ → Bool) (t : ℕ) : GraphDFSState G :=
  (dfsStep G bit)^[t] (dfsInit G)

/-- Definitional unfolding of `dfsRun`. -/
theorem dfsRun_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (bit : ℕ → Bool) (t : ℕ) :
    dfsRun G bit t = (dfsStep G bit)^[t] (dfsInit G) := by rfl

@[simp] theorem dfsRun_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (bit : ℕ → Bool) : dfsRun G bit 0 = dfsInit G := by rfl

/-- Stepwise recurrence for `dfsRun`. -/
theorem dfsRun_succ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (bit : ℕ → Bool) (t : ℕ) :
    dfsRun G bit (t + 1) = dfsStep G bit (dfsRun G bit t) :=
  Function.iterate_succ_apply' (dfsStep G bit) t (dfsInit G)

/-- Extension of a finite binary tape `Fin M → Bool` to `ℕ → Bool` by padding with `false`. -/
def extendTape {M : ℕ} (tape : Fin M → Bool) (k : ℕ) : Bool :=
  if hk : k < M then tape ⟨k, hk⟩ else false

/-- Definitional unfolding of `extendTape`. -/
theorem extendTape_def {M : ℕ} (tape : Fin M → Bool) (k : ℕ) :
    extendTape tape k = if hk : k < M then tape ⟨k, hk⟩ else false := by rfl

@[simp] theorem extendTape_of_lt {M : ℕ} (tape : Fin M → Bool) {k : ℕ} (hk : k < M) :
    extendTape tape k = tape ⟨k, hk⟩ := by
  rw [extendTape_def]; simp [hk]

@[simp] theorem extendTape_of_ge {M : ℕ} (tape : Fin M → Bool) {k : ℕ} (hk : M ≤ k) :
    extendTape tape k = false := by
  rw [extendTape_def]; simp [Nat.not_lt.mpr hk]

/-- Finite step horizon `2 * n + |E(G)|` by which DFS exhausts all vertices and queries every edge
of `G`. -/
def dfsHorizon {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  2 * n + Fintype.card G.edgeSet

/-- Definitional unfolding of `dfsHorizon`. -/
theorem dfsHorizon_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    dfsHorizon G = 2 * n + Fintype.card G.edgeSet := by rfl

end StateAndStep

section Invariants

private lemma nodup_append_singleton {α : Type*} {l : List α} {x : α}
    (hl : l.Nodup) (hx : x ∉ l) : (l ++ [x]).Nodup :=
  List.nodup_append.mpr ⟨hl, List.nodup_singleton x,
    fun _ ha _ hb heq ↦ hx (List.mem_singleton.mp hb ▸ heq ▸ ha)⟩

private structure DFSInv {n : ℕ} (G : SimpleGraph (Fin n)) (bit : ℕ → Bool)
    (st : GraphDFSState G) : Prop where
  active_nodup : st.active.Nodup
  disj_proc_act : Disjoint st.processed st.active.toFinset
  disj_proc_unv : Disjoint st.processed st.unvisited
  disj_act_unv : Disjoint st.active.toFinset st.unvisited
  union_univ : st.processed ∪ st.active.toFinset ∪ st.unvisited = Finset.univ
  log_nodup : st.queryLog.Nodup
  active_chain : st.active.IsChain (fun a b ↦
    ∃ (i : ℕ) (hi : i < st.queryLog.length), (st.queryLog[i]'hi).1 = s(a, b) ∧ bit i = true)
  pos_disj_unv : ∀ (i : ℕ) (hi : i < st.queryLog.length), bit i = true →
    ∀ (x : Fin n), ∀ u ∈ st.unvisited, (st.queryLog[i]'hi).1 ≠ s(x, u)
  cut_queried : ∀ w ∈ st.processed, ∀ u ∈ st.unvisited, ∀ h : G.Adj w u,
    (⟨s(w, u), G.mem_edgeSet.mpr h⟩ : G.edgeSet) ∈ st.queryLog
  pos_le_visited : st.unvisited = ∅ ∨
    ((Finset.range st.queryLog.length).filter (fun i ↦ bit i = true)).card ≤
      st.processed.card + st.active.length

private lemma dfsInv_init {n : ℕ} (G : SimpleGraph (Fin n)) (bit : ℕ → Bool) :
    DFSInv G bit (dfsInit G) :=
  ⟨List.nodup_nil, by simp, by simp, by simp, by simp, List.nodup_nil, List.isChain_nil,
    fun _ hi ↦ by simp at hi, by simp, Or.inr (by simp)⟩

private lemma dfsInv_log_length_le {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {bit : ℕ → Bool} {st : GraphDFSState G} (h : DFSInv G bit st) :
    st.queryLog.length ≤ Fintype.card G.edgeSet := by
  rw [← List.toFinset_card_of_nodup h.log_nodup]; exact Finset.card_le_univ _

private lemma dfsInv_log_length_lt_of_notMem {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {bit : ℕ → Bool} {st : GraphDFSState G} (h : DFSInv G bit st)
    {e : G.edgeSet} (he : e ∉ st.queryLog) :
    st.queryLog.length < Fintype.card G.edgeSet := by
  have hle : (insert e st.queryLog.toFinset).card ≤ Fintype.card G.edgeSet := Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem (List.mem_toFinset.not.mpr he),
    List.toFinset_card_of_nodup h.log_nodup] at hle
  omega

private lemma isChain_queryLog_append {n : ℕ} {G : SimpleGraph (Fin n)} {bit : ℕ → Bool}
    {L : List (Fin n)} {q : List G.edgeSet} {e : G.edgeSet}
    (hch : L.IsChain (fun a b ↦
      ∃ (i : ℕ) (hi : i < q.length), (q[i]'hi).1 = s(a, b) ∧ bit i = true)) :
    L.IsChain (fun a b ↦
      ∃ (i : ℕ) (hi : i < (q ++ [e]).length), ((q ++ [e])[i]'hi).1 = s(a, b) ∧ bit i = true) :=
  hch.imp fun _ _ ⟨i, hi, hget, hbi⟩ ↦
    ⟨i, by rw [List.length_append]; omega, by rw [List.getElem_append_left hi]; exact hget, hbi⟩

private lemma dfsInv_step {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {bit : ℕ → Bool} {st : GraphDFSState G} (h : DFSInv G bit st) :
    DFSInv G bit (dfsStep G bit st) := by
  unfold dfsStep
  by_cases hU : st.unvisited.Nonempty
  · rw [dite_eq_left hU]
    have hpos : ((Finset.range st.queryLog.length).filter (fun i ↦ bit i = true)).card ≤
        st.processed.card + st.active.length :=
      h.pos_le_visited.resolve_left (Finset.nonempty_iff_ne_empty.mp hU)
    cases hact : st.active with
    | nil =>
      dsimp only
      set v := st.unvisited.min' hU
      have hv : v ∈ st.unvisited := Finset.min'_mem st.unvisited hU
      have hv_proc : v ∉ st.processed := Finset.disjoint_right.mp h.disj_proc_unv hv
      refine ⟨List.nodup_singleton v, by simpa using hv_proc,
        h.disj_proc_unv.mono_right (Finset.erase_subset v st.unvisited), by simp, ?_,
        h.log_nodup, List.isChain_singleton v,
        fun i hi hb x u hu ↦ h.pos_disj_unv i hi hb x u (Finset.mem_of_mem_erase hu),
        fun w hw u hu hadj ↦ h.cut_queried w hw u (Finset.mem_of_mem_erase hu) hadj, ?_⟩
      · ext x; have hx := Finset.ext_iff.mp h.union_univ x
        simp only [hact, List.toFinset_nil, Finset.union_empty] at hx
        by_cases hxv : x = v
        · subst hxv; simp
        · simpa [hxv] using hx
      · right; simp only [hact, List.length_nil, add_zero] at hpos; simp; omega
    | cons a rest =>
      dsimp only
      have hnd_cons := List.nodup_cons.mp (hact ▸ h.active_nodup)
      have ha_act : a ∈ st.active.toFinset := by simp [hact]
      set cand := st.unvisited.filter (fun u ↦
        ∃ h : G.Adj a u, (⟨s(a, u), G.mem_edgeSet.mpr h⟩ : G.edgeSet) ∉ st.queryLog)
      by_cases hC : cand.Nonempty
      · rw [dite_eq_left hC]
        set u₀ := cand.min' hC
        obtain ⟨hu₀_unv, hadj, he_not_log⟩ := Finset.mem_filter.mp (Finset.min'_mem cand hC)
        set e : G.edgeSet := ⟨s(a, u₀), G.mem_edgeSet.mpr hadj⟩
        by_cases hb : bit st.queryLog.length = true
        · rw [ite_eq_left_iff.mpr fun h' ↦ (h' hb).elim]
          have hu₀_na : u₀ ∉ st.active.toFinset := Finset.disjoint_right.mp h.disj_act_unv hu₀_unv
          have hu₀_np : u₀ ∉ st.processed := Finset.disjoint_right.mp h.disj_proc_unv hu₀_unv
          refine ⟨List.nodup_cons.mpr ⟨by simpa [hact] using List.mem_toFinset.not.mp hu₀_na,
              hact ▸ h.active_nodup⟩,
            by rw [List.toFinset_cons, Finset.disjoint_insert_right]
               exact ⟨hu₀_np, hact ▸ h.disj_proc_act⟩,
            h.disj_proc_unv.mono_right (Finset.erase_subset u₀ st.unvisited),
            by rw [List.toFinset_cons, Finset.disjoint_insert_left]
               exact ⟨Finset.notMem_erase u₀ st.unvisited,
                 (hact ▸ h.disj_act_unv).mono_right (Finset.erase_subset u₀ st.unvisited)⟩,
            ?_, nodup_append_singleton h.log_nodup he_not_log,
            List.isChain_cons_cons.mpr ⟨⟨st.queryLog.length, by simp,
              by simp [e, u₀, cand, Sym2.eq_swap], hb⟩,
              isChain_queryLog_append (hact ▸ h.active_chain)⟩,
            ?_, fun w hw u hu hadj' ↦ List.mem_append_left _
              (h.cut_queried w hw u (Finset.mem_of_mem_erase hu) hadj'), ?_⟩
          · ext x; have hx := Finset.ext_iff.mp h.union_univ x
            by_cases hxu : x = u₀
            · subst hxu; simp [u₀, cand]
            · simp only [u₀, cand] at hxu; simpa [hact, hxu] using hx
          · intro i hi hbi x u hu heq
            obtain ⟨hu_ne, hu_unv⟩ := Finset.mem_erase.mp hu
            rw [List.length_append, List.length_singleton] at hi
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
            · rw [List.getElem_append_left hlt] at heq
              exact h.pos_disj_unv i hlt hbi x u hu_unv heq
            · simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
                List.getElem_cons_zero, e] at heq
              rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
              · exact hu_ne rfl
              · exact Finset.disjoint_left.mp h.disj_act_unv ha_act hu_unv
          · right; dsimp only
            rw [List.length_append, List.length_singleton, Finset.range_add_one,
              Finset.filter_insert]
            simp only [hb, ↓reduceIte, List.length_cons]
            rw [Finset.card_insert_of_notMem (by simp)]
            rw [hact, List.length_cons] at hpos; omega
        · rw [ite_eq_right_iff.mpr fun h' ↦ (hb h').elim]
          refine ⟨hact ▸ h.active_nodup, hact ▸ h.disj_proc_act, h.disj_proc_unv,
            hact ▸ h.disj_act_unv, hact ▸ h.union_univ,
            nodup_append_singleton h.log_nodup he_not_log,
            isChain_queryLog_append (hact ▸ h.active_chain), ?_,
            fun w hw u hu hadj' ↦ List.mem_append_left _ (h.cut_queried w hw u hu hadj'), ?_⟩
          · intro i hi hbi x u hu
            rw [List.length_append, List.length_singleton] at hi
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
            · rw [List.getElem_append_left hlt]; exact h.pos_disj_unv i hlt hbi x u hu
            · exact (hb hbi).elim
          · right; dsimp only
            rw [List.length_append, List.length_singleton, Finset.range_add_one,
              Finset.filter_insert]
            simp only [hb]; simpa [hact] using hpos
      · rw [dite_eq_right hC]
        have hcand_empty : ∀ u ∈ st.unvisited, ∀ hadj : G.Adj a u,
            (⟨s(a, u), G.mem_edgeSet.mpr hadj⟩ : G.edgeSet) ∈ st.queryLog := fun u hu hadj ↦ by
          by_contra hnq; exact hC ⟨u, Finset.mem_filter.mpr ⟨hu, hadj, hnq⟩⟩
        have ha_np : a ∉ st.processed := Finset.disjoint_right.mp h.disj_proc_act ha_act
        have ha_nu : a ∉ st.unvisited := Finset.disjoint_left.mp h.disj_act_unv ha_act
        refine ⟨hnd_cons.2,
          Finset.disjoint_insert_left.mpr ⟨List.mem_toFinset.not.mpr hnd_cons.1,
            h.disj_proc_act.mono_right (by simp [hact])⟩,
          Finset.disjoint_insert_left.mpr ⟨ha_nu, h.disj_proc_unv⟩,
          h.disj_act_unv.mono_left (by simp [hact]), ?_, h.log_nodup,
          by have hch := hact ▸ h.active_chain
             cases rest with
             | nil => exact List.isChain_nil
             | cons b bs => exact (List.isChain_cons_cons.mp hch).2,
          h.pos_disj_unv,
          fun w hw u hu hadj ↦ (Finset.mem_insert.mp hw).elim
            (fun haw ↦ by subst haw; exact hcand_empty u hu hadj)
            (fun hw' ↦ h.cut_queried w hw' u hu hadj), ?_⟩
        · ext x; have hx := Finset.ext_iff.mp h.union_univ x
          simpa [hact, Finset.insert_union, Finset.union_assoc, or_left_comm, or_assoc] using hx
        · right; dsimp only; rw [hact, List.length_cons] at hpos
          rw [Finset.card_insert_of_notMem ha_np]; omega
  · rw [dite_eq_right hU]
    have hu_empty : st.unvisited = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
    cases hfind : (dfsAllEdges G).find? (fun e ↦ decide (e ∉ st.queryLog)) with
    | none => exact h
    | some e =>
      have he_not : e ∉ st.queryLog := by simpa using List.find?_some hfind
      refine ⟨h.active_nodup, h.disj_proc_act, h.disj_proc_unv, h.disj_act_unv, h.union_univ,
        nodup_append_singleton h.log_nodup he_not, isChain_queryLog_append h.active_chain,
        fun _ _ _ _ u hu ↦ (hu_empty ▸ hu |> Finset.notMem_empty u).elim,
        fun _ _ u hu _ ↦ (hu_empty ▸ hu |> Finset.notMem_empty u).elim, Or.inl hu_empty⟩

private lemma dfsInv_run {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (bit : ℕ → Bool) (t : ℕ) : DFSInv G bit (dfsRun G bit t) := by
  induction t with
  | zero => exact dfsInv_init G bit
  | succ t ih => rw [dfsRun_succ]; exact dfsInv_step ih

/-- **DFS vertex-partition invariant**: at every step `t`, `processed`, `active.toFinset`, and
`unvisited` are pairwise disjoint, their union is `Finset.univ`, and `active` is duplicate-free. -/
theorem dfsRun_partition {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (bit : ℕ → Bool) (t : ℕ) :
    let st := dfsRun G bit t
    st.active.Nodup ∧ Disjoint st.processed st.active.toFinset ∧
      Disjoint st.processed st.unvisited ∧ Disjoint st.active.toFinset st.unvisited ∧
      st.processed ∪ st.active.toFinset ∪ st.unvisited = Finset.univ := by
  have h := dfsInv_run G bit t
  exact ⟨h.active_nodup, h.disj_proc_act, h.disj_proc_unv, h.disj_act_unv, h.union_univ⟩

/-- **DFS vertex-count identity**: at every step `t`, `|W| + |A| + |U| = n`. -/
theorem dfsRun_card_partition {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (bit : ℕ → Bool) (t : ℕ) :
    (dfsRun G bit t).processed.card + (dfsRun G bit t).active.length +
      (dfsRun G bit t).unvisited.card = n := by
  have h := dfsInv_run G bit t
  have hdisj := Finset.disjoint_union_left.mpr ⟨h.disj_proc_unv, h.disj_act_unv⟩
  have hcard := congrArg Finset.card h.union_univ
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint h.disj_proc_act,
    List.toFinset_card_of_nodup h.active_nodup, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

/-- **Visited-plus-unvisited count**: `visitedCard + |U| = n` at every step `t`. -/
theorem dfsRun_visitedCard_add_unvisited {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (bit : ℕ → Bool) (t : ℕ) :
    (dfsRun G bit t).visitedCard + (dfsRun G bit t).unvisited.card = n := by
  rw [GraphDFSState.visitedCard_def]; exact dfsRun_card_partition G bit t

/-- **DFS query-log deduplication**: no edge of `G` is queried twice. -/
theorem dfsRun_queryLog_nodup {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (bit : ℕ → Bool) (t : ℕ) : (dfsRun G bit t).queryLog.Nodup :=
  (dfsInv_run G bit t).log_nodup

/-- The query log never exceeds `Fintype.card G.edgeSet` in length. -/
theorem dfsRun_queryLog_length_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (bit : ℕ → Bool) (t : ℕ) : (dfsRun G bit t).queryLog.length ≤ Fintype.card G.edgeSet :=
  dfsInv_log_length_le (dfsInv_run G bit t)

private lemma dfsStep_queryLog_prefix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (bit : ℕ → Bool) (st : GraphDFSState G) :
    st.queryLog <+: (dfsStep G bit st).queryLog := by
  unfold dfsStep
  by_cases hU : st.unvisited.Nonempty
  · rw [dite_eq_left hU]
    cases st.active with
    | nil => exact List.prefix_rfl
    | cons a rest => dsimp only; split_ifs <;> simp [List.prefix_append]
  · rw [dite_eq_right hU]
    cases (dfsAllEdges G).find? (fun e ↦ decide (e ∉ st.queryLog)) with
    | none => exact List.prefix_rfl
    | some e => exact List.prefix_append _ _

/-- The query log grows monotonically by appending at the end. -/
theorem dfsRun_queryLog_prefix_mono {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (bit : ℕ → Bool) {s t : ℕ} (hst : s ≤ t) :
    (dfsRun G bit s).queryLog <+: (dfsRun G bit t).queryLog := by
  induction hst with
  | refl => exact List.prefix_rfl
  | @step m _ ih => rw [dfsRun_succ]; exact ih.trans (dfsStep_queryLog_prefix G bit _)

/-- The number of queries performed is monotone nondecreasing in `t`. -/
theorem dfsRun_queryLog_length_mono {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (bit : ℕ → Bool) {s t : ℕ} (hst : s ≤ t) :
    (dfsRun G bit s).queryLog.length ≤ (dfsRun G bit t).queryLog.length :=
  (dfsRun_queryLog_prefix_mono G bit hst).length_le

/-- Each DFS step performs at most one edge query. -/
theorem dfsRun_queryLog_length_le_add_one {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (bit : ℕ → Bool) (t : ℕ) :
    (dfsRun G bit (t + 1)).queryLog.length ≤ (dfsRun G bit t).queryLog.length + 1 := by
  rw [dfsRun_succ]; set st := dfsRun G bit t; unfold dfsStep
  by_cases hU : st.unvisited.Nonempty
  · rw [dite_eq_left hU]
    cases st.active with
    | nil => simp
    | cons a rest => dsimp only; split_ifs <;> simp
  · rw [dite_eq_right hU]
    cases (dfsAllEdges G).find? (fun e ↦ decide (e ∉ st.queryLog)) <;> simp

private lemma dfsStep_visitedCard_bounds {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {bit : ℕ → Bool} {st : GraphDFSState G} (h : DFSInv G bit st) :
    st.visitedCard ≤ (dfsStep G bit st).visitedCard ∧
      (dfsStep G bit st).visitedCard ≤ st.visitedCard + 1 := by
  unfold dfsStep
  by_cases hU : st.unvisited.Nonempty
  · rw [dite_eq_left hU]
    cases hact : st.active with
    | nil => simp [GraphDFSState.visitedCard_def, hact]
    | cons a rest =>
      dsimp only
      split_ifs
      · simp only [GraphDFSState.visitedCard_def, hact, List.length_cons]; omega
      · simp only [GraphDFSState.visitedCard_def, hact, List.length_cons]; omega
      · have ha_np : a ∉ st.processed := Finset.disjoint_right.mp h.disj_proc_act (by simp [hact])
        simp only [GraphDFSState.visitedCard_def, hact, Finset.card_insert_of_notMem ha_np,
          List.length_cons]
        omega
  · rw [dite_eq_right hU]
    cases (dfsAllEdges G).find? (fun e ↦ decide (e ∉ st.queryLog)) <;>
      simp [GraphDFSState.visitedCard_def]

/-- The number of visited vertices `|W| + |A|` is monotone nondecreasing in `t`. -/
theorem dfsRun_visitedCard_mono {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (bit : ℕ → Bool) {s t : ℕ} (hst : s ≤ t) :
    (dfsRun G bit s).visitedCard ≤ (dfsRun G bit t).visitedCard := by
  induction hst with
  | refl => exact le_refl _
  | @step m _ ih =>
    rw [dfsRun_succ]
    exact ih.trans (dfsStep_visitedCard_bounds (dfsInv_run G bit m)).1

/-- Each DFS step increases `|W| + |A|` by at most `1`. -/
theorem dfsRun_step_visitedCard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (bit : ℕ → Bool) (t : ℕ) :
    (dfsRun G bit (t + 1)).visitedCard ≤ (dfsRun G bit t).visitedCard + 1 := by
  rw [dfsRun_succ]; exact (dfsStep_visitedCard_bounds (dfsInv_run G bit t)).2

/-- **Positive-query bound**: at every step `t`, either `unvisited` is empty, or the number of
positive query answers so far is at most `|W| + |A|`. -/
theorem dfsRun_posQueries_le_visitedCard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (bit : ℕ → Bool) (t : ℕ) :
    (dfsRun G bit t).unvisited = ∅ ∨
      ((Finset.range (dfsRun G bit t).queryLog.length).filter (fun i ↦ bit i = true)).card ≤
        (dfsRun G bit t).visitedCard :=
  (dfsInv_run G bit t).pos_le_visited

private def dfsPotential {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (st : GraphDFSState G) : ℕ :=
  2 * st.unvisited.card + (if st.unvisited.Nonempty then st.active.length else 0) +
    (Fintype.card G.edgeSet - st.queryLog.length)

private lemma dfsStep_fix_of_terminal {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {bit : ℕ → Bool} {st : GraphDFSState G} (h : DFSInv G bit st)
    (hU : st.unvisited = ∅) (hQ : st.queryLog.length = Fintype.card G.edgeSet) :
    dfsStep G bit st = st := by
  unfold dfsStep
  rw [dite_eq_right (Finset.not_nonempty_iff_eq_empty.mpr hU)]
  have hfull : st.queryLog.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup h.log_nodup, hQ])
  have hnone : (dfsAllEdges G).find? (fun e ↦ decide (e ∉ st.queryLog)) = none := by
    rw [List.find?_eq_none]
    intro e _
    simp [List.mem_toFinset.mp (hfull ▸ Finset.mem_univ e)]
  rw [hnone]

private lemma dfsPotential_step_lt {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {bit : ℕ → Bool} {st : GraphDFSState G} (h : DFSInv G bit st)
    (hnt : st.unvisited.Nonempty ∨ st.queryLog.length < Fintype.card G.edgeSet) :
    dfsPotential G (dfsStep G bit st) < dfsPotential G st := by
  unfold dfsStep
  by_cases hU : st.unvisited.Nonempty
  · rw [dite_eq_left hU]
    cases hact : st.active with
    | nil =>
      dsimp only [dfsPotential]
      have hcard := Finset.card_erase_add_one (Finset.min'_mem st.unvisited hU)
      simp only [hU, ↓reduceIte, hact, List.length_nil, List.length_singleton]
      split_ifs <;> omega
    | cons a rest =>
      dsimp only
      by_cases hC : (st.unvisited.filter (fun u ↦
          ∃ h : G.Adj a u, (⟨s(a, u), G.mem_edgeSet.mpr h⟩ : G.edgeSet) ∉ st.queryLog)).Nonempty
      · rw [dite_eq_left hC]
        obtain ⟨hu₀_unv, _, he_not⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hC)
        have hq_lt := dfsInv_log_length_lt_of_notMem h he_not
        have hcard_u := Finset.card_erase_add_one hu₀_unv
        by_cases hb : bit st.queryLog.length = true
        · rw [ite_eq_left_iff.mpr fun h' ↦ (h' hb).elim]
          dsimp only [dfsPotential]
          simp only [hU, ↓reduceIte, hact, List.length_cons, List.length_append]
          split_ifs <;> omega
        · rw [ite_eq_right_iff.mpr fun h' ↦ (hb h').elim]
          dsimp only [dfsPotential]
          simp only [hU, ↓reduceIte, hact, List.length_cons, List.length_append]
          omega
      · rw [dite_eq_right hC]
        dsimp only [dfsPotential]
        simp only [hU, ↓reduceIte, hact, List.length_cons]; omega
  · rw [dite_eq_right hU]
    have hq_lt : st.queryLog.length < Fintype.card G.edgeSet := hnt.resolve_left hU
    have hex : ∃ e : G.edgeSet, e ∉ st.queryLog := by
      by_contra hall; push Not at hall
      have hfull : st.queryLog.toFinset = Finset.univ := by ext e; simp [hall e]
      have hlen : st.queryLog.length = Fintype.card G.edgeSet := by
        rw [← List.toFinset_card_of_nodup h.log_nodup, hfull, Finset.card_univ]
      omega
    obtain ⟨e₀, he₀⟩ := hex
    cases hfind : (dfsAllEdges G).find? (fun e ↦ decide (e ∉ st.queryLog)) with
    | none =>
      exfalso; have := List.find?_eq_none.mp hfind e₀ (mem_dfsAllEdges G e₀); simp [he₀] at this
    | some e =>
      dsimp only [dfsPotential]
      simp only [hU, ↓reduceIte, List.length_append, List.length_singleton]; omega

/-- **Finite-horizon termination**: by step `dfsHorizon G = 2 * n + Fintype.card G.edgeSet`,
`unvisited` is empty and every edge of `G` has been queried exactly once. -/
theorem dfsRun_terminal {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (bit : ℕ → Bool) :
    (dfsRun G bit (dfsHorizon G)).unvisited = ∅ ∧
      (dfsRun G bit (dfsHorizon G)).queryLog.length = Fintype.card G.edgeSet ∧
      ∀ e : G.edgeSet, e ∈ (dfsRun G bit (dfsHorizon G)).queryLog := by
  set T := dfsHorizon G
  have hbound : ∀ t : ℕ,
      ((dfsRun G bit t).unvisited = ∅ ∧
        (dfsRun G bit t).queryLog.length = Fintype.card G.edgeSet) ∨
      dfsPotential G (dfsRun G bit t) + t ≤ T := fun t ↦ by
    induction t with
    | zero =>
      right
      simp only [dfsRun_zero, dfsPotential, dfsInit_unvisited, dfsInit_active, dfsInit_queryLog,
        Finset.card_univ, Fintype.card_fin, List.length_nil, ite_self, add_zero, Nat.sub_zero,
        T, dfsHorizon_def]
      exact le_refl _
    | succ t ih =>
      rw [dfsRun_succ]
      have hinv := dfsInv_run G bit t
      rcases ih with ⟨hU, hQ⟩ | hle
      · left; rw [dfsStep_fix_of_terminal hinv hU hQ]; exact ⟨hU, hQ⟩
      · by_cases hterm : (dfsRun G bit t).unvisited = ∅ ∧
            (dfsRun G bit t).queryLog.length = Fintype.card G.edgeSet
        · left; rw [dfsStep_fix_of_terminal hinv hterm.1 hterm.2]; exact hterm
        · right
          have hq_le := dfsInv_log_length_le hinv
          have hnt : (dfsRun G bit t).unvisited.Nonempty ∨
              (dfsRun G bit t).queryLog.length < Fintype.card G.edgeSet := by
            by_cases hu : (dfsRun G bit t).unvisited.Nonempty
            · exact Or.inl hu
            · right; have hu0 := Finset.not_nonempty_iff_eq_empty.mp hu
              have hne : (dfsRun G bit t).queryLog.length ≠ Fintype.card G.edgeSet :=
                fun hq ↦ hterm ⟨hu0, hq⟩
              omega
          have hlt := dfsPotential_step_lt hinv hnt; omega
  have htermT : (dfsRun G bit T).unvisited = ∅ ∧
      (dfsRun G bit T).queryLog.length = Fintype.card G.edgeSet := by
    rcases hbound T with hterm | hle
    · exact hterm
    · have hp0 : dfsPotential G (dfsRun G bit T) = 0 := by omega
      have hq_le := dfsInv_log_length_le (dfsInv_run G bit T)
      simp only [dfsPotential] at hp0
      exact ⟨Finset.card_eq_zero.mp (by omega), by omega⟩
  refine ⟨htermT.1, htermT.2, fun e ↦ ?_⟩
  have hfull : (dfsRun G bit T).queryLog.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup (dfsRun_queryLog_nodup G bit T),
      htermT.2])
  exact List.mem_toFinset.mp (hfull ▸ Finset.mem_univ e)

private lemma dfsRun_stabilizes {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (bit : ℕ → Bool) (t : ℕ) :
    ∃ s ≤ dfsHorizon G, dfsRun G bit t = dfsRun G bit s := by
  set T := dfsHorizon G
  rcases le_or_gt t T with ht | ht
  · exact ⟨t, ht, rfl⟩
  · refine ⟨T, le_refl T, ?_⟩
    obtain ⟨hU, hQ, _⟩ := dfsRun_terminal G bit
    have hfix : ∀ d : ℕ, dfsRun G bit (T + d) = dfsRun G bit T := fun d ↦ by
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [Nat.add_succ, dfsRun_succ, ih]
        exact dfsStep_fix_of_terminal (dfsInv_run G bit T) hU hQ
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht.le
    exact hfix d

private lemma discrete_ivt {f : ℕ → ℕ} {N m : ℕ}
    (hf0 : f 0 = 0) (hstep : ∀ t, f (t + 1) ≤ f t + 1) (hm : m ≤ f N) :
    ∃ t ≤ N, f t = m := by
  induction N with
  | zero => exact ⟨0, le_refl 0, by omega⟩
  | succ N ih =>
    by_cases hle : m ≤ f N
    · obtain ⟨t, ht, hft⟩ := ih hle; exact ⟨t, Nat.le_succ_of_le ht, hft⟩
    · have := hstep N; exact ⟨N + 1, le_refl _, by omega⟩

/-- **Intermediate-value lemma for query counts**: for any `q ≤ Fintype.card G.edgeSet`, there is
a step `t ≤ dfsHorizon G` at which exactly `q` edges have been queried. -/
theorem exists_time_queryLog_length_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (bit : ℕ → Bool) {q : ℕ} (hq : q ≤ Fintype.card G.edgeSet) :
    ∃ t ≤ dfsHorizon G, (dfsRun G bit t).queryLog.length = q :=
  discrete_ivt (by simp) (dfsRun_queryLog_length_le_add_one G bit)
    (by rw [(dfsRun_terminal G bit).2.1]; exact hq)

/-- **Intermediate-value lemma for visited counts**: for any `t₁` and any
`m ≤ (dfsRun G bit t₁).visitedCard`, there is a step `t₂ ≤ t₁` at which `|W| + |A| = m`. -/
theorem exists_time_visitedCard_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (bit : ℕ → Bool) {t₁ m : ℕ} (hm : m ≤ (dfsRun G bit t₁).visitedCard) :
    ∃ t₂ ≤ t₁, (dfsRun G bit t₂).visitedCard = m :=
  discrete_ivt (by simp) (dfsRun_step_visitedCard G bit) hm

end Invariants

section BijectionAndMeasure

private noncomputable def fullEdgeOrder {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (bit : ℕ → Bool) : List G.edgeSet :=
  (dfsRun G bit (dfsHorizon G)).queryLog

private lemma fullEdgeOrder_nodup {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (bit : ℕ → Bool) : (fullEdgeOrder G bit).Nodup :=
  dfsRun_queryLog_nodup G bit (dfsHorizon G)

private lemma fullEdgeOrder_length {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (bit : ℕ → Bool) : (fullEdgeOrder G bit).length = Fintype.card G.edgeSet :=
  (dfsRun_terminal G bit).2.1

private noncomputable def tapeOpenEdgeFinset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (tape : Fin (Fintype.card G.edgeSet) → Bool) : Finset G.edgeSet :=
  ((Finset.univ : Finset (Fin (Fintype.card G.edgeSet))).filter (fun i ↦ tape i = true)).image
    (fun i ↦ (fullEdgeOrder G (extendTape tape))[i.1]'(by rw [fullEdgeOrder_length]; exact i.2))

private lemma getElem_fullEdgeOrder_mem_tapeOpenEdgeFinset_iff {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (tape : Fin (Fintype.card G.edgeSet) → Bool) (i : Fin (Fintype.card G.edgeSet)) :
    (fullEdgeOrder G (extendTape tape))[i.1]'(by rw [fullEdgeOrder_length]; exact i.2) ∈
      tapeOpenEdgeFinset G tape ↔ tape i = true := by
  have hnd := fullEdgeOrder_nodup G (extendTape tape)
  simp only [tapeOpenEdgeFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj, heq⟩ ↦ Fin.ext (hnd.getElem_inj_iff.mp heq) ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩

private noncomputable def tapeToEdgeConfig {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (tape : Fin (Fintype.card G.edgeSet) → Bool) : G.edgeSet → Bool :=
  fun e ↦ decide (e ∈ tapeOpenEdgeFinset G tape)

private lemma tapeToEdgeConfig_getElem {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (tape : Fin (Fintype.card G.edgeSet) → Bool) (i : Fin (Fintype.card G.edgeSet)) :
    tapeToEdgeConfig G tape
      ((fullEdgeOrder G (extendTape tape))[i.1]'(by rw [fullEdgeOrder_length]; exact i.2)) =
      tape i := by
  apply Bool.eq_iff_iff.mpr
  simp only [tapeToEdgeConfig, decide_eq_true_eq]
  exact getElem_fullEdgeOrder_mem_tapeOpenEdgeFinset_iff G tape i

private lemma dfsStep_agree_step {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {b₁ b₂ : ℕ → Bool} {m : ℕ} (hagree : ∀ k < m, b₁ k = b₂ k)
    (st : GraphDFSState G) (hle : st.queryLog.length ≤ m) :
    (dfsStep G b₁ st = dfsStep G b₂ st ∧ (dfsStep G b₁ st).queryLog.length ≤ m) ∨
      ∃ p : List G.edgeSet, p.length = m + 1 ∧
        p <+: (dfsStep G b₁ st).queryLog ∧ p <+: (dfsStep G b₂ st).queryLog := by
  unfold dfsStep
  by_cases hU : st.unvisited.Nonempty
  · rw [dite_eq_left hU, dite_eq_left hU]
    cases st.active with
    | nil => left; exact ⟨rfl, hle⟩
    | cons a rest =>
      dsimp only
      by_cases hC : (st.unvisited.filter (fun u ↦
          ∃ h : G.Adj a u, (⟨s(a, u), G.mem_edgeSet.mpr h⟩ : G.edgeSet) ∉ st.queryLog)).Nonempty
      · rw [dite_eq_left hC, dite_eq_left hC]
        rcases lt_or_eq_of_le hle with hlt | heq
        · left; rw [hagree _ hlt]; refine ⟨rfl, ?_⟩
          split_ifs <;> (simp only [List.length_append, List.length_singleton]; omega)
        · right
          set cand := st.unvisited.filter (fun u ↦
            ∃ h : G.Adj a u, (⟨s(a, u), G.mem_edgeSet.mpr h⟩ : G.edgeSet) ∉ st.queryLog)
          have hadj : G.Adj a (cand.min' hC) := (Finset.mem_filter.mp (Finset.min'_mem cand hC)).2.1
          set e : G.edgeSet := ⟨s(a, cand.min' hC), G.mem_edgeSet.mpr hadj⟩
          refine ⟨st.queryLog ++ [e], by simp [heq], ?_, ?_⟩ <;>
            (split_ifs <;> exact List.prefix_rfl)
      · left; rw [dite_eq_right hC, dite_eq_right hC]; exact ⟨rfl, hle⟩
  · rw [dite_eq_right hU, dite_eq_right hU]
    cases hfind : (dfsAllEdges G).find? (fun e ↦ decide (e ∉ st.queryLog)) with
    | none => left; exact ⟨rfl, hle⟩
    | some e =>
      rcases lt_or_eq_of_le hle with hlt | heq
      · left; exact ⟨rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
      · right; exact ⟨st.queryLog ++ [e], by simp [heq], List.prefix_rfl, List.prefix_rfl⟩

private lemma getElem_of_prefix {α : Type*} {p l : List α} (hp : p <+: l) {k : ℕ}
    (hk : k < p.length) (hkl : k < l.length) : l[k]'hkl = p[k]'hk := by
  obtain ⟨r, rfl⟩ := hp; exact List.getElem_append_left hk

private lemma fullEdgeOrder_getElem_eq_of_agree_lt {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {b₁ b₂ : ℕ → Bool} (i : Fin (Fintype.card G.edgeSet))
    (hagree : ∀ k < i.1, b₁ k = b₂ k) :
    (fullEdgeOrder G b₁)[i.1]'(by rw [fullEdgeOrder_length]; exact i.2) =
      (fullEdgeOrder G b₂)[i.1]'(by rw [fullEdgeOrder_length]; exact i.2) := by
  have hiter : ∀ t : ℕ,
      (dfsRun G b₁ t = dfsRun G b₂ t ∧ (dfsRun G b₁ t).queryLog.length ≤ i.1) ∨
      ∃ p : List G.edgeSet, p.length = i.1 + 1 ∧
        p <+: (dfsRun G b₁ t).queryLog ∧ p <+: (dfsRun G b₂ t).queryLog := fun t ↦ by
    induction t with
    | zero => left; simp
    | succ t ih =>
      rw [dfsRun_succ, dfsRun_succ]
      rcases ih with ⟨heq_t, hle⟩ | ⟨p, hp_len, hp1, hp2⟩
      · rw [← heq_t]; exact dfsStep_agree_step hagree _ hle
      · exact Or.inr ⟨p, hp_len, hp1.trans (dfsStep_queryLog_prefix G b₁ _),
          hp2.trans (dfsStep_queryLog_prefix G b₂ _)⟩
  rcases hiter (dfsHorizon G) with ⟨hT, _⟩ | ⟨p, hp_len, hp1, hp2⟩
  · have hfull : fullEdgeOrder G b₁ = fullEdgeOrder G b₂ := by simp only [fullEdgeOrder, hT]
    simp [hfull]
  · have hip : i.1 < p.length := by omega
    exact (getElem_of_prefix hp1 hip _).trans (getElem_of_prefix hp2 hip _).symm

private lemma tapeToEdgeConfig_bijective {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Function.Bijective (tapeToEdgeConfig G) := by
  have hinj : Function.Injective (tapeToEdgeConfig G) := by
    intro t₁ t₂ hEq
    by_contra hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    set D := Finset.univ.filter (fun j : Fin (Fintype.card G.edgeSet) ↦ t₁ j ≠ t₂ j)
    have hD : D.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ := D.min' hD
    have hi₀_ne : t₁ i₀ ≠ t₂ i₀ := (Finset.mem_filter.mp (Finset.min'_mem D hD)).2
    have hagree : ∀ k < i₀.1, extendTape t₁ k = extendTape t₂ k := fun k hk ↦ by
      have hk_lt : k < Fintype.card G.edgeSet := lt_trans hk i₀.2
      have hnotMem : (⟨k, hk_lt⟩ : Fin (Fintype.card G.edgeSet)) ∉ D := fun hm ↦
        (Finset.min'_le D ⟨k, hk_lt⟩ hm).not_gt hk
      have heq_k : t₁ ⟨k, hk_lt⟩ = t₂ ⟨k, hk_lt⟩ := by simpa [D] using hnotMem
      rw [extendTape_of_lt _ hk_lt, extendTape_of_lt _ hk_lt, heq_k]
    have hedge_eq := fullEdgeOrder_getElem_eq_of_agree_lt G i₀ hagree
    have h1 := tapeToEdgeConfig_getElem G t₁ i₀
    have h2 := tapeToEdgeConfig_getElem G t₂ i₀
    rw [hedge_eq, hEq] at h1
    exact hi₀_ne (h1.symm.trans h2)
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩

/-- **Deferred-decisions DFS bijection**: deterministic equivalence
`(Fin (Fintype.card G.edgeSet) → Bool) ≃ (G.edgeSet → Bool)` mapping a Bernoulli query tape to the
resulting bond percolation configuration on `G`. -/
noncomputable def dfsTapeEquiv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (Fin (Fintype.card G.edgeSet) → Bool) ≃ (G.edgeSet → Bool) :=
  Equiv.ofBijective (tapeToEdgeConfig G) (tapeToEdgeConfig_bijective G)

/-- **Open-edge count preservation**: `dfsTapeEquiv G tape` has the same number of `true` edges as
`tape` has `true` entries. -/
theorem dfsTapeEquiv_card_true {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (tape : Fin (Fintype.card G.edgeSet) → Bool) :
    (Finset.univ.filter (fun e : G.edgeSet ↦ dfsTapeEquiv G tape e = true)).card =
      (Finset.univ.filter (fun i : Fin (Fintype.card G.edgeSet) ↦ tape i = true)).card := by
  have hfilter : Finset.univ.filter (fun e : G.edgeSet ↦ dfsTapeEquiv G tape e = true) =
      tapeOpenEdgeFinset G tape := by
    ext e; simp [dfsTapeEquiv, tapeToEdgeConfig]
  rw [hfilter]
  have hnd := fullEdgeOrder_nodup G (extendTape tape)
  exact Finset.card_image_of_injective _ fun i j hij ↦ Fin.ext (hnd.getElem_inj_iff.mp hij)

/-- **Query-tape consistency**: at any step `t`, `dfsTapeEquiv G tape` agrees with
`extendTape tape` on every edge already recorded in `(dfsRun G (extendTape tape) t).queryLog`. -/
theorem dfsTapeEquiv_apply_queryLog {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (tape : Fin (Fintype.card G.edgeSet) → Bool) (t : ℕ) {i : ℕ}
    (hi : i < (dfsRun G (extendTape tape) t).queryLog.length) :
    dfsTapeEquiv G tape ((dfsRun G (extendTape tape) t).queryLog[i]'hi) =
      extendTape tape i := by
  obtain ⟨s, hs, heq⟩ := dfsRun_stabilizes G (extendTape tape) t
  have hpref : (dfsRun G (extendTape tape) t).queryLog <+: fullEdgeOrder G (extendTape tape) := by
    rw [heq]; exact dfsRun_queryLog_prefix_mono G (extendTape tape) hs
  have hi_full : i < (fullEdgeOrder G (extendTape tape)).length := lt_of_lt_of_le hi hpref.length_le
  have hi_M : i < Fintype.card G.edgeSet := by rwa [fullEdgeOrder_length] at hi_full
  rw [← getElem_of_prefix hpref hi hi_full, extendTape_of_lt tape hi_M]
  exact tapeToEdgeConfig_getElem G tape ⟨i, hi_M⟩

/-- **Measure-preserving DFS pushforward**: pushing the product Bernoulli tape measure
`bernoulliHomMeasure (Fin (Fintype.card G.edgeSet)) p` forward along `dfsTapeEquiv G` yields
`G.bondMeasure p`. -/
theorem map_dfsTapeEquiv_bernoulliHomMeasure {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (p : unitInterval) :
    (bernoulliHomMeasure (Fin (Fintype.card G.edgeSet)) p).map (dfsTapeEquiv G) =
      G.bondMeasure p := by
  ext A hA
  have hfin : A.Finite := Set.toFinite A
  have hmeas : Measurable (dfsTapeEquiv G) := fun s _ ↦ by
    rw [ProbabilityTheory.measurableSpace_pi_bool_eq_top]; trivial
  rw [(Set.Finite.coe_toFinset hfin).symm, ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Measure.map_apply hmeas (measurableSet_bondEvent_of_finite G _)]
  set tape := (dfsTapeEquiv G).symm ω
  have hpre : dfsTapeEquiv G ⁻¹' {ω} = {tape} := by ext b; simp [tape, Equiv.eq_symm_apply]
  rw [hpre, SimpleGraph.bondMeasure_def, bernoulliHomMeasure_def, bernoulliHomMeasure_def,
    bernoulliProdMeasure_singleton, bernoulliProdMeasure_singleton,
    Finset.prod_ite, Finset.prod_const, Finset.prod_const,
    Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcard1 : (Finset.univ.filter (fun e : G.edgeSet ↦ ω e = true)).card =
      (Finset.univ.filter (fun i : Fin (Fintype.card G.edgeSet) ↦ tape i = true)).card := by
    rw [← (dfsTapeEquiv G).apply_symm_apply ω, dfsTapeEquiv_card_true]
  have hcard0 : (Finset.univ.filter (fun e : G.edgeSet ↦ ¬ ω e = true)).card =
      (Finset.univ.filter (fun i : Fin (Fintype.card G.edgeSet) ↦ ¬ tape i = true)).card := by
    have h1 : Finset.univ.filter (fun e : G.edgeSet ↦ ¬ ω e = true) =
        Finset.univ \ Finset.univ.filter (fun e : G.edgeSet ↦ ω e = true) := by ext e; simp
    have h2 : Finset.univ.filter (fun i : Fin (Fintype.card G.edgeSet) ↦ ¬ tape i = true) =
        Finset.univ \ Finset.univ.filter (fun i : Fin (Fintype.card G.edgeSet) ↦ tape i = true) :=
      by ext i; simp
    rw [h1, h2, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, hcard1]
  rw [hcard1, hcard0]

/-- Real-valued probability transport along `dfsTapeEquiv G`. -/
theorem bernoulliHomMeasure_real_preimage_dfsTapeEquiv {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (p : unitInterval) (A : Set (G.edgeSet → Bool)) :
    (bernoulliHomMeasure (Fin (Fintype.card G.edgeSet)) p).real (dfsTapeEquiv G ⁻¹' A) =
      (G.bondMeasure p).real A := by
  have hmeas : Measurable (dfsTapeEquiv G) := fun s _ ↦ by
    rw [ProbabilityTheory.measurableSpace_pi_bool_eq_top]; trivial
  rw [← map_dfsTapeEquiv_bernoulliHomMeasure G p, Measure.real, Measure.real,
    Measure.map_apply hmeas (measurableSet_bondEvent_of_finite G A)]

end BijectionAndMeasure

section PropertiesP1P2

private lemma exists_isPath_of_isChain_of_nodup {V : Type*} {H : SimpleGraph V} :
    ∀ {L : List V}, L ≠ [] → L.Nodup → L.IsChain H.Adj →
      ∃ (u v : V) (w : H.Walk u v), w.IsPath ∧ w.support = L
  | [x], _, _, _ => ⟨x, x, Walk.nil, Walk.IsPath.nil, rfl⟩
  | x :: y :: rest, _, hnd, hch => by
    obtain ⟨hadj, hch'⟩ := List.isChain_cons_cons.mp hch
    obtain ⟨hx_not, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨u', v', w', hw', hsupp'⟩ :=
      exists_isPath_of_isChain_of_nodup (List.cons_ne_nil y rest) hnd' hch'
    have hy : u' = y := by
      cases w' <;> exact (List.cons.inj hsupp').1
    subst hy
    exact ⟨x, v', Walk.cons hadj w', Walk.IsPath.cons hw' (hsupp' ▸ hx_not), by simp [hsupp']⟩

/-- **Property (P1) (support form)**: whenever the active stack is nonempty, it is the vertex
support of a simple path in `G.bondOpenGraph (dfsTapeEquiv G tape)`. -/
theorem dfsRun_active_exists_walk_isPath {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (tape : Fin (Fintype.card G.edgeSet) → Bool) (t : ℕ)
    (hne : (dfsRun G (extendTape tape) t).active ≠ []) :
    ∃ (u v : Fin n) (w : (G.bondOpenGraph (dfsTapeEquiv G tape)).Walk u v),
      w.IsPath ∧ w.support = (dfsRun G (extendTape tape) t).active := by
  have hinv := dfsInv_run G (extendTape tape) t
  refine exists_isPath_of_isChain_of_nodup hne hinv.active_nodup
    (hinv.active_chain.imp fun a b ⟨i, hi, hget, hbi⟩ ↦ ?_)
  set e := (dfsRun G (extendTape tape) t).queryLog[i]'hi
  have hadj : G.Adj a b := G.mem_edgeSet.mp (hget ▸ e.2)
  rw [SimpleGraph.bondOpenGraph_adj]
  refine ⟨hadj, ?_⟩
  have he_eq : (⟨s(a, b), G.mem_edgeSet.mpr hadj⟩ : G.edgeSet) = e := Subtype.ext hget.symm
  rw [he_eq, dfsTapeEquiv_apply_queryLog G tape t hi]
  exact hbi

/-- **Property (P1)**: at every step `t` with nonempty active stack `A`, the percolated graph
`G.bondOpenGraph (dfsTapeEquiv G tape)` contains a simple path of length `|A| - 1`. -/
theorem dfsRun_active_exists_isPath {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (tape : Fin (Fintype.card G.edgeSet) → Bool) (t : ℕ)
    (hne : (dfsRun G (extendTape tape) t).active ≠ []) :
    HasPathOfLength (G.bondOpenGraph (dfsTapeEquiv G tape))
      ((dfsRun G (extendTape tape) t).active.length - 1) := by
  obtain ⟨u, v, w, hw, hsupp⟩ := dfsRun_active_exists_walk_isPath G tape t hne
  rw [hasPathOfLength_iff]
  refine ⟨u, v, w, hw, ?_⟩
  have hlen : w.support.length = w.length + 1 := w.length_support
  rw [hsupp] at hlen; omega

/-- Contrapositive form of **(P1)**: if `G.bondOpenGraph (dfsTapeEquiv G tape)` contains no path
of length at least `L`, then the active stack has length at most `L` at every step `t`. -/
theorem dfsRun_active_length_le_of_not_hasPathOfLength {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (tape : Fin (Fintype.card G.edgeSet) → Bool) (t L : ℕ)
    (hno : ¬ HasPathOfLength (G.bondOpenGraph (dfsTapeEquiv G tape)) L) :
    (dfsRun G (extendTape tape) t).active.length ≤ L := by
  by_contra hgt; push Not at hgt
  have hne : (dfsRun G (extendTape tape) t).active ≠ [] := fun hnil ↦ by simp [hnil] at hgt
  obtain ⟨u, v, w, hw, hlen⟩ :=
    (hasPathOfLength_iff _ _).mp (dfsRun_active_exists_isPath G tape t hne)
  exact hno ((hasPathOfLength_iff _ _).mpr ⟨u, v, w, hw, by omega⟩)

/-- **Property (P2) (queried-cut form)**: every `G`-edge between `processed` and `unvisited` has
already been queried by step `t`. -/
theorem dfsRun_mem_queryLog_of_adj_processed_unvisited {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (bit : ℕ → Bool) (t : ℕ) {w u : Fin n}
    (hw : w ∈ (dfsRun G bit t).processed) (hu : u ∈ (dfsRun G bit t).unvisited)
    (hadj : G.Adj w u) :
    (⟨s(w, u), G.mem_edgeSet.mpr hadj⟩ : G.edgeSet) ∈ (dfsRun G bit t).queryLog :=
  (dfsInv_run G bit t).cut_queried w hw u hu hadj

/-- **Property (P2)**: at every step `t`, there are no open edges in
`G.bondOpenGraph (dfsTapeEquiv G tape)` between `processed` and `unvisited`. -/
theorem dfsRun_not_adj_processed_unvisited {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (tape : Fin (Fintype.card G.edgeSet) → Bool) (t : ℕ) {w u : Fin n}
    (hw : w ∈ (dfsRun G (extendTape tape) t).processed)
    (hu : u ∈ (dfsRun G (extendTape tape) t).unvisited) :
    ¬ (G.bondOpenGraph (dfsTapeEquiv G tape)).Adj w u := by
  rw [SimpleGraph.bondOpenGraph_adj]
  rintro ⟨hadj, hopen⟩
  have hinv := dfsInv_run G (extendTape tape) t
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem (hinv.cut_queried w hw u hu hadj)
  have hbit : extendTape tape i = true := by
    rw [← dfsTapeEquiv_apply_queryLog G tape t hi, hget]; exact hopen
  exact hinv.pos_disj_unv i hi hbit w u hu (congrArg Subtype.val hget)

/-- **Property (P2) (edge-count bound)**: at every step `t`, the number of host-graph edges
between `processed` and `unvisited` is at most the number of queries performed so far. -/
theorem dfsRun_edgeCountBetween_processed_unvisited_le_queryLog {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (bit : ℕ → Bool) (t : ℕ) :
    G.edgeCountBetween (dfsRun G bit t).processed (dfsRun G bit t).unvisited ≤
      (dfsRun G bit t).queryLog.length := by
  have hinv := dfsInv_run G bit t
  set st := dfsRun G bit t
  rw [edgeCountBetween_eq_card_interedges, ← List.toFinset_card_of_nodup hinv.log_nodup]
  refine (Finset.card_le_card_of_injOn (fun p : Fin n × Fin n ↦ s(p.1, p.2))
    (t := st.queryLog.toFinset.image Subtype.val) ?_ ?_).trans Finset.card_image_le
  · intro ⟨w, u⟩ hp
    simp only [Finset.mem_coe, SimpleGraph.mem_interedges_iff] at hp
    simp only [Finset.mem_coe, Finset.mem_image, List.mem_toFinset]
    exact ⟨⟨s(w, u), G.mem_edgeSet.mpr hp.2.2⟩, hinv.cut_queried w hp.1 u hp.2.1 hp.2.2, rfl⟩
  · intro ⟨w₁, u₁⟩ h₁ ⟨w₂, u₂⟩ h₂ hEq
    simp only [Finset.mem_coe, SimpleGraph.mem_interedges_iff] at h₁ h₂
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (Finset.disjoint_left.mp hinv.disj_proc_unv h₁.1 h₂.2.1).elim

end PropertiesP1P2

end Papers.arxiv_2407_11495
