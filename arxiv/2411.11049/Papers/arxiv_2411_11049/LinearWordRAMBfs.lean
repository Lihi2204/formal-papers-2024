module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Petruschka, "Fault-Equivalent Lowest
   Common Ancestors", arXiv:2411.11049, https://arxiv.org/abs/2411.11049. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11049.LinearWordRAMProg
import Mathlib.Tactic.Linarith

/-!
# BFS and Marking Phase Correctness for the `O(n)` Word-RAM FLCA Program

Proofs of memory safety, linear cost, and exact postconditions for Phase 1 (BFS topological order
and parent pointers) and Phase 2 (marking `inM`) of the linear-time Word-RAM FLCA algorithm.
-/

namespace Papers.arxiv_2411_11049.LinearRAMInternal

open SimpleGraph
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

private lemma ite_pos' {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : P) :
    (if P then a else b) = a := by
  simp only [h, ↓reduceIte]

private lemma ite_neg' {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  simp only [h, ↓reduceIte]

private lemma clientState_iterate_succ {δ σ : Type} (body : δ × σ → Memory.Prog σ)
    (d : δ) (n : ℕ) (a : σ) (s : Memory.State) :
    (Memory.spec 0).clientState s (iterate body d (n + 1) a) =
      (Memory.spec 0).clientState ((Memory.spec 0).clientState s (body (d, a)))
        (iterate body d n ((Memory.spec 0).clientResult s (body (d, a)))) :=
  clientState_bind (D := Memory.spec 0) (body (d, a)) (iterate body d n) s

private lemma clientResult_iterate_succ {δ σ : Type} (body : δ × σ → Memory.Prog σ)
    (d : δ) (n : ℕ) (a : σ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (iterate body d (n + 1) a) =
      (Memory.spec 0).clientResult ((Memory.spec 0).clientState s (body (d, a)))
        (iterate body d n ((Memory.spec 0).clientResult s (body (d, a)))) :=
  clientResult_bind (D := Memory.spec 0) (body (d, a)) (iterate body d n) s

private lemma memoryCost_iterate_zero {δ σ : Type} (body : δ × σ → Memory.Prog σ)
    (d : δ) (a : σ) (s : Memory.State) :
    memoryCost (iterate body d 0 a) s = 0 :=
  memoryCost_pure a s

private lemma memoryCost_iterate_succ {δ σ : Type} (body : δ × σ → Memory.Prog σ)
    (d : δ) (n : ℕ) (a : σ) (s : Memory.State) :
    memoryCost (iterate body d (n + 1) a) s =
      memoryCost (body (d, a)) s +
        memoryCost (iterate body d n ((Memory.spec 0).clientResult s (body (d, a))))
          ((Memory.spec 0).clientState s (body (d, a))) :=
  memoryCost_bind (body (d, a)) (iterate body d n) s

private lemma memoryCost_bind_eq {α β : Type} (p : Memory.Prog α) (f : α → Memory.Prog β)
    (s : Memory.State) :
    memoryCost (p >>= f) s =
      memoryCost p s +
        memoryCost (f ((Memory.spec 0).clientResult s p)) ((Memory.spec 0).clientState s p) :=
  memoryCost_bind p f s

public section

private lemma bfs_connected_step (inst : FLCAInstance) (S : Finset (Fin inst.n))
    (hs : inst.s ∈ S) (hlt : S.card < inst.n) :
    ∃ u ∈ S, ∃ v ∉ S, inst.T.Adj u v := by
  have hne : ∃ w : Fin inst.n, w ∉ S := by
    by_contra hall
    push Not at hall
    have hEq : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [hEq, Finset.card_univ, Fintype.card_fin] at hlt
    omega
  obtain ⟨w, hw⟩ := hne
  let p := inst.hT.uniquePath inst.s w
  suffices ∀ {a b : Fin inst.n} (q : inst.T.Walk a b), a ∈ S → b ∉ S →
      ∃ u ∈ S, ∃ v ∉ S, inst.T.Adj u v from this p hs hw
  intro a b q
  induction q with
  | nil => intro ha hna; exact (hna ha).elim
  | @cons a b c hadj rest ih =>
    intro ha hc
    by_cases hb : b ∈ S
    · exact ih hb hc
    · exact ⟨a, ha, b, hb, hadj⟩

/-- Phase 1 invariant parameterized explicitly by the partial discovery sequence `q : ℕ → Fin n`. -/
private structure BfsInv (inst : FLCAInstance) (base : ℕ) (s_init : Memory.State)
    (head tail : ℕ) (q : ℕ → Fin inst.n) (s : Memory.State) : Prop where
  tail_pos : 1 ≤ tail
  head_le_tail : head ≤ tail
  tail_le_n : tail ≤ inst.n
  frontier_eq : s.frontier = base + (8 * inst.n + 1)
  frame : ∀ x, x < base ∨ base + 3 * inst.n ≤ x → s.mem x = s_init.mem x
  q_zero : q 0 = inst.s
  q_mem : ∀ j < tail, s.mem (base + j) = (q j).val
  q_inj : ∀ j₁ < tail, ∀ j₂ < tail, q j₁ = q j₂ → j₁ = j₂
  vis_mem : ∀ v : Fin inst.n, s.mem (base + 2 * inst.n + v.val) =
    if ∃ j < tail, q j = v then 1 else 0
  parent_mem : ∀ j < tail, s.mem (base + inst.n + (q j).val) =
    (inst.hT.treeParent inst.s (q j)).val
  parent_before : ∀ j, 0 < j → j < tail → ∃ i < j, q i = inst.hT.treeParent inst.s (q j)
  closed : ∀ i < head, ∀ v : Fin inst.n, inst.T.Adj (q i) v → ∃ j < tail, q j = v

private lemma bfs_edge_loop_spec (inst : FLCAInstance) {w base : ℕ}
    (s_init : Memory.State)
    (hbase_ge : inst.encode.length + 1 ≤ base)
    (hfit_fr : Fits w (base + (8 * inst.n + 1)))
    (hfit1 : Fits w 1)
    (hedge : ∀ (u : Fin inst.n) (j : ℕ) (hj : j < (inst.adj u).length),
      s_init.mem (inst.n + 6 + (FLCAInstance.csrOffset inst.adj u.val + j)) =
        ((inst.adj u)[j]'hj).val)
    {head tail₀ : ℕ} {q₀ : ℕ → Fin inst.n} {s : Memory.State}
    (hinv : BfsInv inst base s_init head tail₀ q₀ s)
    (hhead_lt : head < tail₀) :
    let u := q₀ head
    let lo := FLCAInstance.csrOffset inst.adj u.val
    let ea : BfsEdgeArgs := ⟨u.val, inst.n + 6, base, base + inst.n, base + 2 * inst.n⟩
    let prog := iterate bfsEdgeStep ea (inst.adj u).length (lo, tail₀)
    let s' := (Memory.spec 0).clientState s prog
    let res := (Memory.spec 0).clientResult s prog
    iterationSafe bfsEdgeStep BfsEdgeStepSafe w ea (inst.adj u).length (lo, tail₀) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 5 * (inst.adj u).length ∧
    ∃ q' : ℕ → Fin inst.n,
      (∀ t < tail₀, q' t = q₀ t) ∧
      tail₀ ≤ res.2 ∧
      BfsInv inst base s_init (head + 1) res.2 q' s' := by
  let u := q₀ head
  let lo := FLCAInstance.csrOffset inst.adj u.val
  let ea : BfsEdgeArgs := ⟨u.val, inst.n + 6, base, base + inst.n, base + 2 * inst.n⟩
  have hlen_enc := inst.encode_length
  have htot := inst.csrOffset_total
  have hm_le := inst.markedList_length_le
  have hinner : ∀ (rem j tail : ℕ) (q : ℕ → Fin inst.n) (t : Memory.State)
      (hjrem : j + rem = (inst.adj u).length),
      tail₀ ≤ tail →
      (∀ r < tail₀, q r = q₀ r) →
      BfsInv inst base s_init head tail q t →
      (∀ r (hr : r < j), ∃ idx < tail, q idx = (inst.adj u)[r]'(by omega)) →
      let prog := iterate bfsEdgeStep ea rem (lo + j, tail)
      let t' := (Memory.spec 0).clientState t prog
      let res := (Memory.spec 0).clientResult t prog
      iterationSafe bfsEdgeStep BfsEdgeStepSafe w ea rem (lo + j, tail) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 5 * rem ∧
      ∃ q' : ℕ → Fin inst.n,
        (∀ r < tail, q' r = q r) ∧
        tail ≤ res.2 ∧
        BfsInv inst base s_init head res.2 q' t' ∧
        (∀ r (hr : r < (inst.adj u).length), ∃ idx < res.2, q' idx = (inst.adj u)[r]'hr) := by
    intro rem
    induction rem with
    | zero =>
      intro j tail q t hjrem _ _ hinv_t hdone
      have hj : j = (inst.adj u).length := by omega
      subst hj
      exact ⟨trivial, validHistory_pure w t _, by simp [memoryCost_iterate_zero],
        q, fun _ _ ↦ rfl, le_rfl, hinv_t, hdone⟩
    | succ rem' ih =>
      intro j tail q t hjrem htail_ge hqpref hinv_t hdone
      have hj_lt : j < (inst.adj u).length := by omega
      let v : Fin inst.n := (inst.adj u)[j]'hj_lt
      have hadj_uv : inst.T.Adj u v := (inst.mem_adj_iff u v).mp (List.getElem_mem hj_lt)
      have hlo_j_lt : lo + j < 2 * (inst.n - 1) := by
        have h1 := FLCAInstance.csrOffset_mono inst.adj u.isLt
        rw [FLCAInstance.csrOffset_succ inst.adj u.isLt] at h1
        simp only [Fin.eta] at h1
        rw [← htot]
        exact lt_of_lt_of_le (by omega) h1
      have hread_v : t.mem (inst.n + 6 + (lo + j)) = v.val := by
        rw [hinv_t.frame _ (Or.inl (by omega))]
        exact hedge u j hj_lt
      have hread_vis : t.mem (base + 2 * inst.n + v.val) =
          if ∃ idx < tail, q idx = v then 1 else 0 := hinv_t.vis_mem v
      have hstep_safe : BfsEdgeStepSafe w (ea, (lo + j, tail)) t := by
        refine bfsEdgeStepSafe_mk hfit1 (hfit_fr.of_le (by dsimp only [ea]; omega)) ?_ ?_
          (hfit_fr.of_le (by dsimp only [ea]; have := hinv_t.tail_le_n; omega))
          (hfit_fr.of_le (by omega)) (hfit_fr.of_le (by have := hinv_t.tail_le_n; omega))
        · dsimp only [ea]; rw [hread_v]; exact hfit_fr.of_le (by have := v.isLt; omega)
        · dsimp only [ea]; rw [hread_v]; exact hfit_fr.of_le (by have := v.isLt; omega)
      by_cases hdisc : ∃ idx < tail, q idx = v
      · have hvis1 : t.mem (base + 2 * inst.n + v.val) = 1 := by rw [hread_vis, ite_pos' hdisc]
        obtain ⟨hstep_vh, hstep_st, hstep_res', hstep_mc⟩ :=
          bfsEdgeStep_visited_spec (w := w) (a := ea) (idx := lo + j) (tail := tail) (v := v.val)
            hread_v (by dsimp only [ea]; rw [hvis1]; exact Nat.one_ne_zero)
            (by dsimp only [ea]; rw [hinv_t.frontier_eq]; omega)
            (by dsimp only [ea]; rw [hinv_t.frontier_eq]; have := v.isLt; omega)
        have hstep_res : (Memory.spec 0).clientResult t (bfsEdgeStep (ea, (lo + j, tail))) =
            (lo + (j + 1), tail) := by rw [hstep_res', Nat.add_assoc]
        have hdone' : ∀ r (hr : r < j + 1), ∃ idx < tail, q idx = (inst.adj u)[r]'(by omega) := by
          intro r hr
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | rfl
          · exact hdone r hlt
          · exact hdisc
        obtain ⟨hsafe_rest, hvh_rest, hmc_rest, q', hq'pref, htail_le', hinv_end, hdone_end⟩ :=
          ih (j + 1) tail q t (by omega) htail_ge hqpref hinv_t hdone'
        refine ⟨⟨hstep_safe, by rw [hstep_st, hstep_res]; exact hsafe_rest⟩,
          validHistory_bind_step hstep_vh (by rw [hstep_st, hstep_res]; exact hvh_rest), ?_,
          q', hq'pref, by rw [clientResult_iterate_succ, hstep_st, hstep_res]; exact htail_le',
          by rw [clientState_iterate_succ, clientResult_iterate_succ, hstep_st, hstep_res]
             exact hinv_end,
          by rw [clientResult_iterate_succ, hstep_st, hstep_res]; exact hdone_end⟩
        rw [memoryCost_iterate_succ, hstep_st, hstep_res]
        omega
      · have hvis0 : t.mem (base + 2 * inst.n + v.val) = 0 := by rw [hread_vis, ite_neg' hdisc]
        -- Since `v` is undiscovered, `tail < n`, `v ≠ s`, and `u = treeParent s v`.
        have htail_lt : tail < inst.n := by
          let S : Finset (Fin inst.n) := (Finset.range tail).image q
          have hScard : S.card = tail := by
            rw [Finset.card_image_of_injOn]
            · simp
            · intro a₁ ha₁ a₂ ha₂ hEq
              exact hinv_t.q_inj a₁ (Finset.mem_range.mp ha₁) a₂ (Finset.mem_range.mp ha₂) hEq
          have hv_not : v ∉ S := by
            intro hvS
            obtain ⟨idx, hidx, hqv⟩ := Finset.mem_image.mp hvS
            exact hdisc ⟨idx, Finset.mem_range.mp hidx, hqv⟩
          have hlt : S.card < (Finset.univ : Finset (Fin inst.n)).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.subset_univ S, fun h ↦ hv_not (h ▸ Finset.mem_univ v)⟩)
          simpa [hScard] using hlt
        have hv_ne_s : v ≠ inst.s := by
          intro h
          rw [h] at hdisc
          exact hdisc ⟨0, hinv_t.tail_pos, hinv_t.q_zero⟩
        have hu_eq_q : q head = u := hqpref head hhead_lt
        have hpar_v : inst.hT.treeParent inst.s v = u := by
          rcases (inst.hT.adj_iff_isChild_or_isChild (o := inst.s)).mp hadj_uv with hchild | hchild
          · exact inst.hT.isAncestor_treeParent_of_isChild hchild
          · exfalso
            have hu_ne_s : u ≠ inst.s := hchild.ne_root
            have hhead_pos : 0 < head := by
              by_contra h0
              have h0' : head = 0 := by omega
              rw [h0', hinv_t.q_zero] at hu_eq_q
              exact hu_ne_s hu_eq_q.symm
            obtain ⟨i, hi, hqi⟩ := hinv_t.parent_before head hhead_pos (by omega)
            rw [hu_eq_q, inst.hT.isAncestor_treeParent_of_isChild hchild] at hqi
            exact hdisc ⟨i, by omega, hqi⟩
        let t1 : Memory.State :=
          ⟨Function.update (Function.update (Function.update t.mem (base + 2 * inst.n + v.val) 1)
            (base + inst.n + v.val) u.val) (base + tail) v.val, t.frontier⟩
        let q1 : ℕ → Fin inst.n := Function.update q tail v
        obtain ⟨hstep_vh, hstep_st, hstep_res', hstep_mc⟩ :=
          bfsEdgeStep_unvisited_spec (w := w) (a := ea) (idx := lo + j) (tail := tail) (v := v.val)
            hread_v hvis0
            (by dsimp only [ea]; rw [hinv_t.frontier_eq]; omega)
            (by dsimp only [ea]; rw [hinv_t.frontier_eq]; have := v.isLt; omega)
            (by dsimp only [ea]; rw [hinv_t.frontier_eq]; have := v.isLt; omega)
            (by dsimp only [ea]; rw [hinv_t.frontier_eq]; omega)
            hfit1 (hfit_fr.of_le (by dsimp only [ea]; have := u.isLt; omega))
            (hfit_fr.of_le (by have := v.isLt; omega))
        have hstep_res : (Memory.spec 0).clientResult t (bfsEdgeStep (ea, (lo + j, tail))) =
            (lo + (j + 1), tail + 1) := by rw [hstep_res', Nat.add_assoc]
        have hinv_t1 : BfsInv inst base s_init head (tail + 1) q1 t1 := by
          refine ⟨by omega, by omega, by omega, hinv_t.frontier_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            dsimp only [t1]
            rw [Function.update_of_ne (by omega),
              Function.update_of_ne (by have := v.isLt; omega),
              Function.update_of_ne (by have := v.isLt; omega)]
            exact hinv_t.frame x hx
          · dsimp only [q1]
            rw [Function.update_of_ne (by have := hinv_t.tail_pos; omega)]
            exact hinv_t.q_zero
          · intro r hr
            dsimp only [t1, q1]
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | rfl
            · rw [Function.update_of_ne (by omega),
                Function.update_of_ne (by have := v.isLt; omega),
                Function.update_of_ne (by have := v.isLt; omega),
                Function.update_of_ne (by omega)]
              exact hinv_t.q_mem r hlt
            · rw [Function.update_self, Function.update_self]
          · intro j₁ hj₁ j₂ hj₂ hEq
            dsimp only [q1] at hEq
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj₁) with h1 | rfl <;>
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj₂) with h2 | rfl
            · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)] at hEq
              exact hinv_t.q_inj j₁ h1 j₂ h2 hEq
            · rw [Function.update_of_ne (by omega), Function.update_self] at hEq
              exact (hdisc ⟨j₁, h1, hEq⟩).elim
            · rw [Function.update_self, Function.update_of_ne (by omega)] at hEq
              exact (hdisc ⟨j₂, h2, hEq.symm⟩).elim
            · rfl
          · intro x
            dsimp only [t1, q1]
            rw [Function.update_of_ne (by have := x.isLt; omega),
              Function.update_of_ne (by have := x.isLt; have := v.isLt; omega)]
            by_cases hxv : x = v
            · subst hxv
              rw [Function.update_self, ite_pos' ⟨tail, by omega, Function.update_self _ _ _⟩]
            · rw [Function.update_of_ne (by intro h; exact hxv (Fin.ext (by omega))),
                hinv_t.vis_mem x]
              have hiff : (∃ r < tail, q r = x) ↔
                  (∃ r < tail + 1, Function.update q tail v r = x) := by
                constructor
                · rintro ⟨r, hr, rfl⟩
                  exact ⟨r, by omega, by rw [Function.update_of_ne (by omega)]⟩
                · rintro ⟨r, hr, hrq⟩
                  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | rfl
                  · rw [Function.update_of_ne (by omega)] at hrq
                    exact ⟨r, hlt, hrq⟩
                  · rw [Function.update_self] at hrq
                    exact (hxv hrq.symm).elim
              by_cases h : ∃ r < tail, q r = x
              · rw [ite_pos' h, ite_pos' (hiff.mp h)]
              · rw [ite_neg' h, ite_neg' (fun h' ↦ h (hiff.mpr h'))]
          · intro r hr
            dsimp only [t1]
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | rfl
            · have hq1r : q1 r = q r := by
                dsimp only [q1]
                exact Function.update_of_ne (by omega) _ _
              rw [hq1r]
              have hne_v : q r ≠ v := fun h ↦ hdisc ⟨r, hlt, h⟩
              rw [Function.update_of_ne (by have := (q r).isLt; omega),
                Function.update_of_ne (by intro h; exact hne_v (Fin.ext (by omega))),
                Function.update_of_ne (by have := (q r).isLt; omega)]
              exact hinv_t.parent_mem r hlt
            · have hq1t : q1 r = v := by dsimp only [q1]; exact Function.update_self _ _ _
              rw [hq1t, Function.update_of_ne (by have := v.isLt; omega),
                Function.update_self, hpar_v]
          · intro r hr0 hr
            dsimp only [q1]
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | rfl
            · rw [Function.update_of_ne (by omega)]
              obtain ⟨i, hi, hqi⟩ := hinv_t.parent_before r hr0 hlt
              exact ⟨i, hi, by rw [Function.update_of_ne (by omega)]; exact hqi⟩
            · rw [Function.update_self, hpar_v]
              exact ⟨head, by omega, by rw [Function.update_of_ne (by omega)]; exact hu_eq_q⟩
          · intro i hi x hadj
            dsimp only [q1] at hadj ⊢
            rw [Function.update_of_ne (by omega)] at hadj
            obtain ⟨r, hr, hqr⟩ := hinv_t.closed i hi x hadj
            exact ⟨r, by omega, by rw [Function.update_of_ne (by omega)]; exact hqr⟩
        have hdone' : ∀ r (hr : r < j + 1), ∃ idx < tail + 1,
            q1 idx = (inst.adj u)[r]'(by omega) := by
          intro r hr
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | rfl
          · obtain ⟨idx, hidx, hqidx⟩ := hdone r hlt
            exact ⟨idx, by omega,
              by dsimp only [q1]; rw [Function.update_of_ne (by omega)]; exact hqidx⟩
          · exact ⟨tail, by omega, by dsimp only [q1]; exact Function.update_self _ _ _⟩
        have hq1_pref : ∀ r < tail₀, q1 r = q₀ r := by
          intro r hr
          dsimp only [q1]
          rw [Function.update_of_ne (by omega)]
          exact hqpref r hr
        obtain ⟨hsafe_rest, hvh_rest, hmc_rest, q', hq'pref, htail_le', hinv_end, hdone_end⟩ :=
          ih (j + 1) (tail + 1) q1 t1 (by omega) (by omega) hq1_pref hinv_t1 hdone'
        refine ⟨⟨hstep_safe, by rw [hstep_st, hstep_res]; exact hsafe_rest⟩,
          validHistory_bind_step hstep_vh (by rw [hstep_st, hstep_res]; exact hvh_rest), ?_,
          q',
          fun r hr ↦ (hq'pref r (by omega)).trans
            (by dsimp only [q1]; rw [Function.update_of_ne (by omega)]),
          by rw [clientResult_iterate_succ, hstep_st, hstep_res]
             dsimp only [t1, ea] at htail_le' ⊢; omega,
          by rw [clientState_iterate_succ, clientResult_iterate_succ, hstep_st, hstep_res]
             exact hinv_end,
          by rw [clientResult_iterate_succ, hstep_st, hstep_res]; exact hdone_end⟩
        rw [memoryCost_iterate_succ, hstep_st, hstep_res]
        dsimp only [t1, ea] at hstep_mc hmc_rest ⊢
        omega
  obtain ⟨hsafe, hvh, hmc, q', hq'pref, htail_le', hinv_end, hdone_end⟩ :=
    hinner (inst.adj u).length 0 tail₀ q₀ s (by omega) le_rfl (fun _ _ ↦ rfl) hinv
      (fun _ h ↦ absurd h (Nat.not_lt_zero _))
  have htail_le'' : tail₀ ≤ ((Memory.spec 0).clientResult s
      (iterate bfsEdgeStep ea (inst.adj u).length (lo, tail₀))).2 := by
    simpa [lo] using htail_le'
  refine ⟨by simpa [lo] using hsafe, by simpa [lo] using hvh, by simpa [lo] using hmc,
    q', hq'pref, htail_le'', ?_⟩
  have hinv_end' : BfsInv inst base s_init head
      ((Memory.spec 0).clientResult s
        (iterate bfsEdgeStep ea (inst.adj u).length (lo, tail₀))).2 q'
      ((Memory.spec 0).clientState s
        (iterate bfsEdgeStep ea (inst.adj u).length (lo, tail₀))) := by
    simpa [lo] using hinv_end
  have hdone_end' : ∀ r (hr : r < (inst.adj u).length),
      ∃ idx < ((Memory.spec 0).clientResult s
        (iterate bfsEdgeStep ea (inst.adj u).length (lo, tail₀))).2,
        q' idx = (inst.adj u)[r]'hr := by
    simpa [lo] using hdone_end
  refine ⟨hinv_end'.tail_pos, by dsimp only [ea, lo, u] at htail_le''; omega,
    hinv_end'.tail_le_n, hinv_end'.frontier_eq,
    hinv_end'.frame, hinv_end'.q_zero, hinv_end'.q_mem, hinv_end'.q_inj, hinv_end'.vis_mem,
    hinv_end'.parent_mem, hinv_end'.parent_before, fun i hi v hadj ↦ ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | hEq
  · exact hinv_end'.closed i hlt v hadj
  · rw [hEq, hq'pref head hhead_lt] at hadj
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp ((inst.mem_adj_iff u v).mpr hadj)
    exact hdone_end' r hr

theorem bfs_spec (inst : FLCAInstance) {w base : ℕ}
    (s_init : Memory.State)
    (hfr : s_init.frontier = base + (8 * inst.n + 1))
    (hbase_ge : inst.encode.length + 1 ≤ base)
    (hfit_fr : Fits w (base + (8 * inst.n + 1)))
    (hfit1 : Fits w 1)
    (hoff : ∀ i ≤ inst.n, s_init.mem (5 + i) = FLCAInstance.csrOffset inst.adj i)
    (hedge : ∀ (u : Fin inst.n) (j : ℕ) (hj : j < (inst.adj u).length),
      s_init.mem (inst.n + 6 + (FLCAInstance.csrOffset inst.adj u.val + j)) =
        ((inst.adj u)[j]'hj).val)
    (hq0 : s_init.mem base = inst.s.val)
    (hpar_s : s_init.mem (base + inst.n + inst.s.val) = inst.s.val)
    (hvis : ∀ v : Fin inst.n,
      s_init.mem (base + 2 * inst.n + v.val) = if v = inst.s then 1 else 0) :
    let a : BfsArgs := ⟨inst.n, 5, inst.n + 6, base, base + inst.n, base + 2 * inst.n⟩
    let prog := iterate bfsNodeStep a inst.n (0, 1)
    let s_bfs := (Memory.spec 0).clientState s_init prog
    iterationSafe bfsNodeStep BfsNodeStepSafe w a inst.n (0, 1) s_init ∧
    (Memory.spec w).ValidHistory s_init ((Memory.spec w).clientHistory s_init prog) ∧
    memoryCost prog s_init ≤ 3 * inst.n + 5 * (2 * (inst.n - 1)) ∧
    iterationWork bfsNodeStep BfsNodeStepWork a inst.n (0, 1) s_init ≤
      inst.n + 2 * (inst.n - 1) ∧
    s_bfs.frontier = base + (8 * inst.n + 1) ∧
    (∀ x, x < base ∨ base + 3 * inst.n ≤ x → s_bfs.mem x = s_init.mem x) ∧
    (∃ q : Fin inst.n → Fin inst.n,
      IsTreeTopOrder inst q ∧
      (∀ i : Fin inst.n, s_bfs.mem (base + i.val) = (q i).val) ∧
      (∀ v : Fin inst.n,
        s_bfs.mem (base + inst.n + v.val) = (inst.hT.treeParent inst.s v).val)) := by
  let a : BfsArgs := ⟨inst.n, 5, inst.n + 6, base, base + inst.n, base + 2 * inst.n⟩
  have hlen_enc := inst.encode_length
  have htot := inst.csrOffset_total
  have hm_le := inst.markedList_length_le
  have houter : ∀ (rem head tail : ℕ) (q : ℕ → Fin inst.n) (s : Memory.State),
      head + rem = inst.n → BfsInv inst base s_init head tail q s →
      let prog := iterate bfsNodeStep a rem (head, tail)
      let s' := (Memory.spec 0).clientState s prog
      iterationSafe bfsNodeStep BfsNodeStepSafe w a rem (head, tail) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
      ∃ q' : ℕ → Fin inst.n,
        (∀ r < tail, q' r = q r) ∧
        BfsInv inst base s_init inst.n inst.n q' s' ∧
        memoryCost prog s ≤ 3 * rem + 5 * (∑ i ∈ Finset.Ico head inst.n, (inst.adj (q' i)).length) ∧
        iterationWork bfsNodeStep BfsNodeStepWork a rem (head, tail) s ≤
          rem + ∑ i ∈ Finset.Ico head inst.n, (inst.adj (q' i)).length := by
    intro rem
    induction rem with
    | zero =>
      intro head tail q s hsum hinv
      have hhn : head = inst.n := by omega
      subst hhn
      have htn : tail = inst.n := by have := hinv.head_le_tail; have := hinv.tail_le_n; omega
      subst htn
      refine ⟨trivial, validHistory_pure w s _, q, fun _ _ ↦ rfl, hinv,
        by simp [memoryCost_iterate_zero], by simp [iterationWork]⟩
    | succ rem' ih =>
      intro head tail q s hsum hinv
      have hhead_lt_tail : head < tail := by
        by_contra hge
        have heq : head = tail := by have := hinv.head_le_tail; omega
        let S : Finset (Fin inst.n) := (Finset.range tail).image q
        have hScard : S.card = tail := by
          rw [Finset.card_image_of_injOn]
          · simp
          · intro j₁ hj₁ j₂ hj₂ hEq'
            exact hinv.q_inj j₁ (Finset.mem_range.mp hj₁) j₂ (Finset.mem_range.mp hj₂) hEq'
        have hsS : inst.s ∈ S :=
          Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hinv.tail_pos, hinv.q_zero⟩
        obtain ⟨u, huS, v, hvS, hadj⟩ := bfs_connected_step inst S hsS (by omega)
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp huS
        obtain ⟨j, hj, hqv⟩ := hinv.closed i (by rw [heq]; exact Finset.mem_range.mp hi) v hadj
        exact hvS (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, hqv⟩)
      let u := q head
      let lo := FLCAInstance.csrOffset inst.adj u.val
      let hi := FLCAInstance.csrOffset inst.adj (u.val + 1)
      have hq_head : s.mem (base + head) = u.val := hinv.q_mem head hhead_lt_tail
      have hlo_read : s.mem (5 + u.val) = lo := by
        rw [hinv.frame _ (Or.inl (by have := u.isLt; omega))]
        exact hoff u.val u.isLt.le
      have hhi_read : s.mem (5 + u.val + 1) = hi := by
        rw [hinv.frame _ (Or.inl (by have := u.isLt; omega)),
          show 5 + u.val + 1 = 5 + (u.val + 1) by omega]
        exact hoff (u.val + 1) u.isLt
      have hhi_eq : hi = lo + (inst.adj u).length := by
        simpa only [Fin.eta] using FLCAInstance.csrOffset_succ inst.adj u.isLt
      obtain ⟨hedge_safe, hedge_vh, hedge_mc, q1, hq1_pref, htail1_ge, hinv1⟩ :=
        bfs_edge_loop_spec inst s_init hbase_ge hfit_fr hfit1 hedge hinv hhead_lt_tail
      let innerProg := iterate bfsEdgeStep
        ⟨u.val, inst.n + 6, base, base + inst.n, base + 2 * inst.n⟩
        (inst.adj u).length (lo, tail)
      let s1 := (Memory.spec 0).clientState s innerProg
      let tail1 := ((Memory.spec 0).clientResult s innerProg).2
      have htail1_ge' : tail ≤ tail1 := htail1_ge
      have hdeg_eq : hi - lo = (inst.adj u).length := by omega
      have hnode_safe : BfsNodeStepSafe w (a, (head, tail)) s :=
        bfsNodeStepSafe_mk (a := a) (head := head) (tail := tail) hq_head hlo_read hhi_read
          (by omega) hfit1 (hfit_fr.of_le (by dsimp only [a]; omega))
          (hfit_fr.of_le (by dsimp only [a]; have := u.isLt; omega))
          (hfit_fr.of_le (by dsimp only [a]; have := u.isLt; omega))
          (hfit_fr.of_le (by omega)) (by rw [hdeg_eq]; exact hedge_safe)
      obtain ⟨hnode_vh, hnode_st, hnode_res, hnode_mc_eq⟩ :=
        bfsNodeStep_exec (w := w) (a := a) (head := head) (tail := tail) hq_head hlo_read hhi_read
          (by dsimp only [a]; rw [hinv.frontier_eq]; omega)
          (by dsimp only [a]; rw [hinv.frontier_eq]; have := u.isLt; omega)
          (by dsimp only [a]; rw [hinv.frontier_eq]; have := u.isLt; omega)
          (by rw [hdeg_eq]; exact hedge_vh)
      rw [hdeg_eq] at hnode_st hnode_res hnode_mc_eq
      have hnode_mc : memoryCost (bfsNodeStep (a, (head, tail))) s ≤
          3 + 5 * (inst.adj u).length := by
        dsimp only [a, u, lo] at hnode_mc_eq ⊢; rw [hnode_mc_eq]; omega
      have hnode_work : BfsNodeStepWork (a, (head, tail)) s = (inst.adj u).length := by
        rw [bfsNodeStepWork_eq]; dsimp only [a]; rw [hq_head, hlo_read, hhi_read]; omega
      obtain ⟨hrest_safe, hrest_vh, q', hq'_pref, hinv_end, hrest_mc, hrest_wk⟩ :=
        ih (head + 1) tail1 q1 s1 (by omega) hinv1
      have hq'_head : q' head = u :=
        (hq'_pref head (by omega)).trans (hq1_pref head hhead_lt_tail)
      have hIco : ∑ i ∈ Finset.Ico head inst.n, (inst.adj (q' i)).length =
          (inst.adj u).length + ∑ i ∈ Finset.Ico (head + 1) inst.n, (inst.adj (q' i)).length := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : head < inst.n), hq'_head]
      refine ⟨⟨hnode_safe, by rw [hnode_st, hnode_res]; exact hrest_safe⟩,
        validHistory_bind_step hnode_vh (by rw [hnode_st, hnode_res]; exact hrest_vh),
        q', fun r hr ↦ (hq'_pref r (by omega)).trans (hq1_pref r hr),
        by rw [clientState_iterate_succ, hnode_st, hnode_res]; exact hinv_end, ?_, ?_⟩
      · rw [memoryCost_iterate_succ, hnode_st, hnode_res, hIco]
        dsimp only [s1, tail1, innerProg, a, u, lo] at hrest_mc hnode_mc ⊢
        omega
      · simp only [iterationWork, hnode_st, hnode_res, hnode_work, hIco]
        dsimp only [s1, tail1, innerProg, a, u, lo] at hrest_wk ⊢
        omega
  have hinv0 : BfsInv inst base s_init 0 1 (fun _ ↦ inst.s) s_init := by
    refine ⟨le_rfl, Nat.zero_le 1, inst.hn, hfr, fun _ _ ↦ rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0; simpa using hq0
    · intro j₁ hj₁ j₂ hj₂ _; omega
    · intro v
      rw [hvis v]
      have hiff : v = inst.s ↔ ∃ j < 1, inst.s = v := by
        constructor
        · rintro rfl; exact ⟨0, by omega, rfl⟩
        · rintro ⟨_, _, rfl⟩; rfl
      by_cases h : v = inst.s
      · rw [ite_pos' h, ite_pos' (hiff.mp h)]
      · rw [ite_neg' h, ite_neg' (fun h' ↦ h (hiff.mpr h'))]
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [inst.hT.treeParent_root]
      exact hpar_s
    · intro j hj0 hj1; omega
    · intro i hi; omega
  obtain ⟨hsafe, hvh, q', -, hinv_end, hmc, hwk⟩ := houter inst.n 0 1 (fun _ ↦ inst.s) s_init
    (Nat.zero_add _) hinv0
  let qFin : Fin inst.n → Fin inst.n := fun i ↦ q' i.val
  have hqFin_inj : Function.Injective qFin := fun i₁ i₂ h ↦
    Fin.ext (hinv_end.q_inj i₁.val i₁.isLt i₂.val i₂.isLt h)
  have hqFin_bij : Function.Bijective qFin := Finite.injective_iff_bijective.mp hqFin_inj
  have hsum_deg : ∑ i ∈ Finset.Ico 0 inst.n, (inst.adj (q' i)).length = 2 * (inst.n - 1) := by
    rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range (fun i ↦ (inst.adj (q' i)).length)]
    change ∑ i : Fin inst.n, (inst.adj ((Equiv.ofBijective qFin hqFin_bij) i)).length =
      2 * (inst.n - 1)
    rw [Equiv.sum_comp (Equiv.ofBijective qFin hqFin_bij) (fun u ↦ (inst.adj u).length)]
    rw [FLCAInstance.sum_adj_length_eq_csrOffset, htot]
  rw [hsum_deg] at hmc hwk
  refine ⟨hsafe, hvh, by omega, by omega, hinv_end.frontier_eq, hinv_end.frame, qFin, ?_, ?_, ?_⟩
  · refine ⟨hqFin_bij, hinv_end.q_zero, fun i j hj_ne hpar ↦ ?_⟩
    have hj_pos : 0 < j.val := by
      by_contra h0
      have hj0 : j = ⟨0, inst.hn⟩ := Fin.ext (by dsimp only; omega)
      rw [hj0] at hj_ne
      exact hj_ne hinv_end.q_zero
    obtain ⟨k, hk, hqk⟩ := hinv_end.parent_before j.val hj_pos j.isLt
    have hki : i.val = k := hinv_end.q_inj i.val i.isLt k (by omega) (hpar.trans hqk.symm)
    omega
  · intro i; exact hinv_end.q_mem i.val i.isLt
  · intro v
    obtain ⟨i, hi⟩ := hqFin_bij.2 v
    simpa [qFin, hi] using hinv_end.parent_mem i.val i.isLt

theorem mark_spec (inst : FLCAInstance) {w base : ℕ}
    (s_bfs : Memory.State)
    (hfr : s_bfs.frontier = base + (8 * inst.n + 1))
    (hbase_ge : inst.encode.length + 1 ≤ base)
    (hfit_fr : Fits w (base + (8 * inst.n + 1)))
    (hfit1 : Fits w 1)
    (hmarked : ∀ (j : ℕ) (hj : j < inst.markedList.length),
      s_bfs.mem (inst.n + 6 + FLCAInstance.csrOffset inst.adj inst.n + j) =
        (inst.markedList[j]'hj).val)
    (hinM0 : ∀ v : Fin inst.n, s_bfs.mem (base + 3 * inst.n + v.val) = 0) :
    let markedBase := inst.n + 6 + FLCAInstance.csrOffset inst.adj inst.n
    let a : MarkArgs := ⟨markedBase, base + 3 * inst.n⟩
    let prog := iterate markStep a inst.markedList.length 0
    let s_mark := (Memory.spec 0).clientState s_bfs prog
    iterationSafe markStep MarkStepSafe w a inst.markedList.length 0 s_bfs ∧
    (Memory.spec w).ValidHistory s_bfs ((Memory.spec w).clientHistory s_bfs prog) ∧
    memoryCost prog s_bfs ≤ 2 * inst.markedList.length ∧
    s_mark.frontier = base + (8 * inst.n + 1) ∧
    (∀ x, x < base + 3 * inst.n ∨ base + 4 * inst.n ≤ x → s_mark.mem x = s_bfs.mem x) ∧
    (∀ v : Fin inst.n, s_mark.mem (base + 3 * inst.n + v.val) =
      if v ∈ inst.markedSet then 1 else 0) := by
  let markedBase := inst.n + 6 + FLCAInstance.csrOffset inst.adj inst.n
  let a : MarkArgs := ⟨markedBase, base + 3 * inst.n⟩
  have hlen_enc := inst.encode_length
  have htot := inst.csrOffset_total
  have hm_le := inst.markedList_length_le
  have hloop : ∀ (rem j : ℕ) (t : Memory.State)
      (hjrem : j + rem = inst.markedList.length),
      t.frontier = base + (8 * inst.n + 1) →
      (∀ x, x < base + 3 * inst.n ∨ base + 4 * inst.n ≤ x → t.mem x = s_bfs.mem x) →
      (∀ v : Fin inst.n, t.mem (base + 3 * inst.n + v.val) =
        if ∃ r, ∃ hr : r < j, inst.markedList[r]'(by omega) = v then 1 else 0) →
      let prog := iterate markStep a rem j
      let t' := (Memory.spec 0).clientState t prog
      iterationSafe markStep MarkStepSafe w a rem j t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 2 * rem ∧
      t'.frontier = base + (8 * inst.n + 1) ∧
      (∀ x, x < base + 3 * inst.n ∨ base + 4 * inst.n ≤ x → t'.mem x = s_bfs.mem x) ∧
      (∀ v : Fin inst.n, t'.mem (base + 3 * inst.n + v.val) =
        if v ∈ inst.markedSet then 1 else 0) := by
    intro rem
    induction rem with
    | zero =>
      intro j t hjrem htfr hframe hinm
      have hj : j = inst.markedList.length := by omega
      subst hj
      refine ⟨trivial, validHistory_pure w t _, by simp [memoryCost_iterate_zero],
        htfr, hframe, fun v ↦ ?_⟩
      change t.mem (base + 3 * inst.n + v.val) = _
      rw [hinm v]
      have hiff : (∃ r, ∃ hr : r < inst.markedList.length, inst.markedList[r]'hr = v) ↔
          v ∈ inst.markedSet := by
        rw [inst.mem_markedSet_iff, List.mem_iff_getElem]
      by_cases h : v ∈ inst.markedSet
      · rw [ite_pos' (hiff.mpr h), ite_pos' h]
      · rw [ite_neg' (fun h' ↦ h (hiff.mp h')), ite_neg' h]
    | succ rem' ih =>
      intro j t hjrem htfr hframe hinm
      have hj_lt : j < inst.markedList.length := by omega
      let v : Fin inst.n := inst.markedList[j]'hj_lt
      have hread_v : t.mem (markedBase + j) = v.val := by
        rw [hframe _ (Or.inl (by omega))]
        exact hmarked j hj_lt
      have hsafe : MarkStepSafe w (a, j) t :=
        markStepSafe_mk (a := a) (j := j) hread_v hfit1 (hfit_fr.of_le (by dsimp only [a]; omega))
          (hfit_fr.of_le (by dsimp only [a]; have := v.isLt; omega)) (hfit_fr.of_le (by omega))
      let t1 : Memory.State := ⟨Function.update t.mem (base + 3 * inst.n + v.val) 1, t.frontier⟩
      obtain ⟨hvh, hst, hres, hmc⟩ :=
        markStep_exec (w := w) (a := a) (j := j) hread_v
          (by dsimp only [a]; rw [htfr]; omega)
          (by dsimp only [a]; rw [htfr]; have := v.isLt; omega) hfit1
      have hframe1 : ∀ x, x < base + 3 * inst.n ∨ base + 4 * inst.n ≤ x →
          t1.mem x = s_bfs.mem x := fun x hx ↦ by
        dsimp only [t1]
        rw [Function.update_of_ne (by have := v.isLt; omega)]
        exact hframe x hx
      have hinm1 : ∀ x : Fin inst.n, t1.mem (base + 3 * inst.n + x.val) =
          if ∃ r, ∃ hr : r < j + 1, inst.markedList[r]'(by omega) = x then 1 else 0 := by
        intro x
        dsimp only [t1]
        by_cases hxv : x = v
        · subst hxv
          rw [Function.update_self, ite_pos' ⟨j, by omega, rfl⟩]
        · rw [Function.update_of_ne (by intro h; exact hxv (Fin.ext (by omega))), hinm x]
          have hiff : (∃ r, ∃ hr : r < j, inst.markedList[r]'(by omega) = x) ↔
              (∃ r, ∃ hr : r < j + 1, inst.markedList[r]'(by omega) = x) := by
            constructor
            · rintro ⟨r, hr, hrx⟩; exact ⟨r, by omega, hrx⟩
            · rintro ⟨r, hr, hrx⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | rfl
              · exact ⟨r, hlt, hrx⟩
              · exact (hxv hrx.symm).elim
          by_cases h : ∃ r, ∃ hr : r < j, inst.markedList[r]'(by omega) = x
          · rw [ite_pos' h, ite_pos' (hiff.mp h)]
          · rw [ite_neg' h, ite_neg' (fun h' ↦ h (hiff.mpr h'))]
      obtain ⟨hsafe_rest, hvh_rest, hmc_rest, hfr_end, hframe_end, hinm_end⟩ :=
        ih (j + 1) t1 (by omega) htfr hframe1 hinm1
      refine ⟨⟨hsafe, by rw [hst, hres]; exact hsafe_rest⟩,
        validHistory_bind_step hvh (by rw [hst, hres]; exact hvh_rest), ?_,
        by rw [clientState_iterate_succ, hst, hres]; exact hfr_end,
        by rw [clientState_iterate_succ, hst, hres]; exact hframe_end,
        by rw [clientState_iterate_succ, hst, hres]; exact hinm_end⟩
      rw [memoryCost_iterate_succ, hst, hres]
      dsimp only [t1, a] at hmc hmc_rest ⊢
      omega
  exact hloop inst.markedList.length 0 s_bfs (Nat.zero_add _) hfr (fun _ _ ↦ rfl) fun v ↦ by
    rw [hinM0 v]; simp

end

end Papers.arxiv_2411_11049.LinearRAMInternal
