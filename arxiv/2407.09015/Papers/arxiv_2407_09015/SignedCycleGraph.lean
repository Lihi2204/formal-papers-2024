module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van-Giang Trinh, Belaid Benhamou, "Static
   Analysis of Logic Programs via Boolean Networks", arXiv:2407.09015,
   https://arxiv.org/abs/2407.09015. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09015.SignedDigraph
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card

/-!
# Cycle Signed Directed Graphs

This module provides structural characterizations of finite signed directed graphs that form a
single directed cycle (`SignedDigraph.IsCycleGraph`, `IsPosCycleGraph`, `IsNegCycleGraph`),
establishing an explicit cycle enumeration `Fin (k + 1) ≃ V` and sign invariance across all
simple cycles.

## Main results

* `Papers.arxiv_2407_09015.SignedDigraph.IsCycleGraph.exists_cycle_equiv`:
  canonical bijection `Fin (k + 1) ≃ V` for a finite cycle graph.
* `Papers.arxiv_2407_09015.SignedDigraph.IsPosCycleGraph.not_hasNegCycle`,
  `IsNegCycleGraph.not_hasPosCycle`, `IsCycleGraph.not_posHasCycle_of_hasNegArc`.
-/

public section

namespace Papers.arxiv_2407_09015

namespace SignedDigraph

variable {V : Type*}

/-- Shift an index in `Fin (k + 1)` forward by `m` modulo `k + 1`. -/
private def cycAdd {k : ℕ} (i : Fin (k + 1)) (m : ℕ) : Fin (k + 1) :=
  ⟨(i.1 + m) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩

private theorem cycAdd_zero {k : ℕ} (i : Fin (k + 1)) : cycAdd i 0 = i := by
  ext; simp [cycAdd, Nat.mod_eq_of_lt i.2]

private theorem cycAdd_add {k : ℕ} (i : Fin (k + 1)) (m n : ℕ) :
    cycAdd (cycAdd i m) n = cycAdd i (m + n) := by
  ext; dsimp [cycAdd]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private theorem cycAdd_self {k : ℕ} (i : Fin (k + 1)) : cycAdd i (k + 1) = i := by
  ext; simp [cycAdd, Nat.mod_eq_of_lt i.2]

private theorem cycAdd_inj {k : ℕ} (m : ℕ) :
    Function.Injective (fun i : Fin (k + 1) ↦ cycAdd i m) := by
  intro a b hab
  have h1 : cycAdd (cycAdd a m) ((k + 1) - m % (k + 1)) =
      cycAdd (cycAdd b m) ((k + 1) - m % (k + 1)) := congrArg (fun x ↦ cycAdd x _) hab
  rw [cycAdd_add, cycAdd_add] at h1
  have hdiv : m / (k + 1) * (k + 1) + m % (k + 1) = m := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod m (k + 1)
  have hmod : m % (k + 1) < k + 1 := Nat.mod_lt m (by omega)
  have hcancel : ∀ x : Fin (k + 1), cycAdd x (m + (k + 1 - m % (k + 1))) = x := by
    intro x
    ext; dsimp [cycAdd]
    have hEq : x.1 + (m + (k + 1 - m % (k + 1))) = x.1 + (m / (k + 1) + 1) * (k + 1) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.2]
  rw [hcancel, hcancel] at h1
  exact h1

private theorem count_ofFn_eq_card {n : ℕ} {α : Type*} [DecidableEq α] (f : Fin n → α) (a : α) :
    (List.ofFn f).count a = (Finset.univ.filter (fun i : Fin n ↦ f i = a)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, ih]
    have hcard := Fin.sum_univ_succ (fun i : Fin (n + 1) ↦ if f i = a then 1 else 0)
    simp only [Finset.sum_boole, Nat.cast_id] at hcard
    by_cases h0 : f 0 = a <;> simp [h0] at hcard ⊢ <;> omega

private theorem foldr_mul_cycAdd {k : ℕ} (f : Fin (k + 1) → Sign) (shift : ℕ) :
    (List.ofFn (fun i : Fin (k + 1) ↦ f (cycAdd i shift))).foldr Sign.mul .pos =
      (List.ofFn f).foldr Sign.mul .pos := by
  suffices h : Even ((List.ofFn (fun i : Fin (k + 1) ↦ f (cycAdd i shift))).count .neg) ↔
      Even ((List.ofFn f).count .neg) by
    cases h1 : (List.ofFn (fun i : Fin (k + 1) ↦ f (cycAdd i shift))).foldr Sign.mul .pos <;>
    cases h2 : (List.ofFn f).foldr Sign.mul .pos
    · rfl
    · exact absurd ((Sign.foldr_mul_eq_pos_iff _).mpr (h.mp ((Sign.foldr_mul_eq_pos_iff _).mp h1)))
        (by rw [h2]; decide)
    · exact absurd ((Sign.foldr_mul_eq_pos_iff _).mpr (h.mpr ((Sign.foldr_mul_eq_pos_iff _).mp h2)))
        (by rw [h1]; decide)
    · rfl
  rw [count_ofFn_eq_card, count_ofFn_eq_card]
  have hbij : (Finset.univ.filter (fun i : Fin (k + 1) ↦ f (cycAdd i shift) = .neg)).card =
      (Finset.univ.filter (fun i : Fin (k + 1) ↦ f i = .neg)).card := by
    refine Finset.card_bij (fun i _ ↦ cycAdd i shift) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro a _ b _ hab
      exact cycAdd_inj shift hab
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      let i := cycAdd j (k + 1 - shift % (k + 1))
      have hi_eq : cycAdd i shift = j := by
        dsimp only [i]
        rw [cycAdd_add]
        ext; dsimp [cycAdd]
        have hdiv : shift / (k + 1) * (k + 1) + shift % (k + 1) = shift := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod shift (k + 1)
        have hmod : shift % (k + 1) < k + 1 := Nat.mod_lt shift (by omega)
        have hEq : j.1 + (k + 1 - shift % (k + 1) + shift) =
            j.1 + (shift / (k + 1) + 1) * (k + 1) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
      exact ⟨i, by simp [hi_eq, hj], hi_eq⟩
  rw [hbij]

/-- A cycle graph has no parallel arcs of opposite signs. -/
theorem IsCycleGraph.isSignDefinite {G : SignedDigraph V} (hcyc : G.IsCycleGraph) :
    G.IsSignDefinite := by
  rw [isSignDefinite_iff]
  intro u v ⟨hp, hn⟩
  obtain ⟨_, _, hdeg⟩ := isCycleGraph_iff.mp hcyc
  obtain ⟨p, _, huniq⟩ := hdeg v
  have h1 : (u, Sign.pos) = p := huniq (u, .pos) hp
  have h2 : (u, Sign.neg) = p := huniq (u, .neg) hn
  cases h1.trans h2.symm

/-- On a finite vertex set, a cycle graph `G` is isomorphic to a single directed cycle on
`Fin (k + 1)` with unique signs `signAt`, and every simple cycle of `G` visits all vertices and
has the same total sign. -/
theorem IsCycleGraph.exists_cycle_equiv [Finite V] {G : SignedDigraph V} (hcyc : G.IsCycleGraph) :
    ∃ (k : ℕ) (seq : Fin (k + 1) ≃ V) (signAt : Fin (k + 1) → Sign),
      (∀ (u v : V) (s : Sign),
        G.Adj u v s ↔
          ∃ i : Fin (k + 1), u = seq i ∧
            v = seq ⟨(i.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ ∧
            s = signAt ⟨(i.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩) ∧
      (∀ (u : V) (w : G.SignedWalk u u), w.IsSimpleCycle →
        w.sign = (List.ofFn signAt).foldr Sign.mul .pos ∧
        (∀ v : V, v ∈ w.support)) := by
  classical
  obtain ⟨hneV, hsc, hdeg⟩ := isCycleGraph_iff.mp hcyc
  have _ : Nonempty V := hneV
  let pred : V → V := fun v ↦ (Classical.choose (hdeg v)).1
  let signOf : V → Sign := fun v ↦ (Classical.choose (hdeg v)).2
  have hpred_adj : ∀ v, G.Adj (pred v) v (signOf v) := fun v ↦
    (Classical.choose_spec (hdeg v)).1
  have hpred_uniq : ∀ {u v : V} {s : Sign}, G.Adj u v s → u = pred v ∧ s = signOf v := by
    intro u v s huv
    have hEq := (Classical.choose_spec (hdeg v)).2 (u, s) huv
    exact ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
  obtain ⟨_, _, _, k, seqFun, hseq_inj, hseq_step, _, _⟩ :=
    G.exists_simpleCycle_of_pred pred signOf hpred_adj
  have hseq_surj : Function.Surjective seqFun := by
    have hclosed : ∀ u v s, v ∈ Set.range seqFun → G.Adj u v s → u ∈ Set.range seqFun := by
      intro u v s ⟨j, hj⟩ huv
      have hu : u = pred v := (hpred_uniq huv).1
      rw [← hj] at hu
      let i := cycAdd j k
      have hni : cycAdd i 1 = j := by
        dsimp only [i]; rw [cycAdd_add]; exact cycAdd_self j
      refine ⟨i, ?_⟩
      rw [hu, ← hni]
      exact (hseq_step i).symm
    intro z
    obtain ⟨p⟩ := isStronglyConnected_iff.mp hsc z (seqFun ⟨0, Nat.succ_pos k⟩)
    have hmem : ∀ {a b : V} (q : G.SignedWalk a b),
        b ∈ Set.range seqFun → a ∈ Set.range seqFun := by
      intro a b q
      induction q with
      | nil => exact id
      | cons h _ ih => exact fun hb ↦ hclosed _ _ _ (ih hb) h
    exact hmem p ⟨⟨0, Nat.succ_pos k⟩, rfl⟩
  let seq : Fin (k + 1) ≃ V := Equiv.ofBijective seqFun ⟨hseq_inj, hseq_surj⟩
  let signAt : Fin (k + 1) → Sign := fun i ↦ signOf (seq i)
  have hadj_iff : ∀ u v s, G.Adj u v s ↔
      ∃ i : Fin (k + 1), u = seq i ∧ v = seq (cycAdd i 1) ∧ s = signAt (cycAdd i 1) := by
    intro u v s
    constructor
    · intro huv
      obtain ⟨rfl, rfl⟩ := hpred_uniq huv
      let j := seq.symm v
      let i := cycAdd j k
      have hni : cycAdd i 1 = j := by
        dsimp only [i]; rw [cycAdd_add]; exact cycAdd_self j
      refine ⟨i, ?_, ?_, ?_⟩
      · have hv : v = seq (cycAdd i 1) := by rw [hni]; exact (seq.apply_symm_apply v).symm
        rw [hv]; exact hseq_step i
      · rw [hni]; exact (seq.apply_symm_apply v).symm
      · rw [hni]; dsimp [signAt]; rw [seq.apply_symm_apply]
    · rintro ⟨i, rfl, rfl, rfl⟩
      change G.Adj (seqFun i) (seqFun (cycAdd i 1)) (signOf (seqFun (cycAdd i 1)))
      rw [← hseq_step i]; exact hpred_adj _
  refine ⟨k, seq, signAt, hadj_iff, ?_⟩
  have walk_desc : ∀ {u v : V} (p : G.SignedWalk u v),
      seq.symm v = cycAdd (seq.symm u) p.length ∧
      p.sign = (List.ofFn (fun t : Fin p.length ↦
        signAt (cycAdd (seq.symm u) (t.1 + 1)))).foldr Sign.mul .pos ∧
      p.support.tail = List.ofFn (fun t : Fin p.length ↦
        seq (cycAdd (seq.symm u) (t.1 + 1))) := by
    intro u v p
    induction p with
    | @nil a => exact ⟨(cycAdd_zero _).symm, by simp, by simp⟩
    | @cons a b c s h q ih =>
      obtain ⟨i, ha, hb, hs⟩ := (hadj_iff a b s).mp h
      have hia : seq.symm a = i := by rw [ha, seq.symm_apply_apply]
      have hib : seq.symm b = cycAdd i 1 := by rw [hb, seq.symm_apply_apply]
      obtain ⟨hvend, hqsign, hqtail⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · rw [hvend, hib, hia, cycAdd_add]; congr 1; simp; omega
      · change s.mul q.sign =
          (List.ofFn (fun t : Fin (q.length + 1) ↦ signAt (cycAdd (seq.symm a) (t.1 + 1)))).foldr
            Sign.mul .pos
        rw [hs, hqsign, List.ofFn_succ, List.foldr_cons]
        have hstep1 : cycAdd (seq.symm a) ((0 : Fin (q.length + 1)).1 + 1) = cycAdd i 1 := by
          rw [hia]; rfl
        rw [hstep1]
        congr 1; congr 1; congr 1; funext t
        rw [hib, hia, cycAdd_add]; congr 2; simp; omega
      · change q.support =
          List.ofFn (fun t : Fin (q.length + 1) ↦ seq (cycAdd (seq.symm a) (t.1 + 1)))
        rw [q.support_eq_cons_tail, hqtail, List.ofFn_succ]
        have hstep1 : seq (cycAdd (seq.symm a) ((0 : Fin (q.length + 1)).1 + 1)) = b := by
          simpa [hia] using hb.symm
        rw [hstep1]
        congr 1; congr 1; funext t
        rw [hib, hia, cycAdd_add]; congr 2; simp; omega
  intro u w hw
  obtain ⟨hw_pos, hw_nodup⟩ := SignedWalk.isSimpleCycle_iff.mp hw
  obtain ⟨hend, hsign, htail⟩ := walk_desc w
  have hlen_le : w.length ≤ k + 1 := by
    have hcard : (w.support.tail.map seq.symm).length ≤ Fintype.card (Fin (k + 1)) :=
      (hw_nodup.map seq.symm.injective).length_le_card
    rw [List.length_map, w.length_support_tail, Fintype.card_fin] at hcard
    exact hcard
  have hmod_eq : ((seq.symm u).1 + w.length) % (k + 1) = (seq.symm u).1 :=
    (congrArg Fin.val hend).symm
  have hlen_eq : w.length = k + 1 := by
    have hu_lt := (seq.symm u).2
    by_contra hne
    have hlt : w.length < k + 1 := lt_of_le_of_ne hlen_le hne
    by_cases hsum : (seq.symm u).1 + w.length < k + 1
    · rw [Nat.mod_eq_of_lt hsum] at hmod_eq; omega
    · have hge : k + 1 ≤ (seq.symm u).1 + w.length := Nat.le_of_not_lt hsum
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
  refine ⟨?_, ?_⟩
  · rw [hsign]
    have hfn : (List.ofFn (fun t : Fin w.length ↦ signAt (cycAdd (seq.symm u) (t.1 + 1)))) =
        List.ofFn (fun t : Fin (k + 1) ↦ signAt (cycAdd t ((seq.symm u).1 + 1))) := by
      refine List.ext_getElem (by simp [hlen_eq]) ?_
      intro n hn1 hn2
      simp only [List.getElem_ofFn]
      congr 1; ext; dsimp [cycAdd]; congr 1; omega
    rw [hfn]
    exact foldr_mul_cycAdd signAt ((seq.symm u).1 + 1)
  · intro v
    rw [w.support_eq_cons_tail]
    apply List.mem_cons_of_mem
    rw [htail, List.mem_ofFn]
    let j := seq.symm v
    let s0 := cycAdd (seq.symm u) 1
    let t_val := (j.1 + (k + 1) - s0.1) % (k + 1)
    have ht_lt : t_val < w.length := by rw [hlen_eq]; exact Nat.mod_lt _ (Nat.succ_pos k)
    refine ⟨⟨t_val, ht_lt⟩, ?_⟩
    have hv_eq : seq j = v := seq.apply_symm_apply v
    rw [← hv_eq]
    congr 1
    have hstep : cycAdd (seq.symm u) (t_val + 1) = cycAdd s0 t_val := by
      dsimp only [s0]; rw [cycAdd_add]; congr 1; omega
    rw [hstep]
    ext; dsimp [cycAdd, t_val]
    have hs0 := s0.2
    have hj := j.2
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hEq : s0.1 + (j.1 + (k + 1) - s0.1) = j.1 + 1 * (k + 1) := by omega
    rw [hEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-- In a finite positive cycle graph, there is no negative cycle. -/
theorem IsPosCycleGraph.not_hasNegCycle [Finite V] {G : SignedDigraph V} (h : G.IsPosCycleGraph) :
    ¬G.HasNegCycle := by
  obtain ⟨hcyc, hpos⟩ := isPosCycleGraph_iff.mp h
  obtain ⟨_, _, signAt, _, hcycle⟩ := hcyc.exists_cycle_equiv
  obtain ⟨u, w, hw, hwpos⟩ := hasPosCycle_iff.mp hpos
  have hfold : (List.ofFn signAt).foldr Sign.mul .pos = .pos := (hcycle u w hw).1.symm.trans hwpos
  intro hneg
  obtain ⟨u', w', hw', hw'neg⟩ := hasNegCycle_iff.mp hneg
  have := (hcycle u' w' hw').1.trans hfold
  rw [hw'neg] at this
  cases this

/-- In a finite negative cycle graph, there is no positive cycle. -/
theorem IsNegCycleGraph.not_hasPosCycle [Finite V] {G : SignedDigraph V} (h : G.IsNegCycleGraph) :
    ¬G.HasPosCycle := by
  obtain ⟨hcyc, hneg⟩ := isNegCycleGraph_iff.mp h
  obtain ⟨_, _, signAt, _, hcycle⟩ := hcyc.exists_cycle_equiv
  obtain ⟨u, w, hw, hwneg⟩ := hasNegCycle_iff.mp hneg
  have hfold : (List.ofFn signAt).foldr Sign.mul .pos = .neg := (hcycle u w hw).1.symm.trans hwneg
  intro hpos
  obtain ⟨u', w', hw', hw'pos⟩ := hasPosCycle_iff.mp hpos
  have := (hcycle u' w' hw').1.trans hfold
  rw [hw'pos] at this
  cases this

/-- If a finite cycle graph has at least one negative arc, its positive subgraph is acyclic. -/
theorem IsCycleGraph.not_posHasCycle_of_hasNegArc [Finite V] {G : SignedDigraph V}
    (hcyc : G.IsCycleGraph) (hneg : G.HasNegArc) : ¬G.PosHasCycle := by
  obtain ⟨_, _, _, _, hcycle⟩ := hcyc.exists_cycle_equiv
  obtain ⟨a, b, hab⟩ := hasNegArc_iff.mp hneg
  intro hpos
  obtain ⟨u, w, hw⟩ := hasCycle_iff.mp (posHasCycle_iff.mp hpos)
  let wG := w.mapLe G.onlyPos_le
  have hb_mem : b ∈ wG.support := (hcycle u wG (hw.mapLe G.onlyPos_le)).2 b
  have hpos_in : ∀ {a0 : V} (w0 : G.onlyPos.SignedWalk a0 a0),
      0 < w0.length → ∀ x ∈ w0.support, ∃ y, G.pos.Adj y x := by
    intro a0 w0 hlen
    match w0 with
    | .nil => simp at hlen
    | .cons (u := a0) (s := s) hstep q =>
      have hs : s = .pos := by cases s with | pos => rfl | neg => exact (hstep : False).elim
      subst hs
      have hq : ∀ {c d : V} (p : G.onlyPos.SignedWalk c d),
          (∃ y, G.pos.Adj y c) → ∀ x ∈ p.support, ∃ y, G.pos.Adj y x := by
        intro c d p
        induction p with
        | nil =>
          intro hc x hx
          simp only [SignedWalk.support_nil, List.mem_singleton] at hx
          subst hx; exact hc
        | @cons a1 a2 a3 s1 h1 p1 ih =>
          intro hc x hx
          cases s1 with
          | neg => exact (h1 : False).elim
          | pos =>
            simp only [SignedWalk.support_cons, List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact hc
            · exact ih ⟨a1, h1⟩ x hx
      intro x hx
      simp only [SignedWalk.support_cons, List.mem_cons] at hx
      rcases hx with hx0 | hx
      · rw [hx0]; exact hq q ⟨a0, hstep⟩ a0 q.end_mem_support
      · exact hq q ⟨a0, hstep⟩ x hx
  have hb_w : b ∈ w.support := by simpa [wG] using hb_mem
  obtain ⟨y, hy⟩ := hpos_in w (SignedWalk.isSimpleCycle_iff.mp hw).1 b hb_w
  obtain ⟨_, _, hdeg⟩ := isCycleGraph_iff.mp hcyc
  obtain ⟨p, _, huniq⟩ := hdeg b
  cases (huniq (y, .pos) hy).trans (huniq (a, .neg) hab).symm

/-- Every cycle graph has at least one arc. -/
theorem IsCycleGraph.hasArc {G : SignedDigraph V} (hcyc : G.IsCycleGraph) :
    G.HasArc := by
  obtain ⟨⟨v⟩, _, hdeg⟩ := isCycleGraph_iff.mp hcyc
  obtain ⟨⟨u, s⟩, h, _⟩ := hdeg v
  exact hasArc_iff.mpr ⟨u, v, s, h⟩

end SignedDigraph

end Papers.arxiv_2407_09015
