module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Michalis
   Xefteris, "Improved FPT Approximation for Non-metric TSP", arXiv:2407.08392,
   https://arxiv.org/abs/2407.08392. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08392.BlossomDualGrow
public import Papers.arxiv_2407_08392.BlossomExpand
public import Papers.arxiv_2407_08392.BlossomShrink
public import Papers.arxiv_2407_08392.BlossomAugment
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edmonds' `O(N⁴)` Minimum-Weight Perfect Matching Algorithm (`arXiv:2407.08392`)

Assembles the full primal-dual Edmonds blossom algorithm (`edmondsMinWeightPerfectMatching`) from
`dualUpdateOp`, `growOp`, `expandOp`, `shrinkOp`, and `augmentOp`, proving:

* **Correctness**: for any symmetric nonnegative weight matrix `c : Fin n → Fin n → ℝ` and any
  duplicate-free even-length vertex subset `O : List (Fin n)`, the returned edge list is a
  minimum-weight perfect matching on `O`.
* **Complexity**: runs in `≤ 65 * (O.length ^ 4 + 1)` ticks in `TimeM ℕ`.

## Main definitions

* `Papers.arxiv_2407_08392.initState`: initial primal-dual state (`y = 0`, singleton leaves,
  all `Outer`, empty matching).
* `Papers.arxiv_2407_08392.edmondsMinWeightPerfectMatching`: full `O(|O|⁴)` minimum-weight
  perfect matching algorithm on a vertex list `O : List (Fin n)` in `TimeM ℕ`.

## Main results

* `edmondsMinWeightPerfectMatching_perm`: endpoints of the output matching form a permutation of
  `O`.
* `edmondsMinWeightPerfectMatching_le`: the output matching achieves minimum `edgeListCost c`
  among all perfect matchings on `O`.
* `edmondsMinWeightPerfectMatching_time_le`: runs in `≤ 65 * (O.length ^ 4 + 1)` ticks.
-/

public section

namespace Papers.arxiv_2407_08392

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.VertexCover

/-! ### Initial primal-dual state -/

/-- Initial state on `Fin N`: zero duals, all vertices as singleton `Outer` leaf blossoms, empty
matching. -/
@[expose] def initState (N : ℕ) : BlossomState N where
  y := fun _ => 0
  tops := (List.finRange N).map Blossom.leaf
  topMatches := []
  label := fun _ => .outer
  parent := fun _ => none
  depth := fun _ => 0

theorem initState_unmatchedCount (N : ℕ) : (initState N).unmatchedCount = N := by
  rw [BlossomState.unmatchedCount_eq_of_topMatches_nil rfl]
  simp [initState]

theorem initState_inv {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ}
    (hnonneg : ∀ u v, 0 ≤ w u v) : BlossomInv w (initState N) := by
  have hallOdd : (initState N).allOddSets = [] :=
    BlossomState.allOddSets_eq_nil_of_tops_map_leaf rfl
  have hverts : ((initState N).tops.flatMap Blossom.verts) = List.finRange N := by
    simp only [initState]
    have hgen : ∀ L : List (Fin N), ((L.map Blossom.leaf).flatMap Blossom.verts) = L := by
      intro L; induction L with
      | nil => rfl
      | cons _ r ih => simp [Blossom.verts_leaf, ih]
    exact hgen (List.finRange N)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B hB
    simp only [initState, List.mem_map] at hB
    obtain ⟨v, _, rfl⟩ := hB
    exact Blossom.IsValid.leaf v
  · rw [hverts]
  · intro u v _
    rw [hallOdd, dualLHS_nil]
    simpa [initState] using hnonneg u v
  · intro B hB e he
    simp only [initState, List.mem_map] at hB
    obtain ⟨v, _, rfl⟩ := hB
    simp [Blossom.cycleEdgesAll_leaf] at he
  · simp [initState, endpoints]
  · intro e he; simp [initState] at he
  · intro e he; simp [initState] at he
  · intro _ _ _ _; rfl
  · intro _ _ hfr; simp [initState] at hfr
  · intro B _ _; left; simp [initState, endpoints]
  · intro _ _ hin; simp [initState] at hin
  · intro e he; simp [initState] at he

/-! ### Action scanner (`findAction`) and single phase step (`phaseStep`) -/

/-- Next primal action selected during a phase of Edmonds' algorithm. -/
private inductive BlossomAction (N : ℕ) where
  | expand (b : Fin N)
  | grow (u v : Fin N)
  | shrink (u v : Fin N)
  | augment (u v : Fin N)

private noncomputable def scanExpandAction {N : ℕ} [NeZero N] (lbl : Fin N → Label) :
    List (Blossom N) → TimeM ℕ (Option (BlossomAction N))
  | [] => pure none
  | B :: rest => do
      let _ ← TimeM.tick 1
      match B with
      | Blossom.node z subs links =>
          let b := (Blossom.node z subs links).base
          if lbl b = .inner ∧ z = 0 then pure (some (.expand b))
          else scanExpandAction lbl rest
      | Blossom.leaf _ => scanExpandAction lbl rest

private noncomputable def scanPairAction {N : ℕ} [NeZero N] (w : Fin N → Fin N → ℝ)
    (st : BlossomState N) (owner : Fin N → Fin N) (eff : Fin N → ℝ) :
    List (Fin N × Fin N) → TimeM ℕ (Option (BlossomAction N))
  | [] => pure none
  | (u, v) :: rest => do
      let _ ← TimeM.tick 1
      if st.label u = .outer ∧ st.label v = .free ∧ eff u + eff v = w u v then
        pure (some (.grow u v))
      else if st.label u = .outer ∧ st.label v = .outer ∧ owner u ≠ owner v ∧
          eff u + eff v = w u v then
        let chu ← traceChain st owner (owner u)
        let chv ← traceChain st owner (owner v)
        if chu.headD 0 = chv.headD 0 then pure (some (.shrink u v))
        else pure (some (.augment u v))
      else scanPairAction w st owner eff rest

/-- Find an actionable primal step (Expand, Grow, Shrink, or Augment) in `O(N²)` ticks. -/
private noncomputable def findAction {N : ℕ} [NeZero N] (w : Fin N → Fin N → ℝ)
    (st : BlossomState N) : TimeM ℕ (Option (BlossomAction N)) := do
  let oExp ← scanExpandAction st.label st.tops
  match oExp with
  | some act => pure (some act)
  | none =>
      let owner ← computeOwner st.tops
      let eff ← computeEffY st.y st.tops
      let pairs := (List.finRange N).flatMap fun u => (List.finRange N).map fun v => (u, v)
      scanPairAction w st owner eff pairs

private theorem scanExpandAction_time_le {N : ℕ} [NeZero N] (lbl : Fin N → Label)
    (L : List (Blossom N)) : (scanExpandAction lbl L).time ≤ L.length := by
  induction L with
  | nil => simp [scanExpandAction]
  | cons B rest ih =>
    cases B with
    | leaf _ =>
      simp only [scanExpandAction, TimeM.time_bind, TimeM.time_tick, List.length_cons]
      omega
    | node z subs links =>
      simp only [scanExpandAction, TimeM.time_bind, TimeM.time_tick, List.length_cons]
      split_ifs <;> (try simp only [TimeM.time_pure]) <;> omega

private theorem scanPairAction_time_le {N : ℕ} [NeZero N] (w : Fin N → Fin N → ℝ)
    (st : BlossomState N) (owner : Fin N → Fin N) (eff : Fin N → ℝ)
    (L : List (Fin N × Fin N)) :
    (scanPairAction w st owner eff L).time ≤ L.length + 2 * N := by
  induction L with
  | nil => simp [scanPairAction]
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    simp only [scanPairAction, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs with h1 h2
    · simp only [TimeM.time_pure]; omega
    · simp only [TimeM.time_bind]
      have ht1 := traceChain_time_le st owner (owner u)
      have ht2 := traceChain_time_le st owner (owner v)
      split_ifs <;> simp only [TimeM.time_pure] <;> omega
    · omega

private theorem findAction_time_le {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ}
    {st : BlossomState N} (h : BlossomInv w st) :
    (findAction w st).time ≤ N * N + 8 * N := by
  simp only [findAction, TimeM.time_bind]
  have ht1 := scanExpandAction_time_le st.label st.tops
  have htops := h.tops_length_le
  cases (scanExpandAction st.label st.tops).ret with
  | some act => simp only [TimeM.time_pure]; omega
  | none =>
    simp only [TimeM.time_bind]
    have ht2 := computeOwner_time_le st.tops
    have htops_v : (st.tops.flatMap Blossom.verts).length = N := by
      rw [h.tops_partition.length_eq, List.length_finRange]
    have ht3 := (computeEffY_spec_and_time h).2
    have hplen : ((List.finRange N).flatMap fun u =>
        (List.finRange N).map fun v => (u, v)).length = N * N := by
      rw [List.length_flatMap]
      have hmap : ((List.finRange N).map fun u =>
          ((List.finRange N).map fun v => (u, v)).length) = List.replicate N N := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        simp
      rw [hmap, List.sum_replicate, smul_eq_mul]
    have ht4 := scanPairAction_time_le w st (computeOwner st.tops).ret
      (computeEffY st.y st.tops).ret
      ((List.finRange N).flatMap fun u => (List.finRange N).map fun v => (u, v))
    rw [hplen] at ht4
    omega

/-- Valid precondition certificate carried by any action returned by `findAction`. -/
private def ActionValid {N : ℕ} [NeZero N] (w : Fin N → Fin N → ℝ) (st : BlossomState N) :
    BlossomAction N → Prop
  | .expand b =>
      ∃ subs links, Blossom.node 0 subs links ∈ st.tops ∧
        (Blossom.node 0 subs links).base = b ∧ st.label b = .inner
  | .grow u v =>
      st.label u = .outer ∧ st.label v = .free ∧ dualLHS st.y st.allOddSets u v = w u v
  | .shrink u v =>
      ∃ Bu ∈ st.tops, ∃ Bv ∈ st.tops, Bu ≠ Bv ∧ u ∈ Bu.verts ∧ v ∈ Bv.verts ∧
        st.label Bu.base = .outer ∧ st.label Bv.base = .outer ∧
        dualLHS st.y st.allOddSets u v = w u v ∧
        let own := (computeOwner st.tops).ret
        let chu := (traceChain st own Bu.base).ret
        let chv := (traceChain st own Bv.base).ret
        ∀ (h1 : 0 < chu.length) (h2 : 0 < chv.length), chu[0]'h1 = chv[0]'h2
  | .augment u v =>
      ∃ Bu ∈ st.tops, ∃ Bv ∈ st.tops, Bu ≠ Bv ∧ u ∈ Bu.verts ∧ v ∈ Bv.verts ∧
        st.label Bu.base = .outer ∧ st.label Bv.base = .outer ∧
        dualLHS st.y st.allOddSets u v = w u v ∧
        let own := (computeOwner st.tops).ret
        let chu := (traceChain st own Bu.base).ret
        let chv := (traceChain st own Bv.base).ret
        ∀ (h1 : 0 < chu.length) (h2 : 0 < chv.length), chu[0]'h1 ≠ chv[0]'h2

private theorem scanExpandAction_sound {N : ℕ} [NeZero N] (lbl : Fin N → Label) :
    ∀ L : List (Blossom N),
      (∀ act, (scanExpandAction lbl L).ret = some act →
        ∃ subs links, Blossom.node 0 subs links ∈ L ∧
          act = .expand (Blossom.node 0 subs links).base ∧
          lbl (Blossom.node 0 subs links).base = .inner) ∧
      ((scanExpandAction lbl L).ret = none →
        ∀ z subs links, Blossom.node z subs links ∈ L →
          lbl (Blossom.node z subs links).base = .inner → z ≠ 0) := by
  intro L
  induction L with
  | nil => simp [scanExpandAction]
  | cons B rest ih =>
    cases B with
    | leaf v =>
      simp only [scanExpandAction, TimeM.ret_bind]
      refine ⟨fun act hact => ?_, fun hnone z subs links hmem => ?_⟩
      · obtain ⟨s, l, hm, rfl, hin⟩ := ih.1 act hact
        exact ⟨s, l, List.mem_cons_of_mem _ hm, rfl, hin⟩
      · rcases List.mem_cons.mp hmem with hEq | hr
        · cases hEq
        · exact ih.2 hnone z subs links hr
    | node z0 subs0 links0 =>
      simp only [scanExpandAction, TimeM.ret_bind]
      split_ifs with hcond
      · simp only [TimeM.ret_pure, Option.some.injEq]
        refine ⟨fun act hact => ?_, fun hnone => by cases hnone⟩
        subst hact; rcases hcond with ⟨hin, rfl⟩
        exact ⟨subs0, links0, List.mem_cons_self, rfl, hin⟩
      · refine ⟨fun act hact => ?_, fun hnone z subs links hmem hin => ?_⟩
        · obtain ⟨s, l, hm, rfl, hin⟩ := ih.1 act hact
          exact ⟨s, l, List.mem_cons_of_mem _ hm, rfl, hin⟩
        · rcases List.mem_cons.mp hmem with hEq | hr
          · injection hEq with hz hs hl
            subst hz; subst hs; subst hl
            intro hz0; exact hcond ⟨hin, hz0⟩
          · exact ih.2 hnone z subs links hr hin

private theorem findAction_spec {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ}
    {st : BlossomState N} (h : BlossomInv w st) :
    (∀ act, (findAction w st).ret = some act → ActionValid w st act) ∧
    (HasActionable w st → ∃ act, (findAction w st).ret = some act) := by
  set own := (computeOwner st.tops).ret with hown_def
  set eff := (computeEffY st.y st.tops).ret with heff_def
  have hown_all : ∀ B ∈ st.tops, ∀ x ∈ B.verts, own x = B.base :=
    fun B hB x hx => computeOwner_apply h hB hx
  have heff_all : ∀ x : Fin N, eff x = effY st.y st.allOddSets x :=
    (computeEffY_spec_and_time h).1
  have hheadD_eq : ∀ (L : List (Fin N)) (hpos : 0 < L.length), L.headD 0 = L[0]'hpos := by
    intro L hpos; cases L with
    | nil => simp at hpos
    | cons a _ => rfl
  have hpair_spec : ∀ L : List (Fin N × Fin N),
      (∀ act, (scanPairAction w st own eff L).ret = some act → ActionValid w st act) ∧
      ((scanPairAction w st own eff L).ret = none →
        ∀ p ∈ L,
          ¬ (st.label p.1 = .outer ∧ st.label p.2 = .free ∧ eff p.1 + eff p.2 = w p.1 p.2) ∧
          ¬ (st.label p.1 = .outer ∧ st.label p.2 = .outer ∧ own p.1 ≠ own p.2 ∧
            eff p.1 + eff p.2 = w p.1 p.2)) := by
    intro L
    induction L with
    | nil => simp [scanPairAction]
    | cons p rest ih =>
      rcases p with ⟨u, v⟩
      simp only [scanPairAction, TimeM.ret_bind]
      split_ifs with h1 h2
      · simp only [TimeM.ret_pure, Option.some.injEq]
        refine ⟨fun act hact => ?_, fun hnone => by cases hnone⟩
        subst hact
        obtain ⟨Bu, hBu, huB⟩ := h.exists_owner u
        obtain ⟨Bv, hBv, hvB⟩ := h.exists_owner v
        have hne : Bu ≠ Bv := fun hEq => by
          have lu := h.label_uniform Bu hBu u huB
          have lv := h.label_uniform Bv hBv v hvB
          rw [hEq] at lu; rw [h1.1] at lu; rw [h1.2.1] at lv; rw [← lv] at lu; cases lu
        have hd := h.dualLHS_eq_effY_of_ne_top hBu hBv hne huB hvB
        rw [← heff_all u, ← heff_all v] at hd
        exact ⟨h1.1, h1.2.1, hd.trans h1.2.2⟩
      · simp only [TimeM.ret_bind]
        obtain ⟨Bu, hBu, huB⟩ := h.exists_owner u
        obtain ⟨Bv, hBv, hvB⟩ := h.exists_owner v
        have hown_u : own u = Bu.base := hown_all Bu hBu u huB
        have hown_v : own v = Bv.base := hown_all Bv hBv v hvB
        have hne : Bu ≠ Bv := fun hEq => h2.2.2.1 (by rw [hown_u, hown_v, hEq])
        have hBu_out : st.label Bu.base = .outer := by
          rw [← h.label_uniform Bu hBu u huB]; exact h2.1
        have hBv_out : st.label Bv.base = .outer := by
          rw [← h.label_uniform Bv hBv v hvB]; exact h2.2.1
        have htight : dualLHS st.y st.allOddSets u v = w u v := by
          have hd := h.dualLHS_eq_effY_of_ne_top hBu hBv hne huB hvB
          rw [← heff_all u, ← heff_all v] at hd
          exact hd.trans h2.2.2.2
        split_ifs with hhead
        · simp only [TimeM.ret_pure, Option.some.injEq]
          refine ⟨fun act hact => ?_, fun hnone => by cases hnone⟩
          subst hact
          refine ⟨Bu, hBu, Bv, hBv, hne, huB, hvB, hBu_out, hBv_out, htight, fun h1' h2' => ?_⟩
          rw [hown_u, hown_v, hown_def] at hhead
          rwa [← hheadD_eq _ h1', ← hheadD_eq _ h2']
        · simp only [TimeM.ret_pure, Option.some.injEq]
          refine ⟨fun act hact => ?_, fun hnone => by cases hnone⟩
          subst hact
          refine ⟨Bu, hBu, Bv, hBv, hne, huB, hvB, hBu_out, hBv_out, htight, fun h1' h2' => ?_⟩
          rw [hown_u, hown_v, hown_def] at hhead
          rwa [← hheadD_eq _ h1', ← hheadD_eq _ h2']
      · refine ⟨ih.1, fun hnone q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hqr
        · exact ⟨h1, h2⟩
        · exact ih.2 hnone q hqr
  have hexp := scanExpandAction_sound st.label st.tops
  set pairs := (List.finRange N).flatMap fun u => (List.finRange N).map fun v => (u, v)
  have hps := hpair_spec pairs
  refine ⟨fun act hact => ?_, fun hactable => ?_⟩
  · simp only [findAction, TimeM.ret_bind] at hact
    cases hse : (scanExpandAction st.label st.tops).ret with
    | some a =>
      simp only [hse, TimeM.ret_pure, Option.some.injEq] at hact
      subst hact
      obtain ⟨s, l, hm, rfl, hin⟩ := hexp.1 a hse
      exact ⟨s, l, hm, rfl, hin⟩
    | none =>
      simp only [hse, TimeM.ret_bind, ← hown_def, ← heff_def] at hact
      exact hps.1 act hact
  · cases hfa : (findAction w st).ret with
    | some act => exact ⟨act, rfl⟩
    | none =>
      exfalso
      simp only [findAction, TimeM.ret_bind] at hfa
      cases hse : (scanExpandAction st.label st.tops).ret with
      | some a => simp [hse] at hfa
      | none =>
        simp only [hse, TimeM.ret_bind, ← hown_def, ← heff_def] at hfa
        have hnone_p := hps.2 hfa
        have hmem_pairs : ∀ u v : Fin N, (u, v) ∈ pairs := fun u v =>
          List.mem_flatMap.mpr
            ⟨u, List.mem_finRange u, List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩⟩
        rcases hactable with ⟨u, v, hu, hv, htight⟩ |
          ⟨u, v, B1, hB1, B2, hB2, hne, hu1, hv2, hu, hv, htight⟩ |
          ⟨z, subs, links, hB, hin, hz0⟩
        · obtain ⟨Bu, hBu, huB⟩ := h.exists_owner u
          obtain ⟨Bv, hBv, hvB⟩ := h.exists_owner v
          have hne : Bu ≠ Bv := fun hEq => by
            have lu := h.label_uniform Bu hBu u huB
            have lv := h.label_uniform Bv hBv v hvB
            rw [hEq] at lu; rw [hu] at lu; rw [hv] at lv; rw [← lv] at lu; cases lu
          have hd := h.dualLHS_eq_effY_of_ne_top hBu hBv hne huB hvB
          rw [← heff_all u, ← heff_all v] at hd
          exact (hnone_p (u, v) (hmem_pairs u v)).1 ⟨hu, hv, hd.symm.trans htight⟩
        · have hd := h.dualLHS_eq_effY_of_ne_top hB1 hB2 hne hu1 hv2
          rw [← heff_all u, ← heff_all v] at hd
          have hown_ne : own u ≠ own v := fun hEq => by
            rw [hown_all B1 hB1 u hu1, hown_all B2 hB2 v hv2] at hEq
            exact hne (h.eq_of_base_eq hB1 hB2 hEq)
          exact (hnone_p (u, v) (hmem_pairs u v)).2 ⟨hu, hv, hown_ne, hd.symm.trans htight⟩
        · exact hexp.2 hse z subs links hB hin hz0

/-- Execute a selected `BlossomAction`, returning `(st', didAugment)`. -/
private def execAction {N : ℕ} [NeZero N] (st : BlossomState N) :
    BlossomAction N → TimeM ℕ (BlossomState N × Bool)
  | .expand b => do let st' ← expandOp st b; pure (st', false)
  | .grow u v => do let st' ← growOp st u v; pure (st', false)
  | .shrink u v => do let st' ← shrinkOp st u v; pure (st', false)
  | .augment u v => do let st' ← augmentOp st u v; pure (st', true)

/-- One primal-dual step inside an augmentation phase. -/
private noncomputable def phaseStep {N : ℕ} [NeZero N] (w : Fin N → Fin N → ℝ)
    (st : BlossomState N) : TimeM ℕ (BlossomState N × Bool) := do
  let oAct ← findAction w st
  match oAct with
  | some act => execAction st act
  | none =>
      let st1 ← dualUpdateOp w st
      let oAct2 ← findAction w st1
      match oAct2 with
      | some act => execAction st1 act
      | none => pure (st1, false)

private theorem execAction_spec_and_time {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ}
    (hsymm : ∀ a b, w a b = w b a) {st : BlossomState N} (h : BlossomInv w st)
    {act : BlossomAction N} (hact : ActionValid w st act) :
    let res := (execAction st act).ret
    BlossomInv w res.1 ∧
    ((res.2 = true ∧ res.1.unmatchedCount + 2 = st.unmatchedCount) ∨
     (res.2 = false ∧ res.1.potential < st.potential ∧
      res.1.unmatchedCount = st.unmatchedCount)) ∧
    (execAction st act).time ≤ 9 * (N * N) + 12 * N := by
  cases act with
  | expand b =>
    obtain ⟨subs, links, hB, rfl, hin⟩ := hact
    have hsp := expandOp_spec hsymm h hB hin
    have ht := expandOp_time_le h (Blossom.node 0 subs links).base
    simp only [execAction, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure]
    exact ⟨hsp.1, Or.inr ⟨trivial, hsp.2.1, hsp.2.2⟩, by omega⟩
  | grow u v =>
    obtain ⟨hu, hv, htight⟩ := hact
    have hsp := growOp_spec h hu hv htight
    have ht := growOp_time_le h u v
    simp only [execAction, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure]
    exact ⟨hsp.1, Or.inr ⟨trivial, hsp.2.1, hsp.2.2⟩, by omega⟩
  | shrink u v =>
    obtain ⟨Bu, hBu, Bv, hBv, hne, hu, hv, hBu_out, hBv_out, htight, hsame⟩ := hact
    have hsp := shrinkOp_spec_and_time hsymm h hBu hBv hne hu hv hBu_out hBv_out htight hsame
    simp only [execAction, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure]
    exact ⟨hsp.1, Or.inr ⟨trivial, hsp.2.1, hsp.2.2.1⟩, by omega⟩
  | augment u v =>
    obtain ⟨Bu, hBu, Bv, hBv, _, hu, hv, hBu_out, hBv_out, htight, hdiff⟩ := hact
    have hsp := augmentOp_spec_and_time h hBu hBv hu hv hBu_out hBv_out htight hdiff
    simp only [execAction, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure]
    exact ⟨hsp.1, Or.inl ⟨trivial, hsp.2.1⟩, by omega⟩

private theorem phaseStep_spec_and_time {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ}
    (hsymm : ∀ a b, w a b = w b a) (hN : Even N) {st : BlossomState N}
    (h : BlossomInv w st) (hunm : 0 < st.unmatchedCount) :
    let res := (phaseStep w st).ret
    BlossomInv w res.1 ∧
    ((res.2 = true ∧ res.1.unmatchedCount + 2 = st.unmatchedCount) ∨
     (res.2 = false ∧ res.1.potential < st.potential ∧
      res.1.unmatchedCount = st.unmatchedCount)) ∧
    (phaseStep w st).time ≤ 13 * (N * N) + 35 * N := by
  have hfa := findAction_spec h
  have ht_fa := findAction_time_le h
  simp only [phaseStep, TimeM.ret_bind, TimeM.time_bind]
  cases hact1 : (findAction w st).ret with
  | some act =>
    simp only
    have hex := execAction_spec_and_time hsymm h (hfa.1 act hact1)
    exact ⟨hex.1, hex.2.1, by omega⟩
  | none =>
    have hunm' : 2 * st.topMatches.length < st.tops.length :=
      BlossomState.two_mul_matches_lt_tops_of_unmatchedCount_pos hunm
    have hdu := dualUpdateOp_spec hsymm hN h hunm'
    have ht_du := dualUpdateOp_time_le w st h
    set st1 := (dualUpdateOp w st).ret with hst1_def
    have hfa2 := findAction_spec hdu.1
    have ht_fa2 := findAction_time_le hdu.1
    obtain ⟨act2, hact2⟩ := hfa2.2 hdu.2.2.2
    simp only [TimeM.ret_bind, TimeM.time_bind, ← hst1_def, hact2]
    have hex := execAction_spec_and_time hsymm hdu.1 (hfa2.1 act2 hact2)
    refine ⟨hex.1, ?_, by omega⟩
    rcases hex.2.1 with ⟨htr, hunm2⟩ | ⟨hfl, hpot2, hunm2⟩
    · exact Or.inl ⟨htr, by rw [hunm2, hdu.2.2.1]⟩
    · exact Or.inr ⟨hfl, by rw [← hdu.2.1]; exact hpot2, by rw [hunm2, hdu.2.2.1]⟩

/-! ### Augmentation phase (`runPhase`) and outer matching loop (`edmondsLoop`) -/

/-- Run one augmentation phase until an augmentation occurs (terminates in `≤ 2 * N + 1` steps). -/
private noncomputable def runPhase {N : ℕ} [NeZero N] (w : Fin N → Fin N → ℝ) :
    ℕ → BlossomState N → TimeM ℕ (BlossomState N)
  | 0, st => pure st
  | fuel + 1, st => do
      let (st', aug) ← phaseStep w st
      if aug then pure st'
      else runPhase w fuel st'

private theorem runPhase_spec_and_time {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ}
    (hsymm : ∀ a b, w a b = w b a) (hN : Even N) :
    ∀ (fuel : ℕ) (st : BlossomState N),
      BlossomInv w st → 0 < st.unmatchedCount → st.potential < fuel →
      let st' := (runPhase w fuel st).ret
      BlossomInv w st' ∧
      st'.unmatchedCount + 2 = st.unmatchedCount ∧
      (runPhase w fuel st).time ≤ fuel * (13 * (N * N) + 35 * N) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hlt; omega
  | succ f ih =>
    intro st h hunm hpot
    have hps := phaseStep_spec_and_time hsymm hN h hunm
    set res := (phaseStep w st).ret with hres_def
    simp only [runPhase, TimeM.ret_bind, TimeM.time_bind, ← hres_def]
    rcases hps.2.1 with ⟨htr, hunm'⟩ | ⟨hfl, hpot', hunm'⟩
    · simp only [htr, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
      have hmul : (f + 1) * (13 * (N * N) + 35 * N) =
          f * (13 * (N * N) + 35 * N) + (13 * (N * N) + 35 * N) := Nat.succ_mul _ _
      exact ⟨hps.1, hunm', by omega⟩
    · simp only [hfl, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih res.1 hps.1 (by omega) (by omega)
      have hmul : (f + 1) * (13 * (N * N) + 35 * N) =
          f * (13 * (N * N) + 35 * N) + (13 * (N * N) + 35 * N) := Nat.succ_mul _ _
      exact ⟨hrec.1, by omega, by omega⟩

/-- Outer Edmonds loop: executes `k` augmentation phases of `2 * N + 1` steps each. -/
private noncomputable def edmondsLoop {N : ℕ} [NeZero N] (w : Fin N → Fin N → ℝ) :
    ℕ → BlossomState N → TimeM ℕ (BlossomState N)
  | 0, st => pure st
  | k + 1, st => do
      let st' ← runPhase w (2 * N + 1) st
      edmondsLoop w k st'

private theorem edmondsLoop_spec_and_time {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ}
    (hsymm : ∀ a b, w a b = w b a) (hN : Even N) :
    ∀ (k : ℕ) (st : BlossomState N),
      BlossomInv w st → st.unmatchedCount = 2 * k →
      let st' := (edmondsLoop w k st).ret
      BlossomInv w st' ∧
      st'.unmatchedCount = 0 ∧
      (edmondsLoop w k st).time ≤ k * ((2 * N + 1) * (13 * (N * N) + 35 * N)) := by
  intro k
  induction k with
  | zero =>
    intro st h hunm
    simp only [edmondsLoop, TimeM.ret_pure, TimeM.time_pure, Nat.zero_mul]
    exact ⟨h, by omega, le_refl 0⟩
  | succ m ih =>
    intro st h hunm
    have hpot_lt : st.potential < 2 * N + 1 := Nat.lt_succ_of_le h.potential_le
    have hp := runPhase_spec_and_time hsymm hN (2 * N + 1) st h (by omega) hpot_lt
    set st1 := (runPhase w (2 * N + 1) st).ret with hst1_def
    have hrec := ih st1 hp.1 (by omega)
    simp only [edmondsLoop, TimeM.ret_bind, TimeM.time_bind, ← hst1_def]
    have hmul : (m + 1) * ((2 * N + 1) * (13 * (N * N) + 35 * N)) =
        m * ((2 * N + 1) * (13 * (N * N) + 35 * N)) +
        (2 * N + 1) * (13 * (N * N) + 35 * N) := Nat.succ_mul _ _
    exact ⟨hrec.1, hrec.2.1, by omega⟩

/-! ### Top-level `O(|O|⁴)` Minimum-Weight Perfect Matching on a vertex subset `O` -/

/-- Compute a minimum-weight perfect matching on a list of distinct vertices `O : List (Fin n)`
using Edmonds' primal-dual blossom algorithm in `O(|O|⁴)` ticks. -/
noncomputable def edmondsMinWeightPerfectMatching {n : ℕ} (c : Fin n → Fin n → ℝ)
    (O : List (Fin n)) : TimeM ℕ (List (Fin n × Fin n)) :=
  match hlen : O.length with
  | 0 => pure []
  | m + 1 => do
      let _ : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
      let w : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j =>
        c (O[i.val]'(by omega)) (O[j.val]'(by omega))
      let stFinal ← edmondsLoop w ((m + 1) / 2) (initState (m + 1))
      let M := stFinal.fullMatching
      let _ ← TimeM.tick M.length
      pure (M.map fun e => (O[e.1.val]'(by omega), O[e.2.val]'(by omega)))

private theorem edgeListCost_map_getElem {n N : ℕ} (c : Fin n → Fin n → ℝ) (O : List (Fin n))
    (hlen : O.length = N) (M : List (Fin N × Fin N)) :
    edgeListCost c (M.map fun e => (O[e.1.val]'(hlen ▸ e.1.isLt), O[e.2.val]'(hlen ▸ e.2.isLt))) =
      edgeListCost (fun i j : Fin N => c (O[i.val]'(hlen ▸ i.isLt)) (O[j.val]'(hlen ▸ j.isLt)))
        M :=
  edgeListCost_map_prod c (fun i : Fin N => O[i.val]'(hlen ▸ i.isLt)) M

private theorem endpoints_map_pair {α β : Type*} (f : α → β) (M : List (α × α)) :
    endpoints (M.map fun e => (f e.1, f e.2)) = (endpoints M).map f := by
  induction M with
  | nil => rfl
  | cons e rest ih => simp [endpoints, ih]

private theorem finRange_map_getElem {α : Type*} (O : List α) :
    (List.finRange O.length).map (fun i : Fin O.length => O[i.val]'i.isLt) = O := by
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp

private theorem pullBack_matching {n N : ℕ} {O : List (Fin n)} (hlen : O.length = N)
    (hnd : O.Nodup) {M : List (Fin n × Fin n)} (hM : (endpoints M).Perm O) :
    ∃ M' : List (Fin N × Fin N),
      IsPerfectMatching M' ∧
      M'.map (fun e => (O[e.1.val]'(hlen ▸ e.1.isLt), O[e.2.val]'(hlen ▸ e.2.isLt))) = M := by
  have hex_idx : ∀ v ∈ O, ∃ i : Fin N, O[i.val]'(hlen ▸ i.isLt) = v := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
    exact ⟨⟨k, hlen ▸ hk⟩, rfl⟩
  have hsub : ∀ e ∈ M, e.1 ∈ O ∧ e.2 ∈ O := fun e he =>
    ⟨hM.mem_iff.mp (mem_endpoints.mpr ⟨e, he, Or.inl rfl⟩),
     hM.mem_iff.mp (mem_endpoints.mpr ⟨e, he, Or.inr rfl⟩)⟩
  have hbuild : ∀ L : List (Fin n × Fin n), (∀ e ∈ L, e.1 ∈ O ∧ e.2 ∈ O) →
      ∃ L' : List (Fin N × Fin N),
        L'.map (fun e => (O[e.1.val]'(hlen ▸ e.1.isLt), O[e.2.val]'(hlen ▸ e.2.isLt))) = L := by
    intro L hL
    induction L with
    | nil => exact ⟨[], rfl⟩
    | cons e rest ih =>
      obtain ⟨h1, h2⟩ := hL e (by simp)
      obtain ⟨i1, hi1⟩ := hex_idx e.1 h1
      obtain ⟨i2, hi2⟩ := hex_idx e.2 h2
      obtain ⟨rest', hr'⟩ := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      exact ⟨(i1, i2) :: rest', by simp [hi1, hi2, hr']⟩
  obtain ⟨M', hM'eq⟩ := hbuild M hsub
  refine ⟨M', ?_, hM'eq⟩
  apply isPerfectMatching_of_perm
  set f : Fin N → Fin n := fun i => O[i.val]'(hlen ▸ i.isLt) with hf_def
  have hfinj : Function.Injective f := by
    intro i j hEq
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have h1 := @hinj ⟨i.val, hlen ▸ i.isLt⟩ ⟨j.val, hlen ▸ j.isLt⟩ hEq
    exact Fin.ext (congrArg (Fin.val (n := O.length)) h1)
  have hmap_M' : (endpoints M').map f = endpoints M := by
    rw [← endpoints_map_pair f M', hM'eq]
  have hmap_fin : (List.finRange N).map f = O := by
    subst hlen; exact finRange_map_getElem O
  have hnd_M' : (endpoints M').Nodup := by
    have hnd_ep : (endpoints M).Nodup := hM.nodup_iff.mpr hnd
    rw [← hmap_M'] at hnd_ep
    exact List.Nodup.of_map f hnd_ep
  rw [List.perm_ext_iff_of_nodup hnd_M' (List.nodup_finRange N)]
  intro i
  constructor
  · intro _; exact List.mem_finRange i
  · intro _
    have hfi : f i ∈ endpoints M := by
      rw [hM.mem_iff, ← hmap_fin]
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    rw [← hmap_M', List.mem_map] at hfi
    obtain ⟨j, hj, hEq⟩ := hfi
    rwa [← hfinj hEq]

/-- Combined correctness, optimality, and `O(|O|⁴)` time bound for
`edmondsMinWeightPerfectMatching`. -/
theorem edmondsMinWeightPerfectMatching_spec {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ c u v) (hsymm : ∀ u v, c u v = c v u)
    {O : List (Fin n)} (hnd : O.Nodup) (heven : Even O.length) :
    let res := edmondsMinWeightPerfectMatching c O
    (endpoints res.ret).Perm O ∧
    (∀ M : List (Fin n × Fin n), (endpoints M).Perm O →
      edgeListCost c res.ret ≤ edgeListCost c M) ∧
    res.time ≤ 65 * (O.length ^ 4 + 1) := by
  unfold edmondsMinWeightPerfectMatching
  split
  · next hlen0 =>
    have hO0 : O = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hO0
    simp only [TimeM.ret_pure, TimeM.time_pure, endpoints]
    refine ⟨List.Perm.refl [], fun M hM => ?_, by omega⟩
    have hM0 : M = [] := by
      have := hM.length_eq
      rw [length_endpoints, List.length_nil] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hM0; exact le_refl 0
  · next m hlen =>
    let _ : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
    have hlen' : O.length = m + 1 := hlen
    have hN_even : Even (m + 1) := by rw [← hlen']; exact heven
    let w : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j =>
      c (O[i.val]'(by omega)) (O[j.val]'(by omega))
    have hw_nn : ∀ i j, 0 ≤ w i j := fun i j => hnonneg _ _
    have hw_symm : ∀ i j, w i j = w j i := fun i j => hsymm _ _
    have hinit := initState_inv hw_nn
    have hunm0 : (initState (m + 1)).unmatchedCount = 2 * ((m + 1) / 2) := by
      rw [initState_unmatchedCount]
      obtain ⟨k, hk⟩ := hN_even; omega
    have hloop :=
      edmondsLoop_spec_and_time hw_symm hN_even ((m + 1) / 2) (initState (m + 1)) hinit hunm0
    set stF := (edmondsLoop w ((m + 1) / 2) (initState (m + 1))).ret with hstF_def
    have hall_m : 2 * stF.topMatches.length = stF.tops.length :=
      BlossomState.two_mul_matches_eq_tops_of_unmatchedCount_eq_zero hloop.2.1
        hloop.1.two_mul_matches_le_tops
    obtain ⟨hPM, hOpt⟩ := hloop.1.optimality_of_all_matched hall_m
    let f : Fin (m + 1) → Fin n := fun i => O[i.val]'(by omega)
    have hmap_fin : (List.finRange (m + 1)).map f = O := by
      apply List.ext_getElem (by simp [hlen'])
      intro i hi1 hi2
      simp [f]
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_tick, TimeM.time_pure]
    refine ⟨?_, ?_, ?_⟩
    · rw [endpoints_map_pair f stF.fullMatching, ← hmap_fin]
      exact hPM.map f
    · intro M hM
      obtain ⟨M', hM'pm, hM'eq⟩ := pullBack_matching hlen' hnd hM
      have hcost1 := edgeListCost_map_getElem c O hlen' stF.fullMatching
      have hcost2 := edgeListCost_map_getElem c O hlen' M'
      rw [hM'eq] at hcost2
      rw [hcost1, hcost2]
      exact hOpt M' hM'pm
    · have hMlen : stF.fullMatching.length ≤ m + 1 := by
        have hlen_ep := hPM.length_eq
        rw [length_endpoints, List.length_finRange] at hlen_ep
        omega
      have ht_loop : (edmondsLoop w ((m + 1) / 2) (initState (m + 1))).time ≤
          ((m + 1) / 2) * ((2 * (m + 1) + 1) * (13 * ((m + 1) * (m + 1)) + 35 * (m + 1))) :=
        hloop.2.2
      have hN2 : 2 ≤ m + 1 := by obtain ⟨k, hk⟩ := hN_even; omega
      have hb2 : 13 * ((m + 1) * (m + 1)) + 35 * (m + 1) ≤ 31 * ((m + 1) * (m + 1)) := by
        nlinarith
      have hstep1 : (2 * (m + 1) + 1) * (13 * ((m + 1) * (m + 1)) + 35 * (m + 1)) ≤
          (2 * (m + 1) + 1) * (31 * ((m + 1) * (m + 1))) :=
        Nat.mul_le_mul_left _ hb2
      have hstep0 : ((m + 1) / 2) *
            ((2 * (m + 1) + 1) * (13 * ((m + 1) * (m + 1)) + 35 * (m + 1))) ≤
          ((m + 1) / 2) * ((2 * (m + 1) + 1) * (31 * ((m + 1) * (m + 1)))) :=
        Nat.mul_le_mul_left _ hstep1
      have hstep2 : ((m + 1) / 2) * ((2 * (m + 1) + 1) * (31 * ((m + 1) * (m + 1)))) ≤
          ((m + 1) / 2) * ((3 * (m + 1)) * (31 * ((m + 1) * (m + 1)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      have hstep3 : ((m + 1) / 2) * ((3 * (m + 1)) * (31 * ((m + 1) * (m + 1)))) ≤
          47 * ((m + 1) ^ 4) := by
        obtain ⟨k, hk⟩ := hN_even
        have hdk : (m + 1) / 2 = k := by omega
        have hpow : (m + 1) ^ 4 = (m + 1) * (m + 1) * (m + 1) * (m + 1) := by ring
        rw [hdk, hpow, hk]
        nlinarith
      have hN_le_N4 : m + 1 ≤ (m + 1) ^ 4 := by
        have hpow : (m + 1) ^ 4 = (m + 1) * (m + 1) * (m + 1) * (m + 1) := by ring
        rw [hpow]; nlinarith
      have hpow_O : O.length ^ 4 = (m + 1) ^ 4 := by rw [hlen']
      change (edmondsLoop w ((m + 1) / 2) (initState (m + 1))).time +
        (stF.fullMatching.length + 0) ≤ 65 * (O.length ^ 4 + 1)
      omega

theorem edmondsMinWeightPerfectMatching_perm {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ c u v) (hsymm : ∀ u v, c u v = c v u)
    {O : List (Fin n)} (hnd : O.Nodup) (heven : Even O.length) :
    (endpoints (edmondsMinWeightPerfectMatching c O).ret).Perm O :=
  (edmondsMinWeightPerfectMatching_spec hnonneg hsymm hnd heven).1

theorem edmondsMinWeightPerfectMatching_le {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ c u v) (hsymm : ∀ u v, c u v = c v u)
    {O : List (Fin n)} (hnd : O.Nodup) (heven : Even O.length)
    (M : List (Fin n × Fin n)) (hM : (endpoints M).Perm O) :
    edgeListCost c (edmondsMinWeightPerfectMatching c O).ret ≤ edgeListCost c M :=
  (edmondsMinWeightPerfectMatching_spec hnonneg hsymm hnd heven).2.1 M hM

theorem edmondsMinWeightPerfectMatching_time_le {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ c u v) (hsymm : ∀ u v, c u v = c v u)
    {O : List (Fin n)} (hnd : O.Nodup) (heven : Even O.length) :
    (edmondsMinWeightPerfectMatching c O).time ≤ 65 * (O.length ^ 4 + 1) :=
  (edmondsMinWeightPerfectMatching_spec hnonneg hsymm hnd heven).2.2

end Papers.arxiv_2407_08392
