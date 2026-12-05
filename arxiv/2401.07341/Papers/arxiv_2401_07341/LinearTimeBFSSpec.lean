module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorit S. Hochbaum, "Binary weights spanning
   trees and the $k$-red spanning tree problem in linear time", arXiv:2401.07341,
   https://arxiv.org/abs/2401.07341. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07341.LinearTimeBFSInv
import Mathlib.Tactic.Linarith

/-!
# Functional Correctness of the Linear-Time Node-Shrinking BFS

This module completes the step-preservation proof for Branches 2, 3, and 4 of `shrunkBfsStep`,
proves termination within `3 * n + m` iterations, and establishes the end-to-end graph-theoretic
specification `shrunkBfsProg_spec` of `shrunkBfsProg`.

## Main results

* `shrunkBfsProg_spec`: end-to-end graph-theoretic specification of `shrunkBfsProg`.
-/

public section

namespace Papers.arxiv_2401_07341

open Cslib.DataStructure Cslib.WordRAM SimpleGraph
open Cslib.WordRAM.Realization (iterate)
open StateTransitionSpec (clientState_bind)

private abbrev BfsStepPost (n m offBase edgeBase inPartBase outBase : ℕ)
    (H F_in : SimpleGraph (Fin n)) (rootIn : Fin n → Fin n) (baseMem : ℕ → ℕ)
    (st : Memory.State) : Prop :=
  let st' := (Memory.spec 0).clientState st
    (shrunkBfsStep ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), ()))
  st'.frontier = st.frontier ∧
    BfsInv n m offBase edgeBase inPartBase outBase H F_in rootIn baseMem st'.mem ∧
    bfsProgress n offBase inPartBase outBase st'.mem =
      bfsProgress n offBase inPartBase outBase st.mem + 1

private theorem bfs_disj_mem_eq {n m offBase edgeBase inPartBase outBase : ℕ} {mem' mem : ℕ → ℕ}
    (hdisj : BfsDisj n m offBase edgeBase inPartBase outBase)
    (hout : ∀ a, (∀ b, outBase ≤ b → b < outBase + 5 * n + 10 → a ≠ b) → mem' a = mem a) :
    (∀ k < 4 * n, mem' (inPartBase + k) = mem (inPartBase + k)) ∧
    (∀ k ≤ n, mem' (offBase + k) = mem (offBase + k)) ∧
    (∀ j < m, mem' (edgeBase + j) = mem (edgeBase + j)) :=
  ⟨fun _ hk ↦ hout _ (fun _ hb1 hb2 ↦ hdisj.in_out_range hk hb1 hb2),
   fun _ hk ↦ hout _ (fun _ hb1 hb2 ↦ hdisj.off_out_range hk hb1 hb2),
   fun _ hj ↦ hout _ (fun _ hb1 hb2 ↦ hdisj.edge_out_range hj hb1 hb2)⟩

private theorem bfs_edge_same_sr_congr {n m offBase edgeBase inPartBase outBase : ℕ}
    {H F_in : SimpleGraph (Fin n)} {rootIn : Fin n → Fin n} {baseMem mem mem' : ℕ → ℕ}
    (hinv : BfsInv n m offBase edgeBase inPartBase outBase H F_in rootIn baseMem mem)
    (heCnt : mem' (outBase + 5 * n + 9) = mem (outBase + 5 * n + 9))
    (hEU : ∀ e < n, mem' (outBase + 3 * n + e) = mem (outBase + 3 * n + e))
    (hEV : ∀ e < n, mem' (outBase + 4 * n + e) = mem (outBase + 4 * n + e))
    (hSR : ∀ r < n, mem (outBase + n + r) ≠ 0 → mem' (outBase + n + r) = mem (outBase + n + r)) :
    ∀ e < mem' (outBase + 5 * n + 9),
      ∀ (hu : mem' (outBase + 3 * n + e) < n) (hv : mem' (outBase + 4 * n + e) < n),
        mem' (outBase + n + (rootIn ⟨mem' (outBase + 3 * n + e), hu⟩).1) ≠ 0 ∧
        mem' (outBase + n + (rootIn ⟨mem' (outBase + 3 * n + e), hu⟩).1) =
          mem' (outBase + n + (rootIn ⟨mem' (outBase + 4 * n + e), hv⟩).1) := by
  intro e he hu' hv'
  rw [heCnt] at he
  have he_n : e < n := lt_of_lt_of_le he (hinv.edgeCnt_le.trans hinv.tail_le)
  have h1 := hEU e he_n; have h2 := hEV e he_n
  have hu_old : mem (outBase + 3 * n + e) < n := h1 ▸ hu'
  have hv_old : mem (outBase + 4 * n + e) < n := h2 ▸ hv'
  have hfu : (⟨mem' (outBase + 3 * n + e), hu'⟩ : Fin n) =
      ⟨mem (outBase + 3 * n + e), hu_old⟩ := Fin.ext h1
  have hfv : (⟨mem' (outBase + 4 * n + e), hv'⟩ : Fin n) =
      ⟨mem (outBase + 4 * n + e), hv_old⟩ := Fin.ext h2
  obtain ⟨hpos, heq⟩ := hinv.edge_same_sr e he hu_old hv_old
  rw [hfu, hfv, hSR _ (rootIn _).2 hpos, hSR _ (rootIn _).2 (heq ▸ hpos)]
  exact ⟨hpos, heq⟩

private theorem bfs_closed_H_of_old {n m offBase edgeBase inPartBase outBase : ℕ}
    {H F_in : SimpleGraph (Fin n)} {rootIn : Fin n → Fin n} {baseMem mem mem' : ℕ → ℕ}
    (hc : SymCSRAt n m H offBase edgeBase mem)
    (hp : PartitionAt n inPartBase rootIn mem)
    (hinv : BfsInv n m offBase edgeBase inPartBase outBase H F_in rootIn baseMem mem)
    (he_ge : ¬mem (outBase + 5 * n + 5) < mem (outBase + 5 * n + 6))
    (h_off_eq : ∀ k ≤ n, mem' (offBase + k) = mem (offBase + k))
    (h_edge_eq : ∀ j < m, mem' (edgeBase + j) = mem (edgeBase + j))
    (hSR : ∀ r < n, mem (outBase + n + r) ≠ 0 → mem' (outBase + n + r) = mem (outBase + n + r))
    {u : Fin n} (hu : u ∈ poppedVerts n inPartBase outBase mem)
    {j : ℕ} (hj1 : mem (offBase + u.1) ≤ j) (hj2 : j < mem' (offBase + u.1 + 1))
    (hv' : mem' (edgeBase + j) < n) :
    mem' (outBase + n + (rootIn ⟨mem' (edgeBase + j), hv'⟩).1) =
      mem' (outBase + n + (rootIn u).1) := by
  rw [Nat.add_assoc, h_off_eq (u.1 + 1) (by omega), ← Nat.add_assoc] at hj2
  have hj_m : j < m := lt_of_lt_of_le hj2 (by
    rw [Nat.add_assoc]; exact hc.off_le (u.1 + 1) (by omega))
  have hjeq := h_edge_eq j hj_m
  have hv_old : mem (edgeBase + j) < n := hjeq ▸ hv'
  have hfv : (⟨mem' (edgeBase + j), hv'⟩ : Fin n) = ⟨mem (edgeBase + j), hv_old⟩ := Fin.ext hjeq
  have hold_eq := hinv.closed_H u hu j hj1
    (by simp only [he_ge, false_and, ↓reduceIte]; exact hj2) hv_old
  have hu_vis : mem (outBase + n + (rootIn u).1) ≠ 0 := by
    rw [mem_poppedVerts_iff] at hu
    obtain ⟨⟨i, hi, hqi⟩, _⟩ := hu
    exact (hinv.vis_iff_queue (rootIn u)).mpr
      ⟨i, lt_of_lt_of_le hi hinv.head_le, hqi.trans (hp.root_eq u)⟩
  rw [hfv, hSR _ (rootIn _).2 (hold_eq ▸ hu_vis), hSR _ (rootIn _).2 hu_vis, hold_eq]

private theorem bfs_degSum_congr {n offBase inPartBase outBase : ℕ} {mem mem' : ℕ → ℕ}
    (h_off_eq : ∀ k ≤ n, mem' (offBase + k) = mem (offBase + k)) :
    ∑ u ∈ poppedVerts n inPartBase outBase mem,
        (mem' (offBase + u.1 + 1) - mem' (offBase + u.1)) =
      ∑ u ∈ poppedVerts n inPartBase outBase mem,
        (mem (offBase + u.1 + 1) - mem (offBase + u.1)) :=
  Finset.sum_congr rfl fun u _ ↦ by
    rw [Nat.add_assoc, h_off_eq (u.1 + 1) (by omega), ← Nat.add_assoc, h_off_eq u.1 (by omega)]

private theorem bfsInv_step_branch2 {n m offBase edgeBase inPartBase outBase : ℕ}
    {H F_in : SimpleGraph (Fin n)} {rootIn : Fin n → Fin n} {baseMem : ℕ → ℕ}
    (hdisj : BfsDisj n m offBase edgeBase inPartBase outBase)
    (hcsr : SymCSRAt n m H offBase edgeBase baseMem)
    (hpart : PartitionAt n inPartBase rootIn baseMem)
    {st : Memory.State}
    (hinv : BfsInv n m offBase edgeBase inPartBase outBase H F_in rootIn baseMem st.mem)
    (he_ge : ¬st.mem (outBase + 5 * n + 5) < st.mem (outBase + 5 * n + 6))
    (hv_lt : st.mem (outBase + 5 * n + 3) < st.mem (outBase + 5 * n + 4)) :
    BfsStepPost n m offBase edgeBase inPartBase outBase H F_in rootIn baseMem st := by
  have hc := hinv.csr hdisj hcsr
  have hp := hinv.part hdisj hpart
  have hv_n : st.mem (outBase + 5 * n + 3) < n := lt_of_lt_of_le hv_lt hinv.vEnd_le
  have hne_verts : inPartBase + n + st.mem (outBase + 5 * n + 3) ≠ outBase + 5 * n + 3 := by
    rw [Nat.add_assoc]; exact hdisj.in_out_range (by omega) (by omega) (by omega)
  have hu_lt : st.mem (inPartBase + n + st.mem (outBase + 5 * n + 3)) < n := hp.verts_lt _ hv_n
  let u₀ : Fin n := ⟨st.mem (inPartBase + n + st.mem (outBase + 5 * n + 3)), hu_lt⟩
  have hne_off0 : offBase + u₀.1 ≠ outBase + 5 * n + 3 :=
    hdisj.off_out_range (by omega) (by omega) (by omega)
  have hne_off1 : offBase + u₀.1 + 1 ≠ outBase + 5 * n + 3 := by
    rw [Nat.add_assoc]; exact hdisj.off_out_range (by omega) (by omega) (by omega)
  have he01 : st.mem (offBase + u₀.1) ≤ st.mem (offBase + u₀.1 + 1) := hc.off_mono u₀.1 u₀.2
  have he1m : st.mem (offBase + u₀.1 + 1) ≤ m := by
    rw [Nat.add_assoc]; exact hc.off_le (u₀.1 + 1) (by omega)
  have hstep := shrunkBfsStep_branch2 (edgeBase := edgeBase) he_ge hv_lt hv_n hne_verts hu_lt
    hne_off0 hne_off1 he01 he1m
  set vPtr := st.mem (outBase + 5 * n + 3)
  set e0 := st.mem (offBase + u₀.1)
  set e1 := st.mem (offBase + u₀.1 + 1)
  let mem' :=
    Function.update
      (Function.update
        (Function.update
          (Function.update st.mem (outBase + 5 * n + 3) (vPtr + 1))
          (outBase + 5 * n + 7) u₀.1)
        (outBase + 5 * n + 5) e0)
      (outBase + 5 * n + 6) e1
  have hst' : (Memory.spec 0).clientState st
      (shrunkBfsStep ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), ())) =
      ⟨mem', st.frontier⟩ := hstep
  dsimp only [BfsStepPost]; rw [hst']; dsimp only
  have h_other : ∀ a, a ≠ outBase + 5 * n + 3 → a ≠ outBase + 5 * n + 7 →
      a ≠ outBase + 5 * n + 5 → a ≠ outBase + 5 * n + 6 → mem' a = st.mem a := by
    intro a h1 h2 h3 h4
    dsimp only [mem']
    rw [Function.update_of_ne h4, Function.update_of_ne h3, Function.update_of_ne h2,
      Function.update_of_ne h1]
  have h_vPtr : mem' (outBase + 5 * n + 3) = vPtr + 1 := by
    dsimp only [mem']
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_self]
  have h_curU : mem' (outBase + 5 * n + 7) = u₀.1 := by
    dsimp only [mem']
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  have h_ePtr : mem' (outBase + 5 * n + 5) = e0 := by
    dsimp only [mem']
    rw [Function.update_of_ne (by omega), Function.update_self]
  have h_eEnd : mem' (outBase + 5 * n + 6) = e1 := by
    dsimp only [mem']; exact Function.update_self _ _ _
  obtain ⟨h_in_eq, h_off_eq, h_edge_eq⟩ := bfs_disj_mem_eq hdisj fun a ha ↦
    h_other a (ha _ (by omega) (by omega)) (ha _ (by omega) (by omega))
      (ha _ (by omega) (by omega)) (ha _ (by omega) (by omega))
  obtain ⟨hhead1, hv_lo, hv_hi, hsr_act⟩ := hinv.vSlice hv_lt
  have hact_lt : st.mem (outBase + 5 * n + 1) - 1 < st.mem (outBase + 5 * n + 2) := by
    have := hinv.head_le; omega
  let rAct : Fin n := ⟨st.mem (outBase + 2 * n + (st.mem (outBase + 5 * n + 1) - 1)),
    hinv.queue_lt _ hact_lt⟩
  have hu_root : rootIn u₀ = rAct :=
    (hp.slice_iff rAct (hinv.queue_root _ hact_lt) vPtr hv_n).mp ⟨hv_lo, hv_hi ▸ hv_lt⟩
  have hu_not_pop : u₀ ∉ poppedVerts n inPartBase outBase st.mem := by
    rw [mem_poppedVerts_iff]
    rintro ⟨_, hnv⟩
    exact hnv vPtr le_rfl hv_lt rfl
  have hpop_eq : poppedVerts n inPartBase outBase mem' =
      insert u₀ (poppedVerts n inPartBase outBase st.mem) := by
    ext x
    simp only [Finset.mem_insert, mem_poppedVerts_iff, h_vPtr,
      h_other _ (by omega : outBase + 5 * n + 1 ≠ _) (by omega) (by omega) (by omega),
      h_other _ (by omega : outBase + 5 * n + 4 ≠ _) (by omega) (by omega) (by omega),
      h_in_eq x.1 (by omega)]
    constructor
    · rintro ⟨⟨i, hi, hqi⟩, hnv⟩
      have hi_n : i < n := lt_of_lt_of_le hi (hinv.head_le.trans hinv.tail_le)
      rw [h_other _ (by omega) (by omega) (by omega) (by omega)] at hqi
      by_cases hx : x = u₀
      · exact Or.inl hx
      · right
        refine ⟨⟨i, hi, hqi⟩, fun j hj1 hj2 ↦ ?_⟩
        rcases eq_or_lt_of_le hj1 with rfl | hgt
        · exact fun heq ↦ hx (Fin.ext heq.symm)
        · have hjn : j < n := lt_of_lt_of_le hj2 hinv.vEnd_le
          have hxj := hnv j (by omega) hj2
          rw [Nat.add_assoc, h_in_eq (n + j) (by omega), ← Nat.add_assoc] at hxj
          exact hxj
    · rintro (rfl | ⟨⟨i, hi, hqi⟩, hnv⟩)
      · refine ⟨⟨st.mem (outBase + 5 * n + 1) - 1, by omega, ?_⟩, fun j hj1 hj2 ↦ ?_⟩
        · have hact_n : st.mem (outBase + 5 * n + 1) - 1 < n :=
            lt_of_lt_of_le hact_lt hinv.tail_le
          rw [h_other _ (by omega) (by omega) (by omega) (by omega), hp.root_eq u₀, hu_root]
        · have hjn : j < n := lt_of_lt_of_le hj2 hinv.vEnd_le
          rw [Nat.add_assoc, h_in_eq (n + j) (by omega), ← Nat.add_assoc]
          intro heq
          have := hp.verts_inj j hjn vPtr hv_n heq
          omega
      · have hi_n : i < n := lt_of_lt_of_le hi (hinv.head_le.trans hinv.tail_le)
        refine ⟨⟨i, hi, by rw [h_other _ (by omega) (by omega) (by omega) (by omega)]; exact hqi⟩,
          fun j hj1 hj2 ↦ ?_⟩
        have hjn : j < n := lt_of_lt_of_le hj2 hinv.vEnd_le
        rw [Nat.add_assoc, h_in_eq (n + j) (by omega), ← Nat.add_assoc]
        exact hnv j (by omega) hj2
  have hE_eq : edgeArrayGraph n (mem' (outBase + 5 * n + 9)) (outBase + 3 * n) (outBase + 4 * n)
      mem' =
      edgeArrayGraph n (st.mem (outBase + 5 * n + 9)) (outBase + 3 * n) (outBase + 4 * n)
        st.mem := by
    rw [h_other _ (by omega) (by omega) (by omega) (by omega)]
    refine edgeArrayGraph_congr fun e he ↦ ?_
    have he_n : e < n := lt_of_lt_of_le he (hinv.edgeCnt_le.trans hinv.tail_le)
    exact ⟨h_other _ (by omega) (by omega) (by omega) (by omega),
      h_other _ (by omega) (by omega) (by omega) (by omega)⟩
  refine ⟨rfl, ?_, ?_⟩
  · exact
      { pres := fun a ha ↦ by
          rw [h_other a (by rcases ha with h | h <;> omega) (by rcases ha with h | h <;> omega)
            (by rcases ha with h | h <;> omega) (by rcases ha with h | h <;> omega),
            hinv.pres a ha]
        scan_le := by rw [h_other _ (by omega) (by omega) (by omega) (by omega)]; exact hinv.scan_le
        head_le := by
          rw [h_other _ (by omega) (by omega) (by omega) (by omega),
            h_other _ (by omega) (by omega) (by omega) (by omega)]
          exact hinv.head_le
        tail_le := by rw [h_other _ (by omega) (by omega) (by omega) (by omega)]; exact hinv.tail_le
        vPtr_le := by rw [h_vPtr, h_other _ (by omega) (by omega) (by omega) (by omega)]; omega
        vEnd_le := by rw [h_other _ (by omega) (by omega) (by omega) (by omega)]; exact hinv.vEnd_le
        ePtr_le := by rw [h_ePtr, h_eEnd]; exact he01
        eEnd_le := by rw [h_eEnd]; exact he1m
        edgeCnt_le := by
          rw [h_other _ (by omega) (by omega) (by omega) (by omega),
            h_other _ (by omega) (by omega) (by omega) (by omega)]
          exact hinv.edgeCnt_le
        queue_lt := fun i hi ↦ by
          rw [h_other _ (by omega) (by omega) (by omega) (by omega)] at hi
          have hi_n : i < n := lt_of_lt_of_le hi hinv.tail_le
          rw [h_other _ (by omega) (by omega) (by omega) (by omega)]; exact hinv.queue_lt i hi
        queue_root := fun i hi ↦ by
          have hi' : i < st.mem (outBase + 5 * n + 2) :=
            h_other (outBase + 5 * n + 2) (by omega) (by omega) (by omega) (by omega) ▸ hi
          have hi_n : i < n := lt_of_lt_of_le hi' hinv.tail_le
          have hq : mem' (outBase + 2 * n + i) = st.mem (outBase + 2 * n + i) :=
            h_other _ (by omega) (by omega) (by omega) (by omega)
          have hfin : ∀ h, (⟨mem' (outBase + 2 * n + i), h⟩ : Fin n) =
              ⟨st.mem (outBase + 2 * n + i), hinv.queue_lt i hi'⟩ := fun _ ↦ Fin.ext hq
          rw [hfin]; exact hinv.queue_root i hi'
        queue_inj := fun i₁ hi₁ i₂ hi₂ heq ↦ by
          rw [h_other _ (by omega) (by omega) (by omega) (by omega)] at hi₁ hi₂
          have h1n : i₁ < n := lt_of_lt_of_le hi₁ hinv.tail_le
          have h2n : i₂ < n := lt_of_lt_of_le hi₂ hinv.tail_le
          rw [h_other _ (by omega) (by omega) (by omega) (by omega),
            h_other _ (by omega) (by omega) (by omega) (by omega)] at heq
          exact hinv.queue_inj i₁ hi₁ i₂ hi₂ heq
        vis_iff_queue := fun r ↦ by
          rw [h_other _ (by omega) (by omega) (by omega) (by omega),
            h_other _ (by omega) (by omega) (by omega) (by omega), hinv.vis_iff_queue r]
          constructor
          · rintro ⟨i, hi, hqi⟩
            have hin : i < n := lt_of_lt_of_le hi hinv.tail_le
            exact ⟨i, hi, by rw [h_other _ (by omega) (by omega) (by omega) (by omega)]; exact hqi⟩
          · rintro ⟨i, hi, hqi⟩
            have hin : i < n := lt_of_lt_of_le hi hinv.tail_le
            rw [h_other _ (by omega) (by omega) (by omega) (by omega)] at hqi
            exact ⟨i, hi, hqi⟩
        sr_le := fun r ↦ by
          rw [h_other _ (by omega) (by omega) (by omega) (by omega)]; exact hinv.sr_le r
        sr_pos_root := fun r c hc ↦ by
          rw [h_other _ (by omega) (by omega) (by omega) (by omega)] at hc
          obtain ⟨hc_lt, hc_idem, hc_sr⟩ := hinv.sr_pos_root r c hc
          exact ⟨hc_lt, hc_idem, by
            rw [h_other _ (by omega) (by omega) (by omega) (by omega)]; exact hc_sr⟩
        curRoot_ok := fun _ ↦ by
          rw [h_other _ (by omega) (by omega) (by omega) (by omega)]
          obtain ⟨hc_lt, hc_idem, hc_sr⟩ := hinv.curRoot_ok (Or.inr (Or.inl hv_lt))
          exact ⟨hc_lt, hc_idem, by
            rw [h_other _ (by omega) (by omega) (by omega) (by omega)]; exact hc_sr⟩
        queue_curRoot := fun i hi1 hi2 ↦ by
          rw [h_other (outBase + 5 * n + 1) (by omega) (by omega) (by omega) (by omega)] at hi1
          rw [h_other (outBase + 5 * n + 2) (by omega) (by omega) (by omega) (by omega)] at hi2
          have hi_n : i < n := lt_of_lt_of_le hi2 hinv.tail_le
          have hq_lt := hinv.queue_lt i hi2
          rw [h_other (outBase + 2 * n + i) (by omega) (by omega) (by omega) (by omega),
            h_other (outBase + n + _) (by omega) (by omega) (by omega) (by omega),
            h_other (outBase + 5 * n + 8) (by omega) (by omega) (by omega) (by omega)]
          exact hinv.queue_curRoot i hi1 hi2
        vSlice := fun hvlt' ↦ by
          rw [h_vPtr,
            h_other (outBase + 5 * n + 4) (by omega) (by omega) (by omega) (by omega)] at hvlt' ⊢
          rw [h_other (outBase + 5 * n + 1) (by omega) (by omega) (by omega) (by omega),
            h_other (outBase + 5 * n + 8) (by omega) (by omega) (by omega) (by omega)]
          have hact_n : st.mem (outBase + 5 * n + 1) - 1 < n := lt_of_lt_of_le hact_lt hinv.tail_le
          rw [h_other (outBase + 2 * n + _) (by omega) (by omega) (by omega) (by omega)]
          have hr_lt := hinv.queue_lt _ hact_lt
          refine ⟨hhead1, ?_, ?_, ?_⟩
          · rw [Nat.add_assoc, h_in_eq (2 * n + _) (by omega), ← Nat.add_assoc]
            exact le_trans hv_lo (Nat.le_succ _)
          · conv_rhs => rw [Nat.add_assoc, h_in_eq (3 * n + _) (by omega), ← Nat.add_assoc]
            exact hv_hi
          · rw [h_other (outBase + n + _) (by omega) (by omega) (by omega) (by omega)]
            exact hsr_act
        eSlice := fun _ ↦ by
          rw [h_ePtr, h_eEnd, h_curU, h_other _ (by omega) (by omega) (by omega) (by omega),
            hpop_eq]
          refine ⟨hu_lt, ?_, ?_, ?_, Finset.mem_insert_self _ _⟩
          · rw [h_other _ (by omega) (by omega) (by omega) (by omega), hu_root]; exact hsr_act
          · rw [h_off_eq u₀.1 (by omega)]
          · conv_rhs => rw [Nat.add_assoc, h_off_eq (u₀.1 + 1) (by omega), ← Nat.add_assoc]
        scan_vis := fun v hv ↦ by
          rw [h_other _ (by omega) (by omega) (by omega) (by omega)] at hv
          rw [h_other _ (by omega) (by omega) (by omega) (by omega)]; exact hinv.scan_vis v hv
        edge_valid := fun e he ↦ by
          rw [h_other _ (by omega) (by omega) (by omega) (by omega)] at he
          have he_n : e < n := lt_of_lt_of_le he (hinv.edgeCnt_le.trans hinv.tail_le)
          rw [h_other _ (by omega) (by omega) (by omega) (by omega),
            h_other _ (by omega) (by omega) (by omega) (by omega)]
          exact hinv.edge_valid e he
        edge_sub_H := hE_eq ▸ hinv.edge_sub_H
        edge_disj := hE_eq ▸ hinv.edge_disj
        edge_card := by
          rw [hE_eq, h_other _ (by omega) (by omega) (by omega) (by omega)]; exact hinv.edge_card
        acyc := hE_eq ▸ hinv.acyc
        reach_to_sr := fun u c hc hsr_u ↦ by
          rw [hE_eq]
          rw [h_other _ (by omega) (by omega) (by omega) (by omega)] at hsr_u
          exact hinv.reach_to_sr u c hc hsr_u
        edge_same_sr := bfs_edge_same_sr_congr hinv
          (h_other _ (by omega) (by omega) (by omega) (by omega))
          (fun e he ↦ h_other _ (by omega) (by omega) (by omega) (by omega))
          (fun e he ↦ h_other _ (by omega) (by omega) (by omega) (by omega))
          (fun r hr _ ↦ h_other _ (by omega) (by omega) (by omega) (by omega))
        closed_H := fun u hu j hj1 hj2 hv' ↦ by
          rw [hpop_eq, Finset.mem_insert] at hu
          rw [h_off_eq u.1 (by omega)] at hj1
          rw [h_ePtr, h_eEnd, h_curU] at hj2
          rcases hu with rfl | hu_old
          · split_ifs at hj2 with hcond
            · omega
            · rw [Nat.add_assoc, h_off_eq (u₀.1 + 1) (by omega), ← Nat.add_assoc] at hj2
              have he01' : e0 ≤ e1 := he01
              omega
          · have hne_u : u.1 ≠ u₀.1 := fun h ↦ hu_not_pop (Fin.ext h ▸ hu_old)
            simp only [hne_u, and_false, ↓reduceIte] at hj2
            exact bfs_closed_H_of_old hc hp hinv he_ge h_off_eq h_edge_eq
              (fun r hr _ ↦ h_other _ (by omega) (by omega) (by omega) (by omega))
              hu_old hj1 hj2 hv' }
  · rw [bfsProgress_eq, bfsProgress_eq, h_other _ (by omega) (by omega) (by omega) (by omega),
      h_other _ (by omega) (by omega) (by omega) (by omega), h_ePtr, h_eEnd, hpop_eq,
      Finset.card_insert_of_notMem hu_not_pop, Finset.sum_insert hu_not_pop]
    have h_u1 : mem' (offBase + u₀.1 + 1) = st.mem (offBase + u₀.1 + 1) := by
      rw [Nat.add_assoc]; exact h_off_eq (u₀.1 + 1) (by omega)
    rw [bfs_degSum_congr h_off_eq, h_u1, h_off_eq u₀.1 (by omega)]
    have he_eq : st.mem (outBase + 5 * n + 6) - st.mem (outBase + 5 * n + 5) = 0 := by omega
    rw [he_eq]; omega

private theorem bfsInv_step_branch3 {n m offBase edgeBase inPartBase outBase : ℕ}
    {H F_in : SimpleGraph (Fin n)} {rootIn : Fin n → Fin n} {baseMem : ℕ → ℕ}
    (hdisj : BfsDisj n m offBase edgeBase inPartBase outBase)
    (hcsr : SymCSRAt n m H offBase edgeBase baseMem)
    (hpart : PartitionAt n inPartBase rootIn baseMem)
    {st : Memory.State}
    (hinv : BfsInv n m offBase edgeBase inPartBase outBase H F_in rootIn baseMem st.mem)
    (he_ge : ¬st.mem (outBase + 5 * n + 5) < st.mem (outBase + 5 * n + 6))
    (hv_ge : ¬st.mem (outBase + 5 * n + 3) < st.mem (outBase + 5 * n + 4))
    (hh_lt : st.mem (outBase + 5 * n + 1) < st.mem (outBase + 5 * n + 2)) :
    BfsStepPost n m offBase edgeBase inPartBase outBase H F_in rootIn baseMem st := by
  have hc := hinv.csr hdisj hcsr
  have hp := hinv.part hdisj hpart
  have hh_n : st.mem (outBase + 5 * n + 1) < n := lt_of_lt_of_le hh_lt hinv.tail_le
  have hr_lt : st.mem (outBase + 2 * n + st.mem (outBase + 5 * n + 1)) < n := hinv.queue_lt _ hh_lt
  let r₀ : Fin n := ⟨st.mem (outBase + 2 * n + st.mem (outBase + 5 * n + 1)), hr_lt⟩
  have hne_vs : inPartBase + 2 * n + r₀.1 ≠ outBase + 5 * n + 1 := by
    rw [Nat.add_assoc]; exact hdisj.in_out_range (by omega) (by omega) (by omega)
  have hne_ve : inPartBase + 3 * n + r₀.1 ≠ outBase + 5 * n + 1 := by
    rw [Nat.add_assoc]; exact hdisj.in_out_range (by omega) (by omega) (by omega)
  have hvs_le : st.mem (inPartBase + 2 * n + r₀.1) ≤ st.mem (inPartBase + 3 * n + r₀.1) :=
    hp.start_le_end r₀
  have hve_n : st.mem (inPartBase + 3 * n + r₀.1) ≤ n := hp.end_le_n r₀
  have hstep := shrunkBfsStep_branch3 (m := m) (offBase := offBase) (edgeBase := edgeBase)
    he_ge hv_ge hh_lt hh_n hr_lt hne_vs hne_ve hvs_le hve_n
  set head := st.mem (outBase + 5 * n + 1)
  set vs := st.mem (inPartBase + 2 * n + r₀.1)
  set ve := st.mem (inPartBase + 3 * n + r₀.1)
  let mem' :=
    Function.update
      (Function.update
        (Function.update st.mem (outBase + 5 * n + 1) (head + 1))
        (outBase + 5 * n + 3) vs)
      (outBase + 5 * n + 4) ve
  have hst' : (Memory.spec 0).clientState st
      (shrunkBfsStep ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), ())) =
      ⟨mem', st.frontier⟩ := hstep
  dsimp only [BfsStepPost]; rw [hst']; dsimp only
  have h_other : ∀ a, a ≠ outBase + 5 * n + 1 → a ≠ outBase + 5 * n + 3 →
      a ≠ outBase + 5 * n + 4 → mem' a = st.mem a := by
    intro a h1 h2 h3
    dsimp only [mem']
    rw [Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]
  have h_head : mem' (outBase + 5 * n + 1) = head + 1 := by
    dsimp only [mem']
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  have h_vPtr : mem' (outBase + 5 * n + 3) = vs := by
    dsimp only [mem']; rw [Function.update_of_ne (by omega), Function.update_self]
  have h_vEnd : mem' (outBase + 5 * n + 4) = ve := by
    dsimp only [mem']; exact Function.update_self _ _ _
  obtain ⟨h_in_eq, h_off_eq, h_edge_eq⟩ := bfs_disj_mem_eq hdisj fun a ha ↦
    h_other a (ha _ (by omega) (by omega)) (ha _ (by omega) (by omega))
      (ha _ (by omega) (by omega))
  have hr₀_idem : rootIn r₀ = r₀ := hinv.queue_root head hh_lt
  have hpop_eq :
      poppedVerts n inPartBase outBase mem' = poppedVerts n inPartBase outBase st.mem := by
    ext x
    simp only [mem_poppedVerts_iff, h_head, h_vPtr, h_vEnd, h_in_eq x.1 (by omega)]
    constructor
    · rintro ⟨⟨i, hi, hqi⟩, hnv⟩
      have hi_n : i < n := lt_of_lt_of_le hi (by have := hinv.tail_le; omega)
      rw [h_other _ (by omega) (by omega) (by omega)] at hqi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact ⟨⟨i, hlt, hqi⟩, fun j hj1 hj2 ↦ by omega⟩
      · exfalso
        have hrx : rootIn x = r₀ := Fin.ext ((hp.root_eq x).symm.trans hqi.symm)
        obtain ⟨j, hjn, hj1, hj2, hj3⟩ := hp.exists_idx_in_slice x
        rw [hrx] at hj1 hj2
        have hxj := hnv j hj1 hj2
        rw [Nat.add_assoc, h_in_eq (n + j) (by omega), ← Nat.add_assoc] at hxj
        exact hxj hj3
    · rintro ⟨⟨i, hi, hqi⟩, _⟩
      have hi_n : i < n := lt_of_lt_of_le hi (hinv.head_le.trans hinv.tail_le)
      refine ⟨⟨i, Nat.lt_succ_of_lt hi,
        by rw [h_other _ (by omega) (by omega) (by omega)]; exact hqi⟩, fun j hj1 hj2 ↦ ?_⟩
      have hjn : j < n := lt_of_lt_of_le hj2 hve_n
      rw [Nat.add_assoc, h_in_eq (n + j) (by omega), ← Nat.add_assoc]
      intro heq
      have hrj : rootIn ⟨st.mem (inPartBase + n + j), hp.verts_lt j hjn⟩ = r₀ :=
        (hp.slice_iff r₀ hr₀_idem j hjn).mp ⟨hj1, hj2⟩
      have hfin : (⟨st.mem (inPartBase + n + j), hp.verts_lt j hjn⟩ : Fin n) = x := Fin.ext heq
      rw [hfin] at hrj
      have heq_q : st.mem (outBase + 2 * n + i) = st.mem (outBase + 2 * n + head) :=
        hqi.trans ((hp.root_eq x).trans (congrArg Fin.val hrj))
      have := hinv.queue_inj i (lt_of_lt_of_le hi hinv.head_le) head hh_lt heq_q
      omega
  have hE_eq : edgeArrayGraph n (mem' (outBase + 5 * n + 9)) (outBase + 3 * n) (outBase + 4 * n)
      mem' =
      edgeArrayGraph n (st.mem (outBase + 5 * n + 9)) (outBase + 3 * n) (outBase + 4 * n)
        st.mem := by
    rw [h_other _ (by omega) (by omega) (by omega)]
    refine edgeArrayGraph_congr fun e he ↦ ?_
    have he_n : e < n := lt_of_lt_of_le he (hinv.edgeCnt_le.trans hinv.tail_le)
    exact ⟨h_other _ (by omega) (by omega) (by omega), h_other _ (by omega) (by omega) (by omega)⟩
  refine ⟨rfl, ?_, ?_⟩
  · exact
      { pres := fun a ha ↦ by
          rw [h_other a (by rcases ha with h | h <;> omega) (by rcases ha with h | h <;> omega)
            (by rcases ha with h | h <;> omega), hinv.pres a ha]
        scan_le := by rw [h_other _ (by omega) (by omega) (by omega)]; exact hinv.scan_le
        head_le := by rw [h_head, h_other _ (by omega) (by omega) (by omega)]; omega
        tail_le := by rw [h_other _ (by omega) (by omega) (by omega)]; exact hinv.tail_le
        vPtr_le := by rw [h_vPtr, h_vEnd]; exact hvs_le
        vEnd_le := by rw [h_vEnd]; exact hve_n
        ePtr_le := by
          rw [h_other _ (by omega) (by omega) (by omega),
            h_other _ (by omega) (by omega) (by omega)]
          exact hinv.ePtr_le
        eEnd_le := by rw [h_other _ (by omega) (by omega) (by omega)]; exact hinv.eEnd_le
        edgeCnt_le := by
          rw [h_other _ (by omega) (by omega) (by omega),
            h_other _ (by omega) (by omega) (by omega)]
          exact hinv.edgeCnt_le
        queue_lt := fun i hi ↦ by
          rw [h_other _ (by omega) (by omega) (by omega)] at hi
          have hi_n : i < n := lt_of_lt_of_le hi hinv.tail_le
          rw [h_other _ (by omega) (by omega) (by omega)]; exact hinv.queue_lt i hi
        queue_root := fun i hi ↦ by
          have hi' : i < st.mem (outBase + 5 * n + 2) :=
            h_other (outBase + 5 * n + 2) (by omega) (by omega) (by omega) ▸ hi
          have hi_n : i < n := lt_of_lt_of_le hi' hinv.tail_le
          have hq : mem' (outBase + 2 * n + i) = st.mem (outBase + 2 * n + i) :=
            h_other _ (by omega) (by omega) (by omega)
          have hfin : ∀ h, (⟨mem' (outBase + 2 * n + i), h⟩ : Fin n) =
              ⟨st.mem (outBase + 2 * n + i), hinv.queue_lt i hi'⟩ := fun _ ↦ Fin.ext hq
          rw [hfin]; exact hinv.queue_root i hi'
        queue_inj := fun i₁ hi₁ i₂ hi₂ heq ↦ by
          rw [h_other _ (by omega) (by omega) (by omega)] at hi₁ hi₂
          have h1n : i₁ < n := lt_of_lt_of_le hi₁ hinv.tail_le
          have h2n : i₂ < n := lt_of_lt_of_le hi₂ hinv.tail_le
          rw [h_other _ (by omega) (by omega) (by omega),
            h_other _ (by omega) (by omega) (by omega)] at heq
          exact hinv.queue_inj i₁ hi₁ i₂ hi₂ heq
        vis_iff_queue := fun r ↦ by
          rw [h_other _ (by omega) (by omega) (by omega),
            h_other _ (by omega) (by omega) (by omega), hinv.vis_iff_queue r]
          constructor
          · rintro ⟨i, hi, hqi⟩
            have hin : i < n := lt_of_lt_of_le hi hinv.tail_le
            exact ⟨i, hi, by rw [h_other _ (by omega) (by omega) (by omega)]; exact hqi⟩
          · rintro ⟨i, hi, hqi⟩
            have hin : i < n := lt_of_lt_of_le hi hinv.tail_le
            rw [h_other _ (by omega) (by omega) (by omega)] at hqi
            exact ⟨i, hi, hqi⟩
        sr_le := fun r ↦ by rw [h_other _ (by omega) (by omega) (by omega)]; exact hinv.sr_le r
        sr_pos_root := fun r c hc ↦ by
          rw [h_other _ (by omega) (by omega) (by omega)] at hc
          obtain ⟨hc_lt, hc_idem, hc_sr⟩ := hinv.sr_pos_root r c hc
          exact ⟨hc_lt, hc_idem, by rw [h_other _ (by omega) (by omega) (by omega)]; exact hc_sr⟩
        curRoot_ok := fun _ ↦ by
          rw [h_other _ (by omega) (by omega) (by omega)]
          obtain ⟨hc_lt, hc_idem, hc_sr⟩ := hinv.curRoot_ok (Or.inl hh_lt)
          exact ⟨hc_lt, hc_idem, by rw [h_other _ (by omega) (by omega) (by omega)]; exact hc_sr⟩
        queue_curRoot := fun i hi1 hi2 ↦ by
          rw [h_head] at hi1
          rw [h_other (outBase + 5 * n + 2) (by omega) (by omega) (by omega)] at hi2
          have hi_n : i < n := lt_of_lt_of_le hi2 hinv.tail_le
          have hq_lt := hinv.queue_lt i hi2
          rw [h_other (outBase + 2 * n + i) (by omega) (by omega) (by omega),
            h_other (outBase + n + _) (by omega) (by omega) (by omega),
            h_other (outBase + 5 * n + 8) (by omega) (by omega) (by omega)]
          exact hinv.queue_curRoot i (by omega) hi2
        vSlice := fun _ ↦ by
          rw [h_head, h_vPtr, h_vEnd,
            h_other (outBase + 5 * n + 8) (by omega) (by omega) (by omega)]
          simp only [Nat.add_sub_cancel]
          rw [h_other (outBase + 2 * n + head) (by omega) (by omega) (by omega)]
          refine ⟨by omega, ?_, ?_, ?_⟩
          · rw [Nat.add_assoc, h_in_eq (2 * n + r₀.1) (by omega), ← Nat.add_assoc]
          · rw [Nat.add_assoc, h_in_eq (3 * n + r₀.1) (by omega), ← Nat.add_assoc]
          · rw [h_other (outBase + n + r₀.1) (by omega) (by omega) (by omega)]
            exact hinv.queue_curRoot head le_rfl hh_lt
        eSlice := fun helt' ↦ by
          rw [h_other _ (by omega) (by omega) (by omega),
            h_other _ (by omega) (by omega) (by omega)] at helt'
          exact (he_ge helt').elim
        scan_vis := fun v hv ↦ by
          rw [h_other _ (by omega) (by omega) (by omega)] at hv
          rw [h_other _ (by omega) (by omega) (by omega)]; exact hinv.scan_vis v hv
        edge_valid := fun e he ↦ by
          rw [h_other _ (by omega) (by omega) (by omega)] at he
          have he_n : e < n := lt_of_lt_of_le he (hinv.edgeCnt_le.trans hinv.tail_le)
          rw [h_other _ (by omega) (by omega) (by omega),
            h_other _ (by omega) (by omega) (by omega)]
          exact hinv.edge_valid e he
        edge_sub_H := hE_eq ▸ hinv.edge_sub_H
        edge_disj := hE_eq ▸ hinv.edge_disj
        edge_card := by
          rw [hE_eq, h_other _ (by omega) (by omega) (by omega)]; exact hinv.edge_card
        acyc := hE_eq ▸ hinv.acyc
        reach_to_sr := fun u c hc hsr_u ↦ by
          rw [hE_eq]
          rw [h_other _ (by omega) (by omega) (by omega)] at hsr_u
          exact hinv.reach_to_sr u c hc hsr_u
        edge_same_sr := bfs_edge_same_sr_congr hinv
          (h_other _ (by omega) (by omega) (by omega))
          (fun e he ↦ h_other _ (by omega) (by omega) (by omega))
          (fun e he ↦ h_other _ (by omega) (by omega) (by omega))
          (fun r hr _ ↦ h_other _ (by omega) (by omega) (by omega))
        closed_H := fun u hu j hj1 hj2 hv' ↦ by
          rw [hpop_eq] at hu
          rw [h_off_eq u.1 (by omega)] at hj1
          rw [h_other _ (by omega) (by omega) (by omega),
            h_other _ (by omega) (by omega) (by omega)] at hj2
          simp only [he_ge, false_and, ↓reduceIte] at hj2
          exact bfs_closed_H_of_old hc hp hinv he_ge h_off_eq h_edge_eq
            (fun r hr _ ↦ h_other _ (by omega) (by omega) (by omega)) hu hj1 hj2 hv' }
  · rw [bfsProgress_eq, bfsProgress_eq]
    rw [h_other _ (by omega) (by omega) (by omega), h_head,
      h_other _ (by omega) (by omega) (by omega), h_other _ (by omega) (by omega) (by omega),
      hpop_eq]
    rw [bfs_degSum_congr h_off_eq]
    omega

private theorem bfsInv_step_branch4 {n m offBase edgeBase inPartBase outBase : ℕ}
    {H F_in : SimpleGraph (Fin n)} {rootIn : Fin n → Fin n} {baseMem : ℕ → ℕ}
    (hdisj : BfsDisj n m offBase edgeBase inPartBase outBase)
    (hcsr : SymCSRAt n m H offBase edgeBase baseMem)
    (hpart : PartitionAt n inPartBase rootIn baseMem)
    (hF_reach : ∀ u v : Fin n, F_in.Reachable u v ↔ rootIn u = rootIn v)
    {st : Memory.State}
    (hinv : BfsInv n m offBase edgeBase inPartBase outBase H F_in rootIn baseMem st.mem)
    (he_ge : ¬st.mem (outBase + 5 * n + 5) < st.mem (outBase + 5 * n + 6))
    (hv_ge : ¬st.mem (outBase + 5 * n + 3) < st.mem (outBase + 5 * n + 4))
    (hh_ge : ¬st.mem (outBase + 5 * n + 1) < st.mem (outBase + 5 * n + 2))
    (hscan_lt : st.mem (outBase + 5 * n) < n) :
    BfsStepPost n m offBase edgeBase inPartBase outBase H F_in rootIn baseMem st := by
  have hc := hinv.csr hdisj hcsr
  have hp := hinv.part hdisj hpart
  set scanV := st.mem (outBase + 5 * n)
  have hne_in : inPartBase + scanV ≠ outBase + 5 * n :=
    hdisj.in_out_range (by omega) (by omega) (by omega)
  let s₀ : Fin n := ⟨scanV, hscan_lt⟩
  have hr_eq : st.mem (inPartBase + scanV) = (rootIn s₀).1 := hp.root_eq s₀
  have hr_lt : st.mem (inPartBase + scanV) < n := hr_eq ▸ (rootIn s₀).2
  set r := st.mem (inPartBase + scanV)
  by_cases hsr0 : st.mem (outBase + n + r) = 0
  · have hsr0' : st.mem (outBase + n + (rootIn s₀).1) = 0 := hr_eq ▸ hsr0
    have htail_lt : st.mem (outBase + 5 * n + 2) < n := hinv.tail_lt_of_unvisited hsr0'
    have hstep := shrunkBfsStep_branch4_unvisited (m := m) (offBase := offBase)
      (edgeBase := edgeBase) he_ge hv_ge hh_ge hscan_lt hne_in hr_lt hsr0 htail_lt
    set tail := st.mem (outBase + 5 * n + 2)
    let mem' :=
      Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update st.mem (outBase + 5 * n) (scanV + 1))
              (outBase + n + r) (r + 1))
            (outBase + 5 * n + 8) r)
          (outBase + 2 * n + tail) r)
        (outBase + 5 * n + 2) (tail + 1)
    have hst' : (Memory.spec 0).clientState st
        (shrunkBfsStep ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), ())) =
        ⟨mem', st.frontier⟩ := hstep
    dsimp only [BfsStepPost]; rw [hst']; dsimp only
    have hr_lt' : r < n := hr_lt
    have htail_lt' : tail < n := htail_lt
    have h_other : ∀ a, a ≠ outBase + 5 * n → a ≠ outBase + n + r → a ≠ outBase + 5 * n + 8 →
        a ≠ outBase + 2 * n + tail → a ≠ outBase + 5 * n + 2 → mem' a = st.mem a := by
      intro a h1 h2 h3 h4 h5
      dsimp only [mem']
      rw [Function.update_of_ne h5, Function.update_of_ne h4, Function.update_of_ne h3,
        Function.update_of_ne h2, Function.update_of_ne h1]
    have h_scan : mem' (outBase + 5 * n) = scanV + 1 := by
      dsimp only [mem']
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
    have h_sr_self : mem' (outBase + n + r) = r + 1 := by
      dsimp only [mem']
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
    have h_sr_other : ∀ x < n, x ≠ r → mem' (outBase + n + x) = st.mem (outBase + n + x) :=
      fun x hx hne ↦ h_other _ (by omega) (by omega) (by omega) (by omega) (by omega)
    have h_curRoot : mem' (outBase + 5 * n + 8) = r := by
      dsimp only [mem']
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
    have h_q_self : mem' (outBase + 2 * n + tail) = r := by
      dsimp only [mem']; rw [Function.update_of_ne (by omega), Function.update_self]
    have h_q_other : ∀ i < tail, mem' (outBase + 2 * n + i) = st.mem (outBase + 2 * n + i) :=
      fun i hi ↦ h_other _ (by omega) (by omega) (by omega) (by omega) (by omega)
    have h_tail : mem' (outBase + 5 * n + 2) = tail + 1 := by
      dsimp only [mem']; exact Function.update_self _ _ _
    have h_head : mem' (outBase + 5 * n + 1) = st.mem (outBase + 5 * n + 1) :=
      h_other _ (by omega) (by omega) (by omega) (by omega) (by omega)
    have h_vPtr : mem' (outBase + 5 * n + 3) = st.mem (outBase + 5 * n + 3) :=
      h_other _ (by omega) (by omega) (by omega) (by omega) (by omega)
    have h_vEnd : mem' (outBase + 5 * n + 4) = st.mem (outBase + 5 * n + 4) :=
      h_other _ (by omega) (by omega) (by omega) (by omega) (by omega)
    have h_ePtr : mem' (outBase + 5 * n + 5) = st.mem (outBase + 5 * n + 5) :=
      h_other _ (by omega) (by omega) (by omega) (by omega) (by omega)
    have h_eEnd : mem' (outBase + 5 * n + 6) = st.mem (outBase + 5 * n + 6) :=
      h_other _ (by omega) (by omega) (by omega) (by omega) (by omega)
    have h_edgeCnt : mem' (outBase + 5 * n + 9) = st.mem (outBase + 5 * n + 9) :=
      h_other _ (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨h_in_eq, h_off_eq, h_edge_eq⟩ := bfs_disj_mem_eq hdisj fun a ha ↦
      h_other a (ha _ (by omega) (by omega)) (ha _ (by omega) (by omega))
        (ha _ (by omega) (by omega)) (ha _ (by omega) (by omega)) (ha _ (by omega) (by omega))
    have hr_not_in_q : ∀ i < tail, st.mem (outBase + 2 * n + i) ≠ r := fun i hi heq ↦ by
      have hvis := (hinv.vis_iff_queue (rootIn s₀)).mpr ⟨i, hi, heq.trans hr_eq⟩
      exact hvis hsr0'
    have hhead_eq_tail : st.mem (outBase + 5 * n + 1) = tail := by have := hinv.head_le; omega
    have hpop_eq :
      poppedVerts n inPartBase outBase mem' = poppedVerts n inPartBase outBase st.mem := by
      ext x
      simp only [mem_poppedVerts_iff, h_head, h_vPtr, h_vEnd, h_in_eq x.1 (by omega)]
      constructor
      · rintro ⟨⟨i, hi, hqi⟩, _⟩
        have hilt : i < tail := by omega
        rw [h_q_other i hilt] at hqi
        exact ⟨⟨i, hi, hqi⟩, fun j hj1 hj2 ↦ by omega⟩
      · rintro ⟨⟨i, hi, hqi⟩, _⟩
        have hilt : i < tail := by omega
        exact ⟨⟨i, hi, by rw [h_q_other i hilt]; exact hqi⟩, fun j hj1 hj2 ↦ by omega⟩
    have hE_eq : edgeArrayGraph n (mem' (outBase + 5 * n + 9)) (outBase + 3 * n) (outBase + 4 * n)
        mem' =
        edgeArrayGraph n (st.mem (outBase + 5 * n + 9)) (outBase + 3 * n) (outBase + 4 * n)
          st.mem := by
      rw [h_edgeCnt]
      refine edgeArrayGraph_congr fun e he ↦ ?_
      have he_n : e < n := lt_of_lt_of_le he (hinv.edgeCnt_le.trans hinv.tail_le)
      exact ⟨h_other _ (by omega) (by omega) (by omega) (by omega) (by omega),
        h_other _ (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    refine ⟨rfl, ?_, ?_⟩
    · exact
        { pres := fun a ha ↦ by
            have hna : ∀ b, outBase ≤ b → b < outBase + 5 * n + 10 → a ≠ b :=
              fun _ _ _ ↦ by rcases ha with h | h <;> omega
            rw [h_other a (hna _ (by omega) (by omega)) (hna _ (by omega) (by omega))
              (hna _ (by omega) (by omega)) (hna _ (by omega) (by omega))
              (hna _ (by omega) (by omega)), hinv.pres a ha]
          scan_le := by rw [h_scan]; omega
          head_le := by rw [h_head, h_tail]; omega
          tail_le := by rw [h_tail]; omega
          vPtr_le := by rw [h_vPtr, h_vEnd]; exact hinv.vPtr_le
          vEnd_le := by rw [h_vEnd]; exact hinv.vEnd_le
          ePtr_le := by rw [h_ePtr, h_eEnd]; exact hinv.ePtr_le
          eEnd_le := by rw [h_eEnd]; exact hinv.eEnd_le
          edgeCnt_le := by rw [h_edgeCnt, h_tail]; have := hinv.edgeCnt_le; omega
          queue_lt := fun i hi ↦ by
            rw [h_tail] at hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · rw [h_q_other i hlt]; exact hinv.queue_lt i hlt
            · rw [h_q_self]; exact hr_lt
          queue_root := fun i hi ↦ by
            have hi' : i < tail + 1 := h_tail ▸ hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | rfl
            · have hfin : ∀ h, (⟨mem' (outBase + 2 * n + i), h⟩ : Fin n) =
                  ⟨st.mem (outBase + 2 * n + i), hinv.queue_lt i hlt⟩ :=
                fun _ ↦ Fin.ext (h_q_other i hlt)
              rw [hfin]; exact hinv.queue_root i hlt
            · have hfin : ∀ h, (⟨mem' (outBase + 2 * n + tail), h⟩ : Fin n) = rootIn s₀ :=
                fun _ ↦ Fin.ext (h_q_self.trans hr_eq)
              rw [hfin]; exact hp.root_idem s₀
          queue_inj := fun i₁ hi₁ i₂ hi₂ heq ↦ by
            rw [h_tail] at hi₁ hi₂
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi₁ with h1 | rfl <;>
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi₂ with h2 | rfl
            · rw [h_q_other i₁ h1, h_q_other i₂ h2] at heq
              exact hinv.queue_inj i₁ h1 i₂ h2 heq
            · rw [h_q_other i₁ h1, h_q_self] at heq; exact (hr_not_in_q i₁ h1 heq).elim
            · rw [h_q_self, h_q_other i₂ h2] at heq; exact (hr_not_in_q i₂ h2 heq.symm).elim
            · rfl
          vis_iff_queue := fun x ↦ by
            rw [h_tail]
            by_cases hx : x.1 = r
            · rw [hx, h_sr_self]
              exact ⟨fun _ ↦ ⟨tail, Nat.lt_succ_self _, h_q_self⟩, fun _ ↦ Nat.succ_ne_zero _⟩
            · rw [h_sr_other x.1 x.2 hx, hinv.vis_iff_queue x]
              constructor
              · rintro ⟨i, hi, hqi⟩
                exact ⟨i, Nat.lt_succ_of_lt hi, (h_q_other i hi).trans hqi⟩
              · rintro ⟨i, hi, hqi⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
                · exact ⟨i, hlt, (h_q_other i hlt).symm.trans hqi⟩
                · rw [h_q_self] at hqi; exact (hx hqi.symm).elim
          sr_le := fun x ↦ by
            by_cases hx : x.1 = r
            · rw [hx, h_sr_self]; omega
            · rw [h_sr_other x.1 x.2 hx]; exact hinv.sr_le x
          sr_pos_root := fun x c hc ↦ by
            by_cases hx : x.1 = r
            · rw [hx, h_sr_self] at hc
              have hceq : c = r := by omega
              subst hceq
              have hfin : (⟨r, hr_lt⟩ : Fin n) = rootIn s₀ := Fin.ext hr_eq
              exact ⟨hr_lt, by rw [hfin]; exact hp.root_idem s₀, h_sr_self⟩
            · rw [h_sr_other x.1 x.2 hx] at hc
              obtain ⟨hc_lt, hc_idem, hc_sr⟩ := hinv.sr_pos_root x c hc
              have hc_ne : c ≠ r := fun h ↦ by rw [h, hsr0] at hc_sr; omega
              exact ⟨hc_lt, hc_idem, by rw [h_sr_other c hc_lt hc_ne]; exact hc_sr⟩
          curRoot_ok := fun _ ↦ by
            rw [h_curRoot]
            have hfin : (⟨r, hr_lt⟩ : Fin n) = rootIn s₀ := Fin.ext hr_eq
            exact ⟨hr_lt, by rw [hfin]; exact hp.root_idem s₀, h_sr_self⟩
          queue_curRoot := fun i hi1 hi2 ↦ by
            rw [h_head] at hi1; rw [h_tail] at hi2; rw [h_curRoot]
            have hieq : i = tail := by omega
            subst hieq
            rw [h_q_self, h_sr_self]
          vSlice := fun hvlt' ↦ by rw [h_vPtr, h_vEnd] at hvlt'; exact (hv_ge hvlt').elim
          eSlice := fun helt' ↦ by rw [h_ePtr, h_eEnd] at helt'; exact (he_ge helt').elim
          scan_vis := fun v hv ↦ by
            rw [h_scan] at hv
            rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | heq
            · have hvis := hinv.scan_vis v hlt
              by_cases hx : (rootIn v).1 = r
              · rw [hx, h_sr_self]; exact Nat.succ_ne_zero _
              · rw [h_sr_other (rootIn v).1 (rootIn v).2 hx]; exact hvis
            · have hv_eq : v = s₀ := Fin.ext heq
              subst hv_eq
              rw [← hr_eq, h_sr_self]; exact Nat.succ_ne_zero _
          edge_valid := fun e he ↦ by
            rw [h_edgeCnt] at he
            have he_n : e < n := lt_of_lt_of_le he (hinv.edgeCnt_le.trans hinv.tail_le)
            rw [h_other _ (by omega) (by omega) (by omega) (by omega) (by omega),
              h_other _ (by omega) (by omega) (by omega) (by omega) (by omega)]
            exact hinv.edge_valid e he
          edge_sub_H := hE_eq ▸ hinv.edge_sub_H
          edge_disj := hE_eq ▸ hinv.edge_disj
          edge_card := by rw [hE_eq, h_edgeCnt]; exact hinv.edge_card
          acyc := hE_eq ▸ hinv.acyc
          reach_to_sr := fun u c hc hsr_u ↦ by
            rw [hE_eq]
            by_cases hx : (rootIn u).1 = r
            · rw [hx, h_sr_self] at hsr_u
              have hceq : c = r := by omega
              subst hceq
              have hfin : (⟨r, hc⟩ : Fin n) = rootIn s₀ := Fin.ext hr_eq
              have hF : F_in.Reachable u ⟨r, hc⟩ := (hF_reach u ⟨r, hc⟩).mpr (by
                rw [hfin, hp.root_idem s₀]; exact Fin.ext (hx.trans hr_eq))
              exact hF.mono le_sup_left
            · rw [h_sr_other (rootIn u).1 (rootIn u).2 hx] at hsr_u
              exact hinv.reach_to_sr u c hc hsr_u
          edge_same_sr := bfs_edge_same_sr_congr hinv h_edgeCnt
            (fun e he ↦ h_other _ (by omega) (by omega) (by omega) (by omega) (by omega))
            (fun e he ↦ h_other _ (by omega) (by omega) (by omega) (by omega) (by omega))
            (fun x hx hpos ↦ h_sr_other x hx (fun h ↦ hpos (h ▸ hsr0)))
          closed_H := fun u hu j hj1 hj2 hv' ↦ by
            rw [hpop_eq] at hu
            rw [h_off_eq u.1 (by omega)] at hj1
            rw [h_ePtr, h_eEnd] at hj2
            simp only [he_ge, false_and, ↓reduceIte] at hj2
            exact bfs_closed_H_of_old hc hp hinv he_ge h_off_eq h_edge_eq
              (fun x hx hpos ↦ h_sr_other x hx (fun h ↦ hpos (h ▸ hsr0))) hu hj1 hj2 hv' }
    · rw [bfsProgress_eq, bfsProgress_eq]
      rw [h_scan, h_head, h_ePtr, h_eEnd, hpop_eq]
      rw [bfs_degSum_congr h_off_eq]
      omega
  · have hstep := shrunkBfsStep_branch4_visited (m := m) (offBase := offBase)
      (edgeBase := edgeBase) he_ge hv_ge hh_ge hscan_lt hne_in hr_lt hsr0
    let mem' := Function.update st.mem (outBase + 5 * n) (scanV + 1)
    have hst' : (Memory.spec 0).clientState st
        (shrunkBfsStep ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), ())) =
        ⟨mem', st.frontier⟩ := hstep
    dsimp only [BfsStepPost]; rw [hst']; dsimp only
    have h_other : ∀ a, a ≠ outBase + 5 * n → mem' a = st.mem a :=
      fun a ha ↦ Function.update_of_ne ha _ _
    have h_scan : mem' (outBase + 5 * n) = scanV + 1 := Function.update_self _ _ _
    have h_in_eq : ∀ k < 4 * n, mem' (inPartBase + k) = st.mem (inPartBase + k) := fun k hk ↦
      h_other _ (hdisj.in_out_range hk (by omega) (by omega))
    have h_off_eq : ∀ k ≤ n, mem' (offBase + k) = st.mem (offBase + k) := fun k hk ↦
      h_other _ (hdisj.off_out_range hk (by omega) (by omega))
    have h_edge_eq : ∀ j < m, mem' (edgeBase + j) = st.mem (edgeBase + j) := fun j hj ↦
      h_other _ (hdisj.edge_out_range hj (by omega) (by omega))
    have hpop_eq :
      poppedVerts n inPartBase outBase mem' = poppedVerts n inPartBase outBase st.mem := by
      ext x
      simp only [mem_poppedVerts_iff, h_other _ (by omega : outBase + 5 * n + 1 ≠ _),
        h_other _ (by omega : outBase + 5 * n + 3 ≠ _),
        h_other _ (by omega : outBase + 5 * n + 4 ≠ _), h_in_eq x.1 (by omega)]
      constructor
      · rintro ⟨⟨i, hi, hqi⟩, _⟩
        have hin : i < n := lt_of_lt_of_le hi (hinv.head_le.trans hinv.tail_le)
        rw [h_other _ (by omega)] at hqi
        exact ⟨⟨i, hi, hqi⟩, fun j hj1 hj2 ↦ by omega⟩
      · rintro ⟨⟨i, hi, hqi⟩, _⟩
        have hin : i < n := lt_of_lt_of_le hi (hinv.head_le.trans hinv.tail_le)
        exact ⟨⟨i, hi, by rw [h_other _ (by omega)]; exact hqi⟩, fun j hj1 hj2 ↦ by omega⟩
    have hE_eq : edgeArrayGraph n (mem' (outBase + 5 * n + 9)) (outBase + 3 * n) (outBase + 4 * n)
        mem' =
        edgeArrayGraph n (st.mem (outBase + 5 * n + 9)) (outBase + 3 * n) (outBase + 4 * n)
          st.mem := by
      rw [h_other _ (by omega)]
      refine edgeArrayGraph_congr fun e he ↦ ?_
      have he_n : e < n := lt_of_lt_of_le he (hinv.edgeCnt_le.trans hinv.tail_le)
      exact ⟨h_other _ (by omega), h_other _ (by omega)⟩
    refine ⟨rfl, ?_, ?_⟩
    · exact
        { pres := fun a ha ↦ by
            rw [h_other a (by rcases ha with h | h <;> omega), hinv.pres a ha]
          scan_le := by rw [h_scan]; omega
          head_le := by rw [h_other _ (by omega), h_other _ (by omega)]; exact hinv.head_le
          tail_le := by rw [h_other _ (by omega)]; exact hinv.tail_le
          vPtr_le := by rw [h_other _ (by omega), h_other _ (by omega)]; exact hinv.vPtr_le
          vEnd_le := by rw [h_other _ (by omega)]; exact hinv.vEnd_le
          ePtr_le := by rw [h_other _ (by omega), h_other _ (by omega)]; exact hinv.ePtr_le
          eEnd_le := by rw [h_other _ (by omega)]; exact hinv.eEnd_le
          edgeCnt_le := by rw [h_other _ (by omega), h_other _ (by omega)]; exact hinv.edgeCnt_le
          queue_lt := fun i hi ↦ by
            rw [h_other _ (by omega)] at hi
            have hin : i < n := lt_of_lt_of_le hi hinv.tail_le
            rw [h_other _ (by omega)]; exact hinv.queue_lt i hi
          queue_root := fun i hi ↦ by
            have hi' : i < st.mem (outBase + 5 * n + 2) :=
              h_other (outBase + 5 * n + 2) (by omega) ▸ hi
            have hin : i < n := lt_of_lt_of_le hi' hinv.tail_le
            have hq : mem' (outBase + 2 * n + i) = st.mem (outBase + 2 * n + i) :=
              h_other _ (by omega)
            have hfin : ∀ h, (⟨mem' (outBase + 2 * n + i), h⟩ : Fin n) =
                ⟨st.mem (outBase + 2 * n + i), hinv.queue_lt i hi'⟩ := fun _ ↦ Fin.ext hq
            rw [hfin]; exact hinv.queue_root i hi'
          queue_inj := fun i₁ hi₁ i₂ hi₂ heq ↦ by
            rw [h_other _ (by omega)] at hi₁ hi₂
            have h1n : i₁ < n := lt_of_lt_of_le hi₁ hinv.tail_le
            have h2n : i₂ < n := lt_of_lt_of_le hi₂ hinv.tail_le
            rw [h_other _ (by omega), h_other _ (by omega)] at heq
            exact hinv.queue_inj i₁ hi₁ i₂ hi₂ heq
          vis_iff_queue := fun x ↦ by
            rw [h_other _ (by omega), h_other _ (by omega), hinv.vis_iff_queue x]
            constructor
            · rintro ⟨i, hi, hqi⟩
              have hin : i < n := lt_of_lt_of_le hi hinv.tail_le
              exact ⟨i, hi, by rw [h_other _ (by omega)]; exact hqi⟩
            · rintro ⟨i, hi, hqi⟩
              have hin : i < n := lt_of_lt_of_le hi hinv.tail_le
              rw [h_other _ (by omega)] at hqi
              exact ⟨i, hi, hqi⟩
          sr_le := fun x ↦ by rw [h_other _ (by omega)]; exact hinv.sr_le x
          sr_pos_root := fun x c hc ↦ by
            rw [h_other _ (by omega)] at hc
            obtain ⟨hc_lt, hc_idem, hc_sr⟩ := hinv.sr_pos_root x c hc
            exact ⟨hc_lt, hc_idem, by rw [h_other _ (by omega)]; exact hc_sr⟩
          curRoot_ok := fun h ↦ by
            rw [h_other _ (by omega), h_other _ (by omega), h_other _ (by omega),
              h_other _ (by omega), h_other _ (by omega), h_other _ (by omega)] at h
            rcases h with h | h | h
            · exact (hh_ge h).elim
            · exact (hv_ge h).elim
            · exact (he_ge h).elim
          queue_curRoot := fun i hi1 hi2 ↦ by
            rw [h_other _ (by omega)] at hi1; rw [h_other _ (by omega)] at hi2; omega
          vSlice := fun hvlt' ↦ by
            rw [h_other _ (by omega), h_other _ (by omega)] at hvlt'; exact (hv_ge hvlt').elim
          eSlice := fun helt' ↦ by
            rw [h_other _ (by omega), h_other _ (by omega)] at helt'; exact (he_ge helt').elim
          scan_vis := fun v hv ↦ by
            rw [h_scan] at hv
            rw [h_other _ (by omega)]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | heq
            · exact hinv.scan_vis v hlt
            · have hv_eq : v = s₀ := Fin.ext heq
              subst hv_eq; rw [← hr_eq]; exact hsr0
          edge_valid := fun e he ↦ by
            rw [h_other _ (by omega)] at he
            have he_n : e < n := lt_of_lt_of_le he (hinv.edgeCnt_le.trans hinv.tail_le)
            rw [h_other _ (by omega), h_other _ (by omega)]; exact hinv.edge_valid e he
          edge_sub_H := hE_eq ▸ hinv.edge_sub_H
          edge_disj := hE_eq ▸ hinv.edge_disj
          edge_card := by rw [hE_eq, h_other _ (by omega)]; exact hinv.edge_card
          acyc := hE_eq ▸ hinv.acyc
          reach_to_sr := fun u c hc hsr_u ↦ by
            rw [hE_eq]
            rw [h_other _ (by omega)] at hsr_u
            exact hinv.reach_to_sr u c hc hsr_u
          edge_same_sr := bfs_edge_same_sr_congr hinv
            (h_other _ (by omega))
            (fun e he ↦ h_other _ (by omega))
            (fun e he ↦ h_other _ (by omega))
            (fun r hr _ ↦ h_other _ (by omega))
          closed_H := fun u hu j hj1 hj2 hv' ↦ by
            rw [hpop_eq] at hu
            rw [h_off_eq u.1 (by omega)] at hj1
            rw [h_other _ (by omega), h_other _ (by omega)] at hj2
            simp only [he_ge, false_and, ↓reduceIte] at hj2
            exact bfs_closed_H_of_old hc hp hinv he_ge h_off_eq h_edge_eq
              (fun r hr _ ↦ h_other _ (by omega)) hu hj1 hj2 hv' }
    · rw [bfsProgress_eq, bfsProgress_eq]
      rw [h_scan, h_other _ (by omega), h_other _ (by omega), h_other _ (by omega), hpop_eq]
      rw [bfs_degSum_congr h_off_eq]
      omega

/-! ### Unified step lemma, termination in `3 * n + m` iterations, and main specification -/

private theorem bfsInv_step {n m offBase edgeBase inPartBase outBase : ℕ}
    {H F_in : SimpleGraph (Fin n)} {rootIn : Fin n → Fin n} {baseMem : ℕ → ℕ}
    (hdisj : BfsDisj n m offBase edgeBase inPartBase outBase)
    (hcsr : SymCSRAt n m H offBase edgeBase baseMem)
    (hpart : PartitionAt n inPartBase rootIn baseMem)
    (hF_reach : ∀ u v : Fin n, F_in.Reachable u v ↔ rootIn u = rootIn v)
    {st : Memory.State}
    (hinv : BfsInv n m offBase edgeBase inPartBase outBase H F_in rootIn baseMem st.mem)
    (hnd : ¬bfsDone n outBase st.mem) :
    BfsStepPost n m offBase edgeBase inPartBase outBase H F_in rootIn baseMem st := by
  by_cases h1 : st.mem (outBase + 5 * n + 5) < st.mem (outBase + 5 * n + 6)
  · exact bfsInv_step_branch1 hdisj hcsr hpart hF_reach hinv h1
  · by_cases h2 : st.mem (outBase + 5 * n + 3) < st.mem (outBase + 5 * n + 4)
    · exact bfsInv_step_branch2 hdisj hcsr hpart hinv h1 h2
    · by_cases h3 : st.mem (outBase + 5 * n + 1) < st.mem (outBase + 5 * n + 2)
      · exact bfsInv_step_branch3 hdisj hcsr hpart hinv h1 h2 h3
      · by_cases h4 : st.mem (outBase + 5 * n) < n
        · exact bfsInv_step_branch4 hdisj hcsr hpart hF_reach hinv h1 h2 h3 h4
        · exact (hnd ((bfsDone_iff _ _ _).mpr ⟨h1, h2, h3, h4⟩)).elim

private theorem bfs_iterate_done_stable {n m offBase edgeBase inPartBase outBase : ℕ} :
    ∀ k (st : Memory.State), bfsDone n outBase st.mem →
      (Memory.spec 0).clientState st
        (iterate shrunkBfsStep (((n, m), (offBase, edgeBase)), (inPartBase, outBase)) k ()) =
        st := by
  intro k
  induction k with
  | zero => intro st _; rfl
  | succ k ih =>
    intro st hdone
    rw [show iterate shrunkBfsStep (((n, m), (offBase, edgeBase)), (inPartBase, outBase)) (k + 1) ()
        = (shrunkBfsStep ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), ()) >>=
            iterate shrunkBfsStep (((n, m), (offBase, edgeBase)), (inPartBase, outBase)) k)
        from rfl,
      clientState_bind]
    have hd := (bfsDone_iff _ _ _).mp hdone
    have hstep := shrunkBfsStep_done (m := m) (offBase := offBase) (edgeBase := edgeBase)
      (inPartBase := inPartBase) hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
    rw [hstep]
    exact ih st hdone

private theorem bfs_iterate_terminates {n m offBase edgeBase inPartBase outBase : ℕ}
    {H F_in : SimpleGraph (Fin n)} {rootIn : Fin n → Fin n} {baseMem : ℕ → ℕ}
    (hdisj : BfsDisj n m offBase edgeBase inPartBase outBase)
    (hcsr : SymCSRAt n m H offBase edgeBase baseMem)
    (hpart : PartitionAt n inPartBase rootIn baseMem)
    (hF_reach : ∀ u v : Fin n, F_in.Reachable u v ↔ rootIn u = rootIn v) :
    ∀ k (st : Memory.State),
      BfsInv n m offBase edgeBase inPartBase outBase H F_in rootIn baseMem st.mem →
      3 * n + m ≤ bfsProgress n offBase inPartBase outBase st.mem + k →
      let t := (Memory.spec 0).clientState st
        (iterate shrunkBfsStep (((n, m), (offBase, edgeBase)), (inPartBase, outBase)) k ())
      t.frontier = st.frontier ∧
        BfsInv n m offBase edgeBase inPartBase outBase H F_in rootIn baseMem t.mem ∧
        bfsDone n outBase t.mem := by
  intro k
  induction k with
  | zero =>
    intro st hinv hle
    refine ⟨rfl, hinv, ?_⟩
    by_contra hnd
    obtain ⟨_, hinv', hprog'⟩ := bfsInv_step hdisj hcsr hpart hF_reach hinv hnd
    have hbd := hinv'.progress_le hdisj hcsr
    omega
  | succ k ih =>
    intro st hinv hle
    dsimp only
    by_cases hdone : bfsDone n outBase st.mem
    · rw [bfs_iterate_done_stable (k + 1) st hdone]
      exact ⟨rfl, hinv, hdone⟩
    · rw [show iterate shrunkBfsStep (((n, m), (offBase, edgeBase)), (inPartBase, outBase))
        (k + 1) () =
        (shrunkBfsStep ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), ()) >>=
          iterate shrunkBfsStep (((n, m), (offBase, edgeBase)), (inPartBase, outBase)) k) from rfl,
        clientState_bind]
      obtain ⟨hfr', hinv', hprog'⟩ := bfsInv_step hdisj hcsr hpart hF_reach hinv hdone
      obtain ⟨hfr'', hinv'', hdone''⟩ := ih _ hinv' (by omega)
      exact ⟨hfr''.trans hfr', hinv'', hdone''⟩

/-- End-to-end graph-theoretic specification of `shrunkBfsProg`:
given a symmetric CSR graph `H` and a bucketed partition `PartitionAt n inPartBase rootIn`
describing the connected components of an acyclic forest `F_in`, `shrunkBfsProg` preserves all
memory outside `[outBase, outBase + 5 * n + 10)` and the frontier, returns `edgeCnt ≤ n` loopless
cross edges `E_out` at `(outBase + 3 * n, outBase + 4 * n)` satisfying
`E_out ≤ H`, `Disjoint F_in.edgeSet E_out.edgeSet`, `E_out.edgeSet.ncard = edgeCnt`,
`(F_in ⊔ E_out).IsAcyclic`, and `(F_in ⊔ E_out).Reachable = (F_in ⊔ H).Reachable`, and writes an
idempotent merged root map `rootOut : Fin n → Fin n` to `outBase[0..n-1]` satisfying
`rootOut u = rootOut v ↔ (F_in ⊔ H).Reachable u v`. -/
theorem shrunkBfsProg_spec {n m offBase edgeBase inPartBase outBase : ℕ}
    {H F_in : SimpleGraph (Fin n)} {rootIn : Fin n → Fin n}
    (hF_acyc : F_in.IsAcyclic)
    (hF_reach : ∀ u v : Fin n, F_in.Reachable u v ↔ rootIn u = rootIn v)
    (hoff : offBase + n + 1 ≤ outBase ∨ outBase + 5 * n + 10 ≤ offBase)
    (hedge : edgeBase + m ≤ outBase ∨ outBase + 5 * n + 10 ≤ edgeBase)
    (hin : inPartBase + 4 * n ≤ outBase ∨ outBase + 5 * n + 10 ≤ inPartBase)
    {s : Memory.State}
    (hcsr : SymCSRAt n m H offBase edgeBase s.mem)
    (hpart : PartitionAt n inPartBase rootIn s.mem) :
    let d : BfsCtx := (((n, m), (offBase, edgeBase)), (inPartBase, outBase))
    let edgeCnt := (Memory.spec 0).clientResult s (shrunkBfsProg d)
    let t := (Memory.spec 0).clientState s (shrunkBfsProg d)
    let E_out := edgeArrayGraph n edgeCnt (outBase + 3 * n) (outBase + 4 * n) t.mem
    t.frontier = s.frontier ∧
      edgeCnt ≤ n ∧
      (∀ e < edgeCnt, t.mem (outBase + 3 * n + e) < n ∧ t.mem (outBase + 4 * n + e) < n ∧
        t.mem (outBase + 3 * n + e) ≠ t.mem (outBase + 4 * n + e)) ∧
      E_out ≤ H ∧
      Disjoint F_in.edgeSet E_out.edgeSet ∧
      E_out.edgeSet.ncard = edgeCnt ∧
      (F_in ⊔ E_out).IsAcyclic ∧
      (F_in ⊔ E_out).Reachable = (F_in ⊔ H).Reachable ∧
      (∃ rootOut : Fin n → Fin n,
        (∀ v : Fin n, rootOut (rootOut v) = rootOut v) ∧
        (∀ v : Fin n, t.mem (outBase + v.1) = (rootOut v).1) ∧
        (∀ u v : Fin n, rootOut u = rootOut v ↔ (F_in ⊔ H).Reachable u v)) ∧
      (∀ a, a < outBase ∨ outBase + 5 * n + 10 ≤ a → t.mem a = s.mem a) := by
  have hdisj := bfsDisj_of_or hoff hedge hin
  let d : BfsCtx := (((n, m), (offBase, edgeBase)), (inPartBase, outBase))
  obtain ⟨hres_st, hst_eq⟩ := shrunkBfsProg_stages d s
  dsimp only [d] at hres_st hst_eq
  set s₁ := (Memory.spec 0).clientState s (fillRange ((outBase + n, 0), n))
  set s₂ := (Memory.spec 0).clientState s₁ (fillRange ((outBase + 5 * n, 0), 10))
  set s₃ := (Memory.spec 0).clientState s₂ (iterate shrunkBfsStep d (3 * n + m) ())
  set s₄ := (Memory.spec 0).clientState s₃ (iterate writeNewRootsStep d n 0)
  obtain ⟨hfr₁, hsr0₁, hpres₁⟩ := fillRange_spec (outBase + n) 0 n s
  obtain ⟨hfr₂, hsc0₂, hpres₂⟩ := fillRange_spec (outBase + 5 * n) 0 10 s₁
  have hinv₂ : BfsInv n m offBase edgeBase inPartBase outBase H F_in rootIn s.mem s₂.mem :=
    bfsInv_init hF_acyc
      (fun a ha ↦ by
        rw [hpres₂ a (by rcases ha with h | h <;> omega),
          hpres₁ a (by rcases ha with h | h <;> omega)])
      (fun r hr ↦ by rw [hpres₂ (outBase + n + r) (Or.inl (by omega)), hsr0₁ r hr])
      hsc0₂
  have hterm :=
    bfs_iterate_terminates hdisj hcsr hpart hF_reach (3 * n + m) s₂ hinv₂ (by omega)
  change s₃.frontier = s₂.frontier ∧
      BfsInv n m offBase edgeBase inPartBase outBase H F_in rootIn s.mem s₃.mem ∧
      bfsDone n outBase s₃.mem at hterm
  obtain ⟨hfr₃, hinv₃, hdone₃⟩ := hterm
  have hd₃ := (bfsDone_iff _ _ _).mp hdone₃
  have hscan₃ : s₃.mem (outBase + 5 * n) = n := by have := hinv₃.scan_le; omega
  have hhead₃ : s₃.mem (outBase + 5 * n + 1) = s₃.mem (outBase + 5 * n + 2) := by
    have := hinv₃.head_le; omega
  have hall_vis : ∀ v : Fin n,
      0 < s₃.mem (outBase + n + (rootIn v).1) ∧ s₃.mem (outBase + n + (rootIn v).1) ≤ n :=
    fun v ↦ ⟨Nat.pos_of_ne_zero (hinv₃.scan_vis v (hscan₃.symm ▸ v.2)), hinv₃.sr_le (rootIn v)⟩
  have hpart₃ := hinv₃.part hdisj hpart
  have hcsr₃ := hinv₃.csr hdisj hcsr
  obtain ⟨hfr₄, hnr₄, hpres₄⟩ :=
    writeNewRoots_spec (m := m) (offBase := offBase) (edgeBase := edgeBase) rootIn hin
      hpart₃.root_eq hall_vis
  -- `E_out` on `s₄` agrees with `E_out` on `s₃`.
  have hedgeCnt_eq : s₄.mem (outBase + 5 * n + 9) = s₃.mem (outBase + 5 * n + 9) :=
    hpres₄ (outBase + 5 * n + 9) (Or.inr (by omega))
  have hedgeCnt_le : s₃.mem (outBase + 5 * n + 9) ≤ n := hinv₃.edgeCnt_le.trans hinv₃.tail_le
  have hE_eq : edgeArrayGraph n (s₄.mem (outBase + 5 * n + 9)) (outBase + 3 * n) (outBase + 4 * n)
      s₄.mem =
      edgeArrayGraph n (s₃.mem (outBase + 5 * n + 9)) (outBase + 3 * n) (outBase + 4 * n)
        s₃.mem := by
    rw [hedgeCnt_eq]
    exact edgeArrayGraph_congr fun e _ ↦
      ⟨hpres₄ (outBase + 3 * n + e) (Or.inr (by omega)),
        hpres₄ (outBase + 4 * n + e) (Or.inr (by omega))⟩
  -- Define the idempotent merged root map `rootOut`.
  let rootOut : Fin n → Fin n := fun v ↦
    ⟨s₃.mem (outBase + n + (rootIn v).1) - 1, by obtain ⟨h1, h2⟩ := hall_vis v; omega⟩
  have hrootOut_succ : ∀ v : Fin n, s₃.mem (outBase + n + (rootIn v).1) = (rootOut v).1 + 1 :=
    fun v ↦ by dsimp only [rootOut]; obtain ⟨h1, _⟩ := hall_vis v; omega
  have hrootOut_idem : ∀ v : Fin n, rootOut (rootOut v) = rootOut v := by
    intro v
    obtain ⟨hc_lt, hc_idem, hc_sr⟩ := hinv₃.sr_pos_root (rootIn v) (rootOut v).1 (hrootOut_succ v)
    apply Fin.ext
    dsimp only [rootOut]
    have hrv : rootIn ⟨s₃.mem (outBase + n + (rootIn v).1) - 1, hc_lt⟩ =
        ⟨s₃.mem (outBase + n + (rootIn v).1) - 1, hc_lt⟩ := hc_idem
    rw [hrv, hc_sr]
    exact Nat.add_sub_cancel _ 1
  have hall_pop : ∀ u : Fin n, u ∈ poppedVerts n inPartBase outBase s₃.mem := by
    intro u
    rw [mem_poppedVerts_iff]
    obtain ⟨i, hi, hqi⟩ :=
      (hinv₃.vis_iff_queue (rootIn u)).mp (by obtain ⟨h1, _⟩ := hall_vis u; omega)
    exact ⟨⟨i, hhead₃.symm ▸ hi, hqi.trans (hpart₃.root_eq u).symm⟩, fun j hj1 hj2 ↦ by omega⟩
  have hH_same_sr : ∀ u v : Fin n, H.Adj u v → rootOut u = rootOut v := by
    intro u v huv
    obtain ⟨j, hj1, hj2, hj3⟩ := hcsr₃.adj_mem u v huv
    have hcl := hinv₃.closed_H u (hall_pop u) j hj1
      (by simp only [hd₃.1, false_and, ↓reduceIte]; exact hj2) (by rw [hj3]; exact v.2)
    have hfv : (⟨s₃.mem (edgeBase + j), by rw [hj3]; exact v.2⟩ : Fin n) = v := Fin.ext hj3
    rw [hfv] at hcl
    exact Fin.ext (congrArg (· - 1) hcl.symm)
  have hreach_FH_root : ∀ u v : Fin n, (F_in ⊔ H).Reachable u v → rootOut u = rootOut v := by
    intro u v hr
    obtain ⟨p⟩ := hr
    induction p with
    | nil => rfl
    | @cons a b c hab _ ih =>
      rw [← ih]
      rw [sup_adj] at hab
      rcases hab with hF | hH
      · have hrt : rootIn a = rootIn b := (hF_reach a b).mp hF.reachable
        exact Fin.ext (by dsimp only [rootOut]; rw [hrt])
      · exact hH_same_sr a b hH
  have hroot_reach_FE : ∀ u v : Fin n, rootOut u = rootOut v →
      (F_in ⊔ edgeArrayGraph n (s₃.mem (outBase + 5 * n + 9)) (outBase + 3 * n) (outBase + 4 * n)
        s₃.mem).Reachable u v := by
    intro u v heq
    have h1 := hinv₃.reach_to_sr u (rootOut u).1 (rootOut u).2 (hrootOut_succ u)
    have h2 := hinv₃.reach_to_sr v (rootOut v).1 (rootOut v).2 (hrootOut_succ v)
    rw [← heq] at h2
    exact h1.trans h2.symm
  have hreach_eq : (F_in ⊔ edgeArrayGraph n (s₃.mem (outBase + 5 * n + 9)) (outBase + 3 * n)
      (outBase + 4 * n) s₃.mem).Reachable = (F_in ⊔ H).Reachable := by
    ext u v
    constructor
    · exact fun hr ↦ hr.mono (sup_le_sup_left hinv₃.edge_sub_H F_in)
    · exact fun hr ↦ hroot_reach_FE u v (hreach_FH_root u v hr)
  have hst_eq' : (Memory.spec 0).clientState s (shrunkBfsProg d) = s₄ := hst_eq
  have hres_st' : (Memory.spec 0).clientResult s (shrunkBfsProg d) =
      s₄.mem (outBase + 5 * n + 9) := hres_st
  dsimp only [d]
  rw [hres_st', hst_eq', hE_eq]
  refine ⟨hfr₄.trans (hfr₃.trans (hfr₂.trans hfr₁)), hedgeCnt_eq ▸ hedgeCnt_le, ?_,
    hinv₃.edge_sub_H, hinv₃.edge_disj, hedgeCnt_eq ▸ hinv₃.edge_card, hinv₃.acyc, hreach_eq,
    ⟨rootOut, hrootOut_idem, fun v ↦ hnr₄ v, fun u v ↦
      ⟨fun heq ↦ (hroot_reach_FE u v heq).mono (sup_le_sup_left hinv₃.edge_sub_H F_in),
        hreach_FH_root u v⟩⟩, ?_⟩
  · intro e he
    rw [hedgeCnt_eq] at he
    rw [hpres₄ (outBase + 3 * n + e) (Or.inr (by omega)),
      hpres₄ (outBase + 4 * n + e) (Or.inr (by omega))]
    exact hinv₃.edge_valid e he
  · intro a ha
    rw [hpres₄ a (by rcases ha with h | h <;> omega), hinv₃.pres a ha]

end Papers.arxiv_2401_07341

end
