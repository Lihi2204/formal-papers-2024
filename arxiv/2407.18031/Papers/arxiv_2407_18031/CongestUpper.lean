module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyla Biabani, Ami Paz, "$k$-Center
   Clustering in Distributed Models", arXiv:2407.18031v1, https://arxiv.org/abs/2407.18031v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18031.CongestUpperDefs
import Papers.arxiv_2407_18031.CongestUpperPhase1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: A $2$-Approximation in the `CONGEST` Model (`arXiv:2407.18031`)

Phase 1→2 synchronization, Phase 2 greedy Gonzalez iterations, and **Theorem 2
(`thm:congest:alg`, `main.tex:483–488`)** of Leyla Biabani and Ami Paz, *"$k$-Center Clustering in
Distributed Models"* (`arXiv:2407.18031`), proving a deterministic `2`-approximation in at most
`4 * k * G.diam + 2` rounds (`≤ 6 * k * G.diam` for `G.diam ≥ 1`) with `O(log M)`-bit messages
(`congestMsgWidth M = 3 + 4 * Nat.clog 2 (M + 2)`).

## Main results

* `Papers.«arxiv-2407.18031».theorem_congest_upper_bound`: Theorem 2 (`thm:congest:alg`).
-/

public section

namespace Papers.arxiv_2407_18031

open Cslib Cslib.Algorithms.Lean.KCenter Cslib.Distributed.LocalGraph

section CongestAlgorithm

/-- **Phase 1→2 Synchronization**: starting from `t0` where `vMin` is in `.sync` with
`countdown = knownD' = D' ≥ 1` and `inS = true`, and every other node is in `.bfs` with
`root = id vMin`, `done = true`, and `inS = false`, after `D'` rounds (at `t0 + D'`) every node
simultaneously enters `phase2Bfs 0 (2 * D')` (if `k ≥ 2`) or `.halted` (if `k ≤ 1`) with
`inS = decide (u = vMin)` and `knownD' = D'`. -/
private theorem phase_sync_spec {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (k M : ℕ) {id : V → ℕ}
    (hid : UniqueIdBound M id) {vMin : V} {t0 : ℕ}
    (hD'_pos : 1 ≤ eccentricity G vMin)
    (hfields0 : ∀ u, StateFieldsBounded M ((congestApproxBroadcast k M).state G id t0 u))
    (hvMin0 :
      ((congestApproxBroadcast k M).state G id t0 vMin).phase = .sync ∧
      ((congestApproxBroadcast k M).state G id t0 vMin).knownD' = eccentricity G vMin ∧
      ((congestApproxBroadcast k M).state G id t0 vMin).countdown = eccentricity G vMin ∧
      ((congestApproxBroadcast k M).state G id t0 vMin).inS = true)
    (hother0 : ∀ u, u ≠ vMin →
      ((congestApproxBroadcast k M).state G id t0 u).phase = .bfs ∧
      ((congestApproxBroadcast k M).state G id t0 u).inS = false ∧
      ((congestApproxBroadcast k M).state G id t0 u).root = id vMin ∧
      ((congestApproxBroadcast k M).state G id t0 u).done = true) :
    let st := (congestApproxBroadcast k M).state G id
    let D' := eccentricity G vMin
    (∀ u : V, StateFieldsBounded M (st (t0 + D') u)) ∧
    (∀ u : V, (st (t0 + D') u).knownD' = D') ∧
    (∀ u : V, (st (t0 + D') u).inS = decide (u = vMin)) ∧
    (2 ≤ k → ∀ u : V, (st (t0 + D') u).phase = .phase2Bfs 0 (2 * D') ∧
      (st (t0 + D') u).myDist = if u = vMin then 0 else M) ∧
    (k ≤ 1 → ∀ u : V, (st (t0 + D') u).phase = .halted) := by
  have : Fintype V := Fintype.ofFinite V
  let st := (congestApproxBroadcast k M).state G id
  let D' := eccentricity G vMin
  have hD'_le_M : D' ≤ M :=
    ((eccentricity_le_diam G hconn vMin).trans (Nat.le_of_lt (diam_lt_card G hconn))).trans
      (card_le_of_uniqueIdBound hid)
  -- Wave invariant for `0 ≤ s < D'`:
  have hwave : ∀ s : ℕ, s < D' →
      (∀ u, StateFieldsBounded M (st (t0 + s) u)) ∧
      (∀ u, (st (t0 + s) u).inS = decide (u = vMin)) ∧
      (∀ u, G.dist vMin u ≤ s →
        (st (t0 + s) u).phase = .sync ∧ (st (t0 + s) u).knownD' = D' ∧
        (st (t0 + s) u).countdown = D' - s) ∧
      (∀ u, s < G.dist vMin u →
        (st (t0 + s) u).phase = .bfs ∧ (st (t0 + s) u).root = id vMin ∧
        (st (t0 + s) u).done = true) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨hfields0, fun u => ?_, fun u hu => ?_, fun u hu => ?_⟩
      · dsimp only [st]
        simp only [Nat.add_zero]
        by_cases h : u = vMin
        · subst u; simp [hvMin0.2.2.2]
        · simp [h, (hother0 u h).2.1]
      · obtain rfl : vMin = u := hconn.dist_eq_zero_iff.mp (Nat.le_zero.mp hu)
        simp only [Nat.add_zero, Nat.sub_zero]
        exact ⟨hvMin0.1, hvMin0.2.1, hvMin0.2.2.1⟩
      · have huv : u ≠ vMin := by intro h; subst u; simp at hu
        simp only [Nat.add_zero]
        exact ⟨(hother0 u huv).1, (hother0 u huv).2.2.1, (hother0 u huv).2.2.2⟩
    | succ s ih =>
      intro hs
      obtain ⟨hfb, hin, hsync, hbfs⟩ := ih (by omega)
      have hstep_u : ∀ u : V,
          StateFieldsBounded M (st (t0 + (s + 1)) u) ∧
          (st (t0 + (s + 1)) u).inS = decide (u = vMin) ∧
          (G.dist vMin u ≤ s + 1 →
            (st (t0 + (s + 1)) u).phase = .sync ∧ (st (t0 + (s + 1)) u).knownD' = D' ∧
            (st (t0 + (s + 1)) u).countdown = D' - (s + 1)) ∧
          (s + 1 < G.dist vMin u →
            (st (t0 + (s + 1)) u).phase = .bfs ∧ (st (t0 + (s + 1)) u).root = id vMin ∧
            (st (t0 + (s + 1)) u).done = true) := by
        intro u
        have hmsgs := decoded_msgs_eq_of_bounded G k M id (t0 + s) u hfb
        have hrec : st (t0 + (s + 1)) u = congestRecv k M (t0 + s) (st (t0 + s) u)
            ((G.neighborFinset u).val.map fun w =>
              (congestApproxBroadcast k M).send (t0 + s) (st (t0 + s) w)) := by
          rw [← Nat.add_assoc]; rfl
        have hfu := hfb u
        by_cases hle : G.dist vMin u ≤ s
        · obtain ⟨hph, hkd, hcd⟩ := hsync u hle
          have hcd_gt : ¬ (st (t0 + s) u).countdown ≤ 1 := by omega
          have heq : st (t0 + (s + 1)) u =
              { st (t0 + s) u with countdown := (st (t0 + s) u).countdown - 1 } := by
            rw [hrec, congestRecv_of_sync hph]
            dsimp only [st] at hph hcd_gt ⊢
            simp only [hcd_gt, ↓reduceIte]
          rw [heq]
          refine ⟨⟨hfu.1, hfu.2.1, hfu.2.2.1, hfu.2.2.2.1, hfu.2.2.2.2.1,
              (Nat.sub_le _ 1).trans hfu.2.2.2.2.2.1, hfu.2.2.2.2.2.2.1,
              hfu.2.2.2.2.2.2.2.1, hfu.2.2.2.2.2.2.2.2⟩,
            hin u, fun _ => ⟨hph, hkd, by dsimp only; omega⟩, fun hgt => by omega⟩
        · by_cases heq1 : G.dist vMin u = s + 1
          · obtain ⟨hph, _, _⟩ := hbfs u (by omega)
            -- `u` has at least one neighbor `w₀` at dist `s`, and every sync neighbor has
            -- `f1 = D'`, `f2 = D' - s ≥ 2`!
            obtain ⟨w₀, hw₀_adj, hw₀_dist⟩ : ∃ w₀, G.Adj u w₀ ∧ G.dist vMin w₀ = s := by
              obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u vMin
              cases p with
              | nil => rw [SimpleGraph.dist_self] at heq1; omega
              | @cons _ w _ hadj q =>
                refine ⟨w, hadj, ?_⟩
                have hq : G.dist w vMin ≤ q.length := G.dist_le q
                have h1 : G.dist w u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
                have htri := hconn.dist_triangle (u := vMin) (v := w) (w := u)
                simp only [SimpleGraph.Walk.length_cons] at hp
                rw [SimpleGraph.dist_comm] at hp hq
                omega
            let syncMsgs :=
              ((G.neighborFinset u).val.map fun w => congestSendMsg (st (t0 + s) w)).filter
              fun m => decide (m.tag = 1 ∧ 1 ≤ m.f2)
            have hw₀_mem : congestSendMsg (st (t0 + s) w₀) ∈ syncMsgs := by
              obtain ⟨wph, wkd, wcd⟩ := hsync w₀ (by omega)
              refine Multiset.mem_filter.mpr ⟨Multiset.mem_map.mpr
                ⟨w₀, (G.mem_neighborFinset u w₀).mpr hw₀_adj, rfl⟩, ?_⟩
              simp [congestSendMsg_of_sync wph, wcd]
              omega
            have hall_sync : ∀ m ∈ syncMsgs, m.f1 = D' ∧ m.f2 = D' - s := by
              intro m hm
              rcases Multiset.mem_filter.mp hm with ⟨hmb, hmc⟩
              rcases Multiset.mem_map.mp hmb with ⟨w, _, rfl⟩
              by_cases hw : G.dist vMin w ≤ s
              · obtain ⟨wph, wkd, wcd⟩ := hsync w hw
                rw [congestSendMsg_of_sync wph, wkd, wcd]; exact ⟨rfl, rfl⟩
              · obtain ⟨wph, _, _⟩ := hbfs w (by omega)
                rw [congestSendMsg_of_bfs wph] at hmc; simp at hmc
            have hmaxCd : foldMax 0 (syncMsgs.map CongestMsg.f2) = D' - s := by
              apply le_antisymm
              · refine foldMax_le (Nat.zero_le _) fun x hx => ?_
                rcases Multiset.mem_map.mp hx with ⟨m, hm, rfl⟩
                exact (hall_sync m hm).2.le
              · have := mem_le_foldMax 0 (syncMsgs.map CongestMsg.f2)
                  (Multiset.mem_map_of_mem CongestMsg.f2 hw₀_mem)
                rw [(hall_sync _ hw₀_mem).2] at this
                exact this
            have hd'Eq : foldMax 0 (syncMsgs.map CongestMsg.f1) = D' := by
              apply le_antisymm
              · refine foldMax_le (Nat.zero_le _) fun x hx => ?_
                rcases Multiset.mem_map.mp hx with ⟨m, hm, rfl⟩
                exact (hall_sync m hm).1.le
              · have := mem_le_foldMax 0 (syncMsgs.map CongestMsg.f1)
                  (Multiset.mem_map_of_mem CongestMsg.f1 hw₀_mem)
                rw [(hall_sync _ hw₀_mem).1] at this
                exact this
            have hst_eq : st (t0 + (s + 1)) u =
                { st (t0 + s) u with
                  phase := .sync
                  knownD' := D'
                  countdown := D' - s - 1 } := by
              rw [hrec, congestRecv_of_bfs hph]
              dsimp only [st, syncMsgs] at hph hmaxCd hd'Eq ⊢
              rw [hmsgs]
              change (if 1 ≤ foldMax 0 (Multiset.map CongestMsg.f2 _) then
                if foldMax 0 (Multiset.map CongestMsg.f2 _) ≤ 1 then
                  enterPhase2 k M (foldMax 0 (Multiset.map CongestMsg.f1 _)) _
                else
                  { (congestApproxBroadcast k M).state G id (t0 + s) u with
                    phase := .sync
                    knownD' := foldMax 0 (Multiset.map CongestMsg.f1 _)
                    countdown := foldMax 0 (Multiset.map CongestMsg.f2 _) - 1 }
                else _) = _
              rw [hmaxCd, hd'Eq]
              simp only [show 1 ≤ D' - s by omega, show ¬ D' - s ≤ 1 by omega, ↓reduceIte]
            rw [hst_eq]
            refine ⟨⟨hfu.1, hfu.2.1, hfu.2.2.1, hfu.2.2.2.1, hD'_le_M, by dsimp only; omega,
                hfu.2.2.2.2.2.2.1, hfu.2.2.2.2.2.2.2.1, hfu.2.2.2.2.2.2.2.2⟩,
              hin u, fun _ => ⟨rfl, rfl, by dsimp only; omega⟩, fun hgt => by omega⟩
          · -- `s + 1 < G.dist vMin u`: every neighbor `w` has `s < G.dist vMin w`, so all
            -- neighbors are in `.bfs` with `root = id vMin` and `done = true`!
            obtain ⟨hph, hrt, hdn⟩ := hbfs u (by omega)
            have hnbr_bfs : ∀ w ∈ G.neighborFinset u,
                (st (t0 + s) w).phase = .bfs ∧ (st (t0 + s) w).root = id vMin := by
              intro w hw
              have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
              have h1 : G.dist w u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
              have htri := hconn.dist_triangle (u := vMin) (v := w) (w := u)
              have hw_gt : s < G.dist vMin w := by omega
              exact ⟨(hbfs w hw_gt).1, (hbfs w hw_gt).2.1⟩
            have hsync_nil :
                (((G.neighborFinset u).val.map fun w => congestSendMsg (st (t0 + s) w)).filter
                  fun m => decide (m.tag = 1 ∧ 1 ≤ m.f2)) = 0 := by
              rw [Multiset.filter_eq_nil]
              intro m hm
              rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
              rw [congestSendMsg_of_bfs (hnbr_bfs w hw).1]; simp
            have hbfs_all :
                (((G.neighborFinset u).val.map fun w => congestSendMsg (st (t0 + s) w)).filter
                  fun m => decide (m.tag = 0)) =
                (G.neighborFinset u).val.map fun w => congestSendMsg (st (t0 + s) w) := by
              rw [Multiset.filter_eq_self]
              intro m hm
              rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
              rw [congestSendMsg_of_bfs (hnbr_bfs w hw).1]; simp
            have hmin_ge : id vMin ≤ foldMin (st (t0 + s) u).root
                (((G.neighborFinset u).val.map fun w => congestSendMsg (st (t0 + s) w)).map
                  CongestMsg.f2) := by
              refine le_foldMin hrt.ge fun x hx => ?_
              rcases Multiset.mem_map.mp hx with ⟨m, hm, rfl⟩
              rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
              rw [congestSendMsg_of_bfs (hnbr_bfs w hw).1, (hnbr_bfs w hw).2]
            have hnot_lt : ¬ foldMin (st (t0 + s) u).root
                (((G.neighborFinset u).val.map fun w => congestSendMsg (st (t0 + s) w)).map
                  CongestMsg.f2) < (st (t0 + s) u).root := by omega
            have hst_eq : st (t0 + (s + 1)) u =
                { st (t0 + s) u with age := (st (t0 + s) u).age + 1 } := by
              rw [hrec, congestRecv_of_bfs hph]
              dsimp only [st] at hph hsync_nil hbfs_all hnot_lt hdn ⊢
              rw [hmsgs, hsync_nil]
              simp only [Multiset.map_zero, foldMax_zero,
                Nat.not_le_of_lt Nat.zero_lt_one, ↓reduceIte, hbfs_all, hnot_lt, hdn]
            rw [hst_eq]
            exact ⟨hfu, hin u, fun hle' => by omega, fun _ => ⟨hph, hrt, hdn⟩⟩
      exact ⟨fun u => (hstep_u u).1, fun u => (hstep_u u).2.1,
        fun u hu => (hstep_u u).2.2.1 hu, fun u hu => (hstep_u u).2.2.2 hu⟩
  -- Final sync step `t0 + (D' - 1) → t0 + D'`:
  obtain ⟨hfb, hin, hsync, hbfs⟩ := hwave (D' - 1) (by omega)
  have hfinal_u : ∀ u : V,
      StateFieldsBounded M (st (t0 + D') u) ∧
      (st (t0 + D') u).knownD' = D' ∧
      (st (t0 + D') u).inS = decide (u = vMin) ∧
      (2 ≤ k → (st (t0 + D') u).phase = .phase2Bfs 0 (2 * D') ∧
        (st (t0 + D') u).myDist = if u = vMin then 0 else M) ∧
      (k ≤ 1 → (st (t0 + D') u).phase = .halted) := by
    intro u
    have hD'_eq : t0 + D' = (t0 + (D' - 1)) + 1 := by omega
    have hrec : st (t0 + D') u = congestRecv k M (t0 + (D' - 1)) (st (t0 + (D' - 1)) u)
        ((G.neighborFinset u).val.map fun w =>
          (congestApproxBroadcast k M).send (t0 + (D' - 1)) (st (t0 + (D' - 1)) w)) := by
      rw [hD'_eq]; rfl
    have hfu := hfb u
    have hst_enter : st (t0 + D') u = enterPhase2 k M D' (st (t0 + (D' - 1)) u) := by
      by_cases hle : G.dist vMin u ≤ D' - 1
      · obtain ⟨hph, hkd, hcd⟩ := hsync u hle
        have hcd1 : (st (t0 + (D' - 1)) u).countdown ≤ 1 := by omega
        rw [hrec, congestRecv_of_sync hph]
        dsimp only [st] at hph hkd hcd1 ⊢
        rw [hkd]
        simp only [hcd1, ↓reduceIte]
      · have hdu : G.dist vMin u = D' := by
          have := dist_le_eccentricity G hconn vMin u; omega
        obtain ⟨hph, _, _⟩ := hbfs u (by omega)
        have hmsgs := decoded_msgs_eq_of_bounded G k M id (t0 + (D' - 1)) u hfb
        obtain ⟨w₀, hw₀_adj, hw₀_dist⟩ : ∃ w₀, G.Adj u w₀ ∧ G.dist vMin w₀ = D' - 1 := by
          obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u vMin
          cases p with
          | nil => rw [SimpleGraph.dist_self] at hdu; omega
          | @cons _ w _ hadj q =>
            refine ⟨w, hadj, ?_⟩
            have hq : G.dist w vMin ≤ q.length := G.dist_le q
            have h1 : G.dist w u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
            have htri := hconn.dist_triangle (u := vMin) (v := w) (w := u)
            simp only [SimpleGraph.Walk.length_cons] at hp
            rw [SimpleGraph.dist_comm] at hp hq
            omega
        let syncMsgs := ((G.neighborFinset u).val.map fun w =>
            congestSendMsg (st (t0 + (D' - 1)) w)).filter fun m => decide (m.tag = 1 ∧ 1 ≤ m.f2)
        have hw₀_mem : congestSendMsg (st (t0 + (D' - 1)) w₀) ∈ syncMsgs := by
          obtain ⟨wph, _, wcd⟩ := hsync w₀ (by omega)
          refine Multiset.mem_filter.mpr ⟨Multiset.mem_map.mpr
            ⟨w₀, (G.mem_neighborFinset u w₀).mpr hw₀_adj, rfl⟩, ?_⟩
          simp [congestSendMsg_of_sync wph, wcd]
          omega
        have hall_sync : ∀ m ∈ syncMsgs, m.f1 = D' ∧ m.f2 = 1 := by
          intro m hm
          rcases Multiset.mem_filter.mp hm with ⟨hmb, hmc⟩
          rcases Multiset.mem_map.mp hmb with ⟨w, _, rfl⟩
          by_cases hw : G.dist vMin w ≤ D' - 1
          · obtain ⟨wph, wkd, wcd⟩ := hsync w hw
            rw [congestSendMsg_of_sync wph, wkd, wcd]
            exact ⟨rfl, by dsimp only [D'] at hD'_pos ⊢; omega⟩
          · obtain ⟨wph, _, _⟩ := hbfs w (by omega)
            rw [congestSendMsg_of_bfs wph] at hmc; simp at hmc
        have hmaxCd : foldMax 0 (syncMsgs.map CongestMsg.f2) = 1 := by
          apply le_antisymm
          · refine foldMax_le (Nat.zero_le _) fun x hx => ?_
            rcases Multiset.mem_map.mp hx with ⟨m, hm, rfl⟩
            exact (hall_sync m hm).2.le
          · have := mem_le_foldMax 0 (syncMsgs.map CongestMsg.f2)
              (Multiset.mem_map_of_mem CongestMsg.f2 hw₀_mem)
            rw [(hall_sync _ hw₀_mem).2] at this
            exact this
        have hd'Eq : foldMax 0 (syncMsgs.map CongestMsg.f1) = D' := by
          apply le_antisymm
          · refine foldMax_le (Nat.zero_le _) fun x hx => ?_
            rcases Multiset.mem_map.mp hx with ⟨m, hm, rfl⟩
            exact (hall_sync m hm).1.le
          · have := mem_le_foldMax 0 (syncMsgs.map CongestMsg.f1)
              (Multiset.mem_map_of_mem CongestMsg.f1 hw₀_mem)
            rw [(hall_sync _ hw₀_mem).1] at this
            exact this
        rw [hrec, congestRecv_of_bfs hph]
        dsimp only [st, syncMsgs] at hph hmaxCd hd'Eq ⊢
        rw [hmsgs]
        have h1 : 1 ≤ foldMax 0 (Multiset.map CongestMsg.f2
            (Multiset.filter (fun m => decide (m.tag = 1 ∧ 1 ≤ m.f2))
              (Multiset.map (fun w => congestSendMsg
                ((congestApproxBroadcast k M).state G id (t0 + (D' - 1)) w))
                (G.neighborFinset u).val))) := by rw [hmaxCd]
        have h2 : foldMax 0 (Multiset.map CongestMsg.f2
            (Multiset.filter (fun m => decide (m.tag = 1 ∧ 1 ≤ m.f2))
              (Multiset.map (fun w => congestSendMsg
                ((congestApproxBroadcast k M).state G id (t0 + (D' - 1)) w))
                (G.neighborFinset u).val))) ≤ 1 := by rw [hmaxCd]
        simp only [h1, h2, ↓reduceIte, hd'Eq]
    by_cases hk2 : 2 ≤ k
    · have hst_pos : st (t0 + D') u =
          { st (t0 + (D' - 1)) u with
            knownD' := D'
            countdown := 0
            myDist := if u = vMin then 0 else M
            phase := .phase2Bfs 0 (2 * D') } := by
        rw [hst_enter, enterPhase2_of_two_le hk2]
        simp only [hin u]
        by_cases h : u = vMin <;> simp [h]
      rw [hst_pos]
      refine ⟨⟨hfu.1, hfu.2.1, hfu.2.2.1, hfu.2.2.2.1, hD'_le_M, Nat.zero_le _,
          by dsimp only; split_ifs <;> omega, hfu.2.2.2.2.2.2.2.1, hfu.2.2.2.2.2.2.2.2⟩,
        rfl, hin u, fun _ => ⟨rfl, rfl⟩, fun h1 => by omega⟩
    · have hst_neg : st (t0 + D') u =
          { st (t0 + (D' - 1)) u with
            knownD' := D'
            countdown := 0
            phase := .halted } := by
        rw [hst_enter, enterPhase2_of_lt_two hk2]
      rw [hst_neg]
      exact ⟨⟨hfu.1, hfu.2.1, hfu.2.2.1, hfu.2.2.2.1, hD'_le_M, Nat.zero_le _,
          hfu.2.2.2.2.2.2.1, hfu.2.2.2.2.2.2.2.1, hfu.2.2.2.2.2.2.2.2⟩,
        rfl, hin u, fun h2 => absurd h2 hk2, fun _ => rfl⟩
  exact ⟨fun u => (hfinal_u u).1, fun u => (hfinal_u u).2.1, fun u => (hfinal_u u).2.2.1,
    fun h2 u => (hfinal_u u).2.2.2.1 h2, fun h1 u => (hfinal_u u).2.2.2.2 h1⟩

/-- **Phase 2A (Multi-source BFS)**: Running `2 * D'` rounds from `t` where every vertex is in
`phase2Bfs iter (2 * D')` with `myDist u = if u ∈ S then 0 else M` (`S` nonempty, `1 ≤ D'`,
`G.diam ≤ 2 * D'`) computes the exact `centerDist G.dist S u` at every vertex and transitions all
vertices simultaneously to `phase2Max iter (2 * D')` with `bestDist = centerDist G.dist S u` and
`bestId = id u`. -/
private theorem phase2_bfs_spec {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (k M : ℕ) {id : V → ℕ}
    (hid : UniqueIdBound M id) {D' iter t : ℕ} (hD'_pos : 1 ≤ D') (hdiam : G.diam ≤ 2 * D')
    {S : Finset V} (hS : S.Nonempty)
    (hfields0 : ∀ u, StateFieldsBounded M ((congestApproxBroadcast k M).state G id t u))
    (hinit : ∀ u,
      ((congestApproxBroadcast k M).state G id t u).phase = .phase2Bfs iter (2 * D') ∧
      ((congestApproxBroadcast k M).state G id t u).knownD' = D' ∧
      ((congestApproxBroadcast k M).state G id t u).inS = decide (u ∈ S) ∧
      ((congestApproxBroadcast k M).state G id t u).myDist = if u ∈ S then 0 else M) :
    let st := (congestApproxBroadcast k M).state G id
    (∀ u, StateFieldsBounded M (st (t + 2 * D') u)) ∧
    (∀ u, (st (t + 2 * D') u).phase = .phase2Max iter (2 * D')) ∧
    (∀ u, (st (t + 2 * D') u).knownD' = D') ∧
    (∀ u, (st (t + 2 * D') u).inS = decide (u ∈ S)) ∧
    (∀ u, ((st (t + 2 * D') u).bestDist : WithTop ℕ) = centerDist G.dist S u) ∧
    (∀ u, (st (t + 2 * D') u).bestId = id u) := by
  have : Fintype V := Fintype.ofFinite V
  let st := (congestApproxBroadcast k M).state G id
  have hcardM : Fintype.card V ≤ M := card_le_of_uniqueIdBound hid
  have hdiamM : G.diam < M := (diam_lt_card G hconn).trans_le hcardM
  have hne_top : ∀ u, centerDist G.dist S u ≠ ⊤ := fun u => by
    obtain ⟨c, hc⟩ := hS
    exact ne_top_of_le_ne_top WithTop.coe_ne_top (centerDist_le_of_mem hc)
  let distS : V → ℕ := fun u => (centerDist G.dist S u).untop (hne_top u)
  have hdistS_coe : ∀ u, (distS u : WithTop ℕ) = centerDist G.dist S u := fun u =>
    WithTop.coe_untop _ (hne_top u)
  have hdistS_le_diam : ∀ u, distS u ≤ G.diam := by
    intro u
    obtain ⟨c, hc⟩ := hS
    have hle : centerDist G.dist S u ≤ (G.dist u c : WithTop ℕ) := centerDist_le_of_mem hc
    rw [← hdistS_coe u] at hle
    exact (WithTop.coe_le_coe.mp hle).trans (dist_le_diam_of_connected G hconn u c)
  have hdistS_zero_iff : ∀ u, distS u = 0 ↔ u ∈ S := by
    intro u
    constructor
    · intro h0
      have hle : centerDist G.dist S u ≤ ((0 : ℕ) : WithTop ℕ) := by
        rw [← hdistS_coe u, h0]
      obtain ⟨c, hc, huc⟩ := centerDist_le_coe_iff.mp hle
      have : u = c := hconn.dist_eq_zero_iff.mp (Nat.le_zero.mp huc)
      exact this ▸ hc
    · intro hu
      have hle : centerDist G.dist S u ≤ ((0 : ℕ) : WithTop ℕ) :=
        centerDist_le_coe_iff.mpr ⟨u, hu, by simp⟩
      rw [← hdistS_coe u] at hle
      exact Nat.le_zero.mp (WithTop.coe_le_coe.mp hle)
  have hdistS_adj : ∀ u w, G.Adj u w → distS u ≤ distS w + 1 := by
    intro u w hadj
    have hle : centerDist G.dist S w ≤ WithTop.some (distS w) := (hdistS_coe w).ge
    obtain ⟨c, hc, hwc⟩ := centerDist_le_coe_iff.mp hle
    have htri : G.dist u c ≤ G.dist u w + G.dist w c := hconn.dist_triangle
    have h1 : G.dist u w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    have hwc' : G.dist w c ≤ distS w := by exact_mod_cast hwc
    have hcu : centerDist G.dist S u ≤ WithTop.some (distS w + 1) :=
      centerDist_le_coe_iff.mpr ⟨c, hc, by omega⟩
    rw [← hdistS_coe u] at hcu
    exact WithTop.coe_le_coe.mp hcu
  have hdistS_pred : ∀ u, 1 ≤ distS u → ∃ w, G.Adj u w ∧ distS w + 1 = distS u := by
    intro u hpos
    have hle : centerDist G.dist S u ≤ WithTop.some (distS u) := (hdistS_coe u).ge
    obtain ⟨c, hc, huc⟩ := centerDist_le_coe_iff.mp hle
    have huc' : G.dist u c ≤ distS u := by exact_mod_cast huc
    have huc_eq : G.dist u c = distS u := by
      have hge : centerDist G.dist S u ≤ WithTop.some (G.dist u c) := centerDist_le_of_mem hc
      rw [← hdistS_coe u] at hge
      have hge' : distS u ≤ G.dist u c := WithTop.coe_le_coe.mp hge
      omega
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u c
    cases p with
    | nil => rw [SimpleGraph.dist_self] at huc_eq; omega
    | @cons _ w _ hadj q =>
      refine ⟨w, hadj, ?_⟩
      have hq : G.dist w c ≤ q.length := G.dist_le q
      have hwc : distS w ≤ G.dist w c := by
        have h := centerDist_le_of_mem (d := G.dist) (v := w) hc
        rw [← hdistS_coe w] at h
        exact WithTop.coe_le_coe.mp h
      have hup := hdistS_adj u w hadj
      simp only [SimpleGraph.Walk.length_cons] at hp
      omega
  -- Inductive step over `0 ≤ s < 2 * D'`: `myDist u = if distS u ≤ s then distS u else M`!
  have hstep : ∀ s : ℕ, s < 2 * D' →
      (∀ u, StateFieldsBounded M (st (t + s) u)) ∧
      (∀ u, (st (t + s) u).phase = .phase2Bfs iter (2 * D' - s)) ∧
      (∀ u, (st (t + s) u).knownD' = D') ∧
      (∀ u, (st (t + s) u).inS = decide (u ∈ S)) ∧
      (∀ u, (st (t + s) u).myDist = if distS u ≤ s then distS u else M) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨hfields0, fun u => (hinit u).1, fun u => (hinit u).2.1, fun u => (hinit u).2.2.1,
        fun u => ?_⟩
      dsimp only [st]
      simp only [Nat.add_zero]
      rw [(hinit u).2.2.2]
      by_cases hu : u ∈ S
      · have h0 : distS u = 0 := (hdistS_zero_iff u).mpr hu
        simp [hu, h0]
      · have hpos : ¬ distS u ≤ 0 := fun h => hu ((hdistS_zero_iff u).mp (Nat.le_zero.mp h))
        simp [hu, hpos]
    | succ s ih =>
      intro hs
      obtain ⟨hfb, hph, hkd, hin, hmd⟩ := ih (by omega)
      have hall_step : ∀ u : V,
          StateFieldsBounded M (st (t + (s + 1)) u) ∧
          (st (t + (s + 1)) u).phase = .phase2Bfs iter (2 * D' - (s + 1)) ∧
          (st (t + (s + 1)) u).knownD' = D' ∧
          (st (t + (s + 1)) u).inS = decide (u ∈ S) ∧
          (st (t + (s + 1)) u).myDist = if distS u ≤ s + 1 then distS u else M := by
        intro u
        have hmsgs := decoded_msgs_eq_of_bounded G k M id (t + s) u hfb
        have hrec : st (t + (s + 1)) u = congestRecv k M (t + s) (st (t + s) u)
            ((G.neighborFinset u).val.map fun w =>
              (congestApproxBroadcast k M).send (t + s) (st (t + s) w)) := by
          rw [← Nat.add_assoc]; rfl
        have hbfs2_all :
            (((G.neighborFinset u).val.map fun w => congestSendMsg (st (t + s) w)).filter
              fun m => decide (m.tag = 2)) =
            (G.neighborFinset u).val.map fun w => congestSendMsg (st (t + s) w) := by
          rw [Multiset.filter_eq_self]
          intro m hm
          rcases Multiset.mem_map.mp hm with ⟨w, _, rfl⟩
          rw [congestSendMsg_of_phase2Bfs (hph w)]; simp
        let newDist := foldMin (st (t + s) u).myDist
          (((G.neighborFinset u).val.map fun w => congestSendMsg (st (t + s) w)).map
            fun m => min M (m.f1 + 1))
        have hnewDist_eq : newDist = if distS u ≤ s + 1 then distS u else M := by
          have hge_dist : (if distS u ≤ s + 1 then distS u else M) ≤ newDist := by
            refine le_foldMin ?_ fun x hx => ?_
            · rw [hmd u]
              split_ifs <;> have := hdistS_le_diam u <;> omega
            · rcases Multiset.mem_map.mp hx with ⟨m, hm, rfl⟩
              rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
              rw [congestSendMsg_of_phase2Bfs (hph w)]
              dsimp only
              rw [hmd w]
              have hadj := hdistS_adj u w ((G.mem_neighborFinset u w).mp hw)
              have hdu_d := hdistS_le_diam u
              have hdw_d := hdistS_le_diam w
              split_ifs <;> omega
          have hle_dist : newDist ≤ if distS u ≤ s + 1 then distS u else M := by
            by_cases h1 : distS u ≤ s
            · have h1' : distS u ≤ s + 1 := by omega
              calc newDist ≤ (st (t + s) u).myDist := foldMin_le_init _ _
                _ = distS u := by rw [hmd u]; simp only [h1, ↓reduceIte]
                _ = _ := by simp only [h1', ↓reduceIte]
            · by_cases h2 : distS u = s + 1
              · obtain ⟨w, hw_adj, hw_d⟩ := hdistS_pred u (by omega)
                have hmem : min M ((st (t + s) w).myDist + 1) ∈
                    (((G.neighborFinset u).val.map fun w' => congestSendMsg (st (t + s) w')).map
                      fun m => min M (m.f1 + 1)) := by
                  refine Multiset.mem_map.mpr ⟨congestSendMsg (st (t + s) w),
                    Multiset.mem_map.mpr ⟨w, (G.mem_neighborFinset u w).mpr hw_adj, rfl⟩, ?_⟩
                  rw [congestSendMsg_of_phase2Bfs (hph w)]
                have hle := foldMin_le_mem (st (t + s) u).myDist _ hmem
                have hws : distS w ≤ s := by omega
                have hu1 : distS u ≤ s + 1 := by omega
                rw [hmd w] at hle
                simp only [hws, ↓reduceIte] at hle
                have hle_M := hdistS_le_diam u
                simp only [hu1, ↓reduceIte]
                omega
              · have hgt : ¬ distS u ≤ s + 1 := by omega
                simp only [hgt, ↓reduceIte]
                calc newDist ≤ (st (t + s) u).myDist := foldMin_le_init _ _
                  _ = M := by rw [hmd u]; simp only [h1, ↓reduceIte]
          exact le_antisymm hle_dist hge_dist
        have hst_eq : st (t + (s + 1)) u =
            { st (t + s) u with phase := .phase2Bfs iter (2 * D' - s - 1), myDist := newDist } := by
          rw [hrec, congestRecv_of_phase2Bfs (hph u)]
          dsimp only [st] at hbfs2_all ⊢
          rw [hmsgs, hbfs2_all]
          have hgt1 : ¬ 2 * D' - s ≤ 1 := by omega
          simp only [hgt1, ↓reduceIte]
          rfl
        have hfu := hfb u
        rw [hst_eq]
        refine ⟨⟨hfu.1, hfu.2.1, hfu.2.2.1, hfu.2.2.2.1, hfu.2.2.2.2.1, hfu.2.2.2.2.2.1,
            by dsimp only; rw [hnewDist_eq]; have := hdistS_le_diam u; split_ifs <;> omega,
            hfu.2.2.2.2.2.2.2.1, hfu.2.2.2.2.2.2.2.2⟩,
          by simp [show 2 * D' - s - 1 = 2 * D' - (s + 1) by omega],
          hkd u, hin u, hnewDist_eq⟩
      exact ⟨fun u => (hall_step u).1, fun u => (hall_step u).2.1, fun u => (hall_step u).2.2.1,
        fun u => (hall_step u).2.2.2.1, fun u => (hall_step u).2.2.2.2⟩
  -- Final step `t + (2 * D' - 1) → t + 2 * D'`:
  obtain ⟨hfb, hph, hkd, hin, hmd⟩ := hstep (2 * D' - 1) (by omega)
  have hall_final : ∀ u : V,
      StateFieldsBounded M (st (t + 2 * D') u) ∧
      (st (t + 2 * D') u).phase = .phase2Max iter (2 * D') ∧
      (st (t + 2 * D') u).knownD' = D' ∧
      (st (t + 2 * D') u).inS = decide (u ∈ S) ∧
      ((st (t + 2 * D') u).bestDist : WithTop ℕ) = centerDist G.dist S u ∧
      (st (t + 2 * D') u).bestId = id u := by
    intro u
    have hteq : t + 2 * D' = (t + (2 * D' - 1)) + 1 := by omega
    have hrec : st (t + 2 * D') u = congestRecv k M (t + (2 * D' - 1)) (st (t + (2 * D' - 1)) u)
        ((G.neighborFinset u).val.map fun w =>
          (congestApproxBroadcast k M).send (t + (2 * D' - 1)) (st (t + (2 * D' - 1)) w)) := by
      rw [hteq]; rfl
    have hmsgs := decoded_msgs_eq_of_bounded G k M id (t + (2 * D' - 1)) u hfb
    have hbfs2_all :
        (((G.neighborFinset u).val.map fun w => congestSendMsg (st (t + (2 * D' - 1)) w)).filter
          fun m => decide (m.tag = 2)) =
        (G.neighborFinset u).val.map fun w => congestSendMsg (st (t + (2 * D' - 1)) w) := by
      rw [Multiset.filter_eq_self]
      intro m hm
      rcases Multiset.mem_map.mp hm with ⟨w, _, rfl⟩
      rw [congestSendMsg_of_phase2Bfs (hph w)]; simp
    let newDist := foldMin (st (t + (2 * D' - 1)) u).myDist
      (((G.neighborFinset u).val.map fun w => congestSendMsg (st (t + (2 * D' - 1)) w)).map
        fun m => min M (m.f1 + 1))
    have hnewDist_eq : newDist = distS u := by
      have hdu_le : distS u ≤ 2 * D' := (hdistS_le_diam u).trans hdiam
      have hge : distS u ≤ newDist := by
        refine le_foldMin ?_ fun x hx => ?_
        · rw [hmd u]; split_ifs <;> have := hdistS_le_diam u <;> omega
        · rcases Multiset.mem_map.mp hx with ⟨m, hm, rfl⟩
          rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
          rw [congestSendMsg_of_phase2Bfs (hph w)]; dsimp only; rw [hmd w]
          have hadj := hdistS_adj u w ((G.mem_neighborFinset u w).mp hw)
          have hdu_d := hdistS_le_diam u
          have hdw_d := hdistS_le_diam w
          split_ifs <;> omega
      have hle : newDist ≤ distS u := by
        by_cases h1 : distS u ≤ 2 * D' - 1
        · calc newDist ≤ (st (t + (2 * D' - 1)) u).myDist := foldMin_le_init _ _
            _ = distS u := by rw [hmd u]; simp only [h1, ↓reduceIte]
        · obtain ⟨w, hw_adj, hw_d⟩ := hdistS_pred u (by omega)
          have hmem : min M ((st (t + (2 * D' - 1)) w).myDist + 1) ∈
              (((G.neighborFinset u).val.map fun w' =>
                  congestSendMsg (st (t + (2 * D' - 1)) w')).map
                fun m => min M (m.f1 + 1)) := by
            refine Multiset.mem_map.mpr ⟨congestSendMsg (st (t + (2 * D' - 1)) w),
              Multiset.mem_map.mpr ⟨w, (G.mem_neighborFinset u w).mpr hw_adj, rfl⟩, ?_⟩
            rw [congestSendMsg_of_phase2Bfs (hph w)]
          have hle1 := foldMin_le_mem (st (t + (2 * D' - 1)) u).myDist _ hmem
          have hws : distS w ≤ 2 * D' - 1 := by omega
          rw [hmd w] at hle1
          simp only [hws, ↓reduceIte] at hle1
          have := hdistS_le_diam u
          omega
      exact le_antisymm hle hge
    have hst_eq : st (t + 2 * D') u =
        { st (t + (2 * D' - 1)) u with
          phase := .phase2Max iter (2 * D')
          myDist := newDist
          bestDist := newDist
          bestId := (st (t + (2 * D' - 1)) u).myId } := by
      rw [hrec, congestRecv_of_phase2Bfs (hph u)]
      dsimp only [st] at hbfs2_all hph hkd ⊢
      rw [hmsgs, hbfs2_all]
      have hle1 : 2 * D' - (2 * D' - 1) ≤ 1 := by omega
      simp only [hle1, ↓reduceIte, hkd u]
      rfl
    have hfu := hfb u
    have hduM : distS u ≤ M := (hdistS_le_diam u).trans hdiamM.le
    rw [hst_eq]
    refine ⟨⟨hfu.1, hfu.2.1, hfu.2.2.1, hfu.2.2.2.1, hfu.2.2.2.2.1, hfu.2.2.2.2.2.1,
        hnewDist_eq ▸ hduM, hnewDist_eq ▸ hduM, hfu.1⟩,
      rfl, hkd u, hin u, by rw [hnewDist_eq, hdistS_coe u], congestApprox_myId G k M id _ u⟩
  exact ⟨fun u => (hall_final u).1, fun u => (hall_final u).2.1, fun u => (hall_final u).2.2.1,
    fun u => (hall_final u).2.2.2.1, fun u => (hall_final u).2.2.2.2.1,
    fun u => (hall_final u).2.2.2.2.2⟩

/-- **Phase 2B (Global `(maxDist, minId)` flooding)**: Running `2 * D'` rounds from `t` where every
vertex is in `phase2Max iter (2 * D')` with `(bestDist, bestId) = (distS u, id u)` elects the unique
vertex `vStar` maximizing `centerDist G.dist S` (breaking ties by minimum ID), updates `S` to
`insert vStar S`, and transitions all nodes simultaneously to `phase2Bfs (iter + 1) (2 * D')` (if
`iter + 2 < k`) or `.halted` (if `iter + 2 ≥ k`). -/
private theorem phase2_max_spec {V : Type*} [Finite V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (k M : ℕ) {id : V → ℕ}
    (hid : UniqueIdBound M id) {D' iter t : ℕ} (hD'_pos : 1 ≤ D') (hdiam : G.diam ≤ 2 * D')
    {S : Finset V} (hS : S.Nonempty)
    (hfields0 : ∀ u, StateFieldsBounded M ((congestApproxBroadcast k M).state G id t u))
    (hinit : ∀ u,
      ((congestApproxBroadcast k M).state G id t u).phase = .phase2Max iter (2 * D') ∧
      ((congestApproxBroadcast k M).state G id t u).knownD' = D' ∧
      ((congestApproxBroadcast k M).state G id t u).inS = decide (u ∈ S) ∧
      (((congestApproxBroadcast k M).state G id t u).bestDist : WithTop ℕ) =
        centerDist G.dist S u ∧
      ((congestApproxBroadcast k M).state G id t u).bestId = id u) :
    let st := (congestApproxBroadcast k M).state G id
    ∃ vStar : V,
      (∀ u : V, centerDist G.dist S u ≤ centerDist G.dist S vStar) ∧
      (∀ u, StateFieldsBounded M (st (t + 2 * D') u)) ∧
      (∀ u, (st (t + 2 * D') u).knownD' = D') ∧
      (∀ u, (st (t + 2 * D') u).inS = decide (u ∈ insert vStar S)) ∧
      (iter + 2 < k → ∀ u, (st (t + 2 * D') u).phase = .phase2Bfs (iter + 1) (2 * D') ∧
        (st (t + 2 * D') u).myDist = if u ∈ insert vStar S then 0 else M) ∧
      (¬ iter + 2 < k → ∀ u, (st (t + 2 * D') u).phase = .halted) := by
  have : Fintype V := Fintype.ofFinite V
  let st := (congestApproxBroadcast k M).state G id
  have hne_top : ∀ u, centerDist G.dist S u ≠ ⊤ := fun u => by
    obtain ⟨c, hc⟩ := hS
    exact ne_top_of_le_ne_top WithTop.coe_ne_top (centerDist_le_of_mem hc)
  let distS : V → ℕ := fun u => (centerDist G.dist S u).untop (hne_top u)
  have hdistS_coe : ∀ u, (distS u : WithTop ℕ) = centerDist G.dist S u := fun u =>
    WithTop.coe_untop _ (hne_top u)
  have hbest0 : ∀ u, ((st t u).bestDist, (st t u).bestId) = (distS u, id u) := fun u => by
    ext
    · exact WithTop.coe_injective ((hinit u).2.2.2.1.trans (hdistS_coe u).symm)
    · exact (hinit u).2.2.2.2
  -- Existence of the global best vertex `vStar` under `bestLe`:
  have hex_best : ∃ vStar : V, ∀ w : V, bestLe (distS w, id w) (distS vStar, id vStar) := by
    let maxD := (Finset.univ.image distS).max' (Finset.univ_nonempty.image _)
    let argMax := Finset.univ.filter fun w => distS w = maxD
    have harg_ne : argMax.Nonempty := by
      have hmem : maxD ∈ Finset.univ.image distS := Finset.max'_mem _ _
      rcases Finset.mem_image.mp hmem with ⟨w, _, hw⟩
      exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
    obtain ⟨vStar, hv_mem, hv_min⟩ := Finset.exists_min_image argMax id harg_ne
    have hv_d : distS vStar = maxD := (Finset.mem_filter.mp hv_mem).2
    refine ⟨vStar, fun w => ?_⟩
    have hw_le : distS w ≤ maxD :=
      Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))
    rcases Nat.lt_or_eq_of_le hw_le with hlt | heq
    · exact Or.inl (hv_d ▸ hlt)
    · exact Or.inr ⟨heq.trans hv_d.symm, hv_min w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, heq⟩)⟩
  obtain ⟨vStar, hvStar⟩ := hex_best
  -- Wave invariant over `0 ≤ s < 2 * D'`: at round `t + s`, every vertex `u` has
  -- `bestLe (distS w, id w) (bestDist, bestId)` for all `w` within distance `s`, and
  -- `(bestDist, bestId)` is ALWAYS `bestLe (distS vStar, id vStar)` (in fact `(distS z, id z)` for
  -- some `z : V`).
  have hwave : ∀ s : ℕ, s < 2 * D' →
      (∀ u, StateFieldsBounded M (st (t + s) u)) ∧
      (∀ u, (st (t + s) u).phase = .phase2Max iter (2 * D' - s)) ∧
      (∀ u, (st (t + s) u).knownD' = D') ∧
      (∀ u, (st (t + s) u).inS = decide (u ∈ S)) ∧
      (∀ u, bestLe ((st (t + s) u).bestDist, (st (t + s) u).bestId) (distS vStar, id vStar)) ∧
      (∀ u w, G.dist u w ≤ s →
        bestLe (distS w, id w) ((st (t + s) u).bestDist, (st (t + s) u).bestId)) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨hfields0, fun u => (hinit u).1, fun u => (hinit u).2.1, fun u => (hinit u).2.2.1,
        fun u => by simp only [Nat.add_zero]; rw [hbest0 u]; exact hvStar u, fun u w huw => ?_⟩
      have : u = w := hconn.dist_eq_zero_iff.mp (Nat.le_zero.mp huw)
      subst this
      simp only [Nat.add_zero]
      rw [hbest0 u]
      exact bestLe_refl _
    | succ s ih =>
      intro hs
      obtain ⟨hfb, hph, hkd, hin, hub, hlb⟩ := ih (by omega)
      have hstep_u : ∀ u : V,
          StateFieldsBounded M (st (t + (s + 1)) u) ∧
          (st (t + (s + 1)) u).phase = .phase2Max iter (2 * D' - (s + 1)) ∧
          (st (t + (s + 1)) u).knownD' = D' ∧
          (st (t + (s + 1)) u).inS = decide (u ∈ S) ∧
          bestLe ((st (t + (s + 1)) u).bestDist, (st (t + (s + 1)) u).bestId)
            (distS vStar, id vStar) ∧
          (∀ w, G.dist u w ≤ s + 1 →
            bestLe (distS w, id w)
              ((st (t + (s + 1)) u).bestDist, (st (t + (s + 1)) u).bestId)) := by
        intro u
        have hmsgs := decoded_msgs_eq_of_bounded G k M id (t + s) u hfb
        have hrec : st (t + (s + 1)) u = congestRecv k M (t + s) (st (t + s) u)
            ((G.neighborFinset u).val.map fun w =>
              (congestApproxBroadcast k M).send (t + s) (st (t + s) w)) := by
          rw [← Nat.add_assoc]; rfl
        have hmax_all :
            (((G.neighborFinset u).val.map fun w => congestSendMsg (st (t + s) w)).filter
              fun m => decide (m.tag = 3)) =
            (G.neighborFinset u).val.map fun w => congestSendMsg (st (t + s) w) := by
          rw [Multiset.filter_eq_self]
          intro m hm
          rcases Multiset.mem_map.mp hm with ⟨w, _, rfl⟩
          rw [congestSendMsg_of_phase2Max (hph w)]; simp
        let best := foldBest ((st (t + s) u).bestDist, (st (t + s) u).bestId)
          (((G.neighborFinset u).val.map fun w => congestSendMsg (st (t + s) w)).map
            fun m => (m.f1, m.f2))
        have hst_eq : st (t + (s + 1)) u =
            { st (t + s) u with
              phase := .phase2Max iter (2 * D' - s - 1)
              bestDist := best.1
              bestId := best.2 } := by
          rw [hrec, congestRecv_of_phase2Max (hph u)]
          dsimp only [st] at hmax_all ⊢
          rw [hmsgs, hmax_all]
          have hgt1 : ¬ 2 * D' - s ≤ 1 := by omega
          simp only [hgt1, ↓reduceIte]
          rfl
        have hbest_bd : best.1 ≤ M ∧ best.2 ≤ M := by
          have hmem_or := foldBest_mem_or_eq ((st (t + s) u).bestDist, (st (t + s) u).bestId)
            (((G.neighborFinset u).val.map fun w => congestSendMsg (st (t + s) w)).map
              fun m => (m.f1, m.f2))
          rcases hmem_or with h | h
          · change (foldBest _ _).1 ≤ M ∧ (foldBest _ _).2 ≤ M
            rw [h]
            exact ⟨(hfb u).2.2.2.2.2.2.2.1, (hfb u).2.2.2.2.2.2.2.2⟩
          · rcases Multiset.mem_map.mp h with ⟨m, hm, hm_eq⟩
            rcases Multiset.mem_map.mp hm with ⟨w, _, rfl⟩
            have hphw : (st (t + s) w).phase = .phase2Max iter (2 * D' - s) := hph w
            have hsend : (congestSendMsg (st (t + s) w)).f1 = (st (t + s) w).bestDist ∧
                (congestSendMsg (st (t + s) w)).f2 = (st (t + s) w).bestId := by
              rw [congestSendMsg_of_phase2Max hphw]; exact ⟨rfl, rfl⟩
            change (foldBest _ _).1 ≤ M ∧ (foldBest _ _).2 ≤ M
            rw [← hm_eq, hsend.1, hsend.2]
            exact ⟨(hfb w).2.2.2.2.2.2.2.1, (hfb w).2.2.2.2.2.2.2.2⟩
        have hbest_ub : bestLe best (distS vStar, id vStar) := by
          refine foldBest_le_of_forall (hub u) fun x hx => ?_
          rcases Multiset.mem_map.mp hx with ⟨m, hm, rfl⟩
          rcases Multiset.mem_map.mp hm with ⟨w, _, rfl⟩
          rw [congestSendMsg_of_phase2Max (hph w)]
          exact hub w
        have hbest_lb : ∀ w, G.dist u w ≤ s + 1 → bestLe (distS w, id w) best := by
          intro w hw
          by_cases hle : G.dist u w ≤ s
          · exact bestLe_trans (hlb u w hle) (foldBest_self_le _ _)
          · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u w
            cases p with
            | nil => rw [SimpleGraph.dist_self] at hle; omega
            | @cons _ z _ hadj q =>
              have hzw : G.dist z w ≤ s := by
                have hq := G.dist_le q
                simp only [SimpleGraph.Walk.length_cons] at hp
                omega
              have hmem : ((st (t + s) z).bestDist, (st (t + s) z).bestId) ∈
                  (((G.neighborFinset u).val.map fun w' => congestSendMsg (st (t + s) w')).map
                    fun m => (m.f1, m.f2)) := by
                refine Multiset.mem_map.mpr ⟨congestSendMsg (st (t + s) z),
                  Multiset.mem_map.mpr ⟨z, (G.mem_neighborFinset u z).mpr hadj, rfl⟩, ?_⟩
                rw [congestSendMsg_of_phase2Max (hph z)]
              exact bestLe_trans (hlb z w hzw) (foldBest_mem_le _ _ hmem)
        have hfu := hfb u
        rw [hst_eq]
        exact ⟨⟨hfu.1, hfu.2.1, hfu.2.2.1, hfu.2.2.2.1, hfu.2.2.2.2.1, hfu.2.2.2.2.2.1,
            hfu.2.2.2.2.2.2.1, hbest_bd.1, hbest_bd.2⟩,
          by simp [show 2 * D' - s - 1 = 2 * D' - (s + 1) by omega],
          hkd u, hin u, hbest_ub, hbest_lb⟩
      exact ⟨fun u => (hstep_u u).1, fun u => (hstep_u u).2.1, fun u => (hstep_u u).2.2.1,
        fun u => (hstep_u u).2.2.2.1, fun u => (hstep_u u).2.2.2.2.1,
        fun u => (hstep_u u).2.2.2.2.2⟩
  -- Final step `t + (2 * D' - 1) → t + 2 * D'`: every node gets `best = (distS vStar, id vStar)`.
  obtain ⟨hfb, hph, hkd, hin, hub, hlb⟩ := hwave (2 * D' - 1) (by omega)
  have hall_final : ∀ u : V,
      StateFieldsBounded M (st (t + 2 * D') u) ∧
      (st (t + 2 * D') u).knownD' = D' ∧
      (st (t + 2 * D') u).inS = decide (u ∈ insert vStar S) ∧
      (iter + 2 < k → (st (t + 2 * D') u).phase = .phase2Bfs (iter + 1) (2 * D') ∧
        (st (t + 2 * D') u).myDist = if u ∈ insert vStar S then 0 else M) ∧
      (¬ iter + 2 < k → (st (t + 2 * D') u).phase = .halted) := by
    intro u
    have hteq : t + 2 * D' = (t + (2 * D' - 1)) + 1 := by omega
    have hrec : st (t + 2 * D') u = congestRecv k M (t + (2 * D' - 1)) (st (t + (2 * D' - 1)) u)
        ((G.neighborFinset u).val.map fun w =>
          (congestApproxBroadcast k M).send (t + (2 * D' - 1)) (st (t + (2 * D' - 1)) w)) := by
      rw [hteq]; rfl
    have hmsgs := decoded_msgs_eq_of_bounded G k M id (t + (2 * D' - 1)) u hfb
    have hmax_all :
        (((G.neighborFinset u).val.map fun w => congestSendMsg (st (t + (2 * D' - 1)) w)).filter
          fun m => decide (m.tag = 3)) =
        (G.neighborFinset u).val.map fun w => congestSendMsg (st (t + (2 * D' - 1)) w) := by
      rw [Multiset.filter_eq_self]
      intro m hm
      rcases Multiset.mem_map.mp hm with ⟨w, _, rfl⟩
      rw [congestSendMsg_of_phase2Max (hph w)]; simp
    let best := foldBest ((st (t + (2 * D' - 1)) u).bestDist, (st (t + (2 * D' - 1)) u).bestId)
      (((G.neighborFinset u).val.map fun w => congestSendMsg (st (t + (2 * D' - 1)) w)).map
        fun m => (m.f1, m.f2))
    have hbest_eq : best = (distS vStar, id vStar) := by
      apply bestLe_antisymm
      · refine foldBest_le_of_forall (hub u) fun x hx => ?_
        rcases Multiset.mem_map.mp hx with ⟨m, hm, rfl⟩
        rcases Multiset.mem_map.mp hm with ⟨w, _, rfl⟩
        rw [congestSendMsg_of_phase2Max (hph w)]
        exact hub w
      · have hdist_le : G.dist u vStar ≤ 2 * D' :=
          (dist_le_diam_of_connected G hconn u vStar).trans hdiam
        by_cases hle : G.dist u vStar ≤ 2 * D' - 1
        · exact bestLe_trans (hlb u vStar hle) (foldBest_self_le _ _)
        · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u vStar
          cases p with
          | nil => rw [SimpleGraph.dist_self] at hle; omega
          | @cons _ z _ hadj q =>
            have hzw : G.dist z vStar ≤ 2 * D' - 1 := by
              have hq := G.dist_le q
              simp only [SimpleGraph.Walk.length_cons] at hp
              omega
            have hmem : ((st (t + (2 * D' - 1)) z).bestDist, (st (t + (2 * D' - 1)) z).bestId) ∈
                (((G.neighborFinset u).val.map fun w' =>
                  congestSendMsg (st (t + (2 * D' - 1)) w')).map
                  fun m => (m.f1, m.f2)) := by
              refine Multiset.mem_map.mpr ⟨congestSendMsg (st (t + (2 * D' - 1)) z),
                Multiset.mem_map.mpr ⟨z, (G.mem_neighborFinset u z).mpr hadj, rfl⟩, ?_⟩
              rw [congestSendMsg_of_phase2Max (hph z)]
            exact bestLe_trans (hlb z vStar hzw) (foldBest_mem_le _ _ hmem)
    have hnewInS : ((st (t + (2 * D' - 1)) u).inS ||
        decide ((st (t + (2 * D' - 1)) u).myId = best.2)) = decide (u ∈ insert vStar S) := by
      rw [hin u, congestApprox_myId, hbest_eq]
      dsimp only
      by_cases huS : u ∈ S <;> by_cases huv : u = vStar
      · subst u; simp [huS]
      · simp [huS, huv]
      · subst u; simp [huS]
      · have hne : id u ≠ id vStar := fun h => huv (hid.injective h)
        simp [huS, huv, hne]
    have hbest_bd : best.1 ≤ M ∧ best.2 ≤ M := by
      rw [hbest_eq]
      have hdm : distS vStar ≤ G.diam := by
        obtain ⟨c, hc⟩ := hS
        have hle := centerDist_le_of_mem (d := G.dist) (v := vStar) hc
        rw [← hdistS_coe vStar] at hle
        exact (WithTop.coe_le_coe.mp hle).trans (dist_le_diam_of_connected G hconn vStar c)
      exact ⟨hdm.trans ((diam_lt_card G hconn).le.trans (card_le_of_uniqueIdBound hid)),
        (hid.bounds vStar).2⟩
    have hfu := hfb u
    have hst_eq : st (t + 2 * D') u =
        let newInS := (st (t + (2 * D' - 1)) u).inS ||
          decide ((st (t + (2 * D' - 1)) u).myId = best.2)
        if iter + 2 < k then
          { st (t + (2 * D' - 1)) u with
            inS := newInS
            bestDist := best.1
            bestId := best.2
            myDist := if newInS then 0 else M
            phase := .phase2Bfs (iter + 1) (2 * D') }
        else
          { st (t + (2 * D' - 1)) u with
            inS := newInS
            bestDist := best.1
            bestId := best.2
            phase := .halted } := by
      rw [hrec, congestRecv_of_phase2Max (hph u)]
      dsimp only [st] at hmax_all hph hkd ⊢
      rw [hmsgs, hmax_all]
      have hle1 : 2 * D' - (2 * D' - 1) ≤ 1 := by omega
      simp only [hle1, ↓reduceIte, hkd u]
      rfl
    by_cases hlt : iter + 2 < k
    · have hst_pos : st (t + 2 * D') u =
          { st (t + (2 * D' - 1)) u with
            inS := decide (u ∈ insert vStar S)
            bestDist := best.1
            bestId := best.2
            myDist := if u ∈ insert vStar S then 0 else M
            phase := .phase2Bfs (iter + 1) (2 * D') } := by
        rw [hst_eq]
        dsimp only
        simp only [hlt, ↓reduceIte, hnewInS]
        by_cases h : u ∈ insert vStar S <;> simp [h]
      rw [hst_pos]
      refine ⟨⟨hfu.1, hfu.2.1, hfu.2.2.1, hfu.2.2.2.1, hfu.2.2.2.2.1, hfu.2.2.2.2.2.1,
          by dsimp only; split_ifs <;> omega, hbest_bd.1, hbest_bd.2⟩,
        hkd u, rfl, fun _ => ⟨rfl, rfl⟩, fun hnl => absurd hlt hnl⟩
    · have hst_neg : st (t + 2 * D') u =
          { st (t + (2 * D' - 1)) u with
            inS := decide (u ∈ insert vStar S)
            bestDist := best.1
            bestId := best.2
            phase := .halted } := by
        rw [hst_eq]
        dsimp only
        simp only [hlt, ↓reduceIte, hnewInS]
      rw [hst_neg]
      exact ⟨⟨hfu.1, hfu.2.1, hfu.2.2.1, hfu.2.2.2.1, hfu.2.2.2.2.1, hfu.2.2.2.2.2.1,
          hfu.2.2.2.2.2.2.1, hbest_bd.1, hbest_bd.2⟩,
        hkd u, rfl, fun hl => absurd hl hlt, fun _ => rfl⟩
  refine ⟨vStar, fun u => ?_, fun u => (hall_final u).1, fun u => (hall_final u).2.1,
    fun u => (hall_final u).2.2.1, fun hlt u => (hall_final u).2.2.2.1 hlt,
    fun hnl u => (hall_final u).2.2.2.2 hnl⟩
  rw [← hdistS_coe u, ← hdistS_coe vStar]
  have hle_nat : distS u ≤ distS vStar := by rcases hvStar u with h | ⟨h, _⟩ <;> omega
  exact_mod_cast hle_nat

/-- Once all vertices are in `.halted`, `state` stays unchanged forever. -/
private theorem halted_sticky {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (k M : ℕ) (id : V → ℕ) {t : ℕ}
    (hhalted : ∀ u, ((congestApproxBroadcast k M).state G id t u).phase = .halted) :
    ∀ r ≥ t, ∀ u, (congestApproxBroadcast k M).state G id r u =
      (congestApproxBroadcast k M).state G id t u := by
  intro r hr
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction d with
  | zero => intro u; rfl
  | succ d ih =>
    intro u
    rw [← Nat.add_assoc, BroadcastProtocol.state_succ]
    change congestRecv k M (t + d) ((congestApproxBroadcast k M).state G id (t + d) u) _ = _
    rw [ih u, congestRecv_of_halted (hhalted u)]

/-- **Theorem 2 (`thm:congest:alg`, `main.tex:483–488`)**:
For every `k ≥ 1` and ID bound `M : ℕ`, `congestApproxProtocol k M` is a deterministic `B`-bit
`CONGEST` protocol with message width `B = congestMsgWidth M = 3 + 4 * ⌈log₂(M + 2)⌉` (`O(log n)`
bits when `M ≤ poly(n)`) that requires no prior knowledge of the graph diameter `D` or vertex count
`n`. On every finite connected graph `G` with arbitrary `PortNumbering N` and unique IDs in
`{1, ..., M}`, there is a stopping round `T` satisfying
* `T ≤ 4 * k * G.diam + 2` (and `T ≤ 6 * k * G.diam` whenever `G.diam ≥ 1`),
such that for all `r ≥ T`, every node has halted (`phase = .halted`) and the output center set
`portCenters (congestApproxProtocol k M) N id r` is a `2`-approximate `k`-center solution for `G`.
-/
theorem theorem_congest_upper_bound {k M : ℕ} (hk : 1 ≤ k) :
    congestMsgWidth M = 3 + 4 * Nat.clog 2 (M + 2) ∧
    ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [G.LocallyFinite],
      G.Connected → ∀ (N : PortNumbering G) {id : V → ℕ}, UniqueIdBound M id →
      ∃ T : ℕ, T ≤ 4 * k * G.diam + 2 ∧ (1 ≤ G.diam → T ≤ 6 * k * G.diam) ∧
        ∀ r ≥ T,
          (∀ u : V, ((congestApproxProtocol k M).state N id r u).phase = .halted) ∧
          IsKCenterSolution (graphDistReal G) k 1 2
            (portCenters (congestApproxProtocol k M) N id r) := by
  classical
  refine ⟨congestMsgWidth_eq M, ?_⟩
  intro V _ _ G _ hconn N id hid
  let st := (congestApproxBroadcast k M).state G id
  obtain ⟨vMin, hvMin⟩ := exists_min_id_vertex id
  let D' := eccentricity G vMin
  have hD'_le_D : D' ≤ G.diam := eccentricity_le_diam G hconn vMin
  have hD_le_2D' : G.diam ≤ 2 * D' := diam_le_two_mul_eccentricity G hconn vMin
  obtain ⟨t0, ht0_pos, ht0_le, hinv_lt, hexit⟩ := phase1_liveness G hconn k M hid hvMin
  have hinv_le : ∀ s ≤ t0 - 1, BfsInv G M id st s := fun s hs => hinv_lt s (by omega)
  have ht0_eq : (t0 - 1) + 1 = t0 := Nat.sub_add_cancel ht0_pos
  have hexit' : (st ((t0 - 1) + 1) vMin).phase ≠ .bfs := ht0_eq.symm ▸ hexit
  obtain ⟨_, _, hcase0, hcase1, hfields0, hother0⟩ :=
    phase1_safety_and_depth G hconn k M hid hinv_le hvMin hexit'
  rw [ht0_eq] at hcase0 hcase1 hfields0 hother0
  by_cases hD'0 : D' = 0
  · -- Single-vertex graph (`D = D' = 0`): halts at `t0 ≤ 2` with `S = {vMin}`.
    obtain ⟨hph0, hin0⟩ := hcase0 hD'0
    have hall_eq : ∀ u : V, u = vMin := fun u => by
      have hdist : G.dist vMin u ≤ 0 := hD'0 ▸ dist_le_eccentricity G hconn vMin u
      exact (hconn.dist_eq_zero_iff.mp (Nat.le_zero.mp hdist)).symm
    have hhalted0 : ∀ u : V, (st t0 u).phase = .halted := fun u => hall_eq u ▸ hph0
    refine ⟨t0, by omega, fun hD1 => by omega, fun r hr => ?_⟩
    have hst_eq : ∀ u, (congestApproxProtocol k M).state N id r u = st t0 u := fun u => by
      rw [congestApproxProtocol_state]
      exact halted_sticky G k M id hhalted0 r hr u
    refine ⟨fun u => by rw [hst_eq u]; exact hhalted0 u, ?_⟩
    have hcenters : portCenters (congestApproxProtocol k M) N id r = {vMin} := by
      ext u
      simp only [mem_portCenters, PortProtocol.run, Finset.mem_singleton]
      rw [hst_eq u, congestApproxProtocol_output]
      have hu := hall_eq u
      subst u
      simp only [iff_true]
      exact hin0
    rw [hcenters]
    refine isKCenterSolution_of_radius_le
      (by simp only [Finset.card_singleton, Nat.cast_one, one_mul, Nat.one_le_cast]; exact hk)
      (Finset.singleton_nonempty vMin) fun rOpt hrOpt => ?_
    rw [radius_le_coe_iff]
    intro v
    refine ⟨vMin, Finset.mem_singleton_self vMin, ?_⟩
    rw [hall_eq v, graphDistReal_self]
    have hrOpt_nonneg : 0 ≤ rOpt := by
      obtain ⟨C, _, hC⟩ := exists_radius_eq_optRadius (graphDistReal G) k
      rw [hrOpt] at hC
      obtain ⟨c, _, hvc⟩ := centerDist_le_coe_iff.mp (hC ▸ centerDist_le_radius vMin)
      exact (graphDistReal_nonneg G vMin c).trans hvc
    linarith
  · -- General connected graph (`1 ≤ D' ≤ D ≤ 2 * D'`):
    have hD'_pos : 1 ≤ D' := by omega
    obtain ⟨hph_s, hkd_s, hcd_s, hin_s⟩ := hcase1 hD'_pos
    obtain ⟨hfb1, hkd1, hin1, hge2, hle1⟩ :=
      phase_sync_spec G hconn k M hid hD'_pos hfields0 ⟨hph_s, hkd_s, hcd_s, hin_s⟩ hother0
    let tStart := t0 + D'
    by_cases hk1 : k = 1
    · -- `k = 1`: already halted at `tStart ≤ 3 * D' + 2 ≤ 4 * 1 * D + 2` with `S = {vMin}`!
      have hhalted1 : ∀ u, (st tStart u).phase = .halted := hle1 (by omega)
      refine ⟨tStart, by dsimp [tStart]; rw [hk1]; omega,
        fun hD1 => by dsimp [tStart]; rw [hk1]; omega, fun r hr => ?_⟩
      have hst_eq : ∀ u, (congestApproxProtocol k M).state N id r u = st tStart u := fun u => by
        rw [congestApproxProtocol_state]
        exact halted_sticky G k M id hhalted1 r hr u
      refine ⟨fun u => by rw [hst_eq u]; exact hhalted1 u, ?_⟩
      have hcenters : portCenters (congestApproxProtocol k M) N id r = {vMin} := by
        ext u
        simp only [mem_portCenters, PortProtocol.run, Finset.mem_singleton]
        rw [hst_eq u, congestApproxProtocol_output]
        rw [hin1 u, decide_eq_true_iff]
      rw [hcenters]
      -- `{vMin}` is a farthest-first traversal of length `1`!
      let P : List V := Finset.univ.toList
      have hP : ∀ u : V, u ∈ P := fun u => Finset.mem_toList.mpr (Finset.mem_univ u)
      have hff : IsFarthestFirst (graphDistReal G) P [vMin] :=
        IsFarthestFirst.nil.snoc (hP vMin) fun y _ => by simp [centerDist]
      have hsol := lemma_greedy_two_approx_general (graphDistReal_comm G)
        (graphDistReal_triangle G hconn) hP hk hff (by simp [hk1])
      simpa using hsol
    · -- `k ≥ 2`: induct over `m` iterations (`0 ≤ m ≤ k - 1`) of Phase 2 (`4 * D'` rounds each)!
      have hk2 : 2 ≤ k := by omega
      let P : List V := Finset.univ.toList
      have hP : ∀ u : V, u ∈ P := fun u => Finset.mem_toList.mpr (Finset.mem_univ u)
      have hiter : ∀ m : ℕ, m ≤ k - 1 →
          ∃ L : List V,
            L.length = m + 1 ∧
            IsFarthestFirst (graphDistReal G) P L ∧
            (∀ u, StateFieldsBounded M (st (tStart + m * (4 * D')) u)) ∧
            (∀ u, (st (tStart + m * (4 * D')) u).knownD' = D') ∧
            (∀ u, (st (tStart + m * (4 * D')) u).inS = decide (u ∈ L.toFinset)) ∧
            (m < k - 1 → ∀ u,
              (st (tStart + m * (4 * D')) u).phase = .phase2Bfs m (2 * D') ∧
              (st (tStart + m * (4 * D')) u).myDist = if u ∈ L.toFinset then 0 else M) ∧
            (m = k - 1 → ∀ u, (st (tStart + m * (4 * D')) u).phase = .halted) := by
        intro m
        induction m with
        | zero =>
          intro _
          refine ⟨[vMin], rfl,
            IsFarthestFirst.nil.snoc (hP vMin) fun y _ => by simp [centerDist],
            by simpa using hfb1, by simpa using hkd1,
            fun u => by simpa using hin1 u,
            fun _ u => by
              have := hge2 hk2 u
              simpa using this,
            fun h => by omega⟩
        | succ m ih =>
          intro hm
          obtain ⟨L, hLlen, hLff, hfbm, hkdm, hinm, hcont, _⟩ := ih (by omega)
          have hLne : L.toFinset.Nonempty := by
            have hne : L ≠ [] := by intro h; rw [h] at hLlen; simp at hLlen
            obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L hne
            exact ⟨x, List.mem_toFinset.mpr hx⟩
          have hphm := hcont (by omega)
          have hbfs_in : ∀ u,
              (st (tStart + m * (4 * D')) u).phase = .phase2Bfs m (2 * D') ∧
              (st (tStart + m * (4 * D')) u).knownD' = D' ∧
              (st (tStart + m * (4 * D')) u).inS = decide (u ∈ L.toFinset) ∧
              (st (tStart + m * (4 * D')) u).myDist = if u ∈ L.toFinset then 0 else M :=
            fun u => ⟨(hphm u).1, hkdm u, hinm u, (hphm u).2⟩
          obtain ⟨hfb_mid, hph_mid, hkd_mid, hin_mid, hbd_mid, hbi_mid⟩ :=
            phase2_bfs_spec G hconn k M hid hD'_pos hD_le_2D' hLne hfbm hbfs_in
          have hmax_in : ∀ u,
              (st (tStart + m * (4 * D') + 2 * D') u).phase = .phase2Max m (2 * D') ∧
              (st (tStart + m * (4 * D') + 2 * D') u).knownD' = D' ∧
              (st (tStart + m * (4 * D') + 2 * D') u).inS = decide (u ∈ L.toFinset) ∧
              ((st (tStart + m * (4 * D') + 2 * D') u).bestDist : WithTop ℕ) =
                centerDist G.dist L.toFinset u ∧
              (st (tStart + m * (4 * D') + 2 * D') u).bestId = id u :=
            fun u => ⟨hph_mid u, hkd_mid u, hin_mid u, hbd_mid u, hbi_mid u⟩
          obtain ⟨vStar, hvStar_max, hfb_end, hkd_end, hin_end, hcont_end, hhalt_end⟩ :=
            phase2_max_spec G hconn k M hid hD'_pos hD_le_2D' hLne hfb_mid hmax_in
          have htime : tStart + m * (4 * D') + 2 * D' + 2 * D' =
              tStart + (m + 1) * (4 * D') := by ring
          rw [htime] at hfb_end hkd_end hin_end hcont_end hhalt_end
          have htoFinset : (L ++ [vStar]).toFinset = insert vStar L.toFinset := by
            ext x; simp
          have hff_next : IsFarthestFirst (graphDistReal G) P (L ++ [vStar]) := by
            refine hLff.snoc (hP vStar) fun y _ => ?_
            have hle := hvStar_max y
            rw [centerDist_graphDistReal, centerDist_graphDistReal]
            cases h1 : centerDist G.dist L.toFinset y with
            | top =>
              rw [h1] at hle
              have h2 : centerDist G.dist L.toFinset vStar = ⊤ := top_unique hle
              simp [h2]
            | coe a =>
              cases h2 : centerDist G.dist L.toFinset vStar with
              | top => simp
              | coe b =>
                rw [h1, h2, WithTop.coe_le_coe] at hle
                simp only [WithTop.map_coe, WithTop.coe_le_coe]
                exact_mod_cast hle
          refine ⟨L ++ [vStar], by simp [hLlen], hff_next, hfb_end, hkd_end,
            fun u => by rw [htoFinset]; exact hin_end u,
            fun hlt u => by rw [htoFinset]; exact hcont_end (by omega) u,
            fun heq u => hhalt_end (by omega) u⟩
      obtain ⟨L, hLlen, hLff, _, _, hin_end, _, hhalt_end⟩ := hiter (k - 1) le_rfl
      let T := tStart + (k - 1) * (4 * D')
      have hhaltedT : ∀ u, (st T u).phase = .halted := hhalt_end rfl
      have hT_le1 : T ≤ 4 * k * G.diam + 2 := by
        have hmul : (k - 1) * (4 * D') + 4 * D' = k * (4 * D') := by
          cases k with
          | zero => omega
          | succ k' => simp [Nat.succ_mul]
        have hmul2 : k * (4 * D') = 4 * k * D' := by ring
        have hmul3 : 4 * k * D' ≤ 4 * k * G.diam := Nat.mul_le_mul_left (4 * k) hD'_le_D
        dsimp [T, tStart]
        omega
      have hT_le2 : 1 ≤ G.diam → T ≤ 6 * k * G.diam := by
        intro hD1
        have h1 : 1 ≤ k * G.diam := Nat.mul_pos (by omega) hD1
        have h2 : 2 ≤ 2 * (k * G.diam) := by omega
        have hmul_a : 2 * (k * G.diam) = 2 * k * G.diam := by ring
        have hmul_b : 4 * k * G.diam + 2 * k * G.diam = 6 * k * G.diam := by ring
        omega
      refine ⟨T, hT_le1, hT_le2, fun r hr => ?_⟩
      have hst_eq : ∀ u, (congestApproxProtocol k M).state N id r u = st T u := fun u => by
        rw [congestApproxProtocol_state]
        exact halted_sticky G k M id hhaltedT r hr u
      refine ⟨fun u => by rw [hst_eq u]; exact hhaltedT u, ?_⟩
      have hcenters : portCenters (congestApproxProtocol k M) N id r = L.toFinset := by
        ext u
        simp only [mem_portCenters, PortProtocol.run]
        rw [hst_eq u, congestApproxProtocol_output]
        rw [hin_end u, decide_eq_true_iff]
      rw [hcenters]
      exact lemma_greedy_two_approx_general (graphDistReal_comm G)
        (graphDistReal_triangle G hconn) hP hk hLff (by omega)

end CongestAlgorithm

end Papers.arxiv_2407_18031
