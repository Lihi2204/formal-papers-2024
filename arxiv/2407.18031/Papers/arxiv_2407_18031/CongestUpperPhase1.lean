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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 4 (Phase 1): Min-ID BFS Safety and Liveness in `CONGEST` (`arXiv:2407.18031`)

Internal Phase 1 verification (safety, exact eccentricity convergecast `D' = ecc(v_min)`, and
`≤ 2 * D' + 2` round liveness) for Algorithm 2 (`alg:congest`) of Biabani and Paz
(`arXiv:2407.18031`).
-/

public section

namespace Papers.arxiv_2407_18031

open Cslib Cslib.Algorithms.Lean.KCenter Cslib.Distributed.LocalGraph

/-- **Safety of Phase 1 convergecast**: Suppose `BfsInv` holds for all rounds `s ≤ t`, and vertex
`u` transitions to `done = true` at round `s + 1 ≤ t + 1` with `root = id r` (or is already
`done = true`). Then at `u`'s first `done` round `t_u ≤ t + 1`, `t_u ≥ G.dist r u + 2`, every
neighbor `w` of `u` has `(st (t_u - 1) w).root = id r`, and every child `w` (`parent = id u`)
already has `(st (t_u - 1) w).done = true`. Consequently, if `r` itself reaches `done = true` at
round `t + 1`, then EVERY vertex in `G` has reached `(root = id r, done = true)` by round `t`
(for `u ≠ r`), so `r = v_min` and `r.subMaxDepth = eccentricity G r`. -/
theorem phase1_safety_and_depth {V : Type*} [Finite V]
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (k M : ℕ) {id : V → ℕ}
    (hid : UniqueIdBound M id) {t : ℕ}
    (hinv_all : ∀ s ≤ t, BfsInv G M id ((congestApproxBroadcast k M).state G id) s)
    {vMin : V} (hvMin : ∀ u : V, id vMin ≤ id u)
    {v_r : V}
    (hexit : ((congestApproxBroadcast k M).state G id (t + 1) v_r).phase ≠ .bfs) :
    v_r = vMin ∧
    ((congestApproxBroadcast k M).state G id (t + 1) vMin).subMaxDepth = eccentricity G vMin ∧
    (eccentricity G vMin = 0 →
      ((congestApproxBroadcast k M).state G id (t + 1) vMin).phase = .halted ∧
      ((congestApproxBroadcast k M).state G id (t + 1) vMin).inS = true) ∧
    (1 ≤ eccentricity G vMin →
      ((congestApproxBroadcast k M).state G id (t + 1) vMin).phase = .sync ∧
      ((congestApproxBroadcast k M).state G id (t + 1) vMin).knownD' = eccentricity G vMin ∧
      ((congestApproxBroadcast k M).state G id (t + 1) vMin).countdown = eccentricity G vMin ∧
      ((congestApproxBroadcast k M).state G id (t + 1) vMin).inS = true) ∧
    (∀ u : V, StateFieldsBounded M ((congestApproxBroadcast k M).state G id (t + 1) u)) ∧
    (∀ u : V, u ≠ vMin →
      ((congestApproxBroadcast k M).state G id (t + 1) u).phase = .bfs ∧
      ((congestApproxBroadcast k M).state G id (t + 1) u).inS = false ∧
      ((congestApproxBroadcast k M).state G id (t + 1) u).root = id vMin ∧
      ((congestApproxBroadcast k M).state G id (t + 1) u).done = true) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let st := (congestApproxBroadcast k M).state G id
  -- First characterize any node transitioning from `done = false` to `done = true` at `s → s + 1`.
  have htrans : ∀ s ≤ t, ∀ u : V,
      (st s u).done = false → (st (s + 1) u).done = true →
      (st (s + 1) u).root = (st s u).root ∧
      1 ≤ (st s u).age ∧
      (∀ w, G.Adj u w → (st s w).root = (st s u).root) ∧
      (∀ w, G.Adj u w → (st s w).parent = id u →
        (st s w).done = true ∧ (st s w).subMaxDepth ≤ (st (s + 1) u).subMaxDepth) := by
    intro s hs u hd0 hd1
    have hinv := hinv_all s hs
    obtain ⟨htag0, hroot_eq, hmin_le, hmin_nbr, _⟩ := bfs_step_fields G k M hinv u
    have hmsgs := decoded_msgs_eq_of_bounded G k M id s u hinv.fields
    have hsync_empty :
        (((G.neighborFinset u).val.map fun w => congestSendMsg (st s w)).filter
          fun m => decide (m.tag = 1 ∧ 1 ≤ m.f2)) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro m hm
      rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
      dsimp only [st]; simp [htag0 w hw]
    have hbfs_all :
        (((G.neighborFinset u).val.map fun w => congestSendMsg (st s w)).filter
          fun m => decide (m.tag = 0)) =
        (G.neighborFinset u).val.map fun w => congestSendMsg (st s w) := by
      rw [Multiset.filter_eq_self]
      intro m hm
      rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
      dsimp only [st]; simp [htag0 w hw]
    let bfsMsgs := (G.neighborFinset u).val.map fun w => congestSendMsg (st s w)
    let minRoot := foldMin (st s u).root (bfsMsgs.map CongestMsg.f2)
    have hrec_u : st (s + 1) u =
        if minRoot < (st s u).root then
          { st s u with
            root := minRoot
            parent := foldMin M ((bfsMsgs.filter fun m => decide (m.f2 = minRoot)).map
              CongestMsg.f1)
            depth := s + 1
            age := 0
            done := false
            subMaxDepth := s + 1 }
        else if (st s u).done then
          { st s u with age := (st s u).age + 1 }
        else
          let children := bfsMsgs.filter fun m =>
            decide (m.f2 = (st s u).root ∧ m.f3 = (st s u).myId)
          let newSubMax := foldMax (st s u).depth (children.map CongestMsg.f4)
          let allDone := (children.filter fun m => !m.flag) == 0
          if 1 ≤ (st s u).age ∧ allDone then
            if (st s u).root = (st s u).myId then
              if newSubMax = 0 then
                { st s u with
                  age := (st s u).age + 1
                  done := true
                  subMaxDepth := 0
                  inS := true
                  phase := .halted }
              else
                { st s u with
                  age := (st s u).age + 1
                  done := true
                  subMaxDepth := newSubMax
                  knownD' := newSubMax
                  countdown := newSubMax
                  inS := true
                  phase := .sync }
            else
              { st s u with age := (st s u).age + 1, done := true, subMaxDepth := newSubMax }
          else
            { st s u with age := (st s u).age + 1, subMaxDepth := newSubMax } := by
      change congestRecv k M s (st s u) _ = _
      rw [congestRecv_of_bfs (hinv.allBfs u)]
      dsimp only [st] at hsync_empty hbfs_all ⊢
      rw [hmsgs, hsync_empty]
      have hsync0 : foldMax 0 (Multiset.map CongestMsg.f2 (0 : Multiset CongestMsg)) = 0 := by
        simp [foldMax_zero]
      rw [hsync0]
      simp only [Nat.not_le_of_lt Nat.zero_lt_one, ↓reduceIte, hbfs_all]
      rfl
    have hnot_lt : ¬ minRoot < (st s u).root := by
      intro hlt
      rw [hrec_u] at hd1
      simp only [hlt, ↓reduceIte] at hd1
      exact Bool.false_ne_true hd1
    have hmin_eq : minRoot = (st s u).root := le_antisymm hmin_le (Nat.le_of_not_lt hnot_lt)
    rw [hrec_u] at hd1
    simp only [hnot_lt, hd0, Bool.false_eq_true, ↓reduceIte] at hd1
    let children := bfsMsgs.filter fun m =>
      decide (m.f2 = (st s u).root ∧ m.f3 = (st s u).myId)
    let newSubMax := foldMax (st s u).depth (children.map CongestMsg.f4)
    let allDone := (children.filter fun m => !m.flag) == 0
    have hcond : 1 ≤ (st s u).age ∧ allDone = true := by
      by_contra hnc
      have hnc' : ¬(1 ≤ (st s u).age ∧
          (((bfsMsgs.filter fun m => decide (m.f2 = (st s u).root ∧ m.f3 = (st s u).myId)).filter
            fun m => !m.flag) == 0) = true) := hnc
      simp only [hnc', ↓reduceIte] at hd1
      exact Bool.false_ne_true hd1
    have hsub_ge : ∀ m ∈ children, m.f4 ≤ (st (s + 1) u).subMaxDepth := by
      intro m hm
      have hle : m.f4 ≤ newSubMax := mem_le_foldMax _ _ (Multiset.mem_map_of_mem _ hm)
      rw [hrec_u]
      dsimp only
      simp only [hnot_lt, hd0, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      all_goals first | exact hle | (dsimp only [newSubMax, children] at hle ⊢; omega)
    have hall_nbr_eq : ∀ w, G.Adj u w → (st s w).root = (st s u).root := by
      intro w hw
      have hge : (st s u).root ≤ (st s w).root := hmin_eq ▸ hmin_nbr w hw
      obtain ⟨r, hr_id, hr_dist, hr_le, hr_age⟩ := hinv.root_exists u
      have hdw : G.dist r w ≤ s := by
        have h1 : G.dist u w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hw
        have htri := hconn.dist_triangle (u := r) (v := u) (w := w)
        have hage := hcond.1
        dsimp only [st] at hage
        omega
      have hle : (st s w).root ≤ (st s u).root := hr_id ▸ hinv.root_le_dist w r hdw
      exact le_antisymm hle hge
    refine ⟨hroot_eq.trans hmin_eq, hcond.1, hall_nbr_eq, fun w hw hpar => ?_⟩
    have hw_mem_ch : congestSendMsg (st s w) ∈ children := by
      refine Multiset.mem_filter.mpr ⟨Multiset.mem_map.mpr
        ⟨w, (G.mem_neighborFinset u w).mpr hw, rfl⟩, ?_⟩
      have hphw : (st s w).phase = .bfs := hinv.allBfs w
      have hmu : (st s u).myId = id u := congestApprox_myId G k M id s u
      simp [congestSendMsg_of_bfs hphw, hall_nbr_eq w hw, hpar, hmu]
    have hw_done : (st s w).done = true := by
      have hfilt0 : children.filter (fun m => !m.flag) = 0 := beq_iff_eq.mp hcond.2
      by_contra hnd
      have hnf : (st s w).done = false := Bool.eq_false_iff.mpr hnd
      have hm : congestSendMsg (st s w) ∈ children.filter (fun m => !m.flag) := by
        refine Multiset.mem_filter.mpr ⟨hw_mem_ch, ?_⟩
        rw [congestSendMsg_of_bfs (hinv.allBfs w), hnf]; rfl
      rw [hfilt0] at hm
      exact Multiset.notMem_zero _ hm
    have hw_sub : (st s w).subMaxDepth ≤ (st (s + 1) u).subMaxDepth := by
      have := hsub_ge (congestSendMsg (st s w)) hw_mem_ch
      rw [congestSendMsg_of_bfs (hinv.allBfs w)] at this
      exact this
    exact ⟨hw_done, hw_sub⟩
  -- Characterize exiting `.bfs` at `t → t + 1`: `root = id v_r` and `done` goes `false → true`.
  -- from `false` to `true`.
  have hexit_spec : ∀ u : V, (st (t + 1) u).phase ≠ .bfs →
      (st t u).root = id u ∧ (st t u).done = false ∧ (st (t + 1) u).done = true ∧
      ((st (t + 1) u).subMaxDepth = 0 →
        (st (t + 1) u).phase = .halted ∧ (st (t + 1) u).inS = true) ∧
      (1 ≤ (st (t + 1) u).subMaxDepth →
        (st (t + 1) u).phase = .sync ∧
        (st (t + 1) u).knownD' = (st (t + 1) u).subMaxDepth ∧
        (st (t + 1) u).countdown = (st (t + 1) u).subMaxDepth ∧
        (st (t + 1) u).inS = true) := by
    intro u hu
    have hinv := hinv_all t le_rfl
    obtain ⟨htag0, _, _, _, _⟩ := bfs_step_fields G k M hinv u
    have hmsgs := decoded_msgs_eq_of_bounded G k M id t u hinv.fields
    have hsync_empty :
        (((G.neighborFinset u).val.map fun w => congestSendMsg (st t w)).filter
          fun m => decide (m.tag = 1 ∧ 1 ≤ m.f2)) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro m hm
      rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
      dsimp only [st]; simp [htag0 w hw]
    have hbfs_all :
        (((G.neighborFinset u).val.map fun w => congestSendMsg (st t w)).filter
          fun m => decide (m.tag = 0)) =
        (G.neighborFinset u).val.map fun w => congestSendMsg (st t w) := by
      rw [Multiset.filter_eq_self]
      intro m hm
      rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
      dsimp only [st]; simp [htag0 w hw]
    have hrec_u : st (t + 1) u = congestRecv k M t (st t u)
        ((G.neighborFinset u).val.map fun w => (congestApproxBroadcast k M).send t (st t w)) := rfl
    rw [hrec_u, congestRecv_of_bfs (hinv.allBfs u)] at hu ⊢
    dsimp only [st] at hsync_empty hbfs_all hu ⊢
    rw [hmsgs, hsync_empty] at hu ⊢
    simp only [Multiset.map_zero, foldMax_zero, Nat.not_le_of_lt Nat.zero_lt_one,
      ↓reduceIte, hbfs_all, hinv.allBfs u] at hu ⊢
    split_ifs at hu ⊢ with _ h2 _ h4 h5
    · exact absurd rfl hu
    · exact absurd rfl hu
    · rw [congestApprox_myId] at h4
      exact ⟨h4, Bool.eq_false_iff.mpr h2, rfl, fun _ => ⟨rfl, rfl⟩,
        fun hpos => by dsimp only at hpos; omega⟩
    · rw [congestApprox_myId] at h4
      exact ⟨h4, Bool.eq_false_iff.mpr h2, rfl, fun h0 => by dsimp only at h0; omega,
        fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact absurd rfl hu
    · exact absurd rfl hu
  -- Monotonicity of `root` across rounds `s₁ ≤ s₂ ≤ t`:
  have hroot_mono : ∀ (u : V) {s₁ s₂ : ℕ}, s₁ ≤ s₂ → s₂ ≤ t →
      (st s₂ u).root ≤ (st s₁ u).root := by
    intro u s₁ s₂ h12 h2t
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
    clear h12
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      rw [← Nat.add_assoc] at h2t ⊢
      have hs := bfs_step_fields G k M (hinv_all (s₁ + d) (by omega)) u
      exact (hs.2.1 ▸ hs.2.2.1).trans (ih (by omega))
  -- Also note: while `root` stays equal to `id r` at rounds `s₁ ≤ s₂ ≤ t`, `parent` stays fixed!
  have hparent_const : ∀ {r u : V} {s₁ s₂ : ℕ}, s₁ ≤ s₂ → s₂ ≤ t →
      (st s₁ u).root = id r → (st s₂ u).root = id r →
      (st s₁ u).parent = (st s₂ u).parent := by
    intro r u s₁ s₂ h12 h2t hs1 hs2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
    clear h12
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← Nat.add_assoc] at h2t hs2 ⊢
      have hmid_le : (st (s₁ + d + 1) u).root ≤ (st (s₁ + d) u).root :=
        hroot_mono u (Nat.le_succ _) h2t
      have hstart_le : (st (s₁ + d) u).root ≤ (st s₁ u).root :=
        hroot_mono u (Nat.le_add_right s₁ d) (by omega)
      have hmid_eq : (st (s₁ + d) u).root = id r := by omega
      have hprev := ih (by omega) hmid_eq
      rw [hprev]
      -- At step `s₁ + d → s₁ + d + 1`, `root` did not decrease, so `parent` is unchanged.
      have hinv := hinv_all (s₁ + d) (by omega)
      obtain ⟨htag0, hroot_eq, _, _, _⟩ := bfs_step_fields G k M hinv u
      have hmsgs := decoded_msgs_eq_of_bounded G k M id (s₁ + d) u hinv.fields
      have hsync_empty :
          (((G.neighborFinset u).val.map fun w => congestSendMsg (st (s₁ + d) w)).filter
            fun m => decide (m.tag = 1 ∧ 1 ≤ m.f2)) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro m hm
        rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
        dsimp only [st]; simp [htag0 w hw]
      have hbfs_all :
          (((G.neighborFinset u).val.map fun w => congestSendMsg (st (s₁ + d) w)).filter
            fun m => decide (m.tag = 0)) =
          (G.neighborFinset u).val.map fun w => congestSendMsg (st (s₁ + d) w) := by
        rw [Multiset.filter_eq_self]
        intro m hm
        rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
        dsimp only [st]; simp [htag0 w hw]
      have hnot_lt : ¬ foldMin (st (s₁ + d) u).root
          (((G.neighborFinset u).val.map fun w => congestSendMsg (st (s₁ + d) w)).map
            CongestMsg.f2) < (st (s₁ + d) u).root := by
        dsimp only [st] at hroot_eq hs2 hmid_eq ⊢
        rw [← hroot_eq, hs2, hmid_eq]; exact lt_irrefl _
      change (st (s₁ + d) u).parent = (congestRecv k M (s₁ + d) (st (s₁ + d) u) _).parent
      rw [congestRecv_of_bfs (hinv.allBfs u)]
      dsimp only [st] at hsync_empty hbfs_all hnot_lt ⊢
      rw [hmsgs, hsync_empty]
      simp only [Multiset.map_zero, foldMax_zero, Nat.not_le_of_lt Nat.zero_lt_one,
        ↓reduceIte, hbfs_all, hnot_lt]
      split_ifs <;> rfl
  -- Now prove by strong induction on `G.dist v_r u` that EVERY `u : V` has a `done` round `≤ t + 1`
  -- with `root = id v_r` (and for `u ≠ v_r`, strictly `≤ t`), AND `v_r` gets `subMaxDepth ≥ ecc`!
  obtain ⟨hvr_root, hvr_d0, hvr_d1, hvr_e0, hvr_e1⟩ := hexit_spec v_r hexit
  have hall_done : ∀ d : ℕ, ∀ u : V, G.dist v_r u = d →
      ∃ s : ℕ, s ≤ t + 1 ∧ (u ≠ v_r → s ≤ t) ∧
        (st s u).root = id v_r ∧ (st s u).done = true ∧
        (s = 0 ∨ (st (s - 1) u).done = false) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro u hdu
      by_cases h0 : d = 0
      · subst h0
        obtain rfl : v_r = u := hconn.dist_eq_zero_iff.mp hdu
        have hvr_root1 : (st (t + 1) v_r).root = id v_r :=
          (htrans t le_rfl v_r hvr_d0 hvr_d1).1.trans hvr_root
        exact ⟨t + 1, le_rfl, fun h => absurd rfl h, hvr_root1, hvr_d1, Or.inr hvr_d0⟩
      · have huv : u ≠ v_r := by
          intro h; subst h; rw [SimpleGraph.dist_self] at hdu; exact h0 hdu.symm
        obtain ⟨p0, hp0_adj, hp0_dist⟩ : ∃ p0 : V, G.Adj u p0 ∧ G.dist v_r p0 + 1 = d := by
          obtain ⟨walk, hwalk⟩ := hconn.exists_walk_length_eq_dist u v_r
          cases walk with
          | nil =>
            simp only [SimpleGraph.Walk.length_nil] at hwalk
            rw [SimpleGraph.dist_comm] at hdu; omega
          | @cons _ w _ hadj q =>
            refine ⟨w, hadj, ?_⟩
            have hq : G.dist w v_r ≤ q.length := G.dist_le q
            have h1 : G.dist w u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
            have htri := hconn.dist_triangle (u := v_r) (v := w) (w := u)
            simp only [SimpleGraph.Walk.length_cons] at hwalk
            rw [SimpleGraph.dist_comm] at hwalk hq
            omega
        obtain ⟨sp0, hsp0_le, _, hsp0_root, hsp0_d1, hsp0_d0⟩ :=
          ih (d - 1) (by omega) p0 (by omega)
        have hsp0_pos : 1 ≤ sp0 := by
          rcases hsp0_d0 with rfl | _
          · exfalso; exact Bool.false_ne_true hsp0_d1
          · by_contra h; have : sp0 = 0 := by omega
            subst this; exact Bool.false_ne_true hsp0_d1
        have hsp0_d0' : (st (sp0 - 1) p0).done = false := by
          rcases hsp0_d0 with h | h
          · omega
          · exact h
        have htr0 := htrans (sp0 - 1) (by omega) p0 hsp0_d0' (by rwa [Nat.sub_add_cancel hsp0_pos])
        have hp0_root_prev : (st (sp0 - 1) p0).root = id v_r := by
          have := htr0.1
          rw [Nat.sub_add_cancel hsp0_pos] at this
          exact this.symm.trans hsp0_root
        have hu_root_prev : (st (sp0 - 1) u).root = id v_r :=
          (htr0.2.2.1 u hp0_adj.symm).trans hp0_root_prev
        -- Now `u` has `root = id v_r ≠ id u` at `sp0 - 1 ≤ t`, so `u` has a parent `p` with
        -- `G.dist v_r p = d - 1 < d`!
        have hu_ne_id : (st (sp0 - 1) u).root ≠ id u := by
          rw [hu_root_prev]; intro h; exact huv (hid.injective h.symm)
        obtain ⟨p, hp_adj, hp_id, hp_dist⟩ :=
          ((hinv_all (sp0 - 1) (by omega)).parent_spec u).2 hu_ne_id
        have hdp : G.dist v_r p = d - 1 := by
          have := hp_dist v_r hu_root_prev.symm
          omega
        obtain ⟨sp, hsp_le, _, hsp_root, hsp_d1, hsp_d0⟩ := ih (d - 1) (by omega) p hdp
        have hsp_pos : 1 ≤ sp := by
          by_contra h; have : sp = 0 := by omega
          subst this; exact Bool.false_ne_true hsp_d1
        have hsp_d0' : (st (sp - 1) p).done = false := by
          rcases hsp_d0 with h | h
          · omega
          · exact h
        have htrp := htrans (sp - 1) (by omega) p hsp_d0' (by rwa [Nat.sub_add_cancel hsp_pos])
        have hp_root_prev : (st (sp - 1) p).root = id v_r := by
          have := htrp.1
          rw [Nat.sub_add_cancel hsp_pos] at this
          exact this.symm.trans hsp_root
        have hu_root_sp : (st (sp - 1) u).root = id v_r :=
          (htrp.2.2.1 u hp_adj.symm).trans hp_root_prev
        have hu_par_eq : (st (sp - 1) u).parent = id p := by
          by_cases hle : sp0 - 1 ≤ sp - 1
          · rw [← hparent_const hle (by omega) hu_root_prev hu_root_sp, ← hp_id]
          · rw [hparent_const (by omega) (by omega) hu_root_sp hu_root_prev, ← hp_id]
        have hu_done_sp : (st (sp - 1) u).done = true :=
          (htrp.2.2.2 u hp_adj.symm hu_par_eq).1
        have hd_le_sp : d ≤ sp - 1 := by
          obtain ⟨rp, hrp_id, hrp_dist, _, hrp_age⟩ :=
            (hinv_all (sp - 1) (by omega)).root_exists p
          obtain rfl : v_r = rp := (hid.injective (hrp_id.trans hp_root_prev)).symm
          have hage := htrp.2.1
          dsimp only [st] at hrp_dist hrp_age hage
          omega
        have hex_done2 : ∃ s, d ≤ s ∧ s ≤ sp - 1 ∧ (st s u).done = true :=
          ⟨sp - 1, hd_le_sp, le_rfl, hu_done_sp⟩
        let s2 := Nat.find hex_done2
        have hs2_spec := Nat.find_spec hex_done2
        have hs2_root : (st s2 u).root = id v_r := by
          have hle1 : (st s2 u).root ≤ id v_r :=
            (hinv_all s2 (by omega)).root_le_dist u v_r (by omega)
          have hge1 : (st (sp - 1) u).root ≤ (st s2 u).root :=
            hroot_mono u hs2_spec.2.1 (by omega)
          omega
        have hs2_prev : (st (s2 - 1) u).done = false := by
          by_cases hd_eq : s2 = d
          · obtain ⟨ru, hru_id, hru_dist, _, hru_age⟩ := (hinv_all s2 (by omega)).root_exists u
            obtain rfl : v_r = ru := (hid.injective (hru_id.trans hs2_root)).symm
            have hs2_pos : 1 ≤ s2 := by omega
            have hinv_p := hinv_all (s2 - 1) (by omega)
            obtain ⟨htag0, hroot_eq, hmin_le, _, _⟩ := bfs_step_fields G k M hinv_p u
            have hlt_root : (st s2 u).root < (st (s2 - 1) u).root := by
              by_contra hge
              push Not at hge
              have heq_p : (st (s2 - 1) u).root = id v_r := by
                rw [Nat.sub_add_cancel hs2_pos] at hroot_eq
                dsimp only [st] at hroot_eq hmin_le hge hs2_root ⊢
                omega
              obtain ⟨r0, hr0_id, hr0_dist, hr0_le, _⟩ := hinv_p.root_exists u
              obtain rfl : v_r = r0 := (hid.injective (hr0_id.trans heq_p)).symm
              omega
            have hmsgs := decoded_msgs_eq_of_bounded G k M id (s2 - 1) u hinv_p.fields
            have hsync_empty :
                (((G.neighborFinset u).val.map fun w => congestSendMsg (st (s2 - 1) w)).filter
                  fun m => decide (m.tag = 1 ∧ 1 ≤ m.f2)) = 0 := by
              rw [Multiset.filter_eq_nil]
              intro m hm
              rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
              dsimp only [st]; simp [htag0 w hw]
            have hbfs_all :
                (((G.neighborFinset u).val.map fun w => congestSendMsg (st (s2 - 1) w)).filter
                  fun m => decide (m.tag = 0)) =
                (G.neighborFinset u).val.map fun w => congestSendMsg (st (s2 - 1) w) := by
              rw [Multiset.filter_eq_self]
              intro m hm
              rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
              dsimp only [st]; simp [htag0 w hw]
            have hdone_f : (st s2 u).done = false := by
              have hs2_eq : s2 = (s2 - 1) + 1 := (Nat.sub_add_cancel hs2_pos).symm
              rw [hs2_eq]
              change (congestRecv k M (s2 - 1) (st (s2 - 1) u) _).done = false
              rw [congestRecv_of_bfs (hinv_p.allBfs u)]
              dsimp only [st] at hsync_empty hbfs_all hroot_eq hlt_root ⊢
              rw [hmsgs, hsync_empty]
              simp only [Multiset.map_zero, foldMax_zero,
                Nat.not_le_of_lt Nat.zero_lt_one, ↓reduceIte, hbfs_all]
              rw [← hs2_eq] at hroot_eq
              rw [← hroot_eq]
              simp only [hlt_root, ↓reduceIte]
            exact absurd (hdone_f.symm.trans hs2_spec.2.2) Bool.false_ne_true
          · have hlt : s2 - 1 < s2 := by omega
            have hnot := Nat.find_min hex_done2 hlt
            exact Bool.eq_false_iff.mpr fun hd => hnot ⟨by omega, by omega, hd⟩
        exact ⟨s2, by omega, fun _ => by omega, hs2_root, hs2_spec.2.2, Or.inr hs2_prev⟩
  -- Deduce `v_r = vMin` immediately by applying `hall_done` to `vMin`!
  have hvr_eq : v_r = vMin := by
    obtain ⟨sv, hsv_le, _, hsv_root, _, _⟩ := hall_done (G.dist v_r vMin) vMin rfl
    have hle1 : (st sv vMin).root ≤ id vMin := by
      cases sv with
      | zero => exact le_rfl
      | succ sv' =>
        have hinv_s := hinv_all sv' (by omega)
        have h1 := (bfs_step_fields G k M hinv_s vMin).2.1 ▸
          (bfs_step_fields G k M hinv_s vMin).2.2.1
        have h2 : (st sv' vMin).root ≤ id vMin := hinv_s.root_le_dist vMin vMin (by simp)
        exact h1.trans h2
    have hle2 : id vMin ≤ id v_r := hvMin v_r
    rw [hsv_root] at hle1
    exact hid.injective (le_antisymm hle1 hle2)
  subst v_r
  -- Deduce `(st (t + 1) vMin).subMaxDepth = eccentricity G vMin`!
  have hroot_ge_vMin : ∀ s ≤ t, ∀ u : V, id vMin ≤ (st s u).root := by
    intro s hs u
    obtain ⟨r, hr_id, _, _, _⟩ := (hinv_all s hs).root_exists u
    rw [← hr_id]
    exact hvMin r
  have hdone_sticky : ∀ {s₁ s₂ : ℕ} {u : V}, s₁ ≤ s₂ → s₂ ≤ t →
      (st s₁ u).root = id vMin → (st s₁ u).done = true →
      (st s₂ u).root = id vMin ∧ (st s₂ u).done = true ∧
      (st s₂ u).subMaxDepth = (st s₁ u).subMaxDepth ∧ (st s₂ u).parent = (st s₁ u).parent := by
    intro s₁ s₂ u h12 h2t hr1 hd1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
    clear h12
    induction d with
    | zero => exact ⟨hr1, hd1, rfl, rfl⟩
    | succ d ih =>
      obtain ⟨hrm, hdm, hsm, hpm⟩ := ih (by omega)
      have hinv := hinv_all (s₁ + d) (by omega)
      obtain ⟨htag0, _, _, _, hmin_or⟩ := bfs_step_fields G k M hinv u
      have hmin_ge : id vMin ≤ foldMin (st (s₁ + d) u).root
          (((G.neighborFinset u).val.map fun w => congestSendMsg (st (s₁ + d) w)).map
            CongestMsg.f2) := by
        rcases hmin_or with h | ⟨w, _, hw⟩
        · rw [h, hrm]
        · rw [← hw]; exact hroot_ge_vMin (s₁ + d) (by omega) w
      have hnot_lt : ¬ foldMin (st (s₁ + d) u).root
          (((G.neighborFinset u).val.map fun w => congestSendMsg (st (s₁ + d) w)).map
            CongestMsg.f2) < (st (s₁ + d) u).root := by omega
      have hmsgs := decoded_msgs_eq_of_bounded G k M id (s₁ + d) u hinv.fields
      have hsync_empty :
          (((G.neighborFinset u).val.map fun w => congestSendMsg (st (s₁ + d) w)).filter
            fun m => decide (m.tag = 1 ∧ 1 ≤ m.f2)) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro m hm
        rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
        dsimp only [st]; simp [htag0 w hw]
      have hbfs_all :
          (((G.neighborFinset u).val.map fun w => congestSendMsg (st (s₁ + d) w)).filter
            fun m => decide (m.tag = 0)) =
          (G.neighborFinset u).val.map fun w => congestSendMsg (st (s₁ + d) w) := by
        rw [Multiset.filter_eq_self]
        intro m hm
        rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
        dsimp only [st]; simp [htag0 w hw]
      have hstep_eq : st (s₁ + d + 1) u =
          { st (s₁ + d) u with age := (st (s₁ + d) u).age + 1 } := by
        change congestRecv k M (s₁ + d) (st (s₁ + d) u) _ = _
        have hph0 := hinv.allBfs u
        rw [congestRecv_of_bfs hph0]
        dsimp only [st] at hsync_empty hbfs_all hnot_lt hdm ⊢
        rw [hmsgs, hsync_empty]
        simp only [Multiset.map_zero, foldMax_zero, Nat.not_le_of_lt Nat.zero_lt_one,
          ↓reduceIte, hbfs_all, hnot_lt, hdm, hph0]
      rw [← Nat.add_assoc, hstep_eq]
      exact ⟨hrm, hdm, hsm, hpm⟩
  have hsub_ge_dist : ∀ u : V, G.dist vMin u ≤ (st (t + 1) vMin).subMaxDepth := by
    -- Induction on `G.dist vMin u`: `(st s_u u).subMaxDepth ≤ (st (t + 1) vMin).subMaxDepth`.
    suffices h : ∀ d : ℕ, ∀ u : V, G.dist vMin u = d →
        ∀ s : ℕ, s ≤ t + 1 → (st s u).root = id vMin → (st s u).done = true →
        (s = 0 ∨ (st (s - 1) u).done = false) →
        (st s u).subMaxDepth ≤ (st (t + 1) vMin).subMaxDepth by
      intro u
      obtain ⟨s, hs_le, hne_le, hs_root, hs_d1, hs_d0⟩ := hall_done (G.dist vMin u) u rfl
      have hd_le : G.dist vMin u ≤ (st s u).subMaxDepth := by
        by_cases hu : u = vMin
        · subst u; simp
        · have hs_t : s ≤ t := hne_le hu
          obtain ⟨r, hr_id, hr_dist, _, _⟩ := (hinv_all s hs_t).root_exists u
          obtain rfl : vMin = r := (hid.injective (hr_id.trans hs_root)).symm
          exact hr_dist ▸ (hinv_all s hs_t).depth_le_subMax u
      exact hd_le.trans (h (G.dist vMin u) u rfl s hs_le hs_root hs_d1 hs_d0)
    intro d
    induction d with
    | zero =>
      intro u hdu s hs_le _ hs_d1 _
      obtain rfl : vMin = u := hconn.dist_eq_zero_iff.mp hdu
      by_cases hst : s = t + 1
      · subst hst; exact le_rfl
      · exfalso
        have hs_t : s ≤ t := by omega
        have hst1 := (hdone_sticky hs_t le_rfl (by
          have h1 := (hinv_all s hs_t).root_le_dist vMin vMin (by simp)
          have h2 := hroot_ge_vMin s hs_t vMin
          omega) hs_d1).2.1
        rw [hvr_d0] at hst1
        exact Bool.false_ne_true hst1
    | succ d ih =>
      intro u hdu s hs_le hs_root hs_d1 hs_d0
      have huv : u ≠ vMin := by
        intro h; subst h; rw [SimpleGraph.dist_self] at hdu; omega
      have hs_t : s ≤ t := by
        -- `u ≠ vMin` cannot exit at `t + 1`, wait we only know `s ≤ t + 1`; if `s = t + 1` we'd
        -- still have `s - 1 = t` with `root = id vMin`! Better: if `s = t + 1`, use `s - 1`?
        -- Actually we already know from `hall_done` that `u` has a parent `p` with `dist = d`
        -- whose first `done` round `sp` is `> s`! Let's get `p` at `s - 1`:
        by_contra hgt
        have hseq : s = t + 1 := by omega
        subst hseq
        have htr := htrans t le_rfl u (hs_d0.resolve_left (by omega)) hs_d1
        have hu_root_t : (st t u).root = id vMin := htr.1.symm.trans hs_root
        have hu_ne : (st t u).root ≠ id u := by
          rw [hu_root_t]; intro h; exact huv (hid.injective h.symm)
        obtain ⟨p, hp_adj, hp_id, hp_dist⟩ := ((hinv_all t le_rfl).parent_spec u).2 hu_ne
        have hdp : G.dist vMin p = d := by have := hp_dist vMin hu_root_t.symm; omega
        obtain ⟨sp, hsp_le, _, hsp_root, hsp_d1, hsp_d0⟩ := hall_done d p hdp
        have hsp_pos : 1 ≤ sp := by
          by_contra h; have : sp = 0 := by omega
          subst this; exact Bool.false_ne_true hsp_d1
        have hsp_d0' : (st (sp - 1) p).done = false := hsp_d0.resolve_left (by omega)
        have htrp := htrans (sp - 1) (by omega) p hsp_d0' (by rwa [Nat.sub_add_cancel hsp_pos])
        have hp_root_prev : (st (sp - 1) p).root = id vMin := by
          have := htrp.1; rw [Nat.sub_add_cancel hsp_pos] at this; exact this.symm.trans hsp_root
        have hu_root_sp : (st (sp - 1) u).root = id vMin :=
          (htrp.2.2.1 u hp_adj.symm).trans hp_root_prev
        have hu_par : (st (sp - 1) u).parent = id p := by
          rw [hparent_const (by omega) le_rfl hu_root_sp hu_root_t, ← hp_id]
        have hu_done_sp : (st (sp - 1) u).done = true := (htrp.2.2.2 u hp_adj.symm hu_par).1
        have hu_done_t := (hdone_sticky (by omega) le_rfl hu_root_sp hu_done_sp).2.1
        rcases hs_d0 with h | h
        · omega
        · rw [Nat.add_sub_cancel] at h
          rw [hu_done_t] at h; exact Bool.false_ne_true h.symm
      have hu_ne : (st s u).root ≠ id u := by
        rw [hs_root]; intro h; exact huv (hid.injective h.symm)
      obtain ⟨p, hp_adj, hp_id, hp_dist⟩ := ((hinv_all s hs_t).parent_spec u).2 hu_ne
      have hdp : G.dist vMin p = d := by have := hp_dist vMin hs_root.symm; omega
      obtain ⟨sp, hsp_le, _, hsp_root, hsp_d1, hsp_d0⟩ := hall_done d p hdp
      have hsp_pos : 1 ≤ sp := by
        by_contra h; have : sp = 0 := by omega
        subst this; exact Bool.false_ne_true hsp_d1
      have hsp_d0' : (st (sp - 1) p).done = false := hsp_d0.resolve_left (by omega)
      have htrp := htrans (sp - 1) (by omega) p hsp_d0' (by rwa [Nat.sub_add_cancel hsp_pos])
      have hp_root_prev : (st (sp - 1) p).root = id vMin := by
        have := htrp.1; rw [Nat.sub_add_cancel hsp_pos] at this; exact this.symm.trans hsp_root
      have hu_root_sp : (st (sp - 1) u).root = id vMin :=
        (htrp.2.2.1 u hp_adj.symm).trans hp_root_prev
      have hu_par : (st (sp - 1) u).parent = id p := by
        by_cases hle : s ≤ sp - 1
        · exact (hdone_sticky hle (by omega) hs_root hs_d1).2.2.2.trans hp_id.symm
        · exact (hparent_const (by omega) hs_t hu_root_sp hs_root).trans hp_id.symm
      have hsp_ge_s : s ≤ sp - 1 := by
        by_contra hlt
        have hle : sp - 1 ≤ s - 1 := by omega
        have hdone_prev : (st (sp - 1) u).done = true := (htrp.2.2.2 u hp_adj.symm hu_par).1
        have hdone_s1 := (hdone_sticky hle (by omega) hu_root_sp hdone_prev).2.1
        rcases hs_d0 with rfl | h
        · exact Bool.false_ne_true hs_d1
        · rw [hdone_s1] at h; exact Bool.false_ne_true h.symm
      have hsub_u_eq : (st (sp - 1) u).subMaxDepth = (st s u).subMaxDepth :=
        (hdone_sticky hsp_ge_s (by omega) hs_root hs_d1).2.2.1
      have hsub_le_p : (st s u).subMaxDepth ≤ (st sp p).subMaxDepth := by
        rw [← hsub_u_eq]
        have := (htrp.2.2.2 u hp_adj.symm hu_par).2
        rwa [Nat.sub_add_cancel hsp_pos] at this
      exact hsub_le_p.trans (ih p hdp sp hsp_le hsp_root hsp_d1 hsp_d0)
  have hsub_le_ecc : (st (t + 1) vMin).subMaxDepth ≤ eccentricity G vMin := by
    have hinv := hinv_all t le_rfl
    obtain ⟨htag0, _, _, _, _⟩ := bfs_step_fields G k M hinv vMin
    have hmsgs := decoded_msgs_eq_of_bounded G k M id t vMin hinv.fields
    have hsync_empty :
        (((G.neighborFinset vMin).val.map fun w => congestSendMsg (st t w)).filter
          fun m => decide (m.tag = 1 ∧ 1 ≤ m.f2)) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro m hm
      rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
      dsimp only [st]; simp [htag0 w hw]
    have hbfs_all :
        (((G.neighborFinset vMin).val.map fun w => congestSendMsg (st t w)).filter
          fun m => decide (m.tag = 0)) =
        (G.neighborFinset vMin).val.map fun w => congestSendMsg (st t w) := by
      rw [Multiset.filter_eq_self]
      intro m hm
      rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
      dsimp only [st]; simp [htag0 w hw]
    have hfold_le :
        foldMax (st t vMin).depth
          ((((G.neighborFinset vMin).val.map fun w => congestSendMsg (st t w)).filter
            fun m => decide (m.f2 = (st t vMin).root ∧ m.f3 = (st t vMin).myId)).map
            CongestMsg.f4) ≤ eccentricity G vMin := by
      have hd0 : (st t vMin).depth = 0 := ((hinv.parent_spec vMin).1 hvr_root).2
      refine foldMax_le (by rw [hd0]; exact Nat.zero_le _) fun x hx => ?_
      rcases Multiset.mem_map.mp hx with ⟨m, hm, rfl⟩
      rcases Multiset.mem_filter.mp hm with ⟨hmb, hmc⟩
      rcases Multiset.mem_map.mp hmb with ⟨w, _, rfl⟩
      have hwf2 : (congestSendMsg (st t w)).f2 = (st t w).root := by
        rw [congestSendMsg_of_bfs (hinv.allBfs w)]
      have hwf4 : (congestSendMsg (st t w)).f4 = (st t w).subMaxDepth := by
        rw [congestSendMsg_of_bfs (hinv.allBfs w)]
      rw [hwf2, hvr_root] at hmc
      rw [hwf4]
      exact hinv.subMax_le w vMin (decide_eq_true_eq.mp hmc).1.symm
    change (congestRecv k M t (st t vMin) _).subMaxDepth ≤ eccentricity G vMin
    rw [congestRecv_of_bfs (hinv.allBfs vMin)]
    dsimp only [st] at hsync_empty hbfs_all hfold_le ⊢
    rw [hmsgs, hsync_empty]
    have hsync0 : foldMax 0 (Multiset.map CongestMsg.f2 (0 : Multiset CongestMsg)) = 0 := by
      simp [foldMax_zero]
    rw [hsync0]
    simp only [Nat.not_le_of_lt Nat.zero_lt_one, ↓reduceIte, hbfs_all]
    split_ifs
    · have hmin_ge : id vMin ≤ foldMin (st t vMin).root
          (((G.neighborFinset vMin).val.map fun w => congestSendMsg (st t w)).map
            fun x => x.f2) := by
        rcases (bfs_step_fields G k M hinv vMin).2.2.2.2 with h | ⟨w, _, hw⟩
        · rw [h, hvr_root]
        · rw [← hw]; exact hroot_ge_vMin t le_rfl w
      dsimp only [st] at hmin_ge hvr_root
      omega
    · exact hinv.subMax_le vMin vMin hvr_root.symm
    · exact Nat.zero_le _
    · exact hfold_le
    · exact hfold_le
    · exact hfold_le
  have hsub_eq : (st (t + 1) vMin).subMaxDepth = eccentricity G vMin := by
    apply le_antisymm hsub_le_ecc
    obtain ⟨z, hz⟩ := exists_dist_eq_eccentricity G hconn vMin
    rw [← hz]
    exact hsub_ge_dist z
  have hD'_le_M : eccentricity G vMin ≤ M :=
    ((eccentricity_le_diam G hconn vMin).trans (Nat.le_of_lt (diam_lt_card G hconn))).trans
      (card_le_of_uniqueIdBound hid)
  have hother_done : ∀ u : V, u ≠ vMin →
      (st t u).root = id vMin ∧ (st t u).done = true ∧
      st (t + 1) u = { st t u with age := (st t u).age + 1 } := by
    intro u hu
    obtain ⟨su, _, hsu_t, hsu_root, hsu_d1, _⟩ := hall_done (G.dist vMin u) u rfl
    obtain ⟨hrm, hdm, _, _⟩ := hdone_sticky (hsu_t hu) le_rfl hsu_root hsu_d1
    have hinv := hinv_all t le_rfl
    obtain ⟨htag0, _, _, _, hmin_or⟩ := bfs_step_fields G k M hinv u
    have hmin_ge : id vMin ≤ foldMin (st t u).root
        (((G.neighborFinset u).val.map fun w => congestSendMsg (st t w)).map CongestMsg.f2) := by
      rcases hmin_or with h | ⟨w, _, hw⟩
      · rw [h, hrm]
      · rw [← hw]; exact hroot_ge_vMin t le_rfl w
    have hnot_lt : ¬ foldMin (st t u).root
        (((G.neighborFinset u).val.map fun w => congestSendMsg (st t w)).map CongestMsg.f2) <
        (st t u).root := by omega
    have hmsgs := decoded_msgs_eq_of_bounded G k M id t u hinv.fields
    have hsync_empty :
        (((G.neighborFinset u).val.map fun w => congestSendMsg (st t w)).filter
          fun m => decide (m.tag = 1 ∧ 1 ≤ m.f2)) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro m hm
      rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
      dsimp only [st]; simp [htag0 w hw]
    have hbfs_all :
        (((G.neighborFinset u).val.map fun w => congestSendMsg (st t w)).filter
          fun m => decide (m.tag = 0)) =
        (G.neighborFinset u).val.map fun w => congestSendMsg (st t w) := by
      rw [Multiset.filter_eq_self]
      intro m hm
      rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
      dsimp only [st]; simp [htag0 w hw]
    have hstep_eq : st (t + 1) u = { st t u with age := (st t u).age + 1 } := by
      change congestRecv k M t (st t u) _ = _
      have hph0 := hinv.allBfs u
      rw [congestRecv_of_bfs hph0]
      dsimp only [st] at hsync_empty hbfs_all hnot_lt hdm ⊢
      rw [hmsgs, hsync_empty]
      simp only [Multiset.map_zero, foldMax_zero, Nat.not_le_of_lt Nat.zero_lt_one,
        ↓reduceIte, hbfs_all, hnot_lt, hdm, hph0]
    exact ⟨hrm, hdm, hstep_eq⟩
  have hfields_next : ∀ u : V, StateFieldsBounded M (st (t + 1) u) := by
    intro u
    by_cases hu : u = vMin
    · subst u
      have hfu := (hinv_all t le_rfl).fields vMin
      by_cases h0 : eccentricity G vMin = 0
      · obtain ⟨hph, _⟩ := hvr_e0 (hsub_eq.trans h0)
        have hinv := hinv_all t le_rfl
        have hrec_v : st (t + 1) vMin =
            { st t vMin with
              age := (st t vMin).age + 1
              done := true
              subMaxDepth := 0
              inS := true
              phase := .halted } := by
          obtain ⟨htag0, _, _, _, _⟩ := bfs_step_fields G k M hinv vMin
          have hmsgs := decoded_msgs_eq_of_bounded G k M id t vMin hinv.fields
          have hsync_empty :
              (((G.neighborFinset vMin).val.map fun w => congestSendMsg (st t w)).filter
                fun m => decide (m.tag = 1 ∧ 1 ≤ m.f2)) = 0 := by
            rw [Multiset.filter_eq_nil]
            intro m hm
            rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
            dsimp only [st]; simp [htag0 w hw]
          have hbfs_all :
              (((G.neighborFinset vMin).val.map fun w => congestSendMsg (st t w)).filter
                fun m => decide (m.tag = 0)) =
              (G.neighborFinset vMin).val.map fun w => congestSendMsg (st t w) := by
            rw [Multiset.filter_eq_self]
            intro m hm
            rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
            dsimp only [st]; simp [htag0 w hw]
          change congestRecv k M t (st t vMin) _ = _
          change (congestRecv k M t (st t vMin) _).phase = .halted at hph
          rw [congestRecv_of_bfs (hinv.allBfs vMin)] at hph ⊢
          dsimp only [st] at hsync_empty hbfs_all hph ⊢
          rw [hmsgs, hsync_empty] at hph ⊢
          simp only [Multiset.map_zero, foldMax_zero,
            Nat.not_le_of_lt Nat.zero_lt_one, ↓reduceIte, hbfs_all, hinv.allBfs vMin] at hph ⊢
          split_ifs at hph ⊢
          rfl
        rw [hrec_v]
        exact ⟨hfu.1, hfu.2.1, hfu.2.2.1, Nat.zero_le _, hfu.2.2.2.2.1, hfu.2.2.2.2.2.1,
          hfu.2.2.2.2.2.2.1, hfu.2.2.2.2.2.2.2.1, hfu.2.2.2.2.2.2.2.2⟩
      · obtain ⟨hph, _, _, _⟩ := hvr_e1 (by omega)
        have hinv := hinv_all t le_rfl
        have hrec_v : st (t + 1) vMin =
            { st t vMin with
              age := (st t vMin).age + 1
              done := true
              subMaxDepth := eccentricity G vMin
              knownD' := eccentricity G vMin
              countdown := eccentricity G vMin
              inS := true
              phase := .sync } := by
          obtain ⟨htag0, _, _, _, _⟩ := bfs_step_fields G k M hinv vMin
          have hmsgs := decoded_msgs_eq_of_bounded G k M id t vMin hinv.fields
          have hsync_empty :
              (((G.neighborFinset vMin).val.map fun w => congestSendMsg (st t w)).filter
                fun m => decide (m.tag = 1 ∧ 1 ≤ m.f2)) = 0 := by
            rw [Multiset.filter_eq_nil]
            intro m hm
            rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
            dsimp only [st]; simp [htag0 w hw]
          have hbfs_all :
              (((G.neighborFinset vMin).val.map fun w => congestSendMsg (st t w)).filter
                fun m => decide (m.tag = 0)) =
              (G.neighborFinset vMin).val.map fun w => congestSendMsg (st t w) := by
            rw [Multiset.filter_eq_self]
            intro m hm
            rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
            dsimp only [st]; simp [htag0 w hw]
          have hstep_single :
              ∃ res : CongestAlgState, st (t + 1) vMin = res ∧
                (res.phase = .sync →
                  res = { st t vMin with
                    age := (st t vMin).age + 1
                    done := true
                    subMaxDepth := res.subMaxDepth
                    knownD' := res.subMaxDepth
                    countdown := res.subMaxDepth
                    inS := true
                    phase := .sync }) := by
            refine ⟨st (t + 1) vMin, rfl, fun hps => ?_⟩
            have hrec_raw : st (t + 1) vMin = congestRecv k M t (st t vMin)
                ((G.neighborFinset vMin).val.map fun w =>
                  (congestApproxBroadcast k M).send t (st t w)) := rfl
            have hstep_eval : st (t + 1) vMin =
                let bfsMsgs := (G.neighborFinset vMin).val.map fun w => congestSendMsg (st t w)
                let minRoot := foldMin (st t vMin).root (bfsMsgs.map CongestMsg.f2)
                if minRoot < (st t vMin).root then
                  { st t vMin with
                    root := minRoot
                    parent := foldMin M
                      ((bfsMsgs.filter fun m => decide (m.f2 = minRoot)).map CongestMsg.f1)
                    depth := t + 1
                    age := 0
                    done := false
                    subMaxDepth := t + 1 }
                else if (st t vMin).done then
                  { st t vMin with age := (st t vMin).age + 1 }
                else
                  let children := bfsMsgs.filter fun m =>
                    decide (m.f2 = (st t vMin).root ∧ m.f3 = (st t vMin).myId)
                  let newSubMax := foldMax (st t vMin).depth (children.map CongestMsg.f4)
                  let allDone := (children.filter fun m => !m.flag) == 0
                  if 1 ≤ (st t vMin).age ∧ allDone then
                    if (st t vMin).root = (st t vMin).myId then
                      if newSubMax = 0 then
                        { st t vMin with
                          age := (st t vMin).age + 1
                          done := true
                          subMaxDepth := 0
                          inS := true
                          phase := .halted }
                      else
                        { st t vMin with
                          age := (st t vMin).age + 1
                          done := true
                          subMaxDepth := newSubMax
                          knownD' := newSubMax
                          countdown := newSubMax
                          inS := true
                          phase := .sync }
                    else
                      { st t vMin with
                        age := (st t vMin).age + 1, done := true, subMaxDepth := newSubMax }
                  else
                    { st t vMin with age := (st t vMin).age + 1, subMaxDepth := newSubMax } := by
              rw [hrec_raw, congestRecv_of_bfs (hinv.allBfs vMin)]
              dsimp only [st] at hsync_empty hbfs_all ⊢
              rw [hmsgs, hsync_empty]
              simp only [Multiset.map_zero, foldMax_zero,
                Nat.not_le_of_lt Nat.zero_lt_one, ↓reduceIte, hbfs_all]
            rw [hstep_eval] at hps ⊢
            dsimp only at hps ⊢
            split_ifs at hps ⊢ <;>
              first | rfl | (dsimp only at hps; rw [hinv.allBfs vMin] at hps; cases hps)
          obtain ⟨res, hres_eq, hres_imp⟩ := hstep_single
          have h1 := hres_imp (hres_eq ▸ hph)
          rw [← hres_eq, hsub_eq] at h1
          exact h1
        rw [hrec_v]
        exact ⟨hfu.1, hfu.2.1, hfu.2.2.1, hD'_le_M, hD'_le_M, hD'_le_M,
          hfu.2.2.2.2.2.2.1, hfu.2.2.2.2.2.2.2.1, hfu.2.2.2.2.2.2.2.2⟩
    · rw [(hother_done u hu).2.2]
      exact (hinv_all t le_rfl).fields u
  refine ⟨rfl, hsub_eq, fun h0 => hvr_e0 (hsub_eq.trans h0), fun h1 => ?_, hfields_next,
    fun u hu => ?_⟩
  · obtain ⟨hph, hkd, hcd, hin⟩ := hvr_e1 (hsub_eq ▸ h1)
    exact ⟨hph, hkd.trans hsub_eq, hcd.trans hsub_eq, hin⟩
  · obtain ⟨hrm, hdm, hst_eq⟩ := hother_done u hu
    change (st (t + 1) u).phase = .bfs ∧ (st (t + 1) u).inS = false ∧
      (st (t + 1) u).root = id vMin ∧ (st (t + 1) u).done = true
    rw [hst_eq]
    exact ⟨(hinv_all t le_rfl).allBfs u, (hinv_all t le_rfl).inS_false u, hrm, hdm⟩

/-- **Liveness of Phase 1**: `vMin` exits `.bfs` at some round `t0` with `1 ≤ t0 ≤ 2 * D' + 2`,
where `D' = eccentricity G vMin`, and `BfsInv` holds for all `s < t0`. -/
theorem phase1_liveness {V : Type*} [Finite V]
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (k M : ℕ) {id : V → ℕ}
    (hid : UniqueIdBound M id) {vMin : V} (hvMin : ∀ u : V, id vMin ≤ id u) :
    let D' := eccentricity G vMin
    ∃ t0 : ℕ, 1 ≤ t0 ∧ t0 ≤ 2 * D' + 2 ∧
      (∀ s < t0, BfsInv G M id ((congestApproxBroadcast k M).state G id) s) ∧
      ((congestApproxBroadcast k M).state G id t0 vMin).phase ≠ .bfs := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let st := (congestApproxBroadcast k M).state G id
  have hmyId : ∀ s v, (st s v).myId = id v := fun s v => congestApprox_myId G k M id s v
  let D' := eccentricity G vMin
  by_contra hno
  dsimp only at hno
  push Not at hno
  -- Show by strong induction on `t` that `BfsInv` holds for ALL `t ≤ 2 * D' + 2`!
  have hinv_all : ∀ t ≤ 2 * D' + 2, BfsInv G M id st t := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      cases t with
      | zero => exact bfsInv_zero G hconn k M hid
      | succ t =>
        have hprev : ∀ s ≤ t, BfsInv G M id st s := fun s hs => ih s (by omega) (by omega)
        have hall_bfs : ∀ u, (st (t + 1) u).phase = .bfs := by
          intro u
          by_contra hne
          have hsafety := phase1_safety_and_depth G hconn k M hid hprev hvMin hne
          have hvm : (st (t + 1) vMin).phase ≠ .bfs := hsafety.1 ▸ hne
          exact hvm (hno (t + 1) (Nat.succ_pos t) ht (fun s hs => hprev s (by omega)))
        exact bfsInv_step G hconn k M hid (hprev t le_rfl) hall_bfs
  -- Now prove by induction on `j = D' - G.dist vMin u` that for all `u` with
  -- `D' - G.dist vMin u ≤ j` and `t = D' + 2 + j`, `(st t u).done = true`!
  have hdone_by : ∀ j : ℕ, ∀ u : V, D' - G.dist vMin u ≤ j →
      ∀ s : ℕ, D' + 2 + j ≤ s → s ≤ 2 * D' + 2 → (st s u).done = true := by
    intro j
    induction j with
    | zero =>
      intro u hju s hs1 hs2
      have hdu : G.dist vMin u = D' := by
        have := dist_le_eccentricity G hconn vMin u
        omega
      -- At `s - 1 ≥ D' + 1`, `u` has `root = id vMin`, `age ≥ 1`, and NO children!
      have hstep_done : ∀ r : ℕ, D' + 1 ≤ r → r < 2 * D' + 2 → (st (r + 1) u).done = true := by
        intro r hr1 hr2
        have hinv := hinv_all r (by omega)
        have hu_root : (st r u).root = id vMin := by
          have h1 := hinv.root_le_dist u vMin (by omega)
          obtain ⟨z, hz_id, _, _, _⟩ := hinv.root_exists u
          have h2 := hvMin z
          omega
        obtain ⟨z, hz_id, hz_dist, _, hz_age⟩ := hinv.root_exists u
        obtain rfl : vMin = z := (hid.injective (hz_id.trans hu_root)).symm
        have hu_age : 1 ≤ (st r u).age := by omega
        obtain ⟨htag0, _, _, _, hmin_or⟩ := bfs_step_fields G k M hinv u
        have hmsgs := decoded_msgs_eq_of_bounded G k M id r u hinv.fields
        have hsync_empty :
            (((G.neighborFinset u).val.map fun w => congestSendMsg (st r w)).filter
              fun m => decide (m.tag = 1 ∧ 1 ≤ m.f2)) = 0 := by
          rw [Multiset.filter_eq_nil]
          intro m hm
          rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
          dsimp only [st]; simp [htag0 w hw]
        have hbfs_all :
            (((G.neighborFinset u).val.map fun w => congestSendMsg (st r w)).filter
              fun m => decide (m.tag = 0)) =
            (G.neighborFinset u).val.map fun w => congestSendMsg (st r w) := by
          rw [Multiset.filter_eq_self]
          intro m hm
          rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
          dsimp only [st]; simp [htag0 w hw]
        have hnot_lt : ¬ foldMin (st r u).root
            (((G.neighborFinset u).val.map fun w => congestSendMsg (st r w)).map
              CongestMsg.f2) < (st r u).root := by
          rcases hmin_or with h | ⟨w, _, hw⟩
          · rw [h]; exact lt_irrefl _
          · obtain ⟨rw', hrw'_id, _, _, _⟩ := hinv.root_exists w
            have hle_rw := hvMin rw'
            dsimp only [st] at hu_root hrw'_id hw ⊢
            omega
        have hno_child :
            (((G.neighborFinset u).val.map fun w => congestSendMsg (st r w)).filter
              fun m => decide (m.f2 = (st r u).root ∧ m.f3 = (st r u).myId)) = 0 := by
          rw [Multiset.filter_eq_nil]
          intro m hm
          rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
          simp only [congestSendMsg_of_bfs (hinv.allBfs w), hmyId, decide_eq_true_eq, not_and]
          intro hw_root hw_par
          have hw_ne : (st r w).root ≠ id w := by
            rw [hw_root, hu_root]
            intro heq
            obtain rfl : vMin = w := hid.injective heq
            have hpar_vm := ((hinv.parent_spec vMin).1 (hw_root.trans hu_root)).1
            rw [hw_par] at hpar_vm
            obtain rfl : vMin = u := (hid.injective hpar_vm).symm
            exact G.loopless.irrefl vMin ((G.mem_neighborFinset vMin vMin).mp hw)
          obtain ⟨p, _, hp_id, hp_dist⟩ := (hinv.parent_spec w).2 hw_ne
          obtain rfl : u = p := (hid.injective (hp_id.trans hw_par)).symm
          have hdw := hp_dist vMin (hw_root.trans hu_root).symm
          have hdw_le := dist_le_eccentricity G hconn vMin w
          omega
        change (congestRecv k M r (st r u) _).done = true
        rw [congestRecv_of_bfs (hinv.allBfs u)]
        dsimp only [st] at hsync_empty hbfs_all hnot_lt hno_child hu_age ⊢
        rw [hmsgs, hsync_empty]
        simp only [Multiset.map_zero, foldMax_zero, Nat.not_le_of_lt Nat.zero_lt_one,
          ↓reduceIte, hbfs_all, hnot_lt, hno_child, Multiset.filter_zero, beq_self_eq_true,
          and_true, hu_age]
        split_ifs with hd <;> simp [hd]
      have := hstep_done (s - 1) (by omega) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
    | succ j ih =>
      intro u hju s hs1 hs2
      have hinv := hinv_all (s - 1) (by omega)
      have hs_pos : 1 ≤ s := by omega
      have hdu_ge : D' ≤ G.dist vMin u + (j + 1) := by omega
      have hu_root : (st (s - 1) u).root = id vMin := by
        have h1 := hinv.root_le_dist u vMin (by
          have := dist_le_eccentricity G hconn vMin u; omega)
        obtain ⟨z, hz_id, _, _, _⟩ := hinv.root_exists u
        have h2 := hvMin z
        omega
      obtain ⟨z, hz_id, hz_dist, _, hz_age⟩ := hinv.root_exists u
      obtain rfl : vMin = z := (hid.injective (hz_id.trans hu_root)).symm
      have hu_age : 1 ≤ (st (s - 1) u).age := by
        have := dist_le_eccentricity G hconn vMin u
        omega
      obtain ⟨htag0, _, _, _, hmin_or⟩ := bfs_step_fields G k M hinv u
      have hmsgs := decoded_msgs_eq_of_bounded G k M id (s - 1) u hinv.fields
      have hsync_empty :
          (((G.neighborFinset u).val.map fun w => congestSendMsg (st (s - 1) w)).filter
            fun m => decide (m.tag = 1 ∧ 1 ≤ m.f2)) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro m hm
        rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
        dsimp only [st]; simp [htag0 w hw]
      have hbfs_all :
          (((G.neighborFinset u).val.map fun w => congestSendMsg (st (s - 1) w)).filter
            fun m => decide (m.tag = 0)) =
          (G.neighborFinset u).val.map fun w => congestSendMsg (st (s - 1) w) := by
        rw [Multiset.filter_eq_self]
        intro m hm
        rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
        dsimp only [st]; simp [htag0 w hw]
      have hnot_lt : ¬ foldMin (st (s - 1) u).root
          (((G.neighborFinset u).val.map fun w => congestSendMsg (st (s - 1) w)).map
            CongestMsg.f2) < (st (s - 1) u).root := by
        rcases hmin_or with h | ⟨w, _, hw⟩
        · rw [h]; exact lt_irrefl _
        · obtain ⟨rw', hrw'_id, _, _, _⟩ := hinv.root_exists w
          have hle_rw := hvMin rw'
          dsimp only [st] at hu_root hrw'_id hw ⊢
          omega
      have hall_ch_done :
          ((((G.neighborFinset u).val.map fun w => congestSendMsg (st (s - 1) w)).filter
            fun m => decide (m.f2 = (st (s - 1) u).root ∧ m.f3 = (st (s - 1) u).myId)).filter
            fun m => !m.flag) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro m hm
        rcases Multiset.mem_filter.mp hm with ⟨hmb, hmc⟩
        rcases Multiset.mem_map.mp hmb with ⟨w, hw, rfl⟩
        simp only [congestSendMsg_of_bfs (hinv.allBfs w), hmyId] at hmc ⊢
        rcases decide_eq_true_eq.mp hmc with ⟨hw_root, hw_par⟩
        have hw_ne : (st (s - 1) w).root ≠ id w := by
          rw [hw_root, hu_root]
          intro heq
          obtain rfl : vMin = w := hid.injective heq
          have hpar_vm := ((hinv.parent_spec vMin).1 (hw_root.trans hu_root)).1
          rw [hw_par] at hpar_vm
          obtain rfl : vMin = u := (hid.injective hpar_vm).symm
          exact G.loopless.irrefl vMin ((G.mem_neighborFinset vMin vMin).mp hw)
        obtain ⟨p, _, hp_id, hp_dist⟩ := (hinv.parent_spec w).2 hw_ne
        obtain rfl : u = p := (hid.injective (hp_id.trans hw_par)).symm
        have hdw := hp_dist vMin (hw_root.trans hu_root).symm
        have hdw_le : D' - G.dist vMin w ≤ j :=
          Nat.sub_le_of_le_add (by linarith [hdu_ge, hdw])
        have hs_lo : D' + 2 + j ≤ s - 1 := Nat.le_sub_of_add_le (by linarith [hs1])
        have hs_hi : s - 1 ≤ 2 * D' + 2 := (Nat.sub_le s 1).trans hs2
        have hw_d : (st (s - 1) w).done = true := ih w hdw_le (s - 1) hs_lo hs_hi
        simp [hw_d]
      have hs_eq : s = (s - 1) + 1 := (Nat.sub_add_cancel hs_pos).symm
      rw [hs_eq]
      change (congestRecv k M (s - 1) (st (s - 1) u) _).done = true
      rw [congestRecv_of_bfs (hinv.allBfs u)]
      dsimp only [st] at hsync_empty hbfs_all hnot_lt hall_ch_done hu_age ⊢
      rw [hmsgs, hsync_empty]
      simp only [Multiset.map_zero, foldMax_zero, Nat.not_le_of_lt Nat.zero_lt_one,
        ↓reduceIte, hbfs_all, hnot_lt, hall_ch_done, beq_self_eq_true, and_true, hu_age]
      split_ifs with hd <;> simp [hd]
  -- At `j = D'`, `u = vMin` has `(st (2 * D' + 2) vMin).done = true` while still in `.bfs`,
  -- impossible because `vMin` exits `.bfs` on its very first `done = true` transition!
  have hvMin_done : (st (2 * D' + 2) vMin).done = true :=
    hdone_by D' vMin (by simp) (2 * D' + 2) (by omega) le_rfl
  have hex_d : ∃ s, s ≤ 2 * D' + 2 ∧ (st s vMin).done = true := ⟨2 * D' + 2, le_rfl, hvMin_done⟩
  let sMin := Nat.find hex_d
  have hsMin_spec := Nat.find_spec hex_d
  have hsMin_pos : 1 ≤ sMin := by
    by_contra h
    have hs0 : sMin = 0 := by omega
    have hd : (st sMin vMin).done = true := hsMin_spec.2
    rw [hs0] at hd
    exact Bool.false_ne_true hd
  have hsMin_prev : (st (sMin - 1) vMin).done = false := by
    have hnot := Nat.find_min hex_d (show sMin - 1 < sMin by omega)
    exact Bool.eq_false_iff.mpr fun hd => hnot ⟨by omega, hd⟩
  have hinv_p := hinv_all (sMin - 1) (by omega)
  have hph_bfs := (hinv_all sMin hsMin_spec.1).allBfs vMin
  have hroot_p : (st (sMin - 1) vMin).root = id vMin := by
    have h1 := hinv_p.root_le_dist vMin vMin (by simp)
    obtain ⟨z, hz_id, _, _, _⟩ := hinv_p.root_exists vMin
    have h2 := hvMin z
    omega
  obtain ⟨htag0, _, _, _, _⟩ := bfs_step_fields G k M hinv_p vMin
  have hmsgs := decoded_msgs_eq_of_bounded G k M id (sMin - 1) vMin hinv_p.fields
  have hsync_empty :
      (((G.neighborFinset vMin).val.map fun w => congestSendMsg (st (sMin - 1) w)).filter
        fun m => decide (m.tag = 1 ∧ 1 ≤ m.f2)) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro m hm
    rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
    dsimp only [st]; simp [htag0 w hw]
  have hbfs_all :
      (((G.neighborFinset vMin).val.map fun w => congestSendMsg (st (sMin - 1) w)).filter
        fun m => decide (m.tag = 0)) =
      (G.neighborFinset vMin).val.map fun w => congestSendMsg (st (sMin - 1) w) := by
    rw [Multiset.filter_eq_self]
    intro m hm
    rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
    dsimp only [st]; simp [htag0 w hw]
  have hs_eq : sMin = (sMin - 1) + 1 := (Nat.sub_add_cancel hsMin_pos).symm
  have hd_true : (st sMin vMin).done = true := hsMin_spec.2
  rw [hs_eq] at hph_bfs hd_true
  change (congestRecv k M (sMin - 1) (st (sMin - 1) vMin) _).phase = .bfs at hph_bfs
  change (congestRecv k M (sMin - 1) (st (sMin - 1) vMin) _).done = true at hd_true
  rw [congestRecv_of_bfs (hinv_p.allBfs vMin)] at hph_bfs hd_true
  dsimp only [st] at hsync_empty hbfs_all hph_bfs hd_true hsMin_prev hroot_p ⊢
  rw [hmsgs, hsync_empty] at hph_bfs hd_true
  simp only [Multiset.map_zero, foldMax_zero, Nat.not_le_of_lt Nat.zero_lt_one,
    ↓reduceIte, hbfs_all, hsMin_prev, Bool.false_eq_true, hroot_p,
    congestApprox_myId] at hph_bfs hd_true
  split_ifs at hph_bfs hd_true


end Papers.arxiv_2407_18031
