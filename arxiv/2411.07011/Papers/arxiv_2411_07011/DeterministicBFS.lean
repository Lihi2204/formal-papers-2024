module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabien Dufoulon, Gopal Pandurangan, Peter
   Robinson, Michele Scquizzato, "The Singular Optimality of Distributed Computation in LOCAL",
   arXiv:2411.07011, https://arxiv.org/abs/2411.07011. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07011.SpannerBFS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Singularly-Optimal BFS in `KT1` LOCAL (`sec:deterministicResults`)

This module completes the analysis of `bfsViaSpannerProtocol` (Phases 2–3 and exact message
complexity) and formalizes **Theorem `thm:deterministicResult` (`main.tex:463-466`)** of
Dufoulon–Pandurangan–Robinson–Scquizzato:

1. **Stage 1 (`haeuplerKT1Protocol.carry Bool`)**: Constructs a deterministic `(2 * k)`-spanner `H`
   with `|E(H)| ≤ k * n` (`k = Nat.log 2 n + 1`) in `2 * k * (k + 1) = O(log^2 n)` rounds and
   `O(n log^2 n)` messages.
2. **Stage 2 (`bfsViaSpannerProtocol`)**: Runs flooding, topology convergecast, local canonical BFS,
   and broadcast strictly along `H`-edges in `3 * D_H + 3` rounds and `≤ 2 * |E(H)| + 2 * n`
   messages.
3. **Theorem `thm_deterministicResult`**: Composing Stages 1 and 2 constructs a valid
   `SimpleGraph.IsBFSTree G (parentGraph id out) root` in `O(D * log n + log^2 n)` rounds and
   `O(n * log^2 n)` messages in `KT1` LOCAL.

## Main definitions

- `Papers.arxiv_2411_07011.deterministicBFSProtocol`

## Main results

- `Papers.arxiv_2411_07011.bfsViaSpannerProtocol_spec`
- `Papers.arxiv_2411_07011.thm_deterministicResult`
-/

public section

namespace Papers.arxiv_2411_07011

open Finset

/-! ### Phases 2–3 and Exact Specification of `bfsViaSpannerProtocol` -/

section BFSViaSpannerSpec

/-- Exact specification of `bfsViaSpannerProtocol`:
Given any connected spanning subgraph `H ≤ G` with diameter bound `∀ u, H.dist root u ≤ D_H`
represented locally via `hNbrs` (`id v ∈ hNbrs u ↔ H.Adj u v`), after `T ≥ 3 * D_H + 3` rounds:
1. The output defines a valid BFS tree `SimpleGraph.IsBFSTree G (parentGraph id out) root`.
2. Total messages across all `T` rounds are at most `2 * H.edgeFinset.card + 2 * |V|`. -/
theorem bfsViaSpannerProtocol_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G) (hconnH : H.Connected)
    {id : V → ℕ} (hid : Function.Injective id)
    (hNbrs : V → Finset ℕ) (hhNbrs : ∀ u v, id v ∈ hNbrs u ↔ H.Adj u v)
    (root : V) (D_H : ℕ) (hDH : ∀ u : V, H.dist root u ≤ D_H)
    (T : ℕ) (hT : 3 * D_H + 3 ≤ T) :
    let inp : V → Finset ℕ × Bool := fun v ↦ (hNbrs v, decide (v = root))
    let out := bfsViaSpannerProtocol.run G id inp T
    SimpleGraph.IsBFSTree G (parentGraph id out) root ∧
    bfsViaSpannerProtocol.totalMessages G id inp T ≤
      2 * H.edgeFinset.card + 2 * Fintype.card V := by
  classical
  obtain ⟨parHMap, hparHMap_root, hparHMap_spec, himmut, hflood_invar, hkids_sub, hkids_eq⟩ :=
    bfsViaSpanner_flood G H hHG hconnH hid hNbrs hhNbrs root
  dsimp only at himmut hflood_invar hkids_sub hkids_eq ⊢
  set inp : V → Finset ℕ × Bool := fun v ↦ (hNbrs v, decide (v = root))
  set st := bfsViaSpannerProtocol.state G id inp
  set kidsH : V → Finset V := fun u ↦ Finset.univ.filter fun c ↦ parHMap c = some u
  have hkids_sub' : ∀ r u, (st r u).childrenH ⊆ (kidsH u).image id := fun r u ↦ by
    refine (hkids_sub r u).trans (Finset.image_subset_image fun c hc ↦ ?_)
    simpa [kidsH] using hc
  have hkids_eq' : ∀ r u, H.dist root u + 2 ≤ r → (st r u).childrenH = (kidsH u).image id :=
    fun r u hr ↦ by rw [hkids_eq r u hr]
  have hst_zero : ∀ v, st 0 v =
      bfsViaSpannerProtocol.init (id v) (KT1Protocol.neighborIds G id v) (inp v) :=
    fun v ↦ KT1Protocol.state_zero _ G id inp v
  have hst_succ : ∀ r v, st (r + 1) v =
      bfsViaSpannerProtocol.recv r (st r v) (bfsViaSpannerProtocol.inbox G id r (st r) v) :=
    fun r v ↦ KT1Protocol.state_succ _ G id inp r v
  have hconnG : G.Connected := hconnH.mono hHG
  have hHdist0 : ∀ u : V, H.dist root u = 0 ↔ u = root := fun u ↦ by
    rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
    exact ⟨fun h ↦ h.elim Eq.symm (fun hnr ↦ absurd (hconnH root u) hnr), fun h ↦ Or.inl h.symm⟩
  -- Phase 2 (Convergecast): recursive `H`-subtree helper and exact bottom-up induction:
  let hSubtree : ℕ → V → Finset V := Nat.rec
    (fun u ↦ {u})
    (fun _ prev u ↦ insert u ((kidsH u).biUnion prev))
  have hSubtree_root : hSubtree D_H root = Finset.univ := by
    have hself : ∀ u : V, u ∈ hSubtree (D_H - H.dist root u) u := fun u ↦ by
      cases h : D_H - H.dist root u <;> simp [hSubtree]
    have hstep : ∀ u : V, u ≠ root → ∀ q, parHMap u = some q →
        hSubtree (D_H - H.dist root u) u ⊆ hSubtree (D_H - H.dist root q) q := by
      intro u hne q hq x hx
      obtain ⟨q', hq', _, hdist, _⟩ := hparHMap_spec u hne
      rw [hq] at hq'; cases Option.some.inj hq'
      have hdu_le := hDH u
      have hsub_eq : D_H - H.dist root q = (D_H - H.dist root u) + 1 := by omega
      rw [hsub_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, hx⟩)
    have hreach : ∀ k, ∀ u : V, H.dist root u = k →
        hSubtree (D_H - H.dist root u) u ⊆ hSubtree D_H root := by
      intro k
      induction k with
      | zero =>
        intro u hu
        have hur : u = root := (hHdist0 u).mp hu
        subst hur; simp
      | succ k ih =>
        intro u hu
        have hne : u ≠ root := by rintro rfl; simp at hu
        obtain ⟨q, hq, _, hdist, _⟩ := hparHMap_spec u hne
        exact (hstep u hne q hq).trans (ih q (by omega))
    apply Finset.Subset.antisymm (Finset.subset_univ _)
    intro u _
    exact hreach (H.dist root u) u rfl (hself u)
  let topoEntry : V → ℕ × Finset ℕ := fun v ↦ (id v, KT1Protocol.neighborIds G id v)
  have hconv_mono : ∀ r₁ r₂, r₁ ≤ r₂ → ∀ u,
      (st r₁ u).convAcc ⊆ (st r₂ u).convAcc ∧
      (st r₁ u).convHeard ⊆ (st r₂ u).convHeard ∧
      ((st r₁ u).convSent = true → (st r₂ u).convSent = true) := by
    intro r₁ r₂ hle u
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction m with
    | zero => exact ⟨Finset.Subset.refl _, Finset.Subset.refl _, fun h ↦ h⟩
    | succ m ihm =>
      rw [← Nat.add_assoc, hst_succ]
      refine ⟨fun x hx ↦ (mem_bfsViaSpanner_recv_convAcc_iff _ _ _ _).mpr (Or.inl (ihm.1 hx)),
        fun x hx ↦ (mem_bfsViaSpanner_recv_convHeard_iff _ _ _ _).mpr (Or.inl (ihm.2.1 hx)),
        fun h ↦ by rw [bfsViaSpannerProtocol_recv_convSent]; simp [ihm.2.2 h]⟩
  have hconv_sent_implies_heard : ∀ r u c, c ∈ kidsH u → (st r c).convSent = true →
      id c ∈ (st r u).convHeard := by
    intro r
    induction r with
    | zero =>
      intro u c _ h
      rw [hst_zero, bfsViaSpannerProtocol_init] at h; cases h
    | succ r ih =>
      intro u c hc hsent
      rw [hst_succ, bfsViaSpannerProtocol_recv_convSent] at hsent
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsent
      rcases hsent with hold | ⟨hnotrt, hready⟩
      · exact (hconv_mono r (r + 1) (Nat.le_succ r) u).2.1 (ih u c hc hold)
      · by_cases halready : (st r c).convSent = true
        · exact (hconv_mono r (r + 1) (Nat.le_succ r) u).2.1 (ih u c hc halready)
        · have hpc : parHMap c = some u := (Finset.mem_filter.mp hc).2
          have hc_ne : c ≠ root := by rintro rfl; rw [hparHMap_root] at hpc; cases hpc
          obtain ⟨q, hq_eq, hqc, hdistc, _⟩ := hparHMap_spec c hc_ne
          rw [hpc] at hq_eq; cases Option.some.inj hq_eq
          have hge_c : H.dist root c + 2 ≤ r := by
            rw [DetBFSState.readyToConv_eq, (hflood_invar r c).1] at hready
            split_ifs at hready with hle
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hready; exact hready.1
          have hc_par : (st r c).parH = some (id u) := by
            rw [(hflood_invar r c).2.1]; simp [show H.dist root c ≤ r by omega, hpc]
          have hsend :
              DetBFSMsg.conv (st r c).ownTopo ∈ bfsViaSpannerSendMsgs r (st r c) (id u) := by
            rw [mem_bfsViaSpannerSendMsgs_conv_iff]
            exact ⟨hnotrt, hready, by simpa using halready, hc_par, rfl⟩
          have hflat := (mem_flattenDetBFSMsgs_inbox_iff hid r (st r) u (id c) _).mpr
            ⟨c, hHG hqc, rfl, hsend⟩
          rw [hst_succ, mem_bfsViaSpanner_recv_convHeard_iff]
          exact Or.inr ⟨by rw [(himmut r u).2.2.1, hhNbrs]; exact hqc, (st r c).ownTopo, hflat⟩
  have hconv_ind : ∀ h : ℕ, ∀ u : V, D_H - H.dist root u ≤ h →
      (∀ r : ℕ,
        (st r u).ownTopo ⊆ (hSubtree (D_H - H.dist root u) u).image topoEntry ∧
        (st r u).convHeard ⊆ (kidsH u).image id ∧
        ((kidsH u).image id ⊆ (st r u).convHeard →
          (st r u).ownTopo = (hSubtree (D_H - H.dist root u) u).image topoEntry)) ∧
      (∀ r : ℕ, D_H + 2 + h ≤ r →
        (kidsH u).image id ⊆ (st r u).convHeard ∧
        (st r u).ownTopo = (hSubtree (D_H - H.dist root u) u).image topoEntry ∧
        (st r u).readyToConv r = true ∧
        (u ≠ root → (st (r + 1) u).convSent = true)) := by
    intro h
    induction h with
    | zero =>
      intro u hle
      have hdu_eq : H.dist root u = D_H := by have := hDH u; omega
      have hno_kid : kidsH u = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro c hc
        have hpc : parHMap c = some u := (Finset.mem_filter.mp hc).2
        have hc_ne : c ≠ root := by rintro rfl; rw [hparHMap_root] at hpc; cases hpc
        obtain ⟨q, hq_eq, _, hdistc, _⟩ := hparHMap_spec c hc_ne
        rw [hpc] at hq_eq; cases Option.some.inj hq_eq
        have := hDH c; omega
      have hsub0 : hSubtree (D_H - H.dist root u) u = {u} := by
        have : D_H - H.dist root u = 0 := by omega
        simp [this, hSubtree]
      have hconv0 : ∀ r : ℕ, (st r u).convAcc = ∅ ∧ (st r u).convHeard = ∅ := by
        intro r
        induction r with
        | zero => rw [hst_zero, bfsViaSpannerProtocol_init]; exact ⟨rfl, rfl⟩
        | succ r ihr =>
          have hno_msg : ∀ sid topo,
              (sid, DetBFSMsg.conv topo) ∉
                flattenDetBFSMsgs (bfsViaSpannerProtocol.inbox G id r (st r) u) := by
            intro sid topo hflat
            rw [mem_flattenDetBFSMsgs_inbox_iff hid] at hflat
            rcases hflat with ⟨c, _, rfl, hmsg⟩
            have hpar_c :=
              ((mem_bfsViaSpannerSendMsgs_conv_iff r (st r c) (id u) topo).mp hmsg).2.2.2.1
            rw [(hflood_invar r c).2.1] at hpar_c
            split_ifs at hpar_c with hle_c
            cases hpc : parHMap c with
            | none => rw [hpc] at hpar_c; simp at hpar_c
            | some q =>
              rw [hpc] at hpar_c
              simp only [Option.map_some, Option.some.injEq] at hpar_c
              cases hid hpar_c
              have hcmem : c ∈ kidsH u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩
              rw [hno_kid] at hcmem; cases hcmem
          constructor
          · rw [Finset.eq_empty_iff_forall_notMem]
            intro x hx
            rw [hst_succ, mem_bfsViaSpanner_recv_convAcc_iff] at hx
            rcases hx with hold | ⟨sid, topo, _, hflat, _⟩
            · rw [ihr.1] at hold; cases hold
            · exact hno_msg sid topo hflat
          · rw [Finset.eq_empty_iff_forall_notMem]
            intro sid hsid
            rw [hst_succ, mem_bfsViaSpanner_recv_convHeard_iff] at hsid
            rcases hsid with hold | ⟨_, topo, hflat⟩
            · rw [ihr.2] at hold; cases hold
            · exact hno_msg sid topo hflat
      refine ⟨fun r ↦ ?_, fun r hr ↦ ?_⟩
      · have him := himmut r u
        simp [DetBFSState.ownTopo_eq, him.1, him.2.1, (hconv0 r).1, (hconv0 r).2, hsub0, hno_kid,
          topoEntry]
      · have him := himmut r u
        have hready : (st r u).readyToConv r = true := by
          rw [DetBFSState.readyToConv_eq, (hflood_invar r u).1, hkids_eq' r u (by omega), hno_kid,
            Finset.image_empty]
          simp [show H.dist root u ≤ r by omega, show H.dist root u + 2 ≤ r by omega]
        refine ⟨by simp [hno_kid],
          by simp [DetBFSState.ownTopo_eq, him.1, him.2.1, (hconv0 r).1, hsub0, topoEntry],
          hready, fun hne ↦ ?_⟩
        rw [hst_succ, bfsViaSpannerProtocol_recv_convSent]
        simp [him.2.2.2, hne, hready]
    | succ h ih =>
      intro u hle
      have hchild_ih : ∀ c ∈ kidsH u,
          (∀ r : ℕ,
            (st r c).ownTopo ⊆ (hSubtree (D_H - H.dist root c) c).image topoEntry ∧
            (st r c).convHeard ⊆ (kidsH c).image id ∧
            ((kidsH c).image id ⊆ (st r c).convHeard →
              (st r c).ownTopo = (hSubtree (D_H - H.dist root c) c).image topoEntry)) ∧
          (∀ r : ℕ, D_H + 2 + h ≤ r →
            (kidsH c).image id ⊆ (st r c).convHeard ∧
            (st r c).ownTopo = (hSubtree (D_H - H.dist root c) c).image topoEntry ∧
            (st r c).readyToConv r = true ∧
            (c ≠ root → (st (r + 1) c).convSent = true)) := by
        intro c hc
        have hpc : parHMap c = some u := (Finset.mem_filter.mp hc).2
        have hc_ne : c ≠ root := by rintro rfl; rw [hparHMap_root] at hpc; cases hpc
        obtain ⟨q, hq_eq, _, hdistc, _⟩ := hparHMap_spec c hc_ne
        rw [hpc] at hq_eq; cases Option.some.inj hq_eq
        exact ih c (by omega)
      have hsub_exp : hSubtree (D_H - H.dist root u) u =
          insert u ((kidsH u).biUnion fun c ↦ hSubtree (D_H - H.dist root c) c) := by
        by_cases h0 : D_H - H.dist root u = 0
        · have hno_kid : kidsH u = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro c hc
            have hpc : parHMap c = some u := (Finset.mem_filter.mp hc).2
            have hc_ne : c ≠ root := by rintro rfl; rw [hparHMap_root] at hpc; cases hpc
            obtain ⟨q, hq_eq, _, hdistc, _⟩ := hparHMap_spec c hc_ne
            rw [hpc] at hq_eq; cases Option.some.inj hq_eq
            have := hDH c; omega
          simp [h0, hSubtree, hno_kid]
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
          rw [hm]
          change insert u ((kidsH u).biUnion fun c ↦ hSubtree m c) = _
          congr 1
          refine Finset.biUnion_congr rfl fun c hc ↦ ?_
          have hpc : parHMap c = some u := (Finset.mem_filter.mp hc).2
          have hc_ne : c ≠ root := by rintro rfl; rw [hparHMap_root] at hpc; cases hpc
          obtain ⟨q, hq_eq, _, hdistc, _⟩ := hparHMap_spec c hc_ne
          rw [hpc] at hq_eq; cases Option.some.inj hq_eq
          have := hDH c
          rw [show D_H - H.dist root c = m by omega]
      have hpart1 : ∀ r : ℕ,
          (st r u).ownTopo ⊆ (hSubtree (D_H - H.dist root u) u).image topoEntry ∧
          (st r u).convHeard ⊆ (kidsH u).image id ∧
          (∀ c ∈ kidsH u, id c ∈ (st r u).convHeard →
            (hSubtree (D_H - H.dist root c) c).image topoEntry ⊆ (st r u).ownTopo) := by
        intro r
        induction r with
        | zero =>
          rw [hst_zero, bfsViaSpannerProtocol_init]
          refine ⟨?_, Finset.empty_subset _, fun c _ hm ↦ by simp at hm⟩
          intro x hx
          simp only [DetBFSState.ownTopo_eq, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
          subst hx
          rw [hsub_exp]
          exact Finset.mem_image.mpr ⟨u, Finset.mem_insert_self _ _, rfl⟩
        | succ r ihr =>
          have hmsg_eq : ∀ sid topo,
              (sid, DetBFSMsg.conv topo) ∈
                flattenDetBFSMsgs (bfsViaSpannerProtocol.inbox G id r (st r) u) →
              ∃ c ∈ kidsH u, id c = sid ∧
                topo = (hSubtree (D_H - H.dist root c) c).image topoEntry := by
            intro sid topo hflat
            rw [mem_flattenDetBFSMsgs_inbox_iff hid] at hflat
            rcases hflat with ⟨c, _, rfl, hmsg⟩
            rcases (mem_bfsViaSpannerSendMsgs_conv_iff r (st r c) (id u) topo).mp hmsg with
              ⟨_, hready_c, _, hpar_c, rfl⟩
            rw [(hflood_invar r c).2.1] at hpar_c
            split_ifs at hpar_c with hle_c
            cases hpc : parHMap c with
            | none => rw [hpc] at hpar_c; simp at hpar_c
            | some q =>
              rw [hpc] at hpar_c
              simp only [Option.map_some, Option.some.injEq] at hpar_c
              cases hid hpar_c
              have hcmem : c ∈ kidsH u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩
              rw [DetBFSState.readyToConv_eq, (hflood_invar r c).1] at hready_c
              simp only [hle_c, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hready_c
              have hsub_c : (kidsH c).image id ⊆ (st r c).convHeard := by
                rw [← hkids_eq' r c hready_c.1]; exact hready_c.2
              exact ⟨c, hcmem, rfl, ((hchild_ih c hcmem).1 r).2.2 hsub_c⟩
          have him := himmut (r + 1) u
          refine ⟨?_, ?_, ?_⟩
          · intro x hx
            simp only [DetBFSState.ownTopo_eq, him.1, him.2.1, Finset.mem_insert] at hx
            rcases hx with rfl | hx_acc
            · rw [hsub_exp]; exact Finset.mem_image.mpr ⟨u, Finset.mem_insert_self _ _, rfl⟩
            · rw [hst_succ, mem_bfsViaSpanner_recv_convAcc_iff] at hx_acc
              rcases hx_acc with hold | ⟨sid, topo, _, hflat, hxt⟩
              · exact ihr.1 (by rw [DetBFSState.ownTopo_eq]; exact Finset.mem_insert_of_mem hold)
              · obtain ⟨c, hc, _, rfl⟩ := hmsg_eq sid topo hflat
                rcases Finset.mem_image.mp hxt with ⟨v, hv, rfl⟩
                rw [hsub_exp]
                exact Finset.mem_image.mpr
                  ⟨v, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hc, hv⟩), rfl⟩
          · intro sid hsid
            rw [hst_succ, mem_bfsViaSpanner_recv_convHeard_iff] at hsid
            rcases hsid with hold | ⟨_, topo, hflat⟩
            · exact ihr.2.1 hold
            · obtain ⟨c, hc, rfl, _⟩ := hmsg_eq sid topo hflat
              exact Finset.mem_image.mpr ⟨c, hc, rfl⟩
          · intro c hc hmem
            rw [hst_succ, mem_bfsViaSpanner_recv_convHeard_iff] at hmem
            rcases hmem with hold | ⟨hhn, topo, hflat⟩
            · intro x hx
              have hx0 := ihr.2.2 c hc hold hx
              have him0 := himmut r u
              simp only [DetBFSState.ownTopo_eq, him0.1, him0.2.1, him.1, him.2.1,
                Finset.mem_insert] at hx0 ⊢
              exact hx0.imp (fun h ↦ h) fun hacc ↦ (hconv_mono r (r + 1) (Nat.le_succ r) u).1 hacc
            · obtain ⟨c', _, heqc, htbl⟩ := hmsg_eq (id c) topo hflat
              cases hid heqc
              intro x hx
              rw [DetBFSState.ownTopo_eq]
              apply Finset.mem_insert_of_mem
              rw [hst_succ, mem_bfsViaSpanner_recv_convAcc_iff]
              exact Or.inr ⟨id c, topo, hhn, hflat, htbl ▸ hx⟩
      have hready_eq : ∀ r : ℕ, (kidsH u).image id ⊆ (st r u).convHeard →
          (st r u).ownTopo = (hSubtree (D_H - H.dist root u) u).image topoEntry := by
        intro r hsub
        apply Finset.Subset.antisymm (hpart1 r).1
        intro x hx
        rw [hsub_exp] at hx
        rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
        rcases Finset.mem_insert.mp hv with rfl | hv_bi
        · have him := himmut r v
          simp only [DetBFSState.ownTopo_eq, him.1, him.2.1]
          exact Finset.mem_insert_self _ _
        · rcases Finset.mem_biUnion.mp hv_bi with ⟨c, hc, hvc⟩
          exact (hpart1 r).2.2 c hc (hsub (Finset.mem_image.mpr ⟨c, hc, rfl⟩))
            (Finset.mem_image.mpr ⟨v, hvc, rfl⟩)
      refine ⟨fun r ↦ ⟨(hpart1 r).1, (hpart1 r).2.1, hready_eq r⟩, fun r hr ↦ ?_⟩
      have hheard_all : (kidsH u).image id ⊆ (st r u).convHeard := by
        intro sid hsid
        rcases Finset.mem_image.mp hsid with ⟨c, hc, rfl⟩
        have hpc : parHMap c = some u := (Finset.mem_filter.mp hc).2
        have hc_ne : c ≠ root := by rintro rfl; rw [hparHMap_root] at hpc; cases hpc
        have hcsent : (st (D_H + 2 + h + 1) c).convSent = true :=
          ((hchild_ih c hc).2 (D_H + 2 + h) le_rfl).2.2.2 hc_ne
        have hcsent_r := (hconv_mono (D_H + 2 + h + 1) r (by omega) c).2.2 hcsent
        exact hconv_sent_implies_heard r u c hc hcsent_r
      have hdu_le := hDH u
      have hready : (st r u).readyToConv r = true := by
        rw [DetBFSState.readyToConv_eq, (hflood_invar r u).1, hkids_eq' r u (by omega)]
        simp [show H.dist root u ≤ r by omega, show H.dist root u + 2 ≤ r by omega, hheard_all]
      refine ⟨hheard_all, hready_eq r hheard_all, hready, fun hne ↦ ?_⟩
      rw [hst_succ, bfsViaSpannerProtocol_recv_convSent]
      simp [(himmut r u).2.2.2, hne, hready]
  -- Phase 3 (Broadcast of `targetPM = canonBFSParents fullTopo (id root)` down `T_H`):
  let fullTopo : Finset (ℕ × Finset ℕ) := Finset.univ.image topoEntry
  let targetPM : Finset (ℕ × ℕ) := canonBFSParents fullTopo (id root)
  have hroot_ready_topo : ∀ r, (st r root).readyToConv r = true →
      (st r root).ownTopo = fullTopo := by
    intro r hready
    rw [DetBFSState.readyToConv_eq, (hflood_invar r root).1] at hready
    simp only [SimpleGraph.dist_self, Nat.zero_le, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq] at hready
    have hsub : (kidsH root).image id ⊆ (st r root).convHeard := by
      rw [← hkids_eq' r root (by simp; omega)]; exact hready.2
    have hspec_r := ((hconv_ind D_H root (by simp)).1 r).2.2 hsub
    simpa [hSubtree_root, fullTopo] using hspec_r
  have hbcast_mono : ∀ r₁ r₂, r₁ ≤ r₂ → ∀ u pm,
      (st r₁ u).bcastMap = some pm → (st r₂ u).bcastMap = some pm := by
    intro r₁ r₂ hle u pm hpm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction m with
    | zero => exact hpm
    | succ m ihm =>
      rw [← Nat.add_assoc, hst_succ]
      exact bfsViaSpanner_recv_bcastMap_of_some _ _ _ pm ihm
  have hbcast_sound : ∀ r u pm,
      ((st r u).bcastMap = some pm → pm = targetPM) ∧
      ((st r u).knownParMap r = some pm → pm = targetPM) := by
    intro r
    induction r with
    | zero =>
      intro u pm
      have h0 : (st 0 u).bcastMap = none := by
        rw [hst_zero, bfsViaSpannerProtocol_init]
      refine ⟨fun h ↦ (by rw [h0] at h; cases h), fun h ↦ ?_⟩
      rw [DetBFSState.knownParMap_eq] at h
      split_ifs at h with hc
      · have hur : u = root := by simpa [(himmut 0 u).2.2.2] using hc.1
        rcases hur.symm with rfl
        cases Option.some.inj h
        rw [hroot_ready_topo 0 hc.2, (himmut 0 root).1]
      · rw [h0] at h; cases h
    | succ r ih =>
      intro u pm
      have hbm : (st (r + 1) u).bcastMap = some pm → pm = targetPM := by
        intro h
        rw [hst_succ] at h
        rcases bfsViaSpanner_recv_bcastMap_eq_some_elim _ _ _ pm h with
          hprev | ⟨_, hrt, hready, rfl⟩ | ⟨_, sid, _, hflat⟩
        · exact (ih u pm).1 hprev
        · have hur : u = root := by simpa [(himmut r u).2.2.2] using hrt
          rcases hur.symm with rfl
          rw [hroot_ready_topo r hready, (himmut r root).1]
        · rw [mem_flattenDetBFSMsgs_inbox_iff hid] at hflat
          rcases hflat with ⟨w, _, rfl, hmsg⟩
          have hkw := ((mem_bfsViaSpannerSendMsgs_bcast_iff r (st r w) (id u) pm).mp hmsg).1
          exact (ih w pm).2 hkw
      refine ⟨hbm, fun h ↦ ?_⟩
      rw [DetBFSState.knownParMap_eq] at h
      split_ifs at h with hc
      · have hur : u = root := by simpa [(himmut (r + 1) u).2.2.2] using hc.1
        rcases hur.symm with rfl
        cases Option.some.inj h
        rw [hroot_ready_topo (r + 1) hc.2, (himmut (r + 1) root).1]
      · exact hbm h
  have hknown_ge : ∀ m v, ((st m v).knownParMap m).isSome → H.dist root v + 2 ≤ m := by
    intro m
    induction m with
    | zero =>
      intro v hv
      rw [DetBFSState.knownParMap_eq] at hv
      split_ifs at hv with hc
      · rw [DetBFSState.readyToConv_eq, (hflood_invar 0 v).1] at hc
        split_ifs at hc <;> simp at hc
      · rw [hst_zero, bfsViaSpannerProtocol_init] at hv; simp at hv
    | succ m ihm =>
      intro v hv
      rw [DetBFSState.knownParMap_eq] at hv
      split_ifs at hv with hc
      · have hvr : v = root := by simpa [(himmut (m + 1) v).2.2.2] using hc.1
        rcases hvr.symm with rfl
        rw [DetBFSState.readyToConv_eq, (hflood_invar (m + 1) root).1] at hc
        simp only [SimpleGraph.dist_self] at hc ⊢
        simp at hc; omega
      · obtain ⟨pm', hpm'⟩ := Option.isSome_iff_exists.mp hv
        rw [hst_succ] at hpm'
        rcases bfsViaSpanner_recv_bcastMap_eq_some_elim _ _ _ pm' hpm' with
          hprev | ⟨_, hrt, hready, _⟩ | ⟨_, sid, hpar_v, hflat⟩
        · have hkm : ((st m v).knownParMap m).isSome := by
            rw [DetBFSState.knownParMap_eq]; split_ifs <;> simp [hprev]
          have := ihm v hkm; omega
        · have hvr : v = root := by simpa [(himmut m v).2.2.2] using hrt
          rcases hvr.symm with rfl
          rw [DetBFSState.readyToConv_eq, (hflood_invar m root).1] at hready
          simp only [SimpleGraph.dist_self] at hready ⊢
          simp at hready; omega
        · rw [mem_flattenDetBFSMsgs_inbox_iff hid] at hflat
          rcases hflat with ⟨w, _, rfl, hmsg⟩
          have hkw := ((mem_bfsViaSpannerSendMsgs_bcast_iff m (st m w) (id v) pm').mp hmsg).1
          have hw_ge := ihm w (by simp [hkw])
          rw [(hflood_invar m v).2.1] at hpar_v
          split_ifs at hpar_v with hle_v
          cases hpv : parHMap v with
          | none => rw [hpv] at hpar_v; simp at hpar_v
          | some pv =>
            rw [hpv] at hpar_v
            simp only [Option.map_some, Option.some.injEq] at hpar_v
            cases hid hpar_v
            have hv_ne : v ≠ root := by
              rintro rfl; rw [hparHMap_root] at hpv; cases hpv
            obtain ⟨pv', hpv', _, hdv_eq, _⟩ := hparHMap_spec v hv_ne
            rw [hpv] at hpv'; cases Option.some.inj hpv'
            omega
  have hbcast_complete : ∀ k : ℕ, ∀ u : V, H.dist root u ≤ k →
      (st (2 * D_H + 3 + k) u).bcastMap = some targetPM := by
    intro k
    induction k with
    | zero =>
      intro u hu
      have hur : u = root := (hHdist0 u).mp (Nat.le_zero.mp hu)
      rcases hur.symm with rfl
      have hready := ((hconv_ind D_H root (by simp)).2 (2 * D_H + 2) (by omega)).2.2.1
      rw [show 2 * D_H + 3 + 0 = (2 * D_H + 2) + 1 by omega, hst_succ]
      cases hprev : (st (2 * D_H + 2) root).bcastMap with
      | some pm0 =>
        rw [bfsViaSpanner_recv_bcastMap_of_some _ _ _ pm0 hprev,
          (hbcast_sound (2 * D_H + 2) root pm0).1 hprev]
      | none =>
        rw [bfsViaSpanner_recv_bcastMap_of_root_ready _ _ _ hprev
          (by simpa using (himmut (2 * D_H + 2) root).2.2.2) hready,
          hroot_ready_topo _ hready, (himmut (2 * D_H + 2) root).1]
    | succ k ih =>
      intro u hu
      by_cases hlek : H.dist root u ≤ k
      · exact hbcast_mono (2 * D_H + 3 + k) (2 * D_H + 3 + (k + 1)) (by omega) u targetPM
          (ih u hlek)
      · have hne_rt : u ≠ root := by rintro rfl; simp at hlek
        obtain ⟨q, hq_eq, hqu, hdistq, _⟩ := hparHMap_spec u hne_rt
        have hq_bm : (st (2 * D_H + 3 + k) q).bcastMap = some targetPM := ih q (by omega)
        have hbsent_implies : ∀ r, (st r q).bcastSent = true →
            ∃ pm, (st r u).bcastMap = some pm := by
          intro r
          induction r with
          | zero =>
            intro hs; rw [hst_zero, bfsViaSpannerProtocol_init] at hs; cases hs
          | succ r ihr =>
            intro hs
            rw [hst_succ, bfsViaSpannerProtocol_recv_bcastSent] at hs
            simp only [Bool.or_eq_true] at hs
            rcases hs with hold | hsome
            · obtain ⟨pm, hpm⟩ := ihr hold
              exact ⟨pm, hbcast_mono r (r + 1) (Nat.le_succ r) u pm hpm⟩
            · by_cases halready : (st r q).bcastSent = true
              · obtain ⟨pm, hpm⟩ := ihr halready
                exact ⟨pm, hbcast_mono r (r + 1) (Nat.le_succ r) u pm hpm⟩
              · obtain ⟨pm, hpm⟩ := Option.isSome_iff_exists.mp hsome
                have hge_q : H.dist root q + 2 ≤ r := hknown_ge r q hsome
                have hu_kid : id u ∈ (st r q).childrenH := by
                  rw [hkids_eq' r q hge_q]
                  exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_eq⟩,
                    rfl⟩
                have hsend : DetBFSMsg.bcast pm ∈ bfsViaSpannerSendMsgs r (st r q) (id u) :=
                  (mem_bfsViaSpannerSendMsgs_bcast_iff r (st r q) (id u) pm).mpr
                    ⟨hpm, by simpa using halready, hu_kid⟩
                have hflat := (mem_flattenDetBFSMsgs_inbox_iff hid r (st r) u (id q) _).mpr
                  ⟨q, hHG hqu.symm, rfl, hsend⟩
                have hu_par : (st r u).parH = some (id q) := by
                  rw [(hflood_invar r u).2.1]
                  simp [show H.dist root u ≤ r by omega, hq_eq]
                rw [hst_succ]
                exact bfsViaSpanner_recv_bcastMap_isSome_of_mem _ _ _ hu_par hflat
        have hq_bsent : (st (2 * D_H + 3 + (k + 1)) q).bcastSent = true := by
          rw [show 2 * D_H + 3 + (k + 1) = (2 * D_H + 3 + k) + 1 by omega, hst_succ,
            bfsViaSpannerProtocol_recv_bcastSent]
          have hq_known : ((st (2 * D_H + 3 + k) q).knownParMap (2 * D_H + 3 + k)).isSome := by
            rw [DetBFSState.knownParMap_eq]; split_ifs <;> simp [hq_bm]
          simp [hq_known]
        obtain ⟨pm, hpm⟩ := hbsent_implies (2 * D_H + 3 + (k + 1)) hq_bsent
        rw [(hbcast_sound (2 * D_H + 3 + (k + 1)) u pm).1 hpm] at hpm
        exact hpm
  -- Correctness of BFS output at round `T ≥ 3 * D_H + 3`:
  have hbm_T : ∀ u : V, (st T u).bcastMap = some targetPM := fun u ↦
    hbcast_mono (2 * D_H + 3 + D_H) T (by omega) u targetPM (hbcast_complete D_H u (hDH u))
  have htree :
      SimpleGraph.IsBFSTree G (parentGraph id (bfsViaSpannerProtocol.run G id inp T)) root := by
    have hlu := lookupParent_canonBFSParents G hid hconnG root
    apply isBFSTree_parentGraph_of_levels hid hconnG
    · rw [KT1Protocol.run_eq, bfsViaSpannerProtocol_output, hbm_T root, (himmut T root).1]
      exact hlu.1
    · intro u hne
      rw [KT1Protocol.run_eq, bfsViaSpannerProtocol_output, hbm_T u, (himmut T u).1]
      exact hlu.2 u hne
  -- Total messages ≤ 2 * |E(H)| + 2 * n:
  have hmsg_bound : bfsViaSpannerProtocol.totalMessages G id inp T ≤
      2 * H.edgeFinset.card + 2 * Fintype.card V := by
    rw [KT1Protocol.totalMessages_eq]
    simp only [KT1Protocol.roundMessages_eq]
    rw [Finset.sum_comm]
    have hper_u : ∀ u : V,
        (∑ r ∈ Finset.range T, ((G.neighborFinset u).filter fun w ↦
          (bfsViaSpannerProtocol.send r (st r u) (id w)).isSome).card) ≤
        H.degree u + 1 + (kidsH u).card := by
      intro u
      have hstep_r : ∀ r ∈ Finset.range T,
          ((G.neighborFinset u).filter fun w ↦
            (bfsViaSpannerProtocol.send r (st r u) (id w)).isSome).card ≤
          (if (st r u).joinRound.isSome ∧ (st r u).floodSent = false then H.degree u else 0) +
          (if (st r u).isRoot = false ∧ (st r u).readyToConv r = true ∧ (st r u).convSent = false
            then 1 else 0) +
          (if ((st r u).knownParMap r).isSome ∧ (st r u).bcastSent = false then (kidsH u).card
            else 0) := by
        intro r _
        let S1 : Finset V :=
          if (st r u).joinRound.isSome ∧ (st r u).floodSent = false then H.neighborFinset u else ∅
        let S2 : Finset V :=
          if (st r u).isRoot = false ∧ (st r u).readyToConv r = true ∧ (st r u).convSent = false
          then (G.neighborFinset u).filter fun w ↦ (st r u).parH = some (id w) else ∅
        let S3 : Finset V :=
          if ((st r u).knownParMap r).isSome ∧ (st r u).bcastSent = false then kidsH u else ∅
        have hsub : ((G.neighborFinset u).filter fun w ↦
            (bfsViaSpannerProtocol.send r (st r u) (id w)).isSome) ⊆ S1 ∪ S2 ∪ S3 := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwG, hsome⟩
          simp only [bfsViaSpannerProtocol_send] at hsome
          split_ifs at hsome with h0
          · simp at hsome
          · have hne0 : bfsViaSpannerSendMsgs r (st r u) (id w) ≠ 0 := fun h ↦ h0 (by simp [h])
            rcases (bfsViaSpannerSendMsgs_ne_zero_iff r (st r u) (id w)).mp hne0 with
              ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
            · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
              dsimp only [S1]
              rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h, SimpleGraph.mem_neighborFinset]
              rwa [(himmut r u).2.2.1, hhNbrs] at h3
            · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
              dsimp only [S2]
              rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2, h3⟩ h, Finset.mem_filter]
              exact ⟨hwG, h4⟩
            · refine Finset.mem_union_right _ ?_
              dsimp only [S3]
              rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h]
              have hkid := hkids_sub' r u h3
              rcases Finset.mem_image.mp hkid with ⟨w', hw', hwid⟩
              exact hid hwid ▸ hw'
        have hc1 : S1.card ≤ if (st r u).joinRound.isSome ∧ (st r u).floodSent = false then
            H.degree u else 0 := by
          dsimp only [S1]; split_ifs <;> simp [SimpleGraph.card_neighborFinset_eq_degree]
        have hc2 : S2.card ≤ if (st r u).isRoot = false ∧ (st r u).readyToConv r = true ∧
            (st r u).convSent = false then 1 else 0 := by
          dsimp only [S2]
          split_ifs
          · cases hp : (st r u).parH with
            | none => simp
            | some pid =>
              have hsub1 :
                  ((G.neighborFinset u).filter fun w ↦ some pid = some (id w)).card ≤ 1 := by
                by_cases hne : ((G.neighborFinset u).filter fun w ↦ some pid = some (id w)).Nonempty
                · rcases hne with ⟨w₀, hw₀⟩
                  have hle1 :
                      ((G.neighborFinset u).filter fun w ↦ some pid = some (id w)) ⊆ {w₀} := by
                    intro w hw
                    have h1 := Option.some.inj (Finset.mem_filter.mp hw₀).2
                    have h2 := Option.some.inj (Finset.mem_filter.mp hw).2
                    exact Finset.mem_singleton.mpr (hid (h2.symm.trans h1))
                  exact (Finset.card_le_card hle1).trans (by simp)
                · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
              exact hsub1
          · simp
        have hc3 : S3.card ≤ if ((st r u).knownParMap r).isSome ∧ (st r u).bcastSent = false then
            (kidsH u).card else 0 := by
          dsimp only [S3]; split_ifs <;> simp
        have hcu := (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        omega
      refine (Finset.sum_le_sum hstep_r).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hsum1 : (∑ r ∈ Finset.range T, if (st r u).joinRound.isSome ∧
          (st r u).floodSent = false then H.degree u else 0) ≤ H.degree u := by
        refine detSum_ite_atMostOnce T (H.degree u) _ fun r₁ r₂ _ _ h1 h2 ↦ ?_
        have h1' := hflood_invar r₁ u
        have h2' := hflood_invar r₂ u
        rw [h1'.1] at h1; rw [h1'.2.2] at h1
        rw [h2'.1] at h2; rw [h2'.2.2] at h2
        split_ifs at h1 with hle1
        · split_ifs at h2 with hle2
          · simp only [decide_eq_false_iff_not, not_lt] at h1 h2; omega
          · simp at h2
        · simp at h1
      have hsum2 : (∑ r ∈ Finset.range T, if (st r u).isRoot = false ∧
          (st r u).readyToConv r = true ∧ (st r u).convSent = false then 1 else 0) ≤ 1 := by
        refine detSum_ite_atMostOnce T 1 _ fun r₁ r₂ _ _ h1 h2 ↦ ?_
        by_contra hne
        have hmono_cs : ∀ a b, a < b → (st a u).isRoot = false →
            (st a u).readyToConv a = true → (st b u).convSent = true := by
          intro a b hab hnr hrc
          have hs1 : (st (a + 1) u).convSent = true := by
            rw [hst_succ, bfsViaSpannerProtocol_recv_convSent]; simp [hnr, hrc]
          exact (hconv_mono (a + 1) b (Nat.succ_le_of_lt hab) u).2.2 hs1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [hmono_cs r₁ r₂ hlt h1.1 h1.2.1] at h2; simp at h2
        · rw [hmono_cs r₂ r₁ hgt h2.1 h2.2.1] at h1; simp at h1
      have hsum3 : (∑ r ∈ Finset.range T, if ((st r u).knownParMap r).isSome ∧
          (st r u).bcastSent = false then (kidsH u).card else 0) ≤ (kidsH u).card := by
        refine detSum_ite_atMostOnce T (kidsH u).card _ fun r₁ r₂ _ _ h1 h2 ↦ ?_
        by_contra hne
        have hmono_bs : ∀ a b, a < b → ((st a u).knownParMap a).isSome →
            (st b u).bcastSent = true := by
          intro a b hab hks
          have hs1 : (st (a + 1) u).bcastSent = true := by
            rw [hst_succ, bfsViaSpannerProtocol_recv_bcastSent]; simp [hks]
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
          clear hab
          induction m with
          | zero => exact hs1
          | succ m ihm =>
            rw [← Nat.add_assoc, hst_succ, bfsViaSpannerProtocol_recv_bcastSent]; simp [ihm]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [hmono_bs r₁ r₂ hlt h1.1] at h2; simp at h2
        · rw [hmono_bs r₂ r₁ hgt h2.1] at h1; simp at h1
      omega
    refine (Finset.sum_le_sum fun u _ ↦ hper_u u).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hdeg_sum : ∑ u : V, H.degree u = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
    have hones : ∑ _u : V, (1 : ℕ) = Fintype.card V := by simp
    have hkids_sum : ∑ u : V, (kidsH u).card ≤ Fintype.card V := by
      calc
        ∑ u : V, (kidsH u).card
            = ((Finset.univ : Finset V).biUnion kidsH).card := by
              rw [Finset.card_biUnion]
              intro u₁ _ u₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro c hc1 hc2
              have h1 := (Finset.mem_filter.mp hc1).2
              have h2 := (Finset.mem_filter.mp hc2).2
              rw [h1] at h2
              exact hne (Option.some.inj h2)
        _ ≤ (Finset.univ : Finset V).card := Finset.card_le_univ _
        _ = Fintype.card V := Finset.card_univ
    omega
  exact ⟨htree, hmsg_bound⟩

end BFSViaSpannerSpec

/-! ### Full Deterministic BFS and Theorem `thm:deterministicResult` (`main.tex:463-466`) -/

section DeterministicBFSTheorem

/-- Full deterministic BFS protocol in `KT1` LOCAL (`main.tex:457-466`):
1. Runs `haeuplerKT1Protocol.carry Bool` for `2 * haeuplerRounds k` rounds (`k = haeuplerIters n`)
   to build a `(2 * k)`-spanner `H` with `≤ k * n` edges.
2. Runs `bfsViaSpannerProtocol` on `H` to compute and broadcast the exact canonical BFS tree of `G`.
-/
noncomputable def deterministicBFSProtocol (k : ℕ) :=
  ((haeuplerKT1Protocol.carry Bool).preMap fun _ _ (b : Bool) ↦ ((), b)).seq
    (2 * haeuplerRounds k) bfsViaSpannerProtocol

/-- **Theorem `thm:deterministicResult` (`main.tex:463-466`)**:
There exist universal constants `C_time, C_msg > 0` such that `deterministicBFSProtocol` is a
deterministic distributed algorithm in `KT1` LOCAL that, on every finite connected graph `G`
(`n ≥ 2`, diameter `≤ D`) with injective IDs and designated root `root`, terminates in at most
`C_time * (D * log n + (log n)^2)` rounds and constructs a valid BFS tree
`SimpleGraph.IsBFSTree G (parentGraph id out) root` using at most `C_msg * n * (log n)^2` messages.
-/
theorem thm_deterministicResult :
    ∃ C_time C_msg : ℝ, 0 < C_time ∧ 0 < C_msg ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (_hn : 2 ≤ Fintype.card V) (_hconn : G.Connected)
        {id : V → ℕ} (_hid : Function.Injective id)
        (root : V) (D : ℕ) (_hD : ∀ u : V, G.dist root u ≤ D),
        let n := Fintype.card V
        let k := haeuplerIters n
        let T := 2 * haeuplerRounds k + (6 * k * D + 3)
        let inp : V → Bool := fun v ↦ decide (v = root)
        let out := (deterministicBFSProtocol k).run G id inp T
        (T : ℝ) ≤ C_time * ((D : ℝ) * Real.log n + (Real.log n) ^ 2) ∧
        SimpleGraph.IsBFSTree G (parentGraph id out) root ∧
        (((deterministicBFSProtocol k).totalMessages G id inp T : ℝ) ≤
          C_msg * (n : ℝ) * (Real.log n) ^ 2) := by
  refine ⟨100, 128, by norm_num, by norm_num, ?_⟩
  intro V _ _ G _ hn hconn id hid root D hD n k T inp out
  classical
  have : Nonempty V := ⟨root⟩
  have hk_log : (k : ℝ) ≤ 4 * Real.log n := haeuplerIters_le_four_mul_log hn
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log n :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hlog_pos : 0 < Real.log n := by linarith
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by
    have hk1 : k = Nat.log 2 n + 1 := haeuplerIters_eq n
    rw [hk1]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]
  have h1_le_4log2 : (1 : ℝ) ≤ 4 * (Real.log n) ^ 2 := by
    have : (1 / 2 : ℝ) ^ 2 ≤ (Real.log n) ^ 2 := pow_le_pow_left₀ (by norm_num) hlog_ge 2
    linarith [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
  have hk2_le : (k : ℝ) ^ 2 ≤ 16 * (Real.log n) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hk_log 2
    linarith [show (4 * Real.log n) ^ 2 = 16 * (Real.log n) ^ 2 by ring]
  have hT_bound : (T : ℝ) ≤ 100 * ((D : ℝ) * Real.log n + (Real.log n) ^ 2) := by
    have hT_eq : (T : ℝ) = 2 * ((k : ℝ) * ((k : ℝ) + 1)) + (6 * (k : ℝ) * (D : ℝ) + 3) := by
      dsimp only [T]; rw [haeuplerRounds_eq]; push_cast; ring
    rw [hT_eq]
    have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    nlinarith
  have hsp := lem_haeupler_kt1 G id hid
  let hNbrs := haeuplerKT1Protocol.run G id (fun _ ↦ ()) (2 * haeuplerRounds k)
  let H := edgeOutputGraph id hNbrs
  have hHG : H ≤ G := hsp.2.1.1
  have hH_dist : ∀ u : V, H.dist root u ≤ 2 * k * D := by
    intro u
    have hreal : (H.dist root u : ℝ) ≤ (2 * (k : ℝ)) * (G.dist root u : ℝ) :=
      (hsp.2.1.2 root u (hconn root u)).2
    have hnat : H.dist root u ≤ 2 * k * G.dist root u := by exact_mod_cast hreal
    exact hnat.trans (Nat.mul_le_mul_left (2 * k) (hD u))
  have hconnH : H.Connected := SimpleGraph.Connected.mk fun u v ↦ (hsp.2.1.2 u v (hconn u v)).1
  have hstage1_run :
      ((haeuplerKT1Protocol.carry Bool).preMap fun _ _ (b : Bool) ↦ ((), b)).run G id inp
        (2 * haeuplerRounds k) = fun v ↦ (hNbrs v, decide (v = root)) := by
    funext v
    rw [KT1Protocol.preMap_run, KT1Protocol.carry_run]
  have hbfs := bfsViaSpannerProtocol_spec G H hHG hconnH hid hNbrs hsp.1 root (2 * k * D) hH_dist
    (6 * k * D + 3) (by rw [show 3 * (2 * k * D) = 6 * k * D by ring])
  have hrun_eq : out = bfsViaSpannerProtocol.run G id (fun v ↦ (hNbrs v, decide (v = root)))
      (6 * k * D + 3) := by
    funext u
    dsimp only [out, deterministicBFSProtocol, T]
    rw [KT1Protocol.seq_run, hstage1_run]
  refine ⟨hT_bound, hrun_eq ▸ hbfs.1, ?_⟩
  have hmsg_eq : (deterministicBFSProtocol k).totalMessages G id inp T =
      haeuplerKT1Protocol.totalMessages G id (fun _ ↦ ()) (2 * haeuplerRounds k) +
      bfsViaSpannerProtocol.totalMessages G id (fun v ↦ (hNbrs v, decide (v = root)))
        (6 * k * D + 3) := by
    dsimp only [deterministicBFSProtocol, T]
    rw [KT1Protocol.seq_totalMessages, KT1Protocol.preMap_totalMessages,
      KT1Protocol.carry_totalMessages, hstage1_run]
  rw [hmsg_eq]
  have hmsg_nat :
      haeuplerKT1Protocol.totalMessages G id (fun _ ↦ ()) (2 * haeuplerRounds k) +
      bfsViaSpannerProtocol.totalMessages G id (fun v ↦ (hNbrs v, decide (v = root)))
        (6 * k * D + 3) ≤
        2 * n * haeuplerRounds k + (2 * (k * n) + 2 * n) := by
    have h1 := hsp.2.2.2
    have h2 := hbfs.2
    have h3 : H.edgeFinset.card ≤ k * n := hsp.2.2.1
    dsimp only [n, k] at h1 h2 h3 ⊢
    omega
  have hmsg_real :
      ((haeuplerKT1Protocol.totalMessages G id (fun _ ↦ ()) (2 * haeuplerRounds k) +
        bfsViaSpannerProtocol.totalMessages G id (fun v ↦ (hNbrs v, decide (v = root)))
          (6 * k * D + 3) : ℕ) : ℝ) ≤
        2 * (n : ℝ) * ((k : ℝ) * ((k : ℝ) + 1)) + (2 * ((k : ℝ) * (n : ℝ)) + 2 * (n : ℝ)) := by
    have hmsg_nat' :
        haeuplerKT1Protocol.totalMessages G id (fun _ ↦ ()) (2 * haeuplerRounds k) +
        bfsViaSpannerProtocol.totalMessages G id (fun v ↦ (hNbrs v, decide (v = root)))
          (6 * k * D + 3) ≤
          2 * n * (k * (k + 1)) + (2 * (k * n) + 2 * n) := by
      rw [← haeuplerRounds_eq k]
      exact hmsg_nat
    exact_mod_cast hmsg_nat'
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h6k2 : 2 * (k : ℝ) * ((k : ℝ) + 1) + 2 * (k : ℝ) + 2 ≤ 8 * (k : ℝ) ^ 2 := by nlinarith
  have h8k2 : 8 * (k : ℝ) ^ 2 ≤ 128 * (Real.log n) ^ 2 := by linarith
  calc
    ((haeuplerKT1Protocol.totalMessages G id (fun _ ↦ ()) (2 * haeuplerRounds k) +
        bfsViaSpannerProtocol.totalMessages G id (fun v ↦ (hNbrs v, decide (v = root)))
          (6 * k * D + 3) : ℕ) : ℝ)
        ≤ (n : ℝ) * (2 * (k : ℝ) * ((k : ℝ) + 1) + 2 * (k : ℝ) + 2) := by linarith
    _ ≤ (n : ℝ) * (128 * (Real.log n) ^ 2) :=
          mul_le_mul_of_nonneg_left (h6k2.trans h8k2) hn_nn
    _ = 128 * (n : ℝ) * (Real.log n) ^ 2 := by ring

end DeterministicBFSTheorem

end Papers.arxiv_2411_07011
