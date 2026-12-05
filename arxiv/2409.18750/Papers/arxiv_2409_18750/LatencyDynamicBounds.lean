module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Luciano Gualà, Stefano Leucci,
   Guido Proietti, Alessandro Straziota, "Temporal queries for dynamic temporal forests",
   arXiv:2409.18750, https://arxiv.org/abs/2409.18750. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18750.LatencyDynamicForest
import Mathlib.Tactic.Ring

/-!
# Incremental and Decremental Dynamic Latency Temporal Forests (Section 4, Theorem 3)

This module proves **Theorem 3 (`\label{thm:incremental_decremantal_latencies}`,
`main.tex:501-505`)** of *Temporal queries for dynamic temporal forests* (`arXiv:2409.18750`).

## Main definitions

* `latencyForestIncCharge`, `latencyForestDecCharge`: amortized upper charges (`O(log M)` updates
  and reachability, `O(log L · log M)` EA and LD).
* `latencyForestIncPotential`, `latencyForestDecPotential`: two-copy harmonic potentials
  `Φ_inc(52, F) + Φ_inc(52, -F)` and `Φ_dec(72, F) + Φ_dec(72, -F)`.
* `latencyForestIncRefinement`, `latencyForestDecRefinement`: verified refinements for the
  incremental and decremental latency-forest specifications.

## Main results

* `latencyForestInc_amortized`, `latencyForestDec_amortized`: `Refinement.Amortized` certificates.
* `thm_incremental_decremental_latencies`:
  Theorem 3 package including realized `Cslib.DataStructure.Amortized` bounds on
  `latencyForestLowerImpl V`, linear space `≤ n + 12 * M`, and build/potential bounds.
-/

public section

namespace Papers.arxiv_2409_18750

open Cslib.DataStructure Cslib.DataStructure.AVLTree

section LatencyDynamicBoundsMain

variable {V : Type} [LinearOrder V]

/-! ### Amortized Charges & Harmonic Potentials (Theorem 3) -/

/-- Amortized upper operation charge for the incremental latency temporal forest
(`\label{thm:incremental_decremantal_latencies}`, `main.tex:501-505`). -/
@[expose] def latencyForestIncCharge (S : DynamicLatencyForestState V) :
    LatencyForestOp V → ℕ
  | .eaQuery _ _ _ => 25 * logBound S.maxEdgeLabels * logBound S.totalLabels
  | .ldQuery _ _ _ => 25 * logBound S.maxEdgeLabels * logBound S.totalLabels
  | .reachQuery _ _ _ _ => 15 * logBound S.totalLabels
  | .addSingleton _ => 1
  | .addLabel _ _ _ => 520 * logBound S.totalLabels
  | .link _ _ _ _ => 520 * logBound S.totalLabels
  | .delSingleton _ => 0
  | .delLabel _ _ _ => 0
  | .cut _ => 0

/-- Amortized upper operation charge for the decremental latency temporal forest
(`\label{thm:incremental_decremantal_latencies}`, `main.tex:501-505`). -/
@[expose] def latencyForestDecCharge (S : DynamicLatencyForestState V) :
    LatencyForestOp V → ℕ
  | .eaQuery _ _ _ => 25 * logBound S.maxEdgeLabels * logBound S.totalLabels
  | .ldQuery _ _ _ => 25 * logBound S.maxEdgeLabels * logBound S.totalLabels
  | .reachQuery _ _ _ _ => 15 * logBound S.totalLabels
  | .delSingleton _ => 1
  | .delLabel _ _ _ => 400 * logBound S.totalLabels
  | .cut _ => 400 * logBound S.totalLabels
  | .addSingleton _ => 0
  | .addLabel _ _ _ => 0
  | .link _ _ _ _ => 0

/-- Two-copy incremental harmonic potential `Φ_inc(52, F) + Φ_inc(52, -F)` (`main.tex:564`). -/
@[expose] noncomputable def latencyForestIncPotential
    (e : (latencyForestLowerSpec V).State) : ℕ :=
  incPotential 52 (latencyForestAbs e).F + incPotential 52 (latencyForestAbs e).F.neg

/-- Two-copy decremental harmonic potential `Φ_dec(72, F) + Φ_dec(72, -F)` (`main.tex:585`). -/
@[expose] noncomputable def latencyForestDecPotential
    (e : (latencyForestLowerSpec V).State) : ℕ :=
  decPotential 72 (latencyForestAbs e).F + decPotential 72 (latencyForestAbs e).F.neg

theorem latencyForestIncPotential_empty :
    latencyForestIncPotential
      (buildLatencyForest (DynamicLatencyForestState.empty (V := V))) = 0 := by
  unfold latencyForestIncPotential
  rw [(buildLatencyForest_spec (DynamicLatencyForestState.empty (V := V))).2.1]
  have hM0 : (DynamicLatencyForestState.empty (V := V)).F.totalLabels = 0 := by
    rw [LatencyTemporalForest.totalLabels_eq]; rfl
  have hM0n : (DynamicLatencyForestState.empty (V := V)).F.neg.totalLabels = 0 := by
    have := (DynamicLatencyForestState.empty (V := V)).totalLabels_neg
    rw [DynamicLatencyForestState.totalLabels_eq, DynamicLatencyForestState.totalLabels_eq,
      DynamicLatencyForestState.neg_F] at this
    omega
  rw [incPotential_eq, incPotential_eq, hM0, hM0n, harmonicPotential_zero, harmonicPotential_zero]

/-! ### Shared Query & Update Step Lemmas -/

private theorem lf_logBound_two_mul_add_two_le (n : ℕ) :
    logBound (2 * n + 2) ≤ 3 * logBound n := by
  have h1 := logBound_two_mul_le (n + 1)
  have h2 := logBound_add_one_le n
  have h3 := one_le_logBound n
  have h4 : 2 * n + 2 = 2 * (n + 1) := by omega
  rw [h4]; omega

theorem lf_parent_grandparent_bind (S : DynamicLatencyForestState V)
    {u v : V} (hp : S.F.forest.parent u = some v)
    (body : V → Option V → (latencyForestLowerSpec V).Client Unit)
    {post : Unit → (latencyForestLowerSpec V).State → Prop} (bud : ℕ)
    (hbody : StateTransitionSpec.CostHoare (latencyForestLowerCharge V) (latencyForestCoupled S)
      (body v (S.F.forest.parent v)) post (fun _ => bud)) :
    StateTransitionSpec.CostHoare (latencyForestLowerCharge V) (latencyForestCoupled S)
      (do
        let vOpt ← lfLiftTop ((dwfSpec V).call (.parent u))
        doOpt vOpt fun v' => do
          let gv ← lfLiftTop ((dwfSpec V).call (.parent v'))
          body v' gv)
      post
      (fun _ => 4 * logBound S.totalLabels + bud) := by
  have hs1 := lfTop_read_costHoare S (.parent u) (fun _ _ => ⟨trivial, rfl⟩) (some v)
    (by rw [dwfStep_parent, nonIsolatedForest_parent, hp])
  have hs2 := lfTop_read_costHoare S (.parent v) (fun _ _ => ⟨trivial, rfl⟩)
    (S.F.forest.parent v) (by rw [dwfStep_parent, nonIsolatedForest_parent])
  refine costHoare_bind_val hs1
    (next := fun _ => 2 * logBound S.totalLabels + bud) ?_ (fun _ _ _ _ => by omega)
  rw [doOpt_some]
  exact costHoare_bind_val hs2 (next := fun _ => bud) hbody (fun _ _ _ _ => by omega)

private theorem lf_totalLabels_addLabel (S : DynamicLatencyForestState V) {u v : V} {ℓ α : ℤ}
    (hp : S.F.forest.parent u = some v) (hvalid : ℓ ≤ α) (hnot : (ℓ, α) ∉ S.F.labels u) :
    (S.addLabel u ℓ α).F.totalLabels = S.F.totalLabels + 1 := by
  have hcond : S.F.forest.parent u ≠ none ∧ ℓ ≤ α := ⟨by simp [hp], hvalid⟩
  have hu : u ∈ S.F.forest.verts := S.F.forest.mem_of_parent_some hp
  have hfor : (S.addLabel u ℓ α).F.forest = S.F.forest := S.addLabel_F_forest_of_valid hcond
  have hD' : ∀ x, (S.addLabel u ℓ α).F.labels x =
      if x = u then insert (ℓ, α) (S.F.labels u) else S.F.labels x :=
    fun x => S.addLabel_F_labels_of_valid hcond x
  rw [LatencyTemporalForest.totalLabels_eq, LatencyTemporalForest.totalLabels_eq, hfor]
  rw [← Finset.add_sum_erase _ _ hu,
    ← Finset.add_sum_erase _ (fun y => (S.F.labels y).card) hu]
  have hsum : (S.F.forest.verts.erase u).sum (fun y => ((S.addLabel u ℓ α).F.labels y).card) =
      (S.F.forest.verts.erase u).sum (fun y => (S.F.labels y).card) :=
    Finset.sum_congr rfl fun y hy => by simp [hD' y, (Finset.mem_erase.mp hy).1]
  rw [hsum, hD' u]; simp [hnot]; omega

private theorem lf_totalLabels_link (S : DynamicLatencyForestState V) {u v : V} {ℓ α : ℤ}
    (hu : u ∈ S.F.forest.verts) (hv : v ∈ S.F.forest.verts)
    (hroot : S.F.forest.parent u = none) (hdiff : S.F.forest.rootOf u ≠ S.F.forest.rootOf v)
    (hvalid : ℓ ≤ α) :
    (S.link u v ℓ α).F.totalLabels = S.F.totalLabels + 1 := by
  have hcond : u ∈ S.F.forest.verts ∧ v ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧
      S.F.forest.rootOf u ≠ S.F.forest.rootOf v ∧ ℓ ≤ α := ⟨hu, hv, hroot, hdiff, hvalid⟩
  have hlab0 : S.F.labels u = ∅ := S.F.labels_empty_of_root u hroot
  have hfor : (S.link u v ℓ α).F.forest = S.F.forest.link u v hu hv hroot hdiff :=
    S.link_F_forest_of_valid hcond
  have hD' : ∀ x, (S.link u v ℓ α).F.labels x =
      if x = u then {(ℓ, α)} else S.F.labels x :=
    fun x => S.link_F_labels_of_valid hcond x
  rw [LatencyTemporalForest.totalLabels_eq, LatencyTemporalForest.totalLabels_eq, hfor,
    RootedForest.verts_link]
  rw [← Finset.add_sum_erase _ _ hu,
    ← Finset.add_sum_erase _ (fun y => (S.F.labels y).card) hu]
  have hsum : (S.F.forest.verts.erase u).sum (fun y => ((S.link u v ℓ α).F.labels y).card) =
      (S.F.forest.verts.erase u).sum (fun y => (S.F.labels y).card) :=
    Finset.sum_congr rfl fun y hy => by simp [hD' y, (Finset.mem_erase.mp hy).1]
  rw [hsum, hD' u, hlab0]; simp; omega

private theorem lf_totalLabels_delLabel (S : DynamicLatencyForestState V) {u v : V} {ℓ α : ℤ}
    (hp : S.F.forest.parent u = some v) (hmem : (ℓ, α) ∈ S.F.labels u)
    (hne : ((S.F.labels u).erase (ℓ, α)).Nonempty) :
    (S.delLabel u ℓ α).F.totalLabels + 1 = S.F.totalLabels := by
  have hcond : S.F.forest.parent u ≠ none ∧ ((S.F.labels u).erase (ℓ, α)).Nonempty :=
    ⟨by simp [hp], hne⟩
  have hu : u ∈ S.F.forest.verts := S.F.forest.mem_of_parent_some hp
  have hfor : (S.delLabel u ℓ α).F.forest = S.F.forest := S.delLabel_F_forest_of_valid hcond
  have hD' : ∀ x, (S.delLabel u ℓ α).F.labels x =
      if x = u then (S.F.labels u).erase (ℓ, α) else S.F.labels x :=
    fun x => S.delLabel_F_labels_of_valid hcond x
  rw [LatencyTemporalForest.totalLabels_eq, LatencyTemporalForest.totalLabels_eq, hfor]
  rw [← Finset.add_sum_erase _ _ hu,
    ← Finset.add_sum_erase _ (fun y => (S.F.labels y).card) hu]
  have hsum : (S.F.forest.verts.erase u).sum (fun y => ((S.delLabel u ℓ α).F.labels y).card) =
      (S.F.forest.verts.erase u).sum (fun y => (S.F.labels y).card) :=
    Finset.sum_congr rfl fun y hy => by simp [hD' y, (Finset.mem_erase.mp hy).1]
  rw [hsum, hD' u]; simp only [↓reduceIte]
  have hcard := Finset.card_erase_add_one hmem
  omega

private theorem lf_totalLabels_cut (S : DynamicLatencyForestState V) {u v : V}
    (hp : S.F.forest.parent u = some v) (hcard1 : (S.F.labels u).card = 1) :
    (S.cut u).F.totalLabels + 1 = S.F.totalLabels := by
  have hne : S.F.forest.parent u ≠ none := by simp [hp]
  have hu : u ∈ S.F.forest.verts := S.F.forest.mem_of_parent_some hp
  have hfor : (S.cut u).F.forest = S.F.forest.cut u := S.cut_F_forest_of_ne hne
  have hD' : ∀ x, (S.cut u).F.labels x = if x = u then ∅ else S.F.labels x :=
    fun x => S.cut_F_labels_of_ne hne x
  rw [LatencyTemporalForest.totalLabels_eq, LatencyTemporalForest.totalLabels_eq, hfor,
    RootedForest.verts_cut]
  rw [← Finset.add_sum_erase _ _ hu,
    ← Finset.add_sum_erase _ (fun y => (S.F.labels y).card) hu]
  have hsum : (S.F.forest.verts.erase u).sum (fun y => ((S.cut u).F.labels y).card) =
      (S.F.forest.verts.erase u).sum (fun y => (S.F.labels y).card) :=
    Finset.sum_congr rfl fun y hy => by simp [hD' y, (Finset.mem_erase.mp hy).1]
  rw [hsum, hD' u]; simp [hcard1]; omega

theorem lf_eaQuery_costHoare (S : DynamicLatencyForestState V) (u v : V) (t : ExtInt) :
    StateTransitionSpec.CostHoare (latencyForestLowerCharge V) (latencyForestCoupled S)
      (latencyForestOpClient V (.eaQuery u v t))
      (fun a e' => a = latEA S.F u v t ∧ latencyForestCoupled S e')
      (fun _ => 25 * logBound S.maxEdgeLabels * logBound S.totalLabels) := by
  have hM_neg : S.F.neg.totalLabels = S.totalLabels := S.totalLabels_neg
  have hL_neg : S.F.neg.maxEdgeLabels = S.maxEdgeLabels := S.maxEdgeLabels_neg
  rw [latencyForestOpClient_eaQuery]
  exact lfComputeEA_spec S S.F rfl
    (fun a k s => lfLiftC1 (latCopyUpwardEA a k s))
    (fun a k s => lfLiftC2 (latCopyUpwardLD a k s))
    (fun a b s hanc =>
      (lfLiftC1_costHoare (latCopyUpwardEA_spec S.F hanc s)
        (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
          latCopyInv S.F.neg e.2.2) (fun _ _ h => h)).consequence
        (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h3, h1, h2, h4⟩)
        (fun _ _ ⟨⟨hr, h3⟩, h1, h2, h4⟩ => ⟨hr, h1, h2, h3, h4⟩) (fun _ _ => le_rfl))
    (fun a b s hanc =>
      (lfLiftC2_costHoare (latCopyUpwardLD_spec S.F.neg hanc s)
        (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
          latCopyInv S.F e.2.1) (fun _ _ h => h)).consequence
        (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h4, h1, h2, h3⟩)
        (fun _ _ ⟨⟨hr, h4⟩, h1, h2, h3⟩ => ⟨hr, h1, h2, h3, h4⟩)
        (fun _ _ => by rw [hM_neg, hL_neg]))
    u v t

theorem lf_ldQuery_costHoare (S : DynamicLatencyForestState V) (u v : V) (t : ExtInt) :
    StateTransitionSpec.CostHoare (latencyForestLowerCharge V) (latencyForestCoupled S)
      (latencyForestOpClient V (.ldQuery u v t))
      (fun a e' => a = latLD S.F u v t ∧ latencyForestCoupled S e')
      (fun _ => 25 * logBound S.maxEdgeLabels * logBound S.totalLabels) := by
  have hM_neg : S.F.neg.totalLabels = S.totalLabels := S.totalLabels_neg
  rw [latencyForestOpClient_ldQuery]
  have hea_neg := lfComputeEA_spec S S.F.neg rfl
    (fun a k s => lfLiftC2 (latCopyUpwardEA a k s))
    (fun a k s => lfLiftC1 (latCopyUpwardLD a k s))
    (fun a b s hanc =>
      (lfLiftC2_costHoare (latCopyUpwardEA_spec S.F.neg hanc s)
        (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
          latCopyInv S.F e.2.1) (fun _ _ h => h)).consequence
        (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h4, h1, h2, h3⟩)
        (fun _ _ ⟨⟨hr, h4⟩, h1, h2, h3⟩ => ⟨hr, h1, h2, h3, h4⟩)
        (fun _ _ => by rw [hM_neg]))
    (fun a b s hanc =>
      (lfLiftC1_costHoare (latCopyUpwardLD_spec S.F hanc s)
        (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
          latCopyInv S.F.neg e.2.2) (fun _ _ h => h)).consequence
        (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h3, h1, h2, h4⟩)
        (fun _ _ ⟨⟨hr, h3⟩, h1, h2, h4⟩ =>
          ⟨by rw [S.F.neg_neg]; exact hr, h1, h2, h3, h4⟩)
        (fun _ _ => le_rfl))
    v u (negExtInt t)
  refine costHoare_bind_val hea_neg (next := fun _ => 0) ?_ (fun _ _ _ _ => by omega)
  exact StateTransitionSpec.CostHoare.pure _ fun _ h =>
    ⟨(lat_lemma_LD_eq_minusEA S.F u v t).symm, h⟩

theorem lf_addSingleton_costHoare (S : DynamicLatencyForestState V) {u : V}
    (hu : u ∉ S.F.forest.verts) :
    StateTransitionSpec.CostHoare (latencyForestLowerCharge V) (latencyForestCoupled S)
      (latencyForestOpClient V (.addSingleton u))
      (fun _ e' => latencyForestCoupled (S.addSingleton u) e')
      (fun _ => 1) ∧
    incPotential 52 (S.addSingleton u).F = incPotential 52 S.F ∧
    incPotential 52 (S.addSingleton u).F.neg = incPotential 52 S.F.neg := by
  have hinner : StateTransitionSpec.CostHoare (vertexSetCharge (V := V))
      (fun vs => vs = S.F.forest.verts)
      ((vertexSetSpec V).call (.add u))
      (fun _ vs' => vs' = insert u S.F.forest.verts) (fun _ => 1) :=
    StateTransitionSpec.CostHoare.call_ofFn (D := vertexSetSpec V)
      (charge := vertexSetCharge (V := V)) (.add u)
      fun vs hvs => by subst hvs; exact ⟨hu, rfl⟩
  have hpar_eq : ∀ x, (S.addSingleton u).F.forest.parent x = S.F.forest.parent x := fun x => by
    change (S.F.forest.addSingleton u).parent x = _; exact RootedForest.parent_addSingleton _ _ _
  have hnodes1 : latAuxNodes (S.addSingleton u).F = latAuxNodes S.F := by
    ext a
    simp only [mem_latAuxNodes_iff, DynamicLatencyForestState.addSingleton_F_forest,
      DynamicLatencyForestState.addSingleton_F_labels, RootedForest.verts_addSingleton,
      Finset.mem_insert]
    constructor
    · rintro ⟨rfl | ha, hlab⟩
      · rw [S.F.labels_empty_of_root _ (S.F.forest.parent_of_notMem _ hu)] at hlab
        exact (Finset.notMem_empty _ hlab).elim
      · exact ⟨ha, hlab⟩
    · rintro ⟨ha, hlab⟩; exact ⟨Or.inr ha, hlab⟩
  have hnodes2 : latAuxNodes (S.addSingleton u).F.neg = latAuxNodes S.F.neg := by
    ext a
    simp only [mem_latAuxNodes_iff, LatencyTemporalForest.neg_forest,
      LatencyTemporalForest.neg_labels, DynamicLatencyForestState.addSingleton_F_forest,
      DynamicLatencyForestState.addSingleton_F_labels, RootedForest.verts_addSingleton,
      Finset.mem_insert]
    constructor
    · rintro ⟨rfl | ha, hlab⟩
      · rw [S.F.labels_empty_of_root _ (S.F.forest.parent_of_notMem _ hu)] at hlab
        simp at hlab
      · exact ⟨ha, hlab⟩
    · rintro ⟨ha, hlab⟩; exact ⟨Or.inr ha, hlab⟩
  obtain ⟨haux1, hblk1, hH1, hall1, _⟩ := ofLatAuxForest_eq_of_same hnodes1 hpar_eq (fun _ => rfl)
  obtain ⟨haux2, hblk2, hH2, hall2, _⟩ := ofLatAuxForest_eq_of_same hnodes2 hpar_eq (fun _ => rfl)
  have hM1 : (S.addSingleton u).F.totalLabels = S.F.totalLabels := by
    rw [← latAuxNodes_card, hnodes1, latAuxNodes_card]
  have hM2 : (S.addSingleton u).F.neg.totalLabels = S.F.neg.totalLabels := by
    rw [← latAuxNodes_card, hnodes2, latAuxNodes_card]
  refine ⟨?_, ?_, ?_⟩
  · rw [latencyForestOpClient_addSingleton]
    refine (lfLiftV_costHoare hinner
      (fun e => e.1.2 = nonIsolatedForest S.F.forest ∧ latCopyInv S.F e.2.1 ∧
        latCopyInv S.F.neg e.2.2) (fun _ _ h => h)).consequence
      (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩)
      (fun _ e' ⟨h1, h2, h3, h4⟩ => ⟨?_, ?_, ?_, ?_⟩) (fun _ _ => le_rfl)
    · rw [h1]; change _ = (S.F.forest.addSingleton u).verts
      exact (RootedForest.verts_addSingleton S.F.forest u).symm
    · rw [h2]; exact (nonIsolatedForest_addSingleton S.F.forest u hu).symm
    · exact ⟨h3.1.trans haux1.symm, h3.2.1, fun v => (h3.2.2.1 v).trans (hblk1 v).symm,
        fun v => (h3.2.2.2 v).trans (hH1 v).symm⟩
    · exact ⟨h4.1.trans haux2.symm, h4.2.1, fun v => (h4.2.2.1 v).trans (hblk2 v).symm,
        fun v => (h4.2.2.2 v).trans (hH2 v).symm⟩
  · rw [incPotential_eq, incPotential_eq, hM1, hall1]
  · rw [incPotential_eq, incPotential_eq, hM2, hall2]

theorem lf_delSingleton_costHoare (S : DynamicLatencyForestState V) {u : V}
    (hu_v : u ∈ S.F.forest.verts) (hu_r : S.F.forest.parent u = none)
    (hu_l : ∀ x, S.F.forest.parent x ≠ some u) :
    StateTransitionSpec.CostHoare (latencyForestLowerCharge V) (latencyForestCoupled S)
      (latencyForestOpClient V (.delSingleton u))
      (fun _ e' => latencyForestCoupled (S.delSingleton u) e')
      (fun _ => 1) ∧
    decPotential 72 (S.delSingleton u).F = decPotential 72 S.F ∧
    decPotential 72 (S.delSingleton u).F.neg = decPotential 72 S.F.neg := by
  have hcond : u ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧
      ∀ x, S.F.forest.parent x ≠ some u := ⟨hu_v, hu_r, hu_l⟩
  have hinner : StateTransitionSpec.CostHoare (vertexSetCharge (V := V))
      (fun vs => vs = S.F.forest.verts)
      ((vertexSetSpec V).call (.del u))
      (fun _ vs' => vs' = S.F.forest.verts.erase u) (fun _ => 1) :=
    StateTransitionSpec.CostHoare.call_ofFn (D := vertexSetSpec V)
      (charge := vertexSetCharge (V := V)) (.del u)
      fun vs hvs => by subst hvs; exact ⟨hu_v, rfl⟩
  have hfor_del : (S.delSingleton u).F.forest = S.F.forest.delSingleton u hu_l :=
    S.delSingleton_F_forest_of_valid hcond
  have hpar_eq : ∀ x, (S.delSingleton u).F.forest.parent x = S.F.forest.parent x := fun x => by
    rw [hfor_del, RootedForest.parent_delSingleton]; by_cases hxu : x = u <;> simp [hxu, hu_r]
  have hlab_eq : ∀ x, (S.delSingleton u).F.labels x = S.F.labels x :=
    fun x => congrFun (S.delSingleton_F_labels_of_valid hcond) x
  have hverts_eq : (S.delSingleton u).F.forest.verts = S.F.forest.verts.erase u := by
    rw [hfor_del, RootedForest.verts_delSingleton]
  have hnodes1 : latAuxNodes (S.delSingleton u).F = latAuxNodes S.F := by
    ext a; rw [mem_latAuxNodes_iff, mem_latAuxNodes_iff, hverts_eq, hlab_eq, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, ha⟩, hlab⟩; exact ⟨ha, hlab⟩
    · rintro ⟨ha, hlab⟩
      refine ⟨⟨fun heq => ?_, ha⟩, hlab⟩
      rw [heq, S.F.labels_empty_of_root u hu_r] at hlab; exact Finset.notMem_empty _ hlab
  have hnodes2 : latAuxNodes (S.delSingleton u).F.neg = latAuxNodes S.F.neg := by
    ext a
    rw [mem_latAuxNodes_iff, mem_latAuxNodes_iff]
    change (a.vertex ∈ (S.delSingleton u).F.forest.verts ∧
      (a.departure, a.arrival) ∈
        ((S.delSingleton u).F.labels a.vertex).image (fun p => (-p.2, -p.1))) ↔
      (a.vertex ∈ S.F.forest.verts ∧
        (a.departure, a.arrival) ∈ (S.F.labels a.vertex).image (fun p => (-p.2, -p.1)))
    rw [hverts_eq, hlab_eq, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, ha⟩, hlab⟩; exact ⟨ha, hlab⟩
    · rintro ⟨ha, hlab⟩
      refine ⟨⟨fun heq => ?_, ha⟩, hlab⟩
      rw [heq, S.F.labels_empty_of_root u hu_r] at hlab; simp at hlab
  obtain ⟨haux1, hblk1, hH1, _, hrr1⟩ := ofLatAuxForest_eq_of_same hnodes1 hpar_eq hlab_eq
  obtain ⟨haux2, hblk2, hH2, _, hrr2⟩ := ofLatAuxForest_eq_of_same hnodes2 hpar_eq
    (fun x => by simp [hlab_eq x])
  have hM1 : (S.delSingleton u).F.totalLabels = S.F.totalLabels := by
    rw [← latAuxNodes_card, hnodes1, latAuxNodes_card]
  have hM2 : (S.delSingleton u).F.neg.totalLabels = S.F.neg.totalLabels := by
    rw [← latAuxNodes_card, hnodes2, latAuxNodes_card]
  refine ⟨?_, ?_, ?_⟩
  · rw [latencyForestOpClient_delSingleton]
    refine (lfLiftV_costHoare hinner
      (fun e => e.1.2 = nonIsolatedForest S.F.forest ∧ latCopyInv S.F e.2.1 ∧
        latCopyInv S.F.neg e.2.2) (fun _ _ h => h)).consequence
      (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩)
      (fun _ e' ⟨h1, h2, h3, h4⟩ => ⟨h1.trans hverts_eq.symm, ?_, ?_, ?_⟩) (fun _ _ => le_rfl)
    · rw [h2, hfor_del]; exact (nonIsolatedForest_delSingleton S.F.forest u hu_r hu_l).symm
    · exact ⟨h3.1.trans haux1.symm, fun x => (h3.2.1 x).trans (hlab_eq x).symm,
        fun x => (h3.2.2.1 x).trans (hblk1 x).symm, fun x => (h3.2.2.2 x).trans (hH1 x).symm⟩
    · exact ⟨h4.1.trans haux2.symm,
        fun x => (h4.2.1 x).trans (by simp [hlab_eq x]),
        fun x => (h4.2.2.1 x).trans (hblk2 x).symm, fun x => (h4.2.2.2 x).trans (hH2 x).symm⟩
  · rw [decPotential_eq, decPotential_eq, hM1, hrr1]
  · rw [decPotential_eq, decPotential_eq, hM2, hrr2]

private theorem lf_addLabel_step (S : DynamicLatencyForestState V) {u : V} {ℓ α : ℤ}
    (hne : S.F.forest.parent u ≠ none) (hvalid : ℓ ≤ α) (hnot : (ℓ, α) ∉ S.F.labels u) :
    let F' := (S.addLabel u ℓ α).F
    let A₁ := latAffectedBlock S.F u ℓ α
    let R₁ := A₁.filter (fun a => (∃ c ∈ A₁, a < c) ∧ latSigma S.F a ≠ latSigma F' a)
    let A₂ := latAffectedBlock S.F.neg u (-α) (-ℓ)
    let R₂ := A₂.filter (fun a => (∃ c ∈ A₂, a < c) ∧ latSigma S.F.neg a ≠ latSigma F'.neg a)
    StateTransitionSpec.CostHoare (latencyForestLowerCharge V) (latencyForestCoupled S)
      (latencyForestOpClient V (.addLabel u ℓ α))
      (fun _ e' => latencyForestCoupled (S.addLabel u ℓ α) e')
      (fun _ => 4 * logBound S.totalLabels + 94 * logBound (S.totalLabels + 1) +
        R₁.card * (13 * logBound (S.totalLabels + 1)) +
        R₂.card * (13 * logBound (S.totalLabels + 1))) ∧
    R₁.card * (13 * logBound (S.totalLabels + 1)) + incPotential 52 F' ≤
      (52 + 104 * logBound S.totalLabels) + incPotential 52 S.F ∧
    R₂.card * (13 * logBound (S.totalLabels + 1)) + incPotential 52 F'.neg ≤
      (52 + 104 * logBound S.totalLabels) + incPotential 52 S.F.neg := by
  intro F' A₁ R₁ A₂ R₂
  cases hp : S.F.forest.parent u with
  | none => exact (hne hp).elim
  | some v =>
    let gv := S.F.forest.parent v
    have hcond : S.F.forest.parent u ≠ none ∧ ℓ ≤ α := ⟨hne, hvalid⟩
    have hfor : F'.forest = S.F.forest := S.addLabel_F_forest_of_valid hcond
    have hD' : ∀ x, F'.labels x = if x = u then insert (ℓ, α) (S.F.labels u) else S.F.labels x :=
      fun x => S.addLabel_F_labels_of_valid hcond x
    have hvalid_neg : -α ≤ -ℓ := by omega
    have hnot_neg : (-α, -ℓ) ∉ S.neg.F.labels u := by
      intro hmem; rcases Finset.mem_image.mp hmem with ⟨⟨a, b⟩, hab, heq⟩
      have h1 : a = ℓ := neg_injective (Prod.mk.inj heq).2
      have h2 : b = α := neg_injective (Prod.mk.inj heq).1
      exact hnot (h1 ▸ h2 ▸ hab)
    have hneg_eq : (S.neg.addLabel u (-α) (-ℓ)).F = F'.neg := by
      change (S.neg.addLabel u (-α) (-ℓ)).F = (S.addLabel u ℓ α).neg.F
      rw [← S.neg_addLabel u ℓ α]
    have hM_neg : S.F.neg.totalLabels = S.totalLabels := S.totalLabels_neg
    have hM1 : F'.totalLabels = S.totalLabels + 1 := lf_totalLabels_addLabel S hp hvalid hnot
    have hM2 : F'.neg.totalLabels = S.totalLabels + 1 := by
      rw [← hneg_eq, lf_totalLabels_addLabel S.neg hp hvalid_neg hnot_neg]
      exact congrArg (· + 1) hM_neg
    have hstep_cost : StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
        (latencyForestCoupled S)
        (latencyForestOpClient V (.addLabel u ℓ α))
        (fun _ e' => latencyForestCoupled (S.addLabel u ℓ α) e')
        (fun _ => 4 * logBound S.totalLabels + 94 * logBound (S.totalLabels + 1) +
          R₁.card * (13 * logBound (S.totalLabels + 1)) +
          R₂.card * (13 * logBound (S.totalLabels + 1))) := by
      rw [latencyForestOpClient_addLabel]
      have hs3 : StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
          (latencyForestCoupled S)
          (lfLiftC1 (latCopyInsertNode u v gv ℓ α))
          (fun _ e' => e'.1.1 = S.F.forest.verts ∧ e'.1.2 = nonIsolatedForest S.F.forest ∧
            latCopyInv F' e'.2.1 ∧ latCopyInv S.F.neg e'.2.2)
          (fun _ => 47 * logBound (S.totalLabels + 1) +
            R₁.card * (13 * logBound (S.totalLabels + 1))) :=
        (lfLiftC1_costHoare (latCopyAddLabel_spec S hp rfl hvalid hnot)
          (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
            latCopyInv S.F.neg e.2.2) (fun _ _ h => h)).consequence
          (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h3, h1, h2, h4⟩)
          (fun _ _ ⟨h3', h1, h2, h4⟩ => ⟨h1, h2, h3', h4⟩) (fun _ _ => le_rfl)
      have hs4 : StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
          (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
            latCopyInv F' e.2.1 ∧ latCopyInv S.F.neg e.2.2)
          (lfLiftC2 (latCopyInsertNode u v gv (-α) (-ℓ)))
          (fun _ e' => latencyForestCoupled (S.addLabel u ℓ α) e')
          (fun _ => 47 * logBound (S.totalLabels + 1) +
            R₂.card * (13 * logBound (S.totalLabels + 1))) := by
        have hraw := latCopyAddLabel_spec S.neg hp rfl hvalid_neg hnot_neg
        dsimp only at hraw
        rw [hneg_eq, S.totalLabels_neg] at hraw
        exact (lfLiftC2_costHoare hraw
          (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
            latCopyInv F' e.2.1) (fun _ _ h => h)).consequence
          (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h4, h1, h2, h3⟩)
          (fun _ _ ⟨h4', h1, h2, h3⟩ => ⟨hfor.symm ▸ h1, hfor.symm ▸ h2, h3, h4'⟩)
          (fun _ _ => le_rfl)
      exact (lf_parent_grandparent_bind S hp
        (fun v' gv' => (lfLiftC1 (latCopyInsertNode u v' gv' ℓ α)).bind fun _ =>
          lfLiftC2 (latCopyInsertNode u v' gv' (-α) (-ℓ)))
        (94 * logBound (S.totalLabels + 1) +
          R₁.card * (13 * logBound (S.totalLabels + 1)) +
          R₂.card * (13 * logBound (S.totalLabels + 1)))
        (costHoare_seq hs3 hs4 (fun _ _ _ _ => by omega))).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => by omega)
    have hpot1 : R₁.card * (13 * logBound (S.totalLabels + 1)) + incPotential 52 F' ≤
        (52 + 104 * logBound S.totalLabels) + incPotential 52 S.F := by
      have haff := lat_addLabel_affected S.F F' hfor.symm hp hnot (by simp [hD' u])
        (fun x hx => by simp [hD' x, hx])
      have hstep := harmonicPotential_inc_step (K := 13) (M := S.totalLabels)
        (h := (latAllHeads S.F).card) (h' := (latAllHeads F').card) (r := R₁.card)
        (latAllHeads_card_le S.F) haff.2.2.2.1
      rw [incPotential_eq, incPotential_eq, hM1]
      exact hstep
    have hpot2 : R₂.card * (13 * logBound (S.totalLabels + 1)) + incPotential 52 F'.neg ≤
        (52 + 104 * logBound S.totalLabels) + incPotential 52 S.F.neg := by
      have hcond2 : S.neg.F.forest.parent u ≠ none ∧ -α ≤ -ℓ := ⟨hne, hvalid_neg⟩
      have hfor2 : S.F.neg.forest = F'.neg.forest := hfor.symm
      have hD2 : ∀ x, F'.neg.labels x =
          if x = u then insert (-α, -ℓ) (S.F.neg.labels u) else S.F.neg.labels x := fun x => by
        rw [← hneg_eq]; exact S.neg.addLabel_F_labels_of_valid hcond2 x
      have haff := lat_addLabel_affected S.F.neg F'.neg hfor2 hp hnot_neg
        (by rw [hD2 u]; simp) (fun x hx => by rw [hD2 x]; simp [hx])
      have hstep := harmonicPotential_inc_step (K := 13) (M := S.totalLabels)
        (h := (latAllHeads S.F.neg).card) (h' := (latAllHeads F'.neg).card) (r := R₂.card)
        (hM_neg ▸ latAllHeads_card_le S.F.neg) haff.2.2.2.1
      rw [incPotential_eq, incPotential_eq, hM2, hM_neg]
      exact hstep
    exact ⟨hstep_cost, hpot1, hpot2⟩

theorem lf_link_step (S : DynamicLatencyForestState V) {u v : V} {ℓ α : ℤ}
    (hu : u ∈ S.F.forest.verts) (hv : v ∈ S.F.forest.verts)
    (hroot : S.F.forest.parent u = none) (hdiff : S.F.forest.rootOf u ≠ S.F.forest.rootOf v)
    (hvalid : ℓ ≤ α) :
    let F' := (S.link u v ℓ α).F
    StateTransitionSpec.CostHoare (latencyForestLowerCharge V) (latencyForestCoupled S)
      (latencyForestOpClient V (.link u v ℓ α))
      (fun _ e' => latencyForestCoupled (S.link u v ℓ α) e')
      (fun _ => 17 * logBound S.totalLabels + 94 * logBound (S.totalLabels + 1)) ∧
    incPotential 52 F' ≤ (52 + 104 * logBound S.totalLabels) + incPotential 52 S.F ∧
    incPotential 52 F'.neg ≤ (52 + 104 * logBound S.totalLabels) + incPotential 52 S.F.neg := by
  intro F'
  let gv := S.F.forest.parent v
  have hcond : u ∈ S.F.forest.verts ∧ v ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧
      S.F.forest.rootOf u ≠ S.F.forest.rootOf v ∧ ℓ ≤ α := ⟨hu, hv, hroot, hdiff, hvalid⟩
  have hfor : F'.forest = S.F.forest.link u v hu hv hroot hdiff := S.link_F_forest_of_valid hcond
  have hD' : ∀ x, F'.labels x = if x = u then {(ℓ, α)} else S.F.labels x :=
    fun x => S.link_F_labels_of_valid hcond x
  have hvalid_neg : -α ≤ -ℓ := by omega
  have hneg_eq : (S.neg.link u v (-α) (-ℓ)).F = F'.neg := by
    change (S.neg.link u v (-α) (-ℓ)).F = (S.link u v ℓ α).neg.F
    rw [← S.neg_link u v ℓ α]
  have hM_neg : S.F.neg.totalLabels = S.totalLabels := S.totalLabels_neg
  have hM1 : F'.totalLabels = S.totalLabels + 1 := lf_totalLabels_link S hu hv hroot hdiff hvalid
  have hM2 : F'.neg.totalLabels = S.totalLabels + 1 := by
    rw [← hneg_eq, lf_totalLabels_link S.neg hu hv hroot hdiff hvalid_neg]
    exact congrArg (· + 1) hM_neg
  have hstep_cost : StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
      (latencyForestCoupled S)
      (latencyForestOpClient V (.link u v ℓ α))
      (fun _ e' => latencyForestCoupled (S.link u v ℓ α) e')
      (fun _ => 17 * logBound S.totalLabels + 94 * logBound (S.totalLabels + 1)) := by
    rw [latencyForestOpClient_link]
    have hs1 := lfTop_read_costHoare S (.parent v) (fun _ _ => ⟨trivial, rfl⟩) gv
      (by rw [dwfStep_parent, nonIsolatedForest_parent])
    have hs2 : StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
        (latencyForestCoupled S)
        (lfLiftTop (topForestLink u v))
        (fun _ e' => e'.1.1 = S.F.forest.verts ∧ e'.1.2 = nonIsolatedForest F'.forest ∧
          latCopyInv S.F e'.2.1 ∧ latCopyInv S.F.neg e'.2.2)
        (fun _ => 15 * logBound S.totalLabels) :=
      (lfLiftTop_costHoare (topForestLink_spec S.F.forest hu hv hroot hdiff)
        (fun e => e.1.1 = S.F.forest.verts ∧ latCopyInv S.F e.2.1 ∧ latCopyInv S.F.neg e.2.2)
        (fun _ _ h => h)).consequence
        (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, h3, h4⟩)
        (fun _ _ ⟨h2', h1, h3, h4⟩ => ⟨h1, hfor ▸ h2', h3, h4⟩)
        (fun _ _ => by
          have ha :=
            logBound_mono (Nat.add_le_add_right S.activeVerts_card_le_two_mul_totalLabels 2)
          have hb := lf_logBound_two_mul_add_two_le S.totalLabels
          omega)
    have hs3 : StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
        (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest F'.forest ∧
          latCopyInv S.F e.2.1 ∧ latCopyInv S.F.neg e.2.2)
        (lfLiftC1 (latCopyInsertNode u v gv ℓ α))
        (fun _ e' => e'.1.1 = S.F.forest.verts ∧ e'.1.2 = nonIsolatedForest F'.forest ∧
          latCopyInv F' e'.2.1 ∧ latCopyInv S.F.neg e'.2.2)
        (fun _ => 47 * logBound (S.totalLabels + 1)) :=
      (lfLiftC1_costHoare (latCopyLink_uniform_spec S hvalid hu hv hroot hdiff rfl)
        (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest F'.forest ∧
          latCopyInv S.F.neg e.2.2) (fun _ _ h => h)).consequence
        (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h3, h1, h2, h4⟩)
        (fun _ _ ⟨h3', h1, h2, h4⟩ => ⟨h1, h2, h3', h4⟩) (fun _ _ => le_rfl)
    have hs4 : StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
        (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest F'.forest ∧
          latCopyInv F' e.2.1 ∧ latCopyInv S.F.neg e.2.2)
        (lfLiftC2 (latCopyInsertNode u v gv (-α) (-ℓ)))
        (fun _ e' => latencyForestCoupled (S.link u v ℓ α) e')
        (fun _ => 47 * logBound (S.totalLabels + 1)) := by
      have hraw := latCopyLink_uniform_spec S.neg hvalid_neg hu hv hroot hdiff rfl
      rw [hneg_eq, S.totalLabels_neg] at hraw
      exact (lfLiftC2_costHoare hraw
        (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest F'.forest ∧
          latCopyInv F' e.2.1) (fun _ _ h => h)).consequence
        (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h4, h1, h2, h3⟩)
        (fun _ _ ⟨h4', h1, h2, h3⟩ =>
          ⟨by rw [hfor, RootedForest.verts_link]; exact h1, h2, h3, h4'⟩)
        (fun _ _ => le_rfl)
    refine costHoare_bind_val hs1
      (next := fun _ => 15 * logBound S.totalLabels + 94 * logBound (S.totalLabels + 1)) ?_
      (fun _ _ _ _ => by omega)
    refine costHoare_seq hs2 (next := fun _ => 94 * logBound (S.totalLabels + 1)) ?_
      (fun _ _ _ _ => by omega)
    exact costHoare_seq hs3 hs4 (fun _ _ _ _ => by omega)
  have hpot1 : incPotential 52 F' ≤ (52 + 104 * logBound S.totalLabels) + incPotential 52 S.F := by
    have haff := lat_link_affected (ℓ := ℓ) (α := α) S.F F' hu hv hroot hdiff hfor
      (by simp [hD' u]) (fun x hx => by simp [hD' x, hx])
    have hstep := harmonicPotential_inc_step (K := 13) (M := S.totalLabels)
      (h := (latAllHeads S.F).card) (h' := (latAllHeads F').card) (r := 0)
      (latAllHeads_card_le S.F) (by omega)
    rw [incPotential_eq, incPotential_eq, hM1, logBound_eq]; simpa using hstep
  have hpot2 : incPotential 52 F'.neg ≤
      (52 + 104 * logBound S.totalLabels) + incPotential 52 S.F.neg := by
    have hcond2 : u ∈ S.neg.F.forest.verts ∧ v ∈ S.neg.F.forest.verts ∧
        S.neg.F.forest.parent u = none ∧ S.neg.F.forest.rootOf u ≠ S.neg.F.forest.rootOf v ∧
        -α ≤ -ℓ := ⟨hu, hv, hroot, hdiff, hvalid_neg⟩
    have hD2 : ∀ x, F'.neg.labels x = if x = u then {(-α, -ℓ)} else S.F.neg.labels x := fun x => by
      rw [← hneg_eq]; exact S.neg.link_F_labels_of_valid hcond2 x
    have haff := lat_link_affected (ℓ := -α) (α := -ℓ) S.F.neg F'.neg hu hv hroot hdiff hfor
      (by rw [hD2 u]; simp) (fun x hx => by rw [hD2 x]; simp [hx])
    have hstep := harmonicPotential_inc_step (K := 13) (M := S.totalLabels)
      (h := (latAllHeads S.F.neg).card) (h' := (latAllHeads F'.neg).card) (r := 0)
      (hM_neg ▸ latAllHeads_card_le S.F.neg) (by omega)
    rw [incPotential_eq, incPotential_eq, hM2, hM_neg, logBound_eq]; simpa using hstep
  exact ⟨hstep_cost, hpot1, hpot2⟩

private theorem lf_delLabel_step (S : DynamicLatencyForestState V) {u : V} {ℓ α : ℤ}
    (hne : S.F.forest.parent u ≠ none) (hmem : (ℓ, α) ∈ S.F.labels u)
    (hne_e : ((S.F.labels u).erase (ℓ, α)).Nonempty) :
    let F' := (S.delLabel u ℓ α).F
    let A₁ := latAffectedBlock F' u ℓ α
    let R₁ := A₁.filter (fun a => (∃ c ∈ A₁, a < c) ∧ latSigma F' a ≠ latSigma S.F a)
    let A₂ := latAffectedBlock F'.neg u (-α) (-ℓ)
    let R₂ := A₂.filter (fun a => (∃ c ∈ A₂, a < c) ∧ latSigma F'.neg a ≠ latSigma S.F.neg a)
    StateTransitionSpec.CostHoare (latencyForestLowerCharge V) (latencyForestCoupled S)
      (latencyForestOpClient V (.delLabel u ℓ α))
      (fun _ e' => latencyForestCoupled (S.delLabel u ℓ α) e')
      (fun _ => 108 * logBound S.totalLabels +
        R₁.card * (18 * logBound S.totalLabels) +
        R₂.card * (18 * logBound S.totalLabels)) ∧
    R₁.card * (18 * logBound S.totalLabels) + decPotential 72 F' ≤
      144 * logBound S.totalLabels + decPotential 72 S.F ∧
    R₂.card * (18 * logBound S.totalLabels) + decPotential 72 F'.neg ≤
      144 * logBound S.totalLabels + decPotential 72 S.F.neg := by
  intro F' A₁ R₁ A₂ R₂
  cases hp : S.F.forest.parent u with
  | none => exact (hne hp).elim
  | some v =>
    let gv := S.F.forest.parent v
    have hcond : S.F.forest.parent u ≠ none ∧ ((S.F.labels u).erase (ℓ, α)).Nonempty := ⟨hne, hne_e⟩
    have hfor : F'.forest = S.F.forest := S.delLabel_F_forest_of_valid hcond
    have hD' : ∀ x, F'.labels x = if x = u then (S.F.labels u).erase (ℓ, α) else S.F.labels x :=
      fun x => S.delLabel_F_labels_of_valid hcond x
    have hmem_neg : (-α, -ℓ) ∈ S.neg.F.labels u := Finset.mem_image.mpr ⟨(ℓ, α), hmem, rfl⟩
    have hne_neg : ((S.neg.F.labels u).erase (-α, -ℓ)).Nonempty := by
      obtain ⟨⟨a, b⟩, hab⟩ := hne_e
      obtain ⟨hneq, hm⟩ := Finset.mem_erase.mp hab
      refine ⟨(-b, -a), Finset.mem_erase.mpr ⟨fun heq => hneq ?_,
        Finset.mem_image.mpr ⟨(a, b), hm, rfl⟩⟩⟩
      exact Prod.ext (neg_injective (Prod.mk.inj heq).2) (neg_injective (Prod.mk.inj heq).1)
    have hneg_eq : (S.neg.delLabel u (-α) (-ℓ)).F = F'.neg := by
      change (S.neg.delLabel u (-α) (-ℓ)).F = (S.delLabel u ℓ α).neg.F
      rw [← S.neg_delLabel u ℓ α]
    have hM_neg : S.F.neg.totalLabels = S.totalLabels := S.totalLabels_neg
    have hM1 : F'.totalLabels + 1 = S.totalLabels := lf_totalLabels_delLabel S hp hmem hne_e
    have hM2 : F'.neg.totalLabels + 1 = S.totalLabels := by
      rw [← hneg_eq, lf_totalLabels_delLabel S.neg hp hmem_neg hne_neg]; exact hM_neg
    have hstep_cost : StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
        (latencyForestCoupled S)
        (latencyForestOpClient V (.delLabel u ℓ α))
        (fun _ e' => latencyForestCoupled (S.delLabel u ℓ α) e')
        (fun _ => 108 * logBound S.totalLabels +
          R₁.card * (18 * logBound S.totalLabels) +
          R₂.card * (18 * logBound S.totalLabels)) := by
      rw [latencyForestOpClient_delLabel]
      have hs3 : StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
          (latencyForestCoupled S)
          (lfLiftC1 (latCopyRemoveNode u v gv ℓ α))
          (fun _ e' => e'.1.1 = S.F.forest.verts ∧ e'.1.2 = nonIsolatedForest S.F.forest ∧
            latCopyInv F' e'.2.1 ∧ latCopyInv S.F.neg e'.2.2)
          (fun _ => 52 * logBound S.totalLabels + R₁.card * (18 * logBound S.totalLabels)) :=
        (lfLiftC1_costHoare (latCopyDelLabel_spec S hp rfl hmem hne_e)
          (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
            latCopyInv S.F.neg e.2.2) (fun _ _ h => h)).consequence
          (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h3, h1, h2, h4⟩)
          (fun _ _ ⟨h3', h1, h2, h4⟩ => ⟨h1, h2, h3', h4⟩) (fun _ _ => le_rfl)
      have hs4 : StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
          (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
            latCopyInv F' e.2.1 ∧ latCopyInv S.F.neg e.2.2)
          (lfLiftC2 (latCopyRemoveNode u v gv (-α) (-ℓ)))
          (fun _ e' => latencyForestCoupled (S.delLabel u ℓ α) e')
          (fun _ => 52 * logBound S.totalLabels + R₂.card * (18 * logBound S.totalLabels)) := by
        have hraw := latCopyDelLabel_spec S.neg hp rfl hmem_neg hne_neg
        dsimp only at hraw
        rw [hneg_eq, S.totalLabels_neg] at hraw
        exact (lfLiftC2_costHoare hraw
          (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
            latCopyInv F' e.2.1) (fun _ _ h => h)).consequence
          (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h4, h1, h2, h3⟩)
          (fun _ _ ⟨h4', h1, h2, h3⟩ => ⟨hfor.symm ▸ h1, hfor.symm ▸ h2, h3, h4'⟩)
          (fun _ _ => le_rfl)
      exact (lf_parent_grandparent_bind S hp
        (fun v' gv' => (lfLiftC1 (latCopyRemoveNode u v' gv' ℓ α)).bind fun _ =>
          lfLiftC2 (latCopyRemoveNode u v' gv' (-α) (-ℓ)))
        (104 * logBound S.totalLabels +
          R₁.card * (18 * logBound S.totalLabels) +
          R₂.card * (18 * logBound S.totalLabels))
        (costHoare_seq hs3 hs4 (fun _ _ _ _ => by omega))).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => by omega)
    have hpot1 : R₁.card * (18 * logBound S.totalLabels) + decPotential 72 F' ≤
        144 * logBound S.totalLabels + decPotential 72 S.F := by
      have haff := lat_delLabel_affected S.F F' hfor.symm hp hmem (by simp [hD' u])
        (fun x hx => by simp [hD' x, hx])
      have hstep := harmonicPotential_dec_step (K := 18) (M' := F'.totalLabels)
        (s := (latAllRedOrRoot S.F).card) (s' := (latAllRedOrRoot F').card) (r := R₁.card)
        haff.2.2.2
      have hlog_eq : Nat.log 2 (F'.totalLabels + 2) + 1 = logBound S.totalLabels := by
        rw [logBound_eq, ← hM1]
      have hlog_le : Nat.log 2 S.totalLabels + 1 ≤ logBound S.totalLabels :=
        Nat.add_le_add_right (Nat.log_mono_right (Nat.le_succ _)) 1
      rw [hlog_eq, hM1] at hstep
      rw [decPotential_eq, decPotential_eq]
      exact hstep.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 144 hlog_le) _)
    have hpot2 : R₂.card * (18 * logBound S.totalLabels) + decPotential 72 F'.neg ≤
        144 * logBound S.totalLabels + decPotential 72 S.F.neg := by
      have hcond2 : S.neg.F.forest.parent u ≠ none ∧ ((S.neg.F.labels u).erase (-α, -ℓ)).Nonempty :=
        ⟨hne, hne_neg⟩
      have hD2 : ∀ x, F'.neg.labels x =
          if x = u then (S.F.neg.labels u).erase (-α, -ℓ) else S.F.neg.labels x := fun x => by
        rw [← hneg_eq]; exact S.neg.delLabel_F_labels_of_valid hcond2 x
      have haff := lat_delLabel_affected S.F.neg F'.neg hfor.symm hp hmem_neg
        (by rw [hD2 u]; simp) (fun x hx => by rw [hD2 x]; simp [hx])
      have hstep := harmonicPotential_dec_step (K := 18) (M' := F'.neg.totalLabels)
        (s := (latAllRedOrRoot S.F.neg).card) (s' := (latAllRedOrRoot F'.neg).card) (r := R₂.card)
        haff.2.2.2
      have hlog_eq : Nat.log 2 (F'.neg.totalLabels + 2) + 1 = logBound S.totalLabels := by
        rw [logBound_eq, ← hM2]
      have hlog_le : Nat.log 2 S.totalLabels + 1 ≤ logBound S.totalLabels :=
        Nat.add_le_add_right (Nat.log_mono_right (Nat.le_succ _)) 1
      rw [hlog_eq, hM2] at hstep
      rw [decPotential_eq, decPotential_eq, hM_neg]
      exact hstep.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 144 hlog_le) _)
    exact ⟨hstep_cost, hpot1, hpot2⟩

theorem lf_cut_step (S : DynamicLatencyForestState V) {u : V}
    (hne : S.F.forest.parent u ≠ none) (hcard1 : (S.F.labels u).card = 1) :
    let F' := (S.cut u).F
    StateTransitionSpec.CostHoare (latencyForestLowerCharge V) (latencyForestCoupled S)
      (latencyForestOpClient V (.cut u))
      (fun _ e' => latencyForestCoupled (S.cut u) e')
      (fun _ => 96 * logBound S.totalLabels) ∧
    decPotential 72 F' ≤ 144 * logBound S.totalLabels + decPotential 72 S.F ∧
    decPotential 72 F'.neg ≤ 144 * logBound S.totalLabels + decPotential 72 S.F.neg := by
  intro F'
  cases hp : S.F.forest.parent u with
  | none => exact (hne hp).elim
  | some v =>
    obtain ⟨⟨ℓ, α⟩, hlab⟩ := Finset.card_eq_one.mp hcard1
    let gv := S.F.forest.parent v
    have hfor : F'.forest = S.F.forest.cut u := S.cut_F_forest_of_ne hne
    have hD' : ∀ x, F'.labels x = if x = u then ∅ else S.F.labels x :=
      fun x => S.cut_F_labels_of_ne hne x
    have hlab_neg : S.neg.F.labels u = {(-α, -ℓ)} := by simp [hlab]
    have hneg_eq : (S.neg.cut u).F = F'.neg := by
      change (S.neg.cut u).F = (S.cut u).neg.F; rw [← S.neg_cut u]
    have hM_neg : S.F.neg.totalLabels = S.totalLabels := S.totalLabels_neg
    have hM1 : F'.totalLabels + 1 = S.totalLabels := lf_totalLabels_cut S hp hcard1
    have hM2 : F'.neg.totalLabels + 1 = S.totalLabels := by
      rw [← hneg_eq, lf_totalLabels_cut S.neg hp (by rw [hlab_neg]; simp)]; exact hM_neg
    have hstep_cost : StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
        (latencyForestCoupled S)
        (latencyForestOpClient V (.cut u))
        (fun _ e' => latencyForestCoupled (S.cut u) e')
        (fun _ => 96 * logBound S.totalLabels) := by
      rw [latencyForestOpClient_cut]
      have hs3 : StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
          (latencyForestCoupled S)
          (lfLiftTop (topForestCut u))
          (fun _ e' => e'.1.1 = S.F.forest.verts ∧ e'.1.2 = nonIsolatedForest F'.forest ∧
            latCopyInv S.F e'.2.1 ∧ latCopyInv S.F.neg e'.2.2)
          (fun _ => 14 * logBound S.totalLabels) :=
        (lfLiftTop_costHoare (topForestCut_spec S.F.forest hp)
          (fun e => e.1.1 = S.F.forest.verts ∧ latCopyInv S.F e.2.1 ∧ latCopyInv S.F.neg e.2.2)
          (fun _ _ h => h)).consequence
          (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, h3, h4⟩)
          (fun _ _ ⟨h2', h1, h3, h4⟩ => ⟨h1, hfor ▸ h2', h3, h4⟩)
          (fun _ _ => by
            have ha := logBound_mono S.activeVerts_card_le_two_mul_totalLabels
            have hb := logBound_two_mul_le S.totalLabels
            have hc := one_le_logBound S.totalLabels
            omega)
      have hs4 : StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
          (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest F'.forest ∧
            latCopyInv S.F e.2.1 ∧ latCopyInv S.F.neg e.2.2)
          (lfLiftC1 (latCopyCut u v gv))
          (fun _ e' => e'.1.1 = S.F.forest.verts ∧ e'.1.2 = nonIsolatedForest F'.forest ∧
            latCopyInv F' e'.2.1 ∧ latCopyInv S.F.neg e'.2.2)
          (fun _ => 39 * logBound S.totalLabels) :=
        (lfLiftC1_costHoare (latCopyCut_spec S hp rfl hlab)
          (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest F'.forest ∧
            latCopyInv S.F.neg e.2.2) (fun _ _ h => h)).consequence
          (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h3, h1, h2, h4⟩)
          (fun _ _ ⟨h3', h1, h2, h4⟩ => ⟨h1, h2, h3', h4⟩) (fun _ _ => le_rfl)
      have hs5 : StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
          (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest F'.forest ∧
            latCopyInv F' e.2.1 ∧ latCopyInv S.F.neg e.2.2)
          (lfLiftC2 (latCopyCut u v gv))
          (fun _ e' => latencyForestCoupled (S.cut u) e')
          (fun _ => 39 * logBound S.totalLabels) := by
        have hraw := latCopyCut_spec S.neg hp rfl hlab_neg
        rw [hneg_eq, S.totalLabels_neg] at hraw
        exact (lfLiftC2_costHoare hraw
          (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest F'.forest ∧
            latCopyInv F' e.2.1) (fun _ _ h => h)).consequence
          (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h4, h1, h2, h3⟩)
          (fun _ _ ⟨h4', h1, h2, h3⟩ =>
            ⟨by rw [hfor, RootedForest.verts_cut]; exact h1, h2, h3, h4'⟩)
          (fun _ _ => le_rfl)
      have hbody : StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
          (latencyForestCoupled S)
          ((lfLiftTop (topForestCut u)).bind fun _ =>
            (lfLiftC1 (latCopyCut u v gv)).bind fun _ => lfLiftC2 (latCopyCut u v gv))
          (fun _ e' => latencyForestCoupled (S.cut u) e')
          (fun _ => 92 * logBound S.totalLabels) :=
        costHoare_seq hs3 (next := fun _ => 78 * logBound S.totalLabels)
          (costHoare_seq hs4 hs5 (fun _ _ _ _ => by omega)) (fun _ _ _ _ => by omega)
      exact (lf_parent_grandparent_bind S hp
        (fun v' gv' => (lfLiftTop (topForestCut u)).bind fun _ =>
          (lfLiftC1 (latCopyCut u v' gv')).bind fun _ => lfLiftC2 (latCopyCut u v' gv'))
        (92 * logBound S.totalLabels)
        hbody).consequence (fun _ h => h) (fun _ _ h => h) (fun _ _ => by omega)
    have hpot1 : decPotential 72 F' ≤ 144 * logBound S.totalLabels + decPotential 72 S.F := by
      have haff := lat_cut_affected S.F F' hp hlab hfor (by simp [hD' u])
        (fun x hx => by simp [hD' x, hx])
      have hstep := harmonicPotential_dec_step (K := 18) (M' := F'.totalLabels)
        (s := (latAllRedOrRoot S.F).card) (s' := (latAllRedOrRoot F').card) (r := 0) (by omega)
      have hstep' : harmonicPotential 72 F'.totalLabels (latAllRedOrRoot F').card ≤
          144 * (Nat.log 2 S.totalLabels + 1) +
          harmonicPotential 72 S.F.totalLabels (latAllRedOrRoot S.F).card := by
        rw [hM1] at hstep; simpa using hstep
      have hlog_le : Nat.log 2 S.totalLabels + 1 ≤ logBound S.totalLabels :=
        Nat.add_le_add_right (Nat.log_mono_right (Nat.le_succ _)) 1
      rw [decPotential_eq, decPotential_eq]
      exact hstep'.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 144 hlog_le) _)
    have hpot2 : decPotential 72 F'.neg ≤
        144 * logBound S.totalLabels + decPotential 72 S.F.neg := by
      have hD2 : ∀ x, F'.neg.labels x = if x = u then ∅ else S.F.neg.labels x := fun x => by
        rw [← hneg_eq]; exact S.neg.cut_F_labels_of_ne hne x
      have haff := lat_cut_affected S.F.neg F'.neg hp hlab_neg hfor
        (by rw [hD2 u]; simp) (fun x hx => by rw [hD2 x]; simp [hx])
      have hstep := harmonicPotential_dec_step (K := 18) (M' := F'.neg.totalLabels)
        (s := (latAllRedOrRoot S.F.neg).card) (s' := (latAllRedOrRoot F'.neg).card) (r := 0)
        (by omega)
      have hstep' : harmonicPotential 72 F'.neg.totalLabels (latAllRedOrRoot F'.neg).card ≤
          144 * (Nat.log 2 S.totalLabels + 1) +
          harmonicPotential 72 S.F.neg.totalLabels (latAllRedOrRoot S.F.neg).card := by
        rw [hM2] at hstep; rw [hM_neg]; simpa using hstep
      have hlog_le : Nat.log 2 S.totalLabels + 1 ≤ logBound S.totalLabels :=
        Nat.add_le_add_right (Nat.log_mono_right (Nat.le_succ _)) 1
      rw [decPotential_eq, decPotential_eq]
      exact hstep'.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 144 hlog_le) _)
    exact ⟨hstep_cost, hpot1, hpot2⟩

/-! ### Incremental & Decremental Refinements and Theorem 3 -/

private theorem latencyForestInc_step_all {e : (latencyForestLowerSpec V).State}
    (o : LatencyForestOp V) (hi : latencyForestInv e)
    (hv : (latencyForestIncSpec V).valid (latencyForestAbs e) o) :
    (latencyForestLowerSpec V).ValidHistory e
      ((latencyForestLowerSpec V).clientHistory e (latencyForestOpClient V o)) ∧
    (latencyForestIncSpec V).stepFn (latencyForestAbs e) o =
      (latencyForestAbs ((latencyForestLowerSpec V).clientState e (latencyForestOpClient V o)),
        (latencyForestLowerSpec V).clientResult e (latencyForestOpClient V o)) ∧
    latencyForestInv ((latencyForestLowerSpec V).clientState e (latencyForestOpClient V o)) ∧
    (latencyForestLowerSpec V).totalCost (latencyForestLowerCharge V) e
      ((latencyForestLowerSpec V).clientHistory e (latencyForestOpClient V o)) +
      latencyForestIncPotential
        ((latencyForestLowerSpec V).clientState e (latencyForestOpClient V o)) ≤
      latencyForestIncCharge (latencyForestAbs e) o + latencyForestIncPotential e := by
  set S := latencyForestAbs e with hS_def
  have h1M := one_le_logBound S.totalLabels
  have hM1 := logBound_add_one_le S.totalLabels
  cases o with
  | eaQuery u v t =>
    have hch := lf_eaQuery_costHoare S u v t
    rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn] at hch
    obtain ⟨hvh, ha, hc'⟩ := hch.1 e hi
    have habs' := latencyForestAbs_of_coupled hc'
    refine ⟨hvh, Prod.ext habs'.symm ha.symm, by rw [latencyForestInv_iff, habs']; exact hc', ?_⟩
    have hcost := hch.2 e hi
    dsimp only [latencyForestIncPotential, latencyForestIncCharge]; rw [habs', ← hS_def]; omega
  | ldQuery u v t =>
    have hch := lf_ldQuery_costHoare S u v t
    rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn] at hch
    obtain ⟨hvh, ha, hc'⟩ := hch.1 e hi
    have habs' := latencyForestAbs_of_coupled hc'
    refine ⟨hvh, Prod.ext habs'.symm ha.symm, by rw [latencyForestInv_iff, habs']; exact hc', ?_⟩
    have hcost := hch.2 e hi
    dsimp only [latencyForestIncPotential, latencyForestIncCharge]; rw [habs', ← hS_def]; omega
  | reachQuery u v t_d t_a =>
    have hch := lfReachQuery_spec S u v t_d t_a
    rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn] at hch
    obtain ⟨hvh, ha, hc'⟩ := hch.1 e hi
    have habs' := latencyForestAbs_of_coupled hc'
    refine ⟨hvh, Prod.ext habs'.symm ha.symm,
      by rw [latencyForestInv_iff, latencyForestOpClient_reachQuery, habs']; exact hc', ?_⟩
    have hcost := hch.2 e hi
    rw [latencyForestOpClient_reachQuery]
    dsimp only [latencyForestIncPotential, latencyForestIncCharge]
    rw [habs', ← hS_def]; omega
  | addSingleton u =>
    obtain ⟨hch, hp1, hp2⟩ := lf_addSingleton_costHoare S hv
    rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn] at hch
    obtain ⟨hvh, hc'⟩ := hch.1 e hi
    have habs' := latencyForestAbs_of_coupled hc'
    refine ⟨hvh, Prod.ext habs'.symm rfl, by rw [latencyForestInv_iff, habs']; exact hc', ?_⟩
    have hcost := hch.2 e hi
    dsimp only [latencyForestIncPotential, latencyForestIncCharge]
    rw [habs', hp1, hp2, ← hS_def]; omega
  | addLabel u ℓ α =>
    obtain ⟨hch, hp1, hp2⟩ := lf_addLabel_step S hv.1 hv.2.1 hv.2.2
    rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn] at hch
    obtain ⟨hvh, hc'⟩ := hch.1 e hi
    have habs' := latencyForestAbs_of_coupled hc'
    refine ⟨hvh, Prod.ext habs'.symm rfl, by rw [latencyForestInv_iff, habs']; exact hc', ?_⟩
    have hcost := hch.2 e hi
    unfold latencyForestIncPotential latencyForestIncCharge; rw [habs']
    change _ + (incPotential 52 (S.addLabel u ℓ α).F + incPotential 52 (S.addLabel u ℓ α).F.neg) ≤
      520 * logBound S.totalLabels + (incPotential 52 S.F + incPotential 52 S.F.neg)
    omega
  | link u v ℓ α =>
    obtain ⟨hch, hp1, hp2⟩ := lf_link_step S hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2
    rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn] at hch
    obtain ⟨hvh, hc'⟩ := hch.1 e hi
    have habs' := latencyForestAbs_of_coupled hc'
    refine ⟨hvh, Prod.ext habs'.symm rfl, by rw [latencyForestInv_iff, habs']; exact hc', ?_⟩
    have hcost := hch.2 e hi
    unfold latencyForestIncPotential latencyForestIncCharge; rw [habs']
    change _ + (incPotential 52 (S.link u v ℓ α).F + incPotential 52 (S.link u v ℓ α).F.neg) ≤
      520 * logBound S.totalLabels + (incPotential 52 S.F + incPotential 52 S.F.neg)
    omega
  | delSingleton _ => exact hv.elim
  | delLabel _ _ _ => exact hv.elim
  | cut _ => exact hv.elim

private theorem latencyForestDec_step_all {e : (latencyForestLowerSpec V).State}
    (o : LatencyForestOp V) (hi : latencyForestInv e)
    (hv : (latencyForestDecSpec V).valid (latencyForestAbs e) o) :
    (latencyForestLowerSpec V).ValidHistory e
      ((latencyForestLowerSpec V).clientHistory e (latencyForestOpClient V o)) ∧
    (latencyForestDecSpec V).stepFn (latencyForestAbs e) o =
      (latencyForestAbs ((latencyForestLowerSpec V).clientState e (latencyForestOpClient V o)),
        (latencyForestLowerSpec V).clientResult e (latencyForestOpClient V o)) ∧
    latencyForestInv ((latencyForestLowerSpec V).clientState e (latencyForestOpClient V o)) ∧
    (latencyForestLowerSpec V).totalCost (latencyForestLowerCharge V) e
      ((latencyForestLowerSpec V).clientHistory e (latencyForestOpClient V o)) +
      latencyForestDecPotential
        ((latencyForestLowerSpec V).clientState e (latencyForestOpClient V o)) ≤
      latencyForestDecCharge (latencyForestAbs e) o + latencyForestDecPotential e := by
  set S := latencyForestAbs e with hS_def
  cases o with
  | eaQuery u v t =>
    have hch := lf_eaQuery_costHoare S u v t
    rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn] at hch
    obtain ⟨hvh, ha, hc'⟩ := hch.1 e hi
    have habs' := latencyForestAbs_of_coupled hc'
    refine ⟨hvh, Prod.ext habs'.symm ha.symm, by rw [latencyForestInv_iff, habs']; exact hc', ?_⟩
    have hcost := hch.2 e hi
    dsimp only [latencyForestDecPotential, latencyForestDecCharge]; rw [habs', ← hS_def]; omega
  | ldQuery u v t =>
    have hch := lf_ldQuery_costHoare S u v t
    rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn] at hch
    obtain ⟨hvh, ha, hc'⟩ := hch.1 e hi
    have habs' := latencyForestAbs_of_coupled hc'
    refine ⟨hvh, Prod.ext habs'.symm ha.symm, by rw [latencyForestInv_iff, habs']; exact hc', ?_⟩
    have hcost := hch.2 e hi
    dsimp only [latencyForestDecPotential, latencyForestDecCharge]; rw [habs', ← hS_def]; omega
  | reachQuery u v t_d t_a =>
    have hch := lfReachQuery_spec S u v t_d t_a
    rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn] at hch
    obtain ⟨hvh, ha, hc'⟩ := hch.1 e hi
    have habs' := latencyForestAbs_of_coupled hc'
    refine ⟨hvh, Prod.ext habs'.symm ha.symm,
      by rw [latencyForestInv_iff, latencyForestOpClient_reachQuery, habs']; exact hc', ?_⟩
    have hcost := hch.2 e hi
    rw [latencyForestOpClient_reachQuery]
    dsimp only [latencyForestDecPotential, latencyForestDecCharge]
    rw [habs', ← hS_def]; omega
  | delSingleton u =>
    obtain ⟨hch, hp1, hp2⟩ := lf_delSingleton_costHoare S hv.1 hv.2.1 hv.2.2
    rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn] at hch
    obtain ⟨hvh, hc'⟩ := hch.1 e hi
    have habs' := latencyForestAbs_of_coupled hc'
    refine ⟨hvh, Prod.ext habs'.symm rfl, by rw [latencyForestInv_iff, habs']; exact hc', ?_⟩
    have hcost := hch.2 e hi
    dsimp only [latencyForestDecPotential, latencyForestDecCharge]
    rw [habs', hp1, hp2, ← hS_def]; omega
  | delLabel u ℓ α =>
    obtain ⟨hch, hp1, hp2⟩ := lf_delLabel_step S hv.1 hv.2.1 hv.2.2
    rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn] at hch
    obtain ⟨hvh, hc'⟩ := hch.1 e hi
    have habs' := latencyForestAbs_of_coupled hc'
    refine ⟨hvh, Prod.ext habs'.symm rfl, by rw [latencyForestInv_iff, habs']; exact hc', ?_⟩
    have hcost := hch.2 e hi
    unfold latencyForestDecPotential latencyForestDecCharge; rw [habs']
    change _ + (decPotential 72 (S.delLabel u ℓ α).F + decPotential 72 (S.delLabel u ℓ α).F.neg) ≤
      400 * logBound S.totalLabels + (decPotential 72 S.F + decPotential 72 S.F.neg)
    omega
  | cut u =>
    obtain ⟨hch, hp1, hp2⟩ := lf_cut_step S hv.1 hv.2
    rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn] at hch
    obtain ⟨hvh, hc'⟩ := hch.1 e hi
    have habs' := latencyForestAbs_of_coupled hc'
    refine ⟨hvh, Prod.ext habs'.symm rfl, by rw [latencyForestInv_iff, habs']; exact hc', ?_⟩
    have hcost := hch.2 e hi
    unfold latencyForestDecPotential latencyForestDecCharge; rw [habs']
    change _ + (decPotential 72 (S.cut u).F + decPotential 72 (S.cut u).F.neg) ≤
      400 * logBound S.totalLabels + (decPotential 72 S.F + decPotential 72 S.F.neg)
    omega
  | addSingleton _ => exact hv.elim
  | addLabel _ _ _ => exact hv.elim
  | link _ _ _ _ => exact hv.elim

end LatencyDynamicBoundsMain

/-- Verified incremental `Cslib.DataStructure.Refinement` for Theorem 3. -/
noncomputable def latencyForestIncRefinement (V : Type) [LinearOrder V] :
    Refinement (latencyForestIncSpec V) (latencyForestLowerSpec V) :=
  Refinement.ofFn (latencyForestOpClient V) latencyForestInv latencyForestAbs
    (fun o hi hv => (latencyForestInc_step_all o hi hv).1)
    (fun o hi hv => ⟨(latencyForestInc_step_all o hi hv).2.1,
      (latencyForestInc_step_all o hi hv).2.2.1⟩)

/-- Verified decremental `Cslib.DataStructure.Refinement` for Theorem 3. -/
noncomputable def latencyForestDecRefinement (V : Type) [LinearOrder V] :
    Refinement (latencyForestDecSpec V) (latencyForestLowerSpec V) :=
  Refinement.ofFn (latencyForestOpClient V) latencyForestInv latencyForestAbs
    (fun o hi hv => (latencyForestDec_step_all o hi hv).1)
    (fun o hi hv => ⟨(latencyForestDec_step_all o hi hv).2.1,
      (latencyForestDec_step_all o hi hv).2.2.1⟩)

/-- Amortized certificate for the incremental latency temporal forest refinement. -/
theorem latencyForestInc_amortized (V : Type) [LinearOrder V] :
    (latencyForestIncRefinement V).Amortized (latencyForestLowerCharge V)
      (latencyForestIncCharge (V := V)) (latencyForestIncPotential (V := V)) :=
  Refinement.Amortized.ofFn fun o hi hv => (latencyForestInc_step_all o hi hv).2.2.2

/-- Amortized certificate for the decremental latency temporal forest refinement. -/
theorem latencyForestDec_amortized (V : Type) [LinearOrder V] :
    (latencyForestDecRefinement V).Amortized (latencyForestLowerCharge V)
      (latencyForestDecCharge (V := V)) (latencyForestDecPotential (V := V)) :=
  Refinement.Amortized.ofFn fun o hi hv => (latencyForestDec_step_all o hi hv).2.2.2

/-- **Theorem 3 (`\label{thm:incremental_decremantal_latencies}`, `main.tex:501-505`)**:
For dynamic temporal forests with arbitrary nonnegative edge latencies on vertex type `V`,
`buildLatencyForest` constructs a linear-space (`≤ n + 12M`) representation in
`O(n + M (log L + log B_max)) ≤ O(n + M log M)` time with zero empty incremental potential and
`O(M log M)` initial decremental harmonic potential (`main.tex:585`). Both the incremental
(`addSingleton`, `addLabel`, `link`, queries) and decremental (`delSingleton`, `delLabel`, `cut`,
queries) refinements realize `latencyForestLowerImpl V` with `O(log M)` amortized update time,
`O(log M)` reachability query time, and `O(log L · log M)` EA/LD query time. -/
theorem thm_incremental_decremental_latencies (V : Type) [LinearOrder V] :
    (∀ S : DynamicLatencyForestState V,
      (latencyForestIncRefinement V).toModule.rep S (buildLatencyForest S) ∧
      (latencyForestDecRefinement V).toModule.rep S (buildLatencyForest S) ∧
      latencyForestSpace V (buildLatencyForest S) ≤ S.F.forest.verts.card + 12 * S.totalLabels ∧
      buildLatencyForestCost S ≤
        3 * S.F.forest.verts.card +
        8 * S.totalLabels *
          (Nat.log 2 (S.maxEdgeLabels + 1) + Nat.log 2 (S.maxBlockSize + 1) + 1) ∧
      latencyForestIncPotential (buildLatencyForest S) ≤
        104 * S.totalLabels * (Nat.log 2 (S.totalLabels + 1) + 1) ∧
      latencyForestDecPotential (buildLatencyForest S) ≤
        144 * S.totalLabels * (Nat.log 2 (S.totalLabels + 1) + 1)) ∧
    latencyForestIncPotential
      (buildLatencyForest (DynamicLatencyForestState.empty (V := V))) = 0 ∧
    (∀ e, latencyForestInv e →
      latencyForestSpace V e ≤
        (latencyForestAbs e).F.forest.verts.card + 12 * (latencyForestAbs e).totalLabels) ∧
    (latencyForestIncRefinement V).Amortized (latencyForestLowerCharge V)
      (latencyForestIncCharge (V := V)) (latencyForestIncPotential (V := V)) ∧
    Amortized ((latencyForestIncRefinement V).toModule.realize (latencyForestLowerImpl V))
      (total id) (fun _ c => latencyForestIncPotential c + 0)
      (latencyForestIncCharge (V := V)) ∧
    (latencyForestDecRefinement V).Amortized (latencyForestLowerCharge V)
      (latencyForestDecCharge (V := V)) (latencyForestDecPotential (V := V)) ∧
    Amortized ((latencyForestDecRefinement V).toModule.realize (latencyForestLowerImpl V))
      (total id) (fun _ c => latencyForestDecPotential c + 0)
      (latencyForestDecCharge (V := V)) := by
  have hlow := Amortized.of_worstCase (latencyForestLowerImpl_bound V)
  refine ⟨fun S => ?_, latencyForestIncPotential_empty,
    fun e hi => latencyForestSpace_le_of_coupled hi,
    latencyForestInc_amortized V,
    (latencyForestInc_amortized V).realize hlow id (fun hr => latencyForestLowerImpl_rep_eq V hr),
    latencyForestDec_amortized V,
    (latencyForestDec_amortized V).realize hlow id (fun hr => latencyForestLowerImpl_rep_eq V hr)⟩
  obtain ⟨hinv, habs, hspace, hcost, hinc, hdec⟩ := buildLatencyForest_spec S
  refine ⟨⟨hinv, habs⟩, ⟨hinv, habs⟩, hspace, hcost, ?_, ?_⟩
  · unfold latencyForestIncPotential; rw [habs]; exact hinc
  · unfold latencyForestDecPotential; rw [habs]; exact hdec

end Papers.arxiv_2409_18750
